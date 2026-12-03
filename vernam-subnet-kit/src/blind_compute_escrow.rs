//! Confidential Blind-Compute Fair-Exchange Escrow over `(N - 1)`-of-`N` SPDZ (`std`-only).
//!
//! Enables an AI buyer and an AI compute provider to perform **fair-exchange confidential compute**
//! (inference, private scoring, tool execution) without leaking prompts, datasets, or model
//! weights to ANY coalition of `N - 1` colluding validators!
//!
//! # Protocol Flow (`P = NP`-Proof SPDZ)
//! 1. **Lock Escrow**: Buyer locks `payment_amount` in [`BlindComputeEscrow`] with `deadline_epoch`
//!    and secret-shares private input vector `[x_0..x_{k-1}]` into `(N - 1)`-of-`N` SPDZ shares.
//! 2. **Provider Blind Execution**: Provider supplies secret-shared model weights `[w_0..w_{k-1}]`
//!    plus claimed authenticated output `[y_claimed]` and executes oblivious SPDZ inner-product
//!    inference `[y_actual] = sum_j [w_j] * [x_j] + [bias]` using sacrificed Beaver triples.
//! 3. **Oblivious Verification & Fair Settlement**:
//!    - Committee opens ONLY the randomized residual `[err] = [rho] * ([y_claimed] - [y_actual])`
//!      (with fresh uniform non-zero `[rho]`), leaking **0 bits** about inputs, weights, or
//!      even the true output to `N - 1` colluding validators!
//!    - If `err == 0` with valid SPDZ global MACs -> **atomic release** of `payment_amount` to
//!      provider AND delivery of verified `[y_claimed]` output shares to buyer.
//!    - If `err != 0` -> **atomic 100% refund** to buyer (cheating provider gets 0).
//!    - If `current_epoch > deadline_epoch` before settlement -> **deterministic L1 timeout
//!      refund** 100% to buyer (provider liveness failure cannot lock buyer funds!).
//!
//! Zero external crates.

use std::fmt;

use vernam_rs::ct_hardening::{ct_eq_u128, ct_nonzero_or_one};
use vernam_rs::field::{PRIME_P, mul_mod, random_field_elem, random_nonzero_field_elem, zeroize_u128};
use vernam_rs::ots_sig::{
    OtsMerkleTree, OtsPublicKey, OtsSecretSeed, OtsSignature, TxDomain, verify_ots_signature,
};
use vernam_rs::spdz_mpc::{
    AuthBeaverTriple, AuthValue, BlameCertificate, SpdzCommitmentScheme, SpdzError,
    SpdzProtocolEngine,
};

/// Distinct SPDZ session-ID phase separation constants preventing lock/settle `sid` collisions (M-13).
const SID_PHASE_LOCK: u64 = 0x1111_0000_0000_0001;
const SID_PHASE_SETTLE: u64 = 0x2222_0000_0000_0002;

/// Minimum escrow payment floor (`H-12`) preventing 1-vern dust SPDZ epoch tainting griefing.
pub const MIN_ESCROW_PAYMENT_VERN: u64 = 1_000;

/// Buyer griefing penalty (20% = 2,000 bps) burned/routed to protocol treasury if an escrow aborts
/// due to `EscrowState::AbortedBuyerInputTamper` (`M-13`, `H-12`).
pub const BUYER_TAMPER_PENALTY_BPS: u64 = 2_000;

/// Lifecycle state of a [`BlindComputeEscrow`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EscrowState {
    Locked,
    ReleasedToProvider,
    RefundedInvalidCompute,
    RefundedTimeout,
    AbortedMacTamper,
    /// M-10: `buyer_inputs` failed blinded SPDZ MAC verification BEFORE provider triples were
    /// consumed (distinguished from provider/committee abort so malicious buyers cannot grief
    /// providers and claim immediate penalty-free refunds).
    AbortedBuyerInputTamper,
    /// H-11: Provider's `committed_weights` or `committed_bias` failed blinded SPDZ MAC
    /// verification. Never slashes the buyer; buyer immediately reclaims 100% of `payment_amount`.
    AbortedProviderModelTamper,
    RefundedMacTamper,
}

/// Final settlement outcome of a [`BlindComputeEscrow`].
///
/// Exact conservation invariant across every terminal outcome (`H-12`):
/// `provider_payout + buyer_refund + provider_bond_refund + treasury_slash_burned == payment_amount + provider_bond`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlindEscrowOutcome {
    pub escrow_id: u64,
    pub state: EscrowState,
    pub provider_payout: u64,
    pub buyer_refund: u64,
    /// Provider collateral bond returned to `provider_addr` (0 when slashed on provider tamper, `H-12`).
    pub provider_bond_refund: u64,
    /// Penalty burned / routed to protocol treasury on buyer or provider MAC tampering (`H-12`).
    pub treasury_slash_burned: u64,
    pub verified_output_shares: Option<AuthValue>,
}

/// Errors emitted by [`BlindComputeEscrow`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BlindEscrowError {
    InvalidParameters(&'static str),
    UnauthorizedCaller,
    AlreadySettled(EscrowState),
    DeadlineNotReached { current_epoch: u64, deadline_epoch: u64 },
    DeadlineExpired { current_epoch: u64, deadline_epoch: u64 },
    InsufficientTriples { needed: usize, available: usize },
    Spdz(SpdzError),
    Blame(BlameCertificate),
    /// H-17: Escrow was locked under a different SPDZ MAC-key epoch than the engine supplied to
    /// `verify_locked_inputs` or `execute_and_settle`. Aborts penalty-free (100% buyer refund,
    /// zero tainting of the new SPDZ engine).
    SpdzEpochMismatch,
    /// H-21: Buyer-supplied `buyer_inputs` failed SPDZ MAC verification AFTER buyer
    /// funds were locked on-chain, transitioning the escrow to `AbortedBuyerInputTamper` and
    /// slashing `penalty_slashed` (`BUYER_TAMPER_PENALTY_BPS` of `payment_amount`).
    BuyerInputTamperSlashed {
        escrow_id: u64,
        penalty_slashed: u64,
        buyer_refund_after_deadline: u64,
        blame: BlameCertificate,
    },
    /// H-11 / H-12: Provider-supplied model commitment (`committed_weights` or `committed_bias`)
    /// failed SPDZ MAC verification. Transitions the escrow to `AbortedProviderModelTamper` with
    /// 100% buyer refund, ZERO provider payout, and 100% slash of `provider_bond` to treasury.
    ProviderModelTamperAborted {
        escrow_id: u64,
        buyer_refund: u64,
        provider_bond_slashed: u64,
        blame: BlameCertificate,
    },
}

impl fmt::Display for BlindEscrowError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for BlindEscrowError {}

impl From<SpdzError> for BlindEscrowError {
    fn from(e: SpdzError) -> Self {
        match e {
            SpdzError::Blame(b) => Self::Blame(b),
            other => Self::Spdz(other),
        }
    }
}

impl From<BlameCertificate> for BlindEscrowError {
    fn from(b: BlameCertificate) -> Self {
        Self::Blame(b)
    }
}

/// Non-repudiable WOTS+ signature from `provider_addr` authenticating the exact
/// `(escrow_id, spdz_epoch_fingerprint, committed_weights, committed_bias)` bound into a
/// [`BlindComputeEscrow`] (`H-13`).
///
/// Only when a verified `ProviderModelCommitmentAuth` is present at lock time can a model-commitment
/// SPDZ MAC failure be attributed to `EscrowState::AbortedProviderModelTamper` (100% penalty-free
/// buyer refund). Without a valid provider signature, the buyer supplied unauthenticated model
/// shares and is slashed via `BUYER_TAMPER_PENALTY_BPS` on MAC failure.
#[derive(Debug, Clone)]
pub struct ProviderModelCommitmentAuth {
    pub provider_pubkey: OtsPublicKey,
    pub chain_id: u64,
    pub signature: OtsSignature,
}

/// Confidential Blind-Compute Fair-Exchange Escrow over `(N - 1)`-of-`N` SPDZ.
pub struct BlindComputeEscrow {
    pub escrow_id: u64,
    pub buyer_addr: [u8; 32],
    pub provider_addr: [u8; 32],
    pub payment_amount: u64,
    /// Slashable provider collateral bond (`>= required_provider_bond(payment_amount)` for
    /// provider-authenticated escrows, `H-12`), burned to protocol treasury on `AbortedProviderModelTamper`.
    pub provider_bond: u64,
    pub deadline_epoch: u64,
    pub state: EscrowState,
    buyer_inputs: Vec<AuthValue>,
    buyer_inputs_verified_at_lock: bool,
    model_commitment_verified_at_lock: bool,
    /// `true` ONLY when `committed_weights` and `committed_bias` were accompanied by a verified
    /// non-repudiable `provider_addr` WOTS+ signature binding `(escrow_id, spdz_epoch_fingerprint)`
    /// (`H-13`).
    provider_model_commitment_authenticated: bool,
    locked_spdz_epoch_fingerprint: Option<[u8; 32]>,
    committed_weights: Option<Vec<AuthValue>>,
    committed_bias: Option<AuthValue>,
}

/// Outcome returned by single-step [`BlindComputeEscrow::lock_verified`] and
/// [`BlindComputeEscrow::lock_verified_authenticated`] (`M-09`).
///
/// Retains the bonded [`BlindComputeEscrow`] in [`EscrowState::AbortedBuyerInputTamper`]
/// whenever buyer MAC tampering taints the shared SPDZ epoch so the caller can immediately
/// execute [`BlindComputeEscrow::slash_buyer_tamper_bond`] (never dropping the bonded escrow
/// on error and re-opening zero-cost SPDZ epoch tainting DoS).
pub enum VerifiedEscrowLock {
    /// Escrow locked and all inputs + model commitments passed zero-leak blinded SPDZ MAC checks.
    Verified(BlindComputeEscrow),
    /// Buyer supplied MAC-tampered inputs or unauthenticated model shares; the shared SPDZ epoch
    /// is tainted and `escrow` is retained in `EscrowState::AbortedBuyerInputTamper` for immediate
    /// bond slashing via `escrow.slash_buyer_tamper_bond(&provider_addr)`.
    BuyerTamperSlashable {
        escrow: BlindComputeEscrow,
        penalty_slashed: u64,
        buyer_refund_after_deadline: u64,
        blame: BlameCertificate,
    },
    /// HIGH-05: Provider supplied MAC-tampered authenticated model shares; the shared SPDZ epoch
    /// is tainted and `escrow` is retained in `EscrowState::AbortedProviderModelTamper` for
    /// immediate `provider_bond` slashing via `escrow.refund_after_abort(&buyer_addr)`.
    ProviderTamperSlashable {
        escrow: BlindComputeEscrow,
        buyer_refund: u64,
        provider_bond_slashed: u64,
        blame: BlameCertificate,
    },
}

impl std::fmt::Debug for VerifiedEscrowLock {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Verified(esc) => f
                .debug_struct("VerifiedEscrowLock::Verified")
                .field("escrow_id", &esc.escrow_id)
                .field("state", &esc.state)
                .finish(),
            Self::BuyerTamperSlashable {
                escrow,
                penalty_slashed,
                buyer_refund_after_deadline,
                blame,
            } => f
                .debug_struct("VerifiedEscrowLock::BuyerTamperSlashable")
                .field("escrow_id", &escrow.escrow_id)
                .field("state", &escrow.state)
                .field("penalty_slashed", penalty_slashed)
                .field("buyer_refund_after_deadline", buyer_refund_after_deadline)
                .field("blame", blame)
                .finish(),
            Self::ProviderTamperSlashable {
                escrow,
                buyer_refund,
                provider_bond_slashed,
                blame,
            } => f
                .debug_struct("VerifiedEscrowLock::ProviderTamperSlashable")
                .field("escrow_id", &escrow.escrow_id)
                .field("state", &escrow.state)
                .field("buyer_refund", buyer_refund)
                .field("provider_bond_slashed", provider_bond_slashed)
                .field("blame", blame)
                .finish(),
        }
    }
}

impl VerifiedEscrowLock {
    /// Unwrap a verified escrow, returning `Err(BlindEscrowError::BuyerInputTamperSlashed)` or
    /// `Err(BlindEscrowError::ProviderModelTamperAborted)` if locked inputs failed MAC verification.
    pub fn into_verified(self) -> Result<BlindComputeEscrow, BlindEscrowError> {
        match self {
            Self::Verified(esc) => Ok(esc),
            Self::BuyerTamperSlashable {
                escrow,
                penalty_slashed,
                buyer_refund_after_deadline,
                blame,
            } => Err(BlindEscrowError::BuyerInputTamperSlashed {
                escrow_id: escrow.escrow_id,
                penalty_slashed,
                buyer_refund_after_deadline,
                blame,
            }),
            Self::ProviderTamperSlashable {
                escrow,
                buyer_refund,
                provider_bond_slashed,
                blame,
            } => Err(BlindEscrowError::ProviderModelTamperAborted {
                escrow_id: escrow.escrow_id,
                buyer_refund,
                provider_bond_slashed,
                blame,
            }),
        }
    }
}

/// Returns `true` when `cert` indicates validator equivocation OR external SPDZ epoch taint /
/// concurrent opening contention (`SPDZ_MAC_KEY_EPOCH_TAINTED` emitted for `EpochTainted`,
/// `ReceiptMismatch`, and `OpeningBusy`), which MUST abort penalty-free
/// (`EscrowState::AbortedMacTamper`, 100% buyer refund) and NEVER slash an innocent buyer (`H-13`).
#[inline]
fn is_non_buyer_mac_abort(cert: &BlameCertificate) -> bool {
    matches!(
        cert.reason,
        vernam_rs::spdz_mpc::CheaterReason::CommitmentOpeningMismatch
            | vernam_rs::spdz_mpc::CheaterReason::PairwiseItMacMismatch
            | vernam_rs::spdz_mpc::CheaterReason::MissingPartyShare
    ) || cert.transcript_bytes.as_slice() == b"SPDZ_MAC_KEY_EPOCH_TAINTED"
}

impl BlindComputeEscrow {
    /// Compute the deterministic buyer griefing penalty (`BUYER_TAMPER_PENALTY_BPS`, min 1, max
    /// `payment_amount`) for a given `payment_amount` (`H-12`).
    #[inline]
    pub const fn required_provider_bond(payment_amount: u64) -> u64 {
        let penalty = ((payment_amount as u128 * BUYER_TAMPER_PENALTY_BPS as u128) / 10_000) as u64;
        if penalty == 0 {
            if payment_amount == 0 { 0 } else { 1 }
        } else if penalty > payment_amount {
            payment_amount
        } else {
            penalty
        }
    }

    /// Compute the canonical domain-separated digest of a provider model commitment bound to
    /// `(chain_id, escrow_id, buyer_addr, provider_addr, payment_amount, provider_bond,
    /// deadline_epoch, spdz_epoch_fingerprint, committed_weights, committed_bias)` (`H-13`, `LOW-04`, `H-14`, `H-12`).
    #[allow(clippy::too_many_arguments)]
    pub fn compute_model_commitment_digest(
        chain_id: u64,
        escrow_id: u64,
        buyer_addr: &[u8; 32],
        provider_addr: &[u8; 32],
        payment_amount: u64,
        provider_bond: u64,
        deadline_epoch: u64,
        spdz_epoch_fingerprint: &[u8; 32],
        committed_weights: &[AuthValue],
        committed_bias: &AuthValue,
    ) -> [u8; 32] {
        let mut h = vernam_rs::keccak::Sha3_256::new();
        h.update(b"VRNM_BCE_MODEL_COMMIT_V4");
        h.update(&chain_id.to_le_bytes());
        h.update(&escrow_id.to_le_bytes());
        h.update(buyer_addr);
        h.update(provider_addr);
        h.update(&payment_amount.to_le_bytes());
        h.update(&provider_bond.to_le_bytes());
        h.update(&deadline_epoch.to_le_bytes());
        h.update(spdz_epoch_fingerprint);
        h.update(&(committed_weights.len() as u64).to_le_bytes());
        for w in committed_weights {
            h.update(&(w.len() as u32).to_le_bytes());
            for s in w.shares() {
                h.update(&s.party_id.to_le_bytes());
                h.update(&s.value.to_le_bytes());
                h.update(&s.mac.to_le_bytes());
            }
        }
        h.update(&(committed_bias.len() as u32).to_le_bytes());
        for s in committed_bias.shares() {
            h.update(&s.party_id.to_le_bytes());
            h.update(&s.value.to_le_bytes());
            h.update(&s.mac.to_le_bytes());
        }
        h.finalize()
    }

    /// Sign a provider model commitment `(committed_weights, committed_bias)` bound to the full
    /// commercial terms `(chain_id, escrow_id, buyer_addr, payment_amount, provider_bond, deadline_epoch)`
    /// using a crash-safe WAL-burned [`vernam_rs::vernam_persist::OneTimeOtsLeaf`] (`H-14`, `H-12`).
    #[allow(clippy::too_many_arguments)]
    pub fn sign_model_commitment_with_verified_leaf(
        provider_tree: &OtsMerkleTree,
        provider_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        escrow_id: u64,
        buyer_addr: &[u8; 32],
        payment_amount: u64,
        provider_bond: u64,
        deadline_epoch: u64,
        engine: &SpdzProtocolEngine,
        committed_weights: &[AuthValue],
        committed_bias: &AuthValue,
    ) -> Result<ProviderModelCommitmentAuth, BlindEscrowError> {
        let provider_pubkey = provider_tree.public_key();
        let fp = Self::compute_spdz_epoch_fingerprint(engine);
        let digest = Self::compute_model_commitment_digest(
            chain_id,
            escrow_id,
            buyer_addr,
            &provider_pubkey.root,
            payment_amount,
            provider_bond,
            deadline_epoch,
            &fp,
            committed_weights,
            committed_bias,
        );
        let signature = provider_tree
            .sign_with_verified_leaf(provider_seed, leaf, TxDomain::Shielded, chain_id, &digest)
            .map_err(|_| {
                BlindEscrowError::InvalidParameters("failed to sign provider model commitment")
            })?;
        Ok(ProviderModelCommitmentAuth {
            provider_pubkey,
            chain_id,
            signature,
        })
    }

    /// Sign a provider model commitment `(committed_weights, committed_bias)` bound to
    /// `(chain_id, escrow_id, buyer_addr, payment_amount, provider_bond, deadline_epoch, spdz_epoch_fingerprint)`
    /// using the provider's WOTS+ Merkle tree (`H-13`, `LOW-04`, `H-14`, `H-12`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn sign_model_commitment(
        provider_tree: &OtsMerkleTree,
        provider_seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        escrow_id: u64,
        buyer_addr: &[u8; 32],
        payment_amount: u64,
        provider_bond: u64,
        deadline_epoch: u64,
        engine: &SpdzProtocolEngine,
        committed_weights: &[AuthValue],
        committed_bias: &AuthValue,
    ) -> Result<ProviderModelCommitmentAuth, BlindEscrowError> {
        let provider_pubkey = provider_tree.public_key();
        let fp = Self::compute_spdz_epoch_fingerprint(engine);
        let digest = Self::compute_model_commitment_digest(
            chain_id,
            escrow_id,
            buyer_addr,
            &provider_pubkey.root,
            payment_amount,
            provider_bond,
            deadline_epoch,
            &fp,
            committed_weights,
            committed_bias,
        );
        let signature = provider_tree
            .sign_leaf_raw(provider_seed, leaf_index, TxDomain::Shielded, chain_id, &digest)
            .map_err(|_| {
                BlindEscrowError::InvalidParameters("failed to sign provider model commitment")
            })?;
        Ok(ProviderModelCommitmentAuth {
            provider_pubkey,
            chain_id,
            signature,
        })
    }

    /// Verify a provider's non-repudiable WOTS+ model-commitment signature strictly bound to
    /// `(expected_chain_id, escrow_id, buyer_addr, provider_addr, payment_amount, provider_bond, deadline_epoch)` (`H-14`, `H-12`).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_provider_model_commitment_auth(
        expected_chain_id: u64,
        escrow_id: u64,
        buyer_addr: &[u8; 32],
        provider_addr: &[u8; 32],
        payment_amount: u64,
        provider_bond: u64,
        deadline_epoch: u64,
        spdz_epoch_fingerprint: &[u8; 32],
        committed_weights: &[AuthValue],
        committed_bias: &AuthValue,
        auth: &ProviderModelCommitmentAuth,
    ) -> Result<(), BlindEscrowError> {
        if auth.chain_id != expected_chain_id
            || !vernam_rs::keccak::ct_eq_32(&auth.provider_pubkey.root, provider_addr)
        {
            return Err(BlindEscrowError::UnauthorizedCaller);
        }
        let digest = Self::compute_model_commitment_digest(
            expected_chain_id,
            escrow_id,
            buyer_addr,
            provider_addr,
            payment_amount,
            provider_bond,
            deadline_epoch,
            spdz_epoch_fingerprint,
            committed_weights,
            committed_bias,
        );
        verify_ots_signature(
            &auth.provider_pubkey,
            TxDomain::Shielded,
            expected_chain_id,
            &digest,
            &auth.signature,
        )
        .map_err(|_| BlindEscrowError::UnauthorizedCaller)
    }

    /// Whether this escrow's model commitment carries a verified provider WOTS+ signature (`H-13`).
    #[inline]
    pub fn is_provider_model_authenticated(&self) -> bool {
        self.provider_model_commitment_authenticated
    }

    /// Return a deterministic, cross-process, consensus-agreed 256-bit public SPDZ epoch
    /// identifier derived strictly from public consensus epoch and committee metadata
    /// (`latch.shard_id()`, `latch.epoch_id()`, `config.num_parties`, `config.range_bits`) (`H-11`, `MED-16`).
    ///
    /// Security invariants:
    /// - NEVER reads or hashes secret `alpha_share()` values, so even `N - 1` colluding parties
    ///   with unbounded quantum compute learn strictly 0 bits about the honest party's MAC key.
    /// - NEVER depends on process-local heap pointers (`Arc::as_ptr`) or ephemeral RNG, so
    ///   providers, validators across hosts, and restarted nodes ALWAYS compute the exact same ID.
    pub fn compute_spdz_epoch_fingerprint(engine: &SpdzProtocolEngine) -> [u8; 32] {
        let latch = engine.shared_latch();
        let cfg = engine.config();
        let mut preimage = [0u8; 26];
        preimage[0..2].copy_from_slice(&latch.shard_id().to_le_bytes());
        preimage[2..10].copy_from_slice(&latch.epoch_id().to_le_bytes());
        preimage[10..18].copy_from_slice(&(cfg.num_parties as u64).to_le_bytes());
        preimage[18..26].copy_from_slice(&(cfg.range_bits as u64).to_le_bytes());
        vernam_rs::keccak::sha3_256_domain(b"VRNM_BCE_SPDZ_EPOCH_ID_V3", &preimage)
    }

    /// Return the bound SPDZ MAC-key epoch fingerprint recorded when this escrow was locked.
    #[inline]
    pub fn spdz_epoch_fingerprint(&self) -> Option<[u8; 32]> {
        self.locked_spdz_epoch_fingerprint
    }

    /// Internal escrow lock constructor (private, H-20: every public constructor requires a
    /// binding model commitment via [`Self::lock_bonded`] or [`Self::lock_verified`]
    /// so uncommitted escrows can never be hijacked by a malicious provider).
    fn lock_inner(
        escrow_id: u64,
        buyer_addr: [u8; 32],
        provider_addr: [u8; 32],
        payment_amount: u64,
        deadline_epoch: u64,
        buyer_inputs: Vec<AuthValue>,
    ) -> Result<Self, BlindEscrowError> {
        if payment_amount < MIN_ESCROW_PAYMENT_VERN || buyer_inputs.is_empty() {
            return Err(BlindEscrowError::InvalidParameters(
                "payment_amount must be >= MIN_ESCROW_PAYMENT_VERN and buyer_inputs non-empty",
            ));
        }
        // H-12: Reject self-escrows (`buyer_addr == provider_addr`) so an attacker can never
        // recycle griefing penalties back to themselves while tainting shared SPDZ epochs.
        if vernam_rs::keccak::ct_eq_32(&buyer_addr, &provider_addr) {
            return Err(BlindEscrowError::InvalidParameters(
                "buyer_addr and provider_addr must be distinct (self-escrow prohibited)",
            ));
        }
        if deadline_epoch == 0 || deadline_epoch == u64::MAX {
            return Err(BlindEscrowError::InvalidParameters(
                "deadline_epoch must be in 1..u64::MAX",
            ));
        }
        Ok(Self {
            escrow_id,
            buyer_addr,
            provider_addr,
            payment_amount,
            provider_bond: 0,
            deadline_epoch,
            state: EscrowState::Locked,
            buyer_inputs,
            buyer_inputs_verified_at_lock: false,
            model_commitment_verified_at_lock: false,
            provider_model_commitment_authenticated: false,
            locked_spdz_epoch_fingerprint: None,
            committed_weights: None,
            committed_bias: None,
        })
    }

    /// Validate structural share-count and canonical `< PRIME_P` bounds for buyer-supplied
    /// `committed_weights` and `committed_bias` against `expected_parties` (H-16).
    fn validate_model_commitment_structure(
        expected_parties: usize,
        expected_dim: usize,
        committed_weights: &[AuthValue],
        committed_bias: &AuthValue,
    ) -> Result<(), BlindEscrowError> {
        if committed_weights.len() != expected_dim {
            return Err(BlindEscrowError::InvalidParameters(
                "committed_weights dimension mismatch",
            ));
        }
        if committed_bias.len() != expected_parties {
            return Err(BlindEscrowError::InvalidParameters(
                "committed_bias party share count mismatch",
            ));
        }
        for (i, s) in committed_bias.shares().iter().enumerate() {
            if s.party_id as usize != i || s.value >= PRIME_P || s.mac >= PRIME_P {
                return Err(BlindEscrowError::InvalidParameters(
                    "committed_bias contains invalid party_id or non-canonical share",
                ));
            }
        }
        for w in committed_weights {
            if w.len() != expected_parties {
                return Err(BlindEscrowError::InvalidParameters(
                    "committed_weights party share count mismatch",
                ));
            }
            for (i, s) in w.shares().iter().enumerate() {
                if s.party_id as usize != i || s.value >= PRIME_P || s.mac >= PRIME_P {
                    return Err(BlindEscrowError::InvalidParameters(
                        "committed_weights contains invalid party_id or non-canonical share",
                    ));
                }
            }
        }
        if committed_weights
            .iter()
            .all(|w| w.shares().iter().all(|s| s.value == 0))
        {
            return Err(BlindEscrowError::InvalidParameters(
                "committed_weights cannot be trivially all-zero",
            ));
        }
        Ok(())
    }

    /// Validate share count, sequential `party_id`, and canonical `< PRIME_P` bounds for a single
    /// [`AuthValue`] (L-13).
    fn validate_auth_value_structure(
        expected_parties: usize,
        val: &AuthValue,
        err_msg: &'static str,
    ) -> Result<(), BlindEscrowError> {
        if expected_parties == 0 || val.len() != expected_parties {
            return Err(BlindEscrowError::InvalidParameters(err_msg));
        }
        for (i, s) in val.shares().iter().enumerate() {
            if s.party_id as usize != i || s.value >= PRIME_P || s.mac >= PRIME_P {
                return Err(BlindEscrowError::InvalidParameters(err_msg));
            }
        }
        Ok(())
    }

    /// Validate structural share-count and canonical `< PRIME_P` bounds for `buyer_inputs` (M-13).
    fn validate_buyer_inputs_structure(
        expected_parties: usize,
        buyer_inputs: &[AuthValue],
    ) -> Result<(), BlindEscrowError> {
        if buyer_inputs.is_empty() || expected_parties == 0 {
            return Err(BlindEscrowError::InvalidParameters(
                "buyer_inputs must be non-empty with > 0 parties",
            ));
        }
        for bi in buyer_inputs {
            if bi.len() != expected_parties {
                return Err(BlindEscrowError::InvalidParameters(
                    "buyer_inputs party share count mismatch",
                ));
            }
            for (i, s) in bi.shares().iter().enumerate() {
                if s.party_id as usize != i || s.value >= PRIME_P || s.mac >= PRIME_P {
                    return Err(BlindEscrowError::InvalidParameters(
                        "buyer_inputs contains invalid party_id or non-canonical share",
                    ));
                }
            }
        }
        Ok(())
    }

    /// Phase 1 of bonded blind-compute escrow (H-21): structurally validate and lock buyer funds
    /// on-chain FIRST without running any `open_and_mac_check` on the shared `SpdzProtocolEngine`.
    ///
    /// Callers MUST lock the returned `BlindComputeEscrow` into on-chain state BEFORE invoking
    /// [`Self::verify_locked_inputs`] or [`Self::execute_and_settle`], guaranteeing that any
    /// buyer-supplied SPDZ MAC tamper always incurs the [`BUYER_TAMPER_PENALTY_BPS`] bond slash
    /// instead of zero-cost shared-epoch tainting DoS.
    #[allow(clippy::too_many_arguments)]
    pub fn lock_bonded(
        escrow_id: u64,
        buyer_addr: [u8; 32],
        provider_addr: [u8; 32],
        payment_amount: u64,
        deadline_epoch: u64,
        buyer_inputs: Vec<AuthValue>,
        committed_weights: Vec<AuthValue>,
        committed_bias: AuthValue,
        engine: &SpdzProtocolEngine,
    ) -> Result<Self, BlindEscrowError> {
        if engine.is_tainted() {
            return Err(BlindEscrowError::Spdz(SpdzError::InvalidParameters(
                "SPDZ engine epoch is tainted after a prior MAC abort",
            )));
        }
        Self::validate_buyer_inputs_structure(engine.num_parties(), &buyer_inputs)?;
        Self::validate_model_commitment_structure(
            engine.num_parties(),
            buyer_inputs.len(),
            &committed_weights,
            &committed_bias,
        )?;
        let mut esc = Self::lock_with_model_commitment(
            escrow_id,
            buyer_addr,
            provider_addr,
            payment_amount,
            deadline_epoch,
            buyer_inputs,
            committed_weights,
            committed_bias,
        )?;
        // H-17: Bind escrow to the active SPDZ MAC-key epoch fingerprint at lock time.
        esc.locked_spdz_epoch_fingerprint = Some(Self::compute_spdz_epoch_fingerprint(engine));
        Ok(esc)
    }

    /// Phase 1 of provider-authenticated bonded blind-compute escrow (`H-13`, `H-21`, `LOW-04`, `H-12`):
    /// verifies a non-repudiable `provider_addr` WOTS+ signature binding `(expected_chain_id,
    /// escrow_id, buyer_addr, provider_addr, payment_amount, provider_bond, deadline_epoch,
    /// spdz_epoch_fingerprint, committed_weights, committed_bias)` AND enforces slashable
    /// `provider_bond >= required_provider_bond(payment_amount)` BEFORE locking funds or touching
    /// the shared SPDZ engine.
    #[allow(clippy::too_many_arguments)]
    pub fn lock_bonded_authenticated(
        expected_chain_id: u64,
        escrow_id: u64,
        buyer_addr: [u8; 32],
        provider_addr: [u8; 32],
        payment_amount: u64,
        provider_bond: u64,
        deadline_epoch: u64,
        buyer_inputs: Vec<AuthValue>,
        committed_weights: Vec<AuthValue>,
        committed_bias: AuthValue,
        provider_auth: &ProviderModelCommitmentAuth,
        engine: &SpdzProtocolEngine,
    ) -> Result<Self, BlindEscrowError> {
        if engine.is_tainted() {
            return Err(BlindEscrowError::Spdz(SpdzError::InvalidParameters(
                "SPDZ engine epoch is tainted after a prior MAC abort",
            )));
        }
        Self::validate_buyer_inputs_structure(engine.num_parties(), &buyer_inputs)?;
        Self::validate_model_commitment_structure(
            engine.num_parties(),
            buyer_inputs.len(),
            &committed_weights,
            &committed_bias,
        )?;
        let fp = Self::compute_spdz_epoch_fingerprint(engine);
        Self::verify_provider_model_commitment_auth(
            expected_chain_id,
            escrow_id,
            &buyer_addr,
            &provider_addr,
            payment_amount,
            provider_bond,
            deadline_epoch,
            &fp,
            &committed_weights,
            &committed_bias,
            provider_auth,
        )?;
        let min_bond = Self::required_provider_bond(payment_amount);
        if provider_bond < min_bond {
            return Err(BlindEscrowError::InvalidParameters(
                "provider_bond must be >= buyer tamper penalty (required_provider_bond)",
            ));
        }
        let mut esc = Self::lock_bonded(
            escrow_id,
            buyer_addr,
            provider_addr,
            payment_amount,
            deadline_epoch,
            buyer_inputs,
            committed_weights,
            committed_bias,
            engine,
        )?;
        esc.provider_bond = provider_bond;
        esc.provider_model_commitment_authenticated = true;
        Ok(esc)
    }

    /// Lock escrow bond on-chain with a verified provider WOTS+ model commitment signature and
    /// slashable `provider_bond` (`H-13`, `LOW-04`, `H-14`, `H-12`) AND execute zero-leak blinded
    /// SPDZ MAC verification on all locked inputs and commitments, returning [`VerifiedEscrowLock`]
    /// so a buyer-tampered escrow is ALWAYS retained for immediate bond slashing (`M-09`).
    #[allow(clippy::too_many_arguments)]
    pub fn lock_verified_authenticated<C: SpdzCommitmentScheme>(
        expected_chain_id: u64,
        escrow_id: u64,
        session_id: u64,
        buyer_addr: [u8; 32],
        provider_addr: [u8; 32],
        payment_amount: u64,
        provider_bond: u64,
        deadline_epoch: u64,
        buyer_inputs: Vec<AuthValue>,
        committed_weights: Vec<AuthValue>,
        committed_bias: AuthValue,
        provider_auth: &ProviderModelCommitmentAuth,
        engine: &SpdzProtocolEngine,
        commit_scheme: &C,
    ) -> Result<VerifiedEscrowLock, BlindEscrowError> {
        let mut esc = Self::lock_bonded_authenticated(
            expected_chain_id,
            escrow_id,
            buyer_addr,
            provider_addr,
            payment_amount,
            provider_bond,
            deadline_epoch,
            buyer_inputs,
            committed_weights,
            committed_bias,
            provider_auth,
            engine,
        )?;
        match esc.verify_locked_inputs(session_id, engine, commit_scheme) {
            Ok(()) => Ok(VerifiedEscrowLock::Verified(esc)),
            Err(BlindEscrowError::BuyerInputTamperSlashed {
                penalty_slashed,
                buyer_refund_after_deadline,
                blame,
                ..
            }) => Ok(VerifiedEscrowLock::BuyerTamperSlashable {
                escrow: esc,
                penalty_slashed,
                buyer_refund_after_deadline,
                blame,
            }),
            Err(BlindEscrowError::ProviderModelTamperAborted {
                buyer_refund,
                provider_bond_slashed,
                blame,
                ..
            }) => Ok(VerifiedEscrowLock::ProviderTamperSlashable {
                escrow: esc,
                buyer_refund,
                provider_bond_slashed,
                blame,
            }),
            Err(e) => Err(e),
        }
    }

    /// Compute the deterministic buyer griefing penalty (`BUYER_TAMPER_PENALTY_BPS`, min 1, max
    /// `payment_amount`) burned to protocol treasury upon `EscrowState::AbortedBuyerInputTamper` (`H-12`).
    #[inline]
    pub fn buyer_tamper_penalty_amount(&self) -> u64 {
        Self::required_provider_bond(self.payment_amount)
    }

    /// Phase 2 of bonded blind-compute escrow (H-21): execute zero-leak blinded SPDZ MAC
    /// verification on ALL locked `buyer_inputs`, `committed_weights`, and `committed_bias`
    /// AFTER buyer funds are locked on-chain.
    ///
    /// On buyer MAC tampering (not validator equivocation), transitions `self.state` to
    /// [`EscrowState::AbortedBuyerInputTamper`] and returns
    /// [`BlindEscrowError::BuyerInputTamperSlashed`] with the exact slashed bond amount so the
    /// provider can immediately collect the penalty via [`Self::slash_buyer_tamper_bond`] (or the
    /// buyer reclaims only the remainder after `deadline_epoch` via [`Self::claim_timeout_refund`]).
    pub fn verify_locked_inputs<C: SpdzCommitmentScheme>(
        &mut self,
        session_id: u64,
        engine: &SpdzProtocolEngine,
        commit_scheme: &C,
    ) -> Result<(), BlindEscrowError> {
        if engine.is_tainted() {
            return Err(BlindEscrowError::Spdz(SpdzError::InvalidParameters(
                "SPDZ engine epoch is tainted after a prior MAC abort",
            )));
        }
        if self.state != EscrowState::Locked {
            return Err(BlindEscrowError::AlreadySettled(self.state));
        }
        // H-17: Reject cross-epoch SPDZ engine rotation BEFORE running any `open_and_mac_check`,
        // aborting penalty-free (100% buyer refund, zero engine taint) instead of slashing the buyer.
        if let Some(expected_fp) = self.locked_spdz_epoch_fingerprint {
            let current_fp = Self::compute_spdz_epoch_fingerprint(engine);
            if !vernam_rs::keccak::ct_eq_32(&expected_fp, &current_fp) {
                self.state = EscrowState::AbortedMacTamper;
                return Err(BlindEscrowError::SpdzEpochMismatch);
            }
        }
        Self::validate_buyer_inputs_structure(engine.num_parties(), &self.buyer_inputs)?;
        let (cw, cb) = match (&self.committed_weights, &self.committed_bias) {
            (Some(w), Some(b)) => (w, b),
            _ => {
                return Err(BlindEscrowError::InvalidParameters(
                    "model commitment required for verify_locked_inputs",
                ));
            }
        };
        Self::validate_model_commitment_structure(
            engine.num_parties(),
            self.buyer_inputs.len(),
            cw,
            cb,
        )?;

        let mut step: u32 = 0;
        let base_sid =
            session_id ^ self.escrow_id.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ SID_PHASE_LOCK;
        // H-11: Verify `buyer_inputs` and provider model commitments (`cw`, `cb`) in SEPARATE
        // loops so a poisoned provider model commitment can NEVER be misattributed to
        // `AbortedBuyerInputTamper` to steal 20% of the honest buyer's escrowed funds!
        for target in &self.buyer_inputs {
            let sid = vernam_rs::spdz_mpc::derive_sub_session_id(base_sid, b"ESCLOCK1", step, 0);
            step = step.wrapping_add(1);
            let mut r_mask = random_field_elem();
            let r_auth = engine.deal_secret(r_mask)?;
            zeroize_u128(&mut r_mask);
            let masked = target.add(&r_auth)?;
            if let Err(cert) = engine.open_and_mac_check(sid, &masked, commit_scheme) {
                if is_non_buyer_mac_abort(&cert) {
                    self.state = EscrowState::AbortedMacTamper;
                    return Err(BlindEscrowError::Blame(cert));
                }
                self.state = EscrowState::AbortedBuyerInputTamper;
                let penalty = self.buyer_tamper_penalty_amount();
                return Err(BlindEscrowError::BuyerInputTamperSlashed {
                    escrow_id: self.escrow_id,
                    penalty_slashed: penalty,
                    buyer_refund_after_deadline: self.payment_amount - penalty,
                    blame: cert,
                });
            }
        }
        for target in cw.iter().chain(std::iter::once(cb)) {
            let sid = vernam_rs::spdz_mpc::derive_sub_session_id(base_sid, b"ESCLOCK1", step, 0);
            step = step.wrapping_add(1);
            let mut r_mask = random_field_elem();
            let r_auth = engine.deal_secret(r_mask)?;
            zeroize_u128(&mut r_mask);
            let masked = target.add(&r_auth)?;
            if let Err(cert) = engine.open_and_mac_check(sid, &masked, commit_scheme) {
                if is_non_buyer_mac_abort(&cert) {
                    self.state = EscrowState::AbortedMacTamper;
                    return Err(BlindEscrowError::Blame(cert));
                }
                // H-13: Only attribute a loop-2 MAC failure to `AbortedProviderModelTamper`
                // (100% penalty-free buyer refund) when `provider_addr` non-repudiably signed
                // `committed_weights` and `committed_bias` for `(escrow_id, spdz_epoch_fingerprint)`.
                // Without provider authentication, the buyer supplied unauthenticated tampered
                // shares and MUST forfeit `BUYER_TAMPER_PENALTY_BPS` to prevent zero-cost SPDZ
                // epoch tainting DoS!
                if self.provider_model_commitment_authenticated {
                    self.state = EscrowState::AbortedProviderModelTamper;
                    return Err(BlindEscrowError::ProviderModelTamperAborted {
                        escrow_id: self.escrow_id,
                        buyer_refund: self.payment_amount,
                        provider_bond_slashed: self.provider_bond,
                        blame: cert,
                    });
                }
                self.state = EscrowState::AbortedBuyerInputTamper;
                let penalty = self.buyer_tamper_penalty_amount();
                return Err(BlindEscrowError::BuyerInputTamperSlashed {
                    escrow_id: self.escrow_id,
                    penalty_slashed: penalty,
                    buyer_refund_after_deadline: self.payment_amount - penalty,
                    blame: cert,
                });
            }
        }
        self.buyer_inputs_verified_at_lock = true;
        self.model_commitment_verified_at_lock = true;
        Ok(())
    }

    /// Immediately settle a buyer-tampered escrow (`EscrowState::AbortedBuyerInputTamper`),
    /// burning/routing [`BUYER_TAMPER_PENALTY_BPS`] to protocol treasury (NEVER to `provider_addr`,
    /// eliminating colluding/self-escrow zero-cost SPDZ tainting, `H-12`), refunding the innocent
    /// provider's `provider_bond`, and returning the remainder to `buyer_addr` (`H-21`, `H-12`).
    pub fn slash_buyer_tamper_bond(
        &mut self,
        caller_addr: &[u8; 32],
    ) -> Result<BlindEscrowOutcome, BlindEscrowError> {
        if !vernam_rs::keccak::ct_eq_32(caller_addr, &self.provider_addr) {
            return Err(BlindEscrowError::UnauthorizedCaller);
        }
        if self.state != EscrowState::AbortedBuyerInputTamper {
            return Err(BlindEscrowError::AlreadySettled(self.state));
        }
        let penalty = self.buyer_tamper_penalty_amount();
        self.state = EscrowState::RefundedTimeout;
        Ok(BlindEscrowOutcome {
            escrow_id: self.escrow_id,
            state: EscrowState::RefundedTimeout,
            provider_payout: 0,
            buyer_refund: self.payment_amount - penalty,
            provider_bond_refund: self.provider_bond,
            treasury_slash_burned: penalty,
            verified_output_shares: None,
        })
    }

    /// Lock escrow bond on-chain first via [`Self::lock_bonded`] AND execute zero-leak blinded
    /// SPDZ MAC verification on ALL `buyer_inputs`, `committed_weights`, and `committed_bias`
    /// via [`Self::verify_locked_inputs`] (closing H-16, H-17, H-18, H-21, M-09, M-10, M-13).
    ///
    /// Returns [`VerifiedEscrowLock::BuyerTamperSlashable`] retaining the bonded escrow on buyer
    /// MAC tamper so callers can immediately execute [`Self::slash_buyer_tamper_bond`] (`M-09`).
    #[allow(clippy::too_many_arguments)]
    pub fn lock_verified<C: SpdzCommitmentScheme>(
        escrow_id: u64,
        session_id: u64,
        buyer_addr: [u8; 32],
        provider_addr: [u8; 32],
        payment_amount: u64,
        deadline_epoch: u64,
        buyer_inputs: Vec<AuthValue>,
        committed_weights: Vec<AuthValue>,
        committed_bias: AuthValue,
        engine: &SpdzProtocolEngine,
        commit_scheme: &C,
    ) -> Result<VerifiedEscrowLock, BlindEscrowError> {
        if engine.is_tainted() {
            return Err(BlindEscrowError::Spdz(SpdzError::InvalidParameters(
                "SPDZ engine epoch is tainted after a prior MAC abort",
            )));
        }
        Self::validate_buyer_inputs_structure(engine.num_parties(), &buyer_inputs)?;
        Self::validate_model_commitment_structure(
            engine.num_parties(),
            buyer_inputs.len(),
            &committed_weights,
            &committed_bias,
        )?;
        let mut esc = Self::lock_bonded(
            escrow_id,
            buyer_addr,
            provider_addr,
            payment_amount,
            deadline_epoch,
            buyer_inputs,
            committed_weights,
            committed_bias,
            engine,
        )?;
        match esc.verify_locked_inputs(session_id, engine, commit_scheme) {
            Ok(()) => Ok(VerifiedEscrowLock::Verified(esc)),
            Err(BlindEscrowError::BuyerInputTamperSlashed {
                penalty_slashed,
                buyer_refund_after_deadline,
                blame,
                ..
            }) => Ok(VerifiedEscrowLock::BuyerTamperSlashable {
                escrow: esc,
                penalty_slashed,
                buyer_refund_after_deadline,
                blame,
            }),
            Err(BlindEscrowError::ProviderModelTamperAborted {
                buyer_refund,
                provider_bond_slashed,
                blame,
                ..
            }) => Ok(VerifiedEscrowLock::ProviderTamperSlashable {
                escrow: esc,
                buyer_refund,
                provider_bond_slashed,
                blame,
            }),
            Err(e) => Err(e),
        }
    }

    /// Internal escrow lock helper binding model commitment (privatized for M-13 so external
    /// callers MUST use [`Self::lock_verified`] with upfront SPDZ MAC verification).
    #[allow(clippy::too_many_arguments)]
    fn lock_with_model_commitment(
        escrow_id: u64,
        buyer_addr: [u8; 32],
        provider_addr: [u8; 32],
        payment_amount: u64,
        deadline_epoch: u64,
        buyer_inputs: Vec<AuthValue>,
        committed_weights: Vec<AuthValue>,
        committed_bias: AuthValue,
    ) -> Result<Self, BlindEscrowError> {
        let Some(first_in) = buyer_inputs.first() else {
            return Err(BlindEscrowError::InvalidParameters(
                "buyer_inputs cannot be empty",
            ));
        };
        let expected_parties = first_in.len();
        Self::validate_buyer_inputs_structure(expected_parties, &buyer_inputs)?;
        Self::validate_model_commitment_structure(
            expected_parties,
            buyer_inputs.len(),
            &committed_weights,
            &committed_bias,
        )?;
        let mut esc = Self::lock_inner(
            escrow_id,
            buyer_addr,
            provider_addr,
            payment_amount,
            deadline_epoch,
            buyer_inputs,
        )?;
        esc.committed_weights = Some(committed_weights);
        esc.committed_bias = Some(committed_bias);
        Ok(esc)
    }

    #[inline]
    pub fn input_dim(&self) -> usize {
        self.buyer_inputs.len()
    }

    /// Execute oblivious SPDZ linear/inference verification:
    ///   `[y_actual] = [bias] + sum_{j=0}^{k-1} [weights[j]] * [buyer_inputs[j]] (mod P)`
    ///   `[err]      = [rho] * ([claimed_output] - [y_actual])` (where `rho != 0` is fresh random)
    ///
    /// Security invariants enforced (C-27, H-05, H-22):
    /// - Verifies bound model commitment (`provider_weights == committed_weights` and
    ///   `provider_bias == committed_bias`) via zero-leak RLC when committed.
    /// - Unconditionally rejects degenerate all-zero weight vectors (`w_0 == ... == w_{k-1} == 0`,
    ///   even when `provider_bias != 0`!) via zero-leak blinded RLC strictly over `provider_weights`
    ///   ONLY (H-05: prevents trivial constant-bias payment theft).
    /// - Runs independent zero-leak blinded SPDZ MAC checks on BOTH `provider_bias` and
    ///   `claimed_output` to eliminate additive MAC cancellation attacks!
    /// - On `AbortedMacTamper`, buyer can reclaim 100% of `payment_amount` via
    ///   [`Self::refund_after_abort`] or [`Self::claim_timeout_refund`].
    #[allow(clippy::too_many_arguments)]
    pub fn execute_and_settle<C: SpdzCommitmentScheme>(
        &mut self,
        caller_addr: &[u8; 32],
        session_id: u64,
        current_epoch: u64,
        engine: &SpdzProtocolEngine,
        provider_weights: &[AuthValue],
        provider_bias: &AuthValue,
        claimed_output: AuthValue,
        mut beaver_triples: Vec<AuthBeaverTriple>,
        commit_scheme: &C,
    ) -> Result<BlindEscrowOutcome, BlindEscrowError> {
        // H-20: Strictly authenticate `caller_addr == self.provider_addr` so a malicious buyer
        // or third party can NEVER submit bogus outputs to trigger early cancellation/griefing!
        if !vernam_rs::keccak::ct_eq_32(caller_addr, &self.provider_addr) {
            return Err(BlindEscrowError::UnauthorizedCaller);
        }
        if engine.is_tainted() {
            return Err(BlindEscrowError::Spdz(SpdzError::InvalidParameters(
                "SPDZ engine epoch is tainted after a prior MAC abort",
            )));
        }
        if self.state != EscrowState::Locked {
            return Err(BlindEscrowError::AlreadySettled(self.state));
        }
        // H-17: Reject cross-epoch SPDZ engine rotation BEFORE running any `open_and_mac_check`,
        // aborting penalty-free (100% buyer refund, zero engine taint).
        if let Some(expected_fp) = self.locked_spdz_epoch_fingerprint {
            let current_fp = Self::compute_spdz_epoch_fingerprint(engine);
            if !vernam_rs::keccak::ct_eq_32(&expected_fp, &current_fp) {
                self.state = EscrowState::AbortedMacTamper;
                return Err(BlindEscrowError::SpdzEpochMismatch);
            }
        }
        if current_epoch > self.deadline_epoch {
            return Err(BlindEscrowError::DeadlineExpired {
                current_epoch,
                deadline_epoch: self.deadline_epoch,
            });
        }
        let k = self.buyer_inputs.len();
        if provider_weights.len() != k {
            return Err(BlindEscrowError::InvalidParameters(
                "provider_weights dimension mismatch",
            ));
        }
        // L-13: Strictly validate party count, sequential party_id, and canonical `< PRIME_P`
        // bounds on `claimed_output`, `provider_bias`, and `provider_weights` BEFORE running any
        // SPDZ MAC check or popping any Beaver triples so unreduced shares can never settle!
        Self::validate_auth_value_structure(
            engine.num_parties(),
            &claimed_output,
            "claimed_output contains invalid party_id or non-canonical share",
        )?;
        Self::validate_auth_value_structure(
            engine.num_parties(),
            provider_bias,
            "provider_bias contains invalid party_id or non-canonical share",
        )?;
        for w in provider_weights {
            Self::validate_auth_value_structure(
                engine.num_parties(),
                w,
                "provider_weights contains invalid party_id or non-canonical share",
            )?;
        }
        // H-18: Strictly require a pre-committed model (`committed_weights` + `committed_bias`)
        // before executing so a provider can NEVER substitute identity weights `[1, 0, ...]` +
        // echoed input to steal escrowed funds!
        if self.committed_weights.is_none() || self.committed_bias.is_none() {
            return Err(BlindEscrowError::InvalidParameters(
                "model commitment (committed_weights and committed_bias) required before execution",
            ));
        }
        // M-10 / M-13: Mix `self.escrow_id` AND distinct `SID_PHASE_SETTLE` constant so
        // lock_verified and execute_and_settle never collide on commitment session IDs!
        let mut sid =
            session_id ^ self.escrow_id.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ SID_PHASE_SETTLE;

        // 0-pre. M-10, H-17 & H-16: Zero-leak blinded SPDZ MAC verification on EVERY
        //        `buyer_inputs[j]` AND buyer-supplied `committed_weights` / `committed_bias`
        //        STRICTLY BEFORE checking or popping ANY provider Beaver triple!
        for buyer_in in &self.buyer_inputs {
            let mut r_mask = random_field_elem();
            let r_auth = engine.deal_secret(r_mask)?;
            zeroize_u128(&mut r_mask);
            let masked = buyer_in.add(&r_auth)?;
            if let Err(cert) = engine.open_and_mac_check(sid, &masked, commit_scheme) {
                // H-13 + L-08: Classify validator equivocation and external SPDZ epoch taint /
                // OpeningBusy (`SPDZ_MAC_KEY_EPOCH_TAINTED`) as penalty-free `AbortedMacTamper`;
                // on genuine buyer input MAC tamper, set `AbortedBuyerInputTamper` and return
                // consistent `Err(BuyerInputTamperSlashed { .. })`!
                if self.buyer_inputs_verified_at_lock || is_non_buyer_mac_abort(&cert) {
                    self.state = EscrowState::AbortedMacTamper;
                    return Err(BlindEscrowError::Blame(cert));
                }
                self.state = EscrowState::AbortedBuyerInputTamper;
                let penalty = self.buyer_tamper_penalty_amount();
                return Err(BlindEscrowError::BuyerInputTamperSlashed {
                    escrow_id: self.escrow_id,
                    penalty_slashed: penalty,
                    buyer_refund_after_deadline: self.payment_amount - penalty,
                    blame: cert,
                });
            }
            sid = sid.wrapping_add(4);
        }
        if let (Some(cw), Some(cb)) = (&self.committed_weights, &self.committed_bias) {
            Self::validate_model_commitment_structure(engine.num_parties(), k, cw, cb)?;
            for target in cw.iter().chain(std::iter::once(cb)) {
                let mut r_mask = random_field_elem();
                let r_auth = engine.deal_secret(r_mask)?;
                zeroize_u128(&mut r_mask);
                let masked = target.add(&r_auth)?;
                if let Err(cert) = engine.open_and_mac_check(sid, &masked, commit_scheme) {
                    if self.model_commitment_verified_at_lock || is_non_buyer_mac_abort(&cert) {
                        self.state = EscrowState::AbortedMacTamper;
                        return Err(BlindEscrowError::Blame(cert));
                    } else if self.provider_model_commitment_authenticated {
                        // H-11 / H-13 / H-12: Provider-signed model commitment tamper must NEVER
                        // slash the buyer and ALWAYS slashes 100% of `provider_bond` to treasury!
                        self.state = EscrowState::AbortedProviderModelTamper;
                        return Err(BlindEscrowError::ProviderModelTamperAborted {
                            escrow_id: self.escrow_id,
                            buyer_refund: self.payment_amount,
                            provider_bond_slashed: self.provider_bond,
                            blame: cert,
                        });
                    } else {
                        // H-13: Unauthenticated buyer-supplied model commitment failed MAC check:
                        // slash buyer griefing bond instead of granting a penalty-free refund!
                        self.state = EscrowState::AbortedBuyerInputTamper;
                        let penalty = self.buyer_tamper_penalty_amount();
                        return Err(BlindEscrowError::BuyerInputTamperSlashed {
                            escrow_id: self.escrow_id,
                            penalty_slashed: penalty,
                            buyer_refund_after_deadline: self.payment_amount - penalty,
                            blame: cert,
                        });
                    }
                }
                sid = sid.wrapping_add(4);
            }
        }

        // M-04: Consume sacrificed caller triples for ALL multiplications (k dot-product + 1 final
        // check + 1 Step 0b model-commitment check + 1 Step 0c non-zero-weight check = k + 3).
        let needed = k + 3;
        if beaver_triples.len() < needed {
            return Err(BlindEscrowError::InsufficientTriples {
                needed,
                available: beaver_triples.len(),
            });
        }

        // 0a. C-27 #2 + HIGH-05: Independent zero-leak blinded SPDZ MAC checks on `provider_bias`
        //     and `claimed_output` BEFORE subtraction so additive MAC cancellation `(dv, dm)` on
        //     `(provider_bias, claimed_output)` ALWAYS aborts and slashes `provider_bond`!
        for target in [provider_bias, &claimed_output] {
            let mut r_mask = random_field_elem();
            let r_auth = engine.deal_secret(r_mask)?;
            zeroize_u128(&mut r_mask);
            let masked = target.add(&r_auth)?;
            if let Err(cert) = engine.open_and_mac_check(sid, &masked, commit_scheme) {
                return Err(self.handle_provider_runtime_blame(cert));
            }
            sid = sid.wrapping_add(4);
        }

        // 0b. C-27 #1: Verify cryptographic model commitment if bound at lock time.
        if let (Some(cw), Some(cb)) = (&self.committed_weights, &self.committed_bias) {
            let rands: Vec<u128> = (0..engine.num_parties())
                .map(|_| random_field_elem())
                .collect();
            let gamma = ct_nonzero_or_one(match engine.joint_coin_flip(sid, &rands, commit_scheme) {
                Ok(g) => g,
                Err(cert) => {
                    self.state = EscrowState::AbortedMacTamper;
                    return Err(BlindEscrowError::Blame(cert));
                }
            });
            sid = sid.wrapping_add(4);

            let mut model_diff = provider_bias.sub(cb)?;
            let mut g_pow = gamma;
            for j in 0..k {
                let d_w = provider_weights[j].sub(&cw[j])?;
                let term = d_w.scale(g_pow)?;
                model_diff = model_diff.add(&term)?;
                g_pow = mul_mod(g_pow, gamma);
            }
            // Blind model_diff with fresh random non-zero rho so mismatch leaks 0 bits of weights!
            let mut rho_m = random_nonzero_field_elem();
            let rho_m_auth = engine.deal_secret(rho_m)?;
            zeroize_u128(&mut rho_m);
            // M-04: Consume caller-supplied sacrificed Beaver triple instead of inline dealer triple!
            let m_triple = beaver_triples.pop().unwrap();
            let blinded_m = match engine.mul_auth(sid, &rho_m_auth, &model_diff, m_triple, commit_scheme) {
                Ok(v) => v,
                Err(SpdzError::Blame(cert)) => {
                    return Err(self.handle_provider_runtime_blame(cert));
                }
                Err(e) => return Err(e.into()),
            };
            sid = sid.wrapping_add(4);
            let m_open = match engine.open_and_mac_check(sid, &blinded_m, commit_scheme) {
                Ok(v) => v,
                Err(cert) => {
                    return Err(self.handle_provider_runtime_blame(cert));
                }
            };
            sid = sid.wrapping_add(4);
            if !ct_eq_u128(m_open, 0) {
                self.state = EscrowState::RefundedInvalidCompute;
                return Ok(BlindEscrowOutcome {
                    escrow_id: self.escrow_id,
                    state: EscrowState::RefundedInvalidCompute,
                    provider_payout: 0,
                    buyer_refund: self.payment_amount,
                    provider_bond_refund: self.provider_bond,
                    treasury_slash_burned: 0,
                    verified_output_shares: None,
                });
            }
        }

        // 0c. H-05 / C-27 #1: Unconditionally reject degenerate all-zero weight vectors
        //     (`w_0 == ... == w_{k-1} == 0`), EVEN when `provider_bias != 0`, via zero-leak
        //     blinded RLC strictly over `provider_weights` ONLY (excluding `provider_bias`)!
        {
            let rands: Vec<u128> = (0..engine.num_parties())
                .map(|_| random_field_elem())
                .collect();
            let gamma = ct_nonzero_or_one(match engine.joint_coin_flip(sid, &rands, commit_scheme) {
                Ok(g) => g,
                Err(cert) => {
                    self.state = EscrowState::AbortedMacTamper;
                    return Err(BlindEscrowError::Blame(cert));
                }
            });
            sid = sid.wrapping_add(4);

            let mut weight_rlc = provider_weights[0].clone();
            let mut g_pow = gamma;
            for w in &provider_weights[1..] {
                let term = w.scale(g_pow)?;
                weight_rlc = weight_rlc.add(&term)?;
                g_pow = mul_mod(g_pow, gamma);
            }
            let mut rho_z = random_nonzero_field_elem();
            let rho_z_auth = engine.deal_secret(rho_z)?;
            zeroize_u128(&mut rho_z);
            // M-04: Consume caller-supplied sacrificed Beaver triple instead of inline dealer triple!
            let z_triple = beaver_triples.pop().unwrap();
            let blinded_z =
                match engine.mul_auth(sid, &rho_z_auth, &weight_rlc, z_triple, commit_scheme) {
                    Ok(v) => v,
                    Err(SpdzError::Blame(cert)) => {
                        return Err(self.handle_provider_runtime_blame(cert));
                    }
                    Err(e) => return Err(e.into()),
                };
            sid = sid.wrapping_add(4);
            let z_open = match engine.open_and_mac_check(sid, &blinded_z, commit_scheme) {
                Ok(v) => v,
                Err(cert) => {
                    return Err(self.handle_provider_runtime_blame(cert));
                }
            };
            sid = sid.wrapping_add(4);
            if ct_eq_u128(z_open, 0) {
                self.state = EscrowState::RefundedInvalidCompute;
                return Ok(BlindEscrowOutcome {
                    escrow_id: self.escrow_id,
                    state: EscrowState::RefundedInvalidCompute,
                    provider_payout: 0,
                    buyer_refund: self.payment_amount,
                    provider_bond_refund: self.provider_bond,
                    treasury_slash_burned: 0,
                    verified_output_shares: None,
                });
            }
        }

        // 1. Oblivious SPDZ dot product `[y_actual] = [bias] + sum_j [w_j] * [x_j]`.
        let mut y_actual = provider_bias.clone();
        for j in 0..k {
            let triple = beaver_triples.pop().unwrap();
            let prod = match engine.mul_auth(
                sid,
                &provider_weights[j],
                &self.buyer_inputs[j],
                triple,
                commit_scheme,
            ) {
                Ok(v) => v,
                Err(SpdzError::Blame(cert)) => {
                    return Err(self.handle_provider_runtime_blame(cert));
                }
                Err(e) => return Err(e.into()),
            };
            y_actual = y_actual.add(&prod)?;
            sid = sid.wrapping_add(4);
        }

        // 2. Blinded equality check `[blinded_err] = [rho] * ([claimed_output] - [y_actual])`.
        let diff = claimed_output.sub(&y_actual)?;
        let mut rho_plain = random_nonzero_field_elem();
        let rho_auth = engine.deal_secret(rho_plain)?;
        zeroize_u128(&mut rho_plain);

        let blind_triple = beaver_triples.pop().unwrap();
        let blinded_err = match engine.mul_auth(sid, &rho_auth, &diff, blind_triple, commit_scheme) {
            Ok(v) => v,
            Err(SpdzError::Blame(cert)) => {
                return Err(self.handle_provider_runtime_blame(cert));
            }
            Err(e) => return Err(e.into()),
        };

        let err_open = match engine.open_and_mac_check(sid.wrapping_add(4), &blinded_err, commit_scheme) {
            Ok(v) => v,
            Err(cert) => {
                return Err(self.handle_provider_runtime_blame(cert));
            }
        };

        // 3. Fair atomic settlement: release on `err_open == 0`, else 100% refund to buyer.
        if ct_eq_u128(err_open, 0) {
            self.state = EscrowState::ReleasedToProvider;
            Ok(BlindEscrowOutcome {
                escrow_id: self.escrow_id,
                state: EscrowState::ReleasedToProvider,
                provider_payout: self.payment_amount,
                buyer_refund: 0,
                provider_bond_refund: self.provider_bond,
                treasury_slash_burned: 0,
                verified_output_shares: Some(claimed_output),
            })
        } else {
            self.state = EscrowState::RefundedInvalidCompute;
            Ok(BlindEscrowOutcome {
                escrow_id: self.escrow_id,
                state: EscrowState::RefundedInvalidCompute,
                provider_payout: 0,
                buyer_refund: self.payment_amount,
                provider_bond_refund: self.provider_bond,
                treasury_slash_burned: 0,
                verified_output_shares: None,
            })
        }
    }

    /// HIGH-05: Classify a runtime SPDZ `BlameCertificate` during `execute_and_settle` Steps
    /// 0a/0b/0c/1/2 (where all locked buyer inputs and committed model shares already passed
    /// Step 0-pre). External epoch taint / validator equivocation transitions to penalty-free
    /// `AbortedMacTamper`; provider-supplied bad model/weight/output/triple shares transition to
    /// `AbortedProviderModelTamper`, slashing 100% of `provider_bond` to `treasury_slash_burned`.
    fn handle_provider_runtime_blame(&mut self, cert: BlameCertificate) -> BlindEscrowError {
        if is_non_buyer_mac_abort(&cert) {
            self.state = EscrowState::AbortedMacTamper;
            BlindEscrowError::Blame(cert)
        } else {
            self.state = EscrowState::AbortedProviderModelTamper;
            BlindEscrowError::ProviderModelTamperAborted {
                escrow_id: self.escrow_id,
                buyer_refund: self.payment_amount,
                provider_bond_slashed: self.provider_bond,
                blame: cert,
            }
        }
    }

    /// H-22 / H-20 / H-11 / H-12: Authenticated 100% buyer refund after `EscrowState::AbortedMacTamper`
    /// or `EscrowState::AbortedProviderModelTamper`. On `AbortedProviderModelTamper`, 100% of
    /// `provider_bond` is slashed to protocol treasury (`treasury_slash_burned = self.provider_bond`,
    /// `provider_bond_refund = 0`); on non-provider `AbortedMacTamper`, `provider_bond` is refunded.
    pub fn refund_after_abort(
        &mut self,
        caller_addr: &[u8; 32],
    ) -> Result<BlindEscrowOutcome, BlindEscrowError> {
        if !vernam_rs::keccak::ct_eq_32(caller_addr, &self.buyer_addr) {
            return Err(BlindEscrowError::UnauthorizedCaller);
        }
        if self.state != EscrowState::AbortedMacTamper
            && self.state != EscrowState::AbortedProviderModelTamper
        {
            return Err(BlindEscrowError::AlreadySettled(self.state));
        }
        let is_provider_tamper = self.state == EscrowState::AbortedProviderModelTamper;
        self.state = EscrowState::RefundedMacTamper;
        let (provider_bond_refund, treasury_slash_burned) = if is_provider_tamper {
            (0, self.provider_bond)
        } else {
            (self.provider_bond, 0)
        };
        Ok(BlindEscrowOutcome {
            escrow_id: self.escrow_id,
            state: EscrowState::RefundedMacTamper,
            provider_payout: 0,
            buyer_refund: self.payment_amount,
            provider_bond_refund,
            treasury_slash_burned,
            verified_output_shares: None,
        })
    }

    /// Deterministic L1 timeout refund: if `current_epoch > deadline_epoch` (for `Locked` OR
    /// `AbortedBuyerInputTamper`, closing H-17 permanent fund lockup!) or immediately if the escrow
    /// previously aborted due to committee/provider MAC tampering (`AbortedMacTamper` or
    /// `AbortedProviderModelTamper`; H-22 / H-11), authenticated `buyer_addr` reclaims locked funds
    /// (with griefing penalty burned to protocol treasury on `AbortedBuyerInputTamper`, `H-12`).
    pub fn claim_timeout_refund(
        &mut self,
        caller_addr: &[u8; 32],
        current_epoch: u64,
    ) -> Result<BlindEscrowOutcome, BlindEscrowError> {
        if !vernam_rs::keccak::ct_eq_32(caller_addr, &self.buyer_addr) {
            return Err(BlindEscrowError::UnauthorizedCaller);
        }
        if self.state == EscrowState::AbortedMacTamper
            || self.state == EscrowState::AbortedProviderModelTamper
        {
            return self.refund_after_abort(caller_addr);
        }
        if self.state != EscrowState::Locked && self.state != EscrowState::AbortedBuyerInputTamper {
            return Err(BlindEscrowError::AlreadySettled(self.state));
        }
        if current_epoch <= self.deadline_epoch {
            return Err(BlindEscrowError::DeadlineNotReached {
                current_epoch,
                deadline_epoch: self.deadline_epoch,
            });
        }
        let is_buyer_tamper = self.state == EscrowState::AbortedBuyerInputTamper;
        self.state = EscrowState::RefundedTimeout;
        // M-13 & H-12: Burn buyer griefing penalty to protocol treasury on AbortedBuyerInputTamper
        // (NEVER paying provider_addr) so colluding/self-escrow attackers cannot recycle penalties!
        let (treasury_slash_burned, buyer_refund) = if is_buyer_tamper {
            let penalty = self.buyer_tamper_penalty_amount();
            (penalty, self.payment_amount - penalty)
        } else {
            (0, self.payment_amount)
        };
        Ok(BlindEscrowOutcome {
            escrow_id: self.escrow_id,
            state: EscrowState::RefundedTimeout,
            provider_payout: 0,
            buyer_refund,
            provider_bond_refund: self.provider_bond,
            treasury_slash_burned,
            verified_output_shares: None,
        })
    }

    /// MED-02: Timeout-enforced provider bond recovery path on non-provider `AbortedMacTamper`
    /// or expired `Locked` escrows (`current_epoch > deadline_epoch`), ensuring an honest
    /// provider's `provider_bond` is never permanently locked if the buyer disappears!
    ///
    /// - Strictly authenticated to `self.provider_addr`.
    /// - Strictly rejects `AbortedProviderModelTamper` (tampering provider's bond is slashed, never
    ///   reclaimable), `AbortedBuyerInputTamper` (use `slash_buyer_tamper_bond`), and terminal states.
    /// - Deterministically returns 100% of `payment_amount` to `buyer_refund` and 100% of
    ///   `provider_bond` to `provider_bond_refund` (exact supply conservation).
    pub fn reclaim_provider_bond_on_abort_or_expiry(
        &mut self,
        caller_addr: &[u8; 32],
        current_epoch: u64,
    ) -> Result<BlindEscrowOutcome, BlindEscrowError> {
        if !vernam_rs::keccak::ct_eq_32(caller_addr, &self.provider_addr) {
            return Err(BlindEscrowError::UnauthorizedCaller);
        }
        if self.state != EscrowState::AbortedMacTamper && self.state != EscrowState::Locked {
            return Err(BlindEscrowError::AlreadySettled(self.state));
        }
        if current_epoch <= self.deadline_epoch {
            return Err(BlindEscrowError::DeadlineNotReached {
                current_epoch,
                deadline_epoch: self.deadline_epoch,
            });
        }
        let terminal_state = if self.state == EscrowState::AbortedMacTamper {
            EscrowState::RefundedMacTamper
        } else {
            EscrowState::RefundedTimeout
        };
        self.state = terminal_state;
        Ok(BlindEscrowOutcome {
            escrow_id: self.escrow_id,
            state: terminal_state,
            provider_payout: 0,
            buyer_refund: self.payment_amount,
            provider_bond_refund: self.provider_bond,
            treasury_slash_burned: 0,
            verified_output_shares: None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vernam_rs::field::add_mod;
    use vernam_rs::spdz_mpc::{CheaterReason, ItCwCommitmentScheme, SpdzCommitteeConfig};

    fn make_triples(
        engine: &SpdzProtocolEngine,
        count: usize,
        commit: &ItCwCommitmentScheme,
    ) -> Vec<AuthBeaverTriple> {
        (0..count)
            .map(|i| {
                let p = engine.generate_beaver_triple().unwrap();
                let s = engine.generate_beaver_triple().unwrap();
                let t = random_nonzero_field_elem();
                engine
                    .sacrifice_verify_triple(10 + i as u64 * 10, p, s, t, commit)
                    .unwrap()
            })
            .collect()
    }

    #[test]
    fn test_blind_compute_escrow_valid_release_invalid_refund_timeout_and_tamper() {
        // Adversarial Suite #6 from #29/#56:
        // 1. Honest blind inference `y = w·x + b` -> releases payment & returns verified `[y]`.
        // 2. Dishonest provider claims wrong `y'` -> 100% refunded to buyer, provider gets 0.
        // 3. Offline provider past deadline -> 100% deterministic L1 timeout refund to buyer.
        // 4. Malicious validator tampers 1 vern on a share -> immediate BlameCertificate abort!
        let cfg = SpdzCommitteeConfig::default_for_parties(8).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();

        // Private prompt embedding x = [3, 7, 11], private model weights w = [5, 2, 4], bias = 9
        // True inference output: 3*5 + 7*2 + 11*4 + 9 = 15 + 14 + 44 + 9 = 82.
        let xs = [3u128, 7, 11];
        let ws = [5u128, 2, 4];
        let bias_plain = 9u128;
        let expected_y = 82u128;

        let enc_x = || -> Vec<AuthValue> { xs.iter().map(|&v| engine.deal_secret(v).unwrap()).collect() };
        let enc_w = || -> Vec<AuthValue> { ws.iter().map(|&v| engine.deal_secret(v).unwrap()).collect() };

        let buyer = [0x01u8; 32];
        let provider = [0x02u8; 32];
        let attacker = [0x99u8; 32];

        // Case 1: Honest provider -> atomic release (with binding model commitment, H-18, H-20).
        let mut esc_ok = BlindComputeEscrow::lock_with_model_commitment(
            1,
            buyer,
            provider,
            50_000,
            100,
            enc_x(),
            enc_w(),
            engine.deal_secret(bias_plain).unwrap(),
        )
        .unwrap();
        // H-20: Buyer or third-party attacker calling execute_and_settle MUST be rejected!
        assert_eq!(
            esc_ok.execute_and_settle(
                &buyer,
                999,
                50,
                &engine,
                &enc_w(),
                &engine.deal_secret(bias_plain).unwrap(),
                engine.deal_secret(expected_y + 999).unwrap(),
                make_triples(&engine, 6, &commit),
                &commit,
            ),
            Err(BlindEscrowError::UnauthorizedCaller)
        );
        assert_eq!(esc_ok.state, EscrowState::Locked);
        let out_ok = esc_ok
            .execute_and_settle(
                &provider,
                1000,
                50,
                &engine,
                &enc_w(),
                &engine.deal_secret(bias_plain).unwrap(),
                engine.deal_secret(expected_y).unwrap(),
                make_triples(&engine, 6, &commit),
                &commit,
            )
            .unwrap();
        assert_eq!(out_ok.state, EscrowState::ReleasedToProvider);
        assert_eq!(out_ok.provider_payout, 50_000);
        assert_eq!(out_ok.buyer_refund, 0);
        let y_opened = engine
            .open_and_mac_check(1999, out_ok.verified_output_shares.as_ref().unwrap(), &commit)
            .unwrap();
        assert_eq!(y_opened, expected_y);

        // Case 2: Cheating provider returns garbage `y = 83` -> 100% refunded to buyer!
        let mut esc_bad = BlindComputeEscrow::lock_with_model_commitment(
            2,
            buyer,
            provider,
            50_000,
            100,
            enc_x(),
            enc_w(),
            engine.deal_secret(bias_plain).unwrap(),
        )
        .unwrap();
        let out_bad = esc_bad
            .execute_and_settle(
                &provider,
                2000,
                50,
                &engine,
                &enc_w(),
                &engine.deal_secret(bias_plain).unwrap(),
                engine.deal_secret(expected_y + 1).unwrap(),
                make_triples(&engine, 6, &commit),
                &commit,
            )
            .unwrap();
        assert_eq!(out_bad.state, EscrowState::RefundedInvalidCompute);
        assert_eq!(out_bad.provider_payout, 0);
        assert_eq!(out_bad.buyer_refund, 50_000);
        assert!(out_bad.verified_output_shares.is_none());

        // Case 3: Provider vanishes past deadline -> deterministic timeout refund to buyer!
        let mut esc_to = BlindComputeEscrow::lock_with_model_commitment(
            3,
            buyer,
            provider,
            50_000,
            100,
            enc_x(),
            enc_w(),
            engine.deal_secret(bias_plain).unwrap(),
        )
        .unwrap();
        assert_eq!(
            esc_to.claim_timeout_refund(&attacker, 101),
            Err(BlindEscrowError::UnauthorizedCaller)
        );
        assert!(matches!(
            esc_to.claim_timeout_refund(&buyer, 100),
            Err(BlindEscrowError::DeadlineNotReached { .. })
        ));
        let out_to = esc_to.claim_timeout_refund(&buyer, 101).unwrap();
        assert_eq!(out_to.state, EscrowState::RefundedTimeout);
        assert_eq!(out_to.buyer_refund, 50_000);
        assert_eq!(out_to.provider_payout, 0);

        // Case 4: Malicious validator tampers 1 vern on a weight share -> BlameCertificate abort!
        let mut esc_tamper = BlindComputeEscrow::lock_with_model_commitment(
            4,
            buyer,
            provider,
            50_000,
            100,
            enc_x(),
            enc_w(),
            engine.deal_secret(bias_plain).unwrap(),
        )
        .unwrap();
        let mut bad_w = enc_w();
        bad_w[1].shares_mut()[3].value = add_mod(bad_w[1].shares()[3].value, 1);
        let err = esc_tamper
            .execute_and_settle(
                &provider,
                3000,
                50,
                &engine,
                &bad_w,
                &engine.deal_secret(bias_plain).unwrap(),
                engine.deal_secret(expected_y).unwrap(),
                make_triples(&engine, 6, &commit),
                &commit,
            )
            .unwrap_err();
        assert!(matches!(
            err,
            BlindEscrowError::ProviderModelTamperAborted {
                blame: BlameCertificate {
                    reason: CheaterReason::GlobalMacCheckAbort,
                    ..
                },
                ..
            }
        ));
        assert_eq!(esc_tamper.state, EscrowState::AbortedProviderModelTamper);

        // H-22 / H-20: Unauthorized caller rejected; authenticated buyer reclaims 100%!
        assert_eq!(
            esc_tamper.refund_after_abort(&provider),
            Err(BlindEscrowError::UnauthorizedCaller)
        );
        let abort_refund = esc_tamper.claim_timeout_refund(&buyer, 51).unwrap();
        assert_eq!(abort_refund.state, EscrowState::RefundedMacTamper);
        assert_eq!(abort_refund.buyer_refund, 50_000);
        assert_eq!(abort_refund.provider_payout, 0);
        // Terminal state: second refund attempt rejected.
        assert!(matches!(
            esc_tamper.refund_after_abort(&buyer),
            Err(BlindEscrowError::AlreadySettled(EscrowState::RefundedMacTamper))
        ));
    }

    #[test]
    fn test_c27_h22_l05_model_commitment_additive_mac_cancellation_and_deadline_bounds() {
        let cfg = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let engine = SpdzProtocolEngine::new(cfg.clone()).unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let buyer = [1u8; 32];
        let provider = [2u8; 32];

        let xs = [3u128, 7];
        let ws = [5u128, 2];
        let bias_plain = 9u128;
        let expected_y = 3 * 5 + 7 * 2 + 9; // 38
        let enc_x = || -> Vec<AuthValue> { xs.iter().map(|&v| engine.deal_secret(v).unwrap()).collect() };
        let enc_w = || -> Vec<AuthValue> { ws.iter().map(|&v| engine.deal_secret(v).unwrap()).collect() };

        // L-05: Reject deadline_epoch == 0 and deadline_epoch == u64::MAX!
        assert!(matches!(
            BlindComputeEscrow::lock_with_model_commitment(
                10,
                buyer,
                provider,
                1_000,
                0,
                enc_x(),
                enc_w(),
                engine.deal_secret(bias_plain).unwrap(),
            ),
            Err(BlindEscrowError::InvalidParameters(_))
        ));
        assert!(matches!(
            BlindComputeEscrow::lock_with_model_commitment(
                11,
                buyer,
                provider,
                1_000,
                u64::MAX,
                enc_x(),
                enc_w(),
                engine.deal_secret(bias_plain).unwrap(),
            ),
            Err(BlindEscrowError::InvalidParameters(_))
        ));

        // H-18 / H-20 / L-07 regression: Internal uncommitted escrow refuses execute_and_settle!
        let mut esc_uncommitted =
            BlindComputeEscrow::lock_inner(12, buyer, provider, 10_000, 50, enc_x()).unwrap();
        let id_w = vec![engine.deal_secret(1).unwrap(), engine.deal_secret(0).unwrap()];
        let zero_b = engine.deal_secret(0).unwrap();
        let echoed_y = enc_x()[0].clone();
        assert!(matches!(
            esc_uncommitted.execute_and_settle(
                &provider,
                4000,
                10,
                &engine,
                &id_w,
                &zero_b,
                echoed_y,
                make_triples(&engine, 5, &commit),
                &commit,
            ),
            Err(BlindEscrowError::InvalidParameters(_))
        ));

        // C-27 #1a: Degenerate all-zero weight theft (w=[0,0], bias=0, y=0) MUST refund buyer!
        let zero_w = vec![engine.deal_secret(0).unwrap(), engine.deal_secret(0).unwrap()];
        let zero_y = engine.deal_secret(0).unwrap();
        let mut esc_zero = BlindComputeEscrow::lock_with_model_commitment(
            120,
            buyer,
            provider,
            10_000,
            50,
            enc_x(),
            zero_w.clone(),
            zero_b.clone(),
        )
        .unwrap();
        // M-04 regression: passing fewer than k + 3 (5) triples MUST fail with InsufficientTriples!
        assert!(matches!(
            esc_zero.execute_and_settle(
                &provider,
                4001,
                10,
                &engine,
                &zero_w,
                &zero_b,
                zero_y.clone(),
                make_triples(&engine, 3, &commit),
                &commit,
            ),
            Err(BlindEscrowError::InsufficientTriples { needed: 5, available: 3 })
        ));
        let out_zero = esc_zero
            .execute_and_settle(
                &provider,
                4002,
                10,
                &engine,
                &zero_w,
                &zero_b,
                zero_y,
                make_triples(&engine, 5, &commit),
                &commit,
            )
            .unwrap();
        assert_eq!(out_zero.state, EscrowState::RefundedInvalidCompute);
        assert_eq!(out_zero.buyer_refund, 10_000);
        assert_eq!(out_zero.provider_payout, 0);

        // C-27 #1b: Model commitment catches substituting a DIFFERENT non-zero model ([1,1], bias=1, y=11)!
        let committed_w = enc_w();
        let committed_b = engine.deal_secret(bias_plain).unwrap();
        let mut esc_bound = BlindComputeEscrow::lock_with_model_commitment(
            13,
            buyer,
            provider,
            10_000,
            50,
            enc_x(),
            committed_w.clone(),
            committed_b.clone(),
        )
        .unwrap();
        let bogus_w = vec![engine.deal_secret(1).unwrap(), engine.deal_secret(1).unwrap()];
        let bogus_b = engine.deal_secret(1).unwrap();
        let bogus_y = engine.deal_secret(11).unwrap(); // 3*1 + 7*1 + 1 = 11
        let out_sub = esc_bound
            .execute_and_settle(
                &provider,
                4100,
                10,
                &engine,
                &bogus_w,
                &bogus_b,
                bogus_y,
                make_triples(&engine, 5, &commit),
                &commit,
            )
            .unwrap();
        assert_eq!(out_sub.state, EscrowState::RefundedInvalidCompute);
        assert_eq!(out_sub.buyer_refund, 10_000);

        // C-27 #2: Additive MAC cancellation attack! Provider adds the EXACT SAME corrupt offset
        // (+1234, +5678) to BOTH `provider_bias.shares[0]` AND `claimed_output.shares[0]`.
        let mut esc_cancel = BlindComputeEscrow::lock_with_model_commitment(
            14,
            buyer,
            provider,
            10_000,
            50,
            enc_x(),
            committed_w.clone(),
            committed_b.clone(),
        )
        .unwrap();
        let mut bad_bias = committed_b;
        let mut bad_out = engine.deal_secret(expected_y).unwrap();
        bad_bias.shares_mut()[0].value = add_mod(bad_bias.shares()[0].value, 1234);
        bad_bias.shares_mut()[0].mac = add_mod(bad_bias.shares()[0].mac, 5678);
        bad_out.shares_mut()[0].value = add_mod(bad_out.shares()[0].value, 1234);
        bad_out.shares_mut()[0].mac = add_mod(bad_out.shares()[0].mac, 5678);

        let err_cancel = esc_cancel
            .execute_and_settle(
                &provider,
                4200,
                10,
                &engine,
                &committed_w,
                &bad_bias,
                bad_out,
                make_triples(&engine, 5, &commit),
                &commit,
            )
            .expect_err("additive MAC cancellation MUST abort with GlobalMacCheckAbort");
        assert!(matches!(
            err_cancel,
            BlindEscrowError::ProviderModelTamperAborted {
                blame: BlameCertificate {
                    reason: CheaterReason::GlobalMacCheckAbort,
                    ..
                },
                ..
            }
        ));
        assert_eq!(esc_cancel.state, EscrowState::AbortedProviderModelTamper);
        let refunded = esc_cancel.refund_after_abort(&buyer).unwrap();
        assert_eq!(refunded.state, EscrowState::RefundedMacTamper);
        assert_eq!(refunded.buyer_refund, 10_000);

        // C-01: Fresh untainted engine epoch after MAC abort for constant-bias theft check.
        let engine2 = SpdzProtocolEngine::new(cfg).unwrap();
        let enc_x2: Vec<AuthValue> = xs.iter().map(|&v| engine2.deal_secret(v).unwrap()).collect();

        // H-05 regression: Trivial constant-bias theft (`weights = [0, 0]`, `bias = 1`,
        // `claimed_output = 1`) MUST be rejected and refund 100% to buyer!
        let const_w = vec![engine2.deal_secret(0).unwrap(), engine2.deal_secret(0).unwrap()];
        let const_b = engine2.deal_secret(1).unwrap();
        let mut esc_bound_zero_w = BlindComputeEscrow::lock_with_model_commitment(
            16,
            buyer,
            provider,
            10_000,
            50,
            enc_x2,
            const_w.clone(),
            const_b.clone(),
        )
        .unwrap();
        let out_bound_cb = esc_bound_zero_w
            .execute_and_settle(
                &provider,
                4400,
                10,
                &engine2,
                &const_w,
                &const_b,
                engine2.deal_secret(1).unwrap(),
                make_triples(&engine2, 5, &commit),
                &commit,
            )
            .unwrap();
        assert_eq!(out_bound_cb.state, EscrowState::RefundedInvalidCompute);
        assert_eq!(out_bound_cb.buyer_refund, 10_000);
        assert_eq!(out_bound_cb.provider_payout, 0);
    }

    #[test]
    fn test_m10_h17_tampered_buyer_input_timeout_recovery_and_lock_verified_status() {
        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let engine = SpdzProtocolEngine::new(cfg.clone()).unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let buyer = [1u8; 32];
        let provider = [2u8; 32];

        let mut bad_inputs = vec![
            engine.deal_secret(4).unwrap(),
            engine.deal_secret(9).unwrap(),
        ];
        bad_inputs[0].shares_mut()[0].mac =
            vernam_rs::field::add_mod(bad_inputs[0].shares()[0].mac, 123);

        let w = vec![engine.deal_secret(3).unwrap(), engine.deal_secret(5).unwrap()];
        let b = engine.deal_secret(2).unwrap();

        // H-21 + M-09: `lock_verified` locks buyer funds first, catches tampered buyer input, AND
        // returns `VerifiedEscrowLock::BuyerTamperSlashable` retaining the bonded escrow so the
        // provider can IMMEDIATELY collect the 20% bond slash (never dropping the escrow!).
        let lock_res = BlindComputeEscrow::lock_verified(
            20,
            9_100,
            buyer,
            provider,
            10_000,
            50,
            bad_inputs,
            w,
            b,
            &engine,
            &commit,
        )
        .expect("M-09: lock_verified must retain slashable escrow instead of dropping it on Err");
        match lock_res {
            VerifiedEscrowLock::BuyerTamperSlashable {
                mut escrow,
                penalty_slashed,
                buyer_refund_after_deadline,
                ..
            } => {
                assert_eq!(escrow.escrow_id, 20);
                assert_eq!(penalty_slashed, 2_000);
                assert_eq!(buyer_refund_after_deadline, 8_000);
                let slashed = escrow.slash_buyer_tamper_bond(&provider).unwrap();
                assert_eq!(slashed.provider_payout, 0);
                assert_eq!(slashed.treasury_slash_burned, 2_000);
                assert_eq!(slashed.buyer_refund, 8_000);
            }
            other => panic!("expected BuyerTamperSlashable, got {other:?}"),
        }

        // C-01: Fresh untainted engine epoch after MAC abort.
        let engine2 = SpdzProtocolEngine::new(cfg).unwrap();
        let make_triples2 = |n: usize| -> Vec<AuthBeaverTriple> {
            (0..n)
                .map(|i| {
                    let p = engine2.generate_beaver_triple().unwrap();
                    let s = engine2.generate_beaver_triple().unwrap();
                    engine2
                        .sacrifice_verify_triple(9_000 + i as u64, p, s, 77, &commit)
                        .unwrap()
                })
                .collect()
        };
        let mut bad_inputs2 = vec![
            engine2.deal_secret(4).unwrap(),
            engine2.deal_secret(9).unwrap(),
        ];
        bad_inputs2[0].shares_mut()[0].mac =
            vernam_rs::field::add_mod(bad_inputs2[0].shares()[0].mac, 123);
        let w2 = vec![engine2.deal_secret(3).unwrap(), engine2.deal_secret(5).unwrap()];
        let b2 = engine2.deal_secret(2).unwrap();

        // Via `lock_with_model_commitment`, `execute_and_settle` catches tampered buyer input BEFORE
        // running provider multiplications and transitions to `AbortedBuyerInputTamper` (blocking
        // immediate penalty-free `refund_after_abort`), AND H-17 allows `claim_timeout_refund` past
        // `deadline_epoch` so funds are NEVER permanently burned!
        let mut esc = BlindComputeEscrow::lock_with_model_commitment(
            21,
            buyer,
            provider,
            10_000,
            50,
            bad_inputs2,
            w2.clone(),
            b2.clone(),
        )
        .unwrap();
        let y = engine2.deal_secret(59).unwrap();
        let err = esc
            .execute_and_settle(
                &provider,
                9_200,
                10,
                &engine2,
                &w2,
                &b2,
                y,
                make_triples2(5),
                &commit,
            )
            .expect_err("tampered buyer input MUST fail MAC check");
        assert!(matches!(
            err,
            BlindEscrowError::BuyerInputTamperSlashed {
                escrow_id: 21,
                penalty_slashed: 2_000,
                buyer_refund_after_deadline: 8_000,
                ..
            }
        ));
        assert_eq!(esc.state, EscrowState::AbortedBuyerInputTamper);
        assert!(matches!(
            esc.refund_after_abort(&buyer),
            Err(BlindEscrowError::AlreadySettled(EscrowState::AbortedBuyerInputTamper))
        ));
        // Before deadline -> DeadlineNotReached; past deadline -> RefundedTimeout (zero permanent burn!).
        assert!(matches!(
            esc.claim_timeout_refund(&buyer, 50),
            Err(BlindEscrowError::DeadlineNotReached { .. })
        ));
        let recovered = esc.claim_timeout_refund(&buyer, 51).unwrap();
        assert_eq!(recovered.state, EscrowState::RefundedTimeout);
        // M-13 & H-12: Buyer input tamper incurs BUYER_TAMPER_PENALTY_BPS (20%) griefing penalty
        // burned to protocol treasury (NEVER paid to provider_addr!) while conserving payment_amount.
        assert_eq!(recovered.provider_payout, 0);
        assert_eq!(recovered.treasury_slash_burned, 2_000);
        assert_eq!(recovered.buyer_refund, 8_000);
        assert_eq!(recovered.treasury_slash_burned + recovered.buyer_refund, 10_000);
    }

    #[test]
    fn test_h16_tampered_buyer_model_commitment_rejected_without_burning_provider_triples() {
        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let engine = SpdzProtocolEngine::new(cfg.clone()).unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let buyer = [0x11u8; 32];
        let provider = [0x22u8; 32];

        let enc_x = vec![engine.deal_secret(4).unwrap(), engine.deal_secret(9).unwrap()];
        let good_w = vec![engine.deal_secret(3).unwrap(), engine.deal_secret(5).unwrap()];
        let mut bad_committed_b = engine.deal_secret(2).unwrap();
        bad_committed_b.shares_mut()[0].mac =
            vernam_rs::field::add_mod(bad_committed_b.shares()[0].mac, 777);

        // H-13 + M-09: Unauthenticated `lock_verified` with tampered `committed_bias` returns
        // `BuyerTamperSlashable` retaining the escrow for immediate 20% bond slashing!
        let engine_unauth = SpdzProtocolEngine::new(cfg.clone()).unwrap();
        let enc_x_u = vec![
            engine_unauth.deal_secret(4).unwrap(),
            engine_unauth.deal_secret(9).unwrap(),
        ];
        let good_w_u = vec![
            engine_unauth.deal_secret(3).unwrap(),
            engine_unauth.deal_secret(5).unwrap(),
        ];
        let mut bad_b_u = engine_unauth.deal_secret(2).unwrap();
        bad_b_u.shares_mut()[0].mac = vernam_rs::field::add_mod(bad_b_u.shares()[0].mac, 777);
        assert!(matches!(
            BlindComputeEscrow::lock_verified(
                30,
                10_100,
                buyer,
                provider,
                10_000,
                50,
                enc_x_u,
                good_w_u,
                bad_b_u,
                &engine_unauth,
                &commit,
            ),
            Ok(VerifiedEscrowLock::BuyerTamperSlashable {
                penalty_slashed: 2_000,
                buyer_refund_after_deadline: 8_000,
                ..
            })
        ));

        // H-16 / H-11 / H-13 / H-14: When `provider` cryptographically signs the tampered `committed_bias`
        // bound to `(chain_id, escrow_id, buyer, payment_amount, deadline_epoch)` via `lock_verified_authenticated`,
        // it returns `ProviderModelTamperAborted` (100% buyer refund!).
        let prov_seed = OtsSecretSeed::from_parts([0x61u8; 32], [0x62u8; 32]);
        let prov_tree =
            OtsMerkleTree::from_seed(&prov_seed, prov_seed.derive_pub_seed(), 4).unwrap();
        let prov_addr = prov_tree.public_key().root;
        let prov_auth = BlindComputeEscrow::sign_model_commitment(
            &prov_tree,
            &prov_seed,
            0,
            1,
            30,
            &buyer,
            10_000,
            2_000,
            50,
            &engine,
            &good_w,
            &bad_committed_b,
        )
        .unwrap();
        assert!(matches!(
            BlindComputeEscrow::lock_verified_authenticated(
                1,
                30,
                10_100,
                buyer,
                prov_addr,
                10_000,
                2_000,
                50,
                enc_x,
                good_w,
                bad_committed_b,
                &prov_auth,
                &engine,
                &commit,
            ),
            Ok(VerifiedEscrowLock::ProviderTamperSlashable {
                buyer_refund: 10_000,
                provider_bond_slashed: 2_000,
                ..
            })
        ));

        // H-21: Two-phase public `lock_bonded` -> `verify_locked_inputs` -> `slash_buyer_tamper_bond`
        // keeps buyer funds locked on-chain BEFORE SPDZ MAC verification and slashes 20% bond when
        // BUYER tampers `buyer_inputs`!
        let engine_h21 = SpdzProtocolEngine::new(cfg.clone()).unwrap();
        let mut bad_x_h21 = vec![
            engine_h21.deal_secret(4).unwrap(),
            engine_h21.deal_secret(9).unwrap(),
        ];
        bad_x_h21[0].shares_mut()[0].mac =
            vernam_rs::field::add_mod(bad_x_h21[0].shares()[0].mac, 555);
        let good_w_h21 = vec![
            engine_h21.deal_secret(3).unwrap(),
            engine_h21.deal_secret(5).unwrap(),
        ];
        let good_b_h21 = engine_h21.deal_secret(2).unwrap();
        let mut bonded = BlindComputeEscrow::lock_bonded(
            32,
            buyer,
            provider,
            10_000,
            50,
            bad_x_h21,
            good_w_h21,
            good_b_h21,
            &engine_h21,
        )
        .unwrap();
        assert!(!engine_h21.is_tainted(), "H-21: lock_bonded must not taint engine");
        assert_eq!(bonded.state, EscrowState::Locked);
        assert!(matches!(
            bonded.verify_locked_inputs(10_150, &engine_h21, &commit),
            Err(BlindEscrowError::BuyerInputTamperSlashed {
                penalty_slashed: 2_000,
                ..
            })
        ));
        assert_eq!(bonded.state, EscrowState::AbortedBuyerInputTamper);
        let slashed = bonded.slash_buyer_tamper_bond(&provider).unwrap();
        assert_eq!(slashed.provider_payout, 0);
        assert_eq!(slashed.treasury_slash_burned, 2_000);
        assert_eq!(slashed.buyer_refund, 8_000);

        // H-16 #2 / H-11: Even when bypassing `lock_verified` via `lock_with_model_commitment`,
        // `execute_and_settle` MUST catch the tampered `committed_bias` BEFORE popping ANY
        // provider Beaver triples, and MUST transition to `AbortedProviderModelTamper` (refunding
        // 100% to buyer and blocking `slash_buyer_tamper_bond`).
        let engine2 = SpdzProtocolEngine::new(cfg).unwrap();
        let enc_x2 = vec![engine2.deal_secret(4).unwrap(), engine2.deal_secret(9).unwrap()];
        let good_w2 = vec![engine2.deal_secret(3).unwrap(), engine2.deal_secret(5).unwrap()];
        let honest_b2 = engine2.deal_secret(2).unwrap();
        let mut bad_committed_b2 = honest_b2.clone();
        bad_committed_b2.shares_mut()[0].mac =
            vernam_rs::field::add_mod(bad_committed_b2.shares()[0].mac, 999);

        let prov_auth2 = BlindComputeEscrow::sign_model_commitment(
            &prov_tree,
            &prov_seed,
            1,
            1,
            31,
            &buyer,
            10_000,
            2_000,
            50,
            &engine2,
            &good_w2,
            &bad_committed_b2,
        )
        .unwrap();
        let mut esc = BlindComputeEscrow::lock_bonded_authenticated(
            1,
            31,
            buyer,
            prov_addr,
            10_000,
            2_000,
            50,
            enc_x2,
            good_w2.clone(),
            bad_committed_b2,
            &prov_auth2,
            &engine2,
        )
        .unwrap();
        let y = engine2.deal_secret(59).unwrap();
        let err = esc
            .execute_and_settle(
                &prov_addr,
                10_200,
                10,
                &engine2,
                &good_w2,
                &honest_b2,
                y,
                vec![], // ZERO triples required because Step 0-pre catches tampered model commitment first!
                &commit,
            )
            .expect_err("tampered provider model commitment MUST abort before triple consumption");
        assert!(matches!(
            err,
            BlindEscrowError::ProviderModelTamperAborted {
                escrow_id: 31,
                buyer_refund: 10_000,
                provider_bond_slashed: 2_000,
                ..
            }
        ));
        assert_eq!(esc.state, EscrowState::AbortedProviderModelTamper);
        assert!(
            matches!(
                esc.slash_buyer_tamper_bond(&prov_addr),
                Err(BlindEscrowError::AlreadySettled(EscrowState::AbortedProviderModelTamper))
            ),
            "H-11: malicious provider must NEVER slash buyer bond on poisoned model commitment"
        );
        let full_refund = esc.refund_after_abort(&buyer).unwrap();
        assert_eq!(full_refund.buyer_refund, 10_000);
        assert_eq!(full_refund.provider_payout, 0);
        assert_eq!(full_refund.provider_bond_refund, 0);
        assert_eq!(full_refund.treasury_slash_burned, 2_000);
    }

    #[test]
    fn test_r7_m13_same_session_id_phase_separation_and_noncanonical_buyer_inputs_rejected() {
        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let buyer = [0xAAu8; 32];
        let provider = [0xBBu8; 32];

        // 1. Non-canonical buyer input (>= PRIME_P) rejected BEFORE running SPDZ MAC checks
        //    (so engine stays untainted!).
        let mut bad_in = vec![engine.deal_secret(4).unwrap(), engine.deal_secret(9).unwrap()];
        bad_in[0].shares_mut()[0].value = PRIME_P;
        let w = vec![engine.deal_secret(3).unwrap(), engine.deal_secret(5).unwrap()];
        let b = engine.deal_secret(2).unwrap();
        assert!(matches!(
            BlindComputeEscrow::lock_verified(
                40,
                555,
                buyer,
                provider,
                10_000,
                50,
                bad_in,
                w.clone(),
                b.clone(),
                &engine,
                &commit,
            ),
            Err(BlindEscrowError::InvalidParameters(_))
        ));
        assert!(
            !engine.is_tainted(),
            "M-13: structurally invalid buyer_inputs must be rejected before tainting SPDZ engine"
        );

        // 2. Passing the EXACT SAME `session_id = 555` to both `lock_verified` and
        //    `execute_and_settle` uses disjoint phase constants (SID_PHASE_LOCK vs SID_PHASE_SETTLE).
        let enc_x = vec![engine.deal_secret(4).unwrap(), engine.deal_secret(9).unwrap()];
        let mut esc = BlindComputeEscrow::lock_verified(
            41,
            555,
            buyer,
            provider,
            10_000,
            50,
            enc_x,
            w.clone(),
            b.clone(),
            &engine,
            &commit,
        )
        .unwrap()
        .into_verified()
        .unwrap();
        let y = engine.deal_secret(4 * 3 + 9 * 5 + 2).unwrap();
        let out = esc
            .execute_and_settle(
                &provider,
                555, // Same session_id as lock_verified!
                10,
                &engine,
                &w,
                &b,
                y,
                make_triples(&engine, 5, &commit),
                &commit,
            )
            .unwrap();
        assert_eq!(out.state, EscrowState::ReleasedToProvider);
        assert_eq!(out.provider_payout, 10_000);
    }

    #[test]
    fn test_h17_spdz_epoch_rotation_aborts_penalty_free_without_tainting_new_engine() {
        use std::sync::Arc;
        use vernam_primitives::spdz::EpochTaintLatch;
        use vernam_rs::spdz_mpc::SpdzPartyKey;

        let cfg = SpdzCommitteeConfig::new(4, 52).unwrap();
        let keys_1 = vec![
            SpdzPartyKey::new(0, 101).unwrap(),
            SpdzPartyKey::new(1, 202).unwrap(),
            SpdzPartyKey::new(2, 303).unwrap(),
            SpdzPartyKey::new(3, 404).unwrap(),
        ];
        let keys_2 = vec![
            SpdzPartyKey::new(0, 505).unwrap(),
            SpdzPartyKey::new(1, 606).unwrap(),
            SpdzPartyKey::new(2, 707).unwrap(),
            SpdzPartyKey::new(3, 808).unwrap(),
        ];
        // Distinct consensus epochs (epoch 1 -> epoch 2) produce strictly distinct deterministic fingerprints.
        let engine_1 = SpdzProtocolEngine::from_party_keys_with_latch(
            cfg.clone(),
            keys_1,
            Arc::new(EpochTaintLatch::new(0, 1)),
        )
        .unwrap();
        let engine_2 = SpdzProtocolEngine::from_party_keys_with_latch(
            cfg,
            keys_2,
            Arc::new(EpochTaintLatch::new(0, 2)),
        )
        .unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let buyer = [0x11u8; 32];
        let provider = [0x22u8; 32];

        let enc_x = vec![engine_1.deal_secret(7).unwrap(), engine_1.deal_secret(11).unwrap()];
        let w = vec![engine_1.deal_secret(3).unwrap(), engine_1.deal_secret(5).unwrap()];
        let b = engine_1.deal_secret(2).unwrap();

        // Phase 1: Honest buyer locks bonded inputs under engine_1.
        let mut bonded = BlindComputeEscrow::lock_bonded(
            99,
            buyer,
            provider,
            10_000,
            50,
            enc_x.clone(),
            w.clone(),
            b.clone(),
            &engine_1,
        )
        .unwrap();

        // Phase 2 runs after epoch rotation to engine_2 (different alpha): MUST NOT slash buyer
        // and MUST NOT taint engine_2!
        assert_eq!(
            bonded.verify_locked_inputs(10_999, &engine_2, &commit),
            Err(BlindEscrowError::SpdzEpochMismatch)
        );
        assert!(
            !engine_2.is_tainted(),
            "H-17: epoch mismatch must not taint newly rotated SPDZ engine"
        );
        assert_eq!(bonded.state, EscrowState::AbortedMacTamper);
        assert_eq!(
            bonded.slash_buyer_tamper_bond(&provider),
            Err(BlindEscrowError::AlreadySettled(EscrowState::AbortedMacTamper)),
            "H-17: provider must not steal 20% bond on epoch rotation"
        );
        let refund = bonded.refund_after_abort(&buyer).unwrap();
        assert_eq!(refund.buyer_refund, 10_000);
        assert_eq!(refund.provider_payout, 0);

        // Same protection in execute_and_settle when called with rotated engine_2.
        let mut bonded2 = BlindComputeEscrow::lock_bonded(
            100,
            buyer,
            provider,
            10_000,
            50,
            enc_x,
            w,
            b,
            &engine_1,
        )
        .unwrap();
        let w2 = vec![engine_2.deal_secret(3).unwrap(), engine_2.deal_secret(5).unwrap()];
        let b2 = engine_2.deal_secret(2).unwrap();
        let y2 = engine_2.deal_secret(7 * 3 + 11 * 5 + 2).unwrap();
        assert_eq!(
            bonded2.execute_and_settle(
                &provider,
                11_000,
                10,
                &engine_2,
                &w2,
                &b2,
                y2,
                make_triples(&engine_2, 5, &commit),
                &commit,
            ),
            Err(BlindEscrowError::SpdzEpochMismatch)
        );
        assert!(!engine_2.is_tainted());
        assert_eq!(bonded2.state, EscrowState::AbortedMacTamper);
        let refund2 = bonded2.refund_after_abort(&buyer).unwrap();
        assert_eq!(refund2.buyer_refund, 10_000);
    }

    #[test]
    fn test_r11_h11_l13_poisoned_model_zero_buyer_theft_and_noncanonical_output_rejected() {
        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let buyer = [0x11u8; 32];
        let provider = [0x22u8; 32];

        // 1. H-11 / H-13: Malicious provider cryptographically signs poisoned committed_weights ->
        // lock_bonded_authenticated succeeds, verify_locked_inputs detects provider tamper ->
        // AbortedProviderModelTamper! Provider CANNOT slash 20% via slash_buyer_tamper_bond, and
        // buyer gets 100% refund immediately via either refund_after_abort or claim_timeout_refund!
        let engine_h11 = SpdzProtocolEngine::new(cfg.clone()).unwrap();
        let prov_seed_h11 = OtsSecretSeed::from_parts([0x71u8; 32], [0x72u8; 32]);
        let prov_tree_h11 =
            OtsMerkleTree::from_seed(&prov_seed_h11, prov_seed_h11.derive_pub_seed(), 4).unwrap();
        let prov_addr_h11 = prov_tree_h11.public_key().root;
        let enc_x = vec![
            engine_h11.deal_secret(7).unwrap(),
            engine_h11.deal_secret(11).unwrap(),
        ];
        let mut poisoned_w = vec![
            engine_h11.deal_secret(3).unwrap(),
            engine_h11.deal_secret(5).unwrap(),
        ];
        poisoned_w[1].shares_mut()[2].mac =
            vernam_rs::field::add_mod(poisoned_w[1].shares()[2].mac, 1);
        let bias = engine_h11.deal_secret(2).unwrap();
        let prov_auth_h11 = BlindComputeEscrow::sign_model_commitment(
            &prov_tree_h11,
            &prov_seed_h11,
            0,
            1,
            201,
            &buyer,
            50_000,
            10_000,
            100,
            &engine_h11,
            &poisoned_w,
            &bias,
        )
        .unwrap();

        let mut esc_h11 = BlindComputeEscrow::lock_bonded_authenticated(
            1,
            201,
            buyer,
            prov_addr_h11,
            50_000,
            10_000,
            100,
            enc_x,
            poisoned_w,
            bias,
            &prov_auth_h11,
            &engine_h11,
        )
        .unwrap();
        assert!(matches!(
            esc_h11.verify_locked_inputs(20_100, &engine_h11, &commit),
            Err(BlindEscrowError::ProviderModelTamperAborted {
                escrow_id: 201,
                buyer_refund: 50_000,
                provider_bond_slashed: 10_000,
                ..
            })
        ));
        assert_eq!(esc_h11.state, EscrowState::AbortedProviderModelTamper);
        assert!(
            matches!(
                esc_h11.slash_buyer_tamper_bond(&prov_addr_h11),
                Err(BlindEscrowError::AlreadySettled(
                    EscrowState::AbortedProviderModelTamper
                ))
            ),
            "H-11: provider must NEVER collect 20% tamper bond after poisoning model commitment"
        );
        let refund = esc_h11.claim_timeout_refund(&buyer, 10).unwrap();
        assert_eq!(refund.buyer_refund, 50_000);
        assert_eq!(refund.provider_payout, 0);
        assert_eq!(refund.provider_bond_refund, 0);
        assert_eq!(refund.treasury_slash_burned, 10_000);

        // 2. L-13: Non-canonical claimed_output (>= PRIME_P) or non-sequential party_id MUST be
        // rejected BEFORE running SPDZ MAC checks or consuming triples (engine stays untainted!).
        let engine_l13 = SpdzProtocolEngine::new(cfg).unwrap();
        let x2 = vec![
            engine_l13.deal_secret(7).unwrap(),
            engine_l13.deal_secret(11).unwrap(),
        ];
        let w2 = vec![
            engine_l13.deal_secret(3).unwrap(),
            engine_l13.deal_secret(5).unwrap(),
        ];
        let b2 = engine_l13.deal_secret(2).unwrap();
        let mut esc_l13 = BlindComputeEscrow::lock_verified(
            202,
            20_200,
            buyer,
            provider,
            10_000,
            100,
            x2,
            w2.clone(),
            b2.clone(),
            &engine_l13,
            &commit,
        )
        .unwrap()
        .into_verified()
        .unwrap();
        let mut noncanon_y = engine_l13.deal_secret(7 * 3 + 11 * 5 + 2).unwrap();
        noncanon_y.shares_mut()[0].value += PRIME_P; // congruent mod P, but non-canonical!
        assert!(
            matches!(
                esc_l13.execute_and_settle(
                    &provider,
                    20_300,
                    10,
                    &engine_l13,
                    &w2,
                    &b2,
                    noncanon_y,
                    vec![], // rejected before checking triples
                    &commit,
                ),
                Err(BlindEscrowError::InvalidParameters(_))
            ),
            "L-13: non-canonical claimed_output must be rejected before settlement"
        );
        assert!(!engine_l13.is_tainted(), "L-13: structural rejection must not taint engine");
        assert_eq!(esc_l13.state, EscrowState::Locked);

        // Canonical claimed_output still settles cleanly!
        let canon_y = engine_l13.deal_secret(7 * 3 + 11 * 5 + 2).unwrap();
        let settled = esc_l13
            .execute_and_settle(
                &provider,
                20_400,
                10,
                &engine_l13,
                &w2,
                &b2,
                canon_y,
                make_triples(&engine_l13, 5, &commit),
                &commit,
            )
            .unwrap();
        assert_eq!(settled.state, EscrowState::ReleasedToProvider);
        assert_eq!(settled.provider_payout, 10_000);
        let opened = engine_l13
            .open_and_mac_check(20_500, settled.verified_output_shares.as_ref().unwrap(), &commit)
            .unwrap();
        assert_eq!(opened, 7 * 3 + 11 * 5 + 2);
    }

    #[test]
    fn test_r12_h13_unauthenticated_buyer_model_tamper_slashes_buyer_and_blocks_free_refund() {
        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let buyer = [0xA1u8; 32];
        let prov_seed = OtsSecretSeed::from_parts([0xB1u8; 32], [0xB2u8; 32]);
        let prov_tree =
            OtsMerkleTree::from_seed(&prov_seed, prov_seed.derive_pub_seed(), 4).unwrap();
        let provider = prov_tree.public_key().root;

        // 1. Malicious buyer calls `lock_bonded` with valid `buyer_inputs` and 1-bit MAC tamper on
        //    unauthenticated `committed_weights` hoping to taint the SPDZ epoch and exit penalty-free.
        let engine = SpdzProtocolEngine::new(cfg.clone()).unwrap();
        let x = vec![engine.deal_secret(5).unwrap(), engine.deal_secret(9).unwrap()];
        let mut tampered_w = vec![engine.deal_secret(3).unwrap(), engine.deal_secret(7).unwrap()];
        tampered_w[0].shares_mut()[0].mac =
            vernam_rs::field::add_mod(tampered_w[0].shares()[0].mac, 1);
        let bias = engine.deal_secret(4).unwrap();

        let mut esc = BlindComputeEscrow::lock_bonded(
            901,
            buyer,
            provider,
            10_000,
            100,
            x.clone(),
            tampered_w.clone(),
            bias.clone(),
            &engine,
        )
        .unwrap();
        assert!(!esc.is_provider_model_authenticated());
        assert!(matches!(
            esc.verify_locked_inputs(90_100, &engine, &commit),
            Err(BlindEscrowError::BuyerInputTamperSlashed {
                escrow_id: 901,
                penalty_slashed: 2_000,
                buyer_refund_after_deadline: 8_000,
                ..
            })
        ));
        assert_eq!(esc.state, EscrowState::AbortedBuyerInputTamper);
        // Buyer CANNOT obtain a penalty-free refund via `refund_after_abort`.
        assert!(esc.refund_after_abort(&buyer).is_err());
        // Griefing penalty is burned to protocol treasury (NEVER paid to provider_addr!); buyer receives only 80%.
        let slashed = esc.slash_buyer_tamper_bond(&provider).unwrap();
        assert_eq!(slashed.provider_payout, 0);
        assert_eq!(slashed.treasury_slash_burned, 2_000);
        assert_eq!(slashed.buyer_refund, 8_000);

        // 2. Same attack directly via `execute_and_settle` also slashes buyer bond (no free refund).
        let engine2 = SpdzProtocolEngine::new(cfg.clone()).unwrap();
        let x2 = vec![engine2.deal_secret(5).unwrap(), engine2.deal_secret(9).unwrap()];
        let good_w2 = vec![engine2.deal_secret(3).unwrap(), engine2.deal_secret(7).unwrap()];
        let mut tampered_w2 = good_w2.clone();
        tampered_w2[0].shares_mut()[1].mac =
            vernam_rs::field::add_mod(tampered_w2[0].shares()[1].mac, 1);
        let bias2 = engine2.deal_secret(4).unwrap();
        let mut esc2 = BlindComputeEscrow::lock_bonded(
            902,
            buyer,
            provider,
            10_000,
            100,
            x2,
            tampered_w2,
            bias2.clone(),
            &engine2,
        )
        .unwrap();
        let y2 = engine2.deal_secret(82).unwrap();
        assert!(matches!(
            esc2.execute_and_settle(
                &provider,
                90_200,
                10,
                &engine2,
                &good_w2,
                &bias2,
                y2,
                vec![],
                &commit,
            ),
            Err(BlindEscrowError::BuyerInputTamperSlashed {
                escrow_id: 902,
                penalty_slashed: 2_000,
                buyer_refund_after_deadline: 8_000,
                ..
            })
        ));
        assert_eq!(esc2.state, EscrowState::AbortedBuyerInputTamper);

        // 3. Forged/wrong-escrow_id/wrong-epoch provider signature is rejected upfront at
        //    `lock_bonded_authenticated` with ZERO SPDZ engine tainting!
        let engine3 = SpdzProtocolEngine::new(cfg).unwrap();
        let x3 = vec![engine3.deal_secret(5).unwrap(), engine3.deal_secret(9).unwrap()];
        let w3 = vec![engine3.deal_secret(3).unwrap(), engine3.deal_secret(7).unwrap()];
        let b3 = engine3.deal_secret(4).unwrap();
        let auth_wrong_id = BlindComputeEscrow::sign_model_commitment(
            &prov_tree,
            &prov_seed,
            0,
            1,
            999, // wrong escrow_id!
            &buyer,
            10_000,
            2_000,
            100,
            &engine3,
            &w3,
            &b3,
        )
        .unwrap();
        assert_eq!(
            BlindComputeEscrow::lock_bonded_authenticated(
                1,
                903,
                buyer,
                provider,
                10_000,
                2_000,
                100,
                x3.clone(),
                w3.clone(),
                b3.clone(),
                &auth_wrong_id,
                &engine3,
            )
            .err(),
            Some(BlindEscrowError::UnauthorizedCaller)
        );
        // LOW-04: Cross-chain replay (signature signed for chain_id = 1 presented on
        // expected_chain_id = 2) MUST be rejected with UnauthorizedCaller!
        let auth_chain1 = BlindComputeEscrow::sign_model_commitment(
            &prov_tree,
            &prov_seed,
            1,
            1,
            903,
            &buyer,
            10_000,
            2_000,
            100,
            &engine3,
            &w3,
            &b3,
        )
        .unwrap();
        assert_eq!(
            BlindComputeEscrow::lock_bonded_authenticated(
                2, // expected_chain_id = 2 != auth_chain1.chain_id = 1
                903,
                buyer,
                provider,
                10_000,
                2_000,
                100,
                x3.clone(),
                w3.clone(),
                b3.clone(),
                &auth_chain1,
                &engine3,
            )
            .err(),
            Some(BlindEscrowError::UnauthorizedCaller)
        );
        assert!(!engine3.is_tainted());
    }

    #[test]
    fn test_r14_h13_h14_m09_l08_external_taint_no_false_slash_commercial_binding_and_retained_escrow() {
        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let buyer = [0xA1u8; 32];
        let attacker_buyer = [0xEEu8; 32];
        let prov_seed = OtsSecretSeed::from_parts([0xC1u8; 32], [0xC2u8; 32]);
        let prov_tree =
            OtsMerkleTree::from_seed(&prov_seed, prov_seed.derive_pub_seed(), 4).unwrap();
        let provider = prov_tree.public_key().root;

        // 1. H-14: ProviderModelCommitmentAuth MUST cryptographically bind buyer_addr,
        // payment_amount, and deadline_epoch under VRNM_BCE_MODEL_COMMIT_V3!
        let engine = SpdzProtocolEngine::new(cfg.clone()).unwrap();
        let x = vec![engine.deal_secret(5).unwrap(), engine.deal_secret(9).unwrap()];
        let w = vec![engine.deal_secret(3).unwrap(), engine.deal_secret(7).unwrap()];
        let b = engine.deal_secret(4).unwrap();
        let auth = BlindComputeEscrow::sign_model_commitment(
            &prov_tree,
            &prov_seed,
            0,
            1,
            1001,
            &buyer,
            50_000,
            10_000,
            200,
            &engine,
            &w,
            &b,
        )
        .unwrap();

        // Substituting buyer_addr -> REJECTED!
        assert_eq!(
            BlindComputeEscrow::lock_bonded_authenticated(
                1,
                1001,
                attacker_buyer,
                provider,
                50_000,
                10_000,
                200,
                x.clone(),
                w.clone(),
                b.clone(),
                &auth,
                &engine,
            )
            .err(),
            Some(BlindEscrowError::UnauthorizedCaller)
        );
        // Substituting payment_amount = 1 instead of 50_000 -> REJECTED!
        assert_eq!(
            BlindComputeEscrow::lock_bonded_authenticated(
                1,
                1001,
                buyer,
                provider,
                1,
                10_000,
                200,
                x.clone(),
                w.clone(),
                b.clone(),
                &auth,
                &engine,
            )
            .err(),
            Some(BlindEscrowError::UnauthorizedCaller)
        );
        // Substituting deadline_epoch = 1 instead of 200 -> REJECTED!
        assert_eq!(
            BlindComputeEscrow::lock_bonded_authenticated(
                1,
                1001,
                buyer,
                provider,
                50_000,
                10_000,
                1,
                x.clone(),
                w.clone(),
                b.clone(),
                &auth,
                &engine,
            )
            .err(),
            Some(BlindEscrowError::UnauthorizedCaller)
        );
        // Exact matching commercial terms succeed cleanly!
        let ok_esc = BlindComputeEscrow::lock_bonded_authenticated(
            1,
            1001,
            buyer,
            provider,
            50_000,
            10_000,
            200,
            x,
            w,
            b,
            &auth,
            &engine,
        );
        assert!(ok_esc.is_ok());

        // 2. H-13: External SPDZ EpochTaintLatch / OpeningBusy certificate (`SPDZ_MAC_KEY_EPOCH_TAINTED`)
        // MUST classify as non-buyer abort (`is_non_buyer_mac_abort == true`) so an innocent buyer
        // is NEVER falsely slashed 20%!
        let external_taint_cert = vernam_rs::spdz_mpc::BlameCertificate::new(
            777,
            None,
            None,
            vernam_rs::spdz_mpc::CheaterReason::GlobalMacCheckAbort,
            b"SPDZ_MAC_KEY_EPOCH_TAINTED".to_vec(),
        );
        assert!(is_non_buyer_mac_abort(&external_taint_cert));
        let real_buyer_mac_cert = vernam_rs::spdz_mpc::BlameCertificate::new(
            777,
            None,
            None,
            vernam_rs::spdz_mpc::CheaterReason::GlobalMacCheckAbort,
            b"OPENED_VALUE_AND_RESIDUAL".to_vec(),
        );
        assert!(!is_non_buyer_mac_abort(&real_buyer_mac_cert));

        // 3. M-09: `lock_verified_authenticated` retains the slashable escrow on buyer input MAC
        // tamper even while tainting `SpdzProtocolEngine`, enabling immediate provider slashing!
        let engine_m09 = SpdzProtocolEngine::new(cfg).unwrap();
        let mut bad_x = vec![
            engine_m09.deal_secret(5).unwrap(),
            engine_m09.deal_secret(9).unwrap(),
        ];
        bad_x[0].shares_mut()[0].mac = vernam_rs::field::add_mod(bad_x[0].shares()[0].mac, 42);
        let w_m09 = vec![
            engine_m09.deal_secret(3).unwrap(),
            engine_m09.deal_secret(7).unwrap(),
        ];
        let b_m09 = engine_m09.deal_secret(4).unwrap();
        let auth_m09 = BlindComputeEscrow::sign_model_commitment(
            &prov_tree,
            &prov_seed,
            2,
            1,
            1002,
            &buyer,
            25_000,
            5_000,
            200,
            &engine_m09,
            &w_m09,
            &b_m09,
        )
        .unwrap();
        let locked = BlindComputeEscrow::lock_verified_authenticated(
            1,
            1002,
            10_002,
            buyer,
            provider,
            25_000,
            5_000,
            200,
            bad_x,
            w_m09,
            b_m09,
            &auth_m09,
            &engine_m09,
            &commit,
        )
        .expect("M-09: must retain slashable escrow");
        assert!(engine_m09.is_tainted());
        match locked {
            VerifiedEscrowLock::BuyerTamperSlashable {
                mut escrow,
                penalty_slashed,
                ..
            } => {
                assert_eq!(penalty_slashed, 5_000);
                assert_eq!(escrow.state, EscrowState::AbortedBuyerInputTamper);
                let out = escrow.slash_buyer_tamper_bond(&provider).unwrap();
                assert_eq!(out.provider_payout, 0);
                assert_eq!(out.treasury_slash_burned, 5_000);
                assert_eq!(out.provider_bond_refund, 5_000);
                assert_eq!(out.buyer_refund, 20_000);
            }
            other => panic!("expected BuyerTamperSlashable, got {other:?}"),
        }
    }

    #[test]
    fn test_r15_med16_spdz_epoch_fingerprint_independent_of_alpha_shares() {
        use std::sync::Arc;
        use vernam_primitives::spdz::EpochTaintLatch;
        use vernam_rs::spdz_mpc::{SpdzCommitteeConfig, SpdzPartyKey};

        let cfg = SpdzCommitteeConfig::default_for_parties(3).unwrap();
        let keys_1 = vec![
            SpdzPartyKey::new(0, 111).unwrap(),
            SpdzPartyKey::new(1, 222).unwrap(),
            SpdzPartyKey::new(2, 333).unwrap(),
        ];
        let keys_2 = vec![
            SpdzPartyKey::new(0, 999).unwrap(),
            SpdzPartyKey::new(1, 888).unwrap(),
            SpdzPartyKey::new(2, 777).unwrap(),
        ];
        // H-11 + MED-16: Two separate engine instances (simulating Provider on Host A and Validator
        // on Host B, or post-restart node) with the SAME public consensus (shard_id, epoch_id)
        // compute the EXACT SAME deterministic fingerprint, even with different alpha_shares!
        let eng_host_a = SpdzProtocolEngine::from_party_keys_with_latch(
            cfg.clone(),
            keys_1.clone(),
            Arc::new(EpochTaintLatch::new(7, 42)),
        )
        .unwrap();
        let eng_host_b = SpdzProtocolEngine::from_party_keys_with_latch(
            cfg.clone(),
            keys_2,
            Arc::new(EpochTaintLatch::new(7, 42)),
        )
        .unwrap();
        // A different consensus epoch (epoch 43) with IDENTICAL alpha_shares produces a distinct ID!
        let eng_next_epoch = SpdzProtocolEngine::from_party_keys_with_latch(
            cfg,
            keys_1,
            Arc::new(EpochTaintLatch::new(7, 43)),
        )
        .unwrap();

        let fp_a = BlindComputeEscrow::compute_spdz_epoch_fingerprint(&eng_host_a);
        let fp_b = BlindComputeEscrow::compute_spdz_epoch_fingerprint(&eng_host_b);
        let fp_next = BlindComputeEscrow::compute_spdz_epoch_fingerprint(&eng_next_epoch);

        assert_eq!(fp_a, fp_b);
        assert_ne!(fp_a, fp_next);

        // Must NEVER equal the old unsalted SHA3-256 over secret alpha_shares!
        let mut legacy_preimage = Vec::new();
        legacy_preimage.extend_from_slice(&(3u64).to_le_bytes());
        for pk in eng_host_a.party_keys() {
            legacy_preimage.extend_from_slice(&pk.party_id().to_le_bytes());
            legacy_preimage.extend_from_slice(&pk.alpha_share().to_le_bytes());
        }
        let legacy_fp =
            vernam_rs::keccak::sha3_256_domain(b"VRNM_BCE_SPDZ_EPOCH_V1", &legacy_preimage);
        assert_ne!(fp_a, legacy_fp);
        assert_ne!(fp_next, legacy_fp);
    }

    #[test]
    fn test_r16_h11_h12_cross_host_determinism_self_escrow_ban_and_provider_bond_slash() {
        use std::sync::Arc;
        use vernam_primitives::spdz::EpochTaintLatch;
        use vernam_rs::spdz_mpc::SpdzPartyKey;

        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let keys = vec![
            SpdzPartyKey::new(0, 11).unwrap(),
            SpdzPartyKey::new(1, 22).unwrap(),
            SpdzPartyKey::new(2, 33).unwrap(),
            SpdzPartyKey::new(3, 44).unwrap(),
        ];
        // H-11: Provider on Host A and Validator on Host B (separate Arc<EpochTaintLatch> with
        // identical consensus (shard_id=3, epoch_id=99)) MUST accept each other's signatures and
        // survive node restart without SpdzEpochMismatch!
        let host_a_engine = SpdzProtocolEngine::from_party_keys_with_latch(
            cfg.clone(),
            keys.clone(),
            Arc::new(EpochTaintLatch::new(3, 99)),
        )
        .unwrap();
        let host_b_engine = SpdzProtocolEngine::from_party_keys_with_latch(
            cfg,
            keys,
            Arc::new(EpochTaintLatch::new(3, 99)),
        )
        .unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let buyer = [0xB1u8; 32];
        let prov_seed = OtsSecretSeed::from_parts([0xD1u8; 32], [0xD2u8; 32]);
        let prov_tree =
            OtsMerkleTree::from_seed(&prov_seed, prov_seed.derive_pub_seed(), 4).unwrap();
        let provider = prov_tree.public_key().root;

        let x = vec![host_a_engine.deal_secret(4).unwrap(), host_a_engine.deal_secret(6).unwrap()];
        let w = vec![host_a_engine.deal_secret(5).unwrap(), host_a_engine.deal_secret(7).unwrap()];
        let b = host_a_engine.deal_secret(3).unwrap();

        // Provider signs on Host A; Validator verifies & locks on Host B -> MUST SUCCEED!
        let auth = BlindComputeEscrow::sign_model_commitment(
            &prov_tree,
            &prov_seed,
            0,
            1,
            500,
            &buyer,
            10_000,
            2_000,
            100,
            &host_a_engine,
            &w,
            &b,
        )
        .unwrap();
        let mut esc = BlindComputeEscrow::lock_bonded_authenticated(
            1,
            500,
            buyer,
            provider,
            10_000,
            2_000,
            100,
            x.clone(),
            w.clone(),
            b.clone(),
            &auth,
            &host_b_engine,
        )
        .expect("H-11: cross-host ProviderModelCommitmentAuth MUST verify on Host B");
        esc.verify_locked_inputs(50_000, &host_b_engine, &commit)
            .expect("H-11: verification on Host B / restarted node must NOT hit SpdzEpochMismatch");

        // H-12 vector 1: Self-escrow (`buyer_addr == provider_addr`) MUST be rejected!
        assert_eq!(
            BlindComputeEscrow::lock_bonded(
                501,
                buyer,
                buyer,
                10_000,
                100,
                x.clone(),
                w.clone(),
                b.clone(),
                &host_b_engine,
            )
            .err(),
            Some(BlindEscrowError::InvalidParameters(
                "buyer_addr and provider_addr must be distinct (self-escrow prohibited)"
            ))
        );

        // H-12 vector 2: Dust payment (< MIN_ESCROW_PAYMENT_VERN) MUST be rejected!
        assert!(BlindComputeEscrow::lock_bonded(
            502,
            buyer,
            provider,
            1,
            100,
            x.clone(),
            w.clone(),
            b.clone(),
            &host_b_engine,
        )
        .is_err());

        // H-12 vector 3: Under-bonded throwaway provider (`provider_bond < required_provider_bond`)
        // MUST be rejected BEFORE touching the shared SPDZ engine!
        let low_bond_auth = BlindComputeEscrow::sign_model_commitment(
            &prov_tree,
            &prov_seed,
            1,
            1,
            503,
            &buyer,
            10_000,
            1_999, // < required 2_000!
            100,
            &host_b_engine,
            &w,
            &b,
        )
        .unwrap();
        assert_eq!(
            BlindComputeEscrow::lock_bonded_authenticated(
                1,
                503,
                buyer,
                provider,
                10_000,
                1_999,
                100,
                x,
                w,
                b,
                &low_bond_auth,
                &host_b_engine,
            )
            .err(),
            Some(BlindEscrowError::InvalidParameters(
                "provider_bond must be >= buyer tamper penalty (required_provider_bond)"
            ))
        );
        assert!(!host_b_engine.is_tainted());
    }

    #[test]
    fn test_r17_high05_provider_runtime_spdz_mac_tamper_slashes_bond_to_treasury() {
        let cfg = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let buyer = [0xA1; 32];
        let prov_seed = OtsSecretSeed::from_master_seed(&[0xB1; 32]);
        let prov_tree = OtsMerkleTree::from_seed(&prov_seed, [0xB2; 32], 4).unwrap();
        let provider = prov_tree.public_key().root;
        let payment = 20_000u64;
        let bond = BlindComputeEscrow::required_provider_bond(payment);
        assert_eq!(bond, 4_000);

        // 1. Runtime tamper on `claimed_output` in `execute_and_settle` Step 0a MUST transition
        //    to `AbortedProviderModelTamper` and slash 100% of `provider_bond` to treasury!
        {
            let engine = SpdzProtocolEngine::new(cfg.clone()).unwrap();
            let x = vec![engine.deal_secret(7).unwrap(), engine.deal_secret(9).unwrap()];
            let w = vec![engine.deal_secret(3).unwrap(), engine.deal_secret(5).unwrap()];
            let b = engine.deal_secret(2).unwrap();
            let auth = BlindComputeEscrow::sign_model_commitment(
                &prov_tree,
                &prov_seed,
                0,
                1,
                901,
                &buyer,
                payment,
                bond,
                100,
                &engine,
                &w,
                &b,
            )
            .unwrap();
            let mut esc = BlindComputeEscrow::lock_verified_authenticated(
                1,
                901,
                5000,
                buyer,
                provider,
                payment,
                bond,
                100,
                x,
                w.clone(),
                b.clone(),
                &auth,
                &engine,
                &commit,
            )
            .unwrap()
            .into_verified()
            .unwrap();

            let mut bad_out = engine.deal_secret(7 * 3 + 9 * 5 + 2).unwrap();
            bad_out.shares_mut()[0].mac = add_mod(bad_out.shares()[0].mac, 1);

            let err = esc
                .execute_and_settle(
                    &provider,
                    5100,
                    50,
                    &engine,
                    &w,
                    &b,
                    bad_out,
                    make_triples(&engine, 5, &commit),
                    &commit,
                )
                .unwrap_err();
            assert!(matches!(
                err,
                BlindEscrowError::ProviderModelTamperAborted {
                    escrow_id: 901,
                    buyer_refund: 20_000,
                    provider_bond_slashed: 4_000,
                    ..
                }
            ));
            assert_eq!(esc.state, EscrowState::AbortedProviderModelTamper);
            assert!(engine.is_tainted());

            // Tampering provider CANNOT reclaim slashed bond via MED-02 recovery path!
            assert_eq!(
                esc.reclaim_provider_bond_on_abort_or_expiry(&provider, 101),
                Err(BlindEscrowError::AlreadySettled(
                    EscrowState::AbortedProviderModelTamper
                ))
            );

            // Settlement burns 100% of provider_bond to treasury and refunds 100% to buyer!
            let out = esc.refund_after_abort(&buyer).unwrap();
            assert_eq!(out.buyer_refund, payment);
            assert_eq!(out.provider_payout, 0);
            assert_eq!(out.provider_bond_refund, 0);
            assert_eq!(out.treasury_slash_burned, bond);
            assert_eq!(
                out.provider_payout
                    + out.buyer_refund
                    + out.provider_bond_refund
                    + out.treasury_slash_burned,
                payment + bond
            );
        }

        // 2. Runtime tamper on `provider_weights` in Step 0b MUST also slash `provider_bond`!
        {
            let engine = SpdzProtocolEngine::new(cfg.clone()).unwrap();
            let x = vec![engine.deal_secret(4).unwrap()];
            let w = vec![engine.deal_secret(6).unwrap()];
            let b = engine.deal_secret(1).unwrap();
            let auth = BlindComputeEscrow::sign_model_commitment(
                &prov_tree,
                &prov_seed,
                1,
                1,
                902,
                &buyer,
                payment,
                bond,
                100,
                &engine,
                &w,
                &b,
            )
            .unwrap();
            let mut esc = BlindComputeEscrow::lock_verified_authenticated(
                1,
                902,
                5200,
                buyer,
                provider,
                payment,
                bond,
                100,
                x,
                w.clone(),
                b.clone(),
                &auth,
                &engine,
                &commit,
            )
            .unwrap()
            .into_verified()
            .unwrap();

            let mut bad_w = w.clone();
            bad_w[0].shares_mut()[1].mac = add_mod(bad_w[0].shares()[1].mac, 7);
            let good_out = engine.deal_secret(25).unwrap();
            let err = esc
                .execute_and_settle(
                    &provider,
                    5300,
                    50,
                    &engine,
                    &bad_w,
                    &b,
                    good_out,
                    make_triples(&engine, 4, &commit),
                    &commit,
                )
                .unwrap_err();
            assert!(matches!(
                err,
                BlindEscrowError::ProviderModelTamperAborted {
                    provider_bond_slashed: 4_000,
                    ..
                }
            ));
            assert_eq!(esc.state, EscrowState::AbortedProviderModelTamper);
        }

        // 3. Lock-time provider model tamper via `lock_verified_authenticated` MUST return
        //    `VerifiedEscrowLock::ProviderTamperSlashable` retaining the escrow for slashing!
        {
            let engine = SpdzProtocolEngine::new(cfg).unwrap();
            let x = vec![engine.deal_secret(2).unwrap()];
            let mut bad_w = vec![engine.deal_secret(3).unwrap()];
            bad_w[0].shares_mut()[0].mac = add_mod(bad_w[0].shares()[0].mac, 9);
            let b = engine.deal_secret(1).unwrap();
            let auth = BlindComputeEscrow::sign_model_commitment(
                &prov_tree,
                &prov_seed,
                2,
                1,
                903,
                &buyer,
                payment,
                bond,
                100,
                &engine,
                &bad_w,
                &b,
            )
            .unwrap();
            let locked = BlindComputeEscrow::lock_verified_authenticated(
                1,
                903,
                5400,
                buyer,
                provider,
                payment,
                bond,
                100,
                x,
                bad_w,
                b,
                &auth,
                &engine,
                &commit,
            )
            .unwrap();
            match locked {
                VerifiedEscrowLock::ProviderTamperSlashable {
                    mut escrow,
                    buyer_refund,
                    provider_bond_slashed,
                    ..
                } => {
                    assert_eq!(buyer_refund, payment);
                    assert_eq!(provider_bond_slashed, bond);
                    assert_eq!(escrow.state, EscrowState::AbortedProviderModelTamper);
                    let out = escrow.refund_after_abort(&buyer).unwrap();
                    assert_eq!(out.treasury_slash_burned, bond);
                    assert_eq!(out.provider_bond_refund, 0);
                }
                other => panic!("expected ProviderTamperSlashable, got {other:?}"),
            }
        }
    }

    #[test]
    fn test_r17_med02_honest_provider_reclaims_bond_on_abort_or_expiry() {
        let cfg = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let buyer = [0xC1; 32];
        let attacker = [0xEE; 32];
        let prov_seed = OtsSecretSeed::from_master_seed(&[0xD1; 32]);
        let prov_tree = OtsMerkleTree::from_seed(&prov_seed, [0xD2; 32], 4).unwrap();
        let provider = prov_tree.public_key().root;
        let payment = 15_000u64;
        let bond = BlindComputeEscrow::required_provider_bond(payment);

        // 1. Expired `Locked` escrow when buyer disappears: provider reclaims bond past deadline!
        {
            let engine = SpdzProtocolEngine::new(cfg.clone()).unwrap();
            let x = vec![engine.deal_secret(5).unwrap()];
            let w = vec![engine.deal_secret(7).unwrap()];
            let b = engine.deal_secret(1).unwrap();
            let auth = BlindComputeEscrow::sign_model_commitment(
                &prov_tree,
                &prov_seed,
                0,
                1,
                910,
                &buyer,
                payment,
                bond,
                100,
                &engine,
                &w,
                &b,
            )
            .unwrap();
            let mut esc = BlindComputeEscrow::lock_verified_authenticated(
                1,
                910,
                6000,
                buyer,
                provider,
                payment,
                bond,
                100,
                x,
                w,
                b,
                &auth,
                &engine,
                &commit,
            )
            .unwrap()
            .into_verified()
            .unwrap();

            // Non-provider rejected.
            assert_eq!(
                esc.reclaim_provider_bond_on_abort_or_expiry(&attacker, 101),
                Err(BlindEscrowError::UnauthorizedCaller)
            );
            assert_eq!(
                esc.reclaim_provider_bond_on_abort_or_expiry(&buyer, 101),
                Err(BlindEscrowError::UnauthorizedCaller)
            );
            // Before/at deadline rejected (timeout-enforced!).
            assert_eq!(
                esc.reclaim_provider_bond_on_abort_or_expiry(&provider, 100),
                Err(BlindEscrowError::DeadlineNotReached {
                    current_epoch: 100,
                    deadline_epoch: 100,
                })
            );
            // Past deadline succeeds with exact conservation!
            let out = esc.reclaim_provider_bond_on_abort_or_expiry(&provider, 101).unwrap();
            assert_eq!(out.state, EscrowState::RefundedTimeout);
            assert_eq!(out.provider_payout, 0);
            assert_eq!(out.buyer_refund, payment);
            assert_eq!(out.provider_bond_refund, bond);
            assert_eq!(out.treasury_slash_burned, 0);
            // Terminal: double reclaim rejected.
            assert_eq!(
                esc.reclaim_provider_bond_on_abort_or_expiry(&provider, 102),
                Err(BlindEscrowError::AlreadySettled(EscrowState::RefundedTimeout))
            );
        }

        // 2. Non-provider `AbortedMacTamper` (e.g. routine SPDZ epoch rotation mismatch) when buyer
        //    is unresponsive: honest provider reclaims 100% of `provider_bond` past deadline!
        {
            use std::sync::Arc;
            use vernam_primitives::spdz::EpochTaintLatch;
            use vernam_rs::spdz_mpc::SpdzPartyKey;

            let keys = vec![
                SpdzPartyKey::new(0, 11).unwrap(),
                SpdzPartyKey::new(1, 22).unwrap(),
                SpdzPartyKey::new(2, 33).unwrap(),
                SpdzPartyKey::new(3, 44).unwrap(),
            ];
            let engine1 = SpdzProtocolEngine::from_party_keys_with_latch(
                cfg.clone(),
                keys.clone(),
                Arc::new(EpochTaintLatch::new(0, 1)),
            )
            .unwrap();
            let engine2 = SpdzProtocolEngine::from_party_keys_with_latch(
                cfg,
                keys,
                Arc::new(EpochTaintLatch::new(0, 2)),
            )
            .unwrap();
            let x = vec![engine1.deal_secret(3).unwrap()];
            let w = vec![engine1.deal_secret(4).unwrap()];
            let b = engine1.deal_secret(2).unwrap();
            let auth = BlindComputeEscrow::sign_model_commitment(
                &prov_tree,
                &prov_seed,
                1,
                1,
                911,
                &buyer,
                payment,
                bond,
                100,
                &engine1,
                &w,
                &b,
            )
            .unwrap();
            let mut esc = BlindComputeEscrow::lock_bonded_authenticated(
                1,
                911,
                buyer,
                provider,
                payment,
                bond,
                100,
                x,
                w,
                b,
                &auth,
                &engine1,
            )
            .unwrap();

            assert_eq!(
                esc.verify_locked_inputs(6100, &engine2, &commit),
                Err(BlindEscrowError::SpdzEpochMismatch)
            );
            assert_eq!(esc.state, EscrowState::AbortedMacTamper);
            assert_eq!(
                esc.reclaim_provider_bond_on_abort_or_expiry(&provider, 100),
                Err(BlindEscrowError::DeadlineNotReached {
                    current_epoch: 100,
                    deadline_epoch: 100,
                })
            );
            let out = esc.reclaim_provider_bond_on_abort_or_expiry(&provider, 101).unwrap();
            assert_eq!(out.state, EscrowState::RefundedMacTamper);
            assert_eq!(out.buyer_refund, payment);
            assert_eq!(out.provider_bond_refund, bond);
            assert_eq!(out.treasury_slash_burned, 0);
        }
    }
}
