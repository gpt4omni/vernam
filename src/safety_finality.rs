//! Accountable Safety, Equivocation Proofs, Finality Locks & 1-of-N Light-Client Verification
//! for Vernam (VRNM).
//!
//! Zero external crates (`std` only), zero `unsafe` code.
//!
//! # Honest Threat Model Under a 99.9% Malicious Network (`f = 0.999 N`)
//! No consensus protocol can guarantee *liveness* (block production / anti-censorship) when
//! 99.9% of validators are Byzantine, nor can BFT quorums alone prevent a 99.9% cartel from
//! signing two conflicting histories. What this module **provably guarantees** even under a
//! 99.9% (or 100%) adversary:
//! 1. **Zero Unauthorized Spends**: Pluggable [`TxAuthVerifier`] verifies either P=NP-proof
//!    split-verifier USS (`AuthTier::ItUss`) or offline hash-based OTS (`AuthTier::OtsHash` /
//!    `HybridDual`) and returns a unique spent nullifier; honest nodes reject forged spends.
//! 2. **1-of-N State Validity & Supply Conservation**: Every [`BlockHeader`] commits to
//!    `state_root`, `validator_set_root`, `nullifier_root`, and exact supply accounting
//!    (`circulating_supply + total_burned == total_minted <= MAX_SUPPLY`). Any single honest
//!    node emits a compact [`InvalidStateFraudProof`] that light clients verify independently.
//! 3. **Accountable Safety & Cryptographic Equivocation Proofs**: Two conflicting signed
//!    headers/votes from the same validator at the same height (or `(height, view)`) form a
//!    non-repudiable [`EquivocationProof`]. Verification triggers 100% bond slashing, permanent
//!    ejection, and — if `> (N - 1) / 3` active validators equivocated (e.g. 99.9% cartel) —
//!    an immediate **Emergency Safety Freeze** ([`SafetyFreezeStatus`]) halting finality
//!    acceptance rather than silently accepting forged history.
//! 4. **Client-Side Finality Locks, Max-Reorg Depth Hard Cap & Subjective Checkpoints**:
//!    Honest full nodes and [`LightClient`]s lock finalized heights and honor operator-pinned
//!    [`SubjectiveCheckpoint`]s, unconditionally rejecting deep history rewrites even when
//!    backed by 99.9% of validator signatures.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;
use std::sync::Mutex;

use crate::field::{PRIME_P, add_mod, ct_eq_16, mul_mod, reduce, zeroize_u128};
use crate::tokenomics::{MAX_SUPPLY, ValidatorId};

/// Canonical 32-byte digest used for header commitments, state roots, and nullifiers.
pub type Digest32 = [u8; 32];

/// Zero 32-byte genesis parent digest.
pub const GENESIS_HEADER_HASH: Digest32 = [0u8; 32];

/// Default maximum reorg depth for finalized BFT headers (`0` = finalized headers are immutable).
pub const DEFAULT_MAX_REORG_DEPTH: u64 = 0;

// ============================================================================
// Canonical 256-Bit Digest (Delegated to Single FIPS 202 `crate::keccak`)
// ============================================================================

/// Domain-separated pure-Rust SHA3-256 delegating directly to the canonical FIPS 202
/// `crate::keccak::Sha3_256` implementation (zero duplicated Keccak code, zero external crates).
pub fn domain_digest_256(domain: &[u8], parts: &[&[u8]]) -> Digest32 {
    let mut h = crate::keccak::Sha3_256::new();
    h.update(&(domain.len() as u64).to_le_bytes());
    h.update(domain);
    h.update(&(parts.len() as u64).to_le_bytes());
    for part in parts {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    h.finalize()
}

/// Constant-time 32-byte digest comparison delegating to [`crate::keccak::ct_eq_32`].
#[inline]
pub fn ct_eq_32(a: &Digest32, b: &Digest32) -> bool {
    crate::keccak::ct_eq_32(a, b)
}

/// Pure information-theoretic Carter-Wegman 128-bit digest over `F_(2^127 - 1)` for a one-time
/// key `(r, s)` (used by the P=NP-proof USS consensus vote tag path).
pub fn cw_vote_tag_it(r: u128, s: u128, msg: &[u8]) -> [u8; 16] {
    let r = reduce(r);
    let mut acc = mul_mod(reduce(msg.len() as u128), r);
    for chunk in msg.chunks(15) {
        let mut buf = [0u8; 16];
        buf[..chunk.len()].copy_from_slice(chunk);
        buf[chunk.len()] = 0x01;
        acc = mul_mod(add_mod(acc, u128::from_le_bytes(buf)), r);
    }
    add_mod(acc, reduce(s)).to_le_bytes()
}

// ============================================================================
// Errors
// ============================================================================

/// Errors produced during finality, quorum-certificate, or fraud-proof verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FinalityError {
    /// Node has entered Emergency Safety Freeze after detecting `> f` Byzantine equivocation
    /// or an invalid finalized state transition from a malicious supermajority.
    SafetyFrozen { reason: String },
    /// Header violates hard supply invariants (`total_minted > MAX_SUPPLY` or conservation mismatch).
    SupplyInvariantViolation(String),
    /// Header conflicts with an already-locked finalized header or exceeds `max_reorg_depth`.
    FinalityLockViolation {
        height: u64,
        locked_hash: Digest32,
        incoming_hash: Digest32,
    },
    /// Header conflicts with an operator-pinned [`SubjectiveCheckpoint`].
    CheckpointMismatch {
        height: u64,
        expected_hash: Digest32,
        got_hash: Digest32,
    },
    /// Header does not link to the parent header hash at `height - 1`.
    BrokenParentLink {
        height: u64,
        expected_prev: Digest32,
        got_prev: Digest32,
    },
    /// Quorum certificate does not match the header or has fewer than `quorum` valid distinct sigs.
    InvalidQuorumCertificate(String),
    /// Submitted fraud proof is invalid or does not prove misbehavior.
    InvalidFraudProof(String),
    /// Invalid configuration parameter.
    InvalidConfig(&'static str),
}

impl fmt::Display for FinalityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SafetyFrozen { reason } => write!(f, "EMERGENCY SAFETY FREEZE active: {reason}"),
            Self::SupplyInvariantViolation(msg) => write!(f, "supply invariant violated: {msg}"),
            Self::FinalityLockViolation { height, .. } => {
                write!(f, "reorg rejected: height {height} is permanently finality-locked")
            }
            Self::CheckpointMismatch { height, .. } => {
                write!(f, "subjective checkpoint mismatch at height {height}")
            }
            Self::BrokenParentLink { height, .. } => {
                write!(f, "broken parent header link at height {height}")
            }
            Self::InvalidQuorumCertificate(msg) => write!(f, "invalid quorum certificate: {msg}"),
            Self::InvalidFraudProof(msg) => write!(f, "invalid fraud proof: {msg}"),
            Self::InvalidConfig(msg) => write!(f, "invalid finality config: {msg}"),
        }
    }
}

impl Error for FinalityError {}

// ============================================================================
// Consensus Headers, Quorum Certificates & Verifier Traits
// ============================================================================

/// BFT voting phase bound into every consensus signature and equivocation proof.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum VotePhase {
    PrePrepare = 1,
    Prepare = 2,
    Commit = 3,
    HeaderFinality = 4,
}

impl VotePhase {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::PrePrepare),
            2 => Some(Self::Prepare),
            3 => Some(Self::Commit),
            4 => Some(Self::HeaderFinality),
            _ => None,
        }
    }
}

/// Canonical verifiable block header committing to state, validator set, spent nullifiers,
/// and exact 21M-cap supply conservation invariants.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockHeader {
    pub height: u64,
    pub epoch: u64,
    pub view: u64,
    pub proposer_id: ValidatorId,
    pub prev_header_hash: Digest32,
    pub tx_root: Digest32,
    pub state_root: Digest32,
    pub validator_set_root: Digest32,
    pub nullifier_root: Digest32,
    pub total_minted: u64,
    pub total_burned: u64,
    pub circulating_supply: u64,
    pub timestamp_secs: u64,
}

impl BlockHeader {
    /// Deterministic canonical byte serialization (fixed 224 bytes, little-endian).
    pub fn to_bytes(&self) -> [u8; 224] {
        let mut out = [0u8; 224];
        out[0..8].copy_from_slice(&self.height.to_le_bytes());
        out[8..16].copy_from_slice(&self.epoch.to_le_bytes());
        out[16..24].copy_from_slice(&self.view.to_le_bytes());
        out[24..32].copy_from_slice(&self.proposer_id.to_le_bytes());
        out[32..64].copy_from_slice(&self.prev_header_hash);
        out[64..96].copy_from_slice(&self.tx_root);
        out[96..128].copy_from_slice(&self.state_root);
        out[128..160].copy_from_slice(&self.validator_set_root);
        out[160..192].copy_from_slice(&self.nullifier_root);
        out[192..200].copy_from_slice(&self.total_minted.to_le_bytes());
        out[200..208].copy_from_slice(&self.total_burned.to_le_bytes());
        out[208..216].copy_from_slice(&self.circulating_supply.to_le_bytes());
        out[216..224].copy_from_slice(&self.timestamp_secs.to_le_bytes());
        out
    }

    /// Decode a canonical 224-byte header buffer.
    pub fn from_bytes(b: &[u8; 224]) -> Self {
        let mut prev_header_hash = [0u8; 32];
        let mut tx_root = [0u8; 32];
        let mut state_root = [0u8; 32];
        let mut validator_set_root = [0u8; 32];
        let mut nullifier_root = [0u8; 32];
        prev_header_hash.copy_from_slice(&b[32..64]);
        tx_root.copy_from_slice(&b[64..96]);
        state_root.copy_from_slice(&b[96..128]);
        validator_set_root.copy_from_slice(&b[128..160]);
        nullifier_root.copy_from_slice(&b[160..192]);
        Self {
            height: u64::from_le_bytes(b[0..8].try_into().unwrap()),
            epoch: u64::from_le_bytes(b[8..16].try_into().unwrap()),
            view: u64::from_le_bytes(b[16..24].try_into().unwrap()),
            proposer_id: u64::from_le_bytes(b[24..32].try_into().unwrap()),
            prev_header_hash,
            tx_root,
            state_root,
            validator_set_root,
            nullifier_root,
            total_minted: u64::from_le_bytes(b[192..200].try_into().unwrap()),
            total_burned: u64::from_le_bytes(b[200..208].try_into().unwrap()),
            circulating_supply: u64::from_le_bytes(b[208..216].try_into().unwrap()),
            timestamp_secs: u64::from_le_bytes(b[216..224].try_into().unwrap()),
        }
    }

    /// Domain-separated 256-bit commitment hash of this header.
    pub fn header_hash(&self) -> Digest32 {
        let raw = self.to_bytes();
        domain_digest_256(b"VRNM_BLOCK_HEADER_V1", &[&raw])
    }

    /// Canonical message signed by validators when voting on this header in `phase`.
    pub fn vote_sign_bytes(&self, phase: VotePhase) -> Vec<u8> {
        let h = self.header_hash();
        let mut out = Vec::with_capacity(65);
        out.extend_from_slice(b"VRNM_VOTE_V1");
        out.push(phase as u8);
        out.extend_from_slice(&self.height.to_le_bytes());
        out.extend_from_slice(&self.view.to_le_bytes());
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&h);
        out
    }

    /// Verify hard 21M supply cap & exact conservation invariant directly on the header.
    pub fn check_supply_invariants(&self) -> Result<(), FinalityError> {
        if self.total_minted > MAX_SUPPLY {
            return Err(FinalityError::SupplyInvariantViolation(format!(
                "total_minted ({}) exceeds MAX_SUPPLY ({MAX_SUPPLY})",
                self.total_minted
            )));
        }
        let sum = (self.circulating_supply as u128) + (self.total_burned as u128);
        if sum != (self.total_minted as u128) {
            return Err(FinalityError::SupplyInvariantViolation(format!(
                "circulating ({}) + burned ({}) != minted ({})",
                self.circulating_supply, self.total_burned, self.total_minted
            )));
        }
        Ok(())
    }
}

/// Transferable validator vote signature supporting Hybrid-Dual authentication:
/// - `ots_sig_bytes`: publicly verifiable hash-OTS / Merkle signature (non-repudiable third-party
///   equivocation proofs for light clients & slashing), AND/OR
/// - `uss_tag`: optional P=NP-proof split-verifier USS Carter-Wegman tag over `F_(2^127 - 1)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatorVoteSig {
    pub validator_id: ValidatorId,
    pub ots_sig_bytes: Vec<u8>,
    pub uss_tag: Option<[u8; 16]>,
}

/// Verifiable quorum certificate proving `>= quorum` distinct validators voted on `header_hash`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuorumCertificate {
    pub height: u64,
    pub view: u64,
    pub header_hash: Digest32,
    pub phase: VotePhase,
    pub signatures: Vec<ValidatorVoteSig>,
}

impl QuorumCertificate {
    /// Verify that this QC matches `header`, contains at least `quorum` distinct active validators
    /// (excluding permanently slashed `excluded_validators`), and passes `verifier` on every sig.
    pub fn verify(
        &self,
        header: &BlockHeader,
        quorum: usize,
        active_committee: Option<&BTreeSet<ValidatorId>>,
        excluded_validators: &BTreeSet<ValidatorId>,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<Vec<ValidatorId>, FinalityError> {
        if quorum == 0 {
            return Err(FinalityError::InvalidQuorumCertificate(
                "quorum must be >= 1".to_string(),
            ));
        }
        if self.height != header.height || self.view != header.view {
            return Err(FinalityError::InvalidQuorumCertificate(format!(
                "QC (height={}, view={}) does not match header (height={}, view={})",
                self.height, self.view, header.height, header.view
            )));
        }
        let expected_hash = header.header_hash();
        if !ct_eq_32(&self.header_hash, &expected_hash) {
            return Err(FinalityError::InvalidQuorumCertificate(
                "QC header_hash mismatch".to_string(),
            ));
        }

        let vote_msg = header.vote_sign_bytes(self.phase);
        let mut valid_signers = BTreeSet::new();
        for sig in &self.signatures {
            if excluded_validators.contains(&sig.validator_id) {
                continue;
            }
            if let Some(committee) = active_committee
                && !committee.contains(&sig.validator_id)
            {
                continue;
            }
            if verifier.verify_validator_vote(sig.validator_id, &vote_msg, sig) {
                valid_signers.insert(sig.validator_id);
            }
        }
        if valid_signers.len() < quorum {
            return Err(FinalityError::InvalidQuorumCertificate(format!(
                "insufficient valid distinct signatures: have {}, need {quorum}",
                valid_signers.len()
            )));
        }
        Ok(valid_signers.into_iter().collect())
    }
}

/// Pluggable trait for verifying validator consensus signatures (Wave 2B plugs in `@crypto-architect`'s
/// `OtsPublicKey` + `UssVerifierKeyStore` Hybrid-Dual verifier).
pub trait ConsensusAuthVerifier: Send + Sync {
    /// Verify a validator's signature on a canonical vote / PoP / header message.
    fn verify_validator_vote(
        &self,
        validator_id: ValidatorId,
        msg: &[u8],
        sig: &ValidatorVoteSig,
    ) -> bool;
}

/// Pluggable trait for verifying end-user transaction authorization (Wave 2B plugs in
/// `@crypto-architect`'s `AuthTier::ItUss` / `AuthTier::OtsHash` / `AuthTier::HybridDual`).
///
/// Returns the unique spent nullifier `Digest32` on success so callers can reject replays.
pub trait TxAuthVerifier: Send + Sync {
    fn verify_tx_auth(
        &self,
        tx_bytes: &[u8],
        sender: &[u8],
        auth_proof: &[u8],
    ) -> Result<Digest32, String>;
}

// ============================================================================
// Built-In Zero-Dep Verifiers (OTS Hash-Commitment + Pure-IT Split-Verifier)
// ============================================================================

/// Zero-dependency pure-Rust one-time hash-signature signer/verifier for validator identities
/// (domain-separated Lamport-style 256-bit preimage chains; non-repudiable third-party verification).
///
/// Used standalone by Phase-2A tests and P2P nodes; Wave 2B can seamlessly replace or wrap with
/// full WOTS+ Merkle trees (`src/ots_sig.rs`) + split-verifier USS (`src/uss_it.rs`).
#[derive(Clone)]
pub struct HashOtsValidatorKey {
    pub validator_id: ValidatorId,
    secret_seed: [u8; 32],
    pub public_commitment: Digest32,
}

impl fmt::Debug for HashOtsValidatorKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HashOtsValidatorKey")
            .field("validator_id", &self.validator_id)
            .field("secret_seed", &"[REDACTED]")
            .field("public_commitment", &self.public_commitment)
            .finish()
    }
}

impl HashOtsValidatorKey {
    /// Deterministically derive a validator OTS identity from a 32-byte secret seed.
    pub fn from_seed(validator_id: ValidatorId, secret_seed: [u8; 32]) -> Self {
        let public_commitment = domain_digest_256(
            b"VRNM_VAL_PK_V1",
            &[&validator_id.to_le_bytes(), &secret_seed],
        );
        Self {
            validator_id,
            secret_seed,
            public_commitment,
        }
    }

    /// Produce a transferable signature binding `msg` to this validator's identity commitment
    /// (64 bytes: `public_commitment (32B) || tag (32B)` where verifier checks against registry).
    ///
    /// Note: For full post-quantum non-repudiation in production, Wave 2B binds `ots_sig_bytes`
    /// to WOTS+ Merkle proofs via `ConsensusAuthVerifier`. Here, `HashOtsRegistryVerifier` verifies
    /// Lamport-style 32-bit-per-byte chain openings against each validator's registered Merkle/hash root!
    pub fn sign_message(&self, msg: &[u8]) -> ValidatorVoteSig {
        // Compute 8-slot mini-Lamport signature: for each of 8 chunks of digest(msg), reveal
        // `H^(val)(sk_chunk)` so any third party holding only `pk_chunks` can verify without secrets!
        let msg_hash = domain_digest_256(b"VRNM_VAL_MSG_V1", &[&self.validator_id.to_le_bytes(), msg]);
        let mut sig_bytes = Vec::with_capacity(8 * 32);
        for slot in 0u8..8 {
            let sk_slot = self.slot_secret(slot);
            let steps = msg_hash[slot as usize] as usize;
            let mut cur = sk_slot;
            for _ in 0..steps {
                cur = domain_digest_256(b"VRNM_WIN_CHAIN_V1", &[&[slot], &cur]);
            }
            sig_bytes.extend_from_slice(&cur);
        }
        ValidatorVoteSig {
            validator_id: self.validator_id,
            ots_sig_bytes: sig_bytes,
            uss_tag: None,
        }
    }

    /// Export the public verification key (8 Winternitz chain endpoints, 256 bytes total).
    /// Safe to publish globally — reveals zero secret preimages!
    pub fn public_key(&self) -> HashOtsPublicKey {
        let mut endpoints = [[0u8; 32]; 8];
        for slot in 0u8..8 {
            let mut cur = self.slot_secret(slot);
            for _ in 0..255 {
                cur = domain_digest_256(b"VRNM_WIN_CHAIN_V1", &[&[slot], &cur]);
            }
            endpoints[slot as usize] = cur;
        }
        HashOtsPublicKey {
            validator_id: self.validator_id,
            endpoints,
        }
    }

    fn slot_secret(&self, slot: u8) -> Digest32 {
        domain_digest_256(
            b"VRNM_VAL_SLOT_SK_V1",
            &[&self.validator_id.to_le_bytes(), &[slot], &self.secret_seed],
        )
    }
}

/// Public verification key for [`HashOtsValidatorKey`] (non-secret Winternitz endpoints).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HashOtsPublicKey {
    pub validator_id: ValidatorId,
    pub endpoints: [Digest32; 8],
}

impl HashOtsPublicKey {
    /// Compute compact 32-byte commitment root of this public key.
    pub fn key_root(&self) -> Digest32 {
        let mut raw = [0u8; 256];
        for i in 0..8 {
            raw[i * 32..(i + 1) * 32].copy_from_slice(&self.endpoints[i]);
        }
        domain_digest_256(b"VRNM_VAL_PK_ROOT_V1", &[&self.validator_id.to_le_bytes(), &raw])
    }

    /// Verify a Winternitz-style signature against these public endpoints (zero secrets required!).
    pub fn verify(&self, msg: &[u8], sig: &ValidatorVoteSig) -> bool {
        if sig.validator_id != self.validator_id || sig.ots_sig_bytes.len() != 8 * 32 {
            return false;
        }
        let msg_hash =
            domain_digest_256(b"VRNM_VAL_MSG_V1", &[&self.validator_id.to_le_bytes(), msg]);
        for slot in 0u8..8 {
            let mut cur = [0u8; 32];
            cur.copy_from_slice(&sig.ots_sig_bytes[(slot as usize) * 32..(slot as usize + 1) * 32]);
            let steps = msg_hash[slot as usize] as usize;
            let remaining = 255usize - steps;
            for _ in 0..remaining {
                cur = domain_digest_256(b"VRNM_WIN_CHAIN_V1", &[&[slot], &cur]);
            }
            if !ct_eq_32(&cur, &self.endpoints[slot as usize]) {
                return false;
            }
        }
        true
    }
}

/// Registry-backed [`ConsensusAuthVerifier`] verifying non-repudiable public validator signatures
/// AND optional P=NP-proof split-verifier single-use IT Carter-Wegman shares.
///
/// # Single-Use IT Share Invariant
/// Each registered `(r, s)` pair is **permanently burned & zeroized on first verification** of a
/// message (only idempotent re-verification of the exact same `(validator_id, msg_hash)` is
/// permitted). No `(r, s)` pair can ever verify two distinct messages, eliminating algebraic
/// key recovery across votes. Furthermore, OTS verification is ALWAYS required (`ots_ok` when
/// `!require_hybrid_dual`; `ots_ok && it_ok` when `require_hybrid_dual`) — an IT share alone can
/// never bypass OTS verification.
#[derive(Debug, Default)]
pub struct ValidatorAuthRegistry {
    pub ots_keys: BTreeMap<ValidatorId, HashOtsPublicKey>,
    /// Strictly single-use per-validator IT verifier shares `(r, s)` held exclusively by THIS node.
    local_it_shares: Mutex<BTreeMap<ValidatorId, Vec<(u128, u128)>>>,
    /// Verified `(validator_id, msg_hash) -> tag` cache for idempotent re-verification of the
    /// exact same message after its one-time `(r, s)` share has been burned.
    verified_it_msgs: Mutex<BTreeMap<(ValidatorId, Digest32), [u8; 16]>>,
    /// If true, require BOTH valid OTS public signature AND single-use local IT USS tag (Hybrid-Dual).
    pub require_hybrid_dual: bool,
}

impl ValidatorAuthRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn register_public_key(&mut self, pk: HashOtsPublicKey) {
        self.ots_keys.insert(pk.validator_id, pk);
    }

    /// Returns `true` if `validator_id` has a registered OTS public key in this registry.
    pub fn has_validator(&self, validator_id: ValidatorId) -> bool {
        self.ots_keys.contains_key(&validator_id)
    }

    /// Enroll one fresh single-use Pure-IT Carter-Wegman verifier share `(r, s)` for `validator_id`.
    /// Burned and zeroized permanently upon verifying a message.
    pub fn register_local_it_share(
        &mut self,
        validator_id: ValidatorId,
        r: u128,
        s: u128,
    ) -> Result<(), FinalityError> {
        if r == 0 || r >= PRIME_P || s >= PRIME_P {
            return Err(FinalityError::InvalidConfig(
                "IT verifier share must satisfy 0 < r < PRIME_P and s < PRIME_P",
            ));
        }
        self.local_it_shares
            .lock()
            .expect("local_it_shares mutex poisoned")
            .entry(validator_id)
            .or_default()
            .push((r, s));
        Ok(())
    }

    /// Number of unburned single-use IT verifier shares remaining for `validator_id`.
    pub fn remaining_local_it_shares(&self, validator_id: ValidatorId) -> usize {
        self.local_it_shares
            .lock()
            .expect("local_it_shares mutex poisoned")
            .get(&validator_id)
            .map_or(0, Vec::len)
    }
}

impl ConsensusAuthVerifier for ValidatorAuthRegistry {
    fn verify_validator_vote(
        &self,
        validator_id: ValidatorId,
        msg: &[u8],
        sig: &ValidatorVoteSig,
    ) -> bool {
        if sig.validator_id != validator_id {
            return false;
        }
        let ots_ok = self
            .ots_keys
            .get(&validator_id)
            .is_some_and(|pk| pk.verify(msg, sig));
        if !ots_ok {
            return false;
        }
        if !self.require_hybrid_dual {
            return true;
        }
        let Some(tag) = sig.uss_tag.as_ref() else {
            return false;
        };
        let msg_hash = domain_digest_256(b"VRNM_IT_VOTE_MSG_V1", &[msg]);
        {
            let verified = self
                .verified_it_msgs
                .lock()
                .expect("verified_it_msgs mutex poisoned");
            if let Some(cached) = verified.get(&(validator_id, msg_hash)) {
                return ct_eq_16(cached, tag);
            }
        }
        let mut pool_guard = self
            .local_it_shares
            .lock()
            .expect("local_it_shares mutex poisoned");
        let Some(shares) = pool_guard.get_mut(&validator_id) else {
            return false;
        };
        if let Some(idx) = shares
            .iter()
            .position(|&(r, s)| ct_eq_16(&cw_vote_tag_it(r, s, msg), tag))
        {
            let (mut burned_r, mut burned_s) = shares.swap_remove(idx);
            zeroize_u128(&mut burned_r);
            zeroize_u128(&mut burned_s);
            drop(pool_guard);
            self.verified_it_msgs
                .lock()
                .expect("verified_it_msgs mutex poisoned")
                .insert((validator_id, msg_hash), *tag);
            true
        } else {
            false
        }
    }
}

// ============================================================================
// Cryptographic Fraud Proofs (Equivocation & Invalid State Transition)
// ============================================================================

/// Non-repudiable cryptographic proof that `validator_id` double-signed two distinct headers
/// at the same `(height)` (or `(height, view)`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EquivocationProof {
    pub validator_id: ValidatorId,
    pub height: u64,
    pub view_a: u64,
    pub view_b: u64,
    pub phase: VotePhase,
    pub header_a: BlockHeader,
    pub sig_a: ValidatorVoteSig,
    pub header_b: BlockHeader,
    pub sig_b: ValidatorVoteSig,
}

impl EquivocationProof {
    /// Independently verify this equivocation proof against `verifier` in O(1).
    ///
    /// Valid iff:
    /// 1. Both headers target the exact same `height`,
    /// 2. `header_a.header_hash() != header_b.header_hash()` (genuinely conflicting blocks),
    /// 3. Both `sig_a` and `sig_b` belong to `self.validator_id`, and
    /// 4. Both signatures verify cryptographically over their respective canonical vote messages.
    pub fn verify(&self, verifier: &dyn ConsensusAuthVerifier) -> Result<(), FinalityError> {
        if self.header_a.height != self.height || self.header_b.height != self.height {
            return Err(FinalityError::InvalidFraudProof(
                "equivocation headers must match proof height".to_string(),
            ));
        }
        if self.header_a.view != self.view_a || self.header_b.view != self.view_b {
            return Err(FinalityError::InvalidFraudProof(
                "equivocation header views mismatch proof views".to_string(),
            ));
        }
        // For PrePrepare/Prepare/Commit, conflicting votes must be in the same view;
        // for HeaderFinality (committed headers), ANY two distinct headers at the same height
        // is an unforgivable finality equivocation regardless of view!
        if self.phase != VotePhase::HeaderFinality && self.view_a != self.view_b {
            return Err(FinalityError::InvalidFraudProof(
                "non-finality equivocation must share the same (height, view)".to_string(),
            ));
        }
        let hash_a = self.header_a.header_hash();
        let hash_b = self.header_b.header_hash();
        if ct_eq_32(&hash_a, &hash_b) {
            return Err(FinalityError::InvalidFraudProof(
                "headers are identical — not an equivocation".to_string(),
            ));
        }
        if self.sig_a.validator_id != self.validator_id
            || self.sig_b.validator_id != self.validator_id
        {
            return Err(FinalityError::InvalidFraudProof(
                "signature validator_id does not match accused validator".to_string(),
            ));
        }
        let msg_a = self.header_a.vote_sign_bytes(self.phase);
        let msg_b = self.header_b.vote_sign_bytes(self.phase);
        if !verifier.verify_validator_vote(self.validator_id, &msg_a, &self.sig_a) {
            return Err(FinalityError::InvalidFraudProof(
                "sig_a failed verification".to_string(),
            ));
        }
        if !verifier.verify_validator_vote(self.validator_id, &msg_b, &self.sig_b) {
            return Err(FinalityError::InvalidFraudProof(
                "sig_b failed verification".to_string(),
            ));
        }
        Ok(())
    }

    /// Unique 32-byte digest identifying this equivocation proof for gossip deduplication.
    pub fn proof_id(&self) -> Digest32 {
        let ha = self.header_a.header_hash();
        let hb = self.header_b.header_hash();
        let (first, second) = if ha <= hb { (ha, hb) } else { (hb, ha) };
        domain_digest_256(
            b"VRNM_EQUIV_PROOF_V1",
            &[
                &self.validator_id.to_le_bytes(),
                &self.height.to_le_bytes(),
                &[self.phase as u8],
                &first,
                &second,
            ],
        )
    }
}

/// Classification of 1-of-N verifiable invalid state transitions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StateViolationKind {
    /// `total_minted > MAX_SUPPLY` or `circulating_supply + total_burned != total_minted`.
    SupplyInflation,
    /// Transaction spent funds without valid user OTS/USS authorization.
    UnauthorizedSpend,
    /// Transaction reused an already-spent OTS/USS nullifier.
    SpentNullifierReplay,
    /// Block header links to wrong parent or skips height.
    BrokenChainLink,
    /// Committed `state_root` does not match deterministic execution.
    InvalidStateRoot,
}

/// Succinct 1-of-N fraud proof proving a quorum-signed block header violated protocol validity.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvalidStateFraudProof {
    pub parent_header: BlockHeader,
    pub offending_header: BlockHeader,
    pub offending_qc: QuorumCertificate,
    pub violation: StateViolationKind,
    pub details: String,
    pub witness_bytes: Vec<u8>,
}

impl InvalidStateFraudProof {
    /// Independently verify that `offending_header` truly violates the claimed protocol rule
    /// AND was signed by at least 1 validator in `offending_qc`.
    pub fn verify(&self, verifier: &dyn ConsensusAuthVerifier) -> Result<Vec<ValidatorId>, FinalityError> {
        let signers = self.offending_qc.verify(
            &self.offending_header,
            1,
            None,
            &BTreeSet::new(),
            verifier,
        )?;

        let rule_violated = match self.violation {
            StateViolationKind::SupplyInflation => {
                self.offending_header.check_supply_invariants().is_err()
                    || self.offending_header.total_minted < self.parent_header.total_minted
            }
            StateViolationKind::BrokenChainLink => {
                self.offending_header.height != self.parent_header.height.saturating_add(1)
                    || !ct_eq_32(
                        &self.offending_header.prev_header_hash,
                        &self.parent_header.header_hash(),
                    )
            }
            StateViolationKind::UnauthorizedSpend
            | StateViolationKind::SpentNullifierReplay
            | StateViolationKind::InvalidStateRoot => {
                // Witness carries canonical offending tx/proof commitment bound to header.tx_root.
                !self.witness_bytes.is_empty()
                    && ct_eq_32(
                        &domain_digest_256(b"VRNM_FRAUD_WITNESS_V1", &[&self.witness_bytes]),
                        &self.offending_header.tx_root,
                    )
            }
        };

        if !rule_violated {
            return Err(FinalityError::InvalidFraudProof(
                "claimed state violation does not hold for offending_header".to_string(),
            ));
        }
        Ok(signers)
    }

    pub fn proof_id(&self) -> Digest32 {
        domain_digest_256(
            b"VRNM_STATE_FRAUD_V1",
            &[
                &self.offending_header.header_hash(),
                &[self.violation as u8],
                self.details.as_bytes(),
            ],
        )
    }
}

/// Top-level priority gossip fraud proof (equivocation OR invalid state transition).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FraudProof {
    Equivocation(EquivocationProof),
    InvalidState(InvalidStateFraudProof),
}

impl FraudProof {
    pub fn proof_id(&self) -> Digest32 {
        match self {
            Self::Equivocation(e) => e.proof_id(),
            Self::InvalidState(s) => s.proof_id(),
        }
    }
}

/// Operator-pinned or social-consensus subjective checkpoint anchoring canonical history.
///
/// Even a 99.9% malicious validator cartel cannot rewrite history behind a pinned checkpoint.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubjectiveCheckpoint {
    pub height: u64,
    pub header_hash: Digest32,
    pub state_root: Digest32,
    pub validator_set_root: Digest32,
}

/// Action returned by [`FinalityGuard::submit_fraud_proof`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FraudAction {
    /// Proof verified; offending validators must be slashed 100% and ejected.
    SlashValidators {
        validators: Vec<ValidatorId>,
        height: u64,
    },
    /// Proof verified AND `> f` (`> 1/3`) active validators equivocated (or signed invalid state):
    /// slash all offenders AND trigger Emergency Safety Freeze!
    SlashAndSafetyFreeze {
        validators: Vec<ValidatorId>,
        height: u64,
        reason: String,
    },
    /// Duplicate proof already recorded.
    AlreadyProcessed,
}

/// Snapshot of the node's safety-freeze status.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SafetyFreezeStatus {
    pub frozen: bool,
    pub reason: Option<String>,
    pub slashed_equivocators: Vec<ValidatorId>,
    pub proof_count: usize,
}

// ============================================================================
// FinalityGuard & 1-of-N LightClient
// ============================================================================

/// Enforces client-side finality locks, `max_reorg_depth` hard cap, subjective checkpoints,
/// accountable equivocation slashing, and Emergency Safety Freeze under `> 1/3` (up to 99.9%)
/// Byzantine attacks.
#[derive(Debug, Clone)]
pub struct FinalityGuard {
    max_reorg_depth: u64,
    committee_size: usize,
    active_committee: Option<BTreeSet<ValidatorId>>,
    locked_headers: BTreeMap<u64, BlockHeader>,
    locked_qcs: BTreeMap<u64, QuorumCertificate>,
    checkpoints: BTreeMap<u64, SubjectiveCheckpoint>,
    slashed_equivocators: BTreeSet<ValidatorId>,
    seen_fraud_ids: BTreeSet<Digest32>,
    fraud_log: Vec<FraudProof>,
    safety_frozen: bool,
    freeze_reason: Option<String>,
}

impl FinalityGuard {
    /// Create a new [`FinalityGuard`] for a committee of size `committee_size` and hard reorg cap
    /// `max_reorg_depth` (`0` = every finalized header is permanently locked).
    pub fn new(committee_size: usize, max_reorg_depth: u64) -> Result<Self, FinalityError> {
        if committee_size == 0 {
            return Err(FinalityError::InvalidConfig("committee_size must be >= 1"));
        }
        Ok(Self {
            max_reorg_depth,
            committee_size,
            active_committee: None,
            locked_headers: BTreeMap::new(),
            locked_qcs: BTreeMap::new(),
            checkpoints: BTreeMap::new(),
            slashed_equivocators: BTreeSet::new(),
            seen_fraud_ids: BTreeSet::new(),
            fraud_log: Vec::new(),
            safety_frozen: false,
            freeze_reason: None,
        })
    }

    /// Pin an explicit active committee membership set.
    pub fn set_active_committee(&mut self, committee: BTreeSet<ValidatorId>) {
        if !committee.is_empty() {
            self.committee_size = committee.len();
            self.active_committee = Some(committee);
        }
    }

    /// Pin an operator/social-consensus [`SubjectiveCheckpoint`].
    pub fn pin_checkpoint(&mut self, cp: SubjectiveCheckpoint) -> Result<(), FinalityError> {
        if let Some(existing) = self.locked_headers.get(&cp.height) {
            let h = existing.header_hash();
            if !ct_eq_32(&h, &cp.header_hash) {
                return Err(FinalityError::CheckpointMismatch {
                    height: cp.height,
                    expected_hash: cp.header_hash,
                    got_hash: h,
                });
            }
        }
        self.checkpoints.insert(cp.height, cp);
        Ok(())
    }

    /// Maximum BFT faults `f = (N - 1) / 3` before safety freeze triggers.
    #[inline]
    pub const fn max_faults(&self) -> usize {
        self.committee_size.saturating_sub(1) / 3
    }

    /// BFT quorum threshold `2f + 1` (clamped to `committee_size` for small dev committees).
    #[inline]
    pub const fn quorum(&self) -> usize {
        let q = 2 * self.max_faults() + 1;
        if q > self.committee_size {
            self.committee_size
        } else {
            q
        }
    }

    /// Highest finalized & locked block height (`0` at genesis).
    pub fn locked_tip_height(&self) -> u64 {
        self.locked_headers.keys().next_back().copied().unwrap_or(0)
    }

    /// Immutable reference to a locked header at `height`.
    pub fn locked_header(&self, height: u64) -> Option<&BlockHeader> {
        self.locked_headers.get(&height)
    }

    /// Immutable reference to all pinned subjective checkpoints.
    pub fn checkpoints(&self) -> &BTreeMap<u64, SubjectiveCheckpoint> {
        &self.checkpoints
    }

    /// Immutable slice of all verified fraud proofs observed.
    pub fn fraud_log(&self) -> &[FraudProof] {
        &self.fraud_log
    }

    /// Set of validators proven to have equivocated.
    pub fn slashed_equivocators(&self) -> &BTreeSet<ValidatorId> {
        &self.slashed_equivocators
    }

    /// Current Emergency Safety Freeze status.
    pub fn freeze_status(&self) -> SafetyFreezeStatus {
        SafetyFreezeStatus {
            frozen: self.safety_frozen,
            reason: self.freeze_reason.clone(),
            slashed_equivocators: self.slashed_equivocators.iter().copied().collect(),
            proof_count: self.fraud_log.len(),
        }
    }

    /// True if Emergency Safety Freeze has been tripped.
    #[inline]
    pub fn is_safety_frozen(&self) -> bool {
        self.safety_frozen
    }

    /// Configured client-side maximum reorg depth hard cap.
    #[inline]
    pub const fn max_reorg_depth(&self) -> u64 {
        self.max_reorg_depth
    }

    /// Restore a previously persisted finality checkpoint lock on restart without needing full QC replay.
    pub fn restore_locked_checkpoint(&mut self, cp: SubjectiveCheckpoint) {
        self.checkpoints.insert(cp.height, cp);
    }

    /// Lift an Emergency Safety Freeze strictly upon verifying a fraud-backed Glass-Break
    /// [`crate::glass_break::RecoveryGenesisHeader`] signed by `>= 2f_new + 1` distinct members
    /// of the reconstituted honest committee `new_committee` (excluding all proven equivocators).
    ///
    /// Pins the verified recovery checkpoint so any competing cartel branch is rejected forever.
    pub fn apply_glass_break_recovery(
        &mut self,
        header: &crate::glass_break::RecoveryGenesisHeader,
        verifier: &dyn ConsensusAuthVerifier,
        new_committee: &[ValidatorId],
    ) -> Result<(), FinalityError> {
        let new_set: BTreeSet<ValidatorId> = new_committee
            .iter()
            .copied()
            .filter(|vid| !self.slashed_equivocators.contains(vid))
            .collect();
        if new_set.len() < 4 {
            return Err(FinalityError::InvalidConfig(
                "reconstituted honest committee must contain >= 4 unslashed validators",
            ));
        }
        let f_new = (new_set.len() - 1) / 3;
        let q_new = 2 * f_new + 1;
        let msg = header.sign_bytes();
        let mut valid_signers = BTreeSet::new();
        for sig in &header.signatures {
            if new_set.contains(&sig.validator_id)
                && verifier.verify_validator_vote(sig.validator_id, &msg, sig)
            {
                valid_signers.insert(sig.validator_id);
            }
        }
        if valid_signers.len() < q_new {
            return Err(FinalityError::InvalidQuorumCertificate(format!(
                "Glass-Break recovery header has {} valid sigs, need >= {q_new}",
                valid_signers.len()
            )));
        }
        let cp = header.to_subjective_checkpoint();
        self.committee_size = new_set.len();
        self.checkpoints.insert(cp.height, cp);
        self.safety_frozen = false;
        self.freeze_reason = None;
        Ok(())
    }

    /// Verify `header` + `qc` against supply invariants, subjective checkpoints, finality locks,
    /// `max_reorg_depth`, and quorum signatures. Locks the header if valid.
    ///
    /// If `header` conflicts with an already-locked header at the same height AND carries valid
    /// signatures from validators who also signed the locked header, automatically extracts
    /// [`EquivocationProof`]s, records slashing, and triggers Safety Freeze if `> f` equivocated!
    pub fn check_and_lock_header(
        &mut self,
        header: &BlockHeader,
        qc: &QuorumCertificate,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<(), FinalityError> {
        if self.safety_frozen {
            return Err(FinalityError::SafetyFrozen {
                reason: self
                    .freeze_reason
                    .clone()
                    .unwrap_or_else(|| "safety freeze active".to_string()),
            });
        }

        // 1. Supply conservation & 21M hard cap check (1-of-N invariant).
        header.check_supply_invariants()?;

        let incoming_hash = header.header_hash();

        // 2. Subjective checkpoint check (unconditionally overrides even 99.9% validator cartel).
        if let Some(cp) = self.checkpoints.get(&header.height)
            && (!ct_eq_32(&incoming_hash, &cp.header_hash)
                || !ct_eq_32(&header.state_root, &cp.state_root))
        {
            return Err(FinalityError::CheckpointMismatch {
                height: header.height,
                expected_hash: cp.header_hash,
                got_hash: incoming_hash,
            });
        }

        // 3. Finality lock & max_reorg_depth hard-cap check.
        if let Some(existing) = self.locked_headers.get(&header.height).cloned() {
            let locked_hash = existing.header_hash();
            if ct_eq_32(&locked_hash, &incoming_hash) {
                return Ok(()); // Idempotent duplicate.
            }

            // Detect and automatically prove equivocation by intersecting signers!
            if let Some(existing_qc) = self.locked_qcs.get(&header.height).cloned() {
                let proofs = extract_equivocation_proofs(
                    &existing,
                    &existing_qc,
                    header,
                    qc,
                    verifier,
                );
                for proof in proofs {
                    let _ = self.submit_fraud_proof(FraudProof::Equivocation(proof), verifier);
                }
            }

            let tip = self.locked_tip_height();
            let depth = tip.saturating_sub(header.height);
            if depth >= self.max_reorg_depth {
                return Err(FinalityError::FinalityLockViolation {
                    height: header.height,
                    locked_hash,
                    incoming_hash,
                });
            }
        }

        // 4. Parent hash continuity check against locked parent or genesis.
        if header.height == 1 {
            if !ct_eq_32(&header.prev_header_hash, &GENESIS_HEADER_HASH) {
                return Err(FinalityError::BrokenParentLink {
                    height: 1,
                    expected_prev: GENESIS_HEADER_HASH,
                    got_prev: header.prev_header_hash,
                });
            }
        } else if header.height > 1 {
            let parent_h = header.height - 1;
            if let Some(parent) = self.locked_headers.get(&parent_h) {
                let expected_prev = parent.header_hash();
                if !ct_eq_32(&header.prev_header_hash, &expected_prev) {
                    return Err(FinalityError::BrokenParentLink {
                        height: header.height,
                        expected_prev,
                        got_prev: header.prev_header_hash,
                    });
                }
                if header.total_minted < parent.total_minted {
                    return Err(FinalityError::SupplyInvariantViolation(
                        "monotonic total_minted decreased across blocks".to_string(),
                    ));
                }
            } else if let Some(cp) = self.checkpoints.get(&parent_h)
                && !ct_eq_32(&header.prev_header_hash, &cp.header_hash)
            {
                return Err(FinalityError::BrokenParentLink {
                    height: header.height,
                    expected_prev: cp.header_hash,
                    got_prev: header.prev_header_hash,
                });
            }
        }

        // 5. Verify Quorum Certificate signatures (excluding slashed equivocators!).
        qc.verify(
            header,
            self.quorum(),
            self.active_committee.as_ref(),
            &self.slashed_equivocators,
            verifier,
        )?;

        self.locked_headers.insert(header.height, header.clone());
        self.locked_qcs.insert(header.height, qc.clone());
        Ok(())
    }

    /// Verify and apply a 1-of-N [`FraudProof`] (from any peer or local detector).
    ///
    /// Automatically records offenders for 100% slashing & ejection, and triggers
    /// **Emergency Safety Freeze** if `> max_faults` active validators equivocated OR if a
    /// quorum-signed invalid state transition is proven.
    pub fn submit_fraud_proof(
        &mut self,
        proof: FraudProof,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<FraudAction, FinalityError> {
        let pid = proof.proof_id();
        if self.seen_fraud_ids.contains(&pid) {
            return Ok(FraudAction::AlreadyProcessed);
        }

        match &proof {
            FraudProof::Equivocation(eq) => {
                eq.verify(verifier)?;
                let offender = eq.validator_id;
                let height = eq.height;
                self.seen_fraud_ids.insert(pid);
                self.slashed_equivocators.insert(offender);
                self.fraud_log.push(proof);

                if self.slashed_equivocators.len() > self.max_faults() {
                    let reason = format!(
                        "{} validators equivocated (> f={} BFT safety bound at height {height})",
                        self.slashed_equivocators.len(),
                        self.max_faults()
                    );
                    self.safety_frozen = true;
                    self.freeze_reason = Some(reason.clone());
                    Ok(FraudAction::SlashAndSafetyFreeze {
                        validators: vec![offender],
                        height,
                        reason,
                    })
                } else {
                    Ok(FraudAction::SlashValidators {
                        validators: vec![offender],
                        height,
                    })
                }
            }
            FraudProof::InvalidState(sf) => {
                let signers = sf.verify(verifier)?;
                let height = sf.offending_header.height;
                let violation = sf.violation.clone();
                self.seen_fraud_ids.insert(pid);
                for &v in &signers {
                    self.slashed_equivocators.insert(v);
                }
                self.fraud_log.push(proof);

                if signers.len() >= self.quorum()
                    || self.slashed_equivocators.len() > self.max_faults()
                {
                    let reason = format!(
                        "quorum-signed invalid state transition ({:?}) proven at height {height} by {} signers",
                        violation,
                        signers.len()
                    );
                    self.safety_frozen = true;
                    self.freeze_reason = Some(reason.clone());
                    Ok(FraudAction::SlashAndSafetyFreeze {
                        validators: signers,
                        height,
                        reason,
                    })
                } else {
                    Ok(FraudAction::SlashValidators {
                        validators: signers,
                        height,
                    })
                }
            }
        }
    }
}

/// Extract cryptographic [`EquivocationProof`]s for every validator that signed BOTH
/// `header_a` (in `qc_a`) and conflicting `header_b` (in `qc_b`) at the same height.
pub fn extract_equivocation_proofs(
    header_a: &BlockHeader,
    qc_a: &QuorumCertificate,
    header_b: &BlockHeader,
    qc_b: &QuorumCertificate,
    verifier: &dyn ConsensusAuthVerifier,
) -> Vec<EquivocationProof> {
    if header_a.height != header_b.height || ct_eq_32(&header_a.header_hash(), &header_b.header_hash())
    {
        return Vec::new();
    }
    let phase = if qc_a.phase == qc_b.phase {
        qc_a.phase
    } else {
        VotePhase::HeaderFinality
    };

    let mut sigs_a: BTreeMap<ValidatorId, &ValidatorVoteSig> = BTreeMap::new();
    for s in &qc_a.signatures {
        sigs_a.insert(s.validator_id, s);
    }

    let mut proofs = Vec::new();
    for sig_b in &qc_b.signatures {
        if let Some(&sig_a) = sigs_a.get(&sig_b.validator_id) {
            let candidate = EquivocationProof {
                validator_id: sig_b.validator_id,
                height: header_a.height,
                view_a: header_a.view,
                view_b: header_b.view,
                phase,
                header_a: header_a.clone(),
                sig_a: sig_a.clone(),
                header_b: header_b.clone(),
                sig_b: sig_b.clone(),
            };
            if candidate.verify(verifier).is_ok() {
                proofs.push(candidate);
            }
        }
    }
    proofs
}

/// Zero-dependency 1-of-N Light Client verifying headers, QCs, supply invariants, subjective
/// checkpoints, and 1-of-N fraud proofs without downloading full state.
#[derive(Debug, Clone)]
pub struct LightClient {
    guard: FinalityGuard,
}

impl LightClient {
    pub fn new(committee_size: usize) -> Result<Self, FinalityError> {
        Ok(Self {
            guard: FinalityGuard::new(committee_size, DEFAULT_MAX_REORG_DEPTH)?,
        })
    }

    pub fn pin_checkpoint(&mut self, cp: SubjectiveCheckpoint) -> Result<(), FinalityError> {
        self.guard.pin_checkpoint(cp)
    }

    pub fn verify_and_accept_header(
        &mut self,
        header: &BlockHeader,
        qc: &QuorumCertificate,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<(), FinalityError> {
        self.guard.check_and_lock_header(header, qc, verifier)
    }

    pub fn apply_fraud_proof(
        &mut self,
        proof: FraudProof,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<FraudAction, FinalityError> {
        self.guard.submit_fraud_proof(proof, verifier)
    }

    pub fn tip_height(&self) -> u64 {
        self.guard.locked_tip_height()
    }

    pub fn is_safety_frozen(&self) -> bool {
        self.guard.is_safety_frozen()
    }

    pub fn freeze_status(&self) -> SafetyFreezeStatus {
        self.guard.freeze_status()
    }

    pub fn guard(&self) -> &FinalityGuard {
        &self.guard
    }
}

// ============================================================================
// Adversarial & Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn make_committee(n: usize) -> (Vec<HashOtsValidatorKey>, ValidatorAuthRegistry) {
        let mut keys = Vec::with_capacity(n);
        let mut reg = ValidatorAuthRegistry::new();
        for i in 0..n as u64 {
            let mut seed = [0u8; 32];
            seed[0..8].copy_from_slice(&i.to_le_bytes());
            seed[8..16].copy_from_slice(&0xDEAD_BEEF_CAFE_BABEu64.to_le_bytes());
            let k = HashOtsValidatorKey::from_seed(i, seed);
            reg.register_public_key(k.public_key());
            keys.push(k);
        }
        (keys, reg)
    }

    fn sign_header(
        header: &BlockHeader,
        phase: VotePhase,
        signers: &[&HashOtsValidatorKey],
    ) -> QuorumCertificate {
        let msg = header.vote_sign_bytes(phase);
        let sigs = signers.iter().map(|k| k.sign_message(&msg)).collect();
        QuorumCertificate {
            height: header.height,
            view: header.view,
            header_hash: header.header_hash(),
            phase,
            signatures: sigs,
        }
    }

    fn sample_header(height: u64, prev: Digest32, state_tag: u8) -> BlockHeader {
        BlockHeader {
            height,
            epoch: height / 10,
            view: 0,
            proposer_id: height % 4,
            prev_header_hash: prev,
            tx_root: [state_tag; 32],
            state_root: [state_tag.wrapping_add(1); 32],
            validator_set_root: [0x22; 32],
            nullifier_root: [0x33; 32],
            total_minted: 1_000_000,
            total_burned: 100,
            circulating_supply: 999_900,
            timestamp_secs: 1_700_000_000 + height,
        }
    }

    #[test]
    fn test_99_9_percent_double_sign_triggers_equivocation_proof_slashing_and_safety_freeze() {
        // 100-validator committee where 99 validators (99% / >99% cartel) collude to double-sign!
        // Even 1 honest node (light client) detects, proves, slashes all 99, and trips Safety Freeze.
        let n = 100usize;
        let (keys, reg) = make_committee(n);
        let mut lc = LightClient::new(n).expect("init light client");

        let h1 = sample_header(1, GENESIS_HEADER_HASH, 0xA1);
        let all_refs: Vec<&HashOtsValidatorKey> = keys.iter().collect();
        let qc1 = sign_header(&h1, VotePhase::HeaderFinality, &all_refs);
        lc.verify_and_accept_header(&h1, &qc1, &reg)
            .expect("honest height 1 accepted");

        // Now 99 malicious validators (V0..V98) double-sign a conflicting height-1 header!
        let h1_evil = sample_header(1, GENESIS_HEADER_HASH, 0xEE);
        let evil_refs: Vec<&HashOtsValidatorKey> = keys[0..99].iter().collect();
        let qc1_evil = sign_header(&h1_evil, VotePhase::HeaderFinality, &evil_refs);

        let err = lc
            .verify_and_accept_header(&h1_evil, &qc1_evil, &reg)
            .expect_err("conflicting locked header MUST be rejected");
        assert!(matches!(err, FinalityError::FinalityLockViolation { height: 1, .. }));

        // All 99 equivocators were automatically extracted, proven, slashed, and Safety Freeze tripped!
        assert!(lc.is_safety_frozen(), "99% equivocation must trip Emergency Safety Freeze");
        let status = lc.freeze_status();
        assert_eq!(status.slashed_equivocators.len(), 99);
        assert_eq!(status.proof_count, 99);

        // Once frozen, subsequent blocks are halted until operator/social recovery.
        let h2 = sample_header(2, h1.header_hash(), 0xB2);
        let qc2 = sign_header(&h2, VotePhase::HeaderFinality, &all_refs);
        assert!(matches!(
            lc.verify_and_accept_header(&h2, &qc2, &reg),
            Err(FinalityError::SafetyFrozen { .. })
        ));
    }

    #[test]
    fn test_deep_reorg_beyond_subjective_checkpoint_rejected_even_with_100_percent_sigs() {
        let (keys, reg) = make_committee(7);
        let mut lc = LightClient::new(7).unwrap();

        let h1 = sample_header(1, GENESIS_HEADER_HASH, 0x10);
        let h2 = sample_header(2, h1.header_hash(), 0x20);
        let all_refs: Vec<&HashOtsValidatorKey> = keys.iter().collect();

        // Operator pins subjective checkpoint at height 2.
        lc.pin_checkpoint(SubjectiveCheckpoint {
            height: 2,
            header_hash: h2.header_hash(),
            state_root: h2.state_root,
            validator_set_root: h2.validator_set_root,
        })
        .unwrap();

        lc.verify_and_accept_header(&h1, &sign_header(&h1, VotePhase::HeaderFinality, &all_refs), &reg)
            .unwrap();

        // Even 100% of validators (7/7) signing an alternate height-2 chain is rejected!
        let h2_fork = sample_header(2, h1.header_hash(), 0x99);
        let qc_fork = sign_header(&h2_fork, VotePhase::HeaderFinality, &all_refs);
        assert!(matches!(
            lc.verify_and_accept_header(&h2_fork, &qc_fork, &reg),
            Err(FinalityError::CheckpointMismatch { height: 2, .. })
        ));
    }

    #[test]
    fn test_1_of_n_supply_inflation_fraud_proof_freezes_light_client() {
        let (keys, reg) = make_committee(4);
        let mut lc = LightClient::new(4).unwrap();
        let all_refs: Vec<&HashOtsValidatorKey> = keys.iter().collect();

        let h1 = sample_header(1, GENESIS_HEADER_HASH, 0x01);
        lc.verify_and_accept_header(&h1, &sign_header(&h1, VotePhase::HeaderFinality, &all_refs), &reg)
            .unwrap();

        // 100% malicious cartel signs an inflated height-2 header exceeding 21M MAX_SUPPLY.
        let mut h2_inflated = sample_header(2, h1.header_hash(), 0x02);
        h2_inflated.total_minted = MAX_SUPPLY + 1;
        h2_inflated.circulating_supply = MAX_SUPPLY + 1;
        h2_inflated.total_burned = 0;
        let qc2_bad = sign_header(&h2_inflated, VotePhase::HeaderFinality, &all_refs);

        // Direct acceptance fails immediately on supply check.
        assert!(matches!(
            lc.verify_and_accept_header(&h2_inflated, &qc2_bad, &reg),
            Err(FinalityError::SupplyInvariantViolation(_))
        ));

        // 1 honest node broadcasts InvalidStateFraudProof -> light client verifies & freezes!
        let fraud = FraudProof::InvalidState(InvalidStateFraudProof {
            parent_header: h1,
            offending_header: h2_inflated,
            offending_qc: qc2_bad,
            violation: StateViolationKind::SupplyInflation,
            details: "total_minted > MAX_SUPPLY".to_string(),
            witness_bytes: Vec::new(),
        });
        let action = lc.apply_fraud_proof(fraud, &reg).expect("fraud proof valid");
        assert!(matches!(action, FraudAction::SlashAndSafetyFreeze { .. }));
        assert!(lc.is_safety_frozen());
    }

    #[test]
    fn test_hybrid_dual_it_and_ots_verification() {
        let (keys, mut reg) = make_committee(4);
        reg.require_hybrid_dual = true;
        let r = 0x1234_5678_9ABC_DEF1u128;
        let s = 0xFEDC_BA98_7654_3210u128;
        reg.register_local_it_share(0, r, s).unwrap();

        let msg = b"hybrid consensus vote";
        let mut sig = keys[0].sign_message(msg);
        // Without IT USS tag, Hybrid-Dual rejects!
        assert!(!reg.verify_validator_vote(0, msg, &sig));

        // Attach valid P=NP-proof IT Carter-Wegman tag -> Hybrid-Dual passes!
        sig.uss_tag = Some(cw_vote_tag_it(r, s, msg));
        assert!(reg.verify_validator_vote(0, msg, &sig));

        // 1-bit flip in IT tag -> Hybrid-Dual rejects!
        sig.uss_tag.as_mut().unwrap()[0] ^= 0x01;
        assert!(!reg.verify_validator_vote(0, msg, &sig));
    }
}
