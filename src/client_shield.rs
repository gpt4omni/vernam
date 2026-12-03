//! User-as-1-of-(N+1) Client-Held Blinding Share Vault (`ClientBlindedVault`).
//!
//! Solves the ultimate dishonest-majority privacy & integrity scenario:
//! **What if 100% of network validators (`N` of `N`) collude?**
//!
//! # Architecture (`(N + 1)`-Party Full-Threshold SPDZ over `F_(2^127 - 1)`)
//! - **Party `0` = User's local device/wallet** holding `(value_0, mac_0, alpha_0)` strictly
//!   offline/locally; these scalars NEVER leave the user's device.
//! - **Parties `1..=N` = Network validators** holding `(value_i, mac_i, alpha_i)`.
//! - **100% Validator Collusion Immunity (0 bits leaked, unforgeable):**
//!   Even if ALL `N` network validators pool every balance share, MAC share, and `alpha_1..alpha_N`,
//!   they still hold only `N` of `N + 1` additive shares. Because `(value_0, alpha_0)` is unknown
//!   to them, the validator sum `B - value_0 (mod PRIME_P)` is a Shannon-perfect one-time pad
//!   (strictly `0` bits of information about `B`), and any active validator tampering fails the
//!   user's SPDZ MAC check with probability `1 - 1 / (2^127 - 1)`.
//! - **Malicious-Client Inflation Immunity:**
//!   Even if the user (Party `0`) is malicious and tries to inflate `value_0`, the user does NOT
//!   know `alpha_1..alpha_N` held by the validators, so forged balances or transfers abort with
//!   probability `1 - 1 / (2^127 - 1)`.
//! - **Offline Receiving & Cross-Vault Notes (`ShieldedDepositNote`):**
//!   - **Same-vault deposit notes ([`ClientBlindedVault::create_deposit_note`]):** Authenticated
//!     under the full `(N + 1)`-party vault engine including Party `0` (`alpha_0`), preserving
//!     **100% (`N`-of-`N`) colluding-validator privacy and unforgeability** (H-09).
//!   - **Cross-vault notes with sender-recipient credential
//!     ([`ClientBlindedVault::execute_cosigned_spend_authenticated`] /
//!     [`ClientBlindedVault::absorb_deposit_note_with_sender_auth`]):** Authenticated outside
//!     `alpha_net` with a sender-recipient key so even 100% (`N`-of-`N`) colluding validators
//!     cannot forge a note into a victim's vault.
//!   - **Uncredentialed cross-vault notes ([`ClientBlindedVault::execute_cosigned_spend`]):**
//!     Because the sender does not know the recipient's offline Party-`0` secret `alpha_0`, the
//!     in-transit `alpha_net` note provides **`(N - 1)`-of-`N` dishonest-majority** security
//!     (any `N - 1` colluding validators learn 0 bits and cannot forge), and is upgraded to full
//!     `N`-of-`N` Party-`0` protection once absorbed by the recipient.
//!
//! Zero external crates, 100% `P = NP`-proof information-theoretic core.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

use crate::ct_hardening::ct_eq_u128;
use crate::field::{
    PRIME_P, add_mod, fill_os_random, mul_mod, random_field_elem, random_nonzero_field_elem,
    reduce, sub_mod, zeroize_u128,
};
use crate::keccak::{Sha3_256, ct_eq_32};
use crate::spdz_mpc::{
    AuthValue, BlameCertificate, CheaterReason, ItCwCommitmentScheme, SpdzCommitteeConfig,
    SpdzCommitmentScheme, SpdzError, SpdzPartyKey, SpdzProtocolEngine, SpdzShare,
    derive_sub_session_id, split_additive_raw,
};

/// Errors returned by [`ClientBlindedVault`] operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VaultError {
    Spdz(SpdzError),
    InvalidParameters(&'static str),
    RecipientMismatch,
    InvalidNoteCommitment,
    NoteAlreadyClaimed { note_id: [u8; 32] },
    InsufficientBalance,
    ValidatorTamperingDetected(BlameCertificate),
}

impl fmt::Display for VaultError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for VaultError {}

impl From<SpdzError> for VaultError {
    fn from(err: SpdzError) -> Self {
        match err {
            SpdzError::Blame(cert) => Self::ValidatorTamperingDetected(cert),
            other => Self::Spdz(other),
        }
    }
}

/// Strictly client-held Party `0` share and MAC key share for a shielded vault.
///
/// NEVER transmitted to any validator; redacted in `Debug` and volatile-zeroized on `Drop`.
pub struct ClientVaultShare {
    pub owner_addr: [u8; 32],
    value_0: u128,
    mac_0: u128,
    alpha_0: u128,
}

impl ClientVaultShare {
    #[inline]
    pub fn owner_addr(&self) -> &[u8; 32] {
        &self.owner_addr
    }

    #[inline]
    pub fn as_spdz_share(&self) -> SpdzShare {
        SpdzShare {
            party_id: 0,
            value: self.value_0,
            mac: self.mac_0,
        }
    }

    #[inline]
    pub fn alpha_share(&self) -> u128 {
        self.alpha_0
    }

    /// Expose Party 0's raw share value (for local verification or adversarial client testing).
    #[inline]
    pub fn value_share(&self) -> u128 {
        self.value_0
    }

    /// Mutate Party 0's share directly (used ONLY by adversarial tests to simulate a cheating client).
    #[cfg(test)]
    pub fn tamper_client_value(&mut self, delta: u128) {
        assert!(
            delta < PRIME_P,
            "tamper_client_value requires canonical delta < PRIME_P"
        );
        self.value_0 = add_mod(self.value_0, delta);
    }
}

impl fmt::Debug for ClientVaultShare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClientVaultShare")
            .field("owner_addr", &self.owner_addr)
            .field("secrets", &"<redacted>")
            .finish()
    }
}

impl Drop for ClientVaultShare {
    fn drop(&mut self) {
        zeroize_u128(&mut self.value_0);
        zeroize_u128(&mut self.mac_0);
        zeroize_u128(&mut self.alpha_0);
    }
}

/// Compute a non-secret 256-bit fingerprint of a validator committee's aggregate `alpha_net` key
/// epoch so every [`ClientBlindedVault`] bound to the same `alpha_net` shares ONE global taint
/// latch regardless of validator slice ordering or additive share re-splitting (`C-04` / `M-10`).
fn committee_epoch_fingerprint(committee_keys: &[SpdzPartyKey]) -> [u8; 32] {
    let mut net_alpha_sum = 0u128;
    for k in committee_keys {
        net_alpha_sum = add_mod(net_alpha_sum, k.alpha_share());
    }
    let mut h = Sha3_256::new();
    h.update(b"VRNM_CLIENT_SHIELD_NET_EPOCH_V2");
    h.update(&net_alpha_sum.to_le_bytes());
    let fp = h.finalize();
    zeroize_u128(&mut net_alpha_sum);
    fp
}

/// Shared committee-wide anti-replay & taint state bound to an `alpha_net` epoch fingerprint
/// (`C-04`: ensures ALL vaults on the same `alpha_net` share one taint latch, one claimed-note
/// nullifier set, and one claimed L1-deposit nullifier set!).
#[derive(Clone)]
struct SharedCommitteeState {
    network_tainted: Arc<AtomicBool>,
    claimed_notes: Arc<Mutex<BTreeSet<[u8; 32]>>>,
    claimed_l1_deposits: Arc<Mutex<BTreeSet<[u8; 32]>>>,
}

/// Process-wide registry mapping each `alpha_net` committee epoch fingerprint to its shared
/// taint latch and anti-replay nullifier sets (`C-04`).
fn shared_committee_state(committee_keys: &[SpdzPartyKey]) -> SharedCommitteeState {
    static REGISTRY: OnceLock<Mutex<BTreeMap<[u8; 32], SharedCommitteeState>>> = OnceLock::new();
    let fp = committee_epoch_fingerprint(committee_keys);
    let mut guard = REGISTRY
        .get_or_init(|| Mutex::new(BTreeMap::new()))
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    guard
        .entry(fp)
        .or_insert_with(|| SharedCommitteeState {
            network_tainted: Arc::new(AtomicBool::new(false)),
            claimed_notes: Arc::new(Mutex::new(BTreeSet::new())),
            claimed_l1_deposits: Arc::new(Mutex::new(BTreeSet::new())),
        })
        .clone()
}

/// Process-wide persistent L1 turnstile deposit nullifier registry so a quorum-signed
/// `L1TurnstileDepositReceipt` can NEVER be replayed across vaults or across rotated
/// `NetworkAlphaEpoch`s (`C-04`).
fn global_claimed_l1_deposits() -> &'static Mutex<BTreeSet<[u8; 32]>> {
    static GLOBAL_L1_NULLIFIERS: OnceLock<Mutex<BTreeSet<[u8; 32]>>> = OnceLock::new();
    GLOBAL_L1_NULLIFIERS.get_or_init(|| Mutex::new(BTreeSet::new()))
}

/// Shared validator committee MAC epoch holding `committee_keys` (`alpha_1..alpha_N`), a single
/// network-wide `Arc<AtomicBool>` taint latch, and shared cross-vault nullifier sets (`C-04`).
#[derive(Clone)]
pub struct NetworkAlphaEpoch {
    epoch_id: Option<u64>,
    committee_keys: Vec<SpdzPartyKey>,
    network_tainted: Arc<AtomicBool>,
    claimed_notes: Arc<Mutex<BTreeSet<[u8; 32]>>>,
    claimed_l1_deposits: Arc<Mutex<BTreeSet<[u8; 32]>>>,
}

impl NetworkAlphaEpoch {
    /// Construct a validated shared committee MAC epoch (`N >= 2`, `sum alpha_i != 0 mod P`).
    pub fn new(committee_keys: Vec<SpdzPartyKey>) -> Result<Self, VaultError> {
        Self::new_inner(None, committee_keys)
    }

    /// Construct a validated shared committee MAC epoch bound to a specific L1 epoch number
    /// (`C-04`: enforces `receipt.epoch == epoch_id` on L1 turnstile deposit minting).
    pub fn new_with_epoch(
        epoch_id: u64,
        committee_keys: Vec<SpdzPartyKey>,
    ) -> Result<Self, VaultError> {
        Self::new_inner(Some(epoch_id), committee_keys)
    }

    fn new_inner(
        epoch_id: Option<u64>,
        committee_keys: Vec<SpdzPartyKey>,
    ) -> Result<Self, VaultError> {
        if committee_keys.len() < 2 {
            return Err(VaultError::InvalidParameters(
                "committee_keys must have >= 2 validators",
            ));
        }
        let mut net_alpha_sum = 0u128;
        for k in &committee_keys {
            net_alpha_sum = add_mod(net_alpha_sum, k.alpha_share());
        }
        if net_alpha_sum == 0 {
            return Err(VaultError::InvalidParameters(
                "committee net_alpha_sum must be non-zero mod PRIME_P",
            ));
        }
        zeroize_u128(&mut net_alpha_sum);
        let state = shared_committee_state(&committee_keys);
        Ok(Self {
            epoch_id,
            committee_keys,
            network_tainted: state.network_tainted,
            claimed_notes: state.claimed_notes,
            claimed_l1_deposits: state.claimed_l1_deposits,
        })
    }

    #[inline]
    pub fn epoch_id(&self) -> Option<u64> {
        self.epoch_id
    }

    #[inline]
    pub fn is_tainted(&self) -> bool {
        self.network_tainted.load(Ordering::Acquire)
    }

    #[inline]
    pub fn mark_tainted(&self) {
        self.network_tainted.store(true, Ordering::Release);
    }

    #[inline]
    pub fn tainted_flag(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.network_tainted)
    }

    #[inline]
    pub fn committee_keys(&self) -> &[SpdzPartyKey] {
        &self.committee_keys
    }
}

impl fmt::Debug for NetworkAlphaEpoch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NetworkAlphaEpoch")
            .field("num_validators", &self.committee_keys.len())
            .field("tainted", &self.is_tainted())
            .finish()
    }
}

/// Derive a share-representation-independent note nullifier binding `(sender_addr,
/// recipient_addr, nonce)` so linearly malleating additive SPDZ shares of `meta_tag_auth`
/// (or any share vector) can NEVER produce a fresh nullifier to replay a claimed note (C-05).
fn derive_note_nullifier(
    sender_addr: &[u8; 32],
    recipient_addr: &[u8; 32],
    nonce: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_NOTE_NULLIFIER_V1");
    h.update(sender_addr);
    h.update(recipient_addr);
    h.update(nonce);
    h.finalize()
}

/// Stage-1 note commitment binding `(sender_addr, recipient_addr, nonce, amount_shares, amount_bits)`
/// (`H-02`).
fn derive_note_core_id(
    sender_addr: &[u8; 32],
    recipient_addr: &[u8; 32],
    nonce: &[u8; 32],
    amount_shares: &AuthValue,
    amount_bits: &[AuthValue],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_SHIELD_NOTE_CORE_V3");
    h.update(sender_addr);
    h.update(recipient_addr);
    h.update(nonce);
    h.update(&(amount_shares.len() as u32).to_le_bytes());
    for s in amount_shares.shares() {
        h.update(&s.party_id.to_le_bytes());
        h.update(&s.value.to_le_bytes());
        h.update(&s.mac.to_le_bytes());
    }
    h.update(&(amount_bits.len() as u32).to_le_bytes());
    for bit in amount_bits {
        h.update(&(bit.len() as u32).to_le_bytes());
        for s in bit.shares() {
            h.update(&s.party_id.to_le_bytes());
            h.update(&s.value.to_le_bytes());
            h.update(&s.mac.to_le_bytes());
        }
    }
    h.finalize()
}

/// Deterministically derive the final 256-bit `note_id` binding `core_note_id` (covering
/// `sender_addr, recipient_addr, nonce, amount_shares, amount_bits`) AND `meta_tag_auth` (`H-02`),
/// so mutating ANY bit of `amount_bits` or `meta_tag_auth` is rejected BEFORE any tainting SPDZ MAC check!
fn derive_note_id(
    sender_addr: &[u8; 32],
    recipient_addr: &[u8; 32],
    nonce: &[u8; 32],
    amount_shares: &AuthValue,
    amount_bits: &[AuthValue],
    meta_tag_auth: &AuthValue,
) -> ([u8; 32], [u8; 32]) {
    let core_id = derive_note_core_id(sender_addr, recipient_addr, nonce, amount_shares, amount_bits);
    let mut h = Sha3_256::new();
    h.update(b"VRNM_SHIELD_NOTE_ID_V3");
    h.update(&core_id);
    h.update(&(meta_tag_auth.len() as u32).to_le_bytes());
    for s in meta_tag_auth.shares() {
        h.update(&s.party_id.to_le_bytes());
        h.update(&s.value.to_le_bytes());
        h.update(&s.mac.to_le_bytes());
    }
    (core_id, h.finalize())
}

/// Derive a canonical field scalar `< PRIME_P` binding `(core_note_id, sender_addr, recipient_addr,
/// nonce)` authenticated inside `ShieldedDepositNote::meta_tag_auth` under the SPDZ committee key.
fn derive_note_meta_scalar(
    core_note_id: &[u8; 32],
    sender_addr: &[u8; 32],
    recipient_addr: &[u8; 32],
    nonce: &[u8; 32],
) -> u128 {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_SHIELD_NOTE_META_V3");
    h.update(core_note_id);
    h.update(sender_addr);
    h.update(recipient_addr);
    h.update(nonce);
    let digest = h.finalize();
    let lo = u128::from_le_bytes(digest[0..16].try_into().expect("16 bytes"));
    let sc = reduce(lo);
    if sc == 0 { 1 } else { sc }
}

/// Derive a vault-local self-authentication key from the client's secret `alpha_0` (`H-05`),
/// preventing unauthenticated forged same-vault notes from reaching `open_and_mac_check` and
/// bricking the shared `NetworkAlphaEpoch`.
fn derive_self_note_auth_key(owner_addr: &[u8; 32], alpha_0: u128) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_SELF_NOTE_AUTH_V1");
    h.update(owner_addr);
    h.update(&alpha_0.to_le_bytes());
    h.finalize()
}

/// Derive an authenticated tag outside `alpha_net` binding `(note_id, sender, recipient, nonce)`
/// under a pairwise sender-recipient credential (`H-02` / `H-09`). Because `note_id` commits
/// cryptographically to `amount_shares`, `amount_bits`, and `meta_tag_auth`, this tag can be
/// verified BEFORE any tainting SPDZ MAC check runs, stopping unauthenticated vault-bricking DoS!
fn compute_sender_note_auth_tag(
    shared_key: &[u8; 32],
    note_id: &[u8; 32],
    sender_addr: &[u8; 32],
    recipient_addr: &[u8; 32],
    nonce: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_CLIENT_NOTE_AUTH_V2");
    h.update(shared_key);
    h.update(note_id);
    h.update(sender_addr);
    h.update(recipient_addr);
    h.update(nonce);
    h.finalize()
}

/// Claimable deposit note enabling offline receiving and cross-vault transfers into a
/// [`ClientBlindedVault`].
#[derive(Clone)]
pub struct ShieldedDepositNote {
    pub note_id: [u8; 32],
    pub sender_addr: [u8; 32],
    pub recipient_addr: [u8; 32],
    pub nonce: [u8; 32],
    /// Authenticated SPDZ shares of the deposited note amount:
    /// - `(N + 1)` shares under the vault key (`alpha_0 + alpha_net`) for same-vault notes
    ///   (100% `N`-of-`N` validator collusion immunity, closing H-09), or
    /// - `N` shares under the validator committee key `alpha_net` for cross-vault notes
    ///   (`(N - 1)`-of-`N` dishonest-majority in transit unless paired with `sender_auth_tag`).
    pub amount_shares: AuthValue,
    /// Authenticated bit decomposition of `amount` (`range_bits` bits) for C-08 range verification.
    amount_bits: Vec<AuthValue>,
    /// Committee-authenticated SPDZ share of `derive_note_meta_scalar(note_id, sender, recipient, nonce)`
    /// preventing any unauthenticated mutation of `note_id`, `recipient_addr`, or `nonce` (C-07).
    meta_tag_auth: AuthValue,
    /// Optional sender-recipient authentication tag outside `alpha_net` (H-09) defeating even
    /// 100% (`N`-of-`N`) colluding-validator cross-vault note forgery.
    pub sender_auth_tag: Option<[u8; 32]>,
}

impl fmt::Debug for ShieldedDepositNote {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ShieldedDepositNote")
            .field("note_id", &self.note_id)
            .field("sender_addr", &self.sender_addr)
            .field("recipient_addr", &self.recipient_addr)
            .field("amount_shares", &"<redacted>")
            .finish()
    }
}

/// Validator-side shares (`Parties 1..=N`) for one user's [`ClientBlindedVault`].
///
/// Even if ALL `N` validators collude and combine every field of this struct, they learn `0` bits
/// about the user's true balance because Party `0` (`ClientVaultShare`) is missing.
pub struct ValidatorVaultShares {
    pub owner_addr: [u8; 32],
    pub validator_shares: Vec<SpdzShare>,
    pub validator_alpha_keys: Vec<SpdzPartyKey>,
}

impl ValidatorVaultShares {
    /// Total number of external network validators `N`.
    #[inline]
    pub fn num_validators(&self) -> usize {
        self.validator_shares.len()
    }

    /// Combine all `N` validator value shares (`sum_{i=1}^N value_i mod P`) - simulates 100%
    /// validator collusion.
    pub fn colluding_validator_value_sum(&self) -> u128 {
        let mut acc = 0u128;
        for s in &self.validator_shares {
            acc = add_mod(acc, s.value);
        }
        acc
    }

    /// Combine all `N` validator MAC shares (`sum_{i=1}^N mac_i mod P`).
    pub fn colluding_validator_mac_sum(&self) -> u128 {
        let mut acc = 0u128;
        for s in &self.validator_shares {
            acc = add_mod(acc, s.mac);
        }
        acc
    }

    /// Combine all `N` validator `alpha` shares (`sum_{i=1}^N alpha_i mod P`).
    pub fn colluding_validator_alpha_sum(&self) -> u128 {
        let mut acc = 0u128;
        for k in &self.validator_alpha_keys {
            acc = add_mod(acc, k.alpha_share());
        }
        acc
    }
}

impl fmt::Debug for ValidatorVaultShares {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ValidatorVaultShares")
            .field("owner_addr", &self.owner_addr)
            .field("num_validators", &self.validator_shares.len())
            .field("shares", &"<redacted>")
            .finish()
    }
}

/// Quorum-signed L1 turnstile deposit receipt required to mint a fresh vault deposit note
/// (HIGH-12: closes unbacked `create_deposit_note` inflation entrypoint!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct L1TurnstileDepositReceipt {
    pub epoch: u64,
    pub deposit_nonce: [u8; 32],
    pub recipient_addr: [u8; 32],
    pub amount: u128,
    pub quorum_signatures: Vec<crate::safety_finality::ValidatorVoteSig>,
}

impl L1TurnstileDepositReceipt {
    /// Canonical domain-separated bytes signed by the L1 committee.
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(24 + 8 + 32 + 32 + 16);
        out.extend_from_slice(b"VRNM_L1_TURNSTILE_DEP_V1");
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.deposit_nonce);
        out.extend_from_slice(&self.recipient_addr);
        out.extend_from_slice(&self.amount.to_le_bytes());
        out
    }
}

/// Complete `(N + 1)`-party Client-Blinded Shielded Vault coordinator pairing Party `0`
/// (user's local device) with Parties `1..=N` (network validators).
///
/// Enforces fail-closed epoch poisoning (C-01): ANY MAC check abort permanently latches
/// `tainted = true` and rejects all subsequent operations until fresh key rotation.
pub struct ClientBlindedVault {
    pub num_validators: usize,
    pub range_bits: usize,
    pub client: ClientVaultShare,
    pub validators: ValidatorVaultShares,
    active_epoch: Option<u64>,
    /// Shared committee-wide claimed-note nullifier set (`C-04`: blocks cross-vault double-spend).
    claimed_notes: Arc<Mutex<BTreeSet<[u8; 32]>>>,
    /// Shared committee-wide claimed L1-deposit nullifier set (`C-04`: blocks cross-vault replay).
    claimed_l1_deposits: Arc<Mutex<BTreeSet<[u8; 32]>>>,
    tainted: AtomicBool,
    /// Shared committee-wide taint latch across all vaults using the same `alpha_net` (`C-04`).
    network_tainted: Arc<AtomicBool>,
}

impl ClientBlindedVault {
    /// Open a new `(N + 1)`-party vault for `owner_addr` with `initial_balance < 2^range_bits`.
    pub fn open_vault(
        owner_addr: [u8; 32],
        num_validators: usize,
        range_bits: usize,
        initial_balance: u128,
    ) -> Result<Self, VaultError> {
        if num_validators < 1 {
            return Err(VaultError::InvalidParameters(
                "num_validators must be >= 1",
            ));
        }
        let total_parties = num_validators
            .checked_add(1)
            .ok_or(VaultError::InvalidParameters("num_validators overflow"))?;
        let cfg = SpdzCommitteeConfig::new(total_parties, range_bits)?;
        let max_val = if range_bits == 64 {
            u64::MAX as u128
        } else {
            (1u128 << range_bits) - 1
        };
        if initial_balance > max_val {
            return Err(VaultError::InvalidParameters(
                "initial_balance exceeds 2^range_bits - 1",
            ));
        }

        let engine = SpdzProtocolEngine::new(cfg)?;
        let auth_bal = engine.deal_secret(initial_balance)?;
        let keys = engine.party_keys();

        let client = ClientVaultShare {
            owner_addr,
            value_0: auth_bal.shares()[0].value,
            mac_0: auth_bal.shares()[0].mac,
            alpha_0: keys[0].alpha_share(),
        };
        let validators = ValidatorVaultShares {
            owner_addr,
            validator_shares: auth_bal.shares()[1..].to_vec(),
            validator_alpha_keys: keys[1..].to_vec(),
        };
        let shared_state = shared_committee_state(&validators.validator_alpha_keys);

        Ok(Self {
            num_validators,
            range_bits,
            client,
            validators,
            active_epoch: None,
            claimed_notes: shared_state.claimed_notes,
            claimed_l1_deposits: shared_state.claimed_l1_deposits,
            tainted: AtomicBool::new(false),
            network_tainted: shared_state.network_tainted,
        })
    }

    /// Open a new `(N + 1)`-party vault bound to a shared [`NetworkAlphaEpoch`] (`C-04`), ensuring
    /// any `alpha_net` MAC abort on any vault immediately taints the entire committee epoch and
    /// sharing note and L1-deposit nullifiers across all vaults in the epoch.
    pub fn open_vault_with_network_epoch(
        owner_addr: [u8; 32],
        epoch: &NetworkAlphaEpoch,
        range_bits: usize,
        initial_balance: u128,
    ) -> Result<Self, VaultError> {
        if epoch.is_tainted() {
            return Err(VaultError::ValidatorTamperingDetected(
                BlameCertificate::new(
                    0,
                    None,
                    None,
                    CheaterReason::GlobalMacCheckAbort,
                    b"NETWORK_ALPHA_EPOCH_TAINTED".to_vec(),
                ),
            ));
        }
        let mut vault = Self::open_vault_with_committee(
            owner_addr,
            epoch.committee_keys.clone(),
            range_bits,
            initial_balance,
        )?;
        vault.active_epoch = epoch.epoch_id;
        vault.network_tainted = epoch.tainted_flag();
        vault.claimed_notes = Arc::clone(&epoch.claimed_notes);
        vault.claimed_l1_deposits = Arc::clone(&epoch.claimed_l1_deposits);
        Ok(vault)
    }

    /// Open a new `(N + 1)`-party vault for `owner_addr` bound to an existing `N`-validator network
    /// committee (`committee_keys`, `N >= 2`), while generating a completely independent secret
    /// client MAC key `alpha_0` isolated to this user (H-15 / C-04).
    pub fn open_vault_with_committee(
        owner_addr: [u8; 32],
        committee_keys: Vec<SpdzPartyKey>,
        range_bits: usize,
        initial_balance: u128,
    ) -> Result<Self, VaultError> {
        let num_validators = committee_keys.len();
        if num_validators < 2 {
            return Err(VaultError::InvalidParameters(
                "committee_keys must have >= 2 validators",
            ));
        }
        let shared_state = shared_committee_state(&committee_keys);
        let network_tainted = shared_state.network_tainted;
        if network_tainted.load(Ordering::Acquire) {
            return Err(VaultError::ValidatorTamperingDetected(
                BlameCertificate::new(
                    0,
                    None,
                    None,
                    CheaterReason::GlobalMacCheckAbort,
                    b"NETWORK_ALPHA_EPOCH_TAINTED".to_vec(),
                ),
            ));
        }
        let total_parties = num_validators
            .checked_add(1)
            .ok_or(VaultError::InvalidParameters("num_validators overflow"))?;
        let cfg = SpdzCommitteeConfig::new(total_parties, range_bits)?;
        let max_val = if range_bits == 64 {
            u64::MAX as u128
        } else {
            (1u128 << range_bits) - 1
        };
        if initial_balance > max_val {
            return Err(VaultError::InvalidParameters(
                "initial_balance exceeds 2^range_bits - 1",
            ));
        }

        let mut net_alpha_sum = 0u128;
        for k in &committee_keys {
            net_alpha_sum = add_mod(net_alpha_sum, k.alpha_share());
        }
        if net_alpha_sum == 0 {
            return Err(VaultError::InvalidParameters(
                "committee net_alpha_sum must be non-zero mod PRIME_P",
            ));
        }
        let mut alpha_0 = random_nonzero_field_elem();
        while add_mod(net_alpha_sum, alpha_0) == 0 {
            alpha_0 = random_nonzero_field_elem();
        }
        zeroize_u128(&mut net_alpha_sum);

        let mut all_keys = Vec::with_capacity(total_parties);
        all_keys.push(SpdzPartyKey::new(0, alpha_0)?);
        for (idx, k) in committee_keys.iter().enumerate() {
            all_keys.push(SpdzPartyKey::new((idx + 1) as u16, k.alpha_share())?);
        }
        zeroize_u128(&mut alpha_0);

        let engine = SpdzProtocolEngine::from_party_keys_with_taint(
            cfg,
            all_keys,
            Arc::clone(&network_tainted),
        )?;
        let auth_bal = engine.deal_secret(initial_balance)?;
        let keys = engine.party_keys();

        let client = ClientVaultShare {
            owner_addr,
            value_0: auth_bal.shares()[0].value,
            mac_0: auth_bal.shares()[0].mac,
            alpha_0: keys[0].alpha_share(),
        };
        let validators = ValidatorVaultShares {
            owner_addr,
            validator_shares: auth_bal.shares()[1..].to_vec(),
            validator_alpha_keys: keys[1..].to_vec(),
        };

        Ok(Self {
            num_validators,
            range_bits,
            client,
            validators,
            active_epoch: None,
            claimed_notes: shared_state.claimed_notes,
            claimed_l1_deposits: shared_state.claimed_l1_deposits,
            tainted: AtomicBool::new(false),
            network_tainted,
        })
    }

    fn compute_self_note_auth_tag(&self, note: &ShieldedDepositNote) -> [u8; 32] {
        let mut k_self = derive_self_note_auth_key(&self.client.owner_addr, self.client.alpha_0);
        let tag = compute_sender_note_auth_tag(
            &k_self,
            &note.note_id,
            &note.sender_addr,
            &note.recipient_addr,
            &note.nonce,
        );
        crate::ct_hardening::zeroize_bytes(&mut k_self);
        tag
    }

    fn max_range_value(&self) -> u128 {
        if self.range_bits == 64 {
            u64::MAX as u128
        } else {
            (1u128 << self.range_bits) - 1
        }
    }

    /// Preprocessed non-zero Party-0 input mask `(r_mask, [r_mask])` simulating offline SPDZ
    /// input-mask preprocessing so Party 0 blinds openings without revealing plaintext amounts.
    fn preprocess_input_mask(engine: &SpdzProtocolEngine) -> Result<(u128, AuthValue), VaultError> {
        let r_mask = random_nonzero_field_elem();
        let r_auth = engine.deal_secret(r_mask)?;
        Ok((r_mask, r_auth))
    }

    /// Returns `true` if either this vault's local MAC epoch OR the shared committee-wide
    /// `alpha_net` epoch has been permanently invalidated after a MAC check abort (`C-01` / `C-04`).
    #[inline]
    pub fn is_tainted(&self) -> bool {
        self.tainted.load(Ordering::Acquire) || self.network_tainted.load(Ordering::Acquire)
    }

    #[inline]
    fn mark_network_tainted(&self) {
        self.tainted.store(true, Ordering::Release);
        self.network_tainted.store(true, Ordering::Release);
    }

    fn build_engine(&self) -> Result<SpdzProtocolEngine, VaultError> {
        if self.is_tainted() {
            return Err(VaultError::ValidatorTamperingDetected(
                BlameCertificate::new(
                    0,
                    None,
                    None,
                    CheaterReason::GlobalMacCheckAbort,
                    b"CLIENT_VAULT_MAC_EPOCH_TAINTED".to_vec(),
                ),
            ));
        }
        let cfg = SpdzCommitteeConfig::new(self.num_validators + 1, self.range_bits)?;
        let mut keys = Vec::with_capacity(self.num_validators + 1);
        keys.push(SpdzPartyKey::new(0, self.client.alpha_0)?);
        for (idx, k) in self.validators.validator_alpha_keys.iter().enumerate() {
            keys.push(SpdzPartyKey::new((idx + 1) as u16, k.alpha_share())?);
        }
        // C-01: Bind the (N + 1)-party vault engine directly to the committee-wide `network_tainted`
        // latch because every MAC residual reveals information about `alpha_vault = alpha_0 + alpha_net`
        // and Party 0 knows `alpha_0`. Any abort MUST invalidate `alpha_net` across ALL vaults!
        Ok(SpdzProtocolEngine::from_party_keys_with_taint(
            cfg,
            keys,
            Arc::clone(&self.network_tainted),
        )?)
    }

    /// Build the `N`-party validator-only SPDZ engine holding `alpha_net = sum_{i=1}^N alpha_i`
    /// bound to the committee-wide shared `network_tainted` latch (`C-04`).
    fn build_network_engine(&self) -> Result<SpdzProtocolEngine, VaultError> {
        if self.is_tainted() {
            return Err(VaultError::ValidatorTamperingDetected(
                BlameCertificate::new(
                    0,
                    None,
                    None,
                    CheaterReason::GlobalMacCheckAbort,
                    b"CLIENT_VAULT_MAC_EPOCH_TAINTED".to_vec(),
                ),
            ));
        }
        let cfg = SpdzCommitteeConfig::new(self.num_validators, self.range_bits)?;
        let mut keys = Vec::with_capacity(self.num_validators);
        for (idx, k) in self.validators.validator_alpha_keys.iter().enumerate() {
            keys.push(SpdzPartyKey::new(idx as u16, k.alpha_share())?);
        }
        Ok(SpdzProtocolEngine::from_party_keys_with_taint(
            cfg,
            keys,
            Arc::clone(&self.network_tainted),
        )?)
    }

    /// Verify a zero-leak `range_bits`-bit SPDZ range proof on `value_auth` using `bit_auths`
    /// under `engine` (`bool_check_auth` on every bit + `value_auth == compose_bits(bit_auths)`).
    fn verify_spdz_range_proof<C: SpdzCommitmentScheme>(
        session_id: u64,
        engine: &SpdzProtocolEngine,
        value_auth: &AuthValue,
        bit_auths: &[AuthValue],
        commit_scheme: &C,
    ) -> Result<(), VaultError> {
        let w = engine.config().range_bits;
        if bit_auths.len() != w {
            return Err(VaultError::ValidatorTamperingDetected(
                BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    CheaterReason::RangeProofFailed,
                    Vec::new(),
                ),
            ));
        }
        let mut residuals = Vec::with_capacity(w + 1);
        for (bit_idx, bit) in bit_auths.iter().enumerate() {
            let sq = engine.generate_beaver_square()?;
            let bit_sid = derive_sub_session_id(session_id, b"CSRPBOOL", 0, bit_idx as u32);
            residuals.push(engine.bool_check_auth(bit_sid, bit, sq, commit_scheme)?);
        }
        let recomposed = engine.compose_bits(bit_auths)?;
        residuals.push(value_auth.sub(&recomposed)?);

        let rands: Vec<u128> = (0..engine.num_parties())
            .map(|_| random_field_elem())
            .collect();
        let coin_sid = derive_sub_session_id(session_id, b"CSRPCOIN", 1, 0);
        let gamma = engine
            .joint_coin_flip(coin_sid, &rands, commit_scheme)
            .map_err(VaultError::ValidatorTamperingDetected)?;

        let mut z = residuals[0].clone();
        let mut g_pow = gamma;
        for res in &residuals[1..] {
            let term = res.scale(g_pow)?;
            z = z.add(&term)?;
            g_pow = mul_mod(g_pow, gamma);
        }
        let mut rho_plain = random_nonzero_field_elem();
        let rho_auth = engine.deal_secret(rho_plain)?;
        zeroize_u128(&mut rho_plain);
        let blind_tr = engine.generate_beaver_triple()?;
        let mul_sid = derive_sub_session_id(session_id, b"CSRPMUL0", 2, 0);
        let open_sid = derive_sub_session_id(session_id, b"CSRPOPEN", 3, 0);
        let blinded = engine.mul_auth(mul_sid, &rho_auth, &z, blind_tr, commit_scheme)?;
        let opened = engine
            .open_and_mac_check(open_sid, &blinded, commit_scheme)
            .map_err(VaultError::ValidatorTamperingDetected)?;
        if !ct_eq_u128(opened, 0) {
            return Err(VaultError::ValidatorTamperingDetected(
                BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    CheaterReason::RangeProofFailed,
                    opened.to_le_bytes().to_vec(),
                ),
            ));
        }
        Ok(())
    }

    fn build_authenticated_note(
        note_engine: &SpdzProtocolEngine,
        sender_addr: [u8; 32],
        recipient_addr: [u8; 32],
        amount: u128,
    ) -> Result<ShieldedDepositNote, VaultError> {
        let amount_shares = note_engine.deal_secret(amount)?;
        let amount_bits = note_engine.deal_bits(amount)?;
        let mut nonce = [0u8; 32];
        fill_os_random(&mut nonce);
        let core_id =
            derive_note_core_id(&sender_addr, &recipient_addr, &nonce, &amount_shares, &amount_bits);
        let meta_scalar = derive_note_meta_scalar(&core_id, &sender_addr, &recipient_addr, &nonce);
        let meta_tag_auth = note_engine.deal_secret(meta_scalar)?;
        let (_core_id_check, note_id) = derive_note_id(
            &sender_addr,
            &recipient_addr,
            &nonce,
            &amount_shares,
            &amount_bits,
            &meta_tag_auth,
        );
        Ok(ShieldedDepositNote {
            note_id,
            sender_addr,
            recipient_addr,
            nonce,
            amount_shares,
            amount_bits,
            meta_tag_auth,
            sender_auth_tag: None,
        })
    }

    fn assembled_balance(&self) -> Result<AuthValue, VaultError> {
        let mut shares = Vec::with_capacity(self.num_validators + 1);
        shares.push(self.client.as_spdz_share());
        for s in &self.validators.validator_shares {
            shares.push(s.clone());
        }
        Ok(AuthValue::from_shares(shares)?)
    }

    fn write_back_balance(&mut self, updated: &AuthValue) {
        self.client.value_0 = updated.shares()[0].value;
        self.client.mac_0 = updated.shares()[0].mac;
        self.validators.validator_shares = updated.shares()[1..].to_vec();
    }

    /// Reconstruct and SPDZ-MAC-verify the user's true balance via 2-phase commit-then-reveal
    /// on a **client-blinded** opening `u = B + r_mask (mod P)` (`C-03`), verified locally against
    /// Party 0's private residual `sigma_0 = m_0' - alpha_0 * u` WITHOUT ever revealing `B`,
    /// `r_mask`, or `sigma_0` to validators and WITHOUT ever summing global `alpha` (`H-04`).
    ///
    /// Validators observe ONLY the uniform random field element `u = B + r_mask` (strictly 0 bits
    /// of information about `B`, even under 100% `N`-of-`N` validator collusion).
    pub fn verify_and_reconstruct_balance<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        commit_scheme: &C,
    ) -> Result<u128, VaultError> {
        if self.is_tainted() {
            return Err(VaultError::ValidatorTamperingDetected(
                BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    CheaterReason::GlobalMacCheckAbort,
                    b"CLIENT_VAULT_MAC_EPOCH_TAINTED".to_vec(),
                ),
            ));
        }
        let bal = self.assembled_balance()?;
        let n_total = self.num_validators + 1;
        if bal.len() != n_total || self.validators.validator_alpha_keys.len() != self.num_validators {
            return Err(VaultError::Spdz(SpdzError::PartyMismatch));
        }
        // Validate party ordering and canonical bounds on raw balance shares first.
        for (i, s) in bal.shares().iter().enumerate() {
            if s.party_id as usize != i {
                return Err(VaultError::ValidatorTamperingDetected(
                    BlameCertificate::new(
                        session_id,
                        Some(i as u16),
                        None,
                        CheaterReason::MissingPartyShare,
                        (s.party_id as u128).to_le_bytes().to_vec(),
                    ),
                ));
            }
            if s.value >= PRIME_P || s.mac >= PRIME_P {
                return Err(VaultError::ValidatorTamperingDetected(
                    BlameCertificate::new(
                        session_id,
                        Some(i as u16),
                        None,
                        CheaterReason::NonCanonicalElement,
                        s.value.to_le_bytes().to_vec(),
                    ),
                ));
            }
        }

        // C-03: Mask `[B]` with a fresh Party-0-only authenticated input mask `(r_mask, [r_mask])`
        // so validators receive ONLY `opened_blind = B + r_mask (mod P)` (0 bits leaked about `B`!)
        // and NEVER compute residuals on unmasked plaintext `B`.
        let engine = self.build_engine()?;
        let (mut r_mask, r_auth) = Self::preprocess_input_mask(&engine)?;
        let masked_bal = bal.add(&r_auth)?;

        let mut opened_blind = 0u128;
        for s in masked_bal.shares() {
            opened_blind = add_mod(opened_blind, s.value);
        }

        // Phase 1 (Commit): each validator `i in 1..=N` independently commits to its own residual
        // `sigma_i = m'_i - alpha_i * opened_blind` using ONLY the blinded opening `opened_blind`!
        let rec_mac_sid = derive_sub_session_id(session_id, b"CSRECMAC", 0, 0);
        let mut commits = Vec::with_capacity(self.num_validators);
        let mut openings = Vec::with_capacity(self.num_validators);
        for v_idx in 0..self.num_validators {
            let party_id = (v_idx + 1) as u16;
            let share = &masked_bal.shares()[v_idx + 1];
            let alpha_i = self.validators.validator_alpha_keys[v_idx].alpha_share();
            let sigma_i = sub_mod(share.mac, mul_mod(alpha_i, opened_blind));
            let (c, o) = commit_scheme.commit(rec_mac_sid, party_id, sigma_i);
            commits.push(c);
            openings.push(o);
        }

        // Phase 2 (Reveal & Local Client Check): verify every validator commitment opening and add
        // the client's strictly local `sigma_0 = m'_0 - alpha_0 * opened_blind` (never sent to validators!).
        let mut residual_local = sub_mod(
            masked_bal.shares()[0].mac,
            mul_mod(self.client.alpha_0, opened_blind),
        );
        for v_idx in 0..self.num_validators {
            let party_id = (v_idx + 1) as u16;
            let sigma_i = match commit_scheme.verify_opening(
                rec_mac_sid,
                party_id,
                &commits[v_idx],
                &openings[v_idx],
            ) {
                Ok(v) => v,
                Err(cert) => {
                    // C-01: Any revealed validator residual leaks `alpha_net` to Party 0 on abort;
                    // immediately taint the shared committee epoch across ALL vaults!
                    self.mark_network_tainted();
                    zeroize_u128(&mut r_mask);
                    zeroize_u128(&mut opened_blind);
                    zeroize_u128(&mut residual_local);
                    return Err(VaultError::ValidatorTamperingDetected(cert));
                }
            };
            residual_local = add_mod(residual_local, sigma_i);
        }

        if !ct_eq_u128(residual_local, 0) {
            // C-01: Immediately propagate MAC abort to `self.network_tainted` so a throwaway vault
            // abort cannot be used to extract `alpha_net` and forge notes into other vaults!
            self.mark_network_tainted();
            let mut h = Sha3_256::new();
            h.update(b"VRNM_VAULT_LOCAL_ABORT_V1");
            h.update(&session_id.to_le_bytes());
            h.update(&self.client.owner_addr);
            h.update(&residual_local.to_le_bytes());
            let digest = h.finalize();
            zeroize_u128(&mut r_mask);
            zeroize_u128(&mut opened_blind);
            zeroize_u128(&mut residual_local);
            return Err(VaultError::ValidatorTamperingDetected(
                BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    CheaterReason::GlobalMacCheckAbort,
                    digest.to_vec(),
                ),
            ));
        }
        zeroize_u128(&mut residual_local);
        let balance = sub_mod(opened_blind, r_mask);
        zeroize_u128(&mut r_mask);
        zeroize_u128(&mut opened_blind);
        Ok(balance)
    }

    /// **HIGH-12 Security Gate:** Unbacked arbitrary deposit note minting is disabled in production.
    /// Use [`Self::create_deposit_note_from_l1_receipt`] with a quorum-signed L1 turnstile deposit
    /// receipt so vault balance can NEVER be inflated without debiting a verified L1 deposit!
    pub fn create_deposit_note(&self, _amount: u128) -> Result<ShieldedDepositNote, VaultError> {
        Err(VaultError::InvalidParameters(
            "HIGH-12: unbacked create_deposit_note is disabled; use create_deposit_note_from_l1_receipt",
        ))
    }

    /// Mint a same-vault `(N + 1)`-party [`ShieldedDepositNote`] ONLY after verifying a quorum
    /// (`>= 2f + 1`) of L1 committee signatures on [`L1TurnstileDepositReceipt`] and rejecting
    /// replayed `deposit_nonce`s (HIGH-12).
    pub fn create_deposit_note_from_l1_receipt(
        &mut self,
        receipt: &L1TurnstileDepositReceipt,
        committee: &BTreeSet<u64>,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<ShieldedDepositNote, VaultError> {
        if receipt.recipient_addr != self.client.owner_addr {
            return Err(VaultError::RecipientMismatch);
        }
        if let Some(active_ep) = self.active_epoch
            && receipt.epoch != active_ep
        {
            return Err(VaultError::InvalidNoteCommitment);
        }
        if receipt.amount == 0 || receipt.amount > self.max_range_value() {
            return Err(VaultError::InvalidParameters(
                "deposit note amount must be in 1..=2^range_bits - 1",
            ));
        }
        if committee.len() < 4 {
            return Err(VaultError::InvalidParameters(
                "L1 deposit verification requires committee.len() >= 4",
            ));
        }
        {
            let claimed = self
                .claimed_l1_deposits
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            if claimed.contains(&receipt.deposit_nonce) {
                return Err(VaultError::NoteAlreadyClaimed {
                    note_id: receipt.deposit_nonce,
                });
            }
        }
        {
            let global = global_claimed_l1_deposits()
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            if global.contains(&receipt.deposit_nonce) {
                return Err(VaultError::NoteAlreadyClaimed {
                    note_id: receipt.deposit_nonce,
                });
            }
        }
        let quorum = crate::safety_finality::bft_quorum_size(committee.len());
        let msg = receipt.sign_bytes();
        let mut valid_signers = BTreeSet::new();
        for sig in &receipt.quorum_signatures {
            if committee.contains(&sig.validator_id)
                && verifier.verify_validator_vote(sig.validator_id, &msg, sig)
            {
                valid_signers.insert(sig.validator_id);
            }
        }
        if valid_signers.len() < quorum {
            return Err(VaultError::InvalidNoteCommitment);
        }
        let note_engine = self.build_engine()?;
        let mut note = Self::build_authenticated_note(
            &note_engine,
            self.client.owner_addr,
            self.client.owner_addr,
            receipt.amount,
        )?;
        // H-05: Authenticate same-vault notes under self.client.alpha_0 before any SPDZ MAC check.
        note.sender_auth_tag = Some(self.compute_self_note_auth_tag(&note));
        // C-04: Atomically claim deposit_nonce across both this epoch and global cross-epoch state.
        {
            let mut global = global_claimed_l1_deposits()
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            if !global.insert(receipt.deposit_nonce) {
                return Err(VaultError::NoteAlreadyClaimed {
                    note_id: receipt.deposit_nonce,
                });
            }
        }
        {
            let mut claimed = self
                .claimed_l1_deposits
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            claimed.insert(receipt.deposit_nonce);
        }
        Ok(note)
    }

    #[cfg(test)]
    fn create_deposit_note_for_test(&self, amount: u128) -> Result<ShieldedDepositNote, VaultError> {
        if amount > self.max_range_value() {
            return Err(VaultError::InvalidParameters(
                "deposit note amount exceeds 2^range_bits - 1",
            ));
        }
        let note_engine = self.build_engine()?;
        let mut note = Self::build_authenticated_note(
            &note_engine,
            self.client.owner_addr,
            self.client.owner_addr,
            amount,
        )?;
        note.sender_auth_tag = Some(self.compute_self_note_auth_tag(&note));
        Ok(note)
    }

    /// Absorb an offline-received or cross-vault [`ShieldedDepositNote`] into the `(N + 1)`-party
    /// vault, verifying a mandatory sender-recipient authentication tag (`expected_sender_key`)
    /// outside `alpha_net` so even **100% (`N`-of-`N`) colluding validators** cannot forge a
    /// cross-vault note into this vault (closing H-09).
    pub fn absorb_deposit_note_with_sender_auth<C: SpdzCommitmentScheme>(
        &mut self,
        session_id: u64,
        note: &ShieldedDepositNote,
        expected_sender_key: &[u8; 32],
        commit_scheme: &C,
    ) -> Result<(), VaultError> {
        self.absorb_deposit_note_inner(session_id, note, Some(expected_sender_key), commit_scheme)
    }

    /// Absorb an offline-received or cross-vault [`ShieldedDepositNote`] into the `(N + 1)`-party
    /// vault with:
    /// 1. Deterministic `note_id` & committee-authenticated `meta_tag_auth` verification (C-07),
    /// 2. Full `range_bits`-bit SPDZ range proofs on BOTH `note.amount_shares` and
    ///    `candidate = cur + note` (C-08),
    /// 3. Verified `alpha_net -> alpha_vault` key-conversion lift for cross-vault notes (H-15),
    /// 4. Zero-sum client re-blinding so validators learn 0 bits about the updated balance.
    pub fn absorb_deposit_note<C: SpdzCommitmentScheme>(
        &mut self,
        session_id: u64,
        note: &ShieldedDepositNote,
        commit_scheme: &C,
    ) -> Result<(), VaultError> {
        self.absorb_deposit_note_inner(session_id, note, None, commit_scheme)
    }

    fn absorb_deposit_note_inner<C: SpdzCommitmentScheme>(
        &mut self,
        session_id: u64,
        note: &ShieldedDepositNote,
        expected_sender_key: Option<&[u8; 32]>,
        commit_scheme: &C,
    ) -> Result<(), VaultError> {
        if note.recipient_addr != self.client.owner_addr {
            return Err(VaultError::RecipientMismatch);
        }
        // H-02: Deterministically verify `note_id` binds `(sender_addr, recipient_addr, nonce,
        // amount_shares, amount_bits, meta_tag_auth)` BEFORE running any tainting SPDZ MAC check!
        let (core_note_id, expected_note_id) = derive_note_id(
            &note.sender_addr,
            &note.recipient_addr,
            &note.nonce,
            &note.amount_shares,
            &note.amount_bits,
            &note.meta_tag_auth,
        );
        if !ct_eq_32(&note.note_id, &expected_note_id) {
            return Err(VaultError::InvalidNoteCommitment);
        }
        let note_nullifier =
            derive_note_nullifier(&note.sender_addr, &note.recipient_addr, &note.nonce);
        {
            let claimed = self
                .claimed_notes
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            if claimed.contains(&note_nullifier)
                || claimed.contains(&core_note_id)
                || claimed.contains(&note.note_id)
            {
                return Err(VaultError::NoteAlreadyClaimed {
                    note_id: note.note_id,
                });
            }
        }
        // HIGH-12: Cross-vault notes (`sender_addr != owner_addr` or `N`-party `alpha_net` notes)
        // MUST carry a verified `expected_sender_key` + `sender_auth_tag` outside `alpha_net` so
        // even 100% (`N`-of-`N`) colluding validators can NEVER forge cross-vault deposit notes!
        let is_cross_vault_note = note.sender_addr != self.client.owner_addr
            || (self.num_validators >= 2 && note.amount_shares.len() == self.num_validators);
        if is_cross_vault_note && expected_sender_key.is_none() {
            return Err(VaultError::InvalidNoteCommitment);
        }

        // H-02 / H-05: Verify `sender_auth_tag` STRICTLY BEFORE any tainting SPDZ MAC check.
        // Cross-vault notes authenticate under `expected_sender_key`; same-vault notes without an
        // explicit external key authenticate under `K_self = SHA3-256("VRNM_SELF_NOTE_AUTH_V1" ||
        // owner_addr || alpha_0)` so an unauthenticated attacker cannot brick `NetworkAlphaEpoch`!
        let Some(ref tag) = note.sender_auth_tag else {
            return Err(VaultError::InvalidNoteCommitment);
        };
        let expected_tag = if let Some(key) = expected_sender_key {
            compute_sender_note_auth_tag(
                key,
                &note.note_id,
                &note.sender_addr,
                &note.recipient_addr,
                &note.nonce,
            )
        } else {
            self.compute_self_note_auth_tag(note)
        };
        if !ct_eq_32(tag, &expected_tag) {
            return Err(VaultError::InvalidNoteCommitment);
        }

        let expected_meta = derive_note_meta_scalar(
            &core_note_id,
            &note.sender_addr,
            &note.recipient_addr,
            &note.nonce,
        );

        let vault_engine = self.build_engine()?;
        let cur = self.assembled_balance()?;

        // H-15 / C-04: Support BOTH cross-vault `N`-party `alpha_net` notes AND single-validator `(N+1)`-party notes.
        let lifted_note: AuthValue = if self.num_validators >= 2
            && note.amount_shares.len() == self.num_validators
        {
            let net_engine = self.build_network_engine()?;

            // C-07 / C-04 / M-11: Verify committee-authenticated `meta_tag_auth == expected_meta`
            // under `alpha_net`, propagating any `net_engine` abort across the entire shared committee!
            let meta_diff = note
                .meta_tag_auth
                .sub_const(expected_meta, net_engine.party_keys())?;
            let meta_sid = derive_sub_session_id(session_id, b"CSNTMETA", 0, 0);
            let meta_open = match net_engine.open_and_mac_check(meta_sid, &meta_diff, commit_scheme) {
                Ok(v) => v,
                Err(cert) => {
                    if net_engine.is_tainted() {
                        self.mark_network_tainted();
                    }
                    return Err(VaultError::ValidatorTamperingDetected(cert));
                }
            };
            if !ct_eq_u128(meta_open, 0) {
                return Err(VaultError::InvalidNoteCommitment);
            }

            // C-08 / C-04 / M-11: Verify `range_bits` SPDZ range proof on `note.amount_shares`
            // under `alpha_net`, propagating taint globally on failure!
            let note_rp_sid = derive_sub_session_id(session_id, b"CSNTRPG0", 1, 0);
            if let Err(err) = Self::verify_spdz_range_proof(
                note_rp_sid,
                &net_engine,
                &note.amount_shares,
                &note.amount_bits,
                commit_scheme,
            ) {
                if net_engine.is_tainted() {
                    self.mark_network_tainted();
                }
                return Err(err);
            }

            // H-15 / H-12 / C-04 / M-11: Zero-leak verified key conversion `alpha_net -> alpha_vault`
            // using a preprocessed non-zero Party-0 input mask `(r_mask, [r_mask])`.
            let (mut r_mask, r_net) = Self::preprocess_input_mask(&net_engine)?;
            let masked_net = note.amount_shares.add(&r_net)?;
            let lift_sid = derive_sub_session_id(session_id, b"CSNTLIFT", 2, 0);
            let u_open = match net_engine.open_and_mac_check(
                lift_sid,
                &masked_net,
                commit_scheme,
            ) {
                Ok(v) => v,
                Err(cert) => {
                    zeroize_u128(&mut r_mask);
                    if net_engine.is_tainted() {
                        self.mark_network_tainted();
                    }
                    return Err(VaultError::ValidatorTamperingDetected(cert));
                }
            };
            let mut v_plain = sub_mod(u_open, r_mask);
            zeroize_u128(&mut r_mask);
            let m0 = mul_mod(self.client.alpha_0, v_plain);
            zeroize_u128(&mut v_plain);

            let mut lifted_shares = Vec::with_capacity(self.num_validators + 1);
            lifted_shares.push(SpdzShare::new(0, 0, m0)?);
            for (idx, s) in note.amount_shares.shares().iter().enumerate() {
                lifted_shares.push(SpdzShare::new((idx + 1) as u16, s.value, s.mac)?);
            }
            AuthValue::from_shares(lifted_shares)?
        } else if note.amount_shares.len() == self.num_validators + 1 {
            // C-07 / C-01 / M-11: Verify `meta_tag_auth == expected_meta` under `vault_engine`.
            let meta_diff = note
                .meta_tag_auth
                .sub_const(expected_meta, vault_engine.party_keys())?;
            let meta_sid = derive_sub_session_id(session_id, b"CSVTMETA", 0, 0);
            let meta_open = match vault_engine.open_and_mac_check(meta_sid, &meta_diff, commit_scheme) {
                Ok(v) => v,
                Err(cert) => {
                    if vault_engine.is_tainted() {
                        self.mark_network_tainted();
                    }
                    return Err(VaultError::ValidatorTamperingDetected(cert));
                }
            };
            if !ct_eq_u128(meta_open, 0) {
                return Err(VaultError::InvalidNoteCommitment);
            }

            // C-08 / C-01 / M-11: Verify `range_bits` SPDZ range proof on `note.amount_shares`
            // under `vault_engine`.
            let note_rp_sid = derive_sub_session_id(session_id, b"CSVTRPG0", 1, 0);
            if let Err(err) = Self::verify_spdz_range_proof(
                note_rp_sid,
                &vault_engine,
                &note.amount_shares,
                &note.amount_bits,
                commit_scheme,
            ) {
                if vault_engine.is_tainted() {
                    self.mark_network_tainted();
                }
                return Err(err);
            }
            note.amount_shares.clone()
        } else {
            return Err(VaultError::Spdz(SpdzError::PartyMismatch));
        };

        let candidate = cur.add(&lifted_note)?;

        // C-08 / C-01 / M-11: Verify `0 <= candidate = cur + note < 2^range_bits` via full
        // zero-leak SPDZ range proof (prevents vault overflow lockup!).
        let mut r_cand = random_field_elem();
        let r_cand_auth = vault_engine.deal_secret(r_cand)?;
        let masked_cand = candidate.add(&r_cand_auth)?;
        let cand_open_sid = derive_sub_session_id(session_id, b"CSCNDOPN", 3, 0);
        let cand_u = match vault_engine.open_and_mac_check(
            cand_open_sid,
            &masked_cand,
            commit_scheme,
        ) {
            Ok(v) => v,
            Err(cert) => {
                zeroize_u128(&mut r_cand);
                if vault_engine.is_tainted() {
                    self.mark_network_tainted();
                }
                return Err(VaultError::ValidatorTamperingDetected(cert));
            }
        };
        let mut cand_plain = sub_mod(cand_u, r_cand);
        zeroize_u128(&mut r_cand);
        if cand_plain > self.max_range_value() {
            zeroize_u128(&mut cand_plain);
            return Err(VaultError::ValidatorTamperingDetected(
                BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    CheaterReason::RangeProofFailed,
                    Vec::new(),
                ),
            ));
        }
        let cand_bits = vault_engine.deal_bits(cand_plain)?;
        zeroize_u128(&mut cand_plain);
        let cand_rp_sid = derive_sub_session_id(session_id, b"CSCNDRP0", 4, 0);
        if let Err(err) = Self::verify_spdz_range_proof(
            cand_rp_sid,
            &vault_engine,
            &candidate,
            &cand_bits,
            commit_scheme,
        ) {
            if vault_engine.is_tainted() {
                self.mark_network_tainted();
            }
            return Err(err);
        }

        // Re-blind with a fresh zero-sum additive mask so validators cannot correlate pre/post shares.
        let mut slots = [candidate];
        let (vd, md) = vault_engine.generate_honest_pss_deltas(1)?;
        let gamma = random_nonzero_field_elem();
        let pss_sid = derive_sub_session_id(session_id, b"CSCNDPSS", 5, 0);
        if let Err(err) = vault_engine.authenticated_pss_refresh(
            pss_sid,
            &mut slots,
            &vd,
            &md,
            gamma,
            commit_scheme,
        ) {
            if vault_engine.is_tainted() {
                self.mark_network_tainted();
            }
            return Err(err.into());
        }

        {
            let mut claimed = self
                .claimed_notes
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            if claimed.contains(&note_nullifier)
                || claimed.contains(&core_note_id)
                || claimed.contains(&note.note_id)
            {
                return Err(VaultError::NoteAlreadyClaimed {
                    note_id: note.note_id,
                });
            }
            claimed.insert(note_nullifier);
            claimed.insert(core_note_id);
            claimed.insert(note.note_id);
        }
        self.write_back_balance(&slots[0]);
        Ok(())
    }

    /// Co-sign and execute a full `(N + 1)`-party SPDZ confidential spend of `amount` from this
    /// vault into a new authenticated [`ShieldedDepositNote`] for `recipient_addr`.
    ///
    /// Enforces:
    /// - `0 <= amount < 2^range_bits`
    /// - `0 <= B_sender - amount < 2^range_bits` (no overdraft / underflow)
    /// - Full `(N + 1)`-party SPDZ MAC verification (neither 100% colluding validators NOR a
    ///   malicious client alone can forge or inflate funds!)
    /// - Emits a cross-vault `alpha_net`-authenticated note (H-15) with committee-authenticated
    ///   `note_id` commitment (C-07) and `range_bits` range witnesses (C-08).
    /// Co-sign a same-vault spend.
    ///
    /// **HIGH-12 Security Gate:** Cross-vault spends (`recipient_addr != self.client.owner_addr`)
    /// MUST use [`Self::execute_cosigned_spend_authenticated`] with an out-of-band
    /// `recipient_shared_key` so even `N`-of-`N` colluding validators cannot forge cross-vault
    /// deposit notes into the recipient's vault.
    pub fn execute_cosigned_spend(
        &mut self,
        session_id: u64,
        recipient_addr: [u8; 32],
        amount: u128,
        claimed_sender_balance: u128,
    ) -> Result<ShieldedDepositNote, VaultError> {
        if recipient_addr != self.client.owner_addr {
            return Err(VaultError::InvalidParameters(
                "HIGH-12: cross-vault spend requires execute_cosigned_spend_authenticated with recipient_shared_key",
            ));
        }
        self.execute_cosigned_spend_inner(session_id, recipient_addr, amount, claimed_sender_balance)
    }

    fn execute_cosigned_spend_inner(
        &mut self,
        session_id: u64,
        recipient_addr: [u8; 32],
        amount: u128,
        claimed_sender_balance: u128,
    ) -> Result<ShieldedDepositNote, VaultError> {
        if claimed_sender_balance < amount {
            return Err(VaultError::InsufficientBalance);
        }
        // H-12: Cross-vault spends require >= 2 validators so notes are authenticated under the
        // shared network committee key `alpha_net` (a 1-validator vault cannot emit a cross-vault
        // note claimable by a distinct recipient).
        if self.num_validators < 2 && recipient_addr != self.client.owner_addr {
            return Err(VaultError::InvalidParameters(
                "cross-vault spend requires at least 2 validators",
            ));
        }
        let engine = self.build_engine()?;
        let commit = ItCwCommitmentScheme::new_random();
        let gamma = random_nonzero_field_elem();

        let mut sender_bal = self.assembled_balance()?;
        let mut note_out = engine.share_public_const(0)?;

        let v_bits = engine.deal_bits(amount)?;
        let rem_bits = engine.deal_bits(claimed_sender_balance - amount)?;
        let note_bits = engine.deal_bits(amount)?;
        let squares: Vec<_> = (0..(3 * self.range_bits))
            .map(|_| engine.generate_beaver_square())
            .collect::<Result<Vec<_>, _>>()?;
        let blind_triple = engine.generate_beaver_triple()?;

        let spend_sid = derive_sub_session_id(session_id, b"CSSPNDTX", 0, 0);
        if let Err(err) = engine.execute_verified_transfer(
            spend_sid,
            &mut sender_bal,
            &mut note_out,
            &v_bits,
            &rem_bits,
            &note_bits,
            squares,
            blind_triple,
            gamma,
            &commit,
        ) {
            if engine.is_tainted() {
                self.mark_network_tainted();
            }
            return Err(err.into());
        }

        // H-12 & HIGH-12: For same-vault notes keep Party-0 (`alpha_0 + alpha_net`) so N-of-N
        // colluding validators learn 0 bits; for cross-vault handoff notes under `alpha_net`
        // (1..=N), `execute_cosigned_spend_authenticated` ALWAYS binds `sender_auth_tag`.
        let note_engine = if self.num_validators >= 2 && recipient_addr != self.client.owner_addr {
            self.build_network_engine()?
        } else {
            engine
        };
        let mut note =
            Self::build_authenticated_note(&note_engine, self.client.owner_addr, recipient_addr, amount)?;
        if recipient_addr == self.client.owner_addr {
            note.sender_auth_tag = Some(self.compute_self_note_auth_tag(&note));
        }

        self.write_back_balance(&sender_bal);
        Ok(note)
    }

    /// Co-sign and execute a full `(N + 1)`-party SPDZ confidential spend into a cross-vault
    /// [`ShieldedDepositNote`] carrying a mandatory out-of-band `sender_auth_tag` bound under
    /// `recipient_shared_key`, preventing even 100% (`N`-of-`N`) colluding validators from forging
    /// a note into the recipient's vault (closing H-09 and HIGH-12).
    pub fn execute_cosigned_spend_authenticated(
        &mut self,
        session_id: u64,
        recipient_addr: [u8; 32],
        amount: u128,
        claimed_sender_balance: u128,
        recipient_shared_key: &[u8; 32],
    ) -> Result<ShieldedDepositNote, VaultError> {
        let mut note = self.execute_cosigned_spend_inner(
            session_id,
            recipient_addr,
            amount,
            claimed_sender_balance,
        )?;
        note.sender_auth_tag = Some(compute_sender_note_auth_tag(
            recipient_shared_key,
            &note.note_id,
            &note.sender_addr,
            &note.recipient_addr,
            &note.nonce,
        ));
        Ok(note)
    }

    /// Verify that a standalone blinding split `B = B_client_mask + B_network` preserves zero
    /// information against 100% network collusion.
    pub fn verify_blinding_zero_info_consistency(
        validator_value_sum: u128,
        validator_mac_sum: u128,
        validator_alpha_sum: u128,
        candidate_balance: u128,
    ) -> Result<(u128, u128, u128), VaultError> {
        if validator_value_sum >= PRIME_P
            || validator_mac_sum >= PRIME_P
            || validator_alpha_sum >= PRIME_P
            || candidate_balance >= PRIME_P
        {
            return Err(VaultError::Spdz(SpdzError::FieldElementOutOfRange));
        }
        // Construct exact valid client-held `(value_0, mac_0, alpha_0)` explaining ANY candidate_balance.
        let value_0 = sub_mod(candidate_balance, validator_value_sum);
        let alpha_0 = random_nonzero_field_elem();
        let alpha_total = add_mod(validator_alpha_sum, alpha_0);
        let mac_0 = sub_mod(mul_mod(alpha_total, candidate_balance), validator_mac_sum);
        let _ = split_additive_raw(candidate_balance, 2)?;
        Ok((value_0, mac_0, alpha_0))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spdz_mpc::CheaterReason;

    #[test]
    fn test_100_percent_validator_collusion_zero_bits_and_tamper_abort() {
        let owner = [0xAAu8; 32];
        let commit = ItCwCommitmentScheme::new_random();
        let true_balance = 7_500_000_000_000u128; // 75,000 VRNM
        let mut vault = ClientBlindedVault::open_vault(owner, 16, 52, true_balance).unwrap();

        // 1. ALL 16 validators (100% of network!) collude and pool their shares and MAC keys.
        let val_sum = vault.validators.colluding_validator_value_sum();
        let mac_sum = vault.validators.colluding_validator_mac_sum();
        let alpha_sum = vault.validators.colluding_validator_alpha_sum();

        // Constructive Shannon-secrecy proof: the 100% validator view is algebraically identical
        // for ANY candidate balance in F_p!
        for &candidate in &[0u128, 1, 500, 2_100_000_000_000_000, PRIME_P - 1] {
            let (v0, m0, a0) = ClientBlindedVault::verify_blinding_zero_info_consistency(
                val_sum, mac_sum, alpha_sum, candidate,
            )
            .unwrap();
            assert_eq!(add_mod(val_sum, v0), candidate);
            let alpha_tot = add_mod(alpha_sum, a0);
            assert_eq!(add_mod(mac_sum, m0), mul_mod(alpha_tot, candidate));
        }

        // 2. Honest reconstruction returns exact true balance.
        assert_eq!(
            vault.verify_and_reconstruct_balance(1, &commit).unwrap(),
            true_balance
        );

        // 3. Even if ALL 16 validators collude to steal/inflate 1 vern, the user's MAC check aborts!
        vault.validators.validator_shares[0].value =
            add_mod(vault.validators.validator_shares[0].value, 1);
        let err = vault.verify_and_reconstruct_balance(2, &commit).unwrap_err();
        match err {
            VaultError::ValidatorTamperingDetected(cert) => {
                assert_eq!(cert.reason, CheaterReason::GlobalMacCheckAbort);
            }
            other => panic!("expected ValidatorTamperingDetected, got {other:?}"),
        }
    }

    #[test]
    fn test_malicious_client_cannot_inflate_vault_and_offline_note_absorb() {
        let owner = [0xBBu8; 32];
        let bob = [0xCCu8; 32];
        let commit = ItCwCommitmentScheme::new_random();
        let mut vault = ClientBlindedVault::open_vault(owner, 8, 52, 50_000).unwrap();

        // HIGH-12: Unbacked `create_deposit_note` MUST fail closed in production!
        assert!(matches!(
            vault.create_deposit_note(25_000),
            Err(VaultError::InvalidParameters(_))
        ));

        // Offline note deposit + absorption + replay rejection (via verified L1 receipt!).
        let mut auth = crate::safety_finality::ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        let mut committee = BTreeSet::new();
        for vid in 0..4u64 {
            let k = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                vid,
                [(vid + 50) as u8; 32],
                4,
            );
            auth.register_public_key(k.public_key());
            committee.insert(vid);
            keys.push(k);
        }
        let mut receipt = L1TurnstileDepositReceipt {
            epoch: 1,
            deposit_nonce: [0x12u8; 32],
            recipient_addr: owner,
            amount: 25_000,
            quorum_signatures: Vec::new(),
        };
        let rmsg = receipt.sign_bytes();
        receipt.quorum_signatures = [0usize, 1, 2]
            .iter()
            .map(|&i| keys[i].sign_message(&rmsg))
            .collect();
        let note = vault
            .create_deposit_note_from_l1_receipt(&receipt, &committee, &auth)
            .unwrap();
        // Replaying the same L1 deposit receipt MUST be rejected!
        assert!(matches!(
            vault.create_deposit_note_from_l1_receipt(&receipt, &committee, &auth),
            Err(VaultError::NoteAlreadyClaimed { .. })
        ));
        vault.absorb_deposit_note(10, &note, &commit).unwrap();
        assert_eq!(
            vault.verify_and_reconstruct_balance(11, &commit).unwrap(),
            75_000
        );
        assert!(matches!(
            vault.absorb_deposit_note(12, &note, &commit),
            Err(VaultError::NoteAlreadyClaimed { .. })
        ));

        // HIGH-12: Unauthenticated cross-vault `execute_cosigned_spend` MUST fail closed!
        assert!(matches!(
            vault.execute_cosigned_spend(19, bob, 30_000, 75_000),
            Err(VaultError::InvalidParameters(_))
        ));

        // Legitimate authenticated cross-vault spend of 30,000 leaves 45,000.
        let bob_shared_key = [0x99u8; 32];
        let _out_note = vault
            .execute_cosigned_spend_authenticated(20, bob, 30_000, 75_000, &bob_shared_key)
            .unwrap();
        assert_eq!(
            vault.verify_and_reconstruct_balance(21, &commit).unwrap(),
            45_000
        );

        // Malicious client tries to inflate Party 0's share by +1,000,000 -> rejected by SPDZ MAC!
        vault.client.tamper_client_value(1_000_000);
        assert!(matches!(
            vault.verify_and_reconstruct_balance(22, &commit),
            Err(VaultError::ValidatorTamperingDetected(_))
        ));
        assert!(matches!(
            vault.execute_cosigned_spend_authenticated(23, bob, 500_000, 1_045_000, &bob_shared_key),
            Err(VaultError::ValidatorTamperingDetected(_))
        ));
    }

    #[test]
    fn test_c07_c08_h15_note_id_replay_range_proof_and_cross_vault_transfer() {
        // H-15: Alice and Bob open separate vaults sharing a 4-validator committee (`alpha_net`)
        // with completely independent client MAC keys `alpha_0_Alice != alpha_0_Bob`!
        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let committee = SpdzProtocolEngine::new(cfg).unwrap();
        let committee_keys: Vec<SpdzPartyKey> = committee.party_keys().to_vec();
        let commit = ItCwCommitmentScheme::new_random();

        let alice_addr = [0xA1u8; 32];
        let bob_addr = [0xB2u8; 32];
        let mut alice = ClientBlindedVault::open_vault_with_committee(
            alice_addr,
            committee_keys.clone(),
            16,
            10_000,
        )
        .unwrap();
        let mut bob = ClientBlindedVault::open_vault_with_committee(
            bob_addr,
            committee_keys,
            16,
            60_000,
        )
        .unwrap();
        assert_ne!(alice.client.alpha_share(), bob.client.alpha_share());

        // H-15 & HIGH-12: Cross-vault transfer Alice -> Bob requires `execute_cosigned_spend_authenticated`
        // + `absorb_deposit_note_with_sender_auth`!
        let shared_secret = [0x77u8; 32];
        let note = alice
            .execute_cosigned_spend_authenticated(100, bob_addr, 2_000, 10_000, &shared_secret)
            .unwrap();
        assert_eq!(alice.verify_and_reconstruct_balance(101, &commit).unwrap(), 8_000);

        // HIGH-12: Unauthenticated `absorb_deposit_note` MUST reject cross-vault notes!
        assert_eq!(
            bob.absorb_deposit_note(109, &note, &commit),
            Err(VaultError::InvalidNoteCommitment)
        );

        // C-07: Flipping 1 byte in `note_id` MUST fail InvalidNoteCommitment (no infinite replay!).
        let mut flipped = note.clone();
        flipped.note_id[0] ^= 0x01;
        assert_eq!(
            bob.absorb_deposit_note_with_sender_auth(110, &flipped, &shared_secret, &commit),
            Err(VaultError::InvalidNoteCommitment)
        );

        // C-07: Mutating `nonce` AND recomputing `note_id` MUST STILL fail `sender_auth_tag` / `meta_tag_auth`!
        let mut rehashed = note.clone();
        rehashed.nonce[0] ^= 0xFF;
        let (_, rehashed_id) = derive_note_id(
            &rehashed.sender_addr,
            &rehashed.recipient_addr,
            &rehashed.nonce,
            &rehashed.amount_shares,
            &rehashed.amount_bits,
            &rehashed.meta_tag_auth,
        );
        rehashed.note_id = rehashed_id;
        assert_eq!(
            bob.absorb_deposit_note_with_sender_auth(111, &rehashed, &shared_secret, &commit),
            Err(VaultError::InvalidNoteCommitment)
        );

        // Genuine absorption succeeds once and rejects replay!
        bob.absorb_deposit_note_with_sender_auth(120, &note, &shared_secret, &commit)
            .unwrap();
        assert_eq!(bob.verify_and_reconstruct_balance(121, &commit).unwrap(), 62_000);
        assert!(matches!(
            bob.absorb_deposit_note_with_sender_auth(122, &note, &shared_secret, &commit),
            Err(VaultError::NoteAlreadyClaimed { .. })
        ));

        // C-08: `create_deposit_note_for_test` rejects negative/overflow amount (`PRIME_P - 10` > 2^16 - 1).
        assert!(matches!(
            bob.create_deposit_note_for_test(PRIME_P - 10),
            Err(VaultError::InvalidParameters(_))
        ));

        // C-08: Absorbing a note that would overflow Bob's 16-bit balance (`62_000 + 5_000 = 67_000 >= 65_536`)
        // MUST abort with RangeProofFailed and leave Bob's balance untouched!
        let overflow_note = alice
            .execute_cosigned_spend_authenticated(200, bob_addr, 5_000, 8_000, &shared_secret)
            .unwrap();
        let err = bob
            .absorb_deposit_note_with_sender_auth(210, &overflow_note, &shared_secret, &commit)
            .expect_err("vault overflow note MUST abort");
        assert!(matches!(
            err,
            VaultError::ValidatorTamperingDetected(BlameCertificate {
                reason: CheaterReason::RangeProofFailed,
                ..
            })
        ));
        assert_eq!(bob.verify_and_reconstruct_balance(211, &commit).unwrap(), 62_000);

        // H-09 regression: With `execute_cosigned_spend_authenticated` +
        // `absorb_deposit_note_with_sender_auth`, even 100% (N-of-N) colluding validators holding
        // `alpha_net` CANNOT forge a valid cross-vault deposit note into Bob's vault!
        let auth_note = alice
            .execute_cosigned_spend_authenticated(220, bob_addr, 1_000, 3_000, &shared_secret)
            .unwrap();
        assert!(auth_note.sender_auth_tag.is_some());
        // Colluding validators tamper with or forge a note without knowing `shared_secret`:
        let mut forged_note = auth_note.clone();
        forged_note.sender_auth_tag = Some([0xDE; 32]);
        assert_eq!(
            bob.absorb_deposit_note_with_sender_auth(221, &forged_note, &shared_secret, &commit),
            Err(VaultError::InvalidNoteCommitment)
        );
        // Genuine sender-authenticated note absorbs cleanly!
        bob.absorb_deposit_note_with_sender_auth(222, &auth_note, &shared_secret, &commit)
            .unwrap();
        assert_eq!(bob.verify_and_reconstruct_balance(223, &commit).unwrap(), 63_000);
    }

    #[test]
    fn test_m03_same_vault_note_branch_enforces_sender_auth_tag() {
        let commit = ItCwCommitmentScheme::new_random();
        let owner = [0x91u8; 32];
        let mut vault = ClientBlindedVault::open_vault(owner, 4, 16, 1_000).unwrap();
        let note = vault.create_deposit_note_for_test(500).unwrap();
        let secret = [0x44u8; 32];

        // Same-vault (N+1)-share note without sender_auth_tag MUST fail when sender_auth is required!
        assert_eq!(
            vault.absorb_deposit_note_with_sender_auth(300, &note, &secret, &commit),
            Err(VaultError::InvalidNoteCommitment)
        );

        // Wrong tag on (N+1)-share note MUST also fail!
        let mut bad_tag_note = note.clone();
        bad_tag_note.sender_auth_tag = Some([0xAAu8; 32]);
        assert_eq!(
            vault.absorb_deposit_note_with_sender_auth(301, &bad_tag_note, &secret, &commit),
            Err(VaultError::InvalidNoteCommitment)
        );
        assert_eq!(vault.verify_and_reconstruct_balance(302, &commit).unwrap(), 1_000);

        // Valid sender_auth_tag over (note_id, sender, recipient, nonce) succeeds cleanly!
        let mut auth_note = note;
        auth_note.sender_auth_tag = Some(compute_sender_note_auth_tag(
            &secret,
            &auth_note.note_id,
            &auth_note.sender_addr,
            &auth_note.recipient_addr,
            &auth_note.nonce,
        ));
        vault
            .absorb_deposit_note_with_sender_auth(303, &auth_note, &secret, &commit)
            .unwrap();
        assert_eq!(vault.verify_and_reconstruct_balance(304, &commit).unwrap(), 1_500);
    }

    #[test]
    fn test_h12_zero_net_alpha_and_1_validator_cross_vault_rejected() {
        let owner = [0x11u8; 32];
        let bob = [0x22u8; 32];
        // Committee keys summing to 0 mod PRIME_P MUST be rejected!
        let k0 = SpdzPartyKey::new(0, 12345).unwrap();
        let k1 = SpdzPartyKey::new(1, crate::field::sub_mod(0, 12345)).unwrap();
        assert!(matches!(
            ClientBlindedVault::open_vault_with_committee(owner, vec![k0, k1], 16, 100),
            Err(VaultError::InvalidParameters(_))
        ));

        // 1-validator vault MUST reject cross-vault spend to a different recipient without burning balance!
        let mut single = ClientBlindedVault::open_vault(owner, 1, 16, 500).unwrap();
        assert!(matches!(
            single.execute_cosigned_spend(400, bob, 100, 500),
            Err(VaultError::InvalidParameters(_))
        ));
        let commit = ItCwCommitmentScheme::new_random();
        assert_eq!(single.verify_and_reconstruct_balance(401, &commit).unwrap(), 500);
    }

    #[test]
    fn test_c02_c04_h02_c03_shared_network_taint_pre_mac_sender_auth_and_blinded_balance() {
        let alice_addr = [0x11u8; 32];
        let bob_addr = [0x22u8; 32];
        let dummy_addr = [0x33u8; 32];
        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let committee = SpdzProtocolEngine::new(cfg).unwrap();
        let keys: Vec<SpdzPartyKey> = committee.party_keys().to_vec();
        let epoch = NetworkAlphaEpoch::new(keys.clone()).unwrap();
        let mut alice =
            ClientBlindedVault::open_vault_with_network_epoch(alice_addr, &epoch, 16, 10_000)
                .unwrap();
        let mut bob =
            ClientBlindedVault::open_vault_with_network_epoch(bob_addr, &epoch, 16, 1_000).unwrap();
        let mut dummy =
            ClientBlindedVault::open_vault_with_committee(dummy_addr, keys.clone(), 16, 500)
                .unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let shared_key = [0x77u8; 32];

        // C-03 regression: verify_and_reconstruct_balance masks B with a fresh Party-0 blind r_mask
        // so validators' committed residuals are NEVER evaluated on plaintext B (different residuals
        // on repeated calls even with identical balance)!
        use std::sync::Mutex as StdMutex;
        struct CaptureResiduals {
            inner: ItCwCommitmentScheme,
            vals: StdMutex<Vec<u128>>,
        }
        impl SpdzCommitmentScheme for CaptureResiduals {
            type Commitment = <ItCwCommitmentScheme as SpdzCommitmentScheme>::Commitment;
            type Opening = <ItCwCommitmentScheme as SpdzCommitmentScheme>::Opening;
            fn commit(&self, session_id: u64, party_id: u16, value: u128) -> (Self::Commitment, Self::Opening) {
                self.vals.lock().unwrap().push(value);
                self.inner.commit(session_id, party_id, value)
            }
            fn verify_opening(
                &self,
                session_id: u64,
                party_id: u16,
                commitment: &Self::Commitment,
                opening: &Self::Opening,
            ) -> Result<u128, BlameCertificate> {
                self.inner.verify_opening(session_id, party_id, commitment, opening)
            }
        }
        let cap1 = CaptureResiduals {
            inner: ItCwCommitmentScheme::new_random(),
            vals: StdMutex::new(Vec::new()),
        };
        let cap2 = CaptureResiduals {
            inner: ItCwCommitmentScheme::new_random(),
            vals: StdMutex::new(Vec::new()),
        };
        assert_eq!(bob.verify_and_reconstruct_balance(490, &cap1).unwrap(), 1_000);
        assert_eq!(bob.verify_and_reconstruct_balance(491, &cap2).unwrap(), 1_000);
        assert_ne!(
            *cap1.vals.lock().unwrap(),
            *cap2.vals.lock().unwrap(),
            "C-03: validator residuals must be blinded by fresh per-call Party-0 mask r_mask"
        );

        // H-02 regression: unauthenticated attacker or MitM flipping 1 bit in `meta_tag_auth` OR
        // `amount_bits[0]` (even with recomputed note_id without sender_auth_tag) MUST be rejected
        // BEFORE running tainting SPDZ MAC checks, leaving Bob's vault 100% untainted!
        let honest_auth_note = alice
            .execute_cosigned_spend_authenticated(495, bob_addr, 200, 10_000, &shared_key)
            .unwrap();
        let mut mitm_note = honest_auth_note.clone();
        mitm_note.amount_bits[0].shares_mut()[0].mac =
            add_mod(mitm_note.amount_bits[0].shares()[0].mac, 1);
        assert_eq!(
            bob.absorb_deposit_note_with_sender_auth(496, &mitm_note, &shared_key, &commit),
            Err(VaultError::InvalidNoteCommitment)
        );
        assert!(!bob.is_tainted(), "H-02: MitM bit-flip in amount_bits must NOT taint Bob's vault");

        let mut unauth_probe = honest_auth_note.clone();
        unauth_probe.meta_tag_auth.shares_mut()[0].value =
            add_mod(unauth_probe.meta_tag_auth.shares()[0].value, 1);
        let (_, recomputed_id) = derive_note_id(
            &unauth_probe.sender_addr,
            &unauth_probe.recipient_addr,
            &unauth_probe.nonce,
            &unauth_probe.amount_shares,
            &unauth_probe.amount_bits,
            &unauth_probe.meta_tag_auth,
        );
        unauth_probe.note_id = recomputed_id;
        unauth_probe.sender_auth_tag = None;
        assert_eq!(
            bob.absorb_deposit_note_with_sender_auth(497, &unauth_probe, &shared_key, &commit),
            Err(VaultError::InvalidNoteCommitment)
        );
        assert!(
            !bob.is_tainted() && !epoch.is_tainted(),
            "H-02: unauthenticated note without valid sender_auth_tag must NOT taint vault or committee"
        );

        // C-04 regression: N-1 corrupt validators aborting net_engine on throwaway `dummy` vault
        // MUST immediately taint `alpha_net` across ALL vaults (alice, bob, dummy, and epoch)!
        let dummy_key = [0x66u8; 32];
        let mut dummy_probe = alice
            .execute_cosigned_spend_authenticated(500, dummy_addr, 500, 9_800, &dummy_key)
            .unwrap();
        dummy_probe.meta_tag_auth.shares_mut()[0].value =
            add_mod(dummy_probe.meta_tag_auth.shares()[0].value, 1);
        let (_, dummy_recomputed_id) = derive_note_id(
            &dummy_probe.sender_addr,
            &dummy_probe.recipient_addr,
            &dummy_probe.nonce,
            &dummy_probe.amount_shares,
            &dummy_probe.amount_bits,
            &dummy_probe.meta_tag_auth,
        );
        dummy_probe.note_id = dummy_recomputed_id;
        dummy_probe.sender_auth_tag = Some(compute_sender_note_auth_tag(
            &dummy_key,
            &dummy_probe.note_id,
            &dummy_probe.sender_addr,
            &dummy_probe.recipient_addr,
            &dummy_probe.nonce,
        ));

        assert!(
            dummy
                .absorb_deposit_note_with_sender_auth(501, &dummy_probe, &dummy_key, &commit)
                .is_err(),
            "C-04: tampered cross-vault note on throwaway vault must abort"
        );
        assert!(dummy.is_tainted(), "C-04: throwaway vault must be tainted");
        assert!(epoch.is_tainted(), "C-04: shared NetworkAlphaEpoch must be tainted");
        assert!(
            bob.is_tainted() && alice.is_tainted(),
            "C-04: ALL vaults sharing alpha_net MUST be immediately tainted on throwaway abort"
        );
        assert!(
            bob.absorb_deposit_note_with_sender_auth(503, &honest_auth_note, &shared_key, &commit)
                .is_err()
        );
        assert!(bob.verify_and_reconstruct_balance(504, &commit).is_err());
        assert!(ClientBlindedVault::open_vault_with_committee([0x44u8; 32], keys, 16, 100).is_err());
    }

    #[test]
    fn test_c01_m10_m11_throwaway_vault_mac_abort_taints_shared_alpha_net_and_permuted_keys() {
        let victim_addr = [0xA1u8; 32];
        let attacker_addr = [0xB2u8; 32];
        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let committee = SpdzProtocolEngine::new(cfg).unwrap();
        let keys: Vec<SpdzPartyKey> = committee.party_keys().to_vec();
        let epoch = NetworkAlphaEpoch::new(keys.clone()).unwrap();

        let victim =
            ClientBlindedVault::open_vault_with_network_epoch(victim_addr, &epoch, 16, 5_000)
                .unwrap();
        let mut throwaway =
            ClientBlindedVault::open_vault_with_network_epoch(attacker_addr, &epoch, 16, 100)
                .unwrap();
        let commit = ItCwCommitmentScheme::new_random();

        // M-10: Permuting validator committee keys OR re-splitting the same alpha_net MUST hash
        // to the exact same committee epoch fingerprint so taint latch cannot be bypassed!
        let mut permuted_keys = keys.clone();
        permuted_keys.reverse();
        assert_eq!(
            committee_epoch_fingerprint(&keys),
            committee_epoch_fingerprint(&permuted_keys),
            "M-10: permuted committee_keys must share identical epoch fingerprint"
        );
        let mut resplit_keys = keys.clone();
        let a0 = add_mod(resplit_keys[0].alpha_share(), 999);
        let a1 = sub_mod(resplit_keys[1].alpha_share(), 999);
        resplit_keys[0] = SpdzPartyKey::new(0, a0).unwrap();
        resplit_keys[1] = SpdzPartyKey::new(1, a1).unwrap();
        assert_eq!(
            committee_epoch_fingerprint(&keys),
            committee_epoch_fingerprint(&resplit_keys),
            "M-10: additive re-split of identical alpha_net must share identical epoch fingerprint"
        );

        // C-01 adversarial attack: zero-collusion attacker perturbs its own throwaway vault's
        // local Party-0 value share by e = 1 and calls verify_and_reconstruct_balance to learn
        // validator residuals. The abort MUST immediately taint the shared NetworkAlphaEpoch and
        // ALL other vaults sharing alpha_net!
        throwaway.client.tamper_client_value(1);
        assert!(throwaway.verify_and_reconstruct_balance(700, &commit).is_err());
        assert!(throwaway.is_tainted(), "C-01: throwaway vault must be tainted");
        assert!(
            epoch.is_tainted(),
            "C-01: throwaway vault MAC abort MUST immediately taint shared NetworkAlphaEpoch"
        );
        assert!(
            victim.is_tainted(),
            "C-01: victim vault sharing alpha_net MUST be immediately tainted"
        );
        assert!(victim.verify_and_reconstruct_balance(701, &commit).is_err());

        // M-10: Opening a new vault with permuted or re-split committee keys MUST fail closed!
        assert!(
            ClientBlindedVault::open_vault_with_committee([0xC3u8; 32], permuted_keys, 16, 10)
                .is_err(),
            "M-10: permuted committee keys must NOT bypass tainted alpha_net registry"
        );
        assert!(
            ClientBlindedVault::open_vault_with_committee([0xD4u8; 32], resplit_keys, 16, 10)
                .is_err(),
            "M-10: re-split committee keys must NOT bypass tainted alpha_net registry"
        );

        // C-01 (second vector): vault_engine abort inside execute_cosigned_spend MUST also
        // immediately taint the shared NetworkAlphaEpoch!
        let committee2 = SpdzProtocolEngine::new(SpdzCommitteeConfig::new(4, 16).unwrap()).unwrap();
        let epoch2 = NetworkAlphaEpoch::new(committee2.party_keys().to_vec()).unwrap();
        let victim2 =
            ClientBlindedVault::open_vault_with_network_epoch(victim_addr, &epoch2, 16, 5_000)
                .unwrap();
        let mut throwaway2 =
            ClientBlindedVault::open_vault_with_network_epoch(attacker_addr, &epoch2, 16, 500)
                .unwrap();
        throwaway2.client.tamper_client_value(7);
        assert!(throwaway2.execute_cosigned_spend(800, attacker_addr, 100, 500).is_err());
        assert!(
            epoch2.is_tainted() && victim2.is_tainted(),
            "C-01: vault_engine abort inside execute_cosigned_spend must taint shared alpha_net"
        );

        // M-11: consecutive session_ids derive disjoint sub-session IDs across all phases.
        let mut seen = BTreeSet::new();
        for sid in 1u64..16 {
            for (tag, phase) in [
                (b"CSRECMAC", 0u32),
                (b"CSNTMETA", 0),
                (b"CSNTRPG0", 1),
                (b"CSNTLIFT", 2),
                (b"CSCNDOPN", 3),
                (b"CSCNDRP0", 4),
                (b"CSCNDPSS", 5),
                (b"CSSPNDTX", 0),
            ] {
                assert!(seen.insert(derive_sub_session_id(sid, tag, phase, 0)));
            }
        }
    }

    #[test]
    fn test_c04_and_h05_shared_nullifiers_and_self_note_auth_stop_double_spend_and_dos() {
        let commit = ItCwCommitmentScheme::new_random();
        let committee_engine =
            SpdzProtocolEngine::new(SpdzCommitteeConfig::new(4, 16).unwrap()).unwrap();
        let epoch = NetworkAlphaEpoch::new_with_epoch(7, committee_engine.party_keys().to_vec()).unwrap();
        let alice_addr = [0xA1u8; 32];
        let bob_addr = [0xB2u8; 32];
        let shared_key = [0x5Au8; 32];

        let mut alice =
            ClientBlindedVault::open_vault_with_network_epoch(alice_addr, &epoch, 16, 10_000)
                .unwrap();
        let mut bob_v1 =
            ClientBlindedVault::open_vault_with_network_epoch(bob_addr, &epoch, 16, 0).unwrap();
        let mut bob_v2 =
            ClientBlindedVault::open_vault_with_network_epoch(bob_addr, &epoch, 16, 0).unwrap();

        // C-04 vector 1: Cross-vault note absorbed into bob_v1 MUST be rejected on bob_v2!
        let note = alice
            .execute_cosigned_spend_authenticated(901, bob_addr, 4_000, 10_000, &shared_key)
            .unwrap();
        bob_v1
            .absorb_deposit_note_with_sender_auth(902, &note, &shared_key, &commit)
            .unwrap();
        assert_eq!(
            bob_v2.absorb_deposit_note_with_sender_auth(903, &note, &shared_key, &commit),
            Err(VaultError::NoteAlreadyClaimed {
                note_id: note.note_id
            }),
            "C-04: cross-vault note must not be double-spent across sibling vaults on same epoch"
        );

        // C-04 vector 2: L1TurnstileDepositReceipt claimed on bob_v1 MUST be rejected on bob_v2
        // AND across a rotated epoch, AND mismatched receipt.epoch MUST be rejected!
        let mut auth = crate::safety_finality::ValidatorAuthRegistry::new();
        let mut l1_committee = BTreeSet::new();
        let mut l1_keys = Vec::new();
        for vid in 1u64..=4 {
            let seed = [0x70u8 + vid as u8; 32];
            let k = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(vid, seed, 4);
            auth.register_public_key(k.public_key());
            l1_committee.insert(vid);
            l1_keys.push(k);
        }
        let mut wrong_epoch_receipt = L1TurnstileDepositReceipt {
            epoch: 6, // != epoch_id 7
            deposit_nonce: [0xC4u8; 32],
            recipient_addr: bob_addr,
            amount: 500,
            quorum_signatures: Vec::new(),
        };
        let wmsg = wrong_epoch_receipt.sign_bytes();
        wrong_epoch_receipt.quorum_signatures =
            (0..3).map(|i| l1_keys[i].sign_message(&wmsg)).collect();
        assert!(
            matches!(
                bob_v1.create_deposit_note_from_l1_receipt(&wrong_epoch_receipt, &l1_committee, &auth),
                Err(VaultError::InvalidNoteCommitment)
            ),
            "C-04: mismatched receipt.epoch must be rejected"
        );

        let mut receipt = L1TurnstileDepositReceipt {
            epoch: 7,
            deposit_nonce: [0xC5u8; 32],
            recipient_addr: bob_addr,
            amount: 500,
            quorum_signatures: Vec::new(),
        };
        let rmsg = receipt.sign_bytes();
        receipt.quorum_signatures = (0..3).map(|i| l1_keys[i].sign_message(&rmsg)).collect();
        let l1_note = bob_v1
            .create_deposit_note_from_l1_receipt(&receipt, &l1_committee, &auth)
            .unwrap();
        assert!(
            matches!(
                bob_v2.create_deposit_note_from_l1_receipt(&receipt, &l1_committee, &auth),
                Err(VaultError::NoteAlreadyClaimed { note_id }) if note_id == receipt.deposit_nonce
            ),
            "C-04: L1 deposit receipt must not be replayed across sibling vaults"
        );
        // Also rejected on a rotated epoch!
        let committee_engine2 =
            SpdzProtocolEngine::new(SpdzCommitteeConfig::new(4, 16).unwrap()).unwrap();
        let epoch_rot =
            NetworkAlphaEpoch::new_with_epoch(7, committee_engine2.party_keys().to_vec()).unwrap();
        let mut bob_rot =
            ClientBlindedVault::open_vault_with_network_epoch(bob_addr, &epoch_rot, 16, 0).unwrap();
        assert!(
            matches!(
                bob_rot.create_deposit_note_from_l1_receipt(&receipt, &l1_committee, &auth),
                Err(VaultError::NoteAlreadyClaimed { note_id }) if note_id == receipt.deposit_nonce
            ),
            "C-04: L1 deposit receipt must not be replayed after epoch rotation"
        );
        // Genuine same-vault L1 note absorbs cleanly!
        bob_v1.absorb_deposit_note(904, &l1_note, &commit).unwrap();

        // H-05: Unauthenticated forged same-vault (N+1)-share note MUST be rejected BEFORE
        // open_and_mac_check without tainting the vault or NetworkAlphaEpoch!
        let mut forged_same = l1_note.clone();
        forged_same.nonce = [0xFEu8; 32];
        forged_same.amount_shares.shares_mut()[0].mac =
            add_mod(forged_same.amount_shares.shares()[0].mac, 12345);
        let (_, recomputed_id) = derive_note_id(
            &forged_same.sender_addr,
            &forged_same.recipient_addr,
            &forged_same.nonce,
            &forged_same.amount_shares,
            &forged_same.amount_bits,
            &forged_same.meta_tag_auth,
        );
        forged_same.note_id = recomputed_id;
        forged_same.sender_auth_tag = None;
        assert_eq!(
            bob_v1.absorb_deposit_note(905, &forged_same, &commit),
            Err(VaultError::InvalidNoteCommitment),
            "H-05: forged same-vault note without self auth tag must fail before MAC check"
        );
        assert!(
            !epoch.is_tainted() && !bob_v1.is_tainted() && !alice.is_tainted(),
            "H-05: forged same-vault note must NOT taint NetworkAlphaEpoch"
        );
    }

    #[test]
    fn test_r11_c05_malleated_meta_tag_auth_shares_cannot_replay_deposit_note() {
        let commit = ItCwCommitmentScheme::new_random();
        let committee_engine =
            SpdzProtocolEngine::new(SpdzCommitteeConfig::new(4, 16).unwrap()).unwrap();
        let epoch =
            NetworkAlphaEpoch::new_with_epoch(11, committee_engine.party_keys().to_vec()).unwrap();

        let alice_addr = [0xA1u8; 32];
        let bob_addr = [0xB2u8; 32];
        let shared_key = [0x77u8; 32];
        let mut alice =
            ClientBlindedVault::open_vault_with_network_epoch(alice_addr, &epoch, 16, 1_000)
                .unwrap();
        let mut bob =
            ClientBlindedVault::open_vault_with_network_epoch(bob_addr, &epoch, 16, 0).unwrap();

        // 1. Alice sends Bob one legitimate cross-vault deposit note for 400.
        let note = alice
            .execute_cosigned_spend_authenticated(1001, bob_addr, 400, 1_000, &shared_key)
            .unwrap();
        bob.absorb_deposit_note_with_sender_auth(1002, &note, &shared_key, &commit)
            .unwrap();
        assert_eq!(bob.verify_and_reconstruct_balance(1003, &commit).unwrap(), 400);

        // 2. C-05 exploit attempt on cross-vault note: Bob linearly perturbs two additive shares
        // of `meta_tag_auth` by (+delta, -delta), recomputes `note_id` and `sender_auth_tag`
        // (preserving exact SPDZ sum and MAC!), and attempts to replay the note!
        let mut malleated = note.clone();
        let delta = 987_654_321u128;
        malleated.meta_tag_auth.shares_mut()[0].value =
            add_mod(malleated.meta_tag_auth.shares()[0].value, delta);
        malleated.meta_tag_auth.shares_mut()[1].value =
            sub_mod(malleated.meta_tag_auth.shares()[1].value, delta);
        let (_, new_note_id) = derive_note_id(
            &malleated.sender_addr,
            &malleated.recipient_addr,
            &malleated.nonce,
            &malleated.amount_shares,
            &malleated.amount_bits,
            &malleated.meta_tag_auth,
        );
        assert_ne!(new_note_id, note.note_id, "malleated share must produce distinct note_id");
        malleated.note_id = new_note_id;
        malleated.sender_auth_tag = Some(compute_sender_note_auth_tag(
            &shared_key,
            &malleated.note_id,
            &malleated.sender_addr,
            &malleated.recipient_addr,
            &malleated.nonce,
        ));
        assert!(
            matches!(
                bob.absorb_deposit_note_with_sender_auth(1004, &malleated, &shared_key, &commit),
                Err(VaultError::NoteAlreadyClaimed { .. })
            ),
            "C-05: malleated meta_tag_auth shares MUST be rejected by core_note_id/nullifier deduplication"
        );
        assert_eq!(bob.verify_and_reconstruct_balance(1005, &commit).unwrap(), 400);

        // 3. C-05 exploit attempt on same-vault note (re-tagged with K_self):
        let same_note = bob.execute_cosigned_spend(1006, bob_addr, 100, 400).unwrap();
        bob.absorb_deposit_note(1007, &same_note, &commit).unwrap();
        assert_eq!(bob.verify_and_reconstruct_balance(1008, &commit).unwrap(), 400);

        let mut malleated_same = same_note.clone();
        malleated_same.meta_tag_auth.shares_mut()[0].value =
            add_mod(malleated_same.meta_tag_auth.shares()[0].value, 42);
        malleated_same.meta_tag_auth.shares_mut()[1].value =
            sub_mod(malleated_same.meta_tag_auth.shares()[1].value, 42);
        let (_, new_same_id) = derive_note_id(
            &malleated_same.sender_addr,
            &malleated_same.recipient_addr,
            &malleated_same.nonce,
            &malleated_same.amount_shares,
            &malleated_same.amount_bits,
            &malleated_same.meta_tag_auth,
        );
        malleated_same.note_id = new_same_id;
        malleated_same.sender_auth_tag = Some(bob.compute_self_note_auth_tag(&malleated_same));
        assert!(
            matches!(
                bob.absorb_deposit_note(1009, &malleated_same, &commit),
                Err(VaultError::NoteAlreadyClaimed { .. })
            ),
            "C-05: malleated same-vault note MUST be rejected as NoteAlreadyClaimed"
        );
        assert_eq!(bob.verify_and_reconstruct_balance(1010, &commit).unwrap(), 400);
    }
}
