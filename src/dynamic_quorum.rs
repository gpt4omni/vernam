//! Zero-Admin Dynamic Committee Resharing (`(t, N) -> (t', N')`) and Epoch State Pruning
//! for Vernam (VRNM) v1.0.
//!
//! Pure information-theoretic cryptography over the Mersenne prime field `F_(2^127 - 1)`:
//! - Zero external crates, zero computational crypto (no SHA-256, RSA, ECDSA, AES, or SipHash).
//! - Zero-reconstruction Shamir share redistribution across arbitrary `(t, N) -> (t', N')`
//!   committee scaling (`4 -> 7 -> 10`) or seat rotation (`4 -> 4`), encrypted under pairwise
//!   one-time pads (OTP) + one-time Carter-Wegman polynomial universal MACs.
//! - Zero-admin permissionless validator admission via Proof-of-Pad trials + quorum endorsements,
//!   automatic slashing/liveness ejection, and BFT threshold adaptation (`f = (N - 1) / 3`, `t = 2f + 1`).
//! - Compact Carter-Wegman threshold-authenticated epoch checkpoints with automatic historical
//!   block-body pruning to enforce a `< 2 GB` steady-state node footprint.
//! - Volatile memory zeroization on `Drop` and redacted `Debug` for all secret keys, OTP masks,
//!   polynomials, shares, and sub-shares.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;

use crate::field::{
    PRIME_P, add_mod, ct_eq_16, mul_mod, random_field_elem, random_nonzero_field_elem, reduce,
    sub_mod, try_inv_mod, zeroize_slice, zeroize_u128,
};

/// Unique non-zero validator identifier and Shamir x-coordinate in `F_(2^127 - 1)`.
pub type ValidatorId = u64;

/// Unique user account identifier in the secret-shared ledger.
pub type AccountId = u64;

/// Minimum BFT committee size (`3f + 1` with `f >= 1`).
pub const MIN_BFT_COMMITTEE_SIZE: usize = 4;

/// Maximum allowable Quantum Bit Error Rate (Shor-Preskill BB84 threshold).
pub const MAX_PROOF_OF_PAD_QBER: f64 = 0.11;

/// Maximum allowable absolute entropy z-score for hardware/quantum randomness checks.
pub const MAX_ENTROPY_Z_SCORE: f64 = 3.0;

/// Minimum OTP pad reserve (1 MiB) required for a candidate validator trial.
pub const MIN_CANDIDATE_PAD_BYTES: u64 = 1_048_576;

/// Target steady-state disk footprint ceiling (2 GiB).
pub const MAX_STEADY_STATE_BYTES: usize = 2 * 1024 * 1024 * 1024;

// Domain separators in F_(2^127 - 1) for Carter-Wegman universal polynomial hashing.
const DOMAIN_SUBSHARE_SINGLE: u128 = 0x5652_4E4D_0001;
const DOMAIN_SUBSHARE_BATCH: u128 = 0x5652_4E4D_0002;
#[cfg(test)]
const DOMAIN_TRIAL_DIGEST: u128 = 0x5652_4E4D_0004;
const DOMAIN_TRIAL_ENDORSEMENT: u128 = 0x5652_4E4D_0005;
const DOMAIN_EPOCH_BEACON: u128 = 0x5652_4E4D_0006;
const DOMAIN_BLOCK_STATE_ROOT: u128 = 0x5652_4E4D_0007;
const DOMAIN_CHECKPOINT_MAC: u128 = 0x5652_4E4D_0009;

// ============================================================================
// Errors
// ============================================================================

/// Error type for dynamic committee resharing, governance, and checkpoint pruning.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DynamicQuorumError {
    /// Threshold must satisfy `1 <= threshold <= committee_size`.
    InvalidThreshold {
        threshold: usize,
        committee_size: usize,
    },
    /// Committee size violates the BFT minimum (`N >= 4`).
    InvalidCommitteeSize {
        size: usize,
        min_required: usize,
    },
    /// Validator x-coordinate must be non-zero in `F_p`.
    InvalidValidatorCoordinate(ValidatorId),
    /// Duplicate validator x-coordinate detected.
    DuplicateValidatorCoordinate(ValidatorId),
    /// Fewer shares provided than required by threshold.
    InsufficientShares {
        provided: usize,
        required: usize,
    },
    /// Carter-Wegman MAC verification failed (tampered or forged envelope/message).
    MacVerificationFailed {
        context: &'static str,
    },
    /// Batch OTP pad count does not match account count.
    BatchLengthMismatch {
        expected: usize,
        actual: usize,
    },
    /// Committee shares failed degree-(t'-1) consistency verification.
    InconsistentShares {
        failing_checks: usize,
        suspected_validators: Vec<ValidatorId>,
    },
    /// Sub-share audit caught malicious old dealer(s) sending inconsistent sub-shares.
    CorruptedSubShares {
        malicious_dealers: Vec<ValidatorId>,
    },
    /// Candidate Proof-of-Pad trial failed validation rules.
    InvalidCandidateTrial(&'static str),
    /// Candidate already has an active/pending/admitted entry.
    DuplicateCandidate(ValidatorId),
    /// Referenced validator is not in the active committee.
    ValidatorNotActive(ValidatorId),
    /// Referenced validator has already been slashed/ejected.
    ValidatorAlreadySlashed(ValidatorId),
    /// Quorum endorsement threshold was not met.
    InsufficientEndorsements {
        provided: usize,
        required: usize,
    },
    /// Not enough surviving honest old validators to perform zero-reconstruction resharing.
    InsufficientQuorumForReshare {
        remaining: usize,
        required: usize,
    },
    /// Account missing an expected share from an old quorum validator.
    MissingQuorumShare {
        account_id: AccountId,
        validator_id: ValidatorId,
    },
    /// Invalid block height or configuration parameter.
    InvalidConfig(&'static str),
    /// Transfer attempted to spend more than available balance.
    InsufficientBalance {
        account: AccountId,
        available: u128,
        requested: u128,
    },
    /// Epoch checkpoint chain or state root verification failed.
    CheckpointVerificationFailed(&'static str),
    /// Per-epoch committee churn or takeover limit exceeded (`attempted > max_allowed`).
    ChurnLimitExceeded {
        attempted: usize,
        max_allowed: usize,
    },
    /// Non-canonical field element (`>= PRIME_P`) injected into a share, secret, or envelope.
    NonCanonicalFieldElement(u128),
    /// Committee 4D diversity policy violated (OS, CPU ISA, compiler lineage, ASN, or geo cell).
    DiversityPolicyViolation {
        dimension: &'static str,
        value: u32,
        count: usize,
        max_allowed: usize,
    },
}

impl fmt::Display for DynamicQuorumError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidThreshold {
                threshold,
                committee_size,
            } => write!(
                f,
                "invalid threshold {threshold} for committee size {committee_size}"
            ),
            Self::InvalidCommitteeSize { size, min_required } => {
                write!(f, "invalid committee size {size} (minimum {min_required})")
            }
            Self::InvalidValidatorCoordinate(id) => {
                write!(f, "invalid validator x-coordinate {id} (must be >= 1)")
            }
            Self::DuplicateValidatorCoordinate(id) => {
                write!(f, "duplicate validator x-coordinate {id}")
            }
            Self::InsufficientShares { provided, required } => {
                write!(f, "insufficient shares: provided {provided}, required {required}")
            }
            Self::MacVerificationFailed { context } => {
                write!(f, "Carter-Wegman MAC verification failed in {context}")
            }
            Self::BatchLengthMismatch { expected, actual } => {
                write!(f, "batch length mismatch: expected {expected}, got {actual}")
            }
            Self::InconsistentShares {
                failing_checks,
                suspected_validators,
            } => write!(
                f,
                "committee shares failed degree consistency ({failing_checks} failing checks, suspected: {suspected_validators:?})"
            ),
            Self::CorruptedSubShares { malicious_dealers } => {
                write!(f, "corrupted sub-shares detected from dealers {malicious_dealers:?}")
            }
            Self::InvalidCandidateTrial(reason) => {
                write!(f, "invalid Proof-of-Pad candidate trial: {reason}")
            }
            Self::DuplicateCandidate(id) => write!(f, "duplicate candidate validator {id}"),
            Self::ValidatorNotActive(id) => write!(f, "validator {id} is not active"),
            Self::ValidatorAlreadySlashed(id) => write!(f, "validator {id} is already slashed"),
            Self::InsufficientEndorsements { provided, required } => write!(
                f,
                "insufficient quorum endorsements: provided {provided}, required {required}"
            ),
            Self::InsufficientQuorumForReshare {
                remaining,
                required,
            } => write!(
                f,
                "insufficient remaining old validators for reshare: {remaining} < {required}"
            ),
            Self::MissingQuorumShare {
                account_id,
                validator_id,
            } => write!(
                f,
                "missing share for account {account_id} on validator {validator_id}"
            ),
            Self::InvalidConfig(msg) => write!(f, "invalid configuration: {msg}"),
            Self::InsufficientBalance {
                account,
                available,
                requested,
            } => write!(
                f,
                "insufficient balance on account {account}: available {available}, requested {requested}"
            ),
            Self::CheckpointVerificationFailed(msg) => {
                write!(f, "checkpoint verification failed: {msg}")
            }
            Self::ChurnLimitExceeded {
                attempted,
                max_allowed,
            } => write!(
                f,
                "per-epoch committee churn limit exceeded: attempted {attempted}, max allowed {max_allowed}"
            ),
            Self::NonCanonicalFieldElement(val) => {
                write!(f, "non-canonical field element {val} (>= PRIME_P)")
            }
            Self::DiversityPolicyViolation {
                dimension,
                value,
                count,
                max_allowed,
            } => write!(
                f,
                "4D diversity policy violated on {dimension}={value}: count {count} exceeds max allowed {max_allowed}"
            ),
        }
    }
}

impl Error for DynamicQuorumError {}

// ============================================================================
// Pure Information-Theoretic Primitives: Carter-Wegman Universal MAC & OTP
// ============================================================================

/// Evaluate a domain-separated universal polynomial hash over `F_(2^127 - 1)`.
///
/// Computes `r * ((((domain * r + len) * r + m_0) * r + ...) * r + m_{L-1}) mod p`.
/// Distinct `(domain, elems)` inputs collide with probability at most `(L + 2) / (2^127 - 1)`.
#[inline]
pub fn poly_universal_hash(r: u128, domain: u128, elems: &[u128]) -> u128 {
    let r = reduce(r);
    let mut acc = reduce(domain);
    acc = add_mod(mul_mod(acc, r), reduce(elems.len() as u128));
    for &e in elems {
        acc = add_mod(mul_mod(acc, r), reduce(e));
    }
    mul_mod(acc, r)
}

/// Evaluate a domain-separated universal polynomial hash over arbitrary byte slices.
///
/// Packs bytes into lossless 15-byte little-endian limbs (`< 2^120 < PRIME_P`) and binds the
/// exact byte length so no padding or length-extension collisions are possible.
pub fn poly_universal_hash_bytes(r: u128, domain: u128, bytes: &[u8]) -> u128 {
    let r = reduce(r);
    let mut acc = reduce(domain);
    acc = add_mod(mul_mod(acc, r), reduce(bytes.len() as u128));
    for chunk in bytes.chunks(15) {
        let mut limb_bytes = [0u8; 16];
        limb_bytes[..chunk.len()].copy_from_slice(chunk);
        let limb = u128::from_le_bytes(limb_bytes);
        acc = add_mod(mul_mod(acc, r), limb);
        zeroize_slice(&mut limb_bytes);
    }
    mul_mod(acc, r)
}

/// One-time Carter-Wegman MAC key `(r, s)` in `F_(2^127 - 1)^2`.
///
/// Non-`Copy` and non-`Clone` by design to enforce single-use OTP discipline.
/// Automatically zeroizes both secret elements with volatile writes on `Drop`.
pub struct CwMacKey {
    r: u128,
    s: u128,
}

impl CwMacKey {
    /// Generate a matching one-time `(sender_key, receiver_key)` pair from OS entropy.
    pub fn generate_pair() -> (Self, Self) {
        let r = random_nonzero_field_elem();
        let s = random_field_elem();
        (Self { r, s }, Self { r, s })
    }

    /// Authenticate a slice of field elements, consuming this one-time MAC key.
    pub fn mac_elems(self, domain: u128, elems: &[u128]) -> u128 {
        let h = poly_universal_hash(self.r, domain, elems);
        add_mod(h, self.s)
        // `self` drops here and volatile-zeroizes `r` and `s`.
    }

    /// Verify a Carter-Wegman MAC tag in constant time, consuming this one-time MAC key.
    pub fn verify_elems(
        self,
        domain: u128,
        elems: &[u128],
        tag: u128,
        context: &'static str,
    ) -> Result<(), DynamicQuorumError> {
        if tag >= PRIME_P {
            return Err(DynamicQuorumError::NonCanonicalFieldElement(tag));
        }
        let expected = add_mod(poly_universal_hash(self.r, domain, elems), self.s);
        let ok = ct_eq_16(&expected.to_le_bytes(), &tag.to_le_bytes());
        if ok {
            Ok(())
        } else {
            Err(DynamicQuorumError::MacVerificationFailed { context })
        }
    }

    /// Authenticate arbitrary bytes, consuming this one-time MAC key.
    pub fn mac_bytes(self, domain: u128, bytes: &[u8]) -> u128 {
        let h = poly_universal_hash_bytes(self.r, domain, bytes);
        add_mod(h, self.s)
    }

    /// Verify a Carter-Wegman MAC tag over bytes in constant time, consuming this one-time key.
    pub fn verify_bytes(
        self,
        domain: u128,
        bytes: &[u8],
        tag: u128,
        context: &'static str,
    ) -> Result<(), DynamicQuorumError> {
        if tag >= PRIME_P {
            return Err(DynamicQuorumError::NonCanonicalFieldElement(tag));
        }
        let expected = add_mod(poly_universal_hash_bytes(self.r, domain, bytes), self.s);
        let ok = ct_eq_16(&expected.to_le_bytes(), &tag.to_le_bytes());
        if ok {
            Ok(())
        } else {
            Err(DynamicQuorumError::MacVerificationFailed { context })
        }
    }

    /// Non-consuming verification helper reserved for internal checkpoint audit stores.
    fn verify_elems_ref(
        &self,
        domain: u128,
        elems: &[u128],
        tag: u128,
        context: &'static str,
    ) -> Result<(), DynamicQuorumError> {
        if tag >= PRIME_P {
            return Err(DynamicQuorumError::NonCanonicalFieldElement(tag));
        }
        let expected = add_mod(poly_universal_hash(self.r, domain, elems), self.s);
        let ok = ct_eq_16(&expected.to_le_bytes(), &tag.to_le_bytes());
        if ok {
            Ok(())
        } else {
            Err(DynamicQuorumError::MacVerificationFailed { context })
        }
    }
}

impl Drop for CwMacKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.s);
    }
}

impl fmt::Debug for CwMacKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CwMacKey")
            .field("r", &"[REDACTED]")
            .field("s", &"[REDACTED]")
            .finish()
    }
}

/// Pairwise one-time OTP mask + one-time Carter-Wegman MAC key for transmitting a single sub-share.
pub struct PairwiseOtpKey {
    pad: u128,
    mac_key: CwMacKey,
}

impl PairwiseOtpKey {
    /// Generate a matching `(sender, receiver)` one-time channel key pair from OS entropy.
    pub fn generate_pair() -> (Self, Self) {
        let pad = random_field_elem();
        let (mac_s, mac_r) = CwMacKey::generate_pair();
        (
            Self { pad, mac_key: mac_s },
            Self { pad, mac_key: mac_r },
        )
    }
}

impl Drop for PairwiseOtpKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.pad);
        // `self.mac_key` zeroizes itself on drop.
    }
}

impl fmt::Debug for PairwiseOtpKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PairwiseOtpKey")
            .field("pad", &"[REDACTED]")
            .field("mac_key", &self.mac_key)
            .finish()
    }
}

/// Pairwise one-time batch OTP pad vector + one-time Carter-Wegman MAC key for multi-account resharing.
pub struct BatchOtpKey {
    pads: Vec<u128>,
    mac_key: CwMacKey,
}

impl BatchOtpKey {
    /// Generate a matching `(sender, receiver)` one-time batch channel key pair for `count` accounts.
    pub fn generate_pair(count: usize) -> (Self, Self) {
        let mut pads_s = Vec::with_capacity(count);
        let mut pads_r = Vec::with_capacity(count);
        for _ in 0..count {
            let p = random_field_elem();
            pads_s.push(p);
            pads_r.push(p);
        }
        let (mac_s, mac_r) = CwMacKey::generate_pair();
        (
            Self {
                pads: pads_s,
                mac_key: mac_s,
            },
            Self {
                pads: pads_r,
                mac_key: mac_r,
            },
        )
    }

    /// Number of one-time field pads in this batch key.
    pub fn len(&self) -> usize {
        self.pads.len()
    }

    /// Returns true if the batch key contains zero pads.
    pub fn is_empty(&self) -> bool {
        self.pads.is_empty()
    }
}

impl Drop for BatchOtpKey {
    fn drop(&mut self) {
        for p in &mut self.pads {
            zeroize_u128(p);
        }
    }
}

impl fmt::Debug for BatchOtpKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BatchOtpKey")
            .field("pad_count", &self.pads.len())
            .field("pads", &"[REDACTED]")
            .field("mac_key", &self.mac_key)
            .finish()
    }
}

/// Public wire envelope carrying a single OTP-encrypted, Carter-Wegman authenticated sub-share.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OtpSubShareEnvelope {
    pub epoch: u64,
    pub account_id: AccountId,
    pub from_validator: ValidatorId,
    pub to_validator: ValidatorId,
    pub ciphertext: u128,
    pub cw_tag: u128,
}

/// Public wire envelope carrying a batch of OTP-encrypted, Carter-Wegman authenticated sub-shares.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OtpBatchSubShareEnvelope {
    pub epoch: u64,
    pub from_validator: ValidatorId,
    pub to_validator: ValidatorId,
    pub account_ids: Vec<AccountId>,
    pub ciphertexts: Vec<u128>,
    pub cw_tag: u128,
}

/// Secret sub-share plaintext that volatile-zeroizes on `Drop` and redacts `Debug`.
pub struct SubSharePlaintext {
    pub from_validator: ValidatorId,
    pub to_validator: ValidatorId,
    pub account_id: AccountId,
    value: u128,
}

impl SubSharePlaintext {
    /// Create a new wrapped sub-share plaintext.
    pub fn new(
        from_validator: ValidatorId,
        to_validator: ValidatorId,
        account_id: AccountId,
        value: u128,
    ) -> Self {
        Self {
            from_validator,
            to_validator,
            account_id,
            value: reduce(value),
        }
    }

    /// Read the field element value of this sub-share.
    #[inline]
    pub fn value(&self) -> u128 {
        self.value
    }
}

impl Drop for SubSharePlaintext {
    fn drop(&mut self) {
        zeroize_u128(&mut self.value);
    }
}

impl fmt::Debug for SubSharePlaintext {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SubSharePlaintext")
            .field("from_validator", &self.from_validator)
            .field("to_validator", &self.to_validator)
            .field("account_id", &self.account_id)
            .field("value", &"[REDACTED]")
            .finish()
    }
}

/// Encrypt and authenticate a single sub-share using Encrypt-then-MAC (OTP + Carter-Wegman MAC).
///
/// Consumes and zeroizes `key`.
pub fn encrypt_subshare(
    epoch: u64,
    account_id: AccountId,
    from_validator: ValidatorId,
    to_validator: ValidatorId,
    sub_share: u128,
    key: PairwiseOtpKey,
) -> OtpSubShareEnvelope {
    let ciphertext = add_mod(reduce(sub_share), key.pad);
    let mac_input = [
        epoch as u128,
        account_id as u128,
        from_validator as u128,
        to_validator as u128,
        ciphertext,
    ];
    let cw_tag = add_mod(
        poly_universal_hash(key.mac_key.r, DOMAIN_SUBSHARE_SINGLE, &mac_input),
        key.mac_key.s,
    );
    // `key` drops here, volatile-zeroizing `pad`, `r`, and `s`.
    OtpSubShareEnvelope {
        epoch,
        account_id,
        from_validator,
        to_validator,
        ciphertext,
        cw_tag,
    }
}

/// Authenticate and decrypt a single sub-share envelope, consuming and zeroizing `key`.
pub fn decrypt_subshare(
    envelope: &OtpSubShareEnvelope,
    key: PairwiseOtpKey,
) -> Result<SubSharePlaintext, DynamicQuorumError> {
    if envelope.ciphertext >= PRIME_P {
        return Err(DynamicQuorumError::NonCanonicalFieldElement(
            envelope.ciphertext,
        ));
    }
    let mac_input = [
        envelope.epoch as u128,
        envelope.account_id as u128,
        envelope.from_validator as u128,
        envelope.to_validator as u128,
        envelope.ciphertext,
    ];
    key.mac_key.verify_elems_ref(
        DOMAIN_SUBSHARE_SINGLE,
        &mac_input,
        envelope.cw_tag,
        "subshare_envelope",
    )?;
    let plaintext = sub_mod(envelope.ciphertext, key.pad);
    Ok(SubSharePlaintext::new(
        envelope.from_validator,
        envelope.to_validator,
        envelope.account_id,
        plaintext,
    ))
}

/// Encrypt and authenticate a batch of sub-shares (one independent OTP pad per account).
pub fn encrypt_subshare_batch(
    epoch: u64,
    from_validator: ValidatorId,
    to_validator: ValidatorId,
    account_ids: Vec<AccountId>,
    sub_shares: &[u128],
    key: BatchOtpKey,
) -> Result<OtpBatchSubShareEnvelope, DynamicQuorumError> {
    if account_ids.len() != sub_shares.len() {
        return Err(DynamicQuorumError::BatchLengthMismatch {
            expected: account_ids.len(),
            actual: sub_shares.len(),
        });
    }
    if key.pads.len() != sub_shares.len() {
        return Err(DynamicQuorumError::BatchLengthMismatch {
            expected: sub_shares.len(),
            actual: key.pads.len(),
        });
    }

    let mac_cap = sub_shares
        .len()
        .checked_mul(2)
        .and_then(|n| n.checked_add(3))
        .ok_or(DynamicQuorumError::InvalidConfig(
            "sub-share batch length overflow",
        ))?;

    let mut ciphertexts = Vec::with_capacity(sub_shares.len());
    let mut mac_elems = Vec::with_capacity(mac_cap);
    mac_elems.push(epoch as u128);
    mac_elems.push(from_validator as u128);
    mac_elems.push(to_validator as u128);

    for i in 0..sub_shares.len() {
        if sub_shares[i] >= PRIME_P {
            return Err(DynamicQuorumError::NonCanonicalFieldElement(sub_shares[i]));
        }
        let ct = add_mod(sub_shares[i], key.pads[i]);
        ciphertexts.push(ct);
        mac_elems.push(account_ids[i] as u128);
        mac_elems.push(ct);
    }

    let cw_tag = add_mod(
        poly_universal_hash(key.mac_key.r, DOMAIN_SUBSHARE_BATCH, &mac_elems),
        key.mac_key.s,
    );
    Ok(OtpBatchSubShareEnvelope {
        epoch,
        from_validator,
        to_validator,
        account_ids,
        ciphertexts,
        cw_tag,
    })
}

/// Authenticate and decrypt a batch sub-share envelope, consuming and zeroizing `key`.
pub fn decrypt_subshare_batch(
    envelope: &OtpBatchSubShareEnvelope,
    key: BatchOtpKey,
) -> Result<Vec<SubSharePlaintext>, DynamicQuorumError> {
    if envelope.account_ids.len() != envelope.ciphertexts.len() {
        return Err(DynamicQuorumError::BatchLengthMismatch {
            expected: envelope.account_ids.len(),
            actual: envelope.ciphertexts.len(),
        });
    }
    if key.pads.len() != envelope.ciphertexts.len() {
        return Err(DynamicQuorumError::BatchLengthMismatch {
            expected: envelope.ciphertexts.len(),
            actual: key.pads.len(),
        });
    }

    let mac_cap = envelope
        .ciphertexts
        .len()
        .checked_mul(2)
        .and_then(|n| n.checked_add(3))
        .ok_or(DynamicQuorumError::InvalidConfig(
            "batch envelope length overflow",
        ))?;

    let mut mac_elems = Vec::with_capacity(mac_cap);
    mac_elems.push(envelope.epoch as u128);
    mac_elems.push(envelope.from_validator as u128);
    mac_elems.push(envelope.to_validator as u128);
    for i in 0..envelope.ciphertexts.len() {
        if envelope.ciphertexts[i] >= PRIME_P {
            return Err(DynamicQuorumError::NonCanonicalFieldElement(
                envelope.ciphertexts[i],
            ));
        }
        mac_elems.push(envelope.account_ids[i] as u128);
        mac_elems.push(envelope.ciphertexts[i]);
    }

    key.mac_key.verify_elems_ref(
        DOMAIN_SUBSHARE_BATCH,
        &mac_elems,
        envelope.cw_tag,
        "batch_subshare_envelope",
    )?;

    let mut out = Vec::with_capacity(envelope.ciphertexts.len());
    for i in 0..envelope.ciphertexts.len() {
        let pt = sub_mod(envelope.ciphertexts[i], key.pads[i]);
        out.push(SubSharePlaintext::new(
            envelope.from_validator,
            envelope.to_validator,
            envelope.account_ids[i],
            pt,
        ));
    }
    Ok(out)
}

// ============================================================================
// Shamir Secret Sharing & Lagrange Interpolation over F_(2^127 - 1)
// ============================================================================

/// A Shamir secret share `(x, y)` in `F_(2^127 - 1)` with volatile zeroization and redacted `Debug`.
#[derive(Clone, PartialEq, Eq)]
pub struct Share {
    pub x: ValidatorId,
    y: u128,
}

impl Share {
    /// Construct a new validated share `(x, y)` with `x >= 1` and canonical `y < PRIME_P`.
    pub fn new(x: ValidatorId, y: u128) -> Result<Self, DynamicQuorumError> {
        if x == 0 {
            return Err(DynamicQuorumError::InvalidValidatorCoordinate(0));
        }
        if y >= PRIME_P {
            return Err(DynamicQuorumError::NonCanonicalFieldElement(y));
        }
        Ok(Self { x, y })
    }

    /// Access the share y-value in `F_(2^127 - 1)`.
    #[inline]
    pub fn y(&self) -> u128 {
        self.y
    }

    /// Return a copy with a modified y-value (useful for fault injection / testing).
    pub fn with_y(&self, new_y: u128) -> Self {
        Self {
            x: self.x,
            y: reduce(new_y),
        }
    }
}

impl Drop for Share {
    fn drop(&mut self) {
        zeroize_u128(&mut self.y);
    }
}

impl fmt::Debug for Share {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Share")
            .field("x", &self.x)
            .field("y", &"[REDACTED]")
            .finish()
    }
}

/// Secret random polynomial over `F_(2^127 - 1)` that volatile-zeroizes all coefficients on `Drop`.
struct SecretPolynomial {
    coeffs: Vec<u128>,
}

impl SecretPolynomial {
    /// Build a random polynomial of degree `<= threshold - 1` with constant term `secret`.
    fn random_with_constant(secret: u128, threshold: usize) -> Self {
        let mut coeffs = Vec::with_capacity(threshold);
        coeffs.push(reduce(secret));
        for _ in 1..threshold {
            coeffs.push(random_field_elem());
        }
        Self { coeffs }
    }

    /// Evaluate the polynomial at `x` via Horner's method.
    #[inline]
    fn eval(&self, x: ValidatorId) -> u128 {
        let x_elem = reduce(x as u128);
        let mut acc = 0u128;
        for &c in self.coeffs.iter().rev() {
            acc = add_mod(mul_mod(acc, x_elem), c);
        }
        acc
    }
}

impl Drop for SecretPolynomial {
    fn drop(&mut self) {
        for c in &mut self.coeffs {
            zeroize_u128(c);
        }
    }
}

impl fmt::Debug for SecretPolynomial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SecretPolynomial")
            .field("degree_bound", &self.coeffs.len().saturating_sub(1))
            .field("coeffs", &"[REDACTED]")
            .finish()
    }
}

/// Validate that all validator x-coordinates are non-zero and pairwise distinct.
pub fn validate_coordinates(xs: &[ValidatorId]) -> Result<(), DynamicQuorumError> {
    let mut seen = BTreeSet::new();
    for &x in xs {
        if x == 0 {
            return Err(DynamicQuorumError::InvalidValidatorCoordinate(0));
        }
        if !seen.insert(x) {
            return Err(DynamicQuorumError::DuplicateValidatorCoordinate(x));
        }
    }
    Ok(())
}

/// Split `secret` into Shamir shares for `xs` with reconstruction threshold `threshold`.
pub fn split_secret(
    secret: u128,
    threshold: usize,
    xs: &[ValidatorId],
) -> Result<Vec<Share>, DynamicQuorumError> {
    if secret >= PRIME_P {
        return Err(DynamicQuorumError::NonCanonicalFieldElement(secret));
    }
    if threshold == 0 || threshold > xs.len() {
        return Err(DynamicQuorumError::InvalidThreshold {
            threshold,
            committee_size: xs.len(),
        });
    }
    validate_coordinates(xs)?;

    let poly = SecretPolynomial::random_with_constant(secret, threshold);
    let mut shares = Vec::with_capacity(xs.len());
    for &x in xs {
        shares.push(Share::new(x, poly.eval(x))?);
    }
    // `poly` drops here and volatile-zeroizes all random coefficients.
    Ok(shares)
}

/// Compute Lagrange interpolation coefficients `lambda_i` evaluated at `x = 0` for coordinates `xs`.
///
/// For each `i`: `lambda_i = prod_{k != i} (x_k / (x_k - x_i)) mod p`.
pub fn lagrange_coeffs_at_zero(xs: &[ValidatorId]) -> Result<Vec<u128>, DynamicQuorumError> {
    if xs.is_empty() {
        return Err(DynamicQuorumError::InsufficientShares {
            provided: 0,
            required: 1,
        });
    }
    validate_coordinates(xs)?;

    let mut lambdas = Vec::with_capacity(xs.len());
    for i in 0..xs.len() {
        let xi = xs[i] as u128;
        let mut num = 1u128;
        let mut den = 1u128;
        for (k, &xk_u64) in xs.iter().enumerate() {
            if k == i {
                continue;
            }
            let xk = xk_u64 as u128;
            num = mul_mod(num, xk);
            den = mul_mod(den, sub_mod(xk, xi));
        }
        let inv_den = try_inv_mod(den).ok_or(DynamicQuorumError::DuplicateValidatorCoordinate(xs[i]))?;
        lambdas.push(mul_mod(num, inv_den));
    }
    Ok(lambdas)
}

/// Evaluate the unique polynomial passing through `points` at `target_x` (where `target_x` may be 0 or non-zero).
fn lagrange_eval_at(points: &[Share], target_x: u128) -> Result<u128, DynamicQuorumError> {
    if points.is_empty() {
        return Err(DynamicQuorumError::InsufficientShares {
            provided: 0,
            required: 1,
        });
    }
    if target_x >= PRIME_P {
        return Err(DynamicQuorumError::NonCanonicalFieldElement(target_x));
    }
    for p in points {
        if p.y >= PRIME_P {
            return Err(DynamicQuorumError::NonCanonicalFieldElement(p.y));
        }
    }
    let xs: Vec<ValidatorId> = points.iter().map(|s| s.x).collect();
    validate_coordinates(&xs)?;

    let target = target_x;
    let mut acc = 0u128;
    for i in 0..points.len() {
        let xi = points[i].x as u128;
        let mut num = 1u128;
        let mut den = 1u128;
        for (k, p) in points.iter().enumerate() {
            if k == i {
                continue;
            }
            let xk = p.x as u128;
            num = mul_mod(num, sub_mod(target, xk));
            den = mul_mod(den, sub_mod(xi, xk));
        }
        let inv_den = try_inv_mod(den).ok_or(DynamicQuorumError::DuplicateValidatorCoordinate(points[i].x))?;
        let li = mul_mod(num, inv_den);
        acc = add_mod(acc, mul_mod(li, points[i].y));
    }
    Ok(acc)
}

/// Reconstruct a secret at `x = 0` from the first `threshold` shares.
pub fn reconstruct_secret(shares: &[Share], threshold: usize) -> Result<u128, DynamicQuorumError> {
    if threshold == 0 {
        return Err(DynamicQuorumError::InvalidThreshold {
            threshold: 0,
            committee_size: shares.len(),
        });
    }
    if shares.len() < threshold {
        return Err(DynamicQuorumError::InsufficientShares {
            provided: shares.len(),
            required: threshold,
        });
    }
    lagrange_eval_at(&shares[..threshold], 0)
}

/// Interpolate all provided shares at `x = 0` (useful for testing under-threshold reconstruction).
pub fn interpolate_at_zero(shares: &[Share]) -> Result<u128, DynamicQuorumError> {
    lagrange_eval_at(shares, 0)
}

// ============================================================================
// 1. Zero-Reconstruction Share Redistribution & Consistency Verification
// ============================================================================

/// Result of degree-(t'-1) consistency verification on committee shares.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShareConsistencyReport {
    /// True iff every share lies on a single polynomial of degree `<= threshold - 1`.
    pub is_consistent: bool,
    /// Number of non-zero parity check points evaluated (`N' - t'`).
    pub checked_points: usize,
    /// Number of parity check equations that failed against the base subset.
    pub failing_checks: usize,
    /// Unambiguously identified corrupted validator IDs (possible when `N' - t' >= 2` and 1+ outliers).
    pub suspected_validators: Vec<ValidatorId>,
}

/// Result of auditing per-dealer sub-shares across the new committee.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubShareAuditReport {
    /// True iff every old dealer's sub-share row lies on a degree-`(new_threshold - 1)` polynomial.
    pub all_dealers_honest: bool,
    /// Old dealers whose sub-share row failed degree consistency.
    pub malicious_dealers: Vec<ValidatorId>,
    /// Per-dealer localized target corruption (when `N' - t' >= 2`).
    pub corrupted_targets_by_dealer: BTreeMap<ValidatorId, Vec<ValidatorId>>,
}

/// Output of single-account zero-reconstruction share redistribution.
#[derive(Debug)]
pub struct RedistributionResult {
    pub epoch: u64,
    pub account_id: AccountId,
    pub new_threshold: usize,
    pub new_shares: Vec<Share>,
    pub envelopes_processed: usize,
    pub otp_bytes_consumed: usize,
    pub consistency: ShareConsistencyReport,
}

/// Output of batch zero-reconstruction share redistribution across an entire account ledger.
#[derive(Debug)]
pub struct BatchRedistributionResult {
    pub epoch: u64,
    pub old_quorum: Vec<ValidatorId>,
    pub new_committee: Vec<ValidatorId>,
    pub new_threshold: usize,
    pub redistributed_accounts: BTreeMap<AccountId, Vec<Share>>,
    pub envelopes_processed: usize,
    pub otp_bytes_consumed: usize,
    pub verified_accounts: usize,
}

/// Helper: generate all combinations of size `k` from `0..n` up to `max_combos`.
#[cfg(test)]
fn generate_combinations(n: usize, k: usize, max_combos: usize) -> Vec<Vec<usize>> {
    let mut results = Vec::new();
    let mut current = Vec::with_capacity(k);

    fn dfs(
        start: usize,
        n: usize,
        k: usize,
        max_combos: usize,
        current: &mut Vec<usize>,
        results: &mut Vec<Vec<usize>>,
    ) {
        if results.len() >= max_combos {
            return;
        }
        if current.len() == k {
            results.push(current.clone());
            return;
        }
        let needed = k - current.len();
        if start + needed > n {
            return;
        }
        for i in start..=(n - needed) {
            current.push(i);
            dfs(i + 1, n, k, max_combos, current, results);
            current.pop();
            if results.len() >= max_combos {
                return;
            }
        }
    }

    dfs(0, n, k, max_combos, &mut current, &mut results);
    results
}

/// Verify that `shares` all lie on a single polynomial of degree `<= threshold - 1`
/// **WITHOUT EVER EVALUATING `F(0)` OR RECONSTRUCTING THE SECRET**.
///
/// Evaluates Lagrange parity checks at the remaining non-zero validator coordinates `x_k` (`k >= threshold`).
/// When `shares.len() >= threshold + 2`, unambiguously localizes outlier corrupted validator(s).
pub fn verify_committee_shares(
    shares: &[Share],
    threshold: usize,
) -> Result<ShareConsistencyReport, DynamicQuorumError> {
    if threshold == 0 || threshold > shares.len() {
        return Err(DynamicQuorumError::InvalidThreshold {
            threshold,
            committee_size: shares.len(),
        });
    }
    let xs: Vec<ValidatorId> = shares.iter().map(|s| s.x).collect();
    validate_coordinates(&xs)?;

    let checked_points = shares.len() - threshold;
    if checked_points == 0 {
        return Ok(ShareConsistencyReport {
            is_consistent: true,
            checked_points: 0,
            failing_checks: 0,
            suspected_validators: Vec::new(),
        });
    }

    // Fast path: interpolate the first `threshold` shares at each remaining non-zero x_k.
    let base = &shares[..threshold];
    let mut failing_checks = 0usize;
    for share in &shares[threshold..] {
        let predicted = lagrange_eval_at(base, share.x as u128)?;
        if predicted != share.y {
            failing_checks += 1;
        }
    }

    if failing_checks == 0 {
        return Ok(ShareConsistencyReport {
            is_consistent: true,
            checked_points,
            failing_checks: 0,
            suspected_validators: Vec::new(),
        });
    }

    // Fault localization when redundancy `N' - t' >= 2`:
    // H-18: Polynomial-time O(N^3) Berlekamp-Welch decoding over F_(2^127 - 1) guarantees
    // exact unique error localization for ALL `e <= floor((N' - t') / 2)` at ANY committee size
    // N (including N >= 18 where capped combinatorial subset search starved index 0).
    let mut suspected_validators = Vec::new();
    if checked_points >= 2 {
        let n = shares.len();
        let max_e = checked_points / 2;
        let unique_inlier_floor = (n + threshold - 1) / 2;
        let mut points: Vec<(u64, u128)> = shares.iter().map(|s| (s.x, s.y)).collect();
        if let Some(mut p_poly) =
            crate::vault_recovery::berlekamp_welch_decode(&points, threshold, max_e)
        {
            let mut outliers = Vec::new();
            for s in shares {
                let x_f = s.x as u128;
                let mut eval = 0u128;
                for &coeff in p_poly.iter().rev() {
                    eval = add_mod(mul_mod(eval, x_f), coeff);
                }
                if eval != s.y {
                    outliers.push(s.x);
                }
            }
            for c in &mut p_poly {
                crate::field::zeroize_u128(c);
            }
            let inliers = n.saturating_sub(outliers.len());
            if inliers > unique_inlier_floor && inliers > threshold {
                outliers.sort_unstable();
                suspected_validators = outliers;
            }
        }
        for (_, y) in &mut points {
            crate::field::zeroize_u128(y);
        }
    }

    Ok(ShareConsistencyReport {
        is_consistent: false,
        checked_points,
        failing_checks,
        suspected_validators,
    })
}

/// Audit a matrix of decrypted sub-shares `(old_dealer_id, new_validator_id) -> sub_share`
/// to identify any Byzantine old validator that dealt an inconsistent (non-degree-`t'-1`) row.
pub fn verify_subshare_matrix(
    old_quorum: &[ValidatorId],
    new_committee: &[ValidatorId],
    new_threshold: usize,
    subshares: &BTreeMap<(ValidatorId, ValidatorId), u128>,
) -> Result<SubShareAuditReport, DynamicQuorumError> {
    validate_coordinates(old_quorum)?;
    validate_coordinates(new_committee)?;
    if new_threshold == 0 || new_threshold > new_committee.len() {
        return Err(DynamicQuorumError::InvalidThreshold {
            threshold: new_threshold,
            committee_size: new_committee.len(),
        });
    }

    let mut malicious_dealers = Vec::new();
    let mut corrupted_targets_by_dealer = BTreeMap::new();

    for &dealer in old_quorum {
        let mut row_shares = Vec::with_capacity(new_committee.len());
        for &target in new_committee {
            let &val = subshares.get(&(dealer, target)).ok_or(
                DynamicQuorumError::InsufficientShares {
                    provided: row_shares.len(),
                    required: new_committee.len(),
                },
            )?;
            row_shares.push(Share::new(target, val)?);
        }
        let report = verify_committee_shares(&row_shares, new_threshold)?;
        if !report.is_consistent {
            malicious_dealers.push(dealer);
            if !report.suspected_validators.is_empty() {
                corrupted_targets_by_dealer.insert(dealer, report.suspected_validators);
            }
        }
    }

    Ok(SubShareAuditReport {
        all_dealers_honest: malicious_dealers.is_empty(),
        malicious_dealers,
        corrupted_targets_by_dealer,
    })
}

/// Step 1 of zero-reconstruction resharing: an old quorum validator splits its single share `y_i`
/// into a fresh random degree-`(new_threshold - 1)` polynomial `g_i(x)` with `g_i(0) = y_i`,
/// and encrypts each `g_i(x'_j)` under a fresh pairwise OTP + Carter-Wegman MAC envelope.
///
/// Returns `(envelopes_for_new_validators, matching_receiver_keys)` where each key is strictly one-time.
pub fn dealer_prepare_subshare_envelopes(
    epoch: u64,
    account_id: AccountId,
    old_share: &Share,
    new_committee: &[ValidatorId],
    new_threshold: usize,
) -> Result<(Vec<OtpSubShareEnvelope>, Vec<PairwiseOtpKey>), DynamicQuorumError> {
    if new_threshold == 0 || new_threshold > new_committee.len() {
        return Err(DynamicQuorumError::InvalidThreshold {
            threshold: new_threshold,
            committee_size: new_committee.len(),
        });
    }
    validate_coordinates(new_committee)?;

    let poly = SecretPolynomial::random_with_constant(old_share.y(), new_threshold);
    let mut envelopes = Vec::with_capacity(new_committee.len());
    let mut receiver_keys = Vec::with_capacity(new_committee.len());

    for &new_id in new_committee {
        let sub_val = poly.eval(new_id);
        let (sender_key, receiver_key) = PairwiseOtpKey::generate_pair();
        let env = encrypt_subshare(
            epoch,
            account_id,
            old_share.x,
            new_id,
            sub_val,
            sender_key,
        );
        envelopes.push(env);
        receiver_keys.push(receiver_key);
    }
    // `poly` drops here and volatile-zeroizes all random coefficients.
    Ok((envelopes, receiver_keys))
}

/// Step 2 of zero-reconstruction resharing: a new validator `j` verifies & decrypts the `t` incoming
/// OTP+CW-MAC sub-share envelopes and combines them with old-quorum Lagrange weights `lambda_i`:
///
/// `y'_j = sum_{i in Q} lambda_i * g_i(x'_j) mod (2^127 - 1)`.
pub fn combine_incoming_subshares(
    new_validator: ValidatorId,
    old_quorum_xs: &[ValidatorId],
    old_lambdas: &[u128],
    incoming: Vec<(OtpSubShareEnvelope, PairwiseOtpKey)>,
) -> Result<Share, DynamicQuorumError> {
    if new_validator == 0 {
        return Err(DynamicQuorumError::InvalidValidatorCoordinate(0));
    }
    if incoming.len() != old_quorum_xs.len() || old_lambdas.len() != old_quorum_xs.len() {
        return Err(DynamicQuorumError::InsufficientShares {
            provided: incoming.len(),
            required: old_quorum_xs.len(),
        });
    }

    let mut combined = 0u128;
    for (idx, (env, key)) in incoming.into_iter().enumerate() {
        if env.from_validator != old_quorum_xs[idx] || env.to_validator != new_validator {
            return Err(DynamicQuorumError::MacVerificationFailed {
                context: "subshare_routing_mismatch",
            });
        }
        let sub = decrypt_subshare(&env, key)?;
        combined = add_mod(combined, mul_mod(old_lambdas[idx], sub.value()));
        // `sub` drops immediately and volatile-zeroizes the decrypted sub-share.
    }
    Share::new(new_validator, combined)
}

/// Full zero-reconstruction information-theoretic share redistribution `(t, N) -> (t', N')`
/// for a single secret-shared account balance.
///
/// - `old_quorum_shares`: exactly `t` shares from an honest old quorum `Q` (size `t`).
/// - `new_committee`: `N'` distinct non-zero validator x-coordinates.
/// - `new_threshold`: target reconstruction threshold `t'` (`1 <= t' <= N'`).
///
/// Neither any old validator, nor any new validator, nor any `< t` old or `< t'` new coalition
/// ever reconstructs or learns a single bit of the secret balance `S`.
pub fn redistribute_shares(
    epoch: u64,
    account_id: AccountId,
    old_quorum_shares: &[Share],
    new_committee: &[ValidatorId],
    new_threshold: usize,
) -> Result<RedistributionResult, DynamicQuorumError> {
    if old_quorum_shares.is_empty() {
        return Err(DynamicQuorumError::InsufficientShares {
            provided: 0,
            required: 1,
        });
    }
    if new_threshold == 0 || new_threshold > new_committee.len() {
        return Err(DynamicQuorumError::InvalidThreshold {
            threshold: new_threshold,
            committee_size: new_committee.len(),
        });
    }
    let old_xs: Vec<ValidatorId> = old_quorum_shares.iter().map(|s| s.x).collect();
    validate_coordinates(&old_xs)?;
    validate_coordinates(new_committee)?;

    let old_lambdas = lagrange_coeffs_at_zero(&old_xs)?;

    // Round 1: Each old validator independently deals its own degree-(t'-1) sub-shares over OTP+CW-MAC.
    let mut per_new_inbox: Vec<Vec<(OtpSubShareEnvelope, PairwiseOtpKey)>> = (0..new_committee.len())
        .map(|_| Vec::with_capacity(old_quorum_shares.len()))
        .collect();

    for old_share in old_quorum_shares {
        let (envelopes, keys) = dealer_prepare_subshare_envelopes(
            epoch,
            account_id,
            old_share,
            new_committee,
            new_threshold,
        )?;
        for (j, (env, key)) in envelopes.into_iter().zip(keys.into_iter()).enumerate() {
            per_new_inbox[j].push((env, key));
        }
    }

    // Round 2: Each new validator verifies MACs, decrypts sub-shares, and combines with lambda_i.
    let mut new_shares = Vec::with_capacity(new_committee.len());
    for (j, inbox) in per_new_inbox.into_iter().enumerate() {
        let share = combine_incoming_subshares(new_committee[j], &old_xs, &old_lambdas, inbox)?;
        new_shares.push(share);
    }

    // Degree-(t'-1) consistency verification without evaluating F'(0).
    let consistency = verify_committee_shares(&new_shares, new_threshold)?;
    if !consistency.is_consistent {
        return Err(DynamicQuorumError::InconsistentShares {
            failing_checks: consistency.failing_checks,
            suspected_validators: consistency.suspected_validators,
        });
    }

    let envelopes_processed = old_quorum_shares.len().saturating_mul(new_committee.len());
    // Each single envelope consumes 1 OTP pad (16 B) + 2 CW-MAC key elements (32 B) = 48 B.
    let otp_bytes_consumed = envelopes_processed.saturating_mul(48);

    Ok(RedistributionResult {
        epoch,
        account_id,
        new_threshold,
        new_shares,
        envelopes_processed,
        otp_bytes_consumed,
        consistency,
    })
}

/// Batch zero-reconstruction redistribution across hundreds or thousands of secret-shared accounts
/// simultaneously, amortizing Lagrange weight computation and Carter-Wegman MAC tags while still
/// using an independent fresh one-time pad per `(old_validator, new_validator, account)` tuple.
pub fn redistribute_ledger_accounts(
    epoch: u64,
    old_ledger: &BTreeMap<AccountId, Vec<Share>>,
    old_quorum: &[ValidatorId],
    new_committee: &[ValidatorId],
    new_threshold: usize,
) -> Result<BatchRedistributionResult, DynamicQuorumError> {
    if old_quorum.is_empty() {
        return Err(DynamicQuorumError::InsufficientShares {
            provided: 0,
            required: 1,
        });
    }
    if new_threshold == 0 || new_threshold > new_committee.len() {
        return Err(DynamicQuorumError::InvalidThreshold {
            threshold: new_threshold,
            committee_size: new_committee.len(),
        });
    }
    validate_coordinates(old_quorum)?;
    validate_coordinates(new_committee)?;

    let old_lambdas = lagrange_coeffs_at_zero(old_quorum)?;
    let account_ids: Vec<AccountId> = old_ledger.keys().copied().collect();
    let num_accounts = account_ids.len();

    // Extract each old quorum validator's local vector of account shares (no validator sees another's).
    let mut old_validator_shares: Vec<Vec<u128>> = vec![Vec::with_capacity(num_accounts); old_quorum.len()];
    for &acct in &account_ids {
        let shares = &old_ledger[&acct];
        let acct_xs: Vec<ValidatorId> = shares.iter().map(|s| s.x).collect();
        validate_coordinates(&acct_xs)?;
        // H-10 & H-26: Verify degree-(old_t - 1) consistency BEFORE resharing from `old_quorum`,
        // while allowing proven non-quorum Byzantine outliers (outside `old_quorum`) to be
        // filtered out so a single ejected Byzantine share never deadlocks resharing!
        let pre_report = verify_committee_shares(shares, old_quorum.len())?;
        if !pre_report.is_consistent {
            let quorum_set: BTreeSet<ValidatorId> = old_quorum.iter().copied().collect();
            let outliers_outside_quorum = !pre_report.suspected_validators.is_empty()
                && pre_report
                    .suspected_validators
                    .iter()
                    .all(|v| !quorum_set.contains(v));
            if !outliers_outside_quorum {
                return Err(DynamicQuorumError::InconsistentShares {
                    failing_checks: pre_report.failing_checks,
                    suspected_validators: pre_report.suspected_validators,
                });
            }
            let outlier_set: BTreeSet<ValidatorId> =
                pre_report.suspected_validators.iter().copied().collect();
            let filtered: Vec<Share> = shares
                .iter()
                .filter(|s| !outlier_set.contains(&s.x))
                .cloned()
                .collect();
            let filtered_report = verify_committee_shares(&filtered, old_quorum.len())?;
            if !filtered_report.is_consistent {
                return Err(DynamicQuorumError::InconsistentShares {
                    failing_checks: filtered_report.failing_checks,
                    suspected_validators: filtered_report.suspected_validators,
                });
            }
        }
        for (i, &vid) in old_quorum.iter().enumerate() {
            let found = shares
                .iter()
                .find(|s| s.x == vid)
                .ok_or(DynamicQuorumError::MissingQuorumShare {
                    account_id: acct,
                    validator_id: vid,
                })?;
            if found.y() >= PRIME_P {
                return Err(DynamicQuorumError::NonCanonicalFieldElement(found.y()));
            }
            old_validator_shares[i].push(found.y());
        }
    }

    // Round 1: Each old quorum validator generates fresh random polynomials for every account and
    // sends one authenticated batch OTP envelope to each new committee validator.
    let mut per_new_batch_inbox: Vec<Vec<(OtpBatchSubShareEnvelope, BatchOtpKey)>> =
        (0..new_committee.len())
            .map(|_| Vec::with_capacity(old_quorum.len()))
            .collect();

    for (i, &old_vid) in old_quorum.iter().enumerate() {
        let mut sub_matrix_for_dealer: Vec<Vec<u128>> =
            vec![Vec::with_capacity(num_accounts); new_committee.len()];
        for &y_i in &old_validator_shares[i] {
            let poly = SecretPolynomial::random_with_constant(y_i, new_threshold);
            for (j, &new_vid) in new_committee.iter().enumerate() {
                sub_matrix_for_dealer[j].push(poly.eval(new_vid));
            }
            // `poly` drops and volatile-zeroizes coefficients.
        }
        // Zeroize temporary local copy of old validator shares.
        for v in &mut old_validator_shares[i] {
            zeroize_u128(v);
        }

        for (j, &new_vid) in new_committee.iter().enumerate() {
            let (sender_key, receiver_key) = BatchOtpKey::generate_pair(num_accounts);
            let env = encrypt_subshare_batch(
                epoch,
                old_vid,
                new_vid,
                account_ids.clone(),
                &sub_matrix_for_dealer[j],
                sender_key,
            )?;
            for v in &mut sub_matrix_for_dealer[j] {
                zeroize_u128(v);
            }
            per_new_batch_inbox[j].push((env, receiver_key));
        }
    }

    // Round 2: Each new validator authenticates & decrypts incoming batch envelopes and combines.
    let mut new_shares_by_account: Vec<Vec<Share>> =
        (0..num_accounts).map(|_| Vec::with_capacity(new_committee.len())).collect();

    for (j, inbox) in per_new_batch_inbox.into_iter().enumerate() {
        let new_vid = new_committee[j];
        let mut accumulators = vec![0u128; num_accounts];

        for (i, (env, key)) in inbox.into_iter().enumerate() {
            if env.from_validator != old_quorum[i] || env.to_validator != new_vid {
                return Err(DynamicQuorumError::MacVerificationFailed {
                    context: "batch_subshare_routing_mismatch",
                });
            }
            let decrypted = decrypt_subshare_batch(&env, key)?;
            let lam = old_lambdas[i];
            for (a_idx, sub) in decrypted.iter().enumerate() {
                accumulators[a_idx] = add_mod(accumulators[a_idx], mul_mod(lam, sub.value()));
            }
            // `decrypted` drops here and volatile-zeroizes all sub-shares.
        }

        for a_idx in 0..num_accounts {
            new_shares_by_account[a_idx].push(Share::new(new_vid, accumulators[a_idx])?);
            zeroize_u128(&mut accumulators[a_idx]);
        }
    }

    // Verify degree-(t'-1) consistency on every redistributed account without reconstructing secrets.
    let mut redistributed_accounts = BTreeMap::new();
    for (a_idx, acct_id) in account_ids.into_iter().enumerate() {
        let shares = std::mem::take(&mut new_shares_by_account[a_idx]);
        let report = verify_committee_shares(&shares, new_threshold)?;
        if !report.is_consistent {
            return Err(DynamicQuorumError::InconsistentShares {
                failing_checks: report.failing_checks,
                suspected_validators: report.suspected_validators,
            });
        }
        redistributed_accounts.insert(acct_id, shares);
    }

    let envelopes_processed = old_quorum.len().saturating_mul(new_committee.len());
    // Each batch envelope uses `num_accounts * 16 B` OTP pads + `32 B` CW-MAC key.
    let otp_bytes_consumed =
        envelopes_processed.saturating_mul(num_accounts.saturating_mul(16).saturating_add(32));

    Ok(BatchRedistributionResult {
        epoch,
        old_quorum: old_quorum.to_vec(),
        new_committee: new_committee.to_vec(),
        new_threshold,
        verified_accounts: redistributed_accounts.len(),
        redistributed_accounts,
        envelopes_processed,
        otp_bytes_consumed,
    })
}

// ============================================================================
// 2. Zero-Admin Permissionless Committee Governance (`DynamicCommitteeManager`)
// ============================================================================

/// BFT-safe threshold parameters derived automatically from committee size `N`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BftParams {
    /// Total committee size `N`.
    pub committee_size: usize,
    /// Maximum tolerated Byzantine faults `f = (N - 1) / 3`.
    pub max_faults: usize,
    /// BFT voting quorum threshold `t_bft = ((N + f) / 2) + 1 >= 2f + 1`.
    pub threshold: usize,
}

impl BftParams {
    /// BGW Shamir secret-sharing threshold `t_shamir = f + 1` (polynomial degree `d = f`, H-26).
    ///
    /// Preserves 0-bit information-theoretic privacy against `<= f` Byzantine faults while leaving
    /// `N - t_shamir >= 2f` parity points on `N >= 3f + 1` so Reed-Solomon / Berlekamp-Welch
    /// error localization uniquely identifies ALL `<= f` Byzantine share corruptions!
    #[inline]
    pub const fn shamir_threshold(&self) -> usize {
        self.max_faults + 1
    }
}

/// Automatically compute BFT-safe `(t, N)` parameters for any `N >= 4` by delegating strictly
/// to Ring 0 `vernam_primitives::bft_sm::compute_bft_params`:
/// - `f = (N - 1) / 3` (maximum Byzantine faults tolerated, guaranteeing `N >= 3f + 1`),
/// - `t = ((N + f) / 2) + 1` (minimum strict BFT + Shamir quorum guaranteeing `t >= 2f + 1`,
///   `t > N / 2`, `2t - N >= f + 1` honest quorum intersection, and `t <= N - f` liveness).
///
/// Examples:
/// - `N = 4` -> `f = 1, t = 3`
/// - `N = 6` -> `f = 1, t = 4`
/// - `N = 7` -> `f = 2, t = 5`
/// - `N = 10` -> `f = 3, t = 7`
pub fn compute_bft_params(committee_size: usize) -> Result<BftParams, DynamicQuorumError> {
    let p = vernam_primitives::bft_sm::compute_bft_params(committee_size).map_err(|_| {
        DynamicQuorumError::InvalidCommitteeSize {
            size: committee_size,
            min_required: MIN_BFT_COMMITTEE_SIZE,
        }
    })?;
    Ok(BftParams {
        committee_size: p.committee_size,
        max_faults: p.max_faults,
        threshold: p.threshold,
    })
}

/// Verify honest quorum intersection (`q1 + q2 >= N + f + 1`) by delegating strictly to
/// Ring 0 `vernam_primitives::bft_sm::quorums_intersect_honestly`.
#[inline]
pub const fn quorums_intersect_honestly(bft: BftParams, q1: usize, q2: usize) -> bool {
    let prim = vernam_primitives::bft_sm::BftParams {
        committee_size: bft.committee_size,
        max_faults: bft.max_faults,
        threshold: bft.threshold,
    };
    vernam_primitives::bft_sm::quorums_intersect_honestly(prim, q1, q2)
}

/// Strict per-epoch validator churn limit (`f_old.max(1)`) for committee replacements/ejections.
#[inline]
pub const fn max_churn_per_epoch(bft: BftParams) -> usize {
    if bft.max_faults >= 1 {
        bft.max_faults
    } else {
        1
    }
}

// ============================================================================
// 2b. 4D Diversity Matrix, Slow Churn, Probation & Demand-Scaled Core Bond
// ============================================================================

/// Reference OS kernel family tags for [`QuorumDiversityProfile::os_family`].
pub const OS_FAMILY_LINUX: u8 = 1;
pub const OS_FAMILY_FREEBSD: u8 = 2;
pub const OS_FAMILY_OPENBSD: u8 = 3;
pub const OS_FAMILY_MACOS: u8 = 4;

/// Reference CPU ISA tags for [`QuorumDiversityProfile::cpu_isa`].
pub const CPU_ISA_X86_64: u8 = 1;
pub const CPU_ISA_AARCH64: u8 = 2;
pub const CPU_ISA_RISCV64: u8 = 3;
pub const CPU_ISA_POWERPC64: u8 = 4;

/// Reference compiler lineage tags for [`QuorumDiversityProfile::compiler_lineage`].
pub const COMPILER_RUSTC_LLVM: u8 = 1;
pub const COMPILER_RUSTC_CRANELIFT: u8 = 2;
pub const COMPILER_GCCRS: u8 = 3;
pub const COMPILER_MRUSTC: u8 = 4;

/// Default target share of circulating supply bonded across Core seats (`2,000 bps = 20%`).
pub const DEFAULT_TARGET_BONDED_BPS: u16 = 2_000;

/// Basis-point denominator (`10,000 bps = 100%`).
pub const CORE_BOND_BPS_DENOMINATOR: u16 = 10_000;

/// Default minimum flat bond floor per Core seat (`10,000 VRNM` in `vern`, `1 VRNM = 10^8 vern`).
pub const DEFAULT_MIN_CORE_BOND: u64 = 10_000 * 100_000_000;

/// Default Outer Pool probation duration required before Core seat eligibility (`30` epochs).
pub const DEFAULT_OUTER_POOL_PROBATION_EPOCHS: u64 = 30;

/// Default Core unbonding lockup duration after exiting the Core committee (`60` epochs).
pub const DEFAULT_UNBONDING_EPOCHS: u64 = 60;

/// Default sliding window duration for slow-churn Core seat rotations (`30` epochs).
pub const DEFAULT_CORE_ROTATION_WINDOW_EPOCHS: u64 = 30;

/// 4D hardware/software/network/geographic diversity profile of a committee validator.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct QuorumDiversityProfile {
    pub os_family: u8,
    pub cpu_isa: u8,
    pub compiler_lineage: u8,
    pub asn: u32,
    pub geo_cell_id: u16,
}

/// 4D diversity enforcement policy for a Core BFT committee.
///
/// Defaults strictly enforce that:
/// - NO single OS kernel family exceeds `f` seats (`<= bft_params.max_faults < t`),
/// - NO single CPU ISA exceeds `f` seats (`<= bft_params.max_faults < t`),
/// - NO single compiler lineage exceeds `f` seats (`<= bft_params.max_faults < t`),
/// - At most `1` validator per Autonomous System Number (`ASN`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QuorumDiversityPolicy {
    /// Maximum seats per OS kernel family (`None` => `bft_params.max_faults`).
    pub max_per_os_family: Option<usize>,
    /// Maximum seats per CPU ISA (`None` => `bft_params.max_faults`).
    pub max_per_cpu_isa: Option<usize>,
    /// Maximum seats per compiler lineage (`None` => `bft_params.max_faults`).
    pub max_per_compiler_lineage: Option<usize>,
    /// Maximum seats per BGP Autonomous System Number (default `1`).
    pub max_per_asn: usize,
    /// Optional cap on seats sharing a single geographic Voronoi cell (`None` => uncapped).
    pub max_per_geo_cell: Option<usize>,
}

impl Default for QuorumDiversityPolicy {
    fn default() -> Self {
        Self {
            max_per_os_family: None,
            max_per_cpu_isa: None,
            max_per_compiler_lineage: None,
            max_per_asn: 1,
            max_per_geo_cell: None,
        }
    }
}

impl QuorumDiversityPolicy {
    /// Construct a policy that also caps validators per geographic Voronoi cell to `max_per_geo_cell`.
    pub const fn with_geo_cell_cap(max_per_geo_cell: usize) -> Self {
        Self {
            max_per_os_family: None,
            max_per_cpu_isa: None,
            max_per_compiler_lineage: None,
            max_per_asn: 1,
            max_per_geo_cell: Some(max_per_geo_cell),
        }
    }

    /// Validate that `profiles` satisfy all 4D diversity constraints for `bft_params`.
    pub fn validate(
        &self,
        profiles: &[QuorumDiversityProfile],
        bft_params: BftParams,
    ) -> Result<(), DynamicQuorumError> {
        let expected_bft = compute_bft_params(bft_params.committee_size)?;
        if bft_params != expected_bft {
            return Err(DynamicQuorumError::InvalidThreshold {
                threshold: bft_params.threshold,
                committee_size: bft_params.committee_size,
            });
        }
        if profiles.len() != bft_params.committee_size {
            return Err(DynamicQuorumError::InvalidCommitteeSize {
                size: profiles.len(),
                min_required: bft_params.committee_size,
            });
        }
        if self.max_per_asn == 0 {
            return Err(DynamicQuorumError::InvalidConfig("max_per_asn must be >= 1"));
        }

        // Cap software/hardware monoculture strictly at <= f (never >= t).
        let max_os = self
            .max_per_os_family
            .unwrap_or(bft_params.max_faults)
            .min(bft_params.max_faults);
        let max_isa = self
            .max_per_cpu_isa
            .unwrap_or(bft_params.max_faults)
            .min(bft_params.max_faults);
        let max_compiler = self
            .max_per_compiler_lineage
            .unwrap_or(bft_params.max_faults)
            .min(bft_params.max_faults);

        let mut os_counts: BTreeMap<u8, usize> = BTreeMap::new();
        let mut isa_counts: BTreeMap<u8, usize> = BTreeMap::new();
        let mut compiler_counts: BTreeMap<u8, usize> = BTreeMap::new();
        let mut asn_counts: BTreeMap<u32, usize> = BTreeMap::new();
        let mut geo_counts: BTreeMap<u16, usize> = BTreeMap::new();

        for p in profiles {
            let os_c = os_counts.entry(p.os_family).or_insert(0);
            *os_c += 1;
            if *os_c > max_os {
                return Err(DynamicQuorumError::DiversityPolicyViolation {
                    dimension: "os_family",
                    value: p.os_family as u32,
                    count: *os_c,
                    max_allowed: max_os,
                });
            }

            let isa_c = isa_counts.entry(p.cpu_isa).or_insert(0);
            *isa_c += 1;
            if *isa_c > max_isa {
                return Err(DynamicQuorumError::DiversityPolicyViolation {
                    dimension: "cpu_isa",
                    value: p.cpu_isa as u32,
                    count: *isa_c,
                    max_allowed: max_isa,
                });
            }

            let comp_c = compiler_counts.entry(p.compiler_lineage).or_insert(0);
            *comp_c += 1;
            if *comp_c > max_compiler {
                return Err(DynamicQuorumError::DiversityPolicyViolation {
                    dimension: "compiler_lineage",
                    value: p.compiler_lineage as u32,
                    count: *comp_c,
                    max_allowed: max_compiler,
                });
            }

            let asn_c = asn_counts.entry(p.asn).or_insert(0);
            *asn_c += 1;
            if *asn_c > self.max_per_asn {
                return Err(DynamicQuorumError::DiversityPolicyViolation {
                    dimension: "asn",
                    value: p.asn,
                    count: *asn_c,
                    max_allowed: self.max_per_asn,
                });
            }

            if let Some(max_geo) = self.max_per_geo_cell {
                let geo_c = geo_counts.entry(p.geo_cell_id).or_insert(0);
                *geo_c += 1;
                if *geo_c > max_geo {
                    return Err(DynamicQuorumError::DiversityPolicyViolation {
                        dimension: "geo_cell_id",
                        value: p.geo_cell_id as u32,
                        count: *geo_c,
                        max_allowed: max_geo,
                    });
                }
            }
        }

        Ok(())
    }
}

/// Validate a committee's 4D diversity profiles against the default strict [`QuorumDiversityPolicy`]:
/// no OS kernel family, CPU ISA, or compiler lineage may exceed `bft_params.max_faults` (`< t`),
/// and at most `1` validator may reside in any single ASN.
pub fn validate_committee_diversity(
    profiles: &[QuorumDiversityProfile],
    bft_params: BftParams,
) -> Result<(), DynamicQuorumError> {
    QuorumDiversityPolicy::default().validate(profiles, bft_params)
}

/// Slow-churn Core committee rotation cap per rotation window (`bft.max_faults.max(1)`),
/// ensuring that within any probation/unbonding window strictly fewer than 1/3 of Core seats
/// can rotate.
#[inline]
pub const fn max_core_rotations_per_window(bft: BftParams) -> usize {
    if bft.max_faults >= 1 {
        bft.max_faults
    } else {
        1
    }
}

/// Economic & slow-churn lifecycle policy for Core committee seats:
/// - Demand-scaled flat equal Core bond targeting `20%` (`2,000 bps`) of circulating supply,
/// - `30`-epoch Outer Pool probation prior to Core eligibility,
/// - `60`-epoch unbonding lockup after Core exit,
/// - Slow-churn rotation ceiling (`max_core_rotations_per_window`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CoreBondPolicy {
    /// Target fraction of circulating supply locked across all Core seats, in bps (`2_000` = 20%).
    pub target_bonded_bps: u16,
    /// Minimum flat bond floor per Core seat (in `vern`).
    pub min_bond_per_seat: u64,
    /// Optional upper cap on the flat bond per Core seat (in `vern`).
    pub max_bond_per_seat: Option<u64>,
    /// Mandatory Outer Pool probation period before Core admission (default `30` epochs).
    pub outer_pool_probation_epochs: u64,
    /// Mandatory unbonding lockup after Core exit before withdrawal (default `60` epochs).
    pub unbonding_epochs: u64,
    /// Sliding window length in epochs for slow-churn rotation caps (default `30` epochs).
    pub rotation_window_epochs: u64,
}

impl Default for CoreBondPolicy {
    fn default() -> Self {
        Self {
            target_bonded_bps: DEFAULT_TARGET_BONDED_BPS,
            min_bond_per_seat: DEFAULT_MIN_CORE_BOND,
            max_bond_per_seat: None,
            outer_pool_probation_epochs: DEFAULT_OUTER_POOL_PROBATION_EPOCHS,
            unbonding_epochs: DEFAULT_UNBONDING_EPOCHS,
            rotation_window_epochs: DEFAULT_CORE_ROTATION_WINDOW_EPOCHS,
        }
    }
}

impl CoreBondPolicy {
    /// Validate policy parameters.
    pub fn validate(&self) -> Result<(), DynamicQuorumError> {
        if self.target_bonded_bps == 0 || self.target_bonded_bps > CORE_BOND_BPS_DENOMINATOR {
            return Err(DynamicQuorumError::InvalidConfig(
                "target_bonded_bps must be in 1..=10_000",
            ));
        }
        if let Some(cap) = self.max_bond_per_seat {
            if cap < self.min_bond_per_seat {
                return Err(DynamicQuorumError::InvalidConfig(
                    "max_bond_per_seat must be >= min_bond_per_seat",
                ));
            }
        }
        if self.outer_pool_probation_epochs == 0 {
            return Err(DynamicQuorumError::InvalidConfig(
                "outer_pool_probation_epochs must be >= 1",
            ));
        }
        if self.unbonding_epochs < self.outer_pool_probation_epochs {
            return Err(DynamicQuorumError::InvalidConfig(
                "unbonding_epochs must be >= outer_pool_probation_epochs",
            ));
        }
        if self.rotation_window_epochs == 0 {
            return Err(DynamicQuorumError::InvalidConfig(
                "rotation_window_epochs must be >= 1",
            ));
        }
        Ok(())
    }

    /// Compute the base flat equal bond per Core seat targeting `target_bonded_bps` (default 20%)
    /// of `circulating_supply` divided evenly across `active_core_seats` (1 seat = 1 vote).
    pub fn required_flat_bond(
        &self,
        circulating_supply: u64,
        active_core_seats: usize,
    ) -> Result<u64, DynamicQuorumError> {
        self.validate()?;
        if active_core_seats < MIN_BFT_COMMITTEE_SIZE {
            return Err(DynamicQuorumError::InvalidCommitteeSize {
                size: active_core_seats,
                min_required: MIN_BFT_COMMITTEE_SIZE,
            });
        }
        let target_total = (circulating_supply as u128)
            .saturating_mul(self.target_bonded_bps as u128)
            / (CORE_BOND_BPS_DENOMINATOR as u128);
        let raw_per_seat = (target_total / (active_core_seats as u128)).min(u64::MAX as u128) as u64;
        let mut bond = raw_per_seat.max(self.min_bond_per_seat);
        if let Some(cap) = self.max_bond_per_seat {
            bond = bond.min(cap);
        }
        Ok(bond)
    }

    /// Compute the demand-scaled flat Core bond per seat.
    ///
    /// Starts from the 20%-circulating-supply base flat bond and scales proportionally when
    /// `queued_candidates > 0` by `(active_core_seats + queued_candidates) / active_core_seats`
    /// (clamped to `max_bond_per_seat` and `circulating_supply / active_core_seats`) so sybil
    /// queue floods automatically increase the equal flat bond without introducing stake weights.
    pub fn demand_scaled_bond(
        &self,
        circulating_supply: u64,
        active_core_seats: usize,
        queued_candidates: usize,
    ) -> Result<u64, DynamicQuorumError> {
        let base = self.required_flat_bond(circulating_supply, active_core_seats)?;
        if queued_candidates == 0 {
            return Ok(base);
        }
        let seats = active_core_seats as u128;
        let demand_num = seats.saturating_add(queued_candidates as u128);
        let scaled = ((base as u128).saturating_mul(demand_num) / seats).min(u64::MAX as u128) as u64;
        let supply_per_seat_cap = (circulating_supply as u128 / seats).min(u64::MAX as u128) as u64;
        let mut bond = scaled.min(supply_per_seat_cap.max(base));
        if let Some(cap) = self.max_bond_per_seat {
            bond = bond.min(cap);
        }
        Ok(bond)
    }

    /// Returns `true` iff a candidate that joined the Outer Pool at `joined_outer_epoch`
    /// has completed the mandatory `outer_pool_probation_epochs` (default 30 epochs).
    #[inline]
    pub const fn is_probation_complete(&self, joined_outer_epoch: u64, current_epoch: u64) -> bool {
        current_epoch.saturating_sub(joined_outer_epoch) >= self.outer_pool_probation_epochs
    }

    /// Returns `true` iff a validator that exited Core at `exited_core_epoch`
    /// has completed the mandatory `unbonding_epochs` lockup (default 60 epochs).
    #[inline]
    pub const fn is_unbonding_complete(&self, exited_core_epoch: u64, current_epoch: u64) -> bool {
        current_epoch.saturating_sub(exited_core_epoch) >= self.unbonding_epochs
    }

    /// Slow-churn maximum Core seat rotations permitted within `rotation_window_epochs`.
    #[inline]
    pub const fn max_core_rotations_per_window(&self, bft: BftParams) -> usize {
        max_core_rotations_per_window(bft)
    }
}

/// Reason a validator is automatically scheduled for slashing/ejection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EjectionReason {
    /// Validator missed at least `max_allowed` consecutive epochs.
    MissedEpochs { missed: u64, max_allowed: u64 },
    /// Validator signed conflicting consensus messages (equivocation).
    Equivocation,
    /// Validator dealt corrupted/non-degree-consistent MPC sub-shares.
    MpcSubShareFault,
    /// Validator failed an ongoing Proof-of-Pad audit.
    FailedProofOfPadAudit,
}

/// Lifecycle state of a committee validator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValidatorStatus {
    Active,
    ScheduledForEjection { reason: EjectionReason },
    Ejected { epoch: u64, reason: EjectionReason },
}

/// Proof-of-Pad admission trial submitted permissionlessly by a candidate node.
#[derive(Debug, Clone, PartialEq)]
pub struct CandidateTrial {
    pub candidate_id: ValidatorId,
    pub target_epoch: u64,
    pub epoch_beacon_challenge: u128,
    /// Statistical randomness z-score (`|z| <= 3.0`).
    pub entropy_z_score: f64,
    /// Quantum Bit Error Rate (`0.0 <= qber <= 0.11`).
    pub qber: f64,
    /// Beaver multiplication triple check `(a, b, c)` satisfying `a * b == c (mod p)`.
    pub beaver_triple_verified: bool,
    pub beaver_a: u128,
    pub beaver_b: u128,
    pub beaver_c: u128,
    /// Available OTP pad reserve in bytes (`>= MIN_CANDIDATE_PAD_BYTES`).
    pub pad_capacity_bytes: u64,
    /// Universal polynomial binding to the epoch beacon challenge.
    pub challenge_response: u128,
}

impl CandidateTrial {
    /// Compute the deterministic beacon-bound SHA3-256 challenge response projected into `F_(2^127 - 1)` (M-22).
    pub fn expected_challenge_response(&self) -> u128 {
        let mut h = crate::keccak::Sha3_256::new();
        h.update(b"VRNM_DQ_TRIAL_CHALLENGE_V2");
        h.update(&self.epoch_beacon_challenge.to_le_bytes());
        h.update(&self.candidate_id.to_le_bytes());
        h.update(&self.target_epoch.to_le_bytes());
        h.update(&reduce(self.beaver_a).to_le_bytes());
        h.update(&reduce(self.beaver_b).to_le_bytes());
        h.update(&reduce(self.beaver_c).to_le_bytes());
        h.update(&self.pad_capacity_bytes.to_le_bytes());
        digest_to_field_elem(&h.finalize())
    }

    /// Compute the full 256-bit collision-resistant SHA3-256 digest of this trial (M-22).
    pub fn digest_256(&self) -> [u8; 32] {
        let mut h = crate::keccak::Sha3_256::new();
        h.update(b"VRNM_DQ_TRIAL_DIGEST_V2");
        h.update(&self.sign_bytes());
        h.finalize()
    }

    /// Compute the collision-resistant field digest of this trial for validator endorsement MACs (M-22).
    /// Replaces public-scalar `poly_universal_hash` (which allowed O(1) `beaver_b` solving) with SHA3-256.
    pub fn digest(&self) -> u128 {
        digest_to_field_elem(&self.digest_256())
    }

    /// Canonical signing bytes bound to all fields of this [`CandidateTrial`] for non-repudiable
    /// candidate authentication in [`DynamicCommitteeManager::submit_candidate_trial`] (H-25).
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(160);
        out.extend_from_slice(b"VRNM_DQ_CANDIDATE_TRIAL_V1");
        out.extend_from_slice(&self.candidate_id.to_le_bytes());
        out.extend_from_slice(&self.target_epoch.to_le_bytes());
        out.extend_from_slice(&self.epoch_beacon_challenge.to_le_bytes());
        out.extend_from_slice(&self.entropy_z_score.to_bits().to_le_bytes());
        out.extend_from_slice(&self.qber.to_bits().to_le_bytes());
        out.push(u8::from(self.beaver_triple_verified));
        out.extend_from_slice(&self.beaver_a.to_le_bytes());
        out.extend_from_slice(&self.beaver_b.to_le_bytes());
        out.extend_from_slice(&self.beaver_c.to_le_bytes());
        out.extend_from_slice(&self.pad_capacity_bytes.to_le_bytes());
        out.extend_from_slice(&self.challenge_response.to_le_bytes());
        out
    }

    /// Construct a genuinely passing Proof-of-Pad trial bound to `epoch_beacon_challenge`.
    pub fn generate_passing(
        candidate_id: ValidatorId,
        target_epoch: u64,
        epoch_beacon_challenge: u128,
        entropy_z_score: f64,
        qber: f64,
        pad_capacity_bytes: u64,
    ) -> Self {
        let beaver_a = random_nonzero_field_elem();
        let beaver_b = random_nonzero_field_elem();
        let beaver_c = mul_mod(beaver_a, beaver_b);
        let mut trial = Self {
            candidate_id,
            target_epoch,
            epoch_beacon_challenge: reduce(epoch_beacon_challenge),
            entropy_z_score,
            qber,
            beaver_triple_verified: true,
            beaver_a,
            beaver_b,
            beaver_c,
            pad_capacity_bytes,
            challenge_response: 0,
        };
        trial.challenge_response = trial.expected_challenge_response();
        trial
    }
}

/// Carter-Wegman authenticated endorsement of a candidate's Proof-of-Pad trial by an active validator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TrialEndorsement {
    pub endorser: ValidatorId,
    pub candidate_id: ValidatorId,
    pub target_epoch: u64,
    pub trial_digest: u128,
    pub cw_tag: u128,
}

impl TrialEndorsement {
    /// Authenticate an endorsement with a fresh one-time Carter-Wegman key (consumed and zeroized).
    pub fn sign(
        endorser: ValidatorId,
        candidate_id: ValidatorId,
        target_epoch: u64,
        trial_digest: u128,
        key: CwMacKey,
    ) -> Self {
        let elems = [
            endorser as u128,
            candidate_id as u128,
            target_epoch as u128,
            reduce(trial_digest),
        ];
        let cw_tag = key.mac_elems(DOMAIN_TRIAL_ENDORSEMENT, &elems);
        Self {
            endorser,
            candidate_id,
            target_epoch,
            trial_digest: reduce(trial_digest),
            cw_tag,
        }
    }

    /// Verify this endorsement's Carter-Wegman MAC in constant time, consuming `verifier_key`.
    pub fn verify(&self, verifier_key: CwMacKey) -> Result<(), DynamicQuorumError> {
        if self.trial_digest >= PRIME_P {
            return Err(DynamicQuorumError::NonCanonicalFieldElement(
                self.trial_digest,
            ));
        }
        let elems = [
            self.endorser as u128,
            self.candidate_id as u128,
            self.target_epoch as u128,
            self.trial_digest,
        ];
        verifier_key.verify_elems(
            DOMAIN_TRIAL_ENDORSEMENT,
            &elems,
            self.cw_tag,
            "trial_endorsement",
        )
    }
}

/// Planned committee change for the upcoming epoch boundary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EpochCommitteePlan {
    pub from_epoch: u64,
    pub to_epoch: u64,
    pub old_committee: Vec<ValidatorId>,
    pub old_bft: BftParams,
    /// Surviving non-ejected validators from `old_committee` that will execute resharing.
    pub reshare_quorum: Vec<ValidatorId>,
    pub ejected_validators: Vec<ValidatorId>,
    pub admitted_validators: Vec<ValidatorId>,
    pub new_committee: Vec<ValidatorId>,
    pub new_bft: BftParams,
}

/// Receipt emitted after executing an atomic epoch transition + zero-reconstruction reshare.
#[derive(Debug)]
pub struct EpochTransitionReceipt {
    pub plan: EpochCommitteePlan,
    pub reshare: BatchRedistributionResult,
    pub new_epoch_beacon: u128,
    /// Active validators localized by Berlekamp-Welch decoding as presenting corrupted Shamir
    /// shares during this transition and automatically scheduled for `MpcSubShareFault` ejection (H-12).
    pub detected_share_faults: Vec<ValidatorId>,
}

/// Hard cap on pending candidate trials per epoch to prevent memory exhaustion DoS (H-25).
pub const MAX_PENDING_CANDIDATE_TRIALS: usize = 256;

/// Zero-admin permissionless committee manager handling candidate Proof-of-Pad trials,
/// quorum endorsements, automatic liveness/Byzantine ejection, and BFT threshold adaptation.
///
/// Contains ZERO admin keys, founder addresses, or privileged override paths.
#[derive(Debug)]
pub struct DynamicCommitteeManager {
    epoch: u64,
    /// Shard ID bound to this committee manager so cross-shard equivocation proofs are rejected (H-11).
    shard_id: u16,
    epoch_beacon: u128,
    max_missed_epochs: u64,
    max_committee_size: usize,
    committee: Vec<ValidatorId>,
    statuses: BTreeMap<ValidatorId, ValidatorStatus>,
    missed_epoch_counts: BTreeMap<ValidatorId, u64>,
    /// On-chain bonded candidates eligible to submit authenticated Proof-of-Pad trials (H-25).
    bonded_candidates: BTreeSet<ValidatorId>,
    pending_trials: BTreeMap<ValidatorId, (CandidateTrial, u128)>,
    trial_endorsements: BTreeMap<ValidatorId, BTreeSet<ValidatorId>>,
    admitted_queue: Vec<ValidatorId>,
    /// Applied Glass-Break recovery boundaries `(checkpoint_height, recovery_epoch)` so
    /// cross-epoch `EquivocationProof`s straddling a recovery cannot falsely slash survivors (H-11).
    recovery_boundaries: Vec<(u64, u64)>,
    /// Recently admitted validators still in their probation window (`validator_id -> until_epoch`),
    /// counted conservatively in the unprobated fault budget (`R15-CRIT-05`).
    unprobated_admitted: BTreeMap<ValidatorId, u64>,
    /// Optional 4D diversity policy enforced directly during `plan_next_epoch_committee` (`R15-CRIT-05`).
    diversity_policy: Option<QuorumDiversityPolicy>,
    /// Registered diversity profiles for active/candidate validators when `diversity_policy` is set.
    validator_profiles: BTreeMap<ValidatorId, QuorumDiversityProfile>,
    /// Optional bond policy enforced directly during `plan_next_epoch_committee` (`R15-CRIT-05`).
    bond_policy: Option<CoreBondPolicy>,
    /// Registered locked bonds for candidate/active validators when `bond_policy` is set.
    validator_bonds: BTreeMap<ValidatorId, u64>,
}

impl DynamicCommitteeManager {
    /// Initialize a zero-admin committee manager from genesis validator IDs (`len >= 4`).
    pub fn new(
        initial_committee: Vec<ValidatorId>,
        max_missed_epochs: u64,
        max_committee_size: usize,
    ) -> Result<Self, DynamicQuorumError> {
        let bft = compute_bft_params(initial_committee.len())?;
        validate_coordinates(&initial_committee)?;
        if max_missed_epochs == 0 {
            return Err(DynamicQuorumError::InvalidConfig(
                "max_missed_epochs must be >= 1",
            ));
        }
        if max_committee_size < bft.committee_size {
            return Err(DynamicQuorumError::InvalidConfig(
                "max_committee_size must be >= initial committee size",
            ));
        }

        let mut committee = initial_committee;
        committee.sort_unstable();

        let mut statuses = BTreeMap::new();
        let mut missed_epoch_counts = BTreeMap::new();
        for &vid in &committee {
            statuses.insert(vid, ValidatorStatus::Active);
            missed_epoch_counts.insert(vid, 0);
        }

        // H-10: Derive genesis epoch_beacon deterministically from committee coordinates
        // (ZERO local OS RNG so every validator starts with the exact same epoch_beacon!).
        let epoch_beacon = derive_next_epoch_beacon(DOMAIN_EPOCH_BEACON, 0, &committee);

        Ok(Self {
            epoch: 0,
            shard_id: 0,
            epoch_beacon,
            max_missed_epochs,
            max_committee_size,
            committee,
            statuses,
            missed_epoch_counts,
            bonded_candidates: BTreeSet::new(),
            pending_trials: BTreeMap::new(),
            trial_endorsements: BTreeMap::new(),
            admitted_queue: Vec::new(),
            recovery_boundaries: Vec::new(),
            unprobated_admitted: BTreeMap::new(),
            diversity_policy: None,
            validator_profiles: BTreeMap::new(),
            bond_policy: None,
            validator_bonds: BTreeMap::new(),
        })
    }

    /// Attach a `QuorumDiversityPolicy` enforced on every planned committee transition (`R15-CRIT-05`).
    pub fn set_diversity_policy(&mut self, policy: QuorumDiversityPolicy) {
        self.diversity_policy = Some(policy);
    }

    /// Attach a `CoreBondPolicy` enforced on every planned candidate admission (`R15-CRIT-05`).
    pub fn set_bond_policy(&mut self, policy: CoreBondPolicy) -> Result<(), DynamicQuorumError> {
        policy.validate()?;
        self.bond_policy = Some(policy);
        Ok(())
    }

    /// Register a validator's 4D diversity profile for policy enforcement during planning (`R15-CRIT-05`).
    pub fn register_validator_profile(
        &mut self,
        validator_id: ValidatorId,
        profile: QuorumDiversityProfile,
    ) {
        self.validator_profiles.insert(validator_id, profile);
    }

    /// Register a validator's locked bond amount for `CoreBondPolicy` enforcement (`R15-CRIT-05`).
    pub fn register_validator_bond(&mut self, validator_id: ValidatorId, bond: u64) {
        self.validator_bonds.insert(validator_id, bond);
    }

    /// Shard ID bound to this committee manager (H-11).
    pub const fn shard_id(&self) -> u16 {
        self.shard_id
    }

    /// Bind this committee manager to a specific `shard_id` (H-11).
    pub fn set_shard_id(&mut self, shard_id: u16) {
        self.shard_id = shard_id;
    }

    /// Record an applied Glass-Break recovery boundary `(checkpoint_height, recovery_epoch)` so
    /// cross-epoch `EquivocationProof`s straddling the recovery cannot falsely slash survivors (H-11).
    pub fn record_recovery_boundary(&mut self, checkpoint_height: u64, recovery_epoch: u64) {
        self.recovery_boundaries
            .push((checkpoint_height, recovery_epoch));
    }

    /// Applied Glass-Break recovery boundaries `(checkpoint_height, recovery_epoch)` (H-11).
    pub fn recovery_boundaries(&self) -> &[(u64, u64)] {
        &self.recovery_boundaries
    }

    /// Register an on-chain bonded candidate as eligible to submit an authenticated trial (H-25).
    pub fn register_bonded_candidate(
        &mut self,
        candidate_id: ValidatorId,
    ) -> Result<(), DynamicQuorumError> {
        if candidate_id == 0 {
            return Err(DynamicQuorumError::InvalidValidatorCoordinate(0));
        }
        if matches!(
            self.statuses.get(&candidate_id),
            Some(ValidatorStatus::Ejected { .. })
        ) {
            return Err(DynamicQuorumError::ValidatorAlreadySlashed(candidate_id));
        }
        self.bonded_candidates.insert(candidate_id);
        Ok(())
    }

    /// Current epoch number.
    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Current public epoch randomness beacon used to challenge Proof-of-Pad trials.
    pub fn epoch_beacon(&self) -> u128 {
        self.epoch_beacon
    }

    /// Active committee members (sorted by `ValidatorId`).
    pub fn committee(&self) -> &[ValidatorId] {
        &self.committee
    }

    /// Current BFT threshold parameters `(t, N, f)`.
    pub fn bft_params(&self) -> BftParams {
        compute_bft_params(self.committee.len()).expect("active committee always satisfies N >= 4")
    }

    /// Strict per-epoch ejection/replacement churn limit (`f_old.max(1)`).
    pub fn max_churn_per_epoch(&self) -> usize {
        max_churn_per_epoch(self.bft_params())
    }

    /// Candidates that passed Proof-of-Pad trial + quorum endorsement and await next epoch.
    pub fn admitted_candidates(&self) -> &[ValidatorId] {
        &self.admitted_queue
    }

    /// Query the lifecycle status of any validator.
    pub fn validator_status(&self, id: ValidatorId) -> Option<&ValidatorStatus> {
        self.statuses.get(&id)
    }

    /// Validate a candidate's Proof-of-Pad trial against the current epoch beacon and thresholds.
    pub fn validate_trial(&self, trial: &CandidateTrial) -> Result<(), DynamicQuorumError> {
        if trial.candidate_id == 0 {
            return Err(DynamicQuorumError::InvalidValidatorCoordinate(0));
        }
        if let Some(status) = self.statuses.get(&trial.candidate_id) {
            return match status {
                ValidatorStatus::Ejected { .. } => {
                    Err(DynamicQuorumError::ValidatorAlreadySlashed(trial.candidate_id))
                }
                _ => Err(DynamicQuorumError::DuplicateCandidate(trial.candidate_id)),
            };
        }
        if self.pending_trials.contains_key(&trial.candidate_id)
            || self.admitted_queue.contains(&trial.candidate_id)
        {
            return Err(DynamicQuorumError::DuplicateCandidate(trial.candidate_id));
        }
        let next_epoch = self
            .epoch
            .checked_add(1)
            .ok_or(DynamicQuorumError::InvalidConfig("epoch counter overflow"))?;
        if trial.target_epoch != next_epoch {
            return Err(DynamicQuorumError::InvalidCandidateTrial(
                "target_epoch must equal current_epoch + 1",
            ));
        }
        if trial.epoch_beacon_challenge >= PRIME_P {
            return Err(DynamicQuorumError::NonCanonicalFieldElement(
                trial.epoch_beacon_challenge,
            ));
        }
        if trial.beaver_a >= PRIME_P {
            return Err(DynamicQuorumError::NonCanonicalFieldElement(trial.beaver_a));
        }
        if trial.beaver_b >= PRIME_P {
            return Err(DynamicQuorumError::NonCanonicalFieldElement(trial.beaver_b));
        }
        if trial.beaver_c >= PRIME_P {
            return Err(DynamicQuorumError::NonCanonicalFieldElement(trial.beaver_c));
        }
        if trial.challenge_response >= PRIME_P {
            return Err(DynamicQuorumError::NonCanonicalFieldElement(
                trial.challenge_response,
            ));
        }
        if trial.epoch_beacon_challenge != self.epoch_beacon {
            return Err(DynamicQuorumError::InvalidCandidateTrial(
                "epoch beacon challenge mismatch",
            ));
        }
        if !trial.entropy_z_score.is_finite()
            || trial.entropy_z_score.abs() > MAX_ENTROPY_Z_SCORE
        {
            return Err(DynamicQuorumError::InvalidCandidateTrial(
                "entropy z-score outside [-3.0, +3.0]",
            ));
        }
        if !trial.qber.is_finite() || !(0.0..=MAX_PROOF_OF_PAD_QBER).contains(&trial.qber) {
            return Err(DynamicQuorumError::InvalidCandidateTrial(
                "QBER exceeds 0.11 security bound",
            ));
        }
        if trial.pad_capacity_bytes < MIN_CANDIDATE_PAD_BYTES {
            return Err(DynamicQuorumError::InvalidCandidateTrial(
                "insufficient OTP pad reserve",
            ));
        }
        if !trial.beaver_triple_verified
            || trial.beaver_a == 0
            || trial.beaver_b == 0
            || mul_mod(trial.beaver_a, trial.beaver_b) != trial.beaver_c
        {
            return Err(DynamicQuorumError::InvalidCandidateTrial(
                "Beaver multiplication triple check failed",
            ));
        }
        if trial.challenge_response != trial.expected_challenge_response() {
            return Err(DynamicQuorumError::InvalidCandidateTrial(
                "beacon challenge response mismatch",
            ));
        }
        Ok(())
    }

    /// Submit an authenticated, bonded candidate's Proof-of-Pad trial for the next epoch (H-25).
    ///
    /// Enforces:
    /// 1. Bounded `MAX_PENDING_CANDIDATE_TRIALS` cardinality cap (blocks OOM flooding),
    /// 2. Active on-chain bond registration (`register_bonded_candidate`),
    /// 3. Non-repudiable cryptographic signature from `trial.candidate_id` over `trial.sign_bytes()`
    ///    BEFORE mutating `pending_trials` (blocks zero-cost `DuplicateCandidate` front-running!).
    pub fn submit_candidate_trial(
        &mut self,
        trial: CandidateTrial,
        candidate_sig: &crate::safety_finality::ValidatorVoteSig,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<u128, DynamicQuorumError> {
        if self.pending_trials.len() >= MAX_PENDING_CANDIDATE_TRIALS {
            return Err(DynamicQuorumError::InvalidCandidateTrial(
                "pending_trials capacity reached",
            ));
        }
        if !self.bonded_candidates.contains(&trial.candidate_id) {
            return Err(DynamicQuorumError::InvalidCandidateTrial(
                "candidate lacks active on-chain bond registration",
            ));
        }
        if candidate_sig.validator_id != trial.candidate_id {
            return Err(DynamicQuorumError::InvalidCandidateTrial(
                "candidate trial signature validator_id mismatch",
            ));
        }
        let msg = trial.sign_bytes();
        if !verifier.verify_validator_vote_non_repudiable(trial.candidate_id, &msg, candidate_sig) {
            return Err(DynamicQuorumError::InvalidCandidateTrial(
                "candidate trial signature failed cryptographic verification",
            ));
        }
        self.validate_trial(&trial)?;
        let digest = trial.digest();
        let cid = trial.candidate_id;
        self.pending_trials.insert(cid, (trial, digest));
        self.trial_endorsements.insert(cid, BTreeSet::new());
        Ok(digest)
    }

    /// Record a Carter-Wegman authenticated endorsement from an active committee validator.
    ///
    /// Automatically promotes the candidate into `admitted_candidates` once `>= threshold`
    /// distinct active validators endorse the trial (returns `Ok(true)` on admission).
    pub fn record_trial_endorsement(
        &mut self,
        endorsement: TrialEndorsement,
        verifier_key: CwMacKey,
    ) -> Result<bool, DynamicQuorumError> {
        if !self.is_active_member(endorsement.endorser) {
            return Err(DynamicQuorumError::ValidatorNotActive(endorsement.endorser));
        }
        let expected_digest = match self.pending_trials.get(&endorsement.candidate_id) {
            Some((_, digest)) => *digest,
            None => {
                return Err(DynamicQuorumError::InvalidCandidateTrial(
                    "no pending trial for candidate",
                ));
            }
        };
        let next_epoch = self
            .epoch
            .checked_add(1)
            .ok_or(DynamicQuorumError::InvalidConfig("epoch counter overflow"))?;
        if endorsement.trial_digest >= PRIME_P {
            return Err(DynamicQuorumError::NonCanonicalFieldElement(
                endorsement.trial_digest,
            ));
        }
        if endorsement.target_epoch != next_epoch || endorsement.trial_digest != expected_digest {
            return Err(DynamicQuorumError::InvalidCandidateTrial(
                "endorsement epoch or trial digest mismatch",
            ));
        }
        endorsement.verify(verifier_key)?;

        let threshold = self.bft_params().threshold;
        let set = self
            .trial_endorsements
            .entry(endorsement.candidate_id)
            .or_default();
        set.insert(endorsement.endorser);

        if set.len() >= threshold {
            self.pending_trials.remove(&endorsement.candidate_id);
            self.trial_endorsements.remove(&endorsement.candidate_id);
            if !self.admitted_queue.contains(&endorsement.candidate_id) {
                self.admitted_queue.push(endorsement.candidate_id);
            }
            return Ok(true);
        }
        Ok(false)
    }

    /// Record validator liveness for the current epoch; validators missing `>= max_missed_epochs`
    /// are automatically scheduled for ejection at the next epoch boundary.
    pub fn record_epoch_liveness(&mut self, participating_validators: &[ValidatorId]) -> Vec<ValidatorId> {
        let present: BTreeSet<ValidatorId> = participating_validators.iter().copied().collect();
        let mut newly_scheduled = Vec::new();

        for &vid in &self.committee {
            match self.statuses.get(&vid) {
                Some(ValidatorStatus::Active) => {
                    if present.contains(&vid) {
                        self.missed_epoch_counts.insert(vid, 0);
                    } else {
                        let count = self.missed_epoch_counts.entry(vid).or_insert(0);
                        *count = count.saturating_add(1);
                        if *count >= self.max_missed_epochs {
                            self.statuses.insert(
                                vid,
                                ValidatorStatus::ScheduledForEjection {
                                    reason: EjectionReason::MissedEpochs {
                                        missed: *count,
                                        max_allowed: self.max_missed_epochs,
                                    },
                                },
                            );
                            newly_scheduled.push(vid);
                        }
                    }
                }
                // R16-HIGH-07: If a validator was scheduled solely for liveness (`MissedEpochs`),
                // resuming active participation before execution clears the pending ejection!
                Some(ValidatorStatus::ScheduledForEjection {
                    reason: EjectionReason::MissedEpochs { .. },
                }) => {
                    if present.contains(&vid) {
                        self.missed_epoch_counts.insert(vid, 0);
                        self.statuses.insert(vid, ValidatorStatus::Active);
                    }
                }
                _ => {}
            }
        }
        newly_scheduled
    }

    /// Canonical signing bytes for validator ejection attestations (`VRNM_DQ_EJECT_ATTEST_V1`, M-14).
    pub fn ejection_attestation_sign_bytes(
        epoch: u64,
        offender: ValidatorId,
        reason: &EjectionReason,
    ) -> Vec<u8> {
        let mut out = Vec::with_capacity(64);
        out.extend_from_slice(b"VRNM_DQ_EJECT_ATTEST_V1");
        out.extend_from_slice(&epoch.to_le_bytes());
        out.extend_from_slice(&offender.to_le_bytes());
        match reason {
            EjectionReason::MissedEpochs {
                missed,
                max_allowed,
            } => {
                out.push(1);
                out.extend_from_slice(&missed.to_le_bytes());
                out.extend_from_slice(&max_allowed.to_le_bytes());
            }
            EjectionReason::Equivocation => out.push(2),
            EjectionReason::MpcSubShareFault => out.push(3),
            EjectionReason::FailedProofOfPadAudit => out.push(4),
        }
        out
    }

    /// Schedule a Byzantine validator for automatic slashing and ejection when a quorum
    /// (`>= current_threshold` distinct active validators) submits cryptographically verified
    /// non-repudiable attestations to the fault (M-14).
    pub fn slash_and_schedule_ejection(
        &mut self,
        offender: ValidatorId,
        reason: EjectionReason,
        attestations: &[crate::safety_finality::ValidatorVoteSig],
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<(), DynamicQuorumError> {
        if !self.committee.contains(&offender) {
            return Err(DynamicQuorumError::ValidatorNotActive(offender));
        }
        let bft = self.bft_params();
        let max_churn = max_churn_per_epoch(bft);
        let already_scheduled = self
            .committee
            .iter()
            .filter(|&&vid| {
                vid != offender
                    && matches!(
                        self.statuses.get(&vid),
                        Some(ValidatorStatus::ScheduledForEjection { .. })
                    )
            })
            .count();
        if already_scheduled >= max_churn {
            return Err(DynamicQuorumError::ChurnLimitExceeded {
                attempted: already_scheduled + 1,
                max_allowed: max_churn,
            });
        }

        // M-06: Bound attestation list to committee size and reject duplicate signers BEFORE
        // running WOTS+ verification to eliminate O(K) asymmetric CPU DoS.
        if attestations.len() > self.committee.len() {
            return Err(DynamicQuorumError::InvalidCandidateTrial(
                "attestations count exceeds committee size",
            ));
        }
        let sign_msg = Self::ejection_attestation_sign_bytes(self.epoch, offender, &reason);
        let mut seen_signers = BTreeSet::new();
        let mut distinct_active = BTreeSet::new();
        for sig in attestations {
            let v = sig.validator_id;
            if !seen_signers.insert(v) {
                return Err(DynamicQuorumError::InvalidCandidateTrial(
                    "duplicate validator_id in ejection attestations",
                ));
            }
            if self.is_active_member(v)
                && v != offender
                && verifier.verify_validator_vote_non_repudiable(v, &sign_msg, sig)
            {
                distinct_active.insert(v);
            }
        }
        if distinct_active.len() < bft.threshold {
            return Err(DynamicQuorumError::InsufficientEndorsements {
                provided: distinct_active.len(),
                required: bft.threshold,
            });
        }

        self.statuses
            .insert(offender, ValidatorStatus::ScheduledForEjection { reason });
        Ok(())
    }

    /// Slash and schedule ejection of an equivocating validator from ANY single honest witness
    /// presenting a cryptographically verified [`crate::safety_finality::EquivocationProof`].
    ///
    /// Enforces `shard_id` parity and Glass-Break recovery-boundary exclusion (`H-11`) so
    /// cross-shard replay or pre-/post-recovery honest re-signing can never falsely slash
    /// honest survivors or deadlock dynamic committee resharing.
    pub fn slash_with_equivocation_proof(
        &mut self,
        proof: &crate::safety_finality::EquivocationProof,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<ValidatorId, DynamicQuorumError> {
        let offender = proof.validator_id;
        if !self.committee.contains(&offender) {
            return Err(DynamicQuorumError::ValidatorNotActive(offender));
        }
        // H-11: Enforce shard_id parity against this manager's pinned shard_id.
        if proof.header_a.shard_id != self.shard_id || proof.header_b.shard_id != self.shard_id {
            return Err(DynamicQuorumError::InvalidCandidateTrial(
                "equivocation proof shard_id mismatches committee manager shard_id",
            ));
        }
        // H-11: Reject cross-epoch equivocation proofs straddling an applied Glass-Break recovery
        // boundary `(rec_height, rec_epoch)` where `rec_height < proof.height` and
        // `min_ep < rec_epoch <= max_ep` (matching ValidatorRegistry & FinalityGuard).
        if proof.header_a.epoch != proof.header_b.epoch {
            let min_ep = proof.header_a.epoch.min(proof.header_b.epoch);
            let max_ep = proof.header_a.epoch.max(proof.header_b.epoch);
            if self
                .recovery_boundaries
                .iter()
                .any(|&(rec_height, rec_epoch)| {
                    rec_height < proof.height && min_ep < rec_epoch && rec_epoch <= max_ep
                })
            {
                return Err(DynamicQuorumError::InvalidCandidateTrial(
                    "cross-epoch equivocation straddles Glass-Break recovery boundary",
                ));
            }
        }
        proof
            .verify(verifier)
            .map_err(|_| DynamicQuorumError::InvalidCandidateTrial("invalid equivocation proof"))?;
        self.statuses.insert(
            offender,
            ValidatorStatus::ScheduledForEjection {
                reason: EjectionReason::Equivocation,
            },
        );
        Ok(offender)
    }

    /// Validate 4D diversity profiles (OS, CPU ISA, compiler lineage, ASN, optional geo cell)
    /// for the current active committee under `policy`.
    pub fn validate_committee_diversity_profiles(
        &self,
        profiles: &[QuorumDiversityProfile],
        policy: &QuorumDiversityPolicy,
    ) -> Result<(), DynamicQuorumError> {
        policy.validate(profiles, self.bft_params())
    }

    /// Compute the deterministic committee plan for `epoch + 1`:
    /// - Enforces strict anti-committee-takeover per-epoch churn bounds:
    ///   - At most `max_churn = f_old.max(1)` validators may be ejected in a single epoch.
    ///   - Surviving old committee must satisfy `surviving.len() >= old_bft.threshold`.
    ///   - Newly admitted candidates are capped so that even if all `f_old` old Byzantine
    ///     validators collude with every newly admitted candidate, they remain strictly below
    ///     `new_bft.threshold` (`old_f + admitted < new_t`) AND surviving old validators retain
    ///     strict majority (`surviving.len() > new_N / 2`). Excess queued candidates remain in
    ///     `admitted_queue` for subsequent epochs.
    /// - Verifies strict BFT + Shamir safety (`new_t > new_N / 2`, `new_N >= 3*new_f + 1`,
    ///   `new_t >= 2*new_f + 1`).
    pub fn plan_next_epoch_committee(&self) -> Result<EpochCommitteePlan, DynamicQuorumError> {
        let to_epoch = self
            .epoch
            .checked_add(1)
            .ok_or(DynamicQuorumError::InvalidConfig("epoch counter overflow"))?;
        let old_bft = self.bft_params();
        let max_churn = max_churn_per_epoch(old_bft);
        let mut scheduled_ejections = Vec::new();
        let mut active_surviving = Vec::new();

        for &vid in &self.committee {
            match self.statuses.get(&vid) {
                Some(ValidatorStatus::ScheduledForEjection { .. }) => {
                    scheduled_ejections.push(vid);
                }
                Some(ValidatorStatus::Active) => active_surviving.push(vid),
                _ => {}
            }
        }

        // H-10 & H-26: Require >= old_bft.threshold (2f+1) active surviving validators for BFT
        // safety, and select `old_bft.shamir_threshold()` (`f + 1`) Active validators as the BGW
        // reshare quorum so `N - (f + 1) >= 2f` parity points uniquely localize all <= f faults!
        active_surviving.sort_unstable();
        if active_surviving.len() < old_bft.threshold {
            return Err(DynamicQuorumError::InsufficientQuorumForReshare {
                remaining: active_surviving.len(),
                required: old_bft.threshold,
            });
        }
        let reshare_quorum = active_surviving[..old_bft.shamir_threshold()].to_vec();

        // H-26, R16-CRIT-05 & R16-HIGH-07: Partition scheduled ejections into proven Byzantine
        // faults vs non-Byzantine liveness/PoP faults. Cap executed ejections to `max_churn`
        // (prioritizing proven Byzantine faults), and if executing non-Byzantine ejections would
        // violate BFT safety (`remaining_fault_bound <= f'`), Shamir privacy (`t'_shamir > f_actual`),
        // quorum intersection, `N >= 4`, or 4D diversity policy, defer non-Byzantine ejections
        // (carrying them forward in `surviving` with their `ScheduledForEjection` status preserved).
        // NEVER silently fall back to an unchecked `safe_admit_count = 0usize`!
        let mut proven_byzantine_ejections = Vec::new();
        let mut non_byzantine_ejections = Vec::new();
        for &vid in &scheduled_ejections {
            if matches!(
                self.statuses.get(&vid),
                Some(ValidatorStatus::ScheduledForEjection {
                    reason: EjectionReason::Equivocation | EjectionReason::MpcSubShareFault
                })
            ) {
                proven_byzantine_ejections.push(vid);
            } else {
                non_byzantine_ejections.push(vid);
            }
        }
        proven_byzantine_ejections.sort_unstable();
        non_byzantine_ejections.sort_unstable();

        // R15-CRIT-05: Filter eligible queued candidates against optional `CoreBondPolicy` BEFORE
        // sizing admissions.
        let eligible_queue: Vec<ValidatorId> = if let Some(ref bp) = self.bond_policy {
            let min_bond = bp.min_bond_per_seat;
            self.admitted_queue
                .iter()
                .copied()
                .filter(|vid| self.validator_bonds.get(vid).copied().unwrap_or(0) >= min_bond)
                .collect()
        } else {
            self.admitted_queue.clone()
        };

        let max_proven_exec = proven_byzantine_ejections.len().min(max_churn);
        let max_non_byz_exec = non_byzantine_ejections
            .len()
            .min(max_churn.saturating_sub(max_proven_exec));

        let mut chosen: Option<(Vec<ValidatorId>, Vec<ValidatorId>, usize)> = None;
        let mut last_size_err: Option<DynamicQuorumError> = None;
        let mut last_diversity_err: Option<DynamicQuorumError> = None;
        let mut last_fault_err: Option<DynamicQuorumError> = None;

        for non_byz_exec in (0..=max_non_byz_exec).rev() {
            let mut ejected_validators = Vec::with_capacity(max_proven_exec + non_byz_exec);
            ejected_validators.extend_from_slice(&proven_byzantine_ejections[..max_proven_exec]);
            ejected_validators.extend_from_slice(&non_byzantine_ejections[..non_byz_exec]);
            ejected_validators.sort_unstable();

            let ejected_set: BTreeSet<ValidatorId> = ejected_validators.iter().copied().collect();
            let mut surviving: Vec<ValidatorId> = self
                .committee
                .iter()
                .copied()
                .filter(|vid| {
                    !ejected_set.contains(vid)
                        && matches!(
                            self.statuses.get(vid),
                            Some(
                                ValidatorStatus::Active
                                    | ValidatorStatus::ScheduledForEjection { .. }
                            )
                        )
                })
                .collect();
            surviving.sort_unstable();

            let slots_available = self.max_committee_size.saturating_sub(surviving.len());
            let ejected_proven_faults = max_proven_exec;
            let surviving_set: BTreeSet<ValidatorId> = surviving.iter().copied().collect();
            let unprobated_surviving = self
                .unprobated_admitted
                .iter()
                .filter(|&(vid, &until_ep)| surviving_set.contains(vid) && self.epoch < until_ep)
                .count();
            let remaining_fault_bound = old_bft
                .max_faults
                .saturating_sub(ejected_proven_faults)
                .max(unprobated_surviving);

            let max_candidates = slots_available.min(eligible_queue.len());

            // C-13, R15-CRIT-05 & R16-CRIT-05: Strictly validate EVERY candidate_count (including 0!)
            // against ALL FIVE BFT + Shamir + BGW + Diversity invariants:
            // 1. Slow-churn admission cap (`candidate_count <= max_churn`),
            // 2. Strict old-committee majority (`surviving.len() > new_N / 2`),
            // 3. Strict anti-takeover fault bound (`worst_case_faults <= cand_bft.max_faults`),
            // 4. Shamir privacy (`cand_bft.shamir_threshold() > worst_case_faults`) and honest
            //    quorum intersection (`quorums_intersect_honestly`),
            // 5. Optional 4D `QuorumDiversityPolicy` validation on the candidate committee!
            let mut safe_admit_count: Option<usize> = None;
            let mut iter_size_err: Option<DynamicQuorumError> = None;
            let mut iter_div_err: Option<DynamicQuorumError> = None;
            let mut iter_fault_err: Option<DynamicQuorumError> = None;
            for candidate_count in 0..=max_candidates.min(max_churn) {
                let candidate_n = surviving.len().saturating_add(candidate_count);
                let cand_bft = match compute_bft_params(candidate_n) {
                    Ok(b) => b,
                    Err(e) => {
                        if candidate_count == 0 {
                            iter_size_err = Some(e);
                        }
                        continue;
                    }
                };
                let old_majority_holds = surviving.len() > candidate_n / 2;
                let worst_case_faults = remaining_fault_bound.saturating_add(candidate_count);
                let fault_bound_holds = worst_case_faults <= cand_bft.max_faults
                    && cand_bft.shamir_threshold() > worst_case_faults
                    && quorums_intersect_honestly(cand_bft, cand_bft.threshold, cand_bft.threshold);
                let diversity_res = if let Some(ref dp) = self.diversity_policy {
                    let mut cand_comm = surviving.clone();
                    cand_comm.extend_from_slice(&eligible_queue[..candidate_count]);
                    let profiles: Option<Vec<QuorumDiversityProfile>> = cand_comm
                        .iter()
                        .map(|vid| self.validator_profiles.get(vid).copied())
                        .collect();
                    match profiles {
                        Some(ps) => dp.validate(&ps, cand_bft),
                        None => Err(DynamicQuorumError::InvalidConfig(
                            "missing 4D diversity profile for candidate committee member",
                        )),
                    }
                } else {
                    Ok(())
                };
                if old_majority_holds && fault_bound_holds && diversity_res.is_ok() {
                    safe_admit_count = Some(candidate_count);
                } else if candidate_count == 0 {
                    if let Err(e) = diversity_res {
                        iter_div_err = Some(e);
                    } else if !fault_bound_holds || !old_majority_holds {
                        iter_fault_err = Some(DynamicQuorumError::ChurnLimitExceeded {
                            attempted: worst_case_faults,
                            max_allowed: cand_bft.max_faults,
                        });
                    }
                }
            }

            if let Some(admit_cnt) = safe_admit_count {
                chosen = Some((ejected_validators, surviving, admit_cnt));
                break;
            }
            last_size_err = iter_size_err;
            last_diversity_err = iter_div_err;
            last_fault_err = iter_fault_err;
        }

        let Some((ejected_validators, surviving, safe_admit_count)) = chosen else {
            if let Some(e) = last_diversity_err {
                return Err(e);
            }
            if let Some(e) = last_size_err {
                return Err(e);
            }
            if let Some(e) = last_fault_err {
                return Err(e);
            }
            return Err(DynamicQuorumError::InvalidCommitteeSize {
                size: self.committee.len().saturating_sub(max_proven_exec),
                min_required: MIN_BFT_COMMITTEE_SIZE,
            });
        };

        let admitted_validators: Vec<ValidatorId> = eligible_queue
            .iter()
            .copied()
            .take(safe_admit_count)
            .collect();

        let mut new_committee = surviving.clone();
        new_committee.extend_from_slice(&admitted_validators);
        new_committee.sort_unstable();

        let new_bft = compute_bft_params(new_committee.len())?;
        // Formally assert strict BFT + Shamir safety on the planned committee.
        if new_bft.threshold <= new_committee.len() / 2
            || new_committee.len() < 3 * new_bft.max_faults + 1
            || new_bft.threshold < 2 * new_bft.max_faults + 1
        {
            return Err(DynamicQuorumError::InvalidThreshold {
                threshold: new_bft.threshold,
                committee_size: new_committee.len(),
            });
        }
        Ok(EpochCommitteePlan {
            from_epoch: self.epoch,
            to_epoch,
            old_committee: self.committee.clone(),
            old_bft,
            reshare_quorum,
            ejected_validators,
            admitted_validators,
            new_committee,
            new_bft,
        })
    }

    /// Execute the epoch transition atomically using a consensus-finalized `EpochBeaconOutput::gamma`
    /// (H-10: zero local OS RNG divergence across validators, and filters ejected/scheduled-for-ejection
    /// Byzantine shares from `old_ledger` before resharing so 1 Byzantine share never deadlocks!).
    pub fn execute_epoch_transition_with_beacon(
        &mut self,
        old_ledger: &BTreeMap<AccountId, Vec<Share>>,
        consensus_beacon_gamma: u128,
    ) -> Result<EpochTransitionReceipt, DynamicQuorumError> {
        if consensus_beacon_gamma == 0 || consensus_beacon_gamma >= PRIME_P {
            return Err(DynamicQuorumError::NonCanonicalFieldElement(
                consensus_beacon_gamma,
            ));
        }
        let mut plan = self.plan_next_epoch_committee()?;
        let old_shamir_t = plan.old_bft.shamir_threshold();
        let new_shamir_t = plan.new_bft.shamir_threshold();

        // H-10 & H-26: Exclude ScheduledForEjection / Ejected validators AND localize any <= f
        // un-ejected Byzantine share corruptions via BGW unique decoding (`t_shamir = f + 1`,
        // leaving `2f` parity points!) BEFORE selecting the reshare quorum, so <= f Byzantine
        // share corruptions NEVER deadlock epoch resharing!
        let excluded_ejected: BTreeSet<ValidatorId> = self
            .statuses
            .iter()
            .filter_map(|(&vid, st)| match st {
                ValidatorStatus::ScheduledForEjection { .. } | ValidatorStatus::Ejected { .. } => {
                    Some(vid)
                }
                _ => None,
            })
            .collect();
        let mut suspected_byzantine: BTreeSet<ValidatorId> = BTreeSet::new();
        for shares in old_ledger.values() {
            let kept: Vec<Share> = shares
                .iter()
                .filter(|s| !excluded_ejected.contains(&s.x))
                .cloned()
                .collect();
            if kept.len() >= old_shamir_t {
                let rep = verify_committee_shares(&kept, old_shamir_t)?;
                if !rep.is_consistent {
                    if rep.suspected_validators.is_empty() {
                        return Err(DynamicQuorumError::InconsistentShares {
                            failing_checks: rep.failing_checks,
                            suspected_validators: rep.suspected_validators,
                        });
                    }
                    suspected_byzantine.extend(rep.suspected_validators);
                }
            }
        }
        if suspected_byzantine.len() > plan.old_bft.max_faults {
            return Err(DynamicQuorumError::InconsistentShares {
                failing_checks: suspected_byzantine.len(),
                suspected_validators: suspected_byzantine.into_iter().collect(),
            });
        }
        // If any localized Byzantine validator was in the default `plan.reshare_quorum`, replace
        // them cleanly from remaining honest Active committee members!
        if plan
            .reshare_quorum
            .iter()
            .any(|v| suspected_byzantine.contains(v))
        {
            let clean_active: Vec<ValidatorId> = self
                .committee
                .iter()
                .copied()
                .filter(|v| {
                    matches!(self.statuses.get(v), Some(ValidatorStatus::Active))
                        && !suspected_byzantine.contains(v)
                })
                .collect();
            if clean_active.len() < old_shamir_t {
                return Err(DynamicQuorumError::InsufficientQuorumForReshare {
                    remaining: clean_active.len(),
                    required: old_shamir_t,
                });
            }
            plan.reshare_quorum = clean_active[..old_shamir_t].to_vec();
        }
        let filtered_ledger: BTreeMap<AccountId, Vec<Share>> = old_ledger
            .iter()
            .map(|(&acct, shares)| {
                let kept: Vec<Share> = shares
                    .iter()
                    .filter(|s| {
                        !excluded_ejected.contains(&s.x) && !suspected_byzantine.contains(&s.x)
                    })
                    .cloned()
                    .collect();
                (acct, kept)
            })
            .collect();

        let reshare = redistribute_ledger_accounts(
            plan.to_epoch,
            &filtered_ledger,
            &plan.reshare_quorum,
            &plan.new_committee,
            new_shamir_t,
        )?;

        // Commit governance state only AFTER resharing & degree verification succeed 100%.
        for &ejected in &plan.ejected_validators {
            let reason = match self.statuses.get(&ejected) {
                Some(ValidatorStatus::ScheduledForEjection { reason }) => reason.clone(),
                _ => EjectionReason::Equivocation,
            };
            self.statuses.insert(
                ejected,
                ValidatorStatus::Ejected {
                    epoch: plan.to_epoch,
                    reason,
                },
            );
            self.missed_epoch_counts.remove(&ejected);
        }

        let admitted_set: BTreeSet<ValidatorId> = plan.admitted_validators.iter().copied().collect();
        self.admitted_queue.retain(|id| !admitted_set.contains(id));
        let probation_epochs = self
            .bond_policy
            .as_ref()
            .map_or(1u64, |bp| bp.outer_pool_probation_epochs.max(1));
        let probation_until = plan.to_epoch.saturating_add(probation_epochs);
        self.unprobated_admitted
            .retain(|vid, &mut until| !plan.ejected_validators.contains(vid) && plan.to_epoch < until);
        for &admitted in &plan.admitted_validators {
            self.statuses.insert(admitted, ValidatorStatus::Active);
            self.missed_epoch_counts.insert(admitted, 0);
            self.unprobated_admitted.insert(admitted, probation_until);
        }

        self.epoch = plan.to_epoch;
        self.committee = plan.new_committee.clone();
        self.pending_trials.clear();
        self.trial_endorsements.clear();

        // H-12: Automatically schedule every Berlekamp-Welch-localized Byzantine share corruptor
        // for `MpcSubShareFault` ejection and report them in `EpochTransitionReceipt` so
        // share corruptors can never evade slashing/ejection penalty-free!
        let detected_share_faults: Vec<ValidatorId> = suspected_byzantine.into_iter().collect();
        for &corruptor in &detected_share_faults {
            if self.committee.contains(&corruptor)
                && !matches!(
                    self.statuses.get(&corruptor),
                    Some(ValidatorStatus::Ejected { .. })
                )
            {
                self.statuses.insert(
                    corruptor,
                    ValidatorStatus::ScheduledForEjection {
                        reason: EjectionReason::MpcSubShareFault,
                    },
                );
            }
        }

        // H-10: Deterministic epoch beacon rotation driven strictly by consensus-finalized gamma!
        self.epoch_beacon = derive_next_epoch_beacon(
            add_mod(self.epoch_beacon, consensus_beacon_gamma),
            self.epoch,
            &self.committee,
        );

        Ok(EpochTransitionReceipt {
            plan,
            reshare,
            new_epoch_beacon: self.epoch_beacon,
            detected_share_faults,
        })
    }

    /// Execute the epoch transition atomically using deterministic state-derived beacon rotation
    /// (prefer [`Self::execute_epoch_transition_with_beacon`] when a finalized `EpochBeaconOutput`
    /// is available; never calls local OS RNG so all honest validators stay 100% deterministic, H-10).
    pub fn execute_epoch_transition(
        &mut self,
        old_ledger: &BTreeMap<AccountId, Vec<Share>>,
    ) -> Result<EpochTransitionReceipt, DynamicQuorumError> {
        let det_gamma = derive_next_epoch_beacon(
            self.epoch_beacon,
            self.epoch.saturating_add(1),
            &self.committee,
        );
        self.execute_epoch_transition_with_beacon(old_ledger, det_gamma)
    }

    fn is_active_member(&self, id: ValidatorId) -> bool {
        self.committee.contains(&id)
            && matches!(self.statuses.get(&id), Some(ValidatorStatus::Active))
    }
}

/// Derive a non-zero epoch randomness beacon in `F_(2^127 - 1)`.
fn derive_next_epoch_beacon(seed: u128, epoch: u64, committee: &[ValidatorId]) -> u128 {
    let mut elems = Vec::with_capacity(2 + committee.len());
    elems.push(epoch as u128);
    elems.push(committee.len() as u128);
    for &vid in committee {
        elems.push(vid as u128);
    }
    let mut r = reduce(seed);
    if r == 0 {
        r = 1;
    }
    let h = poly_universal_hash(r, DOMAIN_EPOCH_BEACON, &elems);
    if h == 0 { 1 } else { h }
}

// ============================================================================
// 3. Epoch State Checkpointing & Automatic History Pruning
// ============================================================================

/// A balance transfer applied inside a finalized block.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BalanceTransfer {
    pub from: AccountId,
    pub to: AccountId,
    pub amount: u128,
}

/// Cryptographically authenticated balance transfer for [`PrunedCheckpointLedger`] (MED-04).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthenticatedTransfer {
    pub transfer: BalanceTransfer,
    pub auth_proof: Vec<u8>,
}

/// Pluggable sender transfer authenticator returning a unique anti-replay nullifier (MED-04).
pub trait TransferAuthVerifier {
    fn verify_transfer(
        &self,
        tx: &BalanceTransfer,
        auth_proof: &[u8],
    ) -> Result<[u8; 32], &'static str>;
}

/// A finalized ledger block whose `body_bytes` will be pruned after `retention_epochs`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LedgerBlock {
    pub height: u64,
    pub epoch: u64,
    pub proposer: ValidatorId,
    pub prev_state_root: u128,
    pub state_root: u128,
    pub tx_count: u32,
    pub body_bytes: Vec<u8>,
}

/// One validator's Carter-Wegman authentication share over an epoch checkpoint.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckpointMacShare {
    pub validator_id: ValidatorId,
    pub cw_tag: u128,
}

/// Compact threshold-authenticated epoch checkpoint anchoring active balances & committee membership.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EpochCheckpoint {
    pub epoch: u64,
    pub start_height: u64,
    pub end_height: u64,
    pub prev_checkpoint_root: u128,
    /// Full 256-bit SHA3-256 digest of the previous checkpoint state root (C-10).
    pub prev_checkpoint_digest: [u8; 32],
    /// Public epoch-binding challenge scalar generated at checkpoint finalization.
    pub state_root_r: u128,
    /// Canonical field projection of `state_root_digest` in `F_(2^127 - 1)` (C-10).
    pub state_root: u128,
    /// Full 256-bit collision-resistant SHA3-256 Merkle commitment over active balances + committee (C-10).
    pub state_root_digest: [u8; 32],
    pub committee: Vec<ValidatorId>,
    pub threshold: usize,
    pub active_accounts: usize,
    /// At least `threshold` distinct committee validators authenticating this checkpoint via CW-MAC.
    pub threshold_macs: Vec<CheckpointMacShare>,
    /// External distributed BFT committee signatures authenticating this checkpoint (MED-04).
    pub quorum_signatures: Vec<crate::safety_finality::ValidatorVoteSig>,
}

impl EpochCheckpoint {
    /// Canonical field-element encoding of this checkpoint for threshold Carter-Wegman MACs.
    pub fn mac_payload(&self) -> Vec<u128> {
        let mut elems = Vec::with_capacity(16 + self.committee.len());
        elems.push(self.epoch as u128);
        elems.push(self.start_height as u128);
        elems.push(self.end_height as u128);
        elems.push(self.prev_checkpoint_root);
        for chunk in self.prev_checkpoint_digest.chunks_exact(8) {
            elems.push(u64::from_le_bytes(chunk.try_into().unwrap()) as u128);
        }
        elems.push(self.state_root_r);
        elems.push(self.state_root);
        for chunk in self.state_root_digest.chunks_exact(8) {
            elems.push(u64::from_le_bytes(chunk.try_into().unwrap()) as u128);
        }
        elems.push(self.threshold as u128);
        elems.push(self.active_accounts as u128);
        for &vid in &self.committee {
            elems.push(vid as u128);
        }
        elems
    }

    /// Domain-separated canonical bytes signed by external committee validators (MED-04, C-10).
    pub fn sign_bytes(&self) -> Vec<u8> {
        let payload = self.mac_payload();
        let mut out = Vec::with_capacity(92 + payload.len() * 16);
        out.extend_from_slice(b"VRNM_PRUNED_CHECKPOINT_V2");
        out.extend_from_slice(&self.prev_checkpoint_digest);
        out.extend_from_slice(&self.state_root_digest);
        out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        for elem in payload {
            out.extend_from_slice(&elem.to_le_bytes());
        }
        out
    }
}

/// Result returned when finalizing a block into `PrunedCheckpointLedger`.
#[derive(Debug, Clone)]
pub struct BlockFinalizationResult {
    pub height: u64,
    pub epoch: u64,
    pub state_root: u128,
    pub checkpoint_created: Option<EpochCheckpoint>,
    pub blocks_pruned_this_step: u64,
}

/// Live storage and pruning telemetry for `PrunedCheckpointLedger`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PruningMetrics {
    pub current_height: u64,
    pub completed_epochs: u64,
    pub pruned_blocks: u64,
    pub retained_blocks: usize,
    pub checkpoint_count: usize,
    pub active_account_count: usize,
    pub estimated_state_bytes: usize,
}

/// Project a 256-bit SHA3-256 digest canonically into `F_(2^127 - 1)` (C-10, M-22).
#[inline]
fn digest_to_field_elem(digest: &[u8; 32]) -> u128 {
    let lo = u128::from_le_bytes(digest[..16].try_into().expect("16 bytes"));
    let hi = u128::from_le_bytes(digest[16..].try_into().expect("16 bytes"));
    reduce(lo ^ hi)
}

/// Binary SHA3-256 Merkle root over domain-separated leaf hashes (C-10).
fn merkle_root_sha3(domain: &[u8], leaves: &[[u8; 32]]) -> [u8; 32] {
    if leaves.is_empty() {
        let mut h = crate::keccak::Sha3_256::new();
        h.update(domain);
        h.update(b"EMPTY");
        return h.finalize();
    }
    let mut level: Vec<[u8; 32]> = leaves.to_vec();
    let mut depth: u32 = 0;
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len().div_ceil(2));
        for pair in level.chunks(2) {
            let left = pair[0];
            let right = if pair.len() == 2 { pair[1] } else { pair[0] };
            let mut h = crate::keccak::Sha3_256::new();
            h.update(b"VRNM_DQ_MERKLE_NODE_V1");
            h.update(domain);
            h.update(&depth.to_le_bytes());
            h.update(&left);
            h.update(&right);
            next.push(h.finalize());
        }
        level = next;
        depth = depth.saturating_add(1);
    }
    level[0]
}

/// Compute a full 256-bit collision-resistant SHA3-256 Merkle state root over active balances +
/// committee membership (C-10: eliminates O(1) second-preimage balance forgery on public `r`).
#[allow(clippy::too_many_arguments)]
pub fn compute_checkpoint_state_root_digest(
    r: u128,
    epoch: u64,
    start_height: u64,
    end_height: u64,
    prev_checkpoint_root: u128,
    committee: &[ValidatorId],
    threshold: usize,
    active_balances: &BTreeMap<AccountId, u128>,
) -> [u8; 32] {
    let mut leaves = Vec::with_capacity(active_balances.len());
    for (&acct, &bal) in active_balances {
        let mut lh = crate::keccak::Sha3_256::new();
        lh.update(b"VRNM_DQ_ACCT_LEAF_V2");
        lh.update(&acct.to_le_bytes());
        lh.update(&reduce(bal).to_le_bytes());
        leaves.push(lh.finalize());
    }
    let balances_root = merkle_root_sha3(b"VRNM_DQ_BALANCES_TREE_V2", &leaves);

    let mut h = crate::keccak::Sha3_256::new();
    h.update(b"VRNM_DQ_CHECKPOINT_STATE_V2");
    h.update(&reduce(r).to_le_bytes());
    h.update(&epoch.to_le_bytes());
    h.update(&start_height.to_le_bytes());
    h.update(&end_height.to_le_bytes());
    h.update(&reduce(prev_checkpoint_root).to_le_bytes());
    h.update(&(threshold as u64).to_le_bytes());
    h.update(&(committee.len() as u64).to_le_bytes());
    for &vid in committee {
        h.update(&vid.to_le_bytes());
    }
    h.update(&(active_balances.len() as u64).to_le_bytes());
    h.update(&balances_root);
    h.finalize()
}

/// Compute a collision-resistant SHA3-256 Merkle state root projected into `F_(2^127 - 1)` (C-10).
#[allow(clippy::too_many_arguments)]
pub fn compute_checkpoint_state_root(
    r: u128,
    epoch: u64,
    start_height: u64,
    end_height: u64,
    prev_checkpoint_root: u128,
    committee: &[ValidatorId],
    threshold: usize,
    active_balances: &BTreeMap<AccountId, u128>,
) -> u128 {
    let digest = compute_checkpoint_state_root_digest(
        r,
        epoch,
        start_height,
        end_height,
        prev_checkpoint_root,
        committee,
        threshold,
        active_balances,
    );
    digest_to_field_elem(&digest)
}

/// Compute a full 256-bit collision-resistant SHA3-256 Merkle commitment over a secret-shared
/// account ledger without reconstructing secrets (C-10).
pub fn compute_secret_shared_ledger_root_digest(
    r: u128,
    epoch: u64,
    committee: &[ValidatorId],
    threshold: usize,
    ledger: &BTreeMap<AccountId, Vec<Share>>,
) -> [u8; 32] {
    let mut leaves = Vec::with_capacity(ledger.len());
    for (&acct, shares) in ledger {
        let mut lh = crate::keccak::Sha3_256::new();
        lh.update(b"VRNM_DQ_SS_LEAF_V2");
        lh.update(&acct.to_le_bytes());
        lh.update(&(shares.len() as u64).to_le_bytes());
        for s in shares {
            lh.update(&s.x.to_le_bytes());
            lh.update(&s.y().to_le_bytes());
        }
        leaves.push(lh.finalize());
    }
    let ledger_root = merkle_root_sha3(b"VRNM_DQ_SS_TREE_V2", &leaves);

    let mut h = crate::keccak::Sha3_256::new();
    h.update(b"VRNM_DQ_SECRET_LEDGER_V2");
    h.update(&reduce(r).to_le_bytes());
    h.update(&epoch.to_le_bytes());
    h.update(&(threshold as u64).to_le_bytes());
    h.update(&(committee.len() as u64).to_le_bytes());
    for &vid in committee {
        h.update(&vid.to_le_bytes());
    }
    h.update(&(ledger.len() as u64).to_le_bytes());
    h.update(&ledger_root);
    h.finalize()
}

/// Compute a collision-resistant SHA3-256 Merkle commitment over a secret-shared account ledger
/// projected into `F_(2^127 - 1)` (C-10).
pub fn compute_secret_shared_ledger_root(
    r: u128,
    epoch: u64,
    committee: &[ValidatorId],
    threshold: usize,
    ledger: &BTreeMap<AccountId, Vec<Share>>,
) -> u128 {
    let digest = compute_secret_shared_ledger_root_digest(r, epoch, committee, threshold, ledger);
    digest_to_field_elem(&digest)
}

/// Ledger maintaining active account state, threshold-authenticated epoch checkpoints,
/// and automatic pruning of historical block bodies older than `retention_epochs`.
pub struct PrunedCheckpointLedger {
    blocks_per_epoch: u64,
    retention_epochs: u64,
    current_height: u64,
    genesis_root: u128,
    genesis_digest: [u8; 32],
    last_state_root: u128,
    committee: Vec<ValidatorId>,
    bft: BftParams,
    active_balances: BTreeMap<AccountId, u128>,
    retained_blocks: BTreeMap<u64, LedgerBlock>,
    checkpoints: Vec<EpochCheckpoint>,
    /// Verifier-side one-time Carter-Wegman MAC keys per `(epoch, validator_id)`.
    /// Volatile-zeroized automatically on `Drop`.
    checkpoint_verifier_keys: BTreeMap<(u64, ValidatorId), CwMacKey>,
    /// Anti-replay nullifier set for authenticated balance transfers (MED-04).
    spent_transfer_nullifiers: BTreeSet<[u8; 32]>,
    pruned_blocks: u64,
}

impl fmt::Debug for PrunedCheckpointLedger {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PrunedCheckpointLedger")
            .field("blocks_per_epoch", &self.blocks_per_epoch)
            .field("retention_epochs", &self.retention_epochs)
            .field("current_height", &self.current_height)
            .field("committee", &self.committee)
            .field("active_accounts", &self.active_balances.len())
            .field("retained_blocks", &self.retained_blocks.len())
            .field("checkpoints", &self.checkpoints.len())
            .field("pruned_blocks", &self.pruned_blocks)
            .field("checkpoint_verifier_keys", &"[REDACTED]")
            .finish()
    }
}

impl PrunedCheckpointLedger {
    /// Create a new pruned checkpoint ledger.
    pub fn new(
        blocks_per_epoch: u64,
        retention_epochs: u64,
        mut initial_committee: Vec<ValidatorId>,
        initial_balances: BTreeMap<AccountId, u128>,
    ) -> Result<Self, DynamicQuorumError> {
        if blocks_per_epoch == 0 {
            return Err(DynamicQuorumError::InvalidConfig(
                "blocks_per_epoch must be >= 1",
            ));
        }
        let bft = compute_bft_params(initial_committee.len())?;
        validate_coordinates(&initial_committee)?;
        for &bal in initial_balances.values() {
            if bal >= PRIME_P {
                return Err(DynamicQuorumError::NonCanonicalFieldElement(bal));
            }
        }
        initial_committee.sort_unstable();

        // H-10: Deterministic genesis challenge scalar (ZERO local OS RNG divergence!).
        let genesis_r = derive_next_epoch_beacon(
            add_mod(DOMAIN_CHECKPOINT_MAC, blocks_per_epoch as u128),
            retention_epochs,
            &initial_committee,
        );
        let genesis_digest = compute_checkpoint_state_root_digest(
            genesis_r,
            0,
            0,
            0,
            0,
            &initial_committee,
            bft.threshold,
            &initial_balances,
        );
        let genesis_root = digest_to_field_elem(&genesis_digest);

        Ok(Self {
            blocks_per_epoch,
            retention_epochs,
            current_height: 0,
            genesis_root,
            genesis_digest,
            last_state_root: genesis_root,
            committee: initial_committee,
            bft,
            active_balances: initial_balances,
            retained_blocks: BTreeMap::new(),
            checkpoints: Vec::new(),
            checkpoint_verifier_keys: BTreeMap::new(),
            spent_transfer_nullifiers: BTreeSet::new(),
            pruned_blocks: 0,
        })
    }

    /// Update the active committee (e.g., after an epoch transition / resharing).
    pub fn update_committee(
        &mut self,
        mut new_committee: Vec<ValidatorId>,
    ) -> Result<BftParams, DynamicQuorumError> {
        let bft = compute_bft_params(new_committee.len())?;
        validate_coordinates(&new_committee)?;
        new_committee.sort_unstable();
        self.committee = new_committee;
        self.bft = bft;
        Ok(bft)
    }

    /// Compute the deterministic unsigned [`EpochCheckpoint`] for the next block if
    /// `self.current_height + 1` is an epoch boundary, allowing external committee validators to
    /// produce genuine distributed BFT attestations BEFORE calling [`Self::finalize_block_authenticated`]
    /// (MED-04).
    pub fn preview_next_checkpoint(
        &self,
        transfers: &[BalanceTransfer],
    ) -> Result<Option<EpochCheckpoint>, DynamicQuorumError> {
        let height = self
            .current_height
            .checked_add(1)
            .ok_or(DynamicQuorumError::InvalidConfig("block height overflow"))?;
        if height % self.blocks_per_epoch != 0 {
            return Ok(None);
        }
        let mut preview_balances = self.active_balances.clone();
        for tx in transfers {
            let from_bal = *preview_balances.get(&tx.from).unwrap_or(&0);
            if from_bal < tx.amount {
                return Err(DynamicQuorumError::InsufficientBalance {
                    account: tx.from,
                    available: from_bal,
                    requested: tx.amount,
                });
            }
            preview_balances.insert(tx.from, from_bal - tx.amount);
            let to_bal = *preview_balances.get(&tx.to).unwrap_or(&0);
            let new_to = to_bal
                .checked_add(tx.amount)
                .filter(|&v| v < PRIME_P)
                .ok_or(DynamicQuorumError::InvalidConfig(
                    "balance overflow modulo PRIME_P",
                ))?;
            preview_balances.insert(tx.to, new_to);
        }
        let epoch = (height - 1) / self.blocks_per_epoch;
        let start_height = epoch
            .checked_mul(self.blocks_per_epoch)
            .and_then(|v| v.checked_add(1))
            .ok_or(DynamicQuorumError::InvalidConfig(
                "checkpoint start_height overflow",
            ))?;
        let prev_checkpoint_root = self
            .checkpoints
            .last()
            .map(|c| c.state_root)
            .unwrap_or(self.genesis_root);
        let prev_checkpoint_digest = self
            .checkpoints
            .last()
            .map(|c| c.state_root_digest)
            .unwrap_or(self.genesis_digest);
        let state_root_r = derive_next_epoch_beacon(
            add_mod(prev_checkpoint_root, height as u128),
            epoch,
            &self.committee,
        );
        let cp_state_digest = compute_checkpoint_state_root_digest(
            state_root_r,
            epoch,
            start_height,
            height,
            prev_checkpoint_root,
            &self.committee,
            self.bft.threshold,
            &preview_balances,
        );
        let cp_state_root = digest_to_field_elem(&cp_state_digest);
        Ok(Some(EpochCheckpoint {
            epoch,
            start_height,
            end_height: height,
            prev_checkpoint_root,
            prev_checkpoint_digest,
            state_root_r,
            state_root: cp_state_root,
            state_root_digest: cp_state_digest,
            committee: self.committee.clone(),
            threshold: self.bft.threshold,
            active_accounts: preview_balances.len(),
            threshold_macs: Vec::new(),
            quorum_signatures: Vec::new(),
        }))
    }

    /// Finalize the next block with cryptographic sender authentication on every transfer AND
    /// external distributed committee signatures on epoch checkpoints (MED-04: zero unsigned
    /// transfers, zero self-generated local ephemeral MAC keys!).
    pub fn finalize_block_authenticated(
        &mut self,
        proposer: ValidatorId,
        transfers: &[AuthenticatedTransfer],
        body_bytes: Vec<u8>,
        tx_verifier: &dyn TransferAuthVerifier,
        checkpoint_sigs: &[crate::safety_finality::ValidatorVoteSig],
        committee_verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<BlockFinalizationResult, DynamicQuorumError> {
        if !self.committee.contains(&proposer) {
            return Err(DynamicQuorumError::ValidatorNotActive(proposer));
        }

        // MED-04: Cryptographically verify EVERY transfer + anti-replay nullifier BEFORE mutating state.
        let mut batch_nullifiers = BTreeSet::new();
        let mut staged: BTreeMap<AccountId, u128> = BTreeMap::new();
        for atx in transfers {
            let nullifier = tx_verifier
                .verify_transfer(&atx.transfer, &atx.auth_proof)
                .map_err(DynamicQuorumError::CheckpointVerificationFailed)?;
            if self.spent_transfer_nullifiers.contains(&nullifier)
                || !batch_nullifiers.insert(nullifier)
            {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "duplicate transfer auth nullifier (replay)",
                ));
            }
            let tx = &atx.transfer;
            let from_bal = *staged
                .entry(tx.from)
                .or_insert_with(|| *self.active_balances.get(&tx.from).unwrap_or(&0));
            if from_bal < tx.amount {
                return Err(DynamicQuorumError::InsufficientBalance {
                    account: tx.from,
                    available: from_bal,
                    requested: tx.amount,
                });
            }
            let new_from = from_bal - tx.amount;
            staged.insert(tx.from, new_from);

            let to_bal = *staged
                .entry(tx.to)
                .or_insert_with(|| *self.active_balances.get(&tx.to).unwrap_or(&0));
            let new_to = to_bal
                .checked_add(tx.amount)
                .filter(|&v| v < PRIME_P)
                .ok_or(DynamicQuorumError::InvalidConfig(
                    "balance overflow modulo PRIME_P",
                ))?;
            staged.insert(tx.to, new_to);
        }

        let height = self
            .current_height
            .checked_add(1)
            .ok_or(DynamicQuorumError::InvalidConfig("block height overflow"))?;
        let tx_count = u32::try_from(transfers.len())
            .map_err(|_| DynamicQuorumError::InvalidConfig("transfer count exceeds u32::MAX"))?;
        let epoch = (height - 1) / self.blocks_per_epoch;

        // Pre-verify external committee checkpoint quorum signatures BEFORE committing any state!
        let verified_checkpoint = if height % self.blocks_per_epoch == 0 {
            let start_height = epoch
                .checked_mul(self.blocks_per_epoch)
                .and_then(|v| v.checked_add(1))
                .ok_or(DynamicQuorumError::InvalidConfig(
                    "checkpoint start_height overflow",
                ))?;
            let end_height = height;
            let prev_checkpoint_root = self
                .checkpoints
                .last()
                .map(|c| c.state_root)
                .unwrap_or(self.genesis_root);
            let prev_checkpoint_digest = self
                .checkpoints
                .last()
                .map(|c| c.state_root_digest)
                .unwrap_or(self.genesis_digest);
            let mut next_balances = self.active_balances.clone();
            for (&acct, &bal) in &staged {
                next_balances.insert(acct, bal);
            }
            let state_root_r = derive_next_epoch_beacon(
                add_mod(prev_checkpoint_root, end_height as u128),
                epoch,
                &self.committee,
            );
            let cp_state_digest = compute_checkpoint_state_root_digest(
                state_root_r,
                epoch,
                start_height,
                end_height,
                prev_checkpoint_root,
                &self.committee,
                self.bft.threshold,
                &next_balances,
            );
            let cp_state_root = digest_to_field_elem(&cp_state_digest);
            let mut checkpoint = EpochCheckpoint {
                epoch,
                start_height,
                end_height,
                prev_checkpoint_root,
                prev_checkpoint_digest,
                state_root_r,
                state_root: cp_state_root,
                state_root_digest: cp_state_digest,
                committee: self.committee.clone(),
                threshold: self.bft.threshold,
                active_accounts: next_balances.len(),
                threshold_macs: Vec::new(),
                quorum_signatures: Vec::new(),
            };
            // M-06: Bound checkpoint_sigs to committee size and reject duplicates BEFORE running WOTS+.
            if checkpoint_sigs.len() > self.committee.len() {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "M-06: checkpoint_sigs exceeds active committee size",
                ));
            }
            let msg = checkpoint.sign_bytes();
            let mut seen_signers = BTreeSet::new();
            let mut valid_signers = BTreeSet::new();
            let mut kept_sigs = Vec::with_capacity(self.bft.threshold);
            for sig in checkpoint_sigs {
                if !seen_signers.insert(sig.validator_id) {
                    return Err(DynamicQuorumError::CheckpointVerificationFailed(
                        "M-06: duplicate validator_id in checkpoint_sigs",
                    ));
                }
                if !self.committee.contains(&sig.validator_id) {
                    continue;
                }
                // H-13: Global epoch checkpoints must use non-repudiable public WOTS+ verification
                // so Hybrid-Dual mode does not break historical checkpoint sync!
                if committee_verifier.verify_validator_vote_non_repudiable(
                    sig.validator_id,
                    &msg,
                    sig,
                ) {
                    valid_signers.insert(sig.validator_id);
                    kept_sigs.push(sig.clone());
                }
            }
            if valid_signers.len() < self.bft.threshold {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "MED-04: epoch checkpoint lacks external >= threshold committee signatures",
                ));
            }
            checkpoint.quorum_signatures = kept_sigs;
            // H-13: Populate per-signer CW-MAC seals after external quorum WOTS+ verification
            // passes so `verify_checkpoint_chain(&self)` genuinely verifies every finalized epoch!
            let payload = checkpoint.mac_payload();
            let mut threshold_macs = Vec::with_capacity(valid_signers.len());
            let mut pending_mac_keys = Vec::with_capacity(valid_signers.len());
            for &vid in &valid_signers {
                let (signer_key, verifier_key) = CwMacKey::generate_pair();
                let cw_tag = signer_key.mac_elems(DOMAIN_CHECKPOINT_MAC, &payload);
                threshold_macs.push(CheckpointMacShare {
                    validator_id: vid,
                    cw_tag,
                });
                pending_mac_keys.push(((epoch, vid), verifier_key));
            }
            checkpoint.threshold_macs = threshold_macs;
            Some((checkpoint, pending_mac_keys))
        } else {
            None
        };

        // Commit staged balances & spent nullifiers atomically after ALL checks pass.
        for (acct, bal) in staged {
            self.active_balances.insert(acct, bal);
        }
        for nf in batch_nullifiers {
            self.spent_transfer_nullifiers.insert(nf);
        }

        let prev_state_root = self.last_state_root;
        let mut block_hasher = crate::keccak::Sha3_256::new();
        block_hasher.update(b"VRNM_PRUNED_BLOCK_STATE_V2");
        block_hasher.update(&DOMAIN_BLOCK_STATE_ROOT.to_le_bytes());
        block_hasher.update(&prev_state_root.to_le_bytes());
        block_hasher.update(&height.to_le_bytes());
        block_hasher.update(&epoch.to_le_bytes());
        block_hasher.update(&proposer.to_le_bytes());
        block_hasher.update(&(transfers.len() as u64).to_le_bytes());
        block_hasher.update(&(self.active_balances.len() as u64).to_le_bytes());
        block_hasher.update(&(body_bytes.len() as u64).to_le_bytes());
        block_hasher.update(&body_bytes);
        let digest = block_hasher.finalize();
        let raw_lo = u128::from_le_bytes(digest[0..16].try_into().unwrap());
        let raw_hi = u128::from_le_bytes(digest[16..32].try_into().unwrap());
        let state_root = reduce(raw_lo ^ raw_hi);

        let block = LedgerBlock {
            height,
            epoch,
            proposer,
            prev_state_root,
            state_root,
            tx_count,
            body_bytes,
        };
        self.retained_blocks.insert(height, block);
        self.current_height = height;
        self.last_state_root = state_root;

        let mut checkpoint_created = None;
        let mut blocks_pruned_this_step = 0u64;
        if let Some((checkpoint, pending_mac_keys)) = verified_checkpoint {
            for (k, verifier_key) in pending_mac_keys {
                self.checkpoint_verifier_keys.insert(k, verifier_key);
            }
            self.checkpoints.push(checkpoint.clone());
            checkpoint_created = Some(checkpoint);
            let cutoff_epoch = epoch.saturating_add(1).saturating_sub(self.retention_epochs);
            let expired_heights: Vec<u64> = self
                .retained_blocks
                .iter()
                .filter(|(_, blk)| blk.epoch < cutoff_epoch)
                .map(|(&h, _)| h)
                .collect();
            for h in expired_heights {
                self.retained_blocks.remove(&h);
                blocks_pruned_this_step = blocks_pruned_this_step.saturating_add(1);
            }
            self.pruned_blocks = self.pruned_blocks.saturating_add(blocks_pruned_this_step);
        }

        Ok(BlockFinalizationResult {
            height,
            epoch,
            state_root,
            checkpoint_created,
            blocks_pruned_this_step,
        })
    }

    /// Legacy unauthenticated block entrypoint: fails closed on any non-empty transfer batch or
    /// epoch checkpoint boundary (MED-04: use [`Self::finalize_block_authenticated`]!).
    pub fn finalize_block(
        &mut self,
        proposer: ValidatorId,
        transfers: &[BalanceTransfer],
        body_bytes: Vec<u8>,
    ) -> Result<BlockFinalizationResult, DynamicQuorumError> {
        if !transfers.is_empty() {
            return Err(DynamicQuorumError::CheckpointVerificationFailed(
                "MED-04: unauthenticated BalanceTransfer rejected; use finalize_block_authenticated",
            ));
        }
        let next_height = self
            .current_height
            .checked_add(1)
            .ok_or(DynamicQuorumError::InvalidConfig("block height overflow"))?;
        if next_height % self.blocks_per_epoch == 0 {
            return Err(DynamicQuorumError::CheckpointVerificationFailed(
                "MED-04: epoch checkpoint requires external committee signatures via finalize_block_authenticated",
            ));
        }
        struct NoopTxVerifier;
        impl TransferAuthVerifier for NoopTxVerifier {
            fn verify_transfer(
                &self,
                _tx: &BalanceTransfer,
                _auth_proof: &[u8],
            ) -> Result<[u8; 32], &'static str> {
                Err("no transfers permitted")
            }
        }
        let empty_auth = crate::safety_finality::ValidatorAuthRegistry::new();
        self.finalize_block_authenticated(
            proposer,
            &[],
            body_bytes,
            &NoopTxVerifier,
            &[],
            &empty_auth,
        )
    }

    /// Read an active account's current balance.
    pub fn balance_of(&self, account: AccountId) -> u128 {
        *self.active_balances.get(&account).unwrap_or(&0)
    }

    /// Immutable view of all active balances.
    pub fn active_balances(&self) -> &BTreeMap<AccountId, u128> {
        &self.active_balances
    }

    /// Immutable view of retained (non-pruned) blocks.
    pub fn retained_blocks(&self) -> &BTreeMap<u64, LedgerBlock> {
        &self.retained_blocks
    }

    /// Immutable view of the compact epoch checkpoint chain.
    pub fn checkpoints(&self) -> &[EpochCheckpoint] {
        &self.checkpoints
    }

    /// Verify the entire checkpoint chain from genesis to tip using external committee
    /// `ConsensusAuthVerifier` (MED-04: verifies genuine distributed committee signatures!).
    pub fn verify_checkpoint_chain_with_verifier(
        &self,
        committee_verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<(), DynamicQuorumError> {
        let mut expected_prev_root = self.genesis_root;
        let mut expected_prev_digest = self.genesis_digest;
        for (idx, cp) in self.checkpoints.iter().enumerate() {
            let expected_epoch = idx as u64;
            if cp.epoch != expected_epoch {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "non-sequential checkpoint epoch",
                ));
            }
            let expected_start = expected_epoch
                .checked_mul(self.blocks_per_epoch)
                .and_then(|v| v.checked_add(1))
                .ok_or(DynamicQuorumError::CheckpointVerificationFailed(
                    "checkpoint start height overflow",
                ))?;
            let expected_end = expected_epoch
                .checked_add(1)
                .and_then(|e| e.checked_mul(self.blocks_per_epoch))
                .ok_or(DynamicQuorumError::CheckpointVerificationFailed(
                    "checkpoint end height overflow",
                ))?;
            if cp.start_height != expected_start || cp.end_height != expected_end {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "checkpoint height span mismatch",
                ));
            }
            if cp.prev_checkpoint_root >= PRIME_P
                || cp.state_root_r >= PRIME_P
                || cp.state_root >= PRIME_P
            {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "non-canonical field element in checkpoint",
                ));
            }
            if cp.prev_checkpoint_root != expected_prev_root
                || !crate::keccak::ct_eq_32(&cp.prev_checkpoint_digest, &expected_prev_digest)
                || cp.state_root != digest_to_field_elem(&cp.state_root_digest)
            {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "broken checkpoint chain link",
                ));
            }
            validate_coordinates(&cp.committee)?;
            let bft = compute_bft_params(cp.committee.len())?;
            if cp.threshold < bft.threshold || cp.threshold > cp.committee.len() {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "checkpoint threshold below BFT safety bound",
                ));
            }

            // M-06: Bound quorum_signatures to committee size and reject duplicates BEFORE WOTS+.
            if cp.quorum_signatures.len() > cp.committee.len() {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "M-06: checkpoint quorum_signatures exceeds epoch committee size",
                ));
            }
            let msg = cp.sign_bytes();
            let mut seen_signers = BTreeSet::new();
            let mut valid_signers = BTreeSet::new();
            for sig in &cp.quorum_signatures {
                if !seen_signers.insert(sig.validator_id) {
                    return Err(DynamicQuorumError::CheckpointVerificationFailed(
                        "M-06: duplicate validator_id in checkpoint quorum_signatures",
                    ));
                }
                if !cp.committee.contains(&sig.validator_id) {
                    return Err(DynamicQuorumError::CheckpointVerificationFailed(
                        "checkpoint quorum signer not in epoch committee",
                    ));
                }
                // H-13: Use non-repudiable public WOTS+ verification so historical checkpoint
                // verification succeeds in Hybrid-Dual mode without historical pairwise IT shares.
                if committee_verifier.verify_validator_vote_non_repudiable(
                    sig.validator_id,
                    &msg,
                    sig,
                ) {
                    valid_signers.insert(sig.validator_id);
                }
            }
            if valid_signers.len() < cp.threshold {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "insufficient valid external committee signatures on checkpoint",
                ));
            }

            expected_prev_root = cp.state_root;
            expected_prev_digest = cp.state_root_digest;
        }
        Ok(())
    }

    /// Verify the entire checkpoint chain from genesis to tip, including:
    /// - Contiguous epoch numbers and block height ranges
    /// - Cryptographic chaining (`prev_checkpoint_root == prior.state_root` & 256-bit digest)
    /// - Valid BFT threshold and distinct committee validator signers
    /// - Constant-time Carter-Wegman MAC verification on all `>= threshold` validator shares
    pub fn verify_checkpoint_chain(&self) -> Result<(), DynamicQuorumError> {
        let mut expected_prev_root = self.genesis_root;
        let mut expected_prev_digest = self.genesis_digest;
        for (idx, cp) in self.checkpoints.iter().enumerate() {
            let expected_epoch = idx as u64;
            if cp.epoch != expected_epoch {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "non-sequential checkpoint epoch",
                ));
            }
            let expected_start = expected_epoch
                .checked_mul(self.blocks_per_epoch)
                .and_then(|v| v.checked_add(1))
                .ok_or(DynamicQuorumError::CheckpointVerificationFailed(
                    "checkpoint start height overflow",
                ))?;
            let expected_end = expected_epoch
                .checked_add(1)
                .and_then(|e| e.checked_mul(self.blocks_per_epoch))
                .ok_or(DynamicQuorumError::CheckpointVerificationFailed(
                    "checkpoint end height overflow",
                ))?;
            if cp.start_height != expected_start || cp.end_height != expected_end {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "checkpoint height span mismatch",
                ));
            }
            if cp.prev_checkpoint_root >= PRIME_P
                || cp.state_root_r >= PRIME_P
                || cp.state_root >= PRIME_P
            {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "non-canonical field element in checkpoint",
                ));
            }
            if cp.prev_checkpoint_root != expected_prev_root
                || !crate::keccak::ct_eq_32(&cp.prev_checkpoint_digest, &expected_prev_digest)
                || cp.state_root != digest_to_field_elem(&cp.state_root_digest)
            {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "broken checkpoint chain link",
                ));
            }
            validate_coordinates(&cp.committee)?;
            let bft = compute_bft_params(cp.committee.len())?;
            if cp.threshold < bft.threshold || cp.threshold > cp.committee.len() {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "checkpoint threshold below BFT safety bound",
                ));
            }

            if cp.threshold_macs.len() > cp.committee.len()
                || cp.quorum_signatures.len() > cp.committee.len()
            {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "checkpoint signatures or MACs exceed epoch committee size",
                ));
            }
            let payload = cp.mac_payload();
            let mut seen_mac_signers = BTreeSet::new();
            let mut valid_signers = BTreeSet::new();
            for mac_share in &cp.threshold_macs {
                if !seen_mac_signers.insert(mac_share.validator_id) {
                    return Err(DynamicQuorumError::CheckpointVerificationFailed(
                        "duplicate validator_id in checkpoint threshold_macs",
                    ));
                }
                if !cp.committee.contains(&mac_share.validator_id) {
                    return Err(DynamicQuorumError::CheckpointVerificationFailed(
                        "checkpoint MAC signer not in epoch committee",
                    ));
                }
                let verifier_key = self
                    .checkpoint_verifier_keys
                    .get(&(cp.epoch, mac_share.validator_id))
                    .ok_or(DynamicQuorumError::CheckpointVerificationFailed(
                        "missing verifier MAC key for checkpoint signer",
                    ))?;
                verifier_key.verify_elems_ref(
                    DOMAIN_CHECKPOINT_MAC,
                    &payload,
                    mac_share.cw_tag,
                    "epoch_checkpoint",
                )?;
                valid_signers.insert(mac_share.validator_id);
            }
            if valid_signers.len() < cp.threshold {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "insufficient valid threshold MAC shares on checkpoint",
                ));
            }
            let mut sig_signers = BTreeSet::new();
            for sig in &cp.quorum_signatures {
                if !sig_signers.insert(sig.validator_id)
                    || !cp.committee.contains(&sig.validator_id)
                    || sig.ots_sig_bytes.is_empty()
                {
                    return Err(DynamicQuorumError::CheckpointVerificationFailed(
                        "invalid or duplicate quorum_signatures entry on checkpoint",
                    ));
                }
            }
            if sig_signers.len() < cp.threshold {
                return Err(DynamicQuorumError::CheckpointVerificationFailed(
                    "insufficient quorum_signatures on checkpoint",
                ));
            }

            expected_prev_root = cp.state_root;
            expected_prev_digest = cp.state_root_digest;
        }
        Ok(())
    }

    /// Recompute the 256-bit SHA3-256 Merkle state root from live `active_balances` + active
    /// `committee` and verify exact equality against the latest epoch checkpoint (C-10).
    pub fn verify_active_state_against_latest_checkpoint(&self) -> Result<(), DynamicQuorumError> {
        let latest = self.checkpoints.last().ok_or(
            DynamicQuorumError::CheckpointVerificationFailed("no checkpoints finalized yet"),
        )?;
        let recomputed_digest = compute_checkpoint_state_root_digest(
            latest.state_root_r,
            latest.epoch,
            latest.start_height,
            latest.end_height,
            latest.prev_checkpoint_root,
            &latest.committee,
            latest.threshold,
            &self.active_balances,
        );
        let recomputed = digest_to_field_elem(&recomputed_digest);
        if !crate::keccak::ct_eq_32(&recomputed_digest, &latest.state_root_digest)
            || recomputed != latest.state_root
        {
            return Err(DynamicQuorumError::CheckpointVerificationFailed(
                "live active state root does not match latest checkpoint",
            ));
        }
        Ok(())
    }

    /// Report live pruning telemetry and estimated steady-state disk footprint in bytes.
    pub fn metrics(&self) -> PruningMetrics {
        // Active state: ~40 bytes per (AccountId, u128) B-tree entry.
        let active_state_bytes = self.active_balances.len().saturating_mul(40);
        // Retained blocks: 72-byte header + full body payload.
        let retained_blocks_bytes: usize = self
            .retained_blocks
            .values()
            .fold(0usize, |acc, b| {
                acc.saturating_add(72usize.saturating_add(b.body_bytes.len()))
            });
        // Compact checkpoints: 96-byte fixed metadata + 8 B per committee member + 24 B per MAC share.
        let checkpoints_bytes: usize = self.checkpoints.iter().fold(0usize, |acc, cp| {
            let entry = 96usize
                .saturating_add(cp.committee.len().saturating_mul(8))
                .saturating_add(cp.threshold_macs.len().saturating_mul(24));
            acc.saturating_add(entry)
        });

        PruningMetrics {
            current_height: self.current_height,
            completed_epochs: self.checkpoints.len() as u64,
            pruned_blocks: self.pruned_blocks,
            retained_blocks: self.retained_blocks.len(),
            checkpoint_count: self.checkpoints.len(),
            active_account_count: self.active_balances.len(),
            estimated_state_bytes: active_state_bytes
                .saturating_add(retained_blocks_bytes)
                .saturating_add(checkpoints_bytes),
        }
    }
}

// ============================================================================
// Comprehensive Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bft_threshold_adaptation() {
        assert!(compute_bft_params(3).is_err());

        let p4 = compute_bft_params(4).unwrap();
        assert_eq!(p4, BftParams { committee_size: 4, max_faults: 1, threshold: 3 });

        let p7 = compute_bft_params(7).unwrap();
        assert_eq!(p7, BftParams { committee_size: 7, max_faults: 2, threshold: 5 });

        let p10 = compute_bft_params(10).unwrap();
        assert_eq!(p10, BftParams { committee_size: 10, max_faults: 3, threshold: 7 });
    }

    #[test]
    fn test_redacted_debug_never_leaks_secrets() {
        let secret_val = 0x1234_5678_9ABC_DEF0_1122_3344_5566_7788u128 & PRIME_P;
        let share = Share::new(1, secret_val).unwrap();
        let share_dbg = format!("{share:?}");
        assert!(share_dbg.contains("[REDACTED]"));
        assert!(!share_dbg.contains(&secret_val.to_string()));

        let (k1, _k2) = PairwiseOtpKey::generate_pair();
        let key_dbg = format!("{k1:?}");
        assert!(key_dbg.contains("[REDACTED]"));

        let (bk1, _bk2) = BatchOtpKey::generate_pair(4);
        let bkey_dbg = format!("{bk1:?}");
        assert!(bkey_dbg.contains("[REDACTED]"));

        let sub = SubSharePlaintext::new(1, 2, 42, secret_val);
        let sub_dbg = format!("{sub:?}");
        assert!(sub_dbg.contains("[REDACTED]"));
        assert!(!sub_dbg.contains(&secret_val.to_string()));
    }

    #[test]
    fn test_live_committee_scaling_4_to_7() {
        // 64 secret-shared user balances on initial (t=3, N=4) committee {1, 2, 3, 4}
        let old_committee = vec![1, 2, 3, 4];
        let old_bft = compute_bft_params(old_committee.len()).unwrap();
        assert_eq!(old_bft.threshold, 3);

        let new_committee = vec![1, 2, 3, 4, 5, 6, 7];
        let new_bft = compute_bft_params(new_committee.len()).unwrap();
        assert_eq!(new_bft.threshold, 5);

        let mut true_balances: BTreeMap<AccountId, u128> = BTreeMap::new();
        let mut old_ledger: BTreeMap<AccountId, Vec<Share>> = BTreeMap::new();

        for acct in 1..=64u64 {
            let bal = (acct as u128) * 1_000_000_007 + 99_991;
            true_balances.insert(acct, bal);
            let shares = split_secret(bal, old_bft.threshold, &old_committee).unwrap();
            assert!(verify_committee_shares(&shares, old_bft.threshold).unwrap().is_consistent);
            old_ledger.insert(acct, shares);
        }

        // Honest quorum of 3 old validators {1, 2, 3} redistributes to 7 new validators (t'=5, N'=7).
        let old_quorum = vec![1, 2, 3];
        let result = redistribute_ledger_accounts(
            1,
            &old_ledger,
            &old_quorum,
            &new_committee,
            new_bft.threshold,
        )
        .expect("4 -> 7 batch redistribution must succeed");

        assert_eq!(result.verified_accounts, 64);
        assert_eq!(result.new_threshold, 5);
        assert_eq!(result.envelopes_processed, 3 * 7);
        assert!(result.otp_bytes_consumed > 0);

        // 1. Verify EVERY single balance reconstructs identically from ANY 5-of-7 new shares!
        let five_of_seven_subsets = generate_combinations(7, 5, 25); // C(7,5) = 21 total subsets!
        assert_eq!(five_of_seven_subsets.len(), 21);

        for (&acct, &expected_bal) in &true_balances {
            let new_shares = &result.redistributed_accounts[&acct];
            assert_eq!(new_shares.len(), 7);
            assert!(verify_committee_shares(new_shares, 5).unwrap().is_consistent);

            for subset in &five_of_seven_subsets {
                let picked: Vec<Share> = subset.iter().map(|&i| new_shares[i].clone()).collect();
                let recovered = reconstruct_secret(&picked, 5).unwrap();
                assert_eq!(
                    recovered, expected_bal,
                    "account {acct} failed exact reconstruction on subset {subset:?}"
                );
            }

            // 2. Any 4-of-7 new shares yield garbage (not equal to the true balance)!
            let four_shares: Vec<Share> = new_shares[0..4].to_vec();
            let under_threshold_val = interpolate_at_zero(&four_shares).unwrap();
            assert_ne!(
                under_threshold_val, expected_bal,
                "4-of-7 shares unexpectedly reconstructed account {acct}"
            );

            // 3. Mixing old shares with new shares yields garbage!
            let old_shares = &old_ledger[&acct];
            let mixed_5 = vec![
                old_shares[0].clone(), // old V1
                old_shares[1].clone(), // old V2
                new_shares[2].clone(), // new V3
                new_shares[4].clone(), // new V5
                new_shares[6].clone(), // new V7
            ];
            let mixed_recovered = reconstruct_secret(&mixed_5, 5).unwrap();
            assert_ne!(
                mixed_recovered, expected_bal,
                "mixing old + new shares unexpectedly reconstructed account {acct}"
            );
            // Consistency check also flags mixed old+new shares as inconsistent!
            let mixed_all = vec![
                old_shares[0].clone(),
                new_shares[1].clone(),
                new_shares[2].clone(),
                new_shares[3].clone(),
                new_shares[4].clone(),
                new_shares[5].clone(),
                new_shares[6].clone(),
            ];
            let mixed_report = verify_committee_shares(&mixed_all, 5).unwrap();
            assert!(!mixed_report.is_consistent);
            assert_eq!(mixed_report.suspected_validators, vec![1]);
        }

        println!(
            "[PASS] 4 -> 7 live scaling: 64 accounts verified across all 21 5-of-7 subsets, \
             4-of-7 yields garbage, mixed old+new yields garbage ({} OTP bytes consumed)",
            result.otp_bytes_consumed
        );
    }

    #[test]
    fn test_byzantine_fault_replacement_4_to_4_zero_admin() {
        // Initial committee {V1, V2, V3, V4} (representing V0..V3 with non-zero x-coords 1..=4).
        // Compromised validator is V4 (4th seat); verified candidate is V5.
        let mut manager = DynamicCommitteeManager::new(vec![1, 2, 3, 4], 2, 10).unwrap();
        assert_eq!(manager.bft_params(), BftParams { committee_size: 4, max_faults: 1, threshold: 3 });

        // Secret-share 32 user balances across {1, 2, 3, 4}.
        let mut true_balances = BTreeMap::new();
        let mut ledger = BTreeMap::new();
        for acct in 100..132u64 {
            let bal = (acct as u128) * 555_555 + 12_345;
            true_balances.insert(acct, bal);
            ledger.insert(
                acct,
                split_secret(bal, manager.bft_params().shamir_threshold(), manager.committee()).unwrap(),
            );
        }

        // Capture compromised V4's stolen old shares before ejection.
        let stolen_v4_shares: BTreeMap<AccountId, Share> = ledger
            .iter()
            .map(|(&acct, shares)| (acct, shares.iter().find(|s| s.x == 4).unwrap().clone()))
            .collect();

        // Step 0: Register candidate keys & bonds for H-25 authenticated trials.
        let mut auth = crate::safety_finality::ValidatorAuthRegistry::new();
        let mut sign_keys = std::collections::BTreeMap::new();
        for vid in [1u64, 2, 3, 4, 5, 99] {
            let mut seed = [0u8; 32];
            seed[0] = (vid + 10) as u8;
            let k = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(vid, seed, 4);
            auth.register_public_key(k.public_key());
            sign_keys.insert(vid, k);
        }
        manager.register_bonded_candidate(5).unwrap();
        manager.register_bonded_candidate(99).unwrap();

        // Step 1: Reject a bad Proof-of-Pad candidate (QBER > 0.11).
        let bad_trial = CandidateTrial::generate_passing(
            99,
            1,
            manager.epoch_beacon(),
            0.5,
            0.15, // QBER too high!
            2 * 1024 * 1024,
        );
        let bad_sig = sign_keys[&99].sign_message(&bad_trial.sign_bytes());
        assert!(manager.submit_candidate_trial(bad_trial, &bad_sig, &auth).is_err());

        // Step 2: Candidate V5 submits a valid authenticated Proof-of-Pad trial.
        let good_trial = CandidateTrial::generate_passing(
            5,
            1,
            manager.epoch_beacon(),
            0.42,
            0.045,
            4 * 1024 * 1024,
        );
        let good_sig = sign_keys[&5].sign_message(&good_trial.sign_bytes());
        let digest = manager.submit_candidate_trial(good_trial, &good_sig, &auth).unwrap();

        // Step 3: Quorum of 3 honest active validators {1, 2, 3} endorse V5 using one-time CW-MACs.
        for (idx, &endorser) in [1u64, 2, 3].iter().enumerate() {
            let (s_key, v_key) = CwMacKey::generate_pair();
            let endorsement = TrialEndorsement::sign(endorser, 5, 1, digest, s_key);
            let admitted = manager.record_trial_endorsement(endorsement, v_key).unwrap();
            assert_eq!(admitted, idx == 2, "candidate must be admitted on the 3rd endorsement");
        }
        assert_eq!(manager.admitted_candidates(), &[5]);

        // Step 4: Quorum {1, 2, 3} slashes & schedules compromised V4 with signed attestations (M-14).
        let eject_msg = DynamicCommitteeManager::ejection_attestation_sign_bytes(
            manager.epoch(),
            4,
            &EjectionReason::Equivocation,
        );
        let attestations: Vec<_> = [1u64, 2, 3]
            .iter()
            .map(|&v| sign_keys[&v].sign_message(&eject_msg))
            .collect();
        manager
            .slash_and_schedule_ejection(4, EjectionReason::Equivocation, &attestations, &auth)
            .unwrap();

        // Step 5: Execute atomic epoch transition + zero-reconstruction redistribution {1,2,3} -> {1,2,3,5}.
        let receipt = manager.execute_epoch_transition(&ledger).unwrap();
        assert_eq!(receipt.plan.ejected_validators, vec![4]);
        assert_eq!(receipt.plan.admitted_validators, vec![5]);
        assert_eq!(receipt.plan.new_committee, vec![1, 2, 3, 5]);
        assert_eq!(receipt.plan.new_bft.threshold, 3);
        assert_eq!(receipt.plan.new_bft.shamir_threshold(), 2);
        assert_eq!(manager.committee(), &[1, 2, 3, 5]);
        assert_eq!(manager.epoch(), 1);
        assert!(matches!(
            manager.validator_status(4),
            Some(ValidatorStatus::Ejected { epoch: 1, reason: EjectionReason::Equivocation })
        ));

        // Step 6: Verify all 32 balances reconstruct identically on {1, 2, 3, 5} at BGW t=2, while V4's old shares are worthless!
        let new_ledger = &receipt.reshare.redistributed_accounts;
        for (&acct, &expected_bal) in &true_balances {
            let new_shares = &new_ledger[&acct];
            assert_eq!(new_shares.len(), 4);
            assert!(verify_committee_shares(new_shares, 2).unwrap().is_consistent);

            // Any 2-of-4 (BGW t = f + 1 = 2) from {1, 2, 3, 5} recovers exact balance.
            for combo in generate_combinations(4, 2, 10) {
                let picked: Vec<Share> = combo.iter().map(|&i| new_shares[i].clone()).collect();
                assert_eq!(reconstruct_secret(&picked, 2).unwrap(), expected_bal);
            }

            // V4 combining its stolen old share with 1 new share gets pure garbage!
            let forged_attempt = vec![
                stolen_v4_shares[&acct].clone(),
                new_shares[0].clone(),
            ];
            let bogus = reconstruct_secret(&forged_attempt, 2).unwrap();
            assert_ne!(
                bogus, expected_bal,
                "ejected V4's old share must be completely incompatible with new epoch shares"
            );
        }

        println!(
            "[PASS] 4 -> 4 Byzantine replacement: V4 ejected, V5 admitted via zero-admin Proof-of-Pad + quorum, \
             32 accounts exact on {{1,2,3,5}}, V4 stolen shares worthless"
        );
    }

    #[test]
    fn test_tampered_subshare_and_mac_detection() {
        let old_committee = vec![1, 2, 3, 4];
        let new_committee = vec![1, 2, 3, 4, 5, 6, 7];
        let old_quorum = vec![1, 2, 3];
        let new_threshold = 5;

        let secret = 777_777_777_777u128;
        let old_shares = split_secret(secret, 3, &old_committee).unwrap();
        let old_quorum_shares = &old_shares[0..3];
        let old_lambdas = lagrange_coeffs_at_zero(&old_quorum).unwrap();

        // Part A: Wire-level tampering of OTP envelope ciphertext is caught immediately by CW-MAC.
        let (s_key, r_key) = PairwiseOtpKey::generate_pair();
        let mut env = encrypt_subshare(1, 42, 1, 5, 12345, s_key);
        env.ciphertext = add_mod(env.ciphertext, 1); // 1-bit/1-unit tamper in transit
        assert!(matches!(
            decrypt_subshare(&env, r_key),
            Err(DynamicQuorumError::MacVerificationFailed { .. })
        ));

        // Part B: Malicious old dealer V2 sends a valid-MAC but algebraically corrupted sub-share
        // to new validator V6 (violating degree-(t'-1) consistency).
        let mut subshare_matrix: BTreeMap<(ValidatorId, ValidatorId), u128> = BTreeMap::new();
        let mut per_new_inbox: Vec<Vec<(OtpSubShareEnvelope, PairwiseOtpKey)>> =
            (0..new_committee.len()).map(|_| Vec::new()).collect();

        for old_share in old_quorum_shares {
            let poly = SecretPolynomial::random_with_constant(old_share.y(), new_threshold);
            for (j, &new_vid) in new_committee.iter().enumerate() {
                let mut sub_val = poly.eval(new_vid);
                if old_share.x == 2 && new_vid == 6 {
                    // Malicious dealer V2 injects +1337 fault into sub-share destined for V6!
                    sub_val = add_mod(sub_val, 1337);
                }
                subshare_matrix.insert((old_share.x, new_vid), sub_val);
                let (sk, rk) = PairwiseOtpKey::generate_pair();
                let e = encrypt_subshare(1, 42, old_share.x, new_vid, sub_val, sk);
                per_new_inbox[j].push((e, rk));
            }
        }

        let mut new_shares = Vec::with_capacity(new_committee.len());
        for (j, inbox) in per_new_inbox.into_iter().enumerate() {
            new_shares.push(
                combine_incoming_subshares(new_committee[j], &old_quorum, &old_lambdas, inbox)
                    .unwrap(),
            );
        }

        // Degree-(t'-1) consistency check MUST catch the corrupted final share AND localize V6!
        let report = verify_committee_shares(&new_shares, new_threshold).unwrap();
        assert!(!report.is_consistent);
        assert!(report.failing_checks > 0);
        assert_eq!(report.suspected_validators, vec![6]);

        // Sub-share dealer audit MUST pinpoint malicious old dealer V2 and target V6!
        let audit = verify_subshare_matrix(
            &old_quorum,
            &new_committee,
            new_threshold,
            &subshare_matrix,
        )
        .unwrap();
        assert!(!audit.all_dealers_honest);
        assert_eq!(audit.malicious_dealers, vec![2]);
        assert_eq!(audit.corrupted_targets_by_dealer.get(&2), Some(&vec![6]));

        println!(
            "[PASS] Tampered sub-share detection: CW-MAC caught wire tamper; \
             degree-(t'-1) check localized corrupted target {:?} and dealer audit caught malicious dealer {:?}",
            report.suspected_validators, audit.malicious_dealers
        );
    }

    #[test]
    fn test_epoch_checkpointing_and_automatic_pruning_250_blocks() {
        let committee = vec![1, 2, 3, 4];
        let mut initial_balances = BTreeMap::new();
        for acct in 1..=32u64 {
            initial_balances.insert(acct, 1_000_000u128);
        }
        let initial_total_supply: u128 = initial_balances.values().sum();

        // 50 blocks/epoch, retention = 1 epoch -> over 250 blocks (5 epochs), 200 old blocks pruned, 50 retained.
        let mut ledger = PrunedCheckpointLedger::new(50, 1, committee.clone(), initial_balances)
            .expect("ledger init");

        // MED-04: External committee OTS keys + cryptographic sender transfer authenticator.
        let mut committee_auth = crate::safety_finality::ValidatorAuthRegistry::new();
        let mut committee_keys = BTreeMap::new();
        for &vid in &committee {
            let k = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                vid,
                [(vid + 41) as u8; 32],
                4,
            );
            committee_auth.register_public_key(k.public_key());
            committee_keys.insert(vid, k);
        }
        struct TestTransferAuth;
        impl TransferAuthVerifier for TestTransferAuth {
            fn verify_transfer(
                &self,
                tx: &BalanceTransfer,
                auth_proof: &[u8],
            ) -> Result<[u8; 32], &'static str> {
                if auth_proof.len() != 40 {
                    return Err("invalid auth proof length");
                }
                let nonce = u64::from_le_bytes(auth_proof[0..8].try_into().unwrap());
                let expected = crate::safety_finality::domain_digest_256(
                    b"VRNM_TEST_PRUNED_TX_V1",
                    &[
                        &tx.from.to_le_bytes()[..],
                        &tx.to.to_le_bytes()[..],
                        &tx.amount.to_le_bytes()[..],
                        &nonce.to_le_bytes()[..],
                    ],
                );
                if crate::keccak::ct_eq_32(&expected, &auth_proof[8..40].try_into().unwrap()) {
                    Ok(expected)
                } else {
                    Err("invalid transfer auth tag")
                }
            }
        }
        let sign_tx = |tx: BalanceTransfer, nonce: u64| -> AuthenticatedTransfer {
            let tag = crate::safety_finality::domain_digest_256(
                b"VRNM_TEST_PRUNED_TX_V1",
                &[
                    &tx.from.to_le_bytes()[..],
                    &tx.to.to_le_bytes()[..],
                    &tx.amount.to_le_bytes()[..],
                    &nonce.to_le_bytes()[..],
                ],
            );
            let mut proof = Vec::with_capacity(40);
            proof.extend_from_slice(&nonce.to_le_bytes());
            proof.extend_from_slice(&tag);
            AuthenticatedTransfer {
                transfer: tx,
                auth_proof: proof,
            }
        };

        // MED-04 negative check: unsigned transfer via legacy `finalize_block` MUST be rejected!
        assert!(
            ledger
                .finalize_block(
                    committee[0],
                    &[BalanceTransfer {
                        from: 1,
                        to: 2,
                        amount: 10,
                    }],
                    vec![0u8; 8],
                )
                .is_err(),
            "MED-04: unsigned transfers must be rejected"
        );

        // Maintain independent ground-truth balance tracker to verify 100% exactness after pruning.
        let mut expected_balances: BTreeMap<AccountId, u128> =
            (1..=32u64).map(|a| (a, 1_000_000u128)).collect();

        let mut checkpoints_seen = 0usize;
        for h in 1..=250u64 {
            let from = ((h - 1) % 32) + 1;
            let to = (h % 32) + 1;
            let amount = (h as u128) * 10 + 7;
            let tx = BalanceTransfer { from, to, amount };
            let atx = sign_tx(tx, h);

            *expected_balances.get_mut(&from).unwrap() -= amount;
            *expected_balances.get_mut(&to).unwrap() += amount;

            // Simulate realistic 8 KiB historical block bodies (OTP tx envelopes).
            let body = vec![(h & 0xFF) as u8; 8 * 1024];
            let proposer = committee[((h - 1) as usize) % committee.len()];

            let cp_sigs = if let Some(preview_cp) = ledger.preview_next_checkpoint(&[tx]).unwrap() {
                let msg = preview_cp.sign_bytes();
                committee
                    .iter()
                    .take(preview_cp.threshold)
                    .map(|vid| committee_keys[vid].sign_message(&msg))
                    .collect()
            } else {
                Vec::new()
            };

            let res = ledger
                .finalize_block_authenticated(
                    proposer,
                    &[atx],
                    body,
                    &TestTransferAuth,
                    &cp_sigs,
                    &committee_auth,
                )
                .unwrap();
            assert_eq!(res.height, h);
            if res.checkpoint_created.is_some() {
                checkpoints_seen += 1;
            }
        }

        assert_eq!(checkpoints_seen, 5);
        let m = ledger.metrics();
        assert_eq!(m.current_height, 250);
        assert_eq!(m.completed_epochs, 5);
        assert_eq!(m.checkpoint_count, 5);
        assert_eq!(m.pruned_blocks, 200);
        assert_eq!(m.retained_blocks, 50);
        assert_eq!(m.active_account_count, 32);
        assert!(
            m.estimated_state_bytes < MAX_STEADY_STATE_BYTES,
            "steady-state footprint {} must remain < 2 GiB",
            m.estimated_state_bytes
        );

        // Verify old blocks 1..=200 are genuinely pruned and 201..=250 are retained.
        assert!(!ledger.retained_blocks().contains_key(&1));
        assert!(!ledger.retained_blocks().contains_key(&200));
        assert!(ledger.retained_blocks().contains_key(&201));
        assert!(ledger.retained_blocks().contains_key(&250));

        // Verify exact conservation of supply & exact per-account active balances.
        let final_total_supply: u128 = ledger.active_balances().values().sum();
        assert_eq!(final_total_supply, initial_total_supply);
        for (&acct, &expected) in &expected_balances {
            assert_eq!(ledger.balance_of(acct), expected);
        }

        // Verify the entire 5-epoch checkpoint chain + external committee signatures + live state root!
        ledger
            .verify_checkpoint_chain_with_verifier(&committee_auth)
            .expect("all 5 epoch checkpoints and external committee signatures must verify");
        ledger
            .verify_active_state_against_latest_checkpoint()
            .expect("live active state must match epoch 4 checkpoint root");

        println!(
            "[PASS] 250-block 5-epoch pruning: pruned={} retained={} checkpoints={} state_bytes={} (< 2 GiB)",
            m.pruned_blocks,
            m.retained_blocks,
            m.checkpoint_count,
            m.estimated_state_bytes
        );
    }

    #[test]
    fn test_liveness_ejection_and_scaling_6_to_7_via_manager() {
        // H-21 & H-25 & H-26: Scaling 6 -> 7 with authenticated candidate trial and BGW t_shamir = f + 1.
        let mut manager = DynamicCommitteeManager::new(vec![1, 2, 3, 4, 5, 6], 2, 10).unwrap();
        let mut auth = crate::safety_finality::ValidatorAuthRegistry::new();
        let k7 = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(7, [0x77; 32], 4);
        auth.register_public_key(k7.public_key());
        manager.register_bonded_candidate(7).unwrap();

        let trial = CandidateTrial::generate_passing(
            7,
            1,
            manager.epoch_beacon(),
            -0.8,
            0.03,
            2 * 1024 * 1024,
        );
        let sig7 = k7.sign_message(&trial.sign_bytes());
        let digest = manager.submit_candidate_trial(trial, &sig7, &auth).unwrap();
        for &endorser in &[1u64, 2, 3, 4] {
            let (sk, vk) = CwMacKey::generate_pair();
            let end = TrialEndorsement::sign(endorser, 7, 1, digest, sk);
            manager.record_trial_endorsement(end, vk).unwrap();
        }
        assert_eq!(manager.admitted_candidates(), &[7]);

        let mut ledger = BTreeMap::new();
        for acct in 1..=16u64 {
            ledger.insert(
                acct,
                split_secret(
                    acct as u128 * 999,
                    manager.bft_params().shamir_threshold(),
                    manager.committee(),
                )
                .unwrap(),
            );
        }

        let receipt = manager.execute_epoch_transition(&ledger).unwrap();
        assert_eq!(manager.committee(), &[1, 2, 3, 4, 5, 6, 7]);
        assert_eq!(manager.bft_params(), BftParams { committee_size: 7, max_faults: 2, threshold: 5 });

        // Test automatic liveness ejection when validator 7 misses 2 epochs.
        let scheduled_1 = manager.record_epoch_liveness(&[1, 2, 3, 4, 5, 6]);
        assert!(scheduled_1.is_empty());
        let scheduled_2 = manager.record_epoch_liveness(&[1, 2, 3, 4, 5, 6]);
        assert_eq!(scheduled_2, vec![7]);
        assert!(matches!(
            manager.validator_status(7),
            Some(ValidatorStatus::ScheduledForEjection {
                reason: EjectionReason::MissedEpochs { missed: 2, max_allowed: 2 }
            })
        ));

        // R16-CRIT-05: On N=7 (f=2), shrinking 7 -> 6 on a non-Byzantine MissedEpochs ejection
        // would drop `t_shamir` from 3 to 2 == f, breaking Shamir privacy! Therefore epoch 1 -> 2
        // safely defers the non-Byzantine ejection while resharing cleanly across all 7 seats.
        let receipt2 = manager
            .execute_epoch_transition(&receipt.reshare.redistributed_accounts)
            .unwrap();
        assert!(receipt2.plan.ejected_validators.is_empty());
        assert_eq!(manager.committee(), &[1, 2, 3, 4, 5, 6, 7]);
        assert_eq!(receipt2.plan.new_bft.shamir_threshold(), 3);
        for acct in 1..=16u64 {
            let shares = &receipt2.reshare.redistributed_accounts[&acct];
            assert_eq!(
                reconstruct_secret(shares, receipt2.plan.new_bft.shamir_threshold()).unwrap(),
                acct as u128 * 999
            );
        }
    }

    #[test]
    fn test_bft_params_formal_safety_and_liveness_all_sizes() {
        for n in 0..4usize {
            assert!(compute_bft_params(n).is_err());
        }
        // Explicitly verify N=6 has t=4 > 6/2 (preventing disjoint 3+3 quorum split).
        let p6 = compute_bft_params(6).unwrap();
        assert_eq!(
            p6,
            BftParams {
                committee_size: 6,
                max_faults: 1,
                threshold: 4,
            }
        );

        for n in 4..=64usize {
            let p = compute_bft_params(n).unwrap();
            assert_eq!(p.committee_size, n);
            assert!(n >= 3 * p.max_faults + 1, "N={n} must satisfy N >= 3f + 1");
            assert!(
                p.threshold >= 2 * p.max_faults + 1,
                "N={n} must satisfy t >= 2f + 1"
            );
            assert!(
                p.threshold > n / 2,
                "N={n} must satisfy strict Shamir/BFT majority t > N/2"
            );
            assert!(
                2 * p.threshold - n >= p.max_faults + 1,
                "N={n} must guarantee >= f+1 quorum overlap (>= 1 honest node)"
            );
            assert!(
                p.threshold <= n - p.max_faults,
                "N={n} must preserve liveness when f validators are offline"
            );
        }
    }

    #[test]
    fn test_churn_limit_and_anti_committee_takeover_enforcement() {
        let mut auth = crate::safety_finality::ValidatorAuthRegistry::new();
        let mut keys = std::collections::BTreeMap::new();
        for vid in 1..=7u64 {
            let mut seed = [0u8; 32];
            seed[0] = (vid + 40) as u8;
            let k = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(vid, seed, 5);
            auth.register_public_key(k.public_key());
            keys.insert(vid, k);
        }
        let sign_eject = |epoch: u64, offender: u64, reason: &EjectionReason, voters: &[u64]| {
            let msg = DynamicCommitteeManager::ejection_attestation_sign_bytes(epoch, offender, reason);
            voters
                .iter()
                .map(|&v| keys[&v].sign_message(&msg))
                .collect::<Vec<_>>()
        };

        // 1. On N=4 (f=1, max_churn=1): scheduling 1 ejection succeeds, 2nd is rejected with ChurnLimitExceeded.
        let mut mgr4 = DynamicCommitteeManager::new(vec![1, 2, 3, 4], 2, 16).unwrap();
        assert_eq!(mgr4.max_churn_per_epoch(), 1);
        let att4 = sign_eject(0, 4, &EjectionReason::Equivocation, &[1, 2, 3]);
        mgr4.slash_and_schedule_ejection(4, EjectionReason::Equivocation, &att4, &auth)
            .unwrap();
        let att3 = sign_eject(0, 3, &EjectionReason::Equivocation, &[1, 2, 4]);
        assert_eq!(
            mgr4.slash_and_schedule_ejection(3, EjectionReason::Equivocation, &att3, &auth),
            Err(DynamicQuorumError::ChurnLimitExceeded {
                attempted: 2,
                max_allowed: 1,
            })
        );

        // 2. H-26: On N=6 (f=1, max_churn=1), liveness-scheduling 2 offline validators MUST NOT
        //    deadlock epoch transitions: plan_next_epoch_committee caps ejections to max_churn = 1
        //    and carries excess scheduled_ejections cleanly forward to subsequent epochs!
        let mut mgr6 = DynamicCommitteeManager::new(vec![1, 2, 3, 4, 5, 6], 1, 16).unwrap();
        assert_eq!(mgr6.max_churn_per_epoch(), 1);
        let sched = mgr6.record_epoch_liveness(&[1, 2, 3, 4]); // 5 & 6 both miss
        assert_eq!(sched, vec![5, 6]);
        let plan_e1 = mgr6.plan_next_epoch_committee().unwrap();
        assert_eq!(plan_e1.ejected_validators, vec![5]);
        assert_eq!(plan_e1.new_committee, vec![1, 2, 3, 4, 6]);

        // Execute epoch 1 and verify V6 remains ScheduledForEjection and is ejected cleanly in epoch 2!
        let mut ledger6 = BTreeMap::new();
        ledger6.insert(1u64, split_secret(9_999, 2, &[1, 2, 3, 4, 5, 6]).unwrap());
        let rcpt1 = mgr6.execute_epoch_transition(&ledger6).unwrap();
        assert_eq!(rcpt1.plan.ejected_validators, vec![5]);
        assert!(matches!(
            mgr6.validator_status(6),
            Some(ValidatorStatus::ScheduledForEjection { .. })
        ));
        let rcpt2 = mgr6
            .execute_epoch_transition(&rcpt1.reshare.redistributed_accounts)
            .unwrap();
        assert_eq!(rcpt2.plan.ejected_validators, vec![6]);
        assert_eq!(mgr6.committee(), &[1, 2, 3, 4]);

        // 3. On N=7 (f=2, max_churn=2): 2 ejections allowed, 3rd rejected with ChurnLimitExceeded!
        let mut mgr7 = DynamicCommitteeManager::new(vec![1, 2, 3, 4, 5, 6, 7], 2, 16).unwrap();
        assert_eq!(mgr7.max_churn_per_epoch(), 2);
        let att7 = sign_eject(0, 7, &EjectionReason::MpcSubShareFault, &[1, 2, 3, 4, 5]);
        mgr7.slash_and_schedule_ejection(7, EjectionReason::MpcSubShareFault, &att7, &auth)
            .unwrap();
        let att6 = sign_eject(0, 6, &EjectionReason::MpcSubShareFault, &[1, 2, 3, 4, 5]);
        mgr7.slash_and_schedule_ejection(6, EjectionReason::MpcSubShareFault, &att6, &auth)
            .unwrap();
        let att5 = sign_eject(0, 5, &EjectionReason::MpcSubShareFault, &[1, 2, 3, 4, 6]);
        assert_eq!(
            mgr7.slash_and_schedule_ejection(5, EjectionReason::MpcSubShareFault, &att5, &auth),
            Err(DynamicQuorumError::ChurnLimitExceeded {
                attempted: 3,
                max_allowed: 2,
            })
        );

        // 4. C-13 & H-21 Anti-Committee-Takeover Flood + Controlled Growth:
        //    On N=4 (f_old=1, max_churn=1, max_committee_size=16), even if 6 adversarial candidates
        //    pass Proof-of-Pad in one epoch, slow-churn caps admissions at 1 (4 -> 5, old_f + 1 = 2 < t'(5) = 4),
        //    blocking single-epoch 4/7 takeover while eliminating the N=4 scaling deadlock!
        let mut takeover_mgr = DynamicCommitteeManager::new(vec![1, 2, 3, 4], 2, 16).unwrap();
        for cid in 5..=10u64 {
            let k = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                cid,
                [(cid + 40) as u8; 32],
                4,
            );
            auth.register_public_key(k.public_key());
            takeover_mgr.register_bonded_candidate(cid).unwrap();
            let trial = CandidateTrial::generate_passing(
                cid,
                1,
                takeover_mgr.epoch_beacon(),
                0.2,
                0.02,
                2 * 1024 * 1024,
            );
            let sig = k.sign_message(&trial.sign_bytes());
            let digest = takeover_mgr.submit_candidate_trial(trial, &sig, &auth).unwrap();
            for &endorser in &[1u64, 2, 3] {
                let (sk, vk) = CwMacKey::generate_pair();
                let end = TrialEndorsement::sign(endorser, cid, 1, digest, sk);
                takeover_mgr.record_trial_endorsement(end, vk).unwrap();
            }
        }
        assert_eq!(takeover_mgr.admitted_candidates().len(), 6);

        let plan = takeover_mgr.plan_next_epoch_committee().unwrap();
        // R15-CRIT-05: On N=4 (f_old=1, 0 proven Byzantine ejections), admitting even 1 candidate
        // yields B' = 1 + 1 = 2 > f'(5) = 1 (violating BFT/Shamir/BGW!). Must admit 0 until a
        // proven Byzantine fault is ejected or committee sits at N = 3f + 3 (e.g. N = 6 -> 7)!
        assert!(plan.admitted_validators.is_empty());
        assert_eq!(plan.new_committee.len(), 4);
        assert!(plan.old_bft.max_faults + plan.admitted_validators.len() <= plan.new_bft.max_faults);
        assert!(plan.old_committee.len() > plan.new_committee.len() / 2);

        // On N=6 (f_old=1, max_churn=1) with 4 queued candidates, at most 1 is admitted (6 -> 7, f_new=2,
        // 1 + 1 = 2 < 5), while admitting 2+ is strictly blocked by max_churn = 1!
        let mut mgr6_grow = DynamicCommitteeManager::new(vec![1, 2, 3, 4, 5, 6], 2, 16).unwrap();
        for cid in 7..=10u64 {
            let k = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                cid,
                [(cid + 60) as u8; 32],
                4,
            );
            auth.register_public_key(k.public_key());
            mgr6_grow.register_bonded_candidate(cid).unwrap();
            let trial = CandidateTrial::generate_passing(
                cid,
                1,
                mgr6_grow.epoch_beacon(),
                0.2,
                0.02,
                2 * 1024 * 1024,
            );
            let sig = k.sign_message(&trial.sign_bytes());
            let digest = mgr6_grow.submit_candidate_trial(trial, &sig, &auth).unwrap();
            for &endorser in &[1u64, 2, 3, 4] {
                let (sk, vk) = CwMacKey::generate_pair();
                let end = TrialEndorsement::sign(endorser, cid, 1, digest, sk);
                mgr6_grow.record_trial_endorsement(end, vk).unwrap();
            }
        }
        let plan6_grow = mgr6_grow.plan_next_epoch_committee().unwrap();
        assert_eq!(plan6_grow.admitted_validators, vec![7]);
        assert_eq!(plan6_grow.new_committee.len(), 7);
        assert!(
            plan6_grow.old_bft.max_faults + plan6_grow.admitted_validators.len()
                < plan6_grow.new_bft.threshold
        );
        let mut ledger = BTreeMap::new();
        ledger.insert(1, split_secret(42_000, 2, mgr6_grow.committee()).unwrap());
        let receipt = mgr6_grow.execute_epoch_transition(&ledger).unwrap();
        assert_eq!(mgr6_grow.committee(), &[1, 2, 3, 4, 5, 6, 7]);
        assert_eq!(mgr6_grow.admitted_candidates(), &[8, 9, 10]);
        assert_eq!(
            reconstruct_secret(&receipt.reshare.redistributed_accounts[&1], 3).unwrap(),
            42_000
        );
    }

    #[test]
    fn test_adversarial_non_canonical_prime_p_share_and_mac_injection_rejected() {
        // 1. Share::new rejects >= PRIME_P values (no silent modular reduction).
        assert_eq!(
            Share::new(1, PRIME_P),
            Err(DynamicQuorumError::NonCanonicalFieldElement(PRIME_P))
        );
        assert_eq!(
            Share::new(1, PRIME_P + 42),
            Err(DynamicQuorumError::NonCanonicalFieldElement(PRIME_P + 42))
        );
        assert_eq!(
            Share::new(1, u128::MAX),
            Err(DynamicQuorumError::NonCanonicalFieldElement(u128::MAX))
        );

        // 2. split_secret rejects non-canonical secret >= PRIME_P.
        assert_eq!(
            split_secret(PRIME_P, 3, &[1, 2, 3, 4]),
            Err(DynamicQuorumError::NonCanonicalFieldElement(PRIME_P))
        );

        // 3. verify_subshare_matrix rejects injected non-canonical >= PRIME_P sub-share.
        let mut matrix = BTreeMap::new();
        for &d in &[1u64, 2, 3] {
            for &t in &[1u64, 2, 3, 4] {
                matrix.insert((d, t), if d == 2 && t == 4 { PRIME_P + 1 } else { 7 });
            }
        }
        assert_eq!(
            verify_subshare_matrix(&[1, 2, 3], &[1, 2, 3, 4], 3, &matrix),
            Err(DynamicQuorumError::NonCanonicalFieldElement(PRIME_P + 1))
        );

        // 4. Wire malleability: adding PRIME_P to ciphertext or cw_tag MUST be rejected!
        let (sk1, rk1) = PairwiseOtpKey::generate_pair();
        let mut env_ct = encrypt_subshare(1, 10, 1, 2, 123, sk1);
        env_ct.ciphertext += PRIME_P;
        assert!(matches!(
            decrypt_subshare(&env_ct, rk1),
            Err(DynamicQuorumError::NonCanonicalFieldElement(_))
        ));

        let (sk2, rk2) = PairwiseOtpKey::generate_pair();
        let mut env_tag = encrypt_subshare(1, 10, 1, 2, 123, sk2);
        env_tag.cw_tag += PRIME_P;
        assert!(matches!(
            decrypt_subshare(&env_tag, rk2),
            Err(DynamicQuorumError::NonCanonicalFieldElement(_))
        ));

        // 5. Batch envelope malleability & non-canonical sub-share injection rejected.
        let (bsk, brk) = BatchOtpKey::generate_pair(2);
        assert!(matches!(
            encrypt_subshare_batch(1, 1, 2, vec![1, 2], &[5, PRIME_P], bsk),
            Err(DynamicQuorumError::NonCanonicalFieldElement(_))
        ));
        drop(brk);

        let (bsk2, brk2) = BatchOtpKey::generate_pair(2);
        let mut benv = encrypt_subshare_batch(1, 1, 2, vec![1, 2], &[5, 9], bsk2).unwrap();
        benv.ciphertexts[1] += PRIME_P;
        assert!(matches!(
            decrypt_subshare_batch(&benv, brk2),
            Err(DynamicQuorumError::NonCanonicalFieldElement(_))
        ));

        // 6. CwMacKey rejects tag + PRIME_P malleability directly.
        let (ms, mv) = CwMacKey::generate_pair();
        let tag = ms.mac_bytes(DOMAIN_TRIAL_DIGEST, b"vernam");
        assert!(matches!(
            mv.verify_bytes(DOMAIN_TRIAL_DIGEST, b"vernam", tag + PRIME_P, "malleable_tag"),
            Err(DynamicQuorumError::NonCanonicalFieldElement(_))
        ));

        // 7. CandidateTrial with non-canonical field element rejected.
        let mgr = DynamicCommitteeManager::new(vec![1, 2, 3, 4], 2, 10).unwrap();
        let mut bad_trial = CandidateTrial::generate_passing(
            5,
            1,
            mgr.epoch_beacon(),
            0.1,
            0.01,
            2 * 1024 * 1024,
        );
        bad_trial.beaver_a += PRIME_P;
        assert!(matches!(
            mgr.validate_trial(&bad_trial),
            Err(DynamicQuorumError::NonCanonicalFieldElement(_))
        ));

        // 8. PrunedCheckpointLedger rejects non-canonical >= PRIME_P genesis balance.
        let mut bad_bal = BTreeMap::new();
        bad_bal.insert(1, PRIME_P);
        assert!(matches!(
            PrunedCheckpointLedger::new(10, 1, vec![1, 2, 3, 4], bad_bal),
            Err(DynamicQuorumError::NonCanonicalFieldElement(_))
        ));
    }

    #[test]
    fn test_4d_diversity_matrix_monoculture_rejection_and_acceptance() {
        let bft4 = compute_bft_params(4).unwrap(); // N=4, f=1, t=3

        // 1. Fully diverse 4-OS, 4-ISA, 4-compiler, 4-ASN committee -> ACCEPTED!
        let diverse4 = vec![
            QuorumDiversityProfile {
                os_family: OS_FAMILY_LINUX,
                cpu_isa: CPU_ISA_X86_64,
                compiler_lineage: COMPILER_RUSTC_LLVM,
                asn: 64501,
                geo_cell_id: 10,
            },
            QuorumDiversityProfile {
                os_family: OS_FAMILY_FREEBSD,
                cpu_isa: CPU_ISA_AARCH64,
                compiler_lineage: COMPILER_RUSTC_CRANELIFT,
                asn: 64502,
                geo_cell_id: 20,
            },
            QuorumDiversityProfile {
                os_family: OS_FAMILY_OPENBSD,
                cpu_isa: CPU_ISA_RISCV64,
                compiler_lineage: COMPILER_GCCRS,
                asn: 64503,
                geo_cell_id: 30,
            },
            QuorumDiversityProfile {
                os_family: OS_FAMILY_MACOS,
                cpu_isa: CPU_ISA_POWERPC64,
                compiler_lineage: COMPILER_MRUSTC,
                asn: 64504,
                geo_cell_id: 40,
            },
        ];
        validate_committee_diversity(&diverse4, bft4)
            .expect("diverse 4-OS/4-ISA/4-compiler/4-ASN committee must pass");

        // 2. 3/4 Linux hosts on N=4, f=1 -> REJECTED!
        let mut linux_monoculture = diverse4.clone();
        linux_monoculture[1].os_family = OS_FAMILY_LINUX;
        linux_monoculture[2].os_family = OS_FAMILY_LINUX;
        assert_eq!(
            validate_committee_diversity(&linux_monoculture, bft4),
            Err(DynamicQuorumError::DiversityPolicyViolation {
                dimension: "os_family",
                value: OS_FAMILY_LINUX as u32,
                count: 2,
                max_allowed: 1,
            })
        );

        // 3. Duplicate CPU ISA (> f=1) -> REJECTED!
        let mut isa_dup = diverse4.clone();
        isa_dup[3].cpu_isa = CPU_ISA_X86_64;
        assert_eq!(
            validate_committee_diversity(&isa_dup, bft4),
            Err(DynamicQuorumError::DiversityPolicyViolation {
                dimension: "cpu_isa",
                value: CPU_ISA_X86_64 as u32,
                count: 2,
                max_allowed: 1,
            })
        );

        // 4. Duplicate compiler lineage (> f=1) -> REJECTED!
        let mut comp_dup = diverse4.clone();
        comp_dup[2].compiler_lineage = COMPILER_RUSTC_LLVM;
        assert_eq!(
            validate_committee_diversity(&comp_dup, bft4),
            Err(DynamicQuorumError::DiversityPolicyViolation {
                dimension: "compiler_lineage",
                value: COMPILER_RUSTC_LLVM as u32,
                count: 2,
                max_allowed: 1,
            })
        );

        // 5. Duplicate ASN (> 1) -> REJECTED!
        let mut asn_dup = diverse4.clone();
        asn_dup[1].asn = 64501;
        assert_eq!(
            validate_committee_diversity(&asn_dup, bft4),
            Err(DynamicQuorumError::DiversityPolicyViolation {
                dimension: "asn",
                value: 64501,
                count: 2,
                max_allowed: 1,
            })
        );

        // 6. On N=7, f=2, t=5: up to 2 per OS/ISA/compiler is allowed, max 1 per ASN.
        let bft7 = compute_bft_params(7).unwrap();
        let diverse7 = vec![
            QuorumDiversityProfile { os_family: 1, cpu_isa: 1, compiler_lineage: 1, asn: 1001, geo_cell_id: 1 },
            QuorumDiversityProfile { os_family: 1, cpu_isa: 2, compiler_lineage: 2, asn: 1002, geo_cell_id: 2 },
            QuorumDiversityProfile { os_family: 2, cpu_isa: 1, compiler_lineage: 3, asn: 1003, geo_cell_id: 3 },
            QuorumDiversityProfile { os_family: 2, cpu_isa: 2, compiler_lineage: 4, asn: 1004, geo_cell_id: 4 },
            QuorumDiversityProfile { os_family: 3, cpu_isa: 3, compiler_lineage: 1, asn: 1005, geo_cell_id: 5 },
            QuorumDiversityProfile { os_family: 3, cpu_isa: 3, compiler_lineage: 2, asn: 1006, geo_cell_id: 6 },
            QuorumDiversityProfile { os_family: 4, cpu_isa: 4, compiler_lineage: 3, asn: 1007, geo_cell_id: 7 },
        ];
        validate_committee_diversity(&diverse7, bft7)
            .expect("diverse N=7 committee with <= 2 per OS/ISA/compiler and 1 per ASN must pass");
    }

    #[test]
    fn test_core_bond_policy_demand_scaling_probation_unbonding_and_slow_churn() {
        let policy = CoreBondPolicy::default();
        assert_eq!(policy.target_bonded_bps, 2_000);
        assert_eq!(policy.outer_pool_probation_epochs, 30);
        assert_eq!(policy.unbonding_epochs, 60);

        // Circulating supply = 10,000,000 VRNM (in vern), N = 10 Core seats.
        // 20% target bonded = 2,000,000 VRNM total -> 200,000 VRNM flat bond per seat!
        let vern: u64 = 100_000_000;
        let circulating = 10_000_000 * vern;
        let flat_bond = policy.required_flat_bond(circulating, 10).unwrap();
        assert_eq!(flat_bond, 200_000 * vern);

        // Zero queued candidates -> demand_scaled_bond equals base flat bond.
        assert_eq!(policy.demand_scaled_bond(circulating, 10, 0).unwrap(), flat_bond);

        // 10 queued candidates competing for 10 seats -> 2x demand scaling = 400,000 VRNM per seat!
        let scaled = policy.demand_scaled_bond(circulating, 10, 10).unwrap();
        assert_eq!(scaled, 400_000 * vern);

        // Early low-supply launch respects min_bond_per_seat floor (10,000 VRNM).
        let floor_bond = policy.required_flat_bond(50_000 * vern, 10).unwrap();
        assert_eq!(floor_bond, DEFAULT_MIN_CORE_BOND);

        // Probation (30 epochs) and unbonding (60 epochs) checks.
        assert!(!policy.is_probation_complete(10, 39));
        assert!(policy.is_probation_complete(10, 40));
        assert!(!policy.is_unbonding_complete(100, 159));
        assert!(policy.is_unbonding_complete(100, 160));

        // Slow-churn rotation caps per window.
        let p4 = compute_bft_params(4).unwrap();
        let p7 = compute_bft_params(7).unwrap();
        let p10 = compute_bft_params(10).unwrap();
        assert_eq!(max_core_rotations_per_window(p4), 1);
        assert_eq!(policy.max_core_rotations_per_window(p7), 2);
        assert_eq!(max_core_rotations_per_window(p10), 3);
    }

    #[test]
    fn test_single_honest_witness_equivocation_proof_slashes_without_cartel_quorum() {
        use crate::safety_finality::{
            BlockHeader, EquivocationProof, GENESIS_HEADER_HASH, HashOtsValidatorKey,
            ValidatorAuthRegistry, VotePhase,
        };

        let mut mgr = DynamicCommitteeManager::new(vec![1, 2, 3, 4], 3, 16).unwrap();
        let mut auth = ValidatorAuthRegistry::new();
        let k2 = HashOtsValidatorKey::from_seed(2, [0x22; 32]);
        auth.register_public_key(k2.public_key());

        let h_a = BlockHeader {
            shard_id: 0,
            height: 7,
            epoch: 1,
            view: 0,
            proposer_id: 2,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: [0x11; 32],
            state_root: [0x11; 32],
            validator_set_root: [0x01; 32],
            nullifier_root: [0x02; 32],
            total_minted: 100,
            total_burned: 0,
            circulating_supply: 100,
            timestamp_secs: 1_700_000_007,
        };
        let mut h_b = h_a.clone();
        h_b.state_root = [0x99; 32];
        let proof = EquivocationProof {
            validator_id: 2,
            height: 7,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            sig_a: k2.sign_message(&h_a.vote_sign_bytes(VotePhase::Commit)),
            header_a: h_a,
            sig_b: k2.sign_message(&h_b.vote_sign_bytes(VotePhase::Commit)),
            header_b: h_b,
        };

        let offender = mgr.slash_with_equivocation_proof(&proof, &auth).unwrap();
        assert_eq!(offender, 2);
        assert_eq!(
            mgr.validator_status(2),
            Some(&ValidatorStatus::ScheduledForEjection {
                reason: EjectionReason::Equivocation,
            })
        );
    }

    #[test]
    fn test_h26_old_ledger_degree_verification_and_m14_signed_ejection_rejection() {
        // H-26: Corrupting 1 share in old_ledger MUST be caught by full-committee degree
        // verification BEFORE resharing from old_quorum.
        let mut bad_shares = split_secret(50_000, 3, &[1, 2, 3, 4]).unwrap();
        bad_shares[0] = Share::new(bad_shares[0].x, add_mod(bad_shares[0].y(), 1)).unwrap();
        let mut bad_ledger = BTreeMap::new();
        bad_ledger.insert(1u64, bad_shares);
        assert!(matches!(
            redistribute_ledger_accounts(1, &bad_ledger, &[1, 2, 3], &[1, 2, 3, 5], 3),
            Err(DynamicQuorumError::InconsistentShares { .. })
        ));

        // M-14: Forged/empty attestations in slash_and_schedule_ejection MUST fail!
        let mut mgr = DynamicCommitteeManager::new(vec![1, 2, 3, 4], 2, 16).unwrap();
        let auth = crate::safety_finality::ValidatorAuthRegistry::new();
        let fake_sigs: Vec<_> = [1u64, 2, 3]
            .iter()
            .map(|&v| crate::safety_finality::ValidatorVoteSig {
                validator_id: v,
                ots_sig_bytes: vec![0xFF; 64],
                uss_tag: None,
            })
            .collect();
        assert!(matches!(
            mgr.slash_and_schedule_ejection(4, EjectionReason::Equivocation, &fake_sigs, &auth),
            Err(DynamicQuorumError::InsufficientEndorsements { provided: 0, required: 3 })
        ));
    }

    #[test]
    fn test_h10_ejected_share_reshare_liveness_quorum_exclusion_n16_localization_and_deterministic_beacon() {
        // 1. N = 16, t = 11: corrupting shares[0] MUST localize suspected_validators == [1]!
        let ids16: Vec<ValidatorId> = (1..=16).collect();
        let mut shares16 = split_secret(777_777, 11, &ids16).unwrap();
        shares16[0] = Share::new(shares16[0].x, add_mod(shares16[0].y(), 123)).unwrap();
        let rep16 = verify_committee_shares(&shares16, 11).unwrap();
        assert!(!rep16.is_consistent);
        assert_eq!(
            rep16.suspected_validators,
            vec![1],
            "H-10: N=16, t=11 must localize corrupted shares[0] cleanly"
        );

        // 2. ScheduledForEjection > max_churn MUST NEVER be placed into reshare_quorum!
        // On N=6: f=1, max_churn=1, t=4; with vids 1 & 2 ScheduledForEjection, vid 1 is ejected,
        // vid 2 is carried forward in surviving, and reshare_quorum MUST be strictly Active [3,4,5,6]!
        let mut mgr6 = DynamicCommitteeManager::new((1..=6).collect(), 2, 16).unwrap();
        mgr6.statuses.insert(
            1,
            ValidatorStatus::ScheduledForEjection {
                reason: EjectionReason::Equivocation,
            },
        );
        mgr6.statuses.insert(
            2,
            ValidatorStatus::ScheduledForEjection {
                reason: EjectionReason::Equivocation,
            },
        );
        let plan6 = mgr6.plan_next_epoch_committee().unwrap();
        assert_eq!(plan6.ejected_validators, vec![1]);
        assert!(plan6.new_committee.contains(&2));
        assert_eq!(
            plan6.reshare_quorum,
            vec![3, 4],
            "H-10/H-26: reshare_quorum must contain ONLY Active validators (BGW f+1=2), excluding ScheduledForEjection vid 2"
        );

        // 3. Ejected Byzantine validator with corrupted share MUST NOT deadlock execute_epoch_transition!
        let mut shares6 = split_secret(99_999, 2, &(1..=6).collect::<Vec<_>>()).unwrap();
        shares6[0] = Share::new(shares6[0].x, add_mod(shares6[0].y(), 555)).unwrap(); // vid 1 corrupted
        let mut ledger6 = BTreeMap::new();
        ledger6.insert(10u64, shares6);
        let receipt = mgr6
            .execute_epoch_transition_with_beacon(&ledger6, 0x1234_5678_9ABC_DEF1)
            .expect("H-10: ejected Byzantine corrupted share must not deadlock resharing");
        let new_t = receipt.plan.new_bft.shamir_threshold();
        let reconstructed =
            reconstruct_secret(&receipt.reshare.redistributed_accounts[&10][..new_t], new_t)
                .unwrap();
        assert_eq!(reconstructed, 99_999);

        // 4. Two independent nodes MUST derive identical genesis & post-transition epoch_beacon and state_root!
        let mut m_a = DynamicCommitteeManager::new(vec![1, 2, 3, 4], 2, 16).unwrap();
        let mut m_b = DynamicCommitteeManager::new(vec![1, 2, 3, 4], 2, 16).unwrap();
        assert_eq!(m_a.epoch_beacon(), m_b.epoch_beacon());
        let s4 = split_secret(42_000, 2, &[1, 2, 3, 4]).unwrap();
        let mut l4 = BTreeMap::new();
        l4.insert(1u64, s4);
        let ra = m_a.execute_epoch_transition_with_beacon(&l4, 0xCAFE_BABE).unwrap();
        let rb = m_b.execute_epoch_transition_with_beacon(&l4, 0xCAFE_BABE).unwrap();
        assert_eq!(ra.new_epoch_beacon, rb.new_epoch_beacon);

        let mut bal = BTreeMap::new();
        bal.insert(1u64, 1_000u128);
        let mut cp_a = PrunedCheckpointLedger::new(2, 2, vec![1, 2, 3, 4], bal.clone()).unwrap();
        let mut cp_b = PrunedCheckpointLedger::new(2, 2, vec![1, 2, 3, 4], bal).unwrap();
        assert_eq!(cp_a.genesis_root, cp_b.genesis_root);
        let fa1 = cp_a.finalize_block(1, &[], b"b1".to_vec()).unwrap();
        let fb1 = cp_b.finalize_block(1, &[], b"b1".to_vec()).unwrap();
        assert_eq!(fa1.state_root, fb1.state_root);

        // MED-04: Epoch-boundary checkpoint requires external committee signatures!
        assert!(cp_a.finalize_block(2, &[], b"b2".to_vec()).is_err());
        let mut cp_auth = crate::safety_finality::ValidatorAuthRegistry::new();
        let mut cp_keys = BTreeMap::new();
        for vid in 1..=4u64 {
            let k = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                vid,
                [(vid + 90) as u8; 32],
                4,
            );
            cp_auth.register_public_key(k.public_key());
            cp_keys.insert(vid, k);
        }
        struct EmptyTxAuth;
        impl TransferAuthVerifier for EmptyTxAuth {
            fn verify_transfer(
                &self,
                _tx: &BalanceTransfer,
                _auth_proof: &[u8],
            ) -> Result<[u8; 32], &'static str> {
                Err("empty")
            }
        }
        let prev_a = cp_a.preview_next_checkpoint(&[]).unwrap().unwrap();
        let prev_b = cp_b.preview_next_checkpoint(&[]).unwrap().unwrap();
        assert_eq!(prev_a.state_root, prev_b.state_root);
        let msg = prev_a.sign_bytes();
        let sigs: Vec<_> = [1u64, 2, 3]
            .iter()
            .map(|vid| cp_keys[vid].sign_message(&msg))
            .collect();
        let fa2 = cp_a
            .finalize_block_authenticated(2, &[], b"b2".to_vec(), &EmptyTxAuth, &sigs, &cp_auth)
            .unwrap();
        let fb2 = cp_b
            .finalize_block_authenticated(2, &[], b"b2".to_vec(), &EmptyTxAuth, &sigs, &cp_auth)
            .unwrap();
        assert_eq!(
            fa2.checkpoint_created.unwrap().state_root,
            fb2.checkpoint_created.unwrap().state_root,
            "H-10: PrunedCheckpointLedger checkpoint state_root must be 100% deterministic"
        );
    }

    #[test]
    fn test_c13_h25_h26_scaling_liveness_authenticated_trials_and_bgw_fault_tolerant_reshare() {
        let mut auth = crate::safety_finality::ValidatorAuthRegistry::new();
        let mut keys = BTreeMap::new();
        for vid in 1..=30u64 {
            let k = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                vid,
                [(vid + 100) as u8; 32],
                5,
            );
            auth.register_public_key(k.public_key());
            keys.insert(vid, k);
        }

        // 1. H-25: Unbonded and unsigned CandidateTrials MUST fail closed without squatting candidate_id!
        let mut mgr_h25 = DynamicCommitteeManager::new(vec![1, 2, 3, 4], 1, 16).unwrap();
        let t5 = CandidateTrial::generate_passing(5, 1, mgr_h25.epoch_beacon(), 0.1, 0.01, 2 * 1024 * 1024);
        let sig5 = keys[&5].sign_message(&t5.sign_bytes());
        // Unbonded candidate 5 rejected!
        assert!(mgr_h25.submit_candidate_trial(t5.clone(), &sig5, &auth).is_err());
        mgr_h25.register_bonded_candidate(5).unwrap();
        // Attacker forging bad sig for candidate 5 rejected without blocking honest candidate 5!
        let mut forged_sig = sig5.clone();
        forged_sig.ots_sig_bytes[15] ^= 0xFF;
        assert!(mgr_h25.submit_candidate_trial(t5.clone(), &forged_sig, &auth).is_err());
        // Honest candidate 5 succeeds cleanly afterwards!
        let d5 = mgr_h25.submit_candidate_trial(t5, &sig5, &auth).unwrap();
        for &e in &[1u64, 2, 3] {
            let (sk, vk) = CwMacKey::generate_pair();
            mgr_h25.record_trial_endorsement(TrialEndorsement::sign(e, 5, 1, d5, sk), vk).unwrap();
        }
        assert_eq!(mgr_h25.admitted_candidates(), &[5]);

        // 2. R15-CRIT-05 & R16-HIGH-07: N = 4 with 1 offline validator (MissedEpochs, NOT proven
        //    Byzantine) MUST block candidate 5 admission (`remaining_fault_bound (1) + 1 = 2 > f'(4) = 1`)
        //    AND defer the non-Byzantine ejection instead of permanently deadlocking N = 4!
        let sched = mgr_h25.record_epoch_liveness(&[1, 2, 3]);
        assert_eq!(sched, vec![4]);
        let plan_n4 = mgr_h25
            .plan_next_epoch_committee()
            .expect("R16-HIGH-07: N=4 offline validator must defer ejection instead of deadlocking");
        assert!(
            plan_n4.ejected_validators.is_empty(),
            "R16-HIGH-07: non-Byzantine ejection on N=4 must be deferred"
        );
        assert!(
            plan_n4.admitted_validators.is_empty(),
            "R15-CRIT-05: candidate 5 MUST NOT be admitted while B' = 1 + 1 > f'(4) = 1"
        );
        assert_eq!(plan_n4.new_committee, vec![1, 2, 3, 4]);

        // 3. R15-CRIT-05: Safe single-epoch growth strictly preserves `old_f + admitted <= new_f`:
        //    - Unsafe N = 3f + 1 starts (4, 7, 10, 13) with 0 proven ejections MUST admit 0!
        //    - Safe N = 3f + 3 starts (6 -> 7, 9 -> 10, 12 -> 13, 15 -> 16) safely admit +1!
        for &(start_n, expected_step_n) in &[
            (4usize, 4usize),
            (6, 7),
            (7, 7),
            (9, 10),
            (10, 10),
            (12, 13),
            (13, 13),
            (15, 16),
        ] {
            let init: Vec<ValidatorId> = (1..=start_n as u64).collect();
            let mut m = DynamicCommitteeManager::new(init, 2, 16).unwrap();
            let q = m.bft_params().threshold;
            let mut next_id = start_n as u64 + 1;
            for _ in 0..6 {
                if next_id > 25 {
                    break;
                }
                m.register_bonded_candidate(next_id).unwrap();
                let tr = CandidateTrial::generate_passing(next_id, 1, m.epoch_beacon(), 0.1, 0.01, 2 * 1024 * 1024);
                let sg = keys[&next_id].sign_message(&tr.sign_bytes());
                let dig = m.submit_candidate_trial(tr, &sg, &auth).unwrap();
                for e in 1..=q as u64 {
                    let (sk, vk) = CwMacKey::generate_pair();
                    m.record_trial_endorsement(TrialEndorsement::sign(e, next_id, 1, dig, sk), vk).unwrap();
                }
                next_id += 1;
            }
            let p = m.plan_next_epoch_committee().unwrap();
            assert_eq!(
                p.new_committee.len(),
                expected_step_n,
                "R15-CRIT-05: committee N={start_n} must strictly yield N'={expected_step_n}"
            );
            assert!(
                p.old_bft.max_faults + p.admitted_validators.len() <= p.new_bft.max_faults,
                "R15-CRIT-05: BFT/Shamir/BGW fault bound violated at N={start_n}"
            );
        }

        // 4. H-26: Un-ejected Byzantine share corruptions (f = 1 at N = 4 AND f = 2 at N = 7)
        //    MUST be uniquely localized by BGW t = f + 1 and reshared cleanly with exact secret!
        let mut mgr4 = DynamicCommitteeManager::new(vec![1, 2, 3, 4], 2, 16).unwrap();
        let mut s4 = split_secret(123_456_789, mgr4.bft_params().shamir_threshold(), &[1, 2, 3, 4]).unwrap();
        // Un-ejected Byzantine V1 (inside default reshare_quorum!) corrupts its share!
        s4[0] = Share::new(s4[0].x, add_mod(s4[0].y(), 999)).unwrap();
        let mut l4 = BTreeMap::new();
        l4.insert(1u64, s4);
        let r4 = mgr4.execute_epoch_transition(&l4).expect("H-26: N=4 f=1 un-ejected corruption must reshare");
        assert_eq!(
            reconstruct_secret(&r4.reshare.redistributed_accounts[&1][..2], 2).unwrap(),
            123_456_789
        );

        let mut mgr7 = DynamicCommitteeManager::new(vec![1, 2, 3, 4, 5, 6, 7], 2, 16).unwrap();
        let mut s7 = split_secret(987_654_321, mgr7.bft_params().shamir_threshold(), &[1, 2, 3, 4, 5, 6, 7]).unwrap();
        // Two un-ejected Byzantine validators V1 and V2 corrupt their shares (f = 2 at N = 7)!
        s7[0] = Share::new(s7[0].x, add_mod(s7[0].y(), 111)).unwrap();
        s7[1] = Share::new(s7[1].x, add_mod(s7[1].y(), 222)).unwrap();
        let mut l7 = BTreeMap::new();
        l7.insert(1u64, s7);
        let r7 = mgr7.execute_epoch_transition(&l7).expect("H-26: N=7 f=2 un-ejected corruptions must reshare");
        assert_eq!(
            reconstruct_secret(&r7.reshare.redistributed_accounts[&1][..3], 3).unwrap(),
            987_654_321
        );
    }

    #[test]
    fn test_r9_c10_h18_m22_sha3_roots_berlekamp_welch_19_and_trial_digest() {
        // C-10: Attempting to forge a second-preimage balance set against compute_checkpoint_state_root
        // MUST fail because state roots use full 256-bit SHA3-256 Merkle roots (not public-r poly hash).
        let mut bal_a = BTreeMap::new();
        bal_a.insert(1u64, 1_000u128);
        bal_a.insert(2u64, 2_000u128);
        let mut bal_b = BTreeMap::new();
        bal_b.insert(1u64, 1_000u128 + 7);
        bal_b.insert(2u64, 2_000u128 - 7);
        let comm = [1u64, 2, 3, 4];
        let dig_a = compute_checkpoint_state_root_digest(7, 1, 1, 10, 0, &comm, 3, &bal_a);
        let dig_b = compute_checkpoint_state_root_digest(7, 1, 1, 10, 0, &comm, 3, &bal_b);
        assert_ne!(dig_a, dig_b);
        assert_ne!(
            compute_checkpoint_state_root(7, 1, 1, 10, 0, &comm, 3, &bal_a),
            compute_checkpoint_state_root(7, 1, 1, 10, 0, &comm, 3, &bal_b)
        );
        // Secret-shared ledger root also uses SHA3-256 Merkle digests.
        let s_a = split_secret(100, 2, &comm).unwrap();
        let mut s_b = s_a.clone();
        s_b[0] = Share::new(s_b[0].x, add_mod(s_b[0].y(), 1)).unwrap();
        let mut map_a = BTreeMap::new();
        map_a.insert(1u64, s_a);
        let mut map_b = BTreeMap::new();
        map_b.insert(1u64, s_b);
        assert_ne!(
            compute_secret_shared_ledger_root_digest(7, 1, &comm, 2, &map_a),
            compute_secret_shared_ledger_root_digest(7, 1, &comm, 2, &map_b)
        );

        // H-18: N = 19, f = 6, t = 7 (BGW f+1) with 3 un-ejected Byzantine share corruptions
        // (would hang or fail under brute-force combinations!) MUST localize ALL 3 via Berlekamp-Welch!
        let ids19: Vec<ValidatorId> = (1..=19).collect();
        let mut shares19 = split_secret(42_424_242, 7, &ids19).unwrap();
        for &idx in &[0usize, 6, 12] {
            shares19[idx] = Share::new(shares19[idx].x, add_mod(shares19[idx].y(), 777 + idx as u128)).unwrap();
        }
        let report19 = verify_committee_shares(&shares19, 7).unwrap();
        assert!(!report19.is_consistent);
        assert_eq!(
            report19.suspected_validators,
            vec![1, 7, 13],
            "H-18: N=19 t=7 with 3 Byzantine corruptions must localize all 3 in polynomial time"
        );
        let mut mgr19 = DynamicCommitteeManager::new(ids19, 2, 32).unwrap();
        let mut ledger19 = BTreeMap::new();
        ledger19.insert(1u64, shares19);
        let receipt19 = mgr19
            .execute_epoch_transition_with_beacon(&ledger19, 0x9999)
            .expect("H-18: N=19 resharing with 3 Byzantine corruptions must not deadlock");
        assert_eq!(
            reconstruct_secret(&receipt19.reshare.redistributed_accounts[&1][..7], 7).unwrap(),
            42_424_242
        );

        // M-22: CandidateTrial::digest() and expected_challenge_response() use collision-resistant SHA3-256.
        let t1 = CandidateTrial::generate_passing(5, 1, 0xCAFE, 0.1, 0.01, 2 * 1024 * 1024);
        let mut t2 = t1.clone();
        t2.beaver_a = add_mod(t2.beaver_a, 1);
        t2.beaver_b = sub_mod(t2.beaver_b, 1);
        assert_ne!(t1.digest_256(), t2.digest_256());
        assert_ne!(t1.digest(), t2.digest());
        assert_eq!(t1.challenge_response, t1.expected_challenge_response());
    }

    #[test]
    fn test_r14_h11_h12_h13_m06_dynamic_quorum_adversarial_regressions() {
        use crate::safety_finality::{
            BlockHeader, EquivocationProof, GENESIS_HEADER_HASH, HashOtsValidatorKey,
            ValidatorAuthRegistry, VotePhase,
        };

        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = BTreeMap::new();
        for vid in 1..=7u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 100) as u8; 32], 5);
            auth.register_public_key(k.public_key());
            keys.insert(vid, k);
        }

        // 1. H-11: slash_with_equivocation_proof MUST reject mismatched shard_id AND cross-epoch
        //    proofs straddling a recorded Glass-Break recovery boundary!
        let mut mgr = DynamicCommitteeManager::new(vec![1, 2, 3, 4], 2, 16).unwrap();
        mgr.set_shard_id(3);
        mgr.record_recovery_boundary(10, 5);
        let make_hdr = |shard_id: u16, height: u64, epoch: u64, salt: u8| BlockHeader {
            shard_id,
            height,
            epoch,
            view: 0,
            proposer_id: 1,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: [salt; 32],
            state_root: [0x22; 32],
            validator_set_root: [0x33; 32],
            nullifier_root: [0x44; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 100 + height,
        };
        let wrong_shard_a = make_hdr(9, 11, 5, 0x10);
        let wrong_shard_b = make_hdr(9, 11, 5, 0x11);
        let wrong_shard_eq = EquivocationProof {
            validator_id: 1,
            height: 11,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            sig_a: keys[&1].sign_message(&wrong_shard_a.vote_sign_bytes(VotePhase::Commit)),
            header_a: wrong_shard_a,
            sig_b: keys[&1].sign_message(&wrong_shard_b.vote_sign_bytes(VotePhase::Commit)),
            header_b: wrong_shard_b,
        };
        assert!(
            mgr.slash_with_equivocation_proof(&wrong_shard_eq, &auth)
                .is_err(),
            "H-11: cross-shard equivocation proof MUST be rejected"
        );
        let pre_rec = make_hdr(3, 11, 4, 0x20);
        let post_rec = make_hdr(3, 11, 5, 0x21);
        let straddle_eq = EquivocationProof {
            validator_id: 1,
            height: 11,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            sig_a: keys[&1].sign_message(&pre_rec.vote_sign_bytes(VotePhase::Commit)),
            header_a: pre_rec,
            sig_b: keys[&1].sign_message(&post_rec.vote_sign_bytes(VotePhase::Commit)),
            header_b: post_rec,
        };
        assert!(
            mgr.slash_with_equivocation_proof(&straddle_eq, &auth)
                .is_err(),
            "H-11: cross-epoch equivocation straddling recovery boundary MUST NOT slash honest survivor"
        );
        assert_eq!(mgr.validator_status(1), Some(&ValidatorStatus::Active));

        // M-06: slash_and_schedule_ejection MUST reject oversized (> committee.len()) and duplicate
        // validator_id attestation slices BEFORE running WOTS+ verification!
        let attest_msg = DynamicCommitteeManager::ejection_attestation_sign_bytes(
            0,
            4,
            &EjectionReason::FailedProofOfPadAudit,
        );
        let s1 = keys[&1].sign_message(&attest_msg);
        let s2 = keys[&2].sign_message(&attest_msg);
        let s3 = keys[&3].sign_message(&attest_msg);
        assert!(
            mgr.slash_and_schedule_ejection(
                4,
                EjectionReason::FailedProofOfPadAudit,
                &[s1.clone(), s1.clone(), s2.clone(), s3.clone()],
                &auth,
            )
            .is_err(),
            "M-06: duplicate attestation signer MUST be rejected"
        );
        assert!(
            mgr.slash_and_schedule_ejection(
                4,
                EjectionReason::FailedProofOfPadAudit,
                &[s1.clone(), s2.clone(), s3.clone(), s1.clone(), s2.clone()],
                &auth,
            )
            .is_err(),
            "M-06: oversized attestation slice (> committee.len()) MUST be rejected"
        );

        // 2. H-12: Berlekamp-Welch-localized share corruptor MUST be automatically marked
        //    `ScheduledForEjection { reason: EjectionReason::MpcSubShareFault }` and reported in
        //    `receipt.detected_share_faults`!
        let ids7: Vec<ValidatorId> = (1..=7).collect();
        let mut shares7 = split_secret(999_999, 3, &ids7).unwrap();
        // Validator 7 presents a corrupted Shamir share.
        shares7[6] = Share::new(shares7[6].x, add_mod(shares7[6].y(), 12345)).unwrap();
        let mut ledger7 = BTreeMap::new();
        ledger7.insert(1u64, shares7);
        let mut mgr7 = DynamicCommitteeManager::new(ids7, 2, 16).unwrap();
        let receipt7 = mgr7
            .execute_epoch_transition_with_beacon(&ledger7, 0xABCD)
            .expect("H-12: reshare with 1 Byzantine corruptor must succeed");
        assert_eq!(
            receipt7.detected_share_faults,
            vec![7],
            "H-12: EpochTransitionReceipt MUST report localized share corruptor [7]"
        );
        assert_eq!(
            mgr7.validator_status(7),
            Some(&ValidatorStatus::ScheduledForEjection {
                reason: EjectionReason::MpcSubShareFault
            }),
            "H-12: localized share corruptor MUST be scheduled for MpcSubShareFault ejection"
        );

        // 3. H-13 & M-06: PrunedCheckpointLedger in Hybrid-Dual mode (require_hybrid_dual = true,
        //    ZERO local IT shares) MUST finalize checkpoints, pass BOTH
        //    `verify_checkpoint_chain_with_verifier` AND `verify_checkpoint_chain()`, and reject
        //    duplicate/oversized `checkpoint_sigs`!
        struct AllowAllTxAuth;
        impl TransferAuthVerifier for AllowAllTxAuth {
            fn verify_transfer(
                &self,
                _tx: &BalanceTransfer,
                _auth_proof: &[u8],
            ) -> Result<[u8; 32], &'static str> {
                Ok([0x11; 32])
            }
        }
        auth.require_hybrid_dual = true;
        let mut init_bal = BTreeMap::new();
        init_bal.insert(1u64, 1_000u128);
        let mut pcl = PrunedCheckpointLedger::new(2, 2, vec![1, 2, 3, 4], init_bal).unwrap();
        pcl.finalize_block_authenticated(1, &[], Vec::new(), &AllowAllTxAuth, &[], &auth)
            .unwrap();
        let preview = pcl.preview_next_checkpoint(&[]).unwrap().unwrap();
        let cp_msg = preview.sign_bytes();
        let cs1 = keys[&1].sign_message(&cp_msg);
        let cs2 = keys[&2].sign_message(&cp_msg);
        let cs3 = keys[&3].sign_message(&cp_msg);
        // M-06: duplicate signer or > committee.len() rejected BEFORE WOTS+!
        assert!(
            pcl.finalize_block_authenticated(
                2,
                &[],
                Vec::new(),
                &AllowAllTxAuth,
                &[cs1.clone(), cs1.clone(), cs2.clone(), cs3.clone()],
                &auth,
            )
            .is_err(),
            "M-06: duplicate signer in checkpoint_sigs MUST be rejected"
        );
        assert!(
            pcl.finalize_block_authenticated(
                2,
                &[],
                Vec::new(),
                &AllowAllTxAuth,
                &[cs1.clone(), cs2.clone(), cs3.clone(), cs1.clone(), cs2.clone()],
                &auth,
            )
            .is_err(),
            "M-06: oversized checkpoint_sigs (> committee.len()) MUST be rejected"
        );
        // Clean Hybrid-Dual checkpoint finalization succeeds without local IT shares!
        pcl.finalize_block_authenticated(
            2,
            &[],
            Vec::new(),
            &AllowAllTxAuth,
            &[cs1, cs2, cs3],
            &auth,
        )
        .expect("H-13: finalize_block_authenticated MUST succeed in Hybrid-Dual mode");
        pcl.verify_checkpoint_chain_with_verifier(&auth)
            .expect("H-13: verify_checkpoint_chain_with_verifier MUST succeed in Hybrid-Dual mode");
        pcl.verify_checkpoint_chain()
            .expect("H-13: verify_checkpoint_chain() MUST genuinely verify finalized checkpoints");
    }

    #[test]
    fn test_r15_crit05_bond_diversity_and_unprobated_fault_budget_enforced_in_manager() {
        // R15-CRIT-05: Verify DynamicCommitteeManager enforces:
        // 1. CoreBondPolicy filtering in plan_next_epoch_committee,
        // 2. 4D QuorumDiversityPolicy enforcement in plan_next_epoch_committee.
        let mut auth = crate::safety_finality::ValidatorAuthRegistry::new();
        let mut keys = BTreeMap::new();
        for vid in [10u64, 11u64] {
            let k = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                vid,
                [(vid + 150) as u8; 32],
                5,
            );
            auth.register_public_key(k.public_key());
            keys.insert(vid, k);
        }

        let mut mgr = DynamicCommitteeManager::new(vec![1, 2, 3, 4, 5, 6], 1, 16).unwrap();
        let mut bp = CoreBondPolicy::default();
        bp.min_bond_per_seat = 1_000;
        mgr.set_bond_policy(bp).unwrap();
        mgr.set_diversity_policy(QuorumDiversityPolicy::default());

        let prof = |i: usize| QuorumDiversityProfile {
            os_family: i as u8,
            cpu_isa: i as u8,
            compiler_lineage: i as u8,
            asn: 65_000 + i as u32,
            geo_cell_id: (100 + i) as u16,
        };
        for id in 1..=6u64 {
            mgr.register_validator_profile(id, prof((id - 1) as usize));
            mgr.register_validator_bond(id, 1_000);
        }

        let admit_candidate = |mgr: &mut DynamicCommitteeManager, cid: u64| {
            mgr.register_bonded_candidate(cid).unwrap();
            let tr = CandidateTrial::generate_passing(
                cid,
                1,
                mgr.epoch_beacon(),
                0.1,
                0.01,
                2 * 1024 * 1024,
            );
            let sig = keys[&cid].sign_message(&tr.sign_bytes());
            let d = mgr.submit_candidate_trial(tr, &sig, &auth).unwrap();
            let threshold = mgr.bft_params().threshold as u64;
            for e in 1..=threshold {
                let (sk, vk) = CwMacKey::generate_pair();
                mgr.record_trial_endorsement(TrialEndorsement::sign(e, cid, 1, d, sk), vk)
                    .unwrap();
            }
        };

        // Candidate 10 is under-bonded (500 < 1_000) -> MUST be skipped!
        mgr.register_validator_profile(10, prof(6));
        mgr.register_validator_bond(10, 500);
        admit_candidate(&mut mgr, 10);
        assert_eq!(mgr.admitted_candidates(), &[10]);

        let plan_underbonded = mgr.plan_next_epoch_committee().unwrap();
        assert_eq!(
            plan_underbonded.new_committee.len(),
            6,
            "R15-CRIT-05: under-bonded candidate MUST NOT be admitted into Core"
        );

        // Candidate 11 has sufficient bond, but shares identical OS/CPU/Compiler/ASN/Geo with {1, 5}
        // (putting 3 of 7 on the same ASN/Geo/OS -> exceeds f'(7)=2!) -> MUST be blocked by diversity!
        mgr.register_validator_profile(11, prof(0));
        mgr.register_validator_bond(11, 1_000);
        admit_candidate(&mut mgr, 11);
        let plan_monoculture = mgr.plan_next_epoch_committee().unwrap();
        assert_eq!(
            plan_monoculture.new_committee.len(),
            6,
            "R15-CRIT-05: monoculture candidate violating 4D QuorumDiversityPolicy MUST be blocked"
        );

        // Now give candidate 10 full bond (1_000) with diverse profile -> safe 6 -> 7 admission succeeds!
        mgr.register_validator_bond(10, 1_000);
        let plan_ok = mgr.plan_next_epoch_committee().unwrap();
        assert_eq!(plan_ok.new_committee, vec![1, 2, 3, 4, 5, 6, 10]);
        assert_eq!(plan_ok.admitted_validators, vec![10]);
    }

    #[test]
    fn test_r16_crit05_high07_no_unchecked_zero_fallback_shamir_privacy_diversity_and_n4_liveness() {
        // 1. CRIT-05 (Shamir Privacy): On N = 7 (f = 2), scheduling 1 honest validator via
        //    MissedEpochs MUST NOT shrink 7 -> 6 (which would drop t_shamir from 3 to 2 == f)!
        let mut mgr7 = DynamicCommitteeManager::new(vec![1, 2, 3, 4, 5, 6, 7], 1, 16).unwrap();
        let sched = mgr7.record_epoch_liveness(&[1, 2, 3, 4, 5, 6]);
        assert_eq!(sched, vec![7]);
        let plan7 = mgr7.plan_next_epoch_committee().unwrap();
        assert!(
            plan7.ejected_validators.is_empty(),
            "R16-CRIT-05: non-Byzantine ejection on N=7 MUST be deferred rather than shrinking to N=6 (t_shamir=2==f)"
        );
        assert_eq!(plan7.new_committee.len(), 7);
        assert_eq!(plan7.new_bft.shamir_threshold(), 3);

        // 2. CRIT-05 (4D Diversity Policy): On N = 7 (f = 2) with 2 validators sharing os_family=0,
        //    a PROVEN Byzantine ejection of validator 7 leaves 6 validators where max_per_os_family(6) = 1
        //    is violated (`count = 2 > 1`)! With 0 queued diverse candidates, plan_next_epoch_committee
        //    MUST fail closed with DiversityPolicyViolation instead of silently accepting via fallback 0!
        let mut mgr_div = DynamicCommitteeManager::new(vec![1, 2, 3, 4, 5, 6, 7], 1, 16).unwrap();
        mgr_div.set_diversity_policy(QuorumDiversityPolicy::default());
        for id in 1..=7u64 {
            let os = if id <= 2 { 0u8 } else { id as u8 };
            mgr_div.register_validator_profile(
                id,
                QuorumDiversityProfile {
                    os_family: os,
                    cpu_isa: id as u8,
                    compiler_lineage: id as u8,
                    asn: 65_000 + id as u32,
                    geo_cell_id: (100 + id) as u16,
                },
            );
        }
        let mut auth7 = crate::safety_finality::ValidatorAuthRegistry::new();
        let mut keys7 = BTreeMap::new();
        for id in 1..=7u64 {
            let k = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                id,
                [(id + 200) as u8; 32],
                5,
            );
            auth7.register_public_key(k.public_key());
            keys7.insert(id, k);
        }
        let msg_eq = DynamicCommitteeManager::ejection_attestation_sign_bytes(
            0,
            7,
            &EjectionReason::Equivocation,
        );
        let sigs_eq: Vec<_> = (1..=5u64)
            .map(|id| keys7[&id].sign_message(&msg_eq))
            .collect();
        mgr_div
            .slash_and_schedule_ejection(7, EjectionReason::Equivocation, &sigs_eq, &auth7)
            .unwrap();
        assert!(
            matches!(
                mgr_div.plan_next_epoch_committee(),
                Err(DynamicQuorumError::DiversityPolicyViolation {
                    dimension: "os_family",
                    ..
                })
            ),
            "R16-CRIT-05: violating 4D diversity at candidate_count=0 MUST return DiversityPolicyViolation, never silently accept!"
        );

        // 3. HIGH-07: Single offline / FailedProofOfPadAudit validator on N = 4 MUST NOT deadlock
        //    epoch transitions, AND resuming participation clears MissedEpochs back to Active!
        let mut mgr4 = DynamicCommitteeManager::new(vec![1, 2, 3, 4], 1, 16).unwrap();
        let mut ledger4 = BTreeMap::new();
        for acct in 1..=4u64 {
            ledger4.insert(
                acct,
                split_secret(
                    acct as u128 * 100,
                    mgr4.bft_params().shamir_threshold(),
                    mgr4.committee(),
                )
                .unwrap(),
            );
        }
        let sched4 = mgr4.record_epoch_liveness(&[1, 2, 3]);
        assert_eq!(sched4, vec![4]);
        let receipt4 = mgr4
            .execute_epoch_transition(&ledger4)
            .expect("R16-HIGH-07: N=4 with 1 offline validator MUST transition cleanly without deadlock!");
        assert_eq!(receipt4.plan.new_committee, vec![1, 2, 3, 4]);
        assert!(receipt4.plan.ejected_validators.is_empty());
        assert!(matches!(
            mgr4.validator_status(4),
            Some(ValidatorStatus::ScheduledForEjection {
                reason: EjectionReason::MissedEpochs { .. }
            })
        ));
        // Now validator 4 comes back online -> MissedEpochs status MUST clear back to Active!
        let sched_back = mgr4.record_epoch_liveness(&[1, 2, 3, 4]);
        assert!(sched_back.is_empty());
        assert_eq!(
            mgr4.validator_status(4),
            Some(&ValidatorStatus::Active),
            "R16-HIGH-07: resuming participation MUST clear MissedEpochs ScheduledForEjection back to Active"
        );
    }
}
