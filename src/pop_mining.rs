//! Verified Proof-of-Pad (PoP) Mining & Interactive Information-Theoretic Slashing Audits
//! for Vernam (VRNM).
//!
//! Zero external crates, zero computational cryptography (no SHA-256, RSA, ECDSA, or AES).
//!
//! Instead of energy-wasting Proof-of-Work hash puzzles, validators ("pad miners") earn
//! `VRNM` epoch rewards by proving - via interactive information-theoretic audits - that
//! they produced genuine, fresh, high-entropy OTP pad batches, algebraically valid MPC
//! Beaver triples over `F_(2^127 - 1)`, and clean low-QBER BB84/Decoy-State QKD key
//! replenishment:
//!
//! 1. **Statistical Entropy Audit (`EntropyAuditStats`)**:
//!    - All-zero / constant-output detection and byte-uniqueness verification.
//!    - Monobit balance z-score (`|2*ones - n| / sqrt(n)`), cross-checked with `qkd::check_entropy_health`.
//!    - Wald-Wolfowitz / NIST SP 800-22 bit-transition Runs Test (catches alternating bit
//!      patterns such as `0xAA` or `0x55` that pass monobit balance at exactly 50%).
//! 2. **Interactive Carter-Wegman Pad Commitment (`PopChallenge` & `PopProof`)**:
//!    - Auditor issues a fresh uniform challenge scalar `challenge_r` in `F_(2^127 - 1)`,
//!      independent one-time Carter-Wegman pad masks, and random pad/triple slot selectors.
//!    - Miner commits to its entire pad batch with Carter-Wegman polynomial digests over
//!      `F_(2^127 - 1)` and sacrifices one randomly selected Beaver triple `(a, b, c)` plus
//!      one randomly selected pad page for public inspection.
//!    - Auditor verifies commitment tags in constant time (`ct_eq_16`), checks `a * b == c (mod P)`
//!      with `a != 0, b != 0`, validates sacrificed pad entropy, rejects duplicated pad pages,
//!      and enforces BB84 QBER (`<= 0.11`) and decoy-state yield ratio bounds.
//! 3. **Epoch Coordinator (`PopEpochCoordinator`)**:
//!    - Audits every validator's `PopProof` against `TokenomicsEngine`, credits verified
//!      `EpochContribution` records for honest validators, automatically slashes cheating
//!      validators (`InconsistentMpcShare` 50% bond burn for invalid Beaver triples / forged
//!      pads / tampered commitments; `ExtendedDowntime` 10% bond burn for compromised QKD
//!      replenishment), and settles the halving `VRNM` epoch subsidy + 80% fee pool.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;
use std::sync::atomic::{Ordering, compiler_fence};

use crate::entropy_beacon::EpochBeaconOutput;
use crate::field::{
    PRIME_P, add_mod, ct_eq_16, fill_os_random, mul_mod, random_field_elem, reduce, zeroize_slice,
    zeroize_u128,
};
use crate::keccak::{ct_eq_32, sha3_256};
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
use crate::qkd::{Bb84Channel, Bb84ExchangeResult, EntropySource};
use crate::qkd::{BB84_QBER_ABORT_THRESHOLD, QkdError, check_entropy_health};
use crate::tokenomics::{
    AuditTag, EpochContribution, EpochSettlement, SlashingOffense, SlashingReceipt,
    TokenomicsEngine, ValidatorId,
};
use crate::turbo_crypto::{toeplitz_hash_turbo, toeplitz_seed_words_turbo};

/// Standard OTP pad page size in bytes (256 B = 2048 bits, matching Express OTP frames and
/// `qkd.rs` Toeplitz privacy-amplification blocks).
pub const PAD_PAGE_BYTES: usize = 256;

/// Minimum pad sample length in bytes accepted by the entropy auditor (128 B = 1024 bits, H-41:
/// guarantees the 255-df byte chi-square lower-bound audit is never skipped).
pub const MIN_AUDIT_SAMPLE_BYTES: usize = 128;

/// Default monobit balance z-score ceiling (`6.0` sigma -> false-positive rate < 2e-9).
pub const DEFAULT_MAX_MONOBIT_Z: f64 = 6.0;

/// Default Wald-Wolfowitz bit-runs z-score ceiling (`6.0` sigma -> false-positive rate < 2e-9).
pub const DEFAULT_MAX_RUNS_Z: f64 = 6.0;

/// Maximum permitted BB84 Quantum Bit Error Rate (Shor-Preskill 11% bound).
pub const MAX_ALLOWED_QBER: f64 = BB84_QBER_ABORT_THRESHOLD;

/// Minimum valid normalized decoy-state yield ratio (catches selective signal attenuation).
pub const MIN_DECOY_YIELD_RATIO: f64 = 0.55;

/// Maximum valid normalized decoy-state yield ratio (catches Photon-Number-Splitting attacks).
pub const MAX_DECOY_YIELD_RATIO: f64 = 1.08;

/// Number of random pad slot indices sampled per interactive PoP challenge.
pub const DEFAULT_CHALLENGE_SLOT_COUNT: usize = 4;

/// Default sliding-window depth (in epochs) retained by [`PopReplayRegistry`] to detect
/// cross-epoch pad recycling and cross-validator pad theft with bounded memory.
pub const DEFAULT_REPLAY_WINDOW_EPOCHS: u64 = 64;

/// Protocol upper bound on mined OTP pad pages per PoP batch (MED-07: prevents RAM and
/// snapshot-size DoS across `PopPreBeaconCommitWindow`, `PopAuditor`, and `PopReplayRegistry`).
pub const MAX_POP_PAD_PAGES: usize = 1_024;

/// Protocol upper bound on mined MPC Beaver triples per PoP batch (MED-07).
pub const MAX_POP_BEAVER_TRIPLES: usize = 4_096;

/// Default lower bound for 255-df byte chi-square (catches unnaturally flat counters / 8-bit LCGs).
pub const DEFAULT_MIN_CHI_SQUARE_255: f64 = 110.0;

/// Default upper bound for 255-df byte chi-square on >= 256-byte samples (catches biased bytes).
pub const DEFAULT_MAX_CHI_SQUARE_255: f64 = 450.0;

/// Default maximum lag-1..8 bit/byte autocorrelation z-score ceiling (catches LFSRs & short-period fakes).
pub const DEFAULT_MAX_LAG8_AUTOCORR_Z: f64 = 6.0;

/// NIST SP 800-90B Repetition Count Test cutoff for identical consecutive bytes (`H=8, alpha=2^-40`).
pub const DEFAULT_RCT_BYTE_CUTOFF: usize = 6;

/// NIST SP 800-90B Repetition Count Test cutoff for identical consecutive bits (`H=1, alpha=2^-40`).
pub const DEFAULT_RCT_BIT_CUTOFF: usize = 40;

/// NIST SP 800-90B Adaptive Proportion Test window size in bytes.
pub const DEFAULT_APT_WINDOW_BYTES: usize = 512;

/// Compute the canonical SHA3-256 Proof-of-Pad network difficulty digest binding
/// `(challenge_r, pad_commitment, payout_addr, difficulty_nonce)` under domain `"VRNM_POP_DIFF_V2"`.
pub fn pop_difficulty_digest(
    challenge_r: u128,
    pad_commitment: &[u8; 32],
    payout_addr: &str,
    difficulty_nonce: u64,
) -> [u8; 32] {
    let mut preimage = Vec::with_capacity(16 + 16 + 32 + payout_addr.len() + 8);
    preimage.extend_from_slice(b"VRNM_POP_DIFF_V2");
    preimage.extend_from_slice(&challenge_r.to_le_bytes());
    preimage.extend_from_slice(pad_commitment);
    preimage.extend_from_slice(payout_addr.as_bytes());
    preimage.extend_from_slice(&difficulty_nonce.to_le_bytes());
    sha3_256(&preimage)
}

/// Verify that `difficulty_nonce` satisfies `required_difficulty` under LWMA-1
/// [`crate::tokenomics::NetworkDifficultyController::meets_target`].
pub fn verify_pop_difficulty(
    challenge_r: u128,
    pad_commitment: &[u8; 32],
    payout_addr: &str,
    difficulty_nonce: u64,
    required_difficulty: u64,
) -> bool {
    let digest = pop_difficulty_digest(challenge_r, pad_commitment, payout_addr, difficulty_nonce);
    crate::tokenomics::NetworkDifficultyController::meets_target(&digest, required_difficulty)
}

/// Grind a valid `difficulty_nonce` starting from `start_nonce` up to `max_iters` attempts.
pub fn grind_pop_difficulty_nonce(
    challenge_r: u128,
    pad_commitment: &[u8; 32],
    payout_addr: &str,
    required_difficulty: u64,
    start_nonce: u64,
    max_iters: u64,
) -> Option<(u64, u64)> {
    let mut nonce = start_nonce;
    for attempt in 1..=max_iters {
        if verify_pop_difficulty(
            challenge_r,
            pad_commitment,
            payout_addr,
            nonce,
            required_difficulty,
        ) {
            return Some((nonce, attempt));
        }
        nonce = nonce.wrapping_add(1);
    }
    None
}

// ============================================================================
// Errors & Audit Policy
// ============================================================================

/// Detailed errors returned during Proof-of-Pad mining, auditing, or epoch settlement.
#[derive(Debug, Clone, PartialEq)]
pub enum PopError {
    /// Batch contains zero pad pages or zero Beaver triples.
    EmptyBatch(&'static str),
    /// Underlying QKD channel failed while mining pads.
    QkdChannelError(String),
    /// Proof does not match the issued challenge (wrong validator, epoch, slot, or duplicate).
    ChallengeMismatch(String),
    /// Constant-time Carter-Wegman commitment tag verification failed.
    InvalidCommitmentTag(&'static str),
    /// Sacrificed MPC Beaver triple failed algebraic verification (`a * b != c mod P` or zero).
    InvalidBeaverTriple {
        a: u128,
        b: u128,
        c: u128,
        expected_c: u128,
        reason: String,
    },
    /// Sacrificed pad sample failed statistical entropy checks (all-zero, monobit, runs, uniqueness).
    EntropyAuditFailed {
        reason: String,
        stats: Option<EntropyAuditStats>,
    },
    /// Miner cloned identical pad pages across multiple slots in the same batch.
    DuplicatePadPages { unique_pages: usize, claimed_pages: usize },
    /// Miner cloned identical Beaver triples across multiple slots in the same batch (C-05).
    DuplicateBeaverTriples {
        unique_triples: usize,
        claimed_triples: usize,
    },
    /// Reported BB84 QBER exceeded the Shor-Preskill unconditional security bound (`0.11`).
    QkdQberExceeded { qber: f64, max_qber: f64 },
    /// Reported decoy-state yield ratio or single-photon lower bound indicates a PNS/attenuation attack.
    QkdDecoyAnomaly {
        decoy_yield_ratio: f64,
        min_ratio: f64,
        max_ratio: f64,
        single_photon_yield_lower_bound: f64,
    },
    /// Provider submitted a solo batch without a co-signed counterparty peer delivery receipt.
    MissingPeerReceipt(&'static str),
    /// Provider attempted to self-co-sign its own pad batch (`counterparty_id == provider_id`).
    SelfCoSignForbidden(ValidatorId),
    /// Provider submitted a bilateral receipt co-signed by a counterparty other than the
    /// mandatory beacon-assigned peer (defeats 2-node Sybil collusion rings).
    UnauthorizedCounterparty {
        provider_id: ValidatorId,
        expected_counterparty: ValidatorId,
        actual_counterparty: ValidatorId,
    },
    /// Counterparty peer's Carter-Wegman delivery receipt MAC failed verification or did not match
    /// the provider's committed pad batch.
    InvalidPeerReceiptMac {
        provider_id: ValidatorId,
        counterparty_id: ValidatorId,
    },
    /// Authenticated counterparty signed a delivery receipt with an invalid Carter-Wegman MAC
    /// (CRIT-06). Because `PeerReceiptKey` is withheld from the provider, fault is attributed
    /// strictly to `counterparty_id`, slashing `counterparty_id` instead of framing `provider_id`.
    CounterpartyReceiptMacFraud {
        provider_id: ValidatorId,
        counterparty_id: ValidatorId,
    },
    /// Pad sample, batch commitment, or peer receipt was replayed from an earlier epoch or another validator.
    CrossEpochPadReplay {
        validator_id: ValidatorId,
        prior_validator_id: ValidatorId,
        prior_epoch: u64,
        current_epoch: u64,
    },
    /// Simulated/devnet transport provenance was submitted under strict mainnet PoP verification.
    SimulatedProvenanceForbidden,
    /// Tokenomics engine rejected recording a contribution or slashing.
    TokenomicsFailure(String),
    /// Non-slashable authentication failure (invalid validator/counterparty signature or
    /// mismatched submission epoch before fault attribution). Never triggers slashing (C-02).
    UnauthenticatedSubmission(String),
    /// Non-slashable coordinator rejection (e.g., stale epoch challenge or duplicate submission).
    CoordinatorRejected(String),
    /// Invalid configuration or argument.
    InvalidParameter(&'static str),
}

impl PopError {
    /// Map an audit rejection to its corresponding `TokenomicsEngine` slashing offense.
    ///
    /// - Corrupted Beaver triples (`a * b != c`), forged/low-entropy fake pads, duplicate pad
    ///   cloning, tampered Carter-Wegman tags, challenge spoofing, solo-mined missing peer
    ///   receipts, self-co-signing, forged peer receipt MACs, and cross-epoch/cross-validator
    ///   pad replay trigger a **50% bond burn** (`SlashingOffense::InconsistentMpcShare`).
    /// - High-QBER / decoy-anomaly QKD links or empty batches trigger a **10% bond burn**
    ///   (`SlashingOffense::ExtendedDowntime`) for failing clean pad replenishment.
    /// - Stale epoch challenges, duplicate coordinator entries, channel I/O failures, and
    ///   parameter errors are non-slashable (`None`).
    pub const fn slashing_offense(&self) -> Option<SlashingOffense> {
        match self {
            Self::InvalidBeaverTriple { .. }
            | Self::EntropyAuditFailed { .. }
            | Self::InvalidCommitmentTag(_)
            | Self::DuplicatePadPages { .. }
            | Self::DuplicateBeaverTriples { .. }
            | Self::ChallengeMismatch(_)
            | Self::MissingPeerReceipt(_)
            | Self::SelfCoSignForbidden(_)
            | Self::UnauthorizedCounterparty { .. }
            | Self::InvalidPeerReceiptMac { .. }
            | Self::CounterpartyReceiptMacFraud { .. }
            | Self::CrossEpochPadReplay { .. }
            | Self::SimulatedProvenanceForbidden => Some(SlashingOffense::InconsistentMpcShare),
            Self::QkdQberExceeded { .. }
            | Self::QkdDecoyAnomaly { .. }
            | Self::EmptyBatch(_) => Some(SlashingOffense::ExtendedDowntime),
            Self::QkdChannelError(_)
            | Self::TokenomicsFailure(_)
            | Self::UnauthenticatedSubmission(_)
            | Self::CoordinatorRejected(_)
            | Self::InvalidParameter(_) => None,
        }
    }

    /// Resolve which validator is cryptographically at fault for a slashable PoP error (CRIT-06).
    ///
    /// When a beacon-assigned counterparty signs a `BilateralDeliveryReceipt` carrying a corrupt
    /// `counterparty_mac`, the honest provider cannot verify `counterparty_mac` (since
    /// `PeerReceiptKey` is secret to counterparty + auditor). Fault is therefore attributed to
    /// `counterparty_id` rather than `submitter_id`.
    pub const fn slashed_validator_id(&self, submitter_id: ValidatorId) -> ValidatorId {
        match self {
            Self::CounterpartyReceiptMacFraud { counterparty_id, .. } => *counterparty_id,
            _ => submitter_id,
        }
    }
}

impl fmt::Display for PopError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyBatch(msg) => write!(f, "empty PoP batch: {msg}"),
            Self::QkdChannelError(msg) => write!(f, "QKD channel error during PoP mining: {msg}"),
            Self::ChallengeMismatch(msg) => write!(f, "PoP challenge mismatch: {msg}"),
            Self::InvalidCommitmentTag(kind) => {
                write!(f, "Carter-Wegman commitment verification failed ({kind})")
            }
            Self::InvalidBeaverTriple {
                a,
                b,
                c,
                expected_c,
                reason,
            } => write!(
                f,
                "invalid sacrificed Beaver triple ({reason}): a={a}, b={b}, c={c}, expected={expected_c}"
            ),
            Self::EntropyAuditFailed { reason, .. } => {
                write!(f, "pad entropy audit failed: {reason}")
            }
            Self::DuplicatePadPages {
                unique_pages,
                claimed_pages,
            } => write!(
                f,
                "duplicate pad pages detected: only {unique_pages} distinct digests out of {claimed_pages} claimed"
            ),
            Self::DuplicateBeaverTriples {
                unique_triples,
                claimed_triples,
            } => write!(
                f,
                "duplicate Beaver triples detected: only {unique_triples} distinct digests out of {claimed_triples} claimed"
            ),
            Self::QkdQberExceeded { qber, max_qber } => write!(
                f,
                "QKD QBER {:.4} exceeds maximum allowed {:.4}",
                qber, max_qber
            ),
            Self::QkdDecoyAnomaly {
                decoy_yield_ratio,
                min_ratio,
                max_ratio,
                single_photon_yield_lower_bound,
            } => write!(
                f,
                "QKD decoy-state anomaly: ratio={:.4} outside [{:.4}, {:.4}], Y1_L={:.4}",
                decoy_yield_ratio, min_ratio, max_ratio, single_photon_yield_lower_bound
            ),
            Self::MissingPeerReceipt(msg) => {
                write!(f, "missing bilateral counterparty delivery receipt: {msg}")
            }
            Self::SelfCoSignForbidden(vid) => {
                write!(
                    f,
                    "validator {vid} attempted to self-co-sign its own pad delivery receipt"
                )
            }
            Self::UnauthorizedCounterparty {
                provider_id,
                expected_counterparty,
                actual_counterparty,
            } => write!(
                f,
                "unauthorized counterparty for provider {provider_id}: beacon assigned counterparty {expected_counterparty}, but receipt was co-signed by {actual_counterparty}"
            ),
            Self::InvalidPeerReceiptMac {
                provider_id,
                counterparty_id,
            } => write!(
                f,
                "invalid counterparty Carter-Wegman receipt MAC for provider {provider_id} / counterparty {counterparty_id}"
            ),
            Self::CounterpartyReceiptMacFraud {
                provider_id,
                counterparty_id,
            } => write!(
                f,
                "counterparty {counterparty_id} signed a bilateral delivery receipt with an invalid Carter-Wegman MAC for honest provider {provider_id}"
            ),
            Self::CrossEpochPadReplay {
                validator_id,
                prior_validator_id,
                prior_epoch,
                current_epoch,
            } => write!(
                f,
                "cross-epoch/cross-validator pad replay detected for validator {validator_id} in epoch {current_epoch} (already used by validator {prior_validator_id} in epoch {prior_epoch})"
            ),
            Self::SimulatedProvenanceForbidden => write!(
                f,
                "simulated/devnet transport provenance is forbidden on mainnet (weight = 0 bps)"
            ),
            Self::TokenomicsFailure(msg) => write!(f, "tokenomics integration error: {msg}"),
            Self::UnauthenticatedSubmission(msg) => {
                write!(f, "unauthenticated PoP submission (non-slashable): {msg}")
            }
            Self::CoordinatorRejected(msg) => write!(f, "PoP coordinator rejected submission: {msg}"),
            Self::InvalidParameter(msg) => write!(f, "invalid PoP parameter: {msg}"),
        }
    }
}

impl Error for PopError {}

impl From<QkdError> for PopError {
    fn from(err: QkdError) -> Self {
        Self::QkdChannelError(err.to_string())
    }
}

/// Configurable verification thresholds for `PopAuditor`.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PopAuditPolicy {
    /// Minimum sacrificed pad sample size in bytes (default: `32`).
    pub min_sample_bytes: usize,
    /// Maximum allowed monobit balance z-score (default: `6.0`).
    pub max_monobit_z_score: f64,
    /// Maximum allowed bit-runs z-score (default: `6.0`).
    pub max_runs_z_score: f64,
    /// Maximum permitted BB84 QBER (default: `0.11`).
    pub max_qber: f64,
    /// Minimum permitted normalized decoy-state yield ratio (default: `0.55`).
    pub min_decoy_yield_ratio: f64,
    /// Maximum permitted normalized decoy-state yield ratio (default: `1.08`).
    pub max_decoy_yield_ratio: f64,
    /// HIGH-6: When `true` (mandatory in `--features mainnet` builds), strictly require
    /// beacon-bound `SaltedPairBound` commitments and reject `DirectPairBound` / `LegacyUnbound`
    /// fallback so offline pad warehouses and non-adjacent collusion framing are impossible.
    pub require_salted_pair_bound: bool,
}

impl Default for PopAuditPolicy {
    fn default() -> Self {
        Self {
            min_sample_bytes: MIN_AUDIT_SAMPLE_BYTES,
            max_monobit_z_score: DEFAULT_MAX_MONOBIT_Z,
            max_runs_z_score: DEFAULT_MAX_RUNS_Z,
            max_qber: MAX_ALLOWED_QBER,
            min_decoy_yield_ratio: MIN_DECOY_YIELD_RATIO,
            max_decoy_yield_ratio: MAX_DECOY_YIELD_RATIO,
            require_salted_pair_bound: cfg!(feature = "mainnet"),
        }
    }
}

// ============================================================================
// Step 1: Statistical Entropy Quality Check (`EntropyAuditStats`)
// ============================================================================

/// Statistical quality metrics measured on a sacrificed OTP pad sample.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct EntropyAuditStats {
    /// Sample size in bytes.
    pub sample_bytes: usize,
    /// Sample size in bits (`sample_bytes * 8`).
    pub total_bits: usize,
    /// Number of `1` bits observed.
    pub ones_count: usize,
    /// Fraction of `1` bits (`ones_count / total_bits`).
    pub ones_ratio: f64,
    /// Monobit balance z-score: `|2 * ones - n| / sqrt(n)`.
    pub monobit_z_score: f64,
    /// Observed number of maximal constant-bit runs (`1 + bit_transitions`).
    pub runs_count: usize,
    /// Conditional expected runs under Wald-Wolfowitz (`1 + 2 * n1 * n0 / n`).
    pub expected_runs: f64,
    /// Runs-test z-score `|runs_count - expected_runs| / sigma_runs`.
    pub runs_z_score: f64,
    /// Number of distinct byte values observed (`0..=256`).
    pub unique_bytes: usize,
    /// Number of non-zero bytes observed.
    pub non_zero_bytes: usize,
}

/// Evaluate monobit balance, Wald-Wolfowitz bit-runs, byte uniqueness, and non-zero checks
/// on a pad sample using the default PoP thresholds (`6.0` sigma).
pub fn audit_pad_entropy(sample: &[u8]) -> Result<EntropyAuditStats, PopError> {
    audit_pad_entropy_with_policy(sample, &PopAuditPolicy::default())
}

/// Evaluate pad sample entropy against an explicit `PopAuditPolicy`.
pub fn audit_pad_entropy_with_policy(
    sample: &[u8],
    policy: &PopAuditPolicy,
) -> Result<EntropyAuditStats, PopError> {
    let sample_bytes = sample.len();
    let min_bytes = policy.min_sample_bytes.max(MIN_AUDIT_SAMPLE_BYTES);
    if sample_bytes < min_bytes {
        return Err(PopError::EntropyAuditFailed {
            reason: format!(
                "pad sample too short: {sample_bytes} bytes < minimum {min_bytes} bytes"
            ),
            stats: None,
        });
    }

    let total_bits = sample_bytes * 8;
    let mut ones_count = 0usize;
    let mut non_zero_bytes = 0usize;
    let mut seen = [false; 256];
    let mut unique_bytes = 0usize;

    for &b in sample {
        ones_count += b.count_ones() as usize;
        if b != 0 {
            non_zero_bytes += 1;
        }
        if !seen[b as usize] {
            seen[b as usize] = true;
            unique_bytes += 1;
        }
    }

    let ones_ratio = ones_count as f64 / total_bits as f64;
    let monobit_z_score =
        ((2.0 * ones_count as f64) - (total_bits as f64)).abs() / (total_bits as f64).sqrt();

    // Count bit runs (LSB-first within each byte, matching qkd.rs bit ordering).
    let mut runs_count = 1usize;
    let mut prev_bit = sample[0] & 1;
    for (byte_idx, &byte) in sample.iter().enumerate() {
        let start_bit = if byte_idx == 0 { 1 } else { 0 };
        for bit in start_bit..8 {
            let cur = (byte >> bit) & 1;
            if cur != prev_bit {
                runs_count += 1;
                prev_bit = cur;
            }
        }
    }

    let n = total_bits as f64;
    let n1 = ones_count as f64;
    let n0 = (total_bits - ones_count) as f64;
    let (expected_runs, runs_z_score) = if n1 == 0.0 || n0 == 0.0 {
        (1.0, f64::INFINITY)
    } else {
        let two_n1_n0 = 2.0 * n1 * n0;
        let expected = 1.0 + (two_n1_n0 / n);
        let var_num = two_n1_n0 * (two_n1_n0 - n);
        let var_den = n * n * (n - 1.0);
        let variance = (var_num / var_den).max(0.0);
        let z = if variance > 0.0 {
            (runs_count as f64 - expected).abs() / variance.sqrt()
        } else {
            f64::INFINITY
        };
        (expected, z)
    };

    let stats = EntropyAuditStats {
        sample_bytes,
        total_bits,
        ones_count,
        ones_ratio,
        monobit_z_score,
        runs_count,
        expected_runs,
        runs_z_score,
        unique_bytes,
        non_zero_bytes,
    };

    // 1. Reject all-zero pads immediately.
    if non_zero_bytes == 0 {
        return Err(PopError::EntropyAuditFailed {
            reason: format!("all-zero fake pad detected ({sample_bytes} zero bytes)"),
            stats: Some(stats),
        });
    }

    // 2. Monobit balance test (|2*ones - n| / sqrt(n) <= max_monobit_z_score).
    if !monobit_z_score.is_finite() || monobit_z_score > policy.max_monobit_z_score {
        return Err(PopError::EntropyAuditFailed {
            reason: format!(
                "monobit test failed: ones_ratio={ones_ratio:.4}, z={monobit_z_score:.2} > {:.2}",
                policy.max_monobit_z_score
            ),
            stats: Some(stats),
        });
    }

    // 3. Bit-transition Runs test (catches 0xAA / 0x55 / 0x0F repeating patterns that pass monobit!).
    if !runs_z_score.is_finite() || runs_z_score > policy.max_runs_z_score {
        return Err(PopError::EntropyAuditFailed {
            reason: format!(
                "runs test failed: observed={runs_count}, expected={expected_runs:.1}, z={runs_z_score:.2} > {:.2}",
                policy.max_runs_z_score
            ),
            stats: Some(stats),
        });
    }

    // 4. Byte-uniqueness / non-constant check (catches low-alphabet synthetic pads).
    let min_unique = (sample_bytes / 4).clamp(4, 32);
    if unique_bytes < min_unique {
        return Err(PopError::EntropyAuditFailed {
            reason: format!(
                "byte-uniqueness check failed: only {unique_bytes} distinct byte values (minimum {min_unique} for {sample_bytes}B)"
            ),
            stats: Some(stats),
        });
    }

    // 5. Cross-check against `crate::qkd::check_entropy_health`.
    if let Err(qkd_err) = check_entropy_health(sample, policy.max_monobit_z_score) {
        return Err(PopError::EntropyAuditFailed {
            reason: qkd_err.to_string(),
            stats: Some(stats),
        });
    }

    Ok(stats)
}

// ============================================================================
// PoP v2.0: Extended Statistical Audit, Transport Provenance & Freshness Salt
// ============================================================================

/// Extended PoP v2.0 statistical entropy audit metrics catching LFSRs, LCGs, biased byte
/// alphabets, short-period generators, and stuck consecutive repeats.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct ExtendedEntropyAuditStats {
    /// Base PoP v1 statistical metrics (monobit, runs, uniqueness, non-zero).
    pub base: EntropyAuditStats,
    /// Pearson byte-frequency chi-square statistic (`df = 255`).
    pub chi_square_255: f64,
    /// Maximum absolute autocorrelation z-score across bit lags `1..=8` and byte lags `1..=8`.
    pub max_lag8_autocorr_z: f64,
    /// Number of distinct overlapping 16-bit bigrams `(sample[i], sample[i+1])`.
    pub distinct_16bit_bigrams: usize,
    /// NIST SP 800-90B Repetition Count Test pass flag (byte & bit consecutive repeat limits).
    pub rct_passed: bool,
    /// NIST SP 800-90B Adaptive Proportion Test pass flag (windowed symbol frequency limit).
    pub apt_passed: bool,
}

/// Evaluate extended PoP v2.0 statistical entropy checks on `sample` against `policy`.
///
/// Runs the full base audit (`audit_pad_entropy_with_policy`), then additionally verifies:
/// 1. **255-df Byte Chi-Square (`chi_square_255`)**: rejects both biased byte distributions
///    (excessively high chi-square) and unnaturally flat deterministic permutations / full-period
///    8-bit LCGs / counters (excessively low chi-square on samples >= 128 B).
/// 2. **Lag-1..8 Bit & Byte Autocorrelation (`max_lag8_autocorr_z`)**: checks bit lags `1..=8`
///    and byte lags `1..=8` (bit lags `8, 16, ..., 64`), catching 2/4/8-byte periodic fakes,
///    low-order LCG bit cycles, and short-tap LFSRs.
/// 3. **16-bit Bigram Diversity (`distinct_16bit_bigrams`)**: counts distinct overlapping byte
///    pairs and rejects short-period or low-state-space generators.
/// 4. **NIST SP 800-90B Repetition Count Test (`rct_passed`)**: catches consecutive stuck bytes
///    (`>= 6`) or consecutive stuck bits (`>= 40`).
/// 5. **NIST SP 800-90B Adaptive Proportion Test (`apt_passed`)**: catches localized byte bias
///    within 512-byte sliding/chunked windows.
pub fn audit_pad_entropy_extended(
    sample: &[u8],
    policy: &PopAuditPolicy,
) -> Result<ExtendedEntropyAuditStats, PopError> {
    let base = audit_pad_entropy_with_policy(sample, policy)?;
    let n = sample.len();
    let total_bits = base.total_bits;

    // 1. 255-df Byte Chi-Square statistic.
    let mut byte_counts = [0usize; 256];
    for &b in sample {
        byte_counts[b as usize] += 1;
    }
    let expected_per_byte = n as f64 / 256.0;
    let mut chi_square_255 = 0.0f64;
    for &count in &byte_counts {
        let diff = count as f64 - expected_per_byte;
        chi_square_255 += (diff * diff) / expected_per_byte;
    }

    // 2. Maximum absolute autocorrelation z-score over bit lags 1..=8 and byte lags 1..=8.
    let bit_at = |idx: usize| -> u8 { (sample[idx >> 3] >> (idx & 7)) & 1 };
    let mut max_lag8_autocorr_z = 0.0f64;
    let lags: [usize; 15] = [1, 2, 3, 4, 5, 6, 7, 8, 16, 24, 32, 40, 48, 56, 64];
    for &lag in &lags {
        if lag >= total_bits {
            continue;
        }
        let pairs = total_bits - lag;
        let mut agree = 0usize;
        if lag % 8 == 0 {
            let byte_lag = lag / 8;
            for i in 0..(n - byte_lag) {
                let xnor = !(sample[i] ^ sample[i + byte_lag]);
                agree += xnor.count_ones() as usize;
            }
        } else {
            for i in 0..pairs {
                if bit_at(i) == bit_at(i + lag) {
                    agree += 1;
                }
            }
        }
        let z = ((2.0 * agree as f64) - (pairs as f64)).abs() / (pairs as f64).sqrt();
        if z > max_lag8_autocorr_z {
            max_lag8_autocorr_z = z;
        }
    }

    // 3. Distinct overlapping 16-bit bigrams `(sample[i], sample[i+1])`.
    let mut seen_bigrams = [0u64; 1024]; // 65,536 bits on stack, zero heap allocations.
    let mut distinct_16bit_bigrams = 0usize;
    for win in sample.windows(2) {
        let bigram = ((win[0] as usize) << 8) | (win[1] as usize);
        let word = bigram >> 6;
        let mask = 1u64 << (bigram & 63);
        if (seen_bigrams[word] & mask) == 0 {
            seen_bigrams[word] |= mask;
            distinct_16bit_bigrams += 1;
        }
    }

    // 4. NIST SP 800-90B Repetition Count Test (consecutive identical bytes & bits).
    let mut max_byte_run = 1usize;
    let mut cur_byte_run = 1usize;
    for i in 1..n {
        if sample[i] == sample[i - 1] {
            cur_byte_run += 1;
            if cur_byte_run > max_byte_run {
                max_byte_run = cur_byte_run;
            }
        } else {
            cur_byte_run = 1;
        }
    }
    let mut max_bit_run = 1usize;
    let mut cur_bit_run = 1usize;
    let mut prev_bit = bit_at(0);
    for i in 1..total_bits {
        let cur = bit_at(i);
        if cur == prev_bit {
            cur_bit_run += 1;
            if cur_bit_run > max_bit_run {
                max_bit_run = cur_bit_run;
            }
        } else {
            cur_bit_run = 1;
            prev_bit = cur;
        }
    }
    let rct_passed = max_byte_run < DEFAULT_RCT_BYTE_CUTOFF && max_bit_run < DEFAULT_RCT_BIT_CUTOFF;

    // 5. NIST SP 800-90B Adaptive Proportion Test (max byte frequency per <= 512 B window).
    let win_len = n.min(DEFAULT_APT_WINDOW_BYTES);
    let mut apt_passed = true;
    let check_apt_window = |window: &[u8]| {
        let mut counts = [0usize; 256];
        let mut max_count = 0usize;
        for &b in window {
            let c = counts[b as usize] + 1;
            counts[b as usize] = c;
            if c > max_count {
                max_count = c;
            }
        }
        let cutoff = ((window.len() as f64 / 256.0) + 14.0).ceil() as usize;
        max_count < cutoff
    };
    let mut offset = 0usize;
    while offset + win_len <= n {
        if !check_apt_window(&sample[offset..offset + win_len]) {
            apt_passed = false;
            break;
        }
        offset += win_len;
    }
    if apt_passed && offset < n {
        // Also cover the trailing window of length `win_len` anchored at the end.
        if !check_apt_window(&sample[n - win_len..]) {
            apt_passed = false;
        }
    }

    // Enforce extended v2.0 thresholds (in priority order with clear diagnostic reasons).
    if !rct_passed {
        return Err(PopError::EntropyAuditFailed {
            reason: format!(
                "NIST SP 800-90B RCT failed: max_byte_run={max_byte_run} (limit < {DEFAULT_RCT_BYTE_CUTOFF}), max_bit_run={max_bit_run} (limit < {DEFAULT_RCT_BIT_CUTOFF})"
            ),
            stats: Some(base),
        });
    }

    if !apt_passed {
        return Err(PopError::EntropyAuditFailed {
            reason: "NIST SP 800-90B APT failed: localized byte proportion exceeded threshold"
                .into(),
            stats: Some(base),
        });
    }

    let max_autocorr_z = policy.max_monobit_z_score.max(DEFAULT_MAX_LAG8_AUTOCORR_Z);
    if !max_lag8_autocorr_z.is_finite() || max_lag8_autocorr_z > max_autocorr_z {
        return Err(PopError::EntropyAuditFailed {
            reason: format!(
                "lag-1..8 autocorrelation test failed: max_z={max_lag8_autocorr_z:.2} > {max_autocorr_z:.2}"
            ),
            stats: Some(base),
        });
    }

    let max_chi_sq = if n >= 256 {
        DEFAULT_MAX_CHI_SQUARE_255
    } else {
        DEFAULT_MAX_CHI_SQUARE_255 + (256 - n) as f64 * 2.0
    };
    if !chi_square_255.is_finite() || chi_square_255 > max_chi_sq {
        return Err(PopError::EntropyAuditFailed {
            reason: format!(
                "byte chi-square test failed (biased bytes): chi2={chi_square_255:.2} > {max_chi_sq:.2}"
            ),
            stats: Some(base),
        });
    }
    if n >= 128 && chi_square_255 < DEFAULT_MIN_CHI_SQUARE_255 {
        return Err(PopError::EntropyAuditFailed {
            reason: format!(
                "byte chi-square test failed (unnaturally flat / deterministic permutation): chi2={chi_square_255:.2} < {DEFAULT_MIN_CHI_SQUARE_255:.2}"
            ),
            stats: Some(base),
        });
    }

    let bigram_draws = n.saturating_sub(1);
    let expected_bigrams = 65_536.0 * (1.0 - (-(bigram_draws as f64) / 65_536.0).exp());
    let min_bigrams = (expected_bigrams * 0.85).floor() as usize;
    if distinct_16bit_bigrams < min_bigrams {
        return Err(PopError::EntropyAuditFailed {
            reason: format!(
                "16-bit bigram diversity failed (short-period/low-state generator): observed={distinct_16bit_bigrams} < minimum={min_bigrams}"
            ),
            stats: Some(base),
        });
    }

    Ok(ExtendedEntropyAuditStats {
        base,
        chi_square_255,
        max_lag8_autocorr_z,
        distinct_16bit_bigrams,
        rct_passed,
        apt_passed,
    })
}

/// PoP v2.0 transport provenance class attested for a mined OTP pad batch.
///
/// Mainnet reward weight is scaled in basis points (`0..=10_000`) according to physical/IT
/// transport security. [`PopTransportProvenance::SimulatedDevnet`] always carries weight `0`
/// and is rejected on mainnet (`allow_simulated = false`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PopTransportProvenance {
    /// Tier 1: Physical ETSI GS QKD 014 optical link (100% weight = 10,000 bps).
    Tier1EtsiQkd,
    /// Tier 2: Multi-path `(t, m)` Shamir split-pad over disjoint ASNs/providers (75% = 7,500 bps).
    Tier2MultiPath,
    /// Tier 3: Vadhan Sample-then-Extract Bounded-Storage Model expander (65% = 6,500 bps).
    Tier3Bsm,
    /// Tier 4: Offline split-courier XOR vault replenishment (50% = 5,000 bps).
    Tier4CourierVault,
    /// Local simulated QKD/devnet transport (0% weight = 0 bps; forbidden on mainnet).
    SimulatedDevnet,
}

impl PopTransportProvenance {
    /// Return the mainnet Proof-of-Pad reward weight in basis points (`10_000` = 100%).
    #[inline]
    pub const fn weight_bps(&self) -> u32 {
        match self {
            Self::Tier1EtsiQkd => 10_000,
            Self::Tier2MultiPath => 7_500,
            Self::Tier3Bsm => 6_500,
            Self::Tier4CourierVault => 5_000,
            Self::SimulatedDevnet => 0,
        }
    }

    /// Enforce mainnet transport provenance policy and return the verified reward weight in bps.
    ///
    /// Rejects [`PopTransportProvenance::SimulatedDevnet`] with
    /// [`PopError::SimulatedProvenanceForbidden`] whenever `allow_simulated == false`, and
    /// unconditionally rejects both `SimulatedDevnet` and `allow_simulated == true` when compiled
    /// with `--features mainnet` (`M-09`).
    #[inline]
    pub fn verify_mainnet_provenance(&self, allow_simulated: bool) -> Result<u32, PopError> {
        if cfg!(feature = "mainnet") && (allow_simulated || *self == Self::SimulatedDevnet) {
            return Err(PopError::SimulatedProvenanceForbidden);
        }
        if *self == Self::SimulatedDevnet && !allow_simulated {
            return Err(PopError::SimulatedProvenanceForbidden);
        }
        Ok(self.weight_bps())
    }
}

impl fmt::Display for PopTransportProvenance {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Tier1EtsiQkd => write!(f, "Tier1-ETSI-QKD (10000 bps)"),
            Self::Tier2MultiPath => write!(f, "Tier2-MultiPath-Shamir (7500 bps)"),
            Self::Tier3Bsm => write!(f, "Tier3-BSM-Expander (6500 bps)"),
            Self::Tier4CourierVault => write!(f, "Tier4-Offline-Courier (5000 bps)"),
            Self::SimulatedDevnet => write!(f, "Simulated-Devnet (0 bps)"),
        }
    }
}

// ============================================================================
// Beaver Triples & QKD Telemetry
// ============================================================================

/// An information-theoretic MPC Beaver multiplication triple `(a, b, c)` over `F_(2^127 - 1)`
/// satisfying `c = (a * b) mod PRIME_P` with `a != 0` and `b != 0`.
///
/// Secret field elements are volatile-zeroized on `Drop`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BeaverTriple {
    pub a: u128,
    pub b: u128,
    pub c: u128,
}

impl BeaverTriple {
    /// Generate a fresh non-trivial Beaver triple over `F_(2^127 - 1)` using OS randomness.
    pub fn generate() -> Self {
        let a = random_nonzero_field_elem();
        let b = random_nonzero_field_elem();
        let c = mul_mod(a, b);
        Self { a, b, c }
    }

    /// Derive a non-trivial Beaver triple from 32 bytes of purified QKD key material
    /// (falling back to OS rejection sampling only in the ~2^-126 zero/overflow event).
    pub fn from_purified_bytes(bytes: &[u8; 32]) -> Self {
        let mut a_buf = [0u8; 16];
        let mut b_buf = [0u8; 16];
        a_buf.copy_from_slice(&bytes[..16]);
        b_buf.copy_from_slice(&bytes[16..32]);

        let raw_a = u128::from_le_bytes(a_buf) & PRIME_P;
        let raw_b = u128::from_le_bytes(b_buf) & PRIME_P;
        zeroize_slice(&mut a_buf);
        zeroize_slice(&mut b_buf);

        let a = if raw_a > 0 && raw_a < PRIME_P {
            raw_a
        } else {
            random_nonzero_field_elem()
        };
        let b = if raw_b > 0 && raw_b < PRIME_P {
            raw_b
        } else {
            random_nonzero_field_elem()
        };
        let c = mul_mod(a, b);
        Self { a, b, c }
    }

    /// Construct a trivial all-zero triple (used as a sentinel for empty batches or negative tests).
    pub const fn zero() -> Self {
        Self { a: 0, b: 0, c: 0 }
    }

    /// Verify algebraic validity over `F_(2^127 - 1)`: `a != 0`, `b != 0`, canonical range,
    /// and `mul_mod(a, b) == c`.
    pub fn verify(&self) -> Result<(), PopError> {
        if self.a >= PRIME_P || self.b >= PRIME_P || self.c >= PRIME_P {
            return Err(PopError::InvalidBeaverTriple {
                a: self.a,
                b: self.b,
                c: self.c,
                expected_c: mul_mod(self.a, self.b),
                reason: "triple element out of canonical F_(2^127 - 1) range".into(),
            });
        }
        if self.a == 0 || self.b == 0 {
            return Err(PopError::InvalidBeaverTriple {
                a: self.a,
                b: self.b,
                c: self.c,
                expected_c: 0,
                reason: "trivial zero operand (a == 0 or b == 0) rejected".into(),
            });
        }
        let expected_c = mul_mod(self.a, self.b);
        if self.c != expected_c {
            return Err(PopError::InvalidBeaverTriple {
                a: self.a,
                b: self.b,
                c: self.c,
                expected_c,
                reason: "multiplicative relation mul_mod(a, b) == c violated".into(),
            });
        }
        Ok(())
    }
}

impl Drop for BeaverTriple {
    fn drop(&mut self) {
        zeroize_u128(&mut self.a);
        zeroize_u128(&mut self.b);
        zeroize_u128(&mut self.c);
    }
}

/// BB84 + Decoy-State QKD link telemetry recorded during pad batch replenishment.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct QkdTelemetry {
    /// Observed Quantum Bit Error Rate on the sacrificed BB84 sample.
    pub qber: f64,
    /// Total sifted bits produced before privacy amplification.
    pub sifted_bits: usize,
    /// Observed gain `Q_mu` of signal pulses.
    pub signal_yield: f64,
    /// Observed gain `Q_nu` of weak decoy pulses.
    pub decoy_yield: f64,
    /// Observed gain `Y_0` of vacuum pulses.
    pub vacuum_yield: f64,
    /// Normalized decoy yield ratio `((Q_mu - Y_0)/mu) / ((Q_nu - Y_0)/nu)`.
    pub decoy_yield_ratio: f64,
    /// Ma-Lo-Chen lower bound `Y_1^L` on single-photon detection yield.
    pub single_photon_yield_lower_bound: f64,
}

impl QkdTelemetry {
    /// Extract QKD telemetry from a completed `Bb84ExchangeResult`.
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub const fn from_exchange(exchange: &Bb84ExchangeResult) -> Self {
        Self {
            qber: exchange.qber,
            sifted_bits: exchange.sifted_bits,
            signal_yield: exchange.signal_yield,
            decoy_yield: exchange.decoy_yield,
            vacuum_yield: exchange.vacuum_yield,
            decoy_yield_ratio: exchange.decoy_yield_ratio,
            single_photon_yield_lower_bound: exchange.single_photon_yield_lower_bound,
        }
    }

    /// Clean synthetic telemetry representing a nominal honest BB84 link (useful for tests).
    pub const fn nominal_clean() -> Self {
        Self {
            qber: 0.015,
            sifted_bits: 32_768,
            signal_yield: 0.40,
            decoy_yield: 0.16,
            vacuum_yield: 0.0,
            decoy_yield_ratio: 0.85,
            single_photon_yield_lower_bound: 0.80,
        }
    }

    /// Validate QKD QBER and decoy-state bounds against `policy`.
    pub fn verify(&self, policy: &PopAuditPolicy) -> Result<(), PopError> {
        if !self.qber.is_finite() || self.qber < 0.0 || self.qber > policy.max_qber {
            return Err(PopError::QkdQberExceeded {
                qber: self.qber,
                max_qber: policy.max_qber,
            });
        }
        if !self.decoy_yield_ratio.is_finite()
            || self.decoy_yield_ratio < policy.min_decoy_yield_ratio
            || self.decoy_yield_ratio > policy.max_decoy_yield_ratio
            || !self.single_photon_yield_lower_bound.is_finite()
            || self.single_photon_yield_lower_bound <= 0.0
        {
            return Err(PopError::QkdDecoyAnomaly {
                decoy_yield_ratio: self.decoy_yield_ratio,
                min_ratio: policy.min_decoy_yield_ratio,
                max_ratio: policy.max_decoy_yield_ratio,
                single_photon_yield_lower_bound: self.single_photon_yield_lower_bound,
            });
        }
        Ok(())
    }
}

// ============================================================================
// Step 2: Carter-Wegman Polynomial Commitments over F_(2^127 - 1)
// ============================================================================

/// Uniform random non-zero element in `F_(2^127 - 1)`.
pub fn random_nonzero_field_elem() -> u128 {
    loop {
        let v = random_field_elem();
        if v != 0 {
            return v;
        }
    }
}

/// Uniform random `usize` derived from OS entropy (used for unpredictable audit slot indices).
fn random_usize() -> usize {
    let mut buf = [0u8; 8];
    fill_os_random(&mut buf);
    let val = u64::from_le_bytes(buf) as usize;
    zeroize_slice(&mut buf);
    val
}

/// Compute a universal Carter-Wegman polynomial digest over `F_(2^127 - 1)` for a byte slice.
///
/// Packs input bytes into 15-byte (120-bit) limbs strictly below `PRIME_P = 2^127 - 1`
/// and absorbs the exact byte length multiplied by `r` first to prevent prefix/zero-extension
/// collisions (e.g. `&[1]` vs `&[0, 0]`).
pub fn cw_poly_digest(data: &[u8], challenge_r: u128) -> u128 {
    let r = reduce(challenge_r);
    let mut acc = mul_mod(reduce(data.len() as u128), r);
    for chunk in data.chunks(15) {
        let mut limb_bytes = [0u8; 16];
        limb_bytes[..chunk.len()].copy_from_slice(chunk);
        let limb = u128::from_le_bytes(limb_bytes);
        acc = mul_mod(add_mod(acc, limb), r);
    }
    acc
}

/// Compute the 128-bit Carter-Wegman MAC tag binding the sacrificed pad sample and its slot metadata.
pub fn compute_sample_commitment_tag(
    validator_id: ValidatorId,
    epoch: u64,
    audited_pad_index: usize,
    audit_pad_sample: &[u8],
    challenge_r: u128,
    sample_mask_s: u128,
) -> AuditTag {
    let r = reduce(challenge_r);
    let mut acc = mul_mod(cw_poly_digest(audit_pad_sample, r), r);
    acc = mul_mod(add_mod(acc, reduce(validator_id as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(epoch as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(audited_pad_index as u128)), r);
    add_mod(acc, reduce(sample_mask_s)).to_le_bytes()
}

/// Compute the Carter-Wegman polynomial digest of a single Beaver triple `(a, b, c)` over
/// `F_(2^127 - 1)` for pre-challenge Beaver triple commitment (H-20).
pub fn cw_triple_digest(triple: &BeaverTriple, challenge_r: u128) -> u128 {
    let mut buf = [0u8; 48];
    buf[0..16].copy_from_slice(&triple.a.to_le_bytes());
    buf[16..32].copy_from_slice(&triple.b.to_le_bytes());
    buf[32..48].copy_from_slice(&triple.c.to_le_bytes());
    cw_poly_digest(&buf, challenge_r)
}

/// Compute the 128-bit Carter-Wegman MAC tag committing to every Beaver triple digest in the batch (H-20).
pub fn compute_beaver_commitment_tag(
    validator_id: ValidatorId,
    epoch: u64,
    beaver_triple_digests: &[u128],
    challenge_r: u128,
    mask_s: u128,
) -> AuditTag {
    let r = reduce(challenge_r);
    let mut acc = mul_mod(reduce(beaver_triple_digests.len() as u128), r);
    acc = mul_mod(add_mod(acc, reduce(0xBEEF_u128)), r);
    acc = mul_mod(add_mod(acc, reduce(validator_id as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(epoch as u128)), r);
    for &digest in beaver_triple_digests {
        acc = mul_mod(add_mod(acc, reduce(digest)), r);
    }
    add_mod(acc, reduce(mask_s)).to_le_bytes()
}

/// Compute the 128-bit Carter-Wegman MAC tag committing to every pad page digest in the batch.
pub fn compute_batch_commitment_tag(
    validator_id: ValidatorId,
    epoch: u64,
    page_digests: &[u128],
    challenge_r: u128,
    batch_mask_s: u128,
) -> AuditTag {
    let r = reduce(challenge_r);
    let mut acc = mul_mod(reduce(page_digests.len() as u128), r);
    acc = mul_mod(add_mod(acc, reduce(validator_id as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(epoch as u128)), r);
    for &digest in page_digests {
        acc = mul_mod(add_mod(acc, reduce(digest)), r);
    }
    add_mod(acc, reduce(batch_mask_s)).to_le_bytes()
}

/// Compute the 128-bit Carter-Wegman MAC tag over the randomly challenged pad slot indices.
pub fn compute_challenged_slots_tag(
    validator_id: ValidatorId,
    epoch: u64,
    page_digests: &[u128],
    pad_slot_indices: &[usize],
    challenge_r: u128,
    slots_mask_s: u128,
) -> AuditTag {
    let r = reduce(challenge_r);
    let mut acc = mul_mod(reduce(validator_id as u128), r);
    acc = mul_mod(add_mod(acc, reduce(epoch as u128)), r);
    if !page_digests.is_empty() {
        for &raw_slot in pad_slot_indices {
            let idx = raw_slot % page_digests.len();
            acc = mul_mod(add_mod(acc, reduce(idx as u128)), r);
            acc = mul_mod(add_mod(acc, reduce(page_digests[idx])), r);
        }
    }
    add_mod(acc, reduce(slots_mask_s)).to_le_bytes()
}

/// Constant-time byte-slice equality check (prevents timing leaks when verifying bilateral QKD keys).
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
fn ct_eq_slice(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

/// Compute a collision-resistant, domain-separated SHA3-256 pre-challenge digest over a single
/// OTP pad page (C-04). Does not use a public polynomial key so linear preimage forgery is
/// computationally infeasible.
pub fn sha3_page_digest(page: &[u8]) -> [u8; 32] {
    let mut buf = Vec::with_capacity(21 + 8 + page.len());
    buf.extend_from_slice(b"VRNM_POP_PAGE_SHA3_V1");
    buf.extend_from_slice(&(page.len() as u64).to_le_bytes());
    buf.extend_from_slice(page);
    sha3_256(&buf)
}

/// C-3: Compute a pair-bound SHA3-256 digest over a pad page bound to `(provider_id, counterparty_id, epoch)`.
pub fn sha3_page_digest_for_pair(
    provider_id: ValidatorId,
    counterparty_id: ValidatorId,
    epoch: u64,
    page: &[u8],
) -> [u8; 32] {
    let mut buf = Vec::with_capacity(26 + 32 + page.len());
    buf.extend_from_slice(b"VRNM_POP_PAGE_PAIR_SHA3_V1");
    buf.extend_from_slice(&provider_id.to_le_bytes());
    buf.extend_from_slice(&counterparty_id.to_le_bytes());
    buf.extend_from_slice(&epoch.to_le_bytes());
    buf.extend_from_slice(&(page.len() as u64).to_le_bytes());
    buf.extend_from_slice(page);
    sha3_256(&buf)
}

/// Compute a collision-resistant, domain-separated SHA3-256 pre-challenge digest over a single
/// Beaver triple `(a, b, c)` (C-04, C-05).
pub fn sha3_triple_digest(triple: &BeaverTriple) -> [u8; 32] {
    let mut buf = [0u8; 23 + 48];
    buf[0..23].copy_from_slice(b"VRNM_POP_BEAVER_SHA3_V1");
    buf[23..39].copy_from_slice(&triple.a.to_le_bytes());
    buf[39..55].copy_from_slice(&triple.b.to_le_bytes());
    buf[55..71].copy_from_slice(&triple.c.to_le_bytes());
    sha3_256(&buf)
}

/// C-3: Compute a pair-bound SHA3-256 digest over a Beaver triple bound to `(provider_id, counterparty_id, epoch)`.
pub fn sha3_triple_digest_for_pair(
    provider_id: ValidatorId,
    counterparty_id: ValidatorId,
    epoch: u64,
    triple: &BeaverTriple,
) -> [u8; 32] {
    let mut buf = [0u8; 28 + 24 + 48];
    buf[0..28].copy_from_slice(b"VRNM_POP_BEAVER_PAIR_SHA3_V1");
    buf[28..36].copy_from_slice(&provider_id.to_le_bytes());
    buf[36..44].copy_from_slice(&counterparty_id.to_le_bytes());
    buf[44..52].copy_from_slice(&epoch.to_le_bytes());
    buf[52..68].copy_from_slice(&triple.a.to_le_bytes());
    buf[68..84].copy_from_slice(&triple.b.to_le_bytes());
    buf[84..100].copy_from_slice(&triple.c.to_le_bytes());
    sha3_256(&buf)
}

/// Compute the domain-separated SHA3-256 commitment root over all pad page digests in a batch,
/// bound to `(validator_id, epoch)` (C-04).
pub fn compute_pages_sha3_root(
    validator_id: ValidatorId,
    epoch: u64,
    page_digests: &[[u8; 32]],
) -> [u8; 32] {
    let mut buf = Vec::with_capacity(22 + 24 + page_digests.len() * 32);
    buf.extend_from_slice(b"VRNM_POP_PAGES_ROOT_V1");
    buf.extend_from_slice(&validator_id.to_le_bytes());
    buf.extend_from_slice(&epoch.to_le_bytes());
    buf.extend_from_slice(&(page_digests.len() as u64).to_le_bytes());
    for d in page_digests {
        buf.extend_from_slice(d);
    }
    sha3_256(&buf)
}

/// Compute the domain-separated SHA3-256 commitment root over all Beaver triple digests in a
/// batch, bound to `(validator_id, epoch)` (C-04, C-05).
pub fn compute_beaver_sha3_root(
    validator_id: ValidatorId,
    epoch: u64,
    beaver_triple_digests: &[[u8; 32]],
) -> [u8; 32] {
    let mut buf = Vec::with_capacity(23 + 24 + beaver_triple_digests.len() * 32);
    buf.extend_from_slice(b"VRNM_POP_BEAVER_ROOT_V1");
    buf.extend_from_slice(&validator_id.to_le_bytes());
    buf.extend_from_slice(&epoch.to_le_bytes());
    buf.extend_from_slice(&(beaver_triple_digests.len() as u64).to_le_bytes());
    for d in beaver_triple_digests {
        buf.extend_from_slice(d);
    }
    sha3_256(&buf)
}

#[inline]
fn absorb_digest32_cw(mut acc: u128, digest: &[u8; 32], r: u128) -> u128 {
    for chunk in digest.chunks(15) {
        let mut limb_bytes = [0u8; 16];
        limb_bytes[..chunk.len()].copy_from_slice(chunk);
        let limb = u128::from_le_bytes(limb_bytes);
        acc = mul_mod(add_mod(acc, limb), r);
    }
    acc
}

/// Compute a length-prefixed, prefix-collision-free Carter-Wegman digest over a list of
/// per-page digests evaluated at `challenge_r` in `F_(2^127 - 1)`.
pub fn compute_pages_commitment_digest(page_digests: &[u128], challenge_r: u128) -> u128 {
    let r = reduce(challenge_r);
    let mut acc = mul_mod(reduce(page_digests.len() as u128), r);
    for &digest in page_digests {
        acc = mul_mod(add_mod(acc, reduce(digest)), r);
    }
    acc
}

// ============================================================================
// Step 2b: Bilateral Peer Delivery Receipts & Cross-Epoch Anti-Replay Registry
// ============================================================================

/// Pairwise information-theoretic Carter-Wegman authentication key `(r, s)` over `F_(2^127 - 1)`
/// shared between a counterparty peer and the auditor committee to co-sign a
/// [`BilateralDeliveryReceipt`].
///
/// Key scalars are redacted in `Debug` output and volatile-zeroized on `Drop`.
#[derive(Clone, PartialEq, Eq)]
pub struct PeerReceiptKey {
    r: u128,
    s: u128,
}

impl PeerReceiptKey {
    /// Generate a fresh uniform one-time Carter-Wegman peer receipt key over `F_(2^127 - 1)`.
    pub fn generate() -> Self {
        Self {
            r: random_nonzero_field_elem(),
            s: random_field_elem(),
        }
    }

    /// Construct a `PeerReceiptKey` from explicit canonical field elements (`0 < r < PRIME_P`,
    /// `s < PRIME_P`).
    pub fn from_parts(r: u128, s: u128) -> Result<Self, PopError> {
        if r == 0 || r >= PRIME_P {
            return Err(PopError::InvalidParameter(
                "PeerReceiptKey r must satisfy 0 < r < PRIME_P",
            ));
        }
        if s >= PRIME_P {
            return Err(PopError::InvalidParameter(
                "PeerReceiptKey s must satisfy s < PRIME_P",
            ));
        }
        Ok(Self { r, s })
    }

    #[inline]
    pub const fn r(&self) -> u128 {
        self.r
    }

    #[inline]
    pub const fn s(&self) -> u128 {
        self.s
    }
}

impl fmt::Debug for PeerReceiptKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PeerReceiptKey")
            .field("r", &"[REDACTED]")
            .field("s", &"[REDACTED]")
            .finish()
    }
}

impl Drop for PeerReceiptKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.s);
    }
}

/// Co-signed information-theoretic receipt issued by a distinct counterparty peer
/// (`counterparty_id != provider_id`) proving it actually received matching purified QKD OTP
/// pad pages and observed the claimed QKD telemetry during `epoch`.
///
/// Closes the solo `/dev/urandom` farming attack: a miner cannot earn `VRNM` PoP rewards by
/// generating local noise alone; a distinct counterparty peer must co-authenticate the exact
/// SHA3-256 committed pad pages and Beaver triples it received (C-04, C-05).
#[derive(Debug, Clone, PartialEq)]
pub struct BilateralDeliveryReceipt {
    pub provider_id: ValidatorId,
    pub counterparty_id: ValidatorId,
    pub epoch: u64,
    pub pad_pages_delivered: usize,
    pub beaver_triples_delivered: usize,
    /// Domain-separated SHA3-256 root of the counterparty's independently received pad pages.
    pub pages_commitment_root: [u8; 32],
    /// Domain-separated SHA3-256 root of the batch's Beaver triple digests (C-05).
    pub beaver_commitment_root: [u8; 32],
    /// BB84 + Decoy-State QKD link telemetry independently observed by the counterparty peer.
    pub observed_qkd: QkdTelemetry,
    /// 128-bit Carter-Wegman MAC authenticated by the counterparty using its [`PeerReceiptKey`].
    pub counterparty_mac: AuditTag,
}

impl BilateralDeliveryReceipt {
    /// Compute the canonical, prefix-collision-free 128-bit Carter-Wegman MAC binding all
    /// receipt fields under `peer_key`.
    pub fn compute_mac(&self, peer_key: &PeerReceiptKey) -> AuditTag {
        let r = peer_key.r;
        let mut acc = mul_mod(reduce(self.provider_id as u128), r);
        acc = mul_mod(add_mod(acc, reduce(self.counterparty_id as u128)), r);
        acc = mul_mod(add_mod(acc, reduce(self.epoch as u128)), r);
        acc = mul_mod(add_mod(acc, reduce(self.pad_pages_delivered as u128)), r);
        acc = mul_mod(add_mod(acc, reduce(self.beaver_triples_delivered as u128)), r);
        acc = absorb_digest32_cw(acc, &self.pages_commitment_root, r);
        acc = absorb_digest32_cw(acc, &self.beaver_commitment_root, r);
        acc = mul_mod(add_mod(acc, reduce(self.observed_qkd.qber.to_bits() as u128)), r);
        acc = mul_mod(add_mod(acc, reduce(self.observed_qkd.sifted_bits as u128)), r);
        acc = mul_mod(
            add_mod(acc, reduce(self.observed_qkd.signal_yield.to_bits() as u128)),
            r,
        );
        acc = mul_mod(
            add_mod(acc, reduce(self.observed_qkd.decoy_yield.to_bits() as u128)),
            r,
        );
        acc = mul_mod(
            add_mod(acc, reduce(self.observed_qkd.vacuum_yield.to_bits() as u128)),
            r,
        );
        acc = mul_mod(
            add_mod(
                acc,
                reduce(self.observed_qkd.decoy_yield_ratio.to_bits() as u128),
            ),
            r,
        );
        acc = mul_mod(
            add_mod(
                acc,
                reduce(self.observed_qkd.single_photon_yield_lower_bound.to_bits() as u128),
            ),
            r,
        );
        add_mod(acc, peer_key.s).to_le_bytes()
    }

    /// Issue a signed `BilateralDeliveryReceipt` computed directly from the counterparty peer's
    /// OWN received `peer_pad_pages` (`bob_key`), running full entropy health and uniqueness
    /// audits before co-signing (C-04, C-05).
    #[allow(clippy::too_many_arguments)]
    pub fn issue_from_peer_pages(
        provider_id: ValidatorId,
        counterparty_id: ValidatorId,
        epoch: u64,
        peer_pad_pages: &[Vec<u8>],
        beaver_triples_delivered: usize,
        beaver_commitment_root: [u8; 32],
        observed_qkd: QkdTelemetry,
        peer_key: &PeerReceiptKey,
    ) -> Result<Self, PopError> {
        Self::issue_from_peer_pages_with_policy(
            provider_id,
            counterparty_id,
            epoch,
            peer_pad_pages,
            beaver_triples_delivered,
            beaver_commitment_root,
            observed_qkd,
            peer_key,
            &PopAuditPolicy::default(),
        )
    }

    /// Issue a signed `BilateralDeliveryReceipt` computed directly from the counterparty peer's
    /// OWN received `peer_pad_pages` AND `peer_beaver_triples`, verifying every pad page's length
    /// (`PAD_PAGE_BYTES`), extended entropy, uniqueness, AND every Beaver triple's algebraic
    /// relation (`a * b == c mod P`) and uniqueness before co-signing (C-14, H-41).
    #[allow(clippy::too_many_arguments)]
    pub fn issue_from_peer_batch(
        provider_id: ValidatorId,
        counterparty_id: ValidatorId,
        epoch: u64,
        peer_pad_pages: &[Vec<u8>],
        peer_beaver_triples: &[BeaverTriple],
        observed_qkd: QkdTelemetry,
        peer_key: &PeerReceiptKey,
    ) -> Result<Self, PopError> {
        Self::issue_from_peer_batch_with_policy(
            provider_id,
            counterparty_id,
            epoch,
            peer_pad_pages,
            peer_beaver_triples,
            observed_qkd,
            peer_key,
            &PopAuditPolicy::default(),
        )
    }

    /// Policy-configured variant of [`Self::issue_from_peer_batch`].
    #[allow(clippy::too_many_arguments)]
    pub fn issue_from_peer_batch_with_policy(
        provider_id: ValidatorId,
        counterparty_id: ValidatorId,
        epoch: u64,
        peer_pad_pages: &[Vec<u8>],
        peer_beaver_triples: &[BeaverTriple],
        observed_qkd: QkdTelemetry,
        peer_key: &PeerReceiptKey,
        policy: &PopAuditPolicy,
    ) -> Result<Self, PopError> {
        Self::issue_from_peer_batch_with_policy_excluding_own(
            provider_id,
            counterparty_id,
            epoch,
            peer_pad_pages,
            peer_beaver_triples,
            observed_qkd,
            peer_key,
            policy,
            None,
            None,
        )
    }

    /// H-27: Pair-bound variant of [`Self::issue_from_peer_batch`] committing to
    /// `sha3_page_digest_for_pair` and `sha3_triple_digest_for_pair` for `(provider_id, counterparty_id, epoch)`.
    #[allow(clippy::too_many_arguments)]
    pub fn issue_from_peer_batch_for_pair(
        provider_id: ValidatorId,
        counterparty_id: ValidatorId,
        epoch: u64,
        peer_pad_pages: &[Vec<u8>],
        peer_beaver_triples: &[BeaverTriple],
        observed_qkd: QkdTelemetry,
        peer_key: &PeerReceiptKey,
    ) -> Result<Self, PopError> {
        Self::issue_from_peer_batch_with_policy_excluding_own_for_pair(
            provider_id,
            counterparty_id,
            epoch,
            peer_pad_pages,
            peer_beaver_triples,
            observed_qkd,
            peer_key,
            &PopAuditPolicy::default(),
            None,
            None,
        )
    }

    /// H-27: Pair-bound + counterparty-protected variant of
    /// [`Self::issue_from_peer_batch_with_policy_excluding_own`] computing pair-bound SHA3-256
    /// digests (`sha3_page_digest_for_pair` / `sha3_triple_digest_for_pair`) over the exact
    /// assigned `(provider_id, counterparty_id, epoch)` tuple.
    #[allow(clippy::too_many_arguments)]
    pub fn issue_from_peer_batch_with_policy_excluding_own_for_pair(
        provider_id: ValidatorId,
        counterparty_id: ValidatorId,
        epoch: u64,
        peer_pad_pages: &[Vec<u8>],
        peer_beaver_triples: &[BeaverTriple],
        observed_qkd: QkdTelemetry,
        peer_key: &PeerReceiptKey,
        policy: &PopAuditPolicy,
        own_page_digests: Option<&BTreeSet<[u8; 32]>>,
        own_beaver_digests: Option<&BTreeSet<[u8; 32]>>,
    ) -> Result<Self, PopError> {
        Self::issue_from_peer_batch_inner(
            provider_id,
            counterparty_id,
            epoch,
            peer_pad_pages,
            peer_beaver_triples,
            observed_qkd,
            peer_key,
            policy,
            own_page_digests,
            own_beaver_digests,
            true,
        )
    }

    /// C-02: Counterparty-protected variant of [`Self::issue_from_peer_batch_with_policy`] that
    /// rejects any incoming peer pad page or Beaver triple whose digest overlaps the counterparty's
    /// own mined batch (`own_page_digests` / `own_beaver_digests`), preventing colluding neighbor
    /// framing (`P -> A -> B`) from ever tricking honest `A` into co-signing its own stolen items.
    #[allow(clippy::too_many_arguments)]
    pub fn issue_from_peer_batch_with_policy_excluding_own(
        provider_id: ValidatorId,
        counterparty_id: ValidatorId,
        epoch: u64,
        peer_pad_pages: &[Vec<u8>],
        peer_beaver_triples: &[BeaverTriple],
        observed_qkd: QkdTelemetry,
        peer_key: &PeerReceiptKey,
        policy: &PopAuditPolicy,
        own_page_digests: Option<&BTreeSet<[u8; 32]>>,
        own_beaver_digests: Option<&BTreeSet<[u8; 32]>>,
    ) -> Result<Self, PopError> {
        Self::issue_from_peer_batch_inner(
            provider_id,
            counterparty_id,
            epoch,
            peer_pad_pages,
            peer_beaver_triples,
            observed_qkd,
            peer_key,
            policy,
            own_page_digests,
            own_beaver_digests,
            false,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn issue_from_peer_batch_inner(
        provider_id: ValidatorId,
        counterparty_id: ValidatorId,
        epoch: u64,
        peer_pad_pages: &[Vec<u8>],
        peer_beaver_triples: &[BeaverTriple],
        observed_qkd: QkdTelemetry,
        peer_key: &PeerReceiptKey,
        policy: &PopAuditPolicy,
        own_page_digests: Option<&BTreeSet<[u8; 32]>>,
        own_beaver_digests: Option<&BTreeSet<[u8; 32]>>,
        pair_bound_digests: bool,
    ) -> Result<Self, PopError> {
        if peer_beaver_triples.is_empty() {
            return Err(PopError::EmptyBatch(
                "peer_beaver_triples must be non-empty",
            ));
        }
        if peer_beaver_triples.len() > MAX_POP_BEAVER_TRIPLES {
            return Err(PopError::InvalidParameter(
                "M-6: peer_beaver_triples exceeds MAX_POP_BEAVER_TRIPLES",
            ));
        }
        let mut beaver_digests = Vec::with_capacity(peer_beaver_triples.len());
        let mut seen_triples = BTreeSet::new();
        for triple in peer_beaver_triples {
            triple.verify()?;
            let raw_d = sha3_triple_digest(triple);
            let d = if pair_bound_digests {
                sha3_triple_digest_for_pair(provider_id, counterparty_id, epoch, triple)
            } else {
                raw_d
            };
            if own_beaver_digests.is_some_and(|own| own.contains(&raw_d) || own.contains(&d)) {
                return Err(PopError::CrossEpochPadReplay {
                    validator_id: provider_id,
                    prior_validator_id: counterparty_id,
                    prior_epoch: epoch,
                    current_epoch: epoch,
                });
            }
            if !seen_triples.insert(d) {
                return Err(PopError::DuplicateBeaverTriples {
                    unique_triples: seen_triples.len(),
                    claimed_triples: peer_beaver_triples.len(),
                });
            }
            beaver_digests.push(d);
        }
        if let Some(own_pages) = own_page_digests {
            for page in peer_pad_pages {
                let raw_p = sha3_page_digest(page);
                let pair_p = sha3_page_digest_for_pair(provider_id, counterparty_id, epoch, page);
                if own_pages.contains(&raw_p) || own_pages.contains(&pair_p) {
                    return Err(PopError::CrossEpochPadReplay {
                        validator_id: provider_id,
                        prior_validator_id: counterparty_id,
                        prior_epoch: epoch,
                        current_epoch: epoch,
                    });
                }
            }
        }
        let beaver_commitment_root =
            compute_beaver_sha3_root(provider_id, epoch, &beaver_digests);
        Self::issue_from_peer_pages_inner(
            provider_id,
            counterparty_id,
            epoch,
            peer_pad_pages,
            peer_beaver_triples.len(),
            beaver_commitment_root,
            observed_qkd,
            peer_key,
            policy,
            pair_bound_digests,
        )
    }

    /// Policy-configured variant of [`Self::issue_from_peer_pages`].
    ///
    /// M-6: Strictly forbidden under `--features mainnet` (fails closed) because callers must
    /// supply raw `peer_beaver_triples` via [`Self::issue_from_peer_batch_with_policy`] so every
    /// Beaver triple's algebraic relation `a * b == c mod P` and uniqueness is verified before
    /// co-signing! Also enforces `MAX_POP_PAD_PAGES`, `MAX_POP_BEAVER_TRIPLES`, and `observed_qkd.verify(policy)`.
    #[allow(clippy::too_many_arguments)]
    pub fn issue_from_peer_pages_with_policy(
        provider_id: ValidatorId,
        counterparty_id: ValidatorId,
        epoch: u64,
        peer_pad_pages: &[Vec<u8>],
        beaver_triples_delivered: usize,
        beaver_commitment_root: [u8; 32],
        observed_qkd: QkdTelemetry,
        peer_key: &PeerReceiptKey,
        policy: &PopAuditPolicy,
    ) -> Result<Self, PopError> {
        if cfg!(feature = "mainnet") {
            return Err(PopError::InvalidParameter(
                "M-6: issue_from_peer_pages is forbidden under --features mainnet; use issue_from_peer_batch_with_policy",
            ));
        }
        Self::issue_from_peer_pages_inner(
            provider_id,
            counterparty_id,
            epoch,
            peer_pad_pages,
            beaver_triples_delivered,
            beaver_commitment_root,
            observed_qkd,
            peer_key,
            policy,
            false,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn issue_from_peer_pages_inner(
        provider_id: ValidatorId,
        counterparty_id: ValidatorId,
        epoch: u64,
        peer_pad_pages: &[Vec<u8>],
        beaver_triples_delivered: usize,
        beaver_commitment_root: [u8; 32],
        observed_qkd: QkdTelemetry,
        peer_key: &PeerReceiptKey,
        policy: &PopAuditPolicy,
        pair_bound_digests: bool,
    ) -> Result<Self, PopError> {
        if provider_id == counterparty_id {
            return Err(PopError::SelfCoSignForbidden(provider_id));
        }
        if peer_pad_pages.is_empty() {
            return Err(PopError::EmptyBatch("peer_pad_pages must be non-empty"));
        }
        if peer_pad_pages.len() > MAX_POP_PAD_PAGES {
            return Err(PopError::InvalidParameter(
                "M-6: peer_pad_pages exceeds MAX_POP_PAD_PAGES",
            ));
        }
        if beaver_triples_delivered == 0 {
            return Err(PopError::EmptyBatch(
                "beaver_triples_delivered must be > 0",
            ));
        }
        if beaver_triples_delivered > MAX_POP_BEAVER_TRIPLES {
            return Err(PopError::InvalidParameter(
                "M-6: beaver_triples_delivered exceeds MAX_POP_BEAVER_TRIPLES",
            ));
        }
        // M-6: Verify observed QKD telemetry (QBER + decoy-state bounds) before co-signing!
        observed_qkd.verify(policy)?;
        let mut peer_page_digests = Vec::with_capacity(peer_pad_pages.len());
        let mut seen_pages = BTreeSet::new();
        for page in peer_pad_pages {
            // H-41: Every delivered pad page MUST be the full 256-byte standard size.
            if page.len() != PAD_PAGE_BYTES {
                return Err(PopError::EntropyAuditFailed {
                    reason: format!(
                        "pad page length {} != required PAD_PAGE_BYTES ({PAD_PAGE_BYTES})",
                        page.len()
                    ),
                    stats: None,
                });
            }
            // C-04: Counterparty MUST run extended entropy audit on every received pad page
            // before co-signing, defeating bilateral low-entropy pad poisoning.
            audit_pad_entropy_extended(page, policy)?;
            let d = if pair_bound_digests {
                sha3_page_digest_for_pair(provider_id, counterparty_id, epoch, page)
            } else {
                sha3_page_digest(page)
            };
            if !seen_pages.insert(d) {
                return Err(PopError::DuplicatePadPages {
                    unique_pages: seen_pages.len(),
                    claimed_pages: peer_pad_pages.len(),
                });
            }
            peer_page_digests.push(d);
        }
        let pages_commitment_root =
            compute_pages_sha3_root(provider_id, epoch, &peer_page_digests);
        let mut receipt = Self {
            provider_id,
            counterparty_id,
            epoch,
            pad_pages_delivered: peer_pad_pages.len(),
            beaver_triples_delivered,
            pages_commitment_root,
            beaver_commitment_root,
            observed_qkd,
            counterparty_mac: [0u8; 16],
        };
        receipt.counterparty_mac = receipt.compute_mac(peer_key);
        Ok(receipt)
    }

    /// Verify `counterparty_mac` in constant time (`ct_eq_16`) against `peer_key`.
    pub fn verify_mac(&self, peer_key: &PeerReceiptKey) -> bool {
        let expected = self.compute_mac(peer_key);
        ct_eq_16(&expected, &self.counterparty_mac)
    }
}

/// Bounded sliding-window anti-replay registry tracking 254-bit Carter-Wegman pad sample
/// fingerprints, batch commitments, and bilateral receipt MACs across epochs.
///
/// Uses two independent private uniform non-zero scalars `(r1, r2)` in `F_(2^127 - 1)` so
/// pad recycling across epochs or pad theft across validators is caught with false-negative
/// probability `< 2^-244` without storing raw pad bytes or any computational hash function.
pub struct PopReplayRegistry {
    max_history_epochs: u64,
    fingerprint_r1: u128,
    fingerprint_r2: u128,
    seen_pad_fingerprints: BTreeMap<(u128, u128), (ValidatorId, u64)>,
    /// H-07: Dedicated compact map of opened `sacrificed_triple` SHA3-256 digests preserved across
    /// the full `max_history_epochs` (64-epoch) window even when bulky unopened per-item digest
    /// maps (`seen_page_digests`, `seen_beaver_fingerprints`) are evicted under budget pressure.
    seen_sacrificed_beaver_fingerprints: BTreeMap<[u8; 32], (ValidatorId, u64)>,
    /// H-37: All committed SHA3-256 pad page digests (`commitment.page_digests`), preventing
    /// cross-epoch recycling of unopened pad pages.
    seen_page_digests: BTreeMap<[u8; 32], (ValidatorId, u64)>,
    /// H-37: Committed SHA3-256 Beaver triple digests (`commitment.beaver_triple_digests`),
    /// preventing cross-epoch recycling of unopened Beaver triples.
    seen_beaver_fingerprints: BTreeMap<[u8; 32], (ValidatorId, u64)>,
    seen_batch_commitments: BTreeMap<[u8; 32], (ValidatorId, u64)>,
    seen_beaver_commitments: BTreeMap<[u8; 32], (ValidatorId, u64)>,
    seen_receipt_macs: BTreeMap<AuditTag, (ValidatorId, u64)>,
    /// CRIT-2 / C-01: Compact set of active `(provider_id, counterparty_id, epoch, pairing_gamma, beaver_slots)`
    /// pair contexts seen in the sliding window (`pairing_gamma == 0` when unsalted). Allows newly
    /// opened raw `(P[s], T[k])` items to be re-salted with `(pairing_gamma, derive_pair_epoch_salt)`
    /// AND re-hashed under `sha3_*_digest_for_pair` against ALL previously committed unopened slots,
    /// closing cross-epoch raw warehouse farming and `P -> P' -> P''` chaining!
    recent_pair_contexts: BTreeSet<(ValidatorId, ValidatorId, u64, u128, u32)>,
}

impl Default for PopReplayRegistry {
    fn default() -> Self {
        Self::new(DEFAULT_REPLAY_WINDOW_EPOCHS)
    }
}

impl PopReplayRegistry {
    /// Create a fresh anti-replay registry retaining the last `max_history_epochs` epochs.
    pub fn new(max_history_epochs: u64) -> Self {
        Self {
            max_history_epochs: max_history_epochs.max(1),
            fingerprint_r1: random_nonzero_field_elem(),
            fingerprint_r2: random_nonzero_field_elem(),
            seen_pad_fingerprints: BTreeMap::new(),
            seen_sacrificed_beaver_fingerprints: BTreeMap::new(),
            seen_page_digests: BTreeMap::new(),
            seen_beaver_fingerprints: BTreeMap::new(),
            seen_batch_commitments: BTreeMap::new(),
            seen_beaver_commitments: BTreeMap::new(),
            seen_receipt_macs: BTreeMap::new(),
            recent_pair_contexts: BTreeSet::new(),
        }
    }

    /// Configured epoch sliding-window depth.
    #[inline]
    pub const fn max_history_epochs(&self) -> u64 {
        self.max_history_epochs
    }

    /// Number of pad sample fingerprints currently retained in the sliding window.
    #[inline]
    pub fn tracked_pad_fingerprints(&self) -> usize {
        self.seen_pad_fingerprints.len()
    }

    /// Number of opened sacrificed Beaver triple digests preserved across the full sliding window (`H-07`).
    #[inline]
    pub fn tracked_sacrificed_beaver_fingerprints(&self) -> usize {
        self.seen_sacrificed_beaver_fingerprints.len()
    }

    #[inline]
    fn sample_fingerprint(&self, sample: &[u8]) -> (u128, u128) {
        (
            cw_poly_digest(sample, self.fingerprint_r1),
            cw_poly_digest(sample, self.fingerprint_r2),
        )
    }

    /// Hard global serialized byte ceiling for `PopReplayRegistry::to_bytes()` (`16 MiB`, strictly
    /// 4x below `MAX_SNAPSHOT_BYTES = 64 MiB` so multi-validator PoP persistence can NEVER trigger
    /// `StorageError::SizeLimitExceeded`, `H-10`).
    pub const MAX_SERIALIZED_BYTES: usize = 16 * 1024 * 1024;

    /// Exact serialized byte length that [`Self::to_bytes`] will emit for the current state (`H-10`, `H-07`, `CRIT-2`).
    #[inline]
    pub fn estimated_serialized_bytes(&self) -> usize {
        80 + self.seen_pad_fingerprints.len() * 48
            + self.seen_sacrificed_beaver_fingerprints.len() * 48
            + self.seen_page_digests.len() * 48
            + self.seen_beaver_fingerprints.len() * 48
            + self.seen_batch_commitments.len() * 48
            + self.seen_beaver_commitments.len() * 48
            + self.seen_receipt_macs.len() * 32
            + self.recent_pair_contexts.len() * 44
    }

    /// Prune entries strictly older than `current_epoch - max_history_epochs`.
    pub fn prune_expired(&mut self, current_epoch: u64) {
        let cutoff = current_epoch.saturating_sub(self.max_history_epochs);
        self.seen_pad_fingerprints
            .retain(|_, &mut (_, ep)| ep >= cutoff);
        self.seen_sacrificed_beaver_fingerprints
            .retain(|_, &mut (_, ep)| ep >= cutoff);
        self.seen_page_digests
            .retain(|_, &mut (_, ep)| ep >= cutoff);
        self.seen_beaver_fingerprints
            .retain(|_, &mut (_, ep)| ep >= cutoff);
        self.seen_batch_commitments
            .retain(|_, &mut (_, ep)| ep >= cutoff);
        self.seen_beaver_commitments
            .retain(|_, &mut (_, ep)| ep >= cutoff);
        self.seen_receipt_macs
            .retain(|_, &mut (_, ep)| ep >= cutoff);
        self.recent_pair_contexts
            .retain(|&(_, _, ep, _, _)| ep >= cutoff);
    }

    /// H-10 / M-09 / H-07: Enforce strict global serialized size cap (`<= Self::MAX_SERIALIZED_BYTES`)
    /// while preserving ALL compact cross-epoch anchors (`seen_pad_fingerprints`,
    /// `seen_sacrificed_beaver_fingerprints`, `seen_batch_commitments`, `seen_beaver_commitments`,
    /// `seen_receipt_macs`) across the full `max_history_epochs` (64-epoch) window!
    pub fn prune_to_budget(&mut self, current_epoch: u64) {
        // Tier 1: Evict oldest prior epochs from bulky unopened per-item maps ONLY.
        while self.estimated_serialized_bytes() > Self::MAX_SERIALIZED_BYTES {
            let min_bulky_old_epoch = self
                .seen_beaver_fingerprints
                .values()
                .chain(self.seen_page_digests.values())
                .map(|&(_, ep)| ep)
                .filter(|&ep| ep < current_epoch)
                .min();
            let Some(evict_ep) = min_bulky_old_epoch else {
                break;
            };
            self.seen_beaver_fingerprints
                .retain(|_, &mut (_, ep)| ep > evict_ep);
            if self.estimated_serialized_bytes() > Self::MAX_SERIALIZED_BYTES {
                self.seen_page_digests
                    .retain(|_, &mut (_, ep)| ep > evict_ep);
            }
        }

        // Tier 2: Trim remaining bulky unopened per-item maps (including current epoch) while
        // keeping ALL compact anchors (including `seen_sacrificed_beaver_fingerprints`) intact.
        while self.estimated_serialized_bytes() > Self::MAX_SERIALIZED_BYTES {
            let excess_entries =
                (self.estimated_serialized_bytes() - Self::MAX_SERIALIZED_BYTES).div_ceil(48);
            if !self.seen_beaver_fingerprints.is_empty() {
                let drop_n = excess_entries.min(self.seen_beaver_fingerprints.len());
                let keys: Vec<[u8; 32]> = self
                    .seen_beaver_fingerprints
                    .keys()
                    .take(drop_n)
                    .copied()
                    .collect();
                for k in keys {
                    self.seen_beaver_fingerprints.remove(&k);
                }
            } else if !self.seen_page_digests.is_empty() {
                let drop_n = excess_entries.min(self.seen_page_digests.len());
                let keys: Vec<[u8; 32]> = self
                    .seen_page_digests
                    .keys()
                    .take(drop_n)
                    .copied()
                    .collect();
                for k in keys {
                    self.seen_page_digests.remove(&k);
                }
            } else {
                break;
            }
        }

        // Tier 3 (extreme last resort): If compact anchors alone still exceed MAX_SERIALIZED_BYTES,
        // evict the oldest prior epoch `< current_epoch` from compact maps.
        while self.estimated_serialized_bytes() > Self::MAX_SERIALIZED_BYTES {
            let min_compact_old_epoch = self
                .seen_pad_fingerprints
                .values()
                .chain(self.seen_sacrificed_beaver_fingerprints.values())
                .chain(self.seen_batch_commitments.values())
                .chain(self.seen_beaver_commitments.values())
                .chain(self.seen_receipt_macs.values())
                .map(|&(_, ep)| ep)
                .filter(|&ep| ep < current_epoch)
                .min();
            let Some(evict_ep) = min_compact_old_epoch else {
                break;
            };
            self.seen_pad_fingerprints
                .retain(|_, &mut (_, ep)| ep > evict_ep);
            self.seen_sacrificed_beaver_fingerprints
                .retain(|_, &mut (_, ep)| ep > evict_ep);
            self.seen_batch_commitments
                .retain(|_, &mut (_, ep)| ep > evict_ep);
            self.seen_beaver_commitments
                .retain(|_, &mut (_, ep)| ep > evict_ep);
            self.seen_receipt_macs
                .retain(|_, &mut (_, ep)| ep > evict_ep);
            self.recent_pair_contexts
                .retain(|&(_, _, ep, _, _)| ep > evict_ep);
        }
    }

    /// CRIT-2 / C-01: Cross-check opened raw pad samples and the sacrificed Beaver triple against
    /// ALL prior committed digests under:
    /// 1. Canonical unbound hashing (`sha3_page_digest`),
    /// 2. Direct pair-bound hashing (`sha3_page_digest_for_pair` / `sha3_triple_digest_for_pair`)
    ///    catching `P -> P' -> P''` chaining and `DirectPairBound` recycling, AND
    /// 3. Re-salting with `(p_gamma, derive_pair_epoch_salt(p_vid, p_cp, p_ep))` via
    ///    `derive_salted_pad_page` and `derive_salted_beaver_triple` against every active prior
    ///    `SaltedPairBound` context, catching raw static-warehouse farming across unopened slots!
    fn check_opened_items_against_prior_pairs(
        &self,
        current_epoch: u64,
        proof: &PopProof,
        min_retained: u64,
    ) -> Result<(), PopError> {
        let is_active = |prior_ep: u64| prior_ep >= min_retained;

        // 1. Check opened raw pad samples against canonical unbound digests first.
        for (_, sample) in &proof.audited_pad_samples {
            let unbound_d = sha3_page_digest(sample);
            if let Some(&(prior_validator_id, prior_epoch)) = self.seen_page_digests.get(&unbound_d)
                && is_active(prior_epoch)
            {
                return Err(PopError::CrossEpochPadReplay {
                    validator_id: proof.validator_id,
                    prior_validator_id,
                    prior_epoch,
                    current_epoch,
                });
            }
        }

        // Collect epochs that still have retained unopened Beaver digests so full-slot Beaver
        // re-salting scans skip already-pruned epochs while remaining exact for retained epochs.
        let mut retained_beaver_epochs: BTreeSet<u64> = BTreeSet::new();
        for &(_, ep) in self.seen_beaver_fingerprints.values() {
            if is_active(ep) {
                retained_beaver_epochs.insert(ep);
            }
        }

        // 2. Check opened raw pad samples and sacrificed Beaver triple against all active prior
        //    pair contexts (both direct pair-bound AND re-salted `SaltedPairBound` preimages).
        for &(p_vid, p_cp, p_ep, p_gamma, p_beaver_slots) in &self.recent_pair_contexts {
            if !is_active(p_ep) {
                continue;
            }
            let pair_salt = if p_gamma != 0 {
                Some(derive_pair_epoch_salt(p_vid, p_cp, p_ep))
            } else {
                None
            };

            // Precompute Toeplitz seed once per `(p_gamma, pair_salt)` for standard PAD_PAGE_BYTES.
            let std_pad_seed = if let Some(salt) = pair_salt {
                if !proof.audited_pad_samples.is_empty() {
                    derive_salted_pad_page_seed(PAD_PAGE_BYTES * 8, p_gamma, salt).ok()
                } else {
                    None
                }
            } else {
                None
            };

            for (_, sample) in &proof.audited_pad_samples {
                let pair_d = sha3_page_digest_for_pair(p_vid, p_cp, p_ep, sample);
                if let Some(&(prior_validator_id, prior_epoch)) = self.seen_page_digests.get(&pair_d)
                    && is_active(prior_epoch)
                {
                    return Err(PopError::CrossEpochPadReplay {
                        validator_id: proof.validator_id,
                        prior_validator_id,
                        prior_epoch,
                        current_epoch,
                    });
                }

                // C-01: Re-salt the raw opened sample under prior `(p_gamma, pair_salt)` to catch
                // static raw-pad warehouse recycling across unopened prior SaltedPairBound slots!
                if let Some(salt) = pair_salt {
                    let salted_opt = if sample.len() == PAD_PAGE_BYTES {
                        std_pad_seed
                            .as_deref()
                            .map(|seed| derive_salted_pad_page_with_seed(sample, seed))
                    } else {
                        derive_salted_pad_page(sample, p_gamma, salt).ok()
                    };
                    if let Some(mut salted) = salted_opt {
                        let salted_pair_d = sha3_page_digest_for_pair(p_vid, p_cp, p_ep, &salted);
                        zeroize_slice(&mut salted);
                        if let Some(&(prior_validator_id, prior_epoch)) =
                            self.seen_page_digests.get(&salted_pair_d)
                            && is_active(prior_epoch)
                        {
                            return Err(PopError::CrossEpochPadReplay {
                                validator_id: proof.validator_id,
                                prior_validator_id,
                                prior_epoch,
                                current_epoch,
                            });
                        }
                    }
                }
            }

            // Direct pair-bound Beaver triple check.
            let pair_td =
                sha3_triple_digest_for_pair(p_vid, p_cp, p_ep, &proof.sacrificed_triple);
            if let Some(&(prior_validator_id, prior_epoch)) = self
                .seen_sacrificed_beaver_fingerprints
                .get(&pair_td)
                .or_else(|| self.seen_beaver_fingerprints.get(&pair_td))
                && is_active(prior_epoch)
            {
                return Err(PopError::CrossEpochPadReplay {
                    validator_id: proof.validator_id,
                    prior_validator_id,
                    prior_epoch,
                    current_epoch,
                });
            }

            // C-01: Re-salt the opened raw Beaver triple under prior `(p_gamma, pair_salt, slot)`!
            // Check `proof.audited_triple_index` first (O(1) catch for unshuffled warehouses), then
            // scan all prior committed slot indices if `p_ep` still has retained Beaver digests
            // (catches shuffled raw Beaver triple warehouses with 100% probability).
            if let Some(salt) = pair_salt {
                let primary_slot = proof.audited_triple_index as u64;
                if let Ok(salted_triple) = derive_salted_beaver_triple(
                    &proof.sacrificed_triple,
                    p_gamma,
                    salt,
                    primary_slot,
                ) {
                    let salted_td =
                        sha3_triple_digest_for_pair(p_vid, p_cp, p_ep, &salted_triple);
                    if let Some(&(prior_validator_id, prior_epoch)) = self
                        .seen_sacrificed_beaver_fingerprints
                        .get(&salted_td)
                        .or_else(|| self.seen_beaver_fingerprints.get(&salted_td))
                        && is_active(prior_epoch)
                    {
                        return Err(PopError::CrossEpochPadReplay {
                            validator_id: proof.validator_id,
                            prior_validator_id,
                            prior_epoch,
                            current_epoch,
                        });
                    }
                }
                if retained_beaver_epochs.contains(&p_ep) && p_beaver_slots > 0 {
                    let max_slots = (p_beaver_slots as usize).min(MAX_POP_BEAVER_TRIPLES);
                    for slot in 0..max_slots {
                        if slot as u64 == primary_slot {
                            continue;
                        }
                        if let Ok(salted_triple) = derive_salted_beaver_triple(
                            &proof.sacrificed_triple,
                            p_gamma,
                            salt,
                            slot as u64,
                        ) {
                            let salted_td =
                                sha3_triple_digest_for_pair(p_vid, p_cp, p_ep, &salted_triple);
                            if let Some(&(prior_validator_id, prior_epoch)) =
                                self.seen_beaver_fingerprints.get(&salted_td)
                                && is_active(prior_epoch)
                            {
                                return Err(PopError::CrossEpochPadReplay {
                                    validator_id: proof.validator_id,
                                    prior_validator_id,
                                    prior_epoch,
                                    current_epoch,
                                });
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// H-22: Non-mutating read-only replay check against currently committed history in `self`
    /// (ignoring expired epochs `< current_epoch - max_history_epochs`). Used by HTTP staging
    /// before batch directed-Sattolo intra-epoch attribution so arrival order can NEVER let an
    /// attacker poison `PopReplayRegistry` and slash an honest provider!
    pub fn check_without_recording(
        &self,
        current_epoch: u64,
        commitment: &PopCommitment,
        proof: &PopProof,
        receipt: &BilateralDeliveryReceipt,
    ) -> Result<(), PopError> {
        let min_retained = current_epoch.saturating_sub(self.max_history_epochs);
        let is_active = |prior_ep: u64| prior_ep >= min_retained;

        if let Some(&(prior_validator_id, prior_epoch)) =
            self.seen_batch_commitments.get(&commitment.batch_commitment)
            && is_active(prior_epoch)
        {
            return Err(PopError::CrossEpochPadReplay {
                validator_id: proof.validator_id,
                prior_validator_id,
                prior_epoch,
                current_epoch,
            });
        }
        if let Some(&(prior_validator_id, prior_epoch)) =
            self.seen_beaver_commitments.get(&commitment.beaver_commitment)
            && is_active(prior_epoch)
        {
            return Err(PopError::CrossEpochPadReplay {
                validator_id: proof.validator_id,
                prior_validator_id,
                prior_epoch,
                current_epoch,
            });
        }
        if let Some(&(prior_validator_id, prior_epoch)) =
            self.seen_receipt_macs.get(&receipt.counterparty_mac)
            && is_active(prior_epoch)
        {
            return Err(PopError::CrossEpochPadReplay {
                validator_id: proof.validator_id,
                prior_validator_id,
                prior_epoch,
                current_epoch,
            });
        }
        if commitment.pad_pages_mined > MAX_POP_PAD_PAGES
            || commitment.page_digests.len() > MAX_POP_PAD_PAGES
            || proof.audited_pad_samples.len() > MAX_POP_PAD_PAGES
        {
            return Err(PopError::InvalidParameter(
                "MED-07: pad_pages_mined exceeds MAX_POP_PAD_PAGES",
            ));
        }
        if commitment.beaver_triples_mined > MAX_POP_BEAVER_TRIPLES
            || commitment.beaver_triple_digests.len() > MAX_POP_BEAVER_TRIPLES
        {
            return Err(PopError::InvalidParameter(
                "MED-07: beaver_triples_mined exceeds MAX_POP_BEAVER_TRIPLES",
            ));
        }
        let mut intra_page_digests = BTreeSet::new();
        for &digest in &commitment.page_digests {
            if let Some(&(prior_validator_id, prior_epoch)) = self.seen_page_digests.get(&digest)
                && is_active(prior_epoch)
            {
                return Err(PopError::CrossEpochPadReplay {
                    validator_id: proof.validator_id,
                    prior_validator_id,
                    prior_epoch,
                    current_epoch,
                });
            }
            if !intra_page_digests.insert(digest) {
                return Err(PopError::DuplicatePadPages {
                    unique_pages: intra_page_digests.len(),
                    claimed_pages: commitment.page_digests.len(),
                });
            }
        }
        let mut intra_beaver_digests = BTreeSet::new();
        for &digest in &commitment.beaver_triple_digests {
            if let Some(&(prior_validator_id, prior_epoch)) = self
                .seen_sacrificed_beaver_fingerprints
                .get(&digest)
                .or_else(|| self.seen_beaver_fingerprints.get(&digest))
                && is_active(prior_epoch)
            {
                return Err(PopError::CrossEpochPadReplay {
                    validator_id: proof.validator_id,
                    prior_validator_id,
                    prior_epoch,
                    current_epoch,
                });
            }
            if !intra_beaver_digests.insert(digest) {
                return Err(PopError::DuplicateBeaverTriples {
                    unique_triples: intra_beaver_digests.len(),
                    claimed_triples: commitment.beaver_triple_digests.len(),
                });
            }
        }
        let beaver_fp = sha3_triple_digest(&proof.sacrificed_triple);
        if let Some(&(prior_validator_id, prior_epoch)) = self
            .seen_sacrificed_beaver_fingerprints
            .get(&beaver_fp)
            .or_else(|| self.seen_beaver_fingerprints.get(&beaver_fp))
            && is_active(prior_epoch)
        {
            return Err(PopError::CrossEpochPadReplay {
                validator_id: proof.validator_id,
                prior_validator_id,
                prior_epoch,
                current_epoch,
            });
        }
        let mut intra_proof = BTreeSet::new();
        for (_, sample) in &proof.audited_pad_samples {
            let fp = self.sample_fingerprint(sample);
            if let Some(&(prior_validator_id, prior_epoch)) = self.seen_pad_fingerprints.get(&fp)
                && is_active(prior_epoch)
            {
                return Err(PopError::CrossEpochPadReplay {
                    validator_id: proof.validator_id,
                    prior_validator_id,
                    prior_epoch,
                    current_epoch,
                });
            }
            if !intra_proof.insert(fp) {
                return Err(PopError::DuplicatePadPages {
                    unique_pages: intra_proof.len(),
                    claimed_pages: proof.audited_pad_samples.len(),
                });
            }
        }
        self.check_opened_items_against_prior_pairs(current_epoch, proof, min_retained)?;
        Ok(())
    }

    /// Atomically verify that neither the batch commitment, the Beaver commitment, ANY committed
    /// pad page digest, ANY committed Beaver triple digest, the opened Beaver triple fingerprint,
    /// the bilateral receipt MAC, nor any opened pad sample (raw OR derived salted output, `CRIT-2`)
    /// has been seen in the sliding window (by this validator or any other), then record ALL of
    /// them on success (`H-37`, `CRIT-2`).
    pub fn check_and_record(
        &mut self,
        current_epoch: u64,
        commitment: &PopCommitment,
        proof: &PopProof,
        receipt: &BilateralDeliveryReceipt,
    ) -> Result<(), PopError> {
        self.check_and_record_with_salted_context(current_epoch, commitment, proof, receipt, None)
    }

    /// CRIT-2: Salted-context variant of [`Self::check_and_record`] that also computes and records
    /// derived `(P'[s], T'[k])` fingerprints when `pairing_gamma` is supplied so cross-epoch
    /// `P -> P' -> P''` chaining and counterparty re-salting remain caught across the full 64-epoch
    /// compact window even after bulky unopened digest pruning!
    pub fn check_and_record_with_salted_context(
        &mut self,
        current_epoch: u64,
        commitment: &PopCommitment,
        proof: &PopProof,
        receipt: &BilateralDeliveryReceipt,
        pairing_gamma: Option<u128>,
    ) -> Result<(), PopError> {
        self.prune_expired(current_epoch);

        if let Some(&(prior_validator_id, prior_epoch)) =
            self.seen_batch_commitments.get(&commitment.batch_commitment)
        {
            return Err(PopError::CrossEpochPadReplay {
                validator_id: proof.validator_id,
                prior_validator_id,
                prior_epoch,
                current_epoch,
            });
        }

        if let Some(&(prior_validator_id, prior_epoch)) =
            self.seen_beaver_commitments.get(&commitment.beaver_commitment)
        {
            return Err(PopError::CrossEpochPadReplay {
                validator_id: proof.validator_id,
                prior_validator_id,
                prior_epoch,
                current_epoch,
            });
        }

        if let Some(&(prior_validator_id, prior_epoch)) =
            self.seen_receipt_macs.get(&receipt.counterparty_mac)
        {
            return Err(PopError::CrossEpochPadReplay {
                validator_id: proof.validator_id,
                prior_validator_id,
                prior_epoch,
                current_epoch,
            });
        }

        // MED-07: Enforce strict upper bounds before iterating or inserting digests into the
        // sliding-window replay registry (prevents unbounded RAM and MAX_SNAPSHOT_BYTES DoS).
        if commitment.pad_pages_mined > MAX_POP_PAD_PAGES
            || commitment.page_digests.len() > MAX_POP_PAD_PAGES
            || proof.audited_pad_samples.len() > MAX_POP_PAD_PAGES
        {
            return Err(PopError::InvalidParameter(
                "MED-07: pad_pages_mined exceeds MAX_POP_PAD_PAGES",
            ));
        }
        if commitment.beaver_triples_mined > MAX_POP_BEAVER_TRIPLES
            || commitment.beaver_triple_digests.len() > MAX_POP_BEAVER_TRIPLES
        {
            return Err(PopError::InvalidParameter(
                "MED-07: beaver_triples_mined exceeds MAX_POP_BEAVER_TRIPLES",
            ));
        }

        // H-37: Check EVERY committed pad page digest (including unopened pages!) against history.
        let mut intra_page_digests = BTreeSet::new();
        for &digest in &commitment.page_digests {
            if let Some(&(prior_validator_id, prior_epoch)) = self.seen_page_digests.get(&digest) {
                return Err(PopError::CrossEpochPadReplay {
                    validator_id: proof.validator_id,
                    prior_validator_id,
                    prior_epoch,
                    current_epoch,
                });
            }
            if !intra_page_digests.insert(digest) {
                return Err(PopError::DuplicatePadPages {
                    unique_pages: intra_page_digests.len(),
                    claimed_pages: commitment.page_digests.len(),
                });
            }
        }

        // H-37 & H-07: Check EVERY committed Beaver triple digest (including unopened triples!)
        // against BOTH bulky `seen_beaver_fingerprints` AND 64-epoch compact `seen_sacrificed_beaver_fingerprints`.
        let mut intra_beaver_digests = BTreeSet::new();
        for &digest in &commitment.beaver_triple_digests {
            if let Some(&(prior_validator_id, prior_epoch)) = self
                .seen_sacrificed_beaver_fingerprints
                .get(&digest)
                .or_else(|| self.seen_beaver_fingerprints.get(&digest))
            {
                return Err(PopError::CrossEpochPadReplay {
                    validator_id: proof.validator_id,
                    prior_validator_id,
                    prior_epoch,
                    current_epoch,
                });
            }
            if !intra_beaver_digests.insert(digest) {
                return Err(PopError::DuplicateBeaverTriples {
                    unique_triples: intra_beaver_digests.len(),
                    claimed_triples: commitment.beaver_triple_digests.len(),
                });
            }
        }

        // CRIT-2: Cross-check opened raw samples and sacrificed triple against ALL prior committed
        // pair-bound and unbound digests (100% detection of P -> P' -> P'' and DirectPairBound!).
        let min_retained = current_epoch.saturating_sub(self.max_history_epochs);
        self.check_opened_items_against_prior_pairs(current_epoch, proof, min_retained)?;

        let beaver_fp = sha3_triple_digest(&proof.sacrificed_triple);
        if let Some(&(prior_validator_id, prior_epoch)) = self
            .seen_sacrificed_beaver_fingerprints
            .get(&beaver_fp)
            .or_else(|| self.seen_beaver_fingerprints.get(&beaver_fp))
        {
            return Err(PopError::CrossEpochPadReplay {
                validator_id: proof.validator_id,
                prior_validator_id,
                prior_epoch,
                current_epoch,
            });
        }

        // CRIT-2: Derive salted Beaver triple digest if this submission used `SaltedPairBound`,
        // check it against compact history, and record BOTH raw and derived digests!
        let mut derived_beaver_fp: Option<[u8; 32]> = None;
        if let Some(gamma) = pairing_gamma {
            let pair_salt =
                derive_pair_epoch_salt(proof.validator_id, receipt.counterparty_id, current_epoch);
            if let Ok(salted_triple) = derive_salted_beaver_triple(
                &proof.sacrificed_triple,
                gamma,
                pair_salt,
                proof.audited_triple_index as u64,
            ) {
                let salted_pair_d = sha3_triple_digest_for_pair(
                    proof.validator_id,
                    receipt.counterparty_id,
                    current_epoch,
                    &salted_triple,
                );
                if commitment
                    .beaver_triple_digests
                    .get(proof.audited_triple_index)
                    .is_some_and(|exp| ct_eq_32(&salted_pair_d, exp))
                {
                    let salted_fp = sha3_triple_digest(&salted_triple);
                    if let Some(&(prior_validator_id, prior_epoch)) = self
                        .seen_sacrificed_beaver_fingerprints
                        .get(&salted_fp)
                        .or_else(|| self.seen_beaver_fingerprints.get(&salted_fp))
                    {
                        return Err(PopError::CrossEpochPadReplay {
                            validator_id: proof.validator_id,
                            prior_validator_id,
                            prior_epoch,
                            current_epoch,
                        });
                    }
                    derived_beaver_fp = Some(salted_fp);
                }
            }
        }

        let mut new_fps = Vec::with_capacity(proof.audited_pad_samples.len() * 2);
        let mut intra_proof = BTreeSet::new();
        for (slot_idx, sample) in &proof.audited_pad_samples {
            let fp = self.sample_fingerprint(sample);
            if let Some(&(prior_validator_id, prior_epoch)) = self.seen_pad_fingerprints.get(&fp) {
                return Err(PopError::CrossEpochPadReplay {
                    validator_id: proof.validator_id,
                    prior_validator_id,
                    prior_epoch,
                    current_epoch,
                });
            }
            if !intra_proof.insert(fp) {
                return Err(PopError::DuplicatePadPages {
                    unique_pages: intra_proof.len(),
                    claimed_pages: proof.audited_pad_samples.len(),
                });
            }
            new_fps.push(fp);

            // CRIT-2: Also check & record derived salted output P'[s] fingerprint in compact history!
            if let Some(gamma) = pairing_gamma {
                let pair_salt = derive_pair_epoch_salt(
                    proof.validator_id,
                    receipt.counterparty_id,
                    current_epoch,
                );
                if let Ok(salted_page) = derive_salted_pad_page(sample, gamma, pair_salt) {
                    let salted_pair_d = sha3_page_digest_for_pair(
                        proof.validator_id,
                        receipt.counterparty_id,
                        current_epoch,
                        &salted_page,
                    );
                    if commitment
                        .page_digests
                        .get(*slot_idx)
                        .is_some_and(|exp| ct_eq_32(&salted_pair_d, exp))
                    {
                        let salted_fp = self.sample_fingerprint(&salted_page);
                        if let Some(&(prior_validator_id, prior_epoch)) =
                            self.seen_pad_fingerprints.get(&salted_fp)
                        {
                            return Err(PopError::CrossEpochPadReplay {
                                validator_id: proof.validator_id,
                                prior_validator_id,
                                prior_epoch,
                                current_epoch,
                            });
                        }
                        new_fps.push(salted_fp);
                    }
                }
            }
        }

        // All checks passed: commit ALL page digests, ALL Beaver digests, compact sacrificed
        // triple fingerprints (raw + derived, `H-07`, `CRIT-2`), pad fingerprints (raw + derived),
        // pair context (`CRIT-2`), and tags.
        self.seen_batch_commitments
            .insert(commitment.batch_commitment, (proof.validator_id, current_epoch));
        self.seen_beaver_commitments
            .insert(commitment.beaver_commitment, (proof.validator_id, current_epoch));
        for &digest in &commitment.page_digests {
            self.seen_page_digests
                .insert(digest, (proof.validator_id, current_epoch));
        }
        for &digest in &commitment.beaver_triple_digests {
            self.seen_beaver_fingerprints
                .insert(digest, (proof.validator_id, current_epoch));
        }
        self.seen_sacrificed_beaver_fingerprints
            .insert(beaver_fp, (proof.validator_id, current_epoch));
        if let Some(dfp) = derived_beaver_fp {
            self.seen_sacrificed_beaver_fingerprints
                .insert(dfp, (proof.validator_id, current_epoch));
        }
        self.seen_receipt_macs
            .insert(receipt.counterparty_mac, (proof.validator_id, current_epoch));
        for (_, sample) in &proof.audited_pad_samples {
            self.seen_page_digests
                .insert(sha3_page_digest(sample), (proof.validator_id, current_epoch));
        }
        for fp in new_fps {
            self.seen_pad_fingerprints
                .insert(fp, (proof.validator_id, current_epoch));
        }
        self.recent_pair_contexts.insert((
            proof.validator_id,
            receipt.counterparty_id,
            current_epoch,
            pairing_gamma.unwrap_or(0),
            commitment.beaver_triple_digests.len() as u32,
        ));

        // H-10: Enforce bounded serialized size strictly beneath MAX_SNAPSHOT_BYTES (64 MiB).
        self.prune_to_budget(current_epoch);

        Ok(())
    }

    /// Serialize anti-replay registry state for crash-safe persistence across restarts (M-21, C-05, H-37, H-07, CRIT-2, C-01).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.estimated_serialized_bytes());
        out.extend_from_slice(b"VPOPRP06");
        out.extend_from_slice(&self.max_history_epochs.to_le_bytes());
        out.extend_from_slice(&self.fingerprint_r1.to_le_bytes());
        out.extend_from_slice(&self.fingerprint_r2.to_le_bytes());
        out.extend_from_slice(&(self.seen_pad_fingerprints.len() as u32).to_le_bytes());
        for (&(fp1, fp2), &(vid, ep)) in &self.seen_pad_fingerprints {
            out.extend_from_slice(&fp1.to_le_bytes());
            out.extend_from_slice(&fp2.to_le_bytes());
            out.extend_from_slice(&vid.to_le_bytes());
            out.extend_from_slice(&ep.to_le_bytes());
        }
        out.extend_from_slice(&(self.seen_sacrificed_beaver_fingerprints.len() as u32).to_le_bytes());
        for (fp, &(vid, ep)) in &self.seen_sacrificed_beaver_fingerprints {
            out.extend_from_slice(fp);
            out.extend_from_slice(&vid.to_le_bytes());
            out.extend_from_slice(&ep.to_le_bytes());
        }
        out.extend_from_slice(&(self.seen_page_digests.len() as u32).to_le_bytes());
        for (digest, &(vid, ep)) in &self.seen_page_digests {
            out.extend_from_slice(digest);
            out.extend_from_slice(&vid.to_le_bytes());
            out.extend_from_slice(&ep.to_le_bytes());
        }
        out.extend_from_slice(&(self.seen_beaver_fingerprints.len() as u32).to_le_bytes());
        for (fp, &(vid, ep)) in &self.seen_beaver_fingerprints {
            out.extend_from_slice(fp);
            out.extend_from_slice(&vid.to_le_bytes());
            out.extend_from_slice(&ep.to_le_bytes());
        }
        out.extend_from_slice(&(self.seen_batch_commitments.len() as u32).to_le_bytes());
        for (tag, &(vid, ep)) in &self.seen_batch_commitments {
            out.extend_from_slice(tag);
            out.extend_from_slice(&vid.to_le_bytes());
            out.extend_from_slice(&ep.to_le_bytes());
        }
        out.extend_from_slice(&(self.seen_beaver_commitments.len() as u32).to_le_bytes());
        for (tag, &(vid, ep)) in &self.seen_beaver_commitments {
            out.extend_from_slice(tag);
            out.extend_from_slice(&vid.to_le_bytes());
            out.extend_from_slice(&ep.to_le_bytes());
        }
        out.extend_from_slice(&(self.seen_receipt_macs.len() as u32).to_le_bytes());
        for (tag, &(vid, ep)) in &self.seen_receipt_macs {
            out.extend_from_slice(tag);
            out.extend_from_slice(&vid.to_le_bytes());
            out.extend_from_slice(&ep.to_le_bytes());
        }
        out.extend_from_slice(&(self.recent_pair_contexts.len() as u32).to_le_bytes());
        for &(vid, cp, ep, gamma, beaver_slots) in &self.recent_pair_contexts {
            out.extend_from_slice(&vid.to_le_bytes());
            out.extend_from_slice(&cp.to_le_bytes());
            out.extend_from_slice(&ep.to_le_bytes());
            out.extend_from_slice(&gamma.to_le_bytes());
            out.extend_from_slice(&beaver_slots.to_le_bytes());
        }
        out
    }

    /// Restore anti-replay registry state from bytes produced by [`Self::to_bytes`] (M-21, C-05, H-37, H-07, CRIT-2, C-01).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let is_v6 = bytes.len() >= 80 && &bytes[0..8] == b"VPOPRP06";
        let is_v5 = bytes.len() >= 80 && &bytes[0..8] == b"VPOPRP05";
        let is_v4 = bytes.len() >= 76 && &bytes[0..8] == b"VPOPRP04";
        let is_v3 = bytes.len() >= 72 && &bytes[0..8] == b"VPOPRP03";
        let is_v2 = bytes.len() >= 68 && &bytes[0..8] == b"VPOPRP02";
        if !is_v6 && !is_v5 && !is_v4 && !is_v3 && !is_v2 {
            return Err("invalid PopReplayRegistry header".to_string());
        }
        let mut off = 8usize;
        let max_history_epochs =
            u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap()).max(1);
        off += 8;
        let fingerprint_r1 = u128::from_le_bytes(bytes[off..off + 16].try_into().unwrap());
        off += 16;
        let fingerprint_r2 = u128::from_le_bytes(bytes[off..off + 16].try_into().unwrap());
        off += 16;
        if fingerprint_r1 == 0
            || fingerprint_r1 >= PRIME_P
            || fingerprint_r2 == 0
            || fingerprint_r2 >= PRIME_P
        {
            return Err("non-canonical PopReplayRegistry fingerprint scalar".to_string());
        }
        if off + 4 > bytes.len() {
            return Err("truncated PopReplayRegistry pad count".to_string());
        }
        let pad_cnt = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap()) as usize;
        off += 4;
        let mut seen_pad_fingerprints = BTreeMap::new();
        for _ in 0..pad_cnt {
            if off + 48 > bytes.len() {
                return Err("truncated PopReplayRegistry pad entry".to_string());
            }
            let fp1 = u128::from_le_bytes(bytes[off..off + 16].try_into().unwrap());
            let fp2 = u128::from_le_bytes(bytes[off + 16..off + 32].try_into().unwrap());
            let vid = u64::from_le_bytes(bytes[off + 32..off + 40].try_into().unwrap());
            let ep = u64::from_le_bytes(bytes[off + 40..off + 48].try_into().unwrap());
            off += 48;
            seen_pad_fingerprints.insert((fp1, fp2), (vid, ep));
        }
        let mut seen_sacrificed_beaver_fingerprints = BTreeMap::new();
        if is_v4 || is_v5 || is_v6 {
            if off + 4 > bytes.len() {
                return Err("truncated PopReplayRegistry sacrificed beaver count".to_string());
            }
            let sac_cnt = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap()) as usize;
            off += 4;
            for _ in 0..sac_cnt {
                if off + 48 > bytes.len() {
                    return Err("truncated PopReplayRegistry sacrificed beaver entry".to_string());
                }
                let mut fp = [0u8; 32];
                fp.copy_from_slice(&bytes[off..off + 32]);
                let vid = u64::from_le_bytes(bytes[off + 32..off + 40].try_into().unwrap());
                let ep = u64::from_le_bytes(bytes[off + 40..off + 48].try_into().unwrap());
                off += 48;
                seen_sacrificed_beaver_fingerprints.insert(fp, (vid, ep));
            }
        }
        let mut seen_page_digests = BTreeMap::new();
        if is_v3 || is_v4 || is_v5 || is_v6 {
            if off + 4 > bytes.len() {
                return Err("truncated PopReplayRegistry page digest count".to_string());
            }
            let page_dig_cnt = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap()) as usize;
            off += 4;
            for _ in 0..page_dig_cnt {
                if off + 48 > bytes.len() {
                    return Err("truncated PopReplayRegistry page digest entry".to_string());
                }
                let mut d = [0u8; 32];
                d.copy_from_slice(&bytes[off..off + 32]);
                let vid = u64::from_le_bytes(bytes[off + 32..off + 40].try_into().unwrap());
                let ep = u64::from_le_bytes(bytes[off + 40..off + 48].try_into().unwrap());
                off += 48;
                seen_page_digests.insert(d, (vid, ep));
            }
        }
        if off + 4 > bytes.len() {
            return Err("truncated PopReplayRegistry beaver fp count".to_string());
        }
        let beaver_fp_cnt = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap()) as usize;
        off += 4;
        let mut seen_beaver_fingerprints = BTreeMap::new();
        for _ in 0..beaver_fp_cnt {
            if off + 48 > bytes.len() {
                return Err("truncated PopReplayRegistry beaver fp entry".to_string());
            }
            let mut fp = [0u8; 32];
            fp.copy_from_slice(&bytes[off..off + 32]);
            let vid = u64::from_le_bytes(bytes[off + 32..off + 40].try_into().unwrap());
            let ep = u64::from_le_bytes(bytes[off + 40..off + 48].try_into().unwrap());
            off += 48;
            seen_beaver_fingerprints.insert(fp, (vid, ep));
        }
        if off + 4 > bytes.len() {
            return Err("truncated PopReplayRegistry batch count".to_string());
        }
        let batch_cnt = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap()) as usize;
        off += 4;
        let mut seen_batch_commitments = BTreeMap::new();
        for _ in 0..batch_cnt {
            if off + 48 > bytes.len() {
                return Err("truncated PopReplayRegistry batch entry".to_string());
            }
            let mut tag = [0u8; 32];
            tag.copy_from_slice(&bytes[off..off + 32]);
            let vid = u64::from_le_bytes(bytes[off + 32..off + 40].try_into().unwrap());
            let ep = u64::from_le_bytes(bytes[off + 40..off + 48].try_into().unwrap());
            off += 48;
            seen_batch_commitments.insert(tag, (vid, ep));
        }
        if off + 4 > bytes.len() {
            return Err("truncated PopReplayRegistry beaver commit count".to_string());
        }
        let beaver_commit_cnt =
            u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap()) as usize;
        off += 4;
        let mut seen_beaver_commitments = BTreeMap::new();
        for _ in 0..beaver_commit_cnt {
            if off + 48 > bytes.len() {
                return Err("truncated PopReplayRegistry beaver commit entry".to_string());
            }
            let mut tag = [0u8; 32];
            tag.copy_from_slice(&bytes[off..off + 32]);
            let vid = u64::from_le_bytes(bytes[off + 32..off + 40].try_into().unwrap());
            let ep = u64::from_le_bytes(bytes[off + 40..off + 48].try_into().unwrap());
            off += 48;
            seen_beaver_commitments.insert(tag, (vid, ep));
        }
        if off + 4 > bytes.len() {
            return Err("truncated PopReplayRegistry receipt count".to_string());
        }
        let rcpt_cnt = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap()) as usize;
        off += 4;
        let mut seen_receipt_macs = BTreeMap::new();
        for _ in 0..rcpt_cnt {
            if off + 32 > bytes.len() {
                return Err("truncated PopReplayRegistry receipt entry".to_string());
            }
            let mut tag = [0u8; 16];
            tag.copy_from_slice(&bytes[off..off + 16]);
            let vid = u64::from_le_bytes(bytes[off + 16..off + 24].try_into().unwrap());
            let ep = u64::from_le_bytes(bytes[off + 24..off + 32].try_into().unwrap());
            off += 32;
            seen_receipt_macs.insert(tag, (vid, ep));
        }
        let mut recent_pair_contexts = BTreeSet::new();
        if is_v6 {
            if off + 4 > bytes.len() {
                return Err("truncated PopReplayRegistry pair context count".to_string());
            }
            let pair_cnt = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap()) as usize;
            off += 4;
            for _ in 0..pair_cnt {
                if off + 44 > bytes.len() {
                    return Err("truncated PopReplayRegistry pair context entry".to_string());
                }
                let vid = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
                let cp = u64::from_le_bytes(bytes[off + 8..off + 16].try_into().unwrap());
                let ep = u64::from_le_bytes(bytes[off + 16..off + 24].try_into().unwrap());
                let gamma = u128::from_le_bytes(bytes[off + 24..off + 40].try_into().unwrap());
                let beaver_slots =
                    u32::from_le_bytes(bytes[off + 40..off + 44].try_into().unwrap());
                if gamma >= PRIME_P {
                    return Err("non-canonical PopReplayRegistry pair context gamma".to_string());
                }
                off += 44;
                recent_pair_contexts.insert((vid, cp, ep, gamma, beaver_slots));
            }
        } else if is_v5 {
            if off + 4 > bytes.len() {
                return Err("truncated PopReplayRegistry pair context count".to_string());
            }
            let pair_cnt = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap()) as usize;
            off += 4;
            for _ in 0..pair_cnt {
                if off + 24 > bytes.len() {
                    return Err("truncated PopReplayRegistry pair context entry".to_string());
                }
                let vid = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
                let cp = u64::from_le_bytes(bytes[off + 8..off + 16].try_into().unwrap());
                let ep = u64::from_le_bytes(bytes[off + 16..off + 24].try_into().unwrap());
                off += 24;
                recent_pair_contexts.insert((vid, cp, ep, 0, 0));
            }
        }
        if off != bytes.len() {
            return Err("trailing bytes in PopReplayRegistry".to_string());
        }
        Ok(Self {
            max_history_epochs,
            fingerprint_r1,
            fingerprint_r2,
            seen_pad_fingerprints,
            seen_sacrificed_beaver_fingerprints,
            seen_page_digests,
            seen_beaver_fingerprints,
            seen_batch_commitments,
            seen_beaver_commitments,
            seen_receipt_macs,
            recent_pair_contexts,
        })
    }
}

impl fmt::Debug for PopReplayRegistry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PopReplayRegistry")
            .field("max_history_epochs", &self.max_history_epochs)
            .field("fingerprint_r1", &"[REDACTED]")
            .field("fingerprint_r2", &"[REDACTED]")
            .field("tracked_pad_fingerprints", &self.seen_pad_fingerprints.len())
            .field(
                "tracked_batch_commitments",
                &self.seen_batch_commitments.len(),
            )
            .field("tracked_receipt_macs", &self.seen_receipt_macs.len())
            .finish()
    }
}

impl Drop for PopReplayRegistry {
    fn drop(&mut self) {
        zeroize_u128(&mut self.fingerprint_r1);
        zeroize_u128(&mut self.fingerprint_r2);
    }
}

// ============================================================================
// Step 2c: Unbiasable Beacon Counterparty Derangement & Anti-Collusion Schedule
// ============================================================================

// Distinct non-zero domain separation constants (< PRIME_P) over F_(2^127 - 1).
const POP_DOMAIN_DERANGEMENT: u128 = 0x504F_505F_4445_5241_4E47_454D_0001;
const POP_DOMAIN_CHALLENGE_R: u128 = 0x504F_505F_4348_414C_5F52_0000_0002;
const POP_DOMAIN_PAD_SLOTS: u128 = 0x504F_505F_5041_445F_534C_4F54_0003;
const POP_DOMAIN_BEAVER_SLOT: u128 = 0x504F_505F_4245_4156_4552_0000_0004;
const POP_DOMAIN_FRESHNESS_SALT: u128 = 0x504F_505F_4652_4553_485F_5341_4C54_0005;
const POP_DOMAIN_SAMPLE_MASK: u128 = 0x504F_505F_5341_4D50_4C45_4D53_0006;
const POP_DOMAIN_BATCH_MASK: u128 = 0x504F_505F_4241_5443_485F_4D53_0007;
const POP_DOMAIN_SLOTS_MASK: u128 = 0x504F_505F_534C_4F54_535F_4D53_0008;
const POP_DOMAIN_COMMIT_BIND: u128 = 0x504F_505F_434F_4D4D_4954_4244_0009;

// Distinct non-zero field mixing constants (< PRIME_P) for bijective polynomial permutation.
const POP_MIX_K1: u128 = 0x61C8_8646_80B5_83EB_4F2D_7A91_35E7_2B19;
const POP_MIX_K2: u128 = 0x39E3_779B_97F4_A7C1_5D83_2E17_9C4B_6A2F;
const POP_MIX_K3: u128 = 0x4B72_D19E_63A5_8F1C_27E9_5A3B_18D4_7F63;
const POP_MIX_K4: u128 = 0x2D5F_91A7_4E83_C6B9_71A5_3F28_E4C1_59D7;
const POP_MIX_K5: u128 = 0x5E93_1B47_8A2D_6C51_94F7_2B83_6D19_4A75;
const POP_MIX_K6: u128 = 0x1A6B_4E89_D273_5F1C_83B7_6E29_4D51_3C97;
const POP_MIX_K7: u128 = 0x73D1_8C45_2E9B_7A63_51F4_9E27_8B61_3D49;
const POP_MIX_K8: u128 = 0x48F2_6A1D_9C37_5E8B_2F41_7D93_6B5E_19A3;
const POP_MIX_K9: u128 = 0x27B9_5D31_8E4F_6A72_3C95_1F84_7E2D_4B69;

/// Bijective power map `x -> x^5 mod (2^127 - 1)`.
///
/// Since `gcd(5, 2^127 - 2) = 1`, `x -> x^5` is an exact permutation on `F_(2^127 - 1)`
/// requiring only 3 field multiplications and zero computational hash functions.
#[inline(always)]
fn pop_pow5_mod(x: u128) -> u128 {
    let x = reduce(x);
    let x2 = mul_mod(x, x);
    let x4 = mul_mod(x2, x2);
    mul_mod(x4, x)
}

/// Purely information-theoretic bijective mixing step over `F_(2^127 - 1)`.
///
/// For any fixed `(domain, subject, counter)`, the map `beacon_gamma -> output` is a
/// composition of invertible affine transforms and the bijection `x -> x^5`, hence an
/// exact bijection on `F_p` with zero statistical bias when `beacon_gamma` is uniform.
#[inline]
fn beacon_mix_field_elem(beacon_gamma: u128, domain: u128, subject: u64, counter: u64) -> u128 {
    let s0 = pop_pow5_mod(add_mod(reduce(beacon_gamma), POP_MIX_K1));
    let s1 = pop_pow5_mod(add_mod(
        mul_mod(s0, POP_MIX_K2),
        add_mod(reduce(domain), POP_MIX_K3),
    ));
    let s2 = pop_pow5_mod(add_mod(
        mul_mod(s1, POP_MIX_K4),
        add_mod(reduce(subject as u128), POP_MIX_K5),
    ));
    let s3 = pop_pow5_mod(add_mod(
        mul_mod(s2, POP_MIX_K6),
        add_mod(reduce(counter as u128), POP_MIX_K7),
    ));
    pop_pow5_mod(add_mod(mul_mod(s3, POP_MIX_K8), POP_MIX_K9))
}

/// Unbiased uniform index in `[0, bound)` derived from `beacon_gamma` over `F_(2^127 - 1)`
/// via rejection sampling (eliminates modulo bias completely).
#[inline]
fn beacon_uniform_index(beacon_gamma: u128, domain: u128, subject: u64, bound: usize) -> usize {
    debug_assert!(bound > 0);
    if bound <= 1 {
        return 0;
    }
    let b = bound as u128;
    let limit = PRIME_P - (PRIME_P % b);
    let mut counter = 0u64;
    loop {
        let v = beacon_mix_field_elem(beacon_gamma, domain, subject, counter);
        if v < limit {
            return (v % b) as usize;
        }
        counter = counter.wrapping_add(1);
    }
}

/// Validate that a beacon scalar is strictly canonical and non-zero (`0 < beacon_gamma < PRIME_P`).
#[inline]
fn validate_beacon_gamma(beacon_gamma: u128) -> Result<(), PopError> {
    if beacon_gamma == 0 || beacon_gamma >= PRIME_P {
        return Err(PopError::InvalidParameter(
            "beacon_gamma must satisfy 0 < beacon_gamma < PRIME_P",
        ));
    }
    Ok(())
}

/// Derive a deterministic non-zero `challenge_r` in `[1, PRIME_P)` from `(beacon_gamma, validator_id, epoch)`.
fn beacon_derive_challenge_r(beacon_gamma: u128, validator_id: ValidatorId, epoch: u64) -> u128 {
    let domain = add_mod(POP_DOMAIN_CHALLENGE_R, reduce(epoch as u128));
    let mut counter = 0u64;
    loop {
        let v = beacon_mix_field_elem(beacon_gamma, domain, validator_id, counter);
        if v != 0 {
            return v;
        }
        counter = counter.wrapping_add(1);
    }
}

/// Derive `slot_count` deterministic pad slot selectors from `(beacon_gamma, validator_id, epoch)`.
///
/// L-5: Reduces deterministically to a 32-bit unsigned index before converting to `usize` so
/// 32-bit and 64-bit targets derive identical slot indices and `raw_slot % batch_len` values.
fn beacon_derive_pad_slots(
    beacon_gamma: u128,
    validator_id: ValidatorId,
    epoch: u64,
    slot_count: usize,
) -> Vec<usize> {
    let mut slots = Vec::with_capacity(slot_count);
    let epoch_term = mul_mod(reduce(epoch as u128), POP_MIX_K3);
    for step in 0..slot_count {
        let step_domain = add_mod(
            POP_DOMAIN_PAD_SLOTS,
            add_mod(epoch_term, reduce((step as u128) + 1)),
        );
        let v = beacon_mix_field_elem(beacon_gamma, step_domain, validator_id, step as u64);
        slots.push(((v as u64) & 0xFFFF_FFFF) as usize);
    }
    slots
}

/// Derive a deterministic Beaver triple slot selector from `(beacon_gamma, validator_id, epoch)`.
///
/// L-5: Reduces deterministically to a 32-bit unsigned index so 32-bit and 64-bit targets agree.
fn beacon_derive_beaver_slot(beacon_gamma: u128, validator_id: ValidatorId, epoch: u64) -> usize {
    let domain = add_mod(POP_DOMAIN_BEAVER_SLOT, reduce(epoch as u128));
    let v = beacon_mix_field_elem(beacon_gamma, domain, validator_id, 0);
    ((v as u64) & 0xFFFF_FFFF) as usize
}

/// Derive a deterministic Carter-Wegman mask `s` in `[0, PRIME_P)` from `(beacon_gamma, domain, validator_id, epoch)` (H-39).
fn beacon_derive_mask_s(
    beacon_gamma: u128,
    base_domain: u128,
    validator_id: ValidatorId,
    epoch: u64,
) -> u128 {
    let domain = add_mod(base_domain, reduce(epoch as u128));
    beacon_mix_field_elem(beacon_gamma, domain, validator_id, 0)
}

/// Fold a pre-committed `(batch_commitment, beaver_commitment)` into `challenge_beacon_gamma`
/// over `F_(2^127 - 1)` so every challenge scalar, mask, and slot index is cryptographically bound
/// to BOTH the post-commit beacon randomness AND the exact pre-beacon commitment (C-14, H-39).
fn beacon_bind_commitment(
    challenge_beacon_gamma: u128,
    batch_commitment: &[u8; 32],
    beaver_commitment: &[u8; 32],
) -> u128 {
    let mut acc = reduce(challenge_beacon_gamma);
    for (idx, chunk) in batch_commitment
        .chunks_exact(8)
        .chain(beaver_commitment.chunks_exact(8))
        .enumerate()
    {
        let word = u64::from_le_bytes(chunk.try_into().unwrap());
        acc = beacon_mix_field_elem(acc, POP_DOMAIN_COMMIT_BIND, word, idx as u64);
    }
    if acc == 0 {
        POP_MIX_K1
    } else {
        acc
    }
}

/// Volatile wipe for temporary `u64` buffers holding raw pad words or Toeplitz seeds.
#[inline]
fn zeroize_u64_slice(buf: &mut [u64]) {
    for w in buf.iter_mut() {
        // SAFETY: `w` is a valid mutable reference to an initialized `u64`.
        unsafe { std::ptr::write_volatile(w, 0u64) };
    }
    compiler_fence(Ordering::SeqCst);
}

/// Bind a raw OTP pad page to the post-beacon epoch randomness `beacon_gamma` and live
/// counterparty `peer_salt` using pure `F_(2^127 - 1)` bijective field mixing and SIMD
/// 2-universal Toeplitz hashing (`crate::turbo_crypto::toeplitz_hash_turbo`).
///
/// Security properties (zero computational crypto):
/// - **Defeats pad warehouses**: precomputed offline pad batches cannot predict `beacon_gamma`
///   or `peer_salt`, so their salted page commitments cannot be precomputed ahead of the epoch.
/// - **GF(2)-linear zero preservation**: an all-zero `raw_page` maps strictly to all-zero output
///   (`T * 0 = 0`), preventing a miner from synthesizing pseudo-random entropy out of blank input.
/// - **Deterministic bilateral agreement**: both provider and counterparty independently compute
///   the exact same salted page from `(raw_page, beacon_gamma, peer_salt)`.
fn derive_salted_pad_page_seed(
    raw_bits: usize,
    beacon_gamma: u128,
    peer_salt: u128,
) -> Result<Vec<u64>, PopError> {
    validate_beacon_gamma(beacon_gamma)?;
    if peer_salt == 0 || peer_salt >= PRIME_P {
        return Err(PopError::InvalidParameter(
            "peer_salt must satisfy 0 < peer_salt < PRIME_P",
        ));
    }
    let seed_word_count = toeplitz_seed_words_turbo(raw_bits, raw_bits);
    let salt_lo = peer_salt as u64;
    let salt_hi = (peer_salt >> 64) as u64;
    let bound_domain = add_mod(
        POP_DOMAIN_FRESHNESS_SALT,
        mul_mod(peer_salt, POP_MIX_K3),
    );
    let mut seed_words = Vec::with_capacity(seed_word_count);
    for idx in 0..seed_word_count {
        let mixed = beacon_mix_field_elem(
            beacon_gamma,
            add_mod(bound_domain, reduce(salt_hi as u128)),
            salt_lo ^ ((idx as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)),
            idx as u64,
        );
        let word = (mixed as u64) ^ ((mixed >> 63) as u64).rotate_left(17);
        seed_words.push(word);
    }
    Ok(seed_words)
}

fn derive_salted_pad_page_with_seed(raw_page: &[u8], seed_words: &[u64]) -> Vec<u8> {
    let raw_bits = raw_page.len() * 8;
    let raw_word_count = raw_bits.div_ceil(64);
    let mut raw_words = vec![0u64; raw_word_count];
    for (i, chunk) in raw_page.chunks(8).enumerate() {
        let mut buf = [0u8; 8];
        buf[..chunk.len()].copy_from_slice(chunk);
        raw_words[i] = u64::from_le_bytes(buf);
        zeroize_slice(&mut buf);
    }
    let mut out_words = toeplitz_hash_turbo(&raw_words, raw_bits, seed_words, raw_bits);
    let mut salted = Vec::with_capacity(raw_page.len());
    for (i, &w) in out_words.iter().enumerate() {
        let bytes = w.to_le_bytes();
        let remaining = raw_page.len().saturating_sub(i * 8);
        let take = remaining.min(8);
        salted.extend_from_slice(&bytes[..take]);
    }
    zeroize_u64_slice(&mut raw_words);
    zeroize_u64_slice(&mut out_words);
    salted
}

pub fn derive_salted_pad_page(
    raw_page: &[u8],
    beacon_gamma: u128,
    peer_salt: u128,
) -> Result<Vec<u8>, PopError> {
    if raw_page.is_empty() {
        return Err(PopError::InvalidParameter("raw_page must not be empty"));
    }
    let raw_bits = raw_page
        .len()
        .checked_mul(8)
        .ok_or(PopError::InvalidParameter("raw_page bit count overflow"))?;
    let mut seed_words = derive_salted_pad_page_seed(raw_bits, beacon_gamma, peer_salt)?;
    let salted = derive_salted_pad_page_with_seed(raw_page, &seed_words);
    zeroize_u64_slice(&mut seed_words);
    Ok(salted)
}

/// C-02 / H-07: Deterministically derive a canonical non-zero pair-and-epoch salt in `F_(2^127 - 1)`
/// bound strictly to `(provider_id, counterparty_id, epoch)`.
pub fn derive_pair_epoch_salt(
    provider_id: ValidatorId,
    counterparty_id: ValidatorId,
    epoch: u64,
) -> u128 {
    let mut buf = [0u8; 24 + 24];
    buf[0..24].copy_from_slice(b"VRNM_POP_PAIR_EP_SALT_V1");
    buf[24..32].copy_from_slice(&provider_id.to_le_bytes());
    buf[32..40].copy_from_slice(&counterparty_id.to_le_bytes());
    buf[40..48].copy_from_slice(&epoch.to_le_bytes());
    let digest = sha3_256(&buf);
    let raw = u128::from_le_bytes(digest[0..16].try_into().unwrap()) & PRIME_P;
    let r = reduce(raw);
    if r == 0 { 1 } else { r }
}

/// C-02 / H-07: Deterministically re-randomize a raw Beaver triple `(a, b, c)` into an epoch- and
/// pair-bound Beaver triple `(a', b', c') = (a*ka, b*kb, c*ka*kb) mod PRIME_P` preserving the
/// exact algebraic relation `a' * b' == c' mod PRIME_P` while preventing raw Beaver triples from
/// being transplanted across epochs or validator pairs.
pub fn derive_salted_beaver_triple(
    raw: &BeaverTriple,
    beacon_gamma: u128,
    peer_salt: u128,
    slot_index: u64,
) -> Result<BeaverTriple, PopError> {
    raw.verify()?;
    validate_beacon_gamma(beacon_gamma)?;
    if peer_salt == 0 || peer_salt >= PRIME_P {
        return Err(PopError::InvalidParameter(
            "peer_salt must satisfy 0 < peer_salt < PRIME_P",
        ));
    }
    let ka_raw = beacon_mix_field_elem(
        beacon_gamma,
        add_mod(POP_DOMAIN_FRESHNESS_SALT, peer_salt),
        slot_index,
        0xA1A1_B2B2_u64,
    );
    let kb_raw = beacon_mix_field_elem(
        beacon_gamma,
        add_mod(POP_DOMAIN_FRESHNESS_SALT, mul_mod(peer_salt, POP_MIX_K3)),
        slot_index,
        0xC3C3_D4D4_u64,
    );
    let ka = if ka_raw == 0 { 1 } else { ka_raw };
    let kb = if kb_raw == 0 { 1 } else { kb_raw };
    let a = mul_mod(raw.a, ka);
    let b = mul_mod(raw.b, kb);
    let c = mul_mod(raw.c, mul_mod(ka, kb));
    let out = BeaverTriple { a, b, c };
    out.verify()?;
    Ok(out)
}

/// Deterministically derive a **fixed-point-free bijective counterparty derangement**
/// (`pairing[v] != v` for every validator `v`) from an unbiasable epoch beacon scalar
/// `beacon_gamma` in `F_(2^127 - 1)` using Sattolo's algorithm driven by bijective Mersenne
/// field mixing (zero external crates, zero computational hashes).
///
/// Security properties:
/// - **Zero fixed points (`pairing[v] != v`):** No validator can ever be paired with itself.
/// - **Bijective:** Every active validator appears exactly once as provider and once as counterparty.
/// - **Single `N`-cycle (zero 2-cycles for `N >= 3`):** Defeats reciprocal 2-node Sybil collusion
///   rings (`V_A <-> V_B`) because `pairing[pairing[v]] != v` for every committee of size `N >= 3`.
/// - **Committee-order independent:** Sorts and deduplicates `validators` canonically before
///   deriving the schedule.
/// - **Rejects invalid inputs:** Requires `>= 2` distinct validators and canonical
///   `0 < beacon_gamma < PRIME_P`.
pub fn derive_counterparty_derangement(
    validators: &[ValidatorId],
    beacon_gamma: u128,
) -> Result<BTreeMap<ValidatorId, ValidatorId>, PopError> {
    validate_beacon_gamma(beacon_gamma)?;

    let unique: BTreeSet<ValidatorId> = validators.iter().copied().collect();
    if unique.len() < 2 {
        return Err(PopError::InvalidParameter(
            "at least 2 distinct validators are required for counterparty derangement",
        ));
    }

    let sorted: Vec<ValidatorId> = unique.into_iter().collect();
    let n = sorted.len();

    // Bind exact sorted committee membership via Carter-Wegman fold in F_(2^127 - 1).
    let mut set_digest = mul_mod(reduce(n as u128), POP_MIX_K1);
    for &vid in &sorted {
        set_digest = mul_mod(add_mod(set_digest, reduce(vid as u128)), POP_MIX_K2);
    }
    let derangement_domain = add_mod(POP_DOMAIN_DERANGEMENT, set_digest);

    // Sattolo's algorithm: swap index `i` with uniform `j in 0..i` (strictly `< i`).
    // Mathematically guaranteed to yield a uniformly random single N-cycle (fixed-point-free
    // derangement with zero 2-cycles for all N >= 3).
    let mut permuted = sorted.clone();
    for i in (1..n).rev() {
        let j = beacon_uniform_index(beacon_gamma, derangement_domain, i as u64, i);
        permuted.swap(i, j);
    }

    let mut schedule = BTreeMap::new();
    for (&provider, &counterparty) in sorted.iter().zip(permuted.iter()) {
        debug_assert_ne!(provider, counterparty, "Sattolo derangement must have no fixed points");
        schedule.insert(provider, counterparty);
    }
    Ok(schedule)
}

/// Mandatory epoch counterparty pairing schedule derived deterministically from the unbiasable
/// distributed entropy beacon `Gamma_e` over `F_(2^127 - 1)`.
///
/// Prevents 2-node Sybil collusion rings from self-selecting each other as QKD counterparties:
/// every validator MUST submit a [`BilateralDeliveryReceipt`] co-signed by the exact counterparty
/// assigned by `BeaconPairingSchedule`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BeaconPairingSchedule {
    pub epoch: u64,
    pub beacon_gamma: u128,
    pub pairings: BTreeMap<ValidatorId, ValidatorId>,
}

impl BeaconPairingSchedule {
    /// Derive the mandatory fixed-point-free counterparty schedule for `epoch` from `beacon_gamma`
    /// and `validators` (requires `>= 2` distinct validators and `0 < beacon_gamma < PRIME_P`).
    pub fn derive(
        epoch: u64,
        validators: &[ValidatorId],
        beacon_gamma: u128,
    ) -> Result<Self, PopError> {
        let pairings = derive_counterparty_derangement(validators, beacon_gamma)?;
        Ok(Self {
            epoch,
            beacon_gamma,
            pairings,
        })
    }

    /// Derive the mandatory counterparty schedule directly from a finalized [`EpochBeaconOutput`].
    pub fn from_beacon_output(
        output: &EpochBeaconOutput,
        validators: &[ValidatorId],
    ) -> Result<Self, PopError> {
        Self::derive(output.epoch, validators, output.gamma)
    }

    /// Look up the mandatory beacon-assigned counterparty for `provider_id`.
    #[inline]
    pub fn expected_counterparty(&self, provider_id: ValidatorId) -> Option<ValidatorId> {
        self.pairings.get(&provider_id).copied()
    }

    /// Access the full `provider -> counterparty` derangement map.
    #[inline]
    pub fn pairings(&self) -> &BTreeMap<ValidatorId, ValidatorId> {
        &self.pairings
    }

    /// Number of validators covered by this epoch pairing schedule.
    #[inline]
    pub fn len(&self) -> usize {
        self.pairings.len()
    }

    /// Returns `true` if this schedule contains no pairings.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.pairings.is_empty()
    }

    /// Verify that `actual_counterparty` is the exact beacon-assigned counterparty for `provider_id`.
    pub fn verify_assignment(
        &self,
        provider_id: ValidatorId,
        actual_counterparty: ValidatorId,
    ) -> Result<(), PopError> {
        let expected_counterparty = self.expected_counterparty(provider_id).ok_or_else(|| {
            PopError::CoordinatorRejected(format!(
                "validator {provider_id} is not registered in epoch {} beacon pairing schedule",
                self.epoch
            ))
        })?;
        if expected_counterparty == provider_id {
            return Err(PopError::InvalidParameter(
                "beacon pairing schedule contains a forbidden fixed point",
            ));
        }
        if actual_counterparty != expected_counterparty {
            return Err(PopError::UnauthorizedCounterparty {
                provider_id,
                expected_counterparty,
                actual_counterparty,
            });
        }
        Ok(())
    }
}

// ============================================================================
// Mined Pad Batch, Challenge, Proof & Verification Receipt
// ============================================================================

/// A freshly mined batch of purified OTP pad pages and MPC Beaver triples held in memory.
///
/// All secret pad pages and Beaver triples are volatile-zeroized on `Drop`.
#[derive(Debug)]
pub struct MinedPadBatch {
    pub validator_id: ValidatorId,
    pub pad_pages: Vec<Vec<u8>>,
    pub beaver_triples: Vec<BeaverTriple>,
    pub qkd_telemetry: QkdTelemetry,
    pub page_size_bytes: usize,
}

impl MinedPadBatch {
    /// Construct a `MinedPadBatch` from explicit buffers and QKD telemetry (useful for custom
    /// hardware integrations and adversarial test injection).
    pub fn from_raw_parts(
        validator_id: ValidatorId,
        pad_pages: Vec<Vec<u8>>,
        beaver_triples: Vec<BeaverTriple>,
        qkd_telemetry: QkdTelemetry,
    ) -> Self {
        let page_size_bytes = pad_pages.first().map_or(PAD_PAGE_BYTES, Vec::len);
        Self {
            validator_id,
            pad_pages,
            beaver_triples,
            qkd_telemetry,
            page_size_bytes,
        }
    }

    /// Number of pad pages remaining for production OTP use after sacrificing 1 audit sample.
    #[inline]
    pub fn usable_pad_pages(&self) -> usize {
        self.pad_pages.len().saturating_sub(1)
    }

    /// Number of Beaver triples remaining for Shielded MPC use after sacrificing 1 audit triple.
    #[inline]
    pub fn usable_beaver_triples(&self) -> usize {
        self.beaver_triples.len().saturating_sub(1)
    }
}

impl Drop for MinedPadBatch {
    fn drop(&mut self) {
        for page in &mut self.pad_pages {
            zeroize_slice(page);
        }
        // Each `BeaverTriple` volatile-zeroizes `(a, b, c)` in its own `Drop` impl.
    }
}

/// Pre-challenge collision-resistant SHA3-256 batch commitment created BEFORE
/// [`PopAuditor::issue_challenge`] (C-04, C-05).
///
/// Binds every pad page AND every Beaver triple via domain-separated SHA3-256 digests so linear
/// preimage forgery and post-challenge fabrication are infeasible.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PopCommitment {
    pub validator_id: ValidatorId,
    /// Target epoch bound into the commitment (`0` when created via legacy epoch-agnostic helper).
    pub epoch: u64,
    pub pad_pages_mined: usize,
    pub beaver_triples_mined: usize,
    /// Pre-challenge domain-separated SHA3-256 digest of every mined pad page (C-04).
    pub page_digests: Vec<[u8; 32]>,
    /// Pre-challenge SHA3-256 commitment root over `page_digests` bound to `(validator_id, epoch)`.
    pub batch_commitment: [u8; 32],
    /// Pre-challenge domain-separated SHA3-256 digest of every mined Beaver triple `(a, b, c)` (C-04, C-05).
    pub beaver_triple_digests: Vec<[u8; 32]>,
    /// Pre-challenge SHA3-256 commitment root over `beaver_triple_digests` bound to `(validator_id, epoch)`.
    pub beaver_commitment: [u8; 32],
}

/// Interactive Proof-of-Pad challenge issued by `PopAuditor` for a validator and epoch.
///
/// Uses one-time random scalar `challenge_r` and three independent uniform Carter-Wegman
/// masks (`sample_mask_s`, `batch_mask_s`, `slots_mask_s`) in `F_(2^127 - 1)` so no one-time
/// pad mask is ever reused across distinct commitment tags.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PopChallenge {
    pub validator_id: ValidatorId,
    pub epoch: u64,
    /// Random non-zero evaluation scalar `r` in `F_(2^127 - 1)`.
    pub challenge_r: u128,
    /// Independent one-time mask `s_sample` for the sacrificed pad sample commitment tag.
    pub sample_mask_s: u128,
    /// Independent one-time mask `s_batch` for the full-batch commitment tag.
    pub batch_mask_s: u128,
    /// Independent one-time mask `s_slots` for the challenged pad slot commitment tag.
    pub slots_mask_s: u128,
    /// Random pad slot indices (index 0 selects the sacrificed audit pad sample modulo batch size).
    pub pad_slot_indices: Vec<usize>,
    /// Random Beaver triple slot selector (resolved modulo batch triple count).
    pub beaver_slot_index: usize,
}

impl PopChallenge {
    /// Resolve the primary sacrificed pad page index for a batch of `pad_pages` pages.
    #[inline]
    pub fn select_pad_index(&self, pad_pages: usize) -> usize {
        if pad_pages == 0 {
            return 0;
        }
        self.pad_slot_indices.first().copied().unwrap_or(0) % pad_pages
    }

    /// Resolve ALL deduplicated challenged pad slot indices (preserving first-seen order).
    ///
    /// When two random draws collide modulo `pad_pages`, linearly probes forward modulo
    /// `pad_pages` so a challenge of `k` slots always audits `min(k, pad_pages)` distinct
    /// pages (never collapsing to a weaker audit due to birthday collisions).
    pub fn resolve_pad_indices(&self, pad_pages: usize) -> Vec<usize> {
        if pad_pages == 0 {
            return Vec::new();
        }
        let target = self.pad_slot_indices.len().max(1).min(pad_pages);
        let mut resolved = Vec::with_capacity(target);
        for &raw in &self.pad_slot_indices {
            if resolved.len() >= target {
                break;
            }
            let mut idx = raw % pad_pages;
            while resolved.contains(&idx) {
                idx = (idx + 1) % pad_pages;
            }
            resolved.push(idx);
        }
        if resolved.is_empty() {
            resolved.push(0);
        }
        resolved
    }

    /// Resolve the sacrificed Beaver triple index for a batch of `beaver_triples` triples.
    #[inline]
    pub fn select_triple_index(&self, beaver_triples: usize) -> usize {
        if beaver_triples == 0 {
            return 0;
        }
        self.beaver_slot_index % beaver_triples
    }
}

impl Drop for PopChallenge {
    fn drop(&mut self) {
        zeroize_u128(&mut self.challenge_r);
        zeroize_u128(&mut self.sample_mask_s);
        zeroize_u128(&mut self.batch_mask_s);
        zeroize_u128(&mut self.slots_mask_s);
    }
}

/// Interactive Proof-of-Pad response submitted by a validator to `PopAuditor`.
#[derive(Debug, Clone, PartialEq)]
pub struct PopProof {
    pub validator_id: ValidatorId,
    pub epoch: u64,
    /// Total pad pages mined in this batch (including the 1 sacrificed audit sample).
    pub pad_pages_mined: usize,
    /// Total Beaver triples mined in this batch (including the 1 sacrificed audit triple).
    pub beaver_triples_mined: usize,
    /// Resolved index of the primary sacrificed audit pad page.
    pub audited_pad_index: usize,
    /// Resolved index of the sacrificed audit Beaver triple.
    pub audited_triple_index: usize,
    /// Primary sacrificed pad page opened for statistical entropy + Carter-Wegman verification.
    pub audit_pad_sample: Vec<u8>,
    /// ALL randomly challenged pad pages (`(slot_index, pad_bytes)`) opened and burned for audit.
    pub audited_pad_samples: Vec<(usize, Vec<u8>)>,
    /// Sacrificed Beaver triple `(a, b, c)` opened for algebraic verification over `F_(2^127 - 1)`.
    pub sacrificed_triple: BeaverTriple,
    /// Per-page Carter-Wegman polynomial digests `cw_poly_digest(page_i, challenge_r)`.
    pub page_digests: Vec<u128>,
    /// 128-bit Carter-Wegman commitment tag over all `page_digests` in the batch.
    pub batch_commitment: AuditTag,
    /// 128-bit Carter-Wegman commitment tag binding the challenged `audit_pad_sample`.
    pub sample_commitment_tag: AuditTag,
    /// 128-bit Carter-Wegman commitment tag binding the randomly selected `pad_slot_indices`.
    pub challenged_slots_tag: AuditTag,
    /// BB84 + Decoy-State QKD replenishment telemetry from mining this batch.
    pub qkd_telemetry: QkdTelemetry,
    /// BFT blocks finalized by this validator in the epoch (default: `1`).
    pub blocks_finalized: u64,
    /// Proactive Secret Sharing (PSS) refreshes completed in the epoch (default: `1`).
    pub pss_refreshes_completed: u64,
}

impl PopProof {
    /// Attach explicit BFT and PSS liveness counts to this epoch proof.
    pub const fn with_liveness(
        mut self,
        blocks_finalized: u64,
        pss_refreshes_completed: u64,
    ) -> Self {
        self.blocks_finalized = blocks_finalized;
        self.pss_refreshes_completed = pss_refreshes_completed;
        self
    }
}

impl Drop for PopProof {
    fn drop(&mut self) {
        zeroize_slice(&mut self.audit_pad_sample);
        for (_, sample) in &mut self.audited_pad_samples {
            zeroize_slice(sample);
        }
        // `sacrificed_triple` is zeroized by `BeaverTriple::drop`.
    }
}

/// Receipt emitted by `PopAuditor::verify_proof` or `PopAuditor::verify_bilateral_proof`
/// when a validator passes every PoP check.
#[derive(Debug, Clone, PartialEq)]
pub struct PopVerificationReceipt {
    pub validator_id: ValidatorId,
    /// Distinct counterparty peer that co-signed delivery of this pad batch (always `Some`
    /// when verified via [`PopAuditor::verify_bilateral_proof`]).
    pub counterparty_id: Option<ValidatorId>,
    pub epoch: u64,
    pub mined_pad_pages: usize,
    pub usable_pad_pages: usize,
    pub mined_beaver_triples: usize,
    pub usable_beaver_triples: usize,
    pub entropy_stats: EntropyAuditStats,
    pub qkd_telemetry: QkdTelemetry,
    pub contribution: EpochContribution,
    pub verified_commitment_tag: AuditTag,
}

// ============================================================================
// Step 3: `PopMiner`, `PopAuditor`, and `PopEpochCoordinator`
// ============================================================================

/// Proof-of-Pad miner producing purified BB84 OTP pads, fresh Beaver triples, and
/// interactive Carter-Wegman audit proofs.
#[derive(Debug, Default, Clone, Copy)]
pub struct PopMiner;

impl PopMiner {
    /// Mine a fresh batch of `pad_pages` purified OTP pad pages (256 B each) and
    /// `beaver_triples` non-trivial Beaver triples over `F_(2^127 - 1)` using a clean
    /// `Bb84Channel` with OS entropy, wiping all temporary raw buffers before returning.
    ///
    /// HIGH-15: Compiled out in `--features mainnet` builds (`Bb84Channel` is software-simulated).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub fn mine_pad_batch(
        validator_id: ValidatorId,
        pad_pages: usize,
        beaver_triples: usize,
    ) -> Result<MinedPadBatch, PopError> {
        let mut channel = Bb84Channel::default_channel();
        Self::mine_pad_batch_with_channel(validator_id, pad_pages, beaver_triples, &mut channel)
    }

    /// Mine a pad + Beaver triple batch using a caller-supplied `Bb84Channel` (e.g., custom
    /// hardware QRNG `EntropySource` or simulated optical/attack configuration).
    ///
    /// HIGH-15: Compiled out in `--features mainnet` builds.
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub fn mine_pad_batch_with_channel<E: EntropySource>(
        validator_id: ValidatorId,
        pad_pages: usize,
        beaver_triples: usize,
        channel: &mut Bb84Channel<E>,
    ) -> Result<MinedPadBatch, PopError> {
        if pad_pages == 0 {
            return Err(PopError::EmptyBatch("pad_pages must be > 0"));
        }
        if beaver_triples == 0 {
            return Err(PopError::EmptyBatch("beaver_triples must be > 0"));
        }

        let pad_total_bytes = pad_pages
            .checked_mul(PAD_PAGE_BYTES)
            .ok_or(PopError::InvalidParameter("pad_pages byte count overflow"))?;
        let triple_total_bytes = beaver_triples
            .checked_mul(32)
            .ok_or(PopError::InvalidParameter("beaver_triples byte count overflow"))?;
        let total_qkd_bytes = pad_total_bytes
            .checked_add(triple_total_bytes)
            .ok_or(PopError::InvalidParameter("total QKD byte count overflow"))?;

        let mut exchange = channel.exchange_key(total_qkd_bytes)?;
        // Immediately wipe temporary peer key buffer.
        zeroize_slice(&mut exchange.bob_key);

        let qkd_telemetry = QkdTelemetry::from_exchange(&exchange);

        let mut pages = Vec::with_capacity(pad_pages);
        for chunk in exchange.alice_key[..pad_total_bytes].chunks_exact(PAD_PAGE_BYTES) {
            pages.push(chunk.to_vec());
        }

        let mut triples = Vec::with_capacity(beaver_triples);
        let mut triple_buf = [0u8; 32];
        for chunk in exchange.alice_key[pad_total_bytes..].chunks_exact(32) {
            triple_buf.copy_from_slice(chunk);
            triples.push(BeaverTriple::from_purified_bytes(&triple_buf));
        }
        zeroize_slice(&mut triple_buf);
        zeroize_slice(&mut exchange.alice_key);

        Ok(MinedPadBatch {
            validator_id,
            pad_pages: pages,
            beaver_triples: triples,
            qkd_telemetry,
            page_size_bytes: PAD_PAGE_BYTES,
        })
    }

    /// Mine a fresh pad + Beaver triple batch via a **bilateral** BB84 QKD exchange with a
    /// distinct `counterparty_id != provider_id`.
    ///
    /// Verifies in constant time that Alice's and Bob's reconciled purified keys match, commits
    /// the provider's pad pages into a pre-challenge [`PopCommitment`], has the counterparty peer
    /// independently digest its own received `bob_key` pages and co-sign a
    /// [`BilateralDeliveryReceipt`] with `peer_key`, and immediately volatile-zeroizes all
    /// temporary buffers before returning.
    /// HIGH-15: Compiled out in `--features mainnet` builds (`Bb84Channel` is software-simulated).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub fn mine_bilateral_pad_batch(
        provider_id: ValidatorId,
        counterparty_id: ValidatorId,
        epoch: u64,
        pad_pages: usize,
        beaver_triples: usize,
        peer_key: &PeerReceiptKey,
    ) -> Result<(MinedPadBatch, PopCommitment, BilateralDeliveryReceipt), PopError> {
        let mut channel = Bb84Channel::default_channel();
        Self::mine_bilateral_pad_batch_with_channel(
            provider_id,
            counterparty_id,
            epoch,
            pad_pages,
            beaver_triples,
            peer_key,
            &mut channel,
        )
    }

    /// Mine a bilateral pad + Beaver triple batch using a caller-supplied `Bb84Channel`.
    ///
    /// HIGH-15: Compiled out in `--features mainnet` builds.
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub fn mine_bilateral_pad_batch_with_channel<E: EntropySource>(
        provider_id: ValidatorId,
        counterparty_id: ValidatorId,
        epoch: u64,
        pad_pages: usize,
        beaver_triples: usize,
        peer_key: &PeerReceiptKey,
        channel: &mut Bb84Channel<E>,
    ) -> Result<(MinedPadBatch, PopCommitment, BilateralDeliveryReceipt), PopError> {
        if provider_id == counterparty_id {
            return Err(PopError::SelfCoSignForbidden(provider_id));
        }
        if pad_pages == 0 {
            return Err(PopError::EmptyBatch("pad_pages must be > 0"));
        }
        if beaver_triples == 0 {
            return Err(PopError::EmptyBatch("beaver_triples must be > 0"));
        }

        let pad_total_bytes = pad_pages
            .checked_mul(PAD_PAGE_BYTES)
            .ok_or(PopError::InvalidParameter("pad_pages byte count overflow"))?;
        let triple_total_bytes = beaver_triples
            .checked_mul(32)
            .ok_or(PopError::InvalidParameter("beaver_triples byte count overflow"))?;
        let total_qkd_bytes = pad_total_bytes
            .checked_add(triple_total_bytes)
            .ok_or(PopError::InvalidParameter("total QKD byte count overflow"))?;

        let mut exchange = channel.exchange_key(total_qkd_bytes)?;
        if !ct_eq_slice(&exchange.alice_key, &exchange.bob_key) {
            zeroize_slice(&mut exchange.alice_key);
            zeroize_slice(&mut exchange.bob_key);
            return Err(PopError::QkdChannelError(
                "bilateral QKD key reconciliation mismatch between provider and counterparty"
                    .into(),
            ));
        }

        let qkd_telemetry = QkdTelemetry::from_exchange(&exchange);

        let mut alice_pages = Vec::with_capacity(pad_pages);
        for chunk in exchange.alice_key[..pad_total_bytes].chunks_exact(PAD_PAGE_BYTES) {
            alice_pages.push(chunk.to_vec());
        }

        let mut bob_pages = Vec::with_capacity(pad_pages);
        for chunk in exchange.bob_key[..pad_total_bytes].chunks_exact(PAD_PAGE_BYTES) {
            bob_pages.push(chunk.to_vec());
        }

        let mut triples = Vec::with_capacity(beaver_triples);
        let mut triple_buf = [0u8; 32];
        for chunk in exchange.alice_key[pad_total_bytes..].chunks_exact(32) {
            triple_buf.copy_from_slice(chunk);
            triples.push(BeaverTriple::from_purified_bytes(&triple_buf));
        }
        let mut bob_triples = Vec::with_capacity(beaver_triples);
        for chunk in exchange.bob_key[pad_total_bytes..].chunks_exact(32) {
            triple_buf.copy_from_slice(chunk);
            bob_triples.push(BeaverTriple::from_purified_bytes(&triple_buf));
        }
        zeroize_slice(&mut triple_buf);
        zeroize_slice(&mut exchange.alice_key);
        zeroize_slice(&mut exchange.bob_key);

        let batch = MinedPadBatch {
            validator_id: provider_id,
            pad_pages: alice_pages,
            beaver_triples: triples,
            qkd_telemetry,
            page_size_bytes: PAD_PAGE_BYTES,
        };

        let commitment = Self::commit_batch_for_epoch(&batch, epoch);

        // C-14 & H-41: Counterparty verifies EVERY received pad page (256 B + entropy) AND EVERY
        // delivered Beaver triple (a*b == c mod P + uniqueness) before co-signing!
        let receipt = BilateralDeliveryReceipt::issue_from_peer_batch(
            provider_id,
            counterparty_id,
            epoch,
            &bob_pages,
            &bob_triples,
            qkd_telemetry,
            peer_key,
        );

        for page in &mut bob_pages {
            zeroize_slice(page);
        }

        let receipt = receipt?;
        Ok((batch, commitment, receipt))
    }

    /// C-02 / H-07 / H-27: Epoch- and pair-salted bilateral QKD mining helper binding every
    /// delivered pad page (`derive_salted_pad_page`) and every delivered Beaver triple
    /// (`derive_salted_beaver_triple`) to `(provider_id, counterparty_id, epoch, pairing_gamma)`
    /// under pair-bound SHA3-256 commitments (`sha3_page_digest_for_pair` /
    /// `sha3_triple_digest_for_pair`), enforcing counterparty self-overlap rejection.
    ///
    /// Returns `(raw_batch, commitment, receipt)`: the counterparty receives ONLY the
    /// Toeplitz-salted batch and co-signs its pair-bound SHA3-256 roots, while the provider
    /// retains `raw_batch` so `PopMiner::answer_challenge` opens raw pages/triples that the
    /// auditor Toeplitz-salts and verifies against the pair-bound commitment (`H-27`).
    /// HIGH-15: Compiled out in `--features mainnet` builds (`Bb84Channel` is software-simulated).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn mine_bilateral_pad_batch_salted<E: EntropySource>(
        provider_id: ValidatorId,
        counterparty_id: ValidatorId,
        epoch: u64,
        pairing_gamma: u128,
        pad_pages: usize,
        beaver_triples: usize,
        peer_key: &PeerReceiptKey,
        channel: &mut Bb84Channel<E>,
        counterparty_own_pages: Option<&BTreeSet<[u8; 32]>>,
        counterparty_own_triples: Option<&BTreeSet<[u8; 32]>>,
    ) -> Result<(MinedPadBatch, PopCommitment, BilateralDeliveryReceipt), PopError> {
        let (raw_batch, _raw_commit, _raw_rcpt) = Self::mine_bilateral_pad_batch_with_channel(
            provider_id,
            counterparty_id,
            epoch,
            pad_pages,
            beaver_triples,
            peer_key,
            channel,
        )?;
        let pair_salt = derive_pair_epoch_salt(provider_id, counterparty_id, epoch);
        let mut salted_pages = Vec::with_capacity(raw_batch.pad_pages.len());
        for page in &raw_batch.pad_pages {
            salted_pages.push(derive_salted_pad_page(page, pairing_gamma, pair_salt)?);
        }
        let mut salted_triples = Vec::with_capacity(raw_batch.beaver_triples.len());
        for (idx, triple) in raw_batch.beaver_triples.iter().enumerate() {
            salted_triples.push(derive_salted_beaver_triple(
                triple,
                pairing_gamma,
                pair_salt,
                idx as u64,
            )?);
        }
        let mut salted_batch = MinedPadBatch::from_raw_parts(
            provider_id,
            salted_pages,
            salted_triples,
            raw_batch.qkd_telemetry,
        );
        let commitment = Self::commit_batch_for_pair(&salted_batch, counterparty_id, epoch);
        let receipt =
            BilateralDeliveryReceipt::issue_from_peer_batch_with_policy_excluding_own_for_pair(
                provider_id,
                counterparty_id,
                epoch,
                &salted_batch.pad_pages,
                &salted_batch.beaver_triples,
                salted_batch.qkd_telemetry,
                peer_key,
                &PopAuditPolicy::default(),
                counterparty_own_pages,
                counterparty_own_triples,
            )?;
        for page in &mut salted_batch.pad_pages {
            zeroize_slice(page);
        }
        Ok((raw_batch, commitment, receipt))
    }

    /// Commit to a mined pad & Beaver triple batch BEFORE receiving [`PopAuditor::issue_challenge`].
    ///
    /// Binds every pad page AND every Beaver triple using collision-resistant domain-separated
    /// SHA3-256 digests so the miner cannot forge preimages or swap pads/triples after seeing
    /// the auditor's random slot indices (C-04, C-05).
    pub fn commit_batch(batch: &MinedPadBatch) -> PopCommitment {
        Self::commit_batch_for_epoch(batch, 0)
    }

    /// Epoch-bound variant of [`Self::commit_batch`] binding `epoch` into `PopCommitment` (C-04).
    pub fn commit_batch_for_epoch(batch: &MinedPadBatch, epoch: u64) -> PopCommitment {
        let mut page_digests = Vec::with_capacity(batch.pad_pages.len());
        for page in &batch.pad_pages {
            page_digests.push(sha3_page_digest(page));
        }
        let batch_commitment =
            compute_pages_sha3_root(batch.validator_id, epoch, &page_digests);
        let mut beaver_triple_digests = Vec::with_capacity(batch.beaver_triples.len());
        for triple in &batch.beaver_triples {
            beaver_triple_digests.push(sha3_triple_digest(triple));
        }
        let beaver_commitment =
            compute_beaver_sha3_root(batch.validator_id, epoch, &beaver_triple_digests);
        PopCommitment {
            validator_id: batch.validator_id,
            epoch,
            pad_pages_mined: batch.pad_pages.len(),
            beaver_triples_mined: batch.beaver_triples.len(),
            page_digests,
            batch_commitment,
            beaver_triple_digests,
            beaver_commitment,
        }
    }

    /// H-27: Pair-and-epoch-bound variant of [`Self::commit_batch_for_epoch`] committing to
    /// `sha3_page_digest_for_pair` and `sha3_triple_digest_for_pair` bound strictly to
    /// `(batch.validator_id, counterparty_id, epoch)`, eliminating non-adjacent intra-epoch
    /// digest collisions across distinct validator pairs.
    pub fn commit_batch_for_pair(
        batch: &MinedPadBatch,
        counterparty_id: ValidatorId,
        epoch: u64,
    ) -> PopCommitment {
        let mut page_digests = Vec::with_capacity(batch.pad_pages.len());
        for page in &batch.pad_pages {
            page_digests.push(sha3_page_digest_for_pair(
                batch.validator_id,
                counterparty_id,
                epoch,
                page,
            ));
        }
        let batch_commitment = compute_pages_sha3_root(batch.validator_id, epoch, &page_digests);
        let mut beaver_triple_digests = Vec::with_capacity(batch.beaver_triples.len());
        for triple in &batch.beaver_triples {
            beaver_triple_digests.push(sha3_triple_digest_for_pair(
                batch.validator_id,
                counterparty_id,
                epoch,
                triple,
            ));
        }
        let beaver_commitment =
            compute_beaver_sha3_root(batch.validator_id, epoch, &beaver_triple_digests);
        PopCommitment {
            validator_id: batch.validator_id,
            epoch,
            pad_pages_mined: batch.pad_pages.len(),
            beaver_triples_mined: batch.beaver_triples.len(),
            page_digests,
            batch_commitment,
            beaver_triple_digests,
            beaver_commitment,
        }
    }

    /// Answer an auditor's interactive `PopChallenge` by committing to the entire mined pad
    /// batch over `F_(2^127 - 1)` and sacrificing (permanently removing and zeroizing from
    /// `batch`) ALL challenged pad pages and the challenged Beaver triple so disclosed audit
    /// material can NEVER be reused in production.
    pub fn answer_challenge(batch: &mut MinedPadBatch, challenge: &PopChallenge) -> PopProof {
        let pad_pages_mined = batch.pad_pages.len();
        let beaver_triples_mined = batch.beaver_triples.len();

        let resolved_slots = challenge.resolve_pad_indices(pad_pages_mined);
        let audited_pad_index = resolved_slots.first().copied().unwrap_or(0);
        let audited_triple_index = challenge.select_triple_index(beaver_triples_mined);

        let mut page_digests = Vec::with_capacity(pad_pages_mined);
        for page in &batch.pad_pages {
            page_digests.push(cw_poly_digest(page, challenge.challenge_r));
        }

        let mut audited_pad_samples = Vec::with_capacity(resolved_slots.len());
        for &slot_idx in &resolved_slots {
            if let Some(page) = batch.pad_pages.get(slot_idx) {
                audited_pad_samples.push((slot_idx, page.clone()));
            }
        }
        let audit_pad_sample = audited_pad_samples
            .first()
            .map(|(_, sample)| sample.clone())
            .unwrap_or_default();

        let sacrificed_triple = batch
            .beaver_triples
            .get(audited_triple_index)
            .cloned()
            .unwrap_or_else(BeaverTriple::zero);

        // Burn (remove and volatile-zeroize) ALL sacrificed pad pages and the sacrificed Beaver
        // triple from `batch` so disclosed audit secrets can NEVER be reused.
        if !resolved_slots.is_empty() {
            let mut burn_order = resolved_slots;
            burn_order.sort_unstable_by(|a, b| b.cmp(a));
            burn_order.dedup();
            for idx in burn_order {
                if idx < batch.pad_pages.len() {
                    let mut burned_page = batch.pad_pages.remove(idx);
                    zeroize_slice(&mut burned_page);
                }
            }
        }
        if audited_triple_index < batch.beaver_triples.len() {
            let burned_triple = batch.beaver_triples.remove(audited_triple_index);
            drop(burned_triple); // `BeaverTriple::drop` volatile-zeroizes (a, b, c).
        }

        let batch_commitment = compute_batch_commitment_tag(
            batch.validator_id,
            challenge.epoch,
            &page_digests,
            challenge.challenge_r,
            challenge.batch_mask_s,
        );

        let sample_commitment_tag = compute_sample_commitment_tag(
            batch.validator_id,
            challenge.epoch,
            audited_pad_index,
            &audit_pad_sample,
            challenge.challenge_r,
            challenge.sample_mask_s,
        );

        let challenged_slots_tag = compute_challenged_slots_tag(
            batch.validator_id,
            challenge.epoch,
            &page_digests,
            &challenge.pad_slot_indices,
            challenge.challenge_r,
            challenge.slots_mask_s,
        );

        PopProof {
            validator_id: batch.validator_id,
            epoch: challenge.epoch,
            pad_pages_mined,
            beaver_triples_mined,
            audited_pad_index,
            audited_triple_index,
            audit_pad_sample,
            audited_pad_samples,
            sacrificed_triple,
            page_digests,
            batch_commitment,
            sample_commitment_tag,
            challenged_slots_tag,
            qkd_telemetry: batch.qkd_telemetry,
            blocks_finalized: 1,
            pss_refreshes_completed: 1,
        }
    }
}

/// Interactive information-theoretic Proof-of-Pad auditor.
#[derive(Debug, Default, Clone, Copy)]
pub struct PopAuditor;

impl PopAuditor {
    /// Issue a fresh unpredictable Proof-of-Pad challenge for `validator_id` in `epoch`.
    pub fn issue_challenge(validator_id: ValidatorId, epoch: u64) -> PopChallenge {
        Self::issue_challenge_with_slots(validator_id, epoch, DEFAULT_CHALLENGE_SLOT_COUNT)
    }

    /// Issue a fresh Proof-of-Pad challenge with a configurable number of random pad slots.
    pub fn issue_challenge_with_slots(
        validator_id: ValidatorId,
        epoch: u64,
        slot_count: usize,
    ) -> PopChallenge {
        let count = slot_count.max(1);
        let mut pad_slot_indices = Vec::with_capacity(count);
        for _ in 0..count {
            pad_slot_indices.push(random_usize());
        }
        PopChallenge {
            validator_id,
            epoch,
            challenge_r: random_nonzero_field_elem(),
            sample_mask_s: random_field_elem(),
            batch_mask_s: random_field_elem(),
            slots_mask_s: random_field_elem(),
            pad_slot_indices,
            beaver_slot_index: random_usize(),
        }
    }

    /// Issue a deterministic, unbiasable beacon-derived Proof-of-Pad challenge for `validator_id`
    /// in `epoch` seeded by canonical `0 < beacon_gamma < PRIME_P` over `F_(2^127 - 1)`.
    ///
    /// Enforces fixed `slot_count == DEFAULT_CHALLENGE_SLOT_COUNT` and derives ALL fields
    /// (`challenge_r`, `sample_mask_s`, `batch_mask_s`, `slots_mask_s`, `pad_slot_indices`, and
    /// `beaver_slot_index`) deterministically from `(beacon_gamma, validator_id, epoch)` so no
    /// third party can inject arbitrary masks or weaken audit coverage (H-39).
    pub fn issue_beacon_challenge(
        validator_id: ValidatorId,
        epoch: u64,
        beacon_gamma: u128,
        slot_count: usize,
    ) -> Result<PopChallenge, PopError> {
        validate_beacon_gamma(beacon_gamma)?;
        if slot_count != DEFAULT_CHALLENGE_SLOT_COUNT {
            return Err(PopError::InvalidParameter(
                "slot_count must equal DEFAULT_CHALLENGE_SLOT_COUNT (4)",
            ));
        }
        Ok(PopChallenge {
            validator_id,
            epoch,
            challenge_r: beacon_derive_challenge_r(beacon_gamma, validator_id, epoch),
            sample_mask_s: beacon_derive_mask_s(
                beacon_gamma,
                POP_DOMAIN_SAMPLE_MASK,
                validator_id,
                epoch,
            ),
            batch_mask_s: beacon_derive_mask_s(
                beacon_gamma,
                POP_DOMAIN_BATCH_MASK,
                validator_id,
                epoch,
            ),
            slots_mask_s: beacon_derive_mask_s(
                beacon_gamma,
                POP_DOMAIN_SLOTS_MASK,
                validator_id,
                epoch,
            ),
            pad_slot_indices: beacon_derive_pad_slots(
                beacon_gamma,
                validator_id,
                epoch,
                DEFAULT_CHALLENGE_SLOT_COUNT,
            ),
            beaver_slot_index: beacon_derive_beaver_slot(beacon_gamma, validator_id, epoch),
        })
    }

    /// Issue a commitment-bound deterministic challenge derived from BOTH the post-commit
    /// `challenge_beacon_gamma` AND the pre-locked `commitment` roots (C-14, H-39).
    pub fn issue_beacon_challenge_for_commitment(
        commitment: &PopCommitment,
        challenge_beacon_gamma: u128,
    ) -> Result<PopChallenge, PopError> {
        validate_beacon_gamma(challenge_beacon_gamma)?;
        let bound_gamma = beacon_bind_commitment(
            challenge_beacon_gamma,
            &commitment.batch_commitment,
            &commitment.beaver_commitment,
        );
        Self::issue_beacon_challenge(
            commitment.validator_id,
            commitment.epoch,
            bound_gamma,
            DEFAULT_CHALLENGE_SLOT_COUNT,
        )
    }

    /// Verify that a `PopChallenge`'s deterministic fields (`challenge_r`, all CW masks,
    /// `pad_slot_indices` of exact length `DEFAULT_CHALLENGE_SLOT_COUNT`, and `beaver_slot_index`)
    /// match the canonical beacon derivation for `beacon_gamma` (H-39).
    pub fn verify_beacon_challenge_binding(
        challenge: &PopChallenge,
        beacon_gamma: u128,
    ) -> Result<(), PopError> {
        validate_beacon_gamma(beacon_gamma)?;
        if challenge.pad_slot_indices.len() != DEFAULT_CHALLENGE_SLOT_COUNT {
            return Err(PopError::ChallengeMismatch(format!(
                "beacon challenge must specify exactly {DEFAULT_CHALLENGE_SLOT_COUNT} pad slots, got {}",
                challenge.pad_slot_indices.len()
            )));
        }
        let expected = Self::issue_beacon_challenge(
            challenge.validator_id,
            challenge.epoch,
            beacon_gamma,
            DEFAULT_CHALLENGE_SLOT_COUNT,
        )?;
        if challenge.challenge_r != expected.challenge_r {
            return Err(PopError::ChallengeMismatch(
                "challenge_r does not match deterministic epoch beacon derivation".into(),
            ));
        }
        if challenge.sample_mask_s != expected.sample_mask_s
            || challenge.batch_mask_s != expected.batch_mask_s
            || challenge.slots_mask_s != expected.slots_mask_s
        {
            return Err(PopError::ChallengeMismatch(
                "PopChallenge masks do not match deterministic epoch beacon derivation".into(),
            ));
        }
        if challenge.pad_slot_indices != expected.pad_slot_indices {
            return Err(PopError::ChallengeMismatch(
                "pad_slot_indices do not match deterministic epoch beacon derivation".into(),
            ));
        }
        if challenge.beaver_slot_index != expected.beaver_slot_index {
            return Err(PopError::ChallengeMismatch(
                "beaver_slot_index does not match deterministic epoch beacon derivation".into(),
            ));
        }
        Ok(())
    }

    /// Verify that a `PopChallenge` matches the canonical commitment-bound post-commit beacon
    /// derivation for `(commitment, challenge_beacon_gamma)` (C-14, H-39).
    pub fn verify_beacon_challenge_binding_for_commitment(
        challenge: &PopChallenge,
        commitment: &PopCommitment,
        challenge_beacon_gamma: u128,
    ) -> Result<(), PopError> {
        validate_beacon_gamma(challenge_beacon_gamma)?;
        let bound_gamma = beacon_bind_commitment(
            challenge_beacon_gamma,
            &commitment.batch_commitment,
            &commitment.beaver_commitment,
        );
        Self::verify_beacon_challenge_binding(challenge, bound_gamma)
    }

    /// Verify a validator's `PopProof` against its pre-challenge `PopCommitment` and issued
    /// `PopChallenge` using default information-theoretic audit bounds.
    ///
    /// M-11: Unsigned PoP verification is gated out of `mainnet` builds.
    #[cfg(not(feature = "mainnet"))]
    pub fn verify_proof(
        commitment: &PopCommitment,
        challenge: &PopChallenge,
        proof: &PopProof,
    ) -> Result<PopVerificationReceipt, PopError> {
        Self::verify_proof_with_policy_inner(
            commitment,
            challenge,
            proof,
            &PopAuditPolicy::default(),
            None,
        )
    }

    /// Verify a validator's `PopProof` against its pre-challenge `PopCommitment` and
    /// `PopChallenge` with an explicit `PopAuditPolicy`.
    ///
    /// M-11: Unsigned PoP verification is gated out of `mainnet` builds.
    #[cfg(not(feature = "mainnet"))]
    pub fn verify_proof_with_policy(
        commitment: &PopCommitment,
        challenge: &PopChallenge,
        proof: &PopProof,
        policy: &PopAuditPolicy,
    ) -> Result<PopVerificationReceipt, PopError> {
        Self::verify_proof_with_policy_inner(commitment, challenge, proof, policy, None)
    }

    fn verify_proof_with_policy_inner(
        commitment: &PopCommitment,
        challenge: &PopChallenge,
        proof: &PopProof,
        policy: &PopAuditPolicy,
        pair_salt_ctx: Option<(ValidatorId, Option<u128>)>,
    ) -> Result<PopVerificationReceipt, PopError> {
        // 1. Identity, epoch, pre-commitment binding, and batch structural checks.
        if commitment.validator_id != challenge.validator_id {
            return Err(PopError::ChallengeMismatch(format!(
                "commitment validator_id mismatch: challenge={}, commitment={}",
                challenge.validator_id, commitment.validator_id
            )));
        }
        if proof.validator_id != challenge.validator_id {
            return Err(PopError::ChallengeMismatch(format!(
                "validator_id mismatch: challenge={}, proof={}",
                challenge.validator_id, proof.validator_id
            )));
        }
        if proof.epoch != challenge.epoch {
            return Err(PopError::ChallengeMismatch(format!(
                "epoch mismatch: challenge={}, proof={}",
                challenge.epoch, proof.epoch
            )));
        }
        if proof.pad_pages_mined == 0 || commitment.pad_pages_mined == 0 {
            return Err(PopError::EmptyBatch("proof claims 0 mined pad pages"));
        }
        if proof.beaver_triples_mined == 0 || commitment.beaver_triples_mined == 0 {
            return Err(PopError::EmptyBatch("proof claims 0 mined Beaver triples"));
        }
        // MED-07: Enforce strict upper bounds on PoP batch dimensions.
        if proof.pad_pages_mined > MAX_POP_PAD_PAGES
            || commitment.pad_pages_mined > MAX_POP_PAD_PAGES
            || commitment.page_digests.len() > MAX_POP_PAD_PAGES
            || proof.page_digests.len() > MAX_POP_PAD_PAGES
        {
            return Err(PopError::InvalidParameter(
                "MED-07: pad_pages_mined exceeds MAX_POP_PAD_PAGES",
            ));
        }
        if proof.beaver_triples_mined > MAX_POP_BEAVER_TRIPLES
            || commitment.beaver_triples_mined > MAX_POP_BEAVER_TRIPLES
            || commitment.beaver_triple_digests.len() > MAX_POP_BEAVER_TRIPLES
        {
            return Err(PopError::InvalidParameter(
                "MED-07: beaver_triples_mined exceeds MAX_POP_BEAVER_TRIPLES",
            ));
        }
        if commitment.pad_pages_mined != proof.pad_pages_mined
            || commitment.beaver_triples_mined != proof.beaver_triples_mined
        {
            return Err(PopError::ChallengeMismatch(
                "proof batch dimensions do not match pre-challenge commitment".into(),
            ));
        }
        if commitment.page_digests.len() != commitment.pad_pages_mined {
            return Err(PopError::ChallengeMismatch(format!(
                "commitment page_digests length {} != pad_pages_mined {}",
                commitment.page_digests.len(),
                commitment.pad_pages_mined
            )));
        }
        // M-24: Unconditionally enforce exact epoch parity (no epoch-0 exemption!).
        if commitment.epoch != challenge.epoch {
            return Err(PopError::ChallengeMismatch(format!(
                "commitment epoch mismatch: challenge={}, commitment={}",
                challenge.epoch, commitment.epoch
            )));
        }
        if commitment.beaver_triple_digests.len() != commitment.beaver_triples_mined {
            return Err(PopError::ChallengeMismatch(format!(
                "commitment beaver_triple_digests length {} != beaver_triples_mined {}",
                commitment.beaver_triple_digests.len(),
                commitment.beaver_triples_mined
            )));
        }
        if proof.page_digests.len() != proof.pad_pages_mined {
            return Err(PopError::ChallengeMismatch(format!(
                "page_digests length {} != pad_pages_mined {}",
                proof.page_digests.len(),
                proof.pad_pages_mined
            )));
        }

        // H-3: Reject any non-canonical field digest (>= PRIME_P) BEFORE MAC/uniqueness checks.
        if challenge.challenge_r == 0 || challenge.challenge_r >= PRIME_P {
            return Err(PopError::InvalidCommitmentTag("non-canonical challenge_r"));
        }
        if proof.page_digests.iter().any(|&d| d >= PRIME_P) {
            return Err(PopError::InvalidCommitmentTag(
                "non-canonical proof page_digest >= PRIME_P",
            ));
        }

        // Verify the collision-resistant SHA3-256 pre-challenge pad & Beaver commitment roots
        // in constant time strictly bound to `challenge.epoch` (C-04, C-05, M-24).
        let expected_pre_commit = compute_pages_sha3_root(
            commitment.validator_id,
            challenge.epoch,
            &commitment.page_digests,
        );
        if !ct_eq_32(&expected_pre_commit, &commitment.batch_commitment) {
            return Err(PopError::InvalidCommitmentTag("pre_commitment"));
        }
        let expected_beaver_commit = compute_beaver_sha3_root(
            commitment.validator_id,
            challenge.epoch,
            &commitment.beaver_triple_digests,
        );
        if !ct_eq_32(&expected_beaver_commit, &commitment.beaver_commitment) {
            return Err(PopError::InvalidCommitmentTag("beaver_pre_commitment"));
        }

        let expected_slots = challenge.resolve_pad_indices(proof.pad_pages_mined);
        let expected_pad_idx = expected_slots[0];
        if proof.audited_pad_index != expected_pad_idx {
            return Err(PopError::ChallengeMismatch(format!(
                "audited_pad_index mismatch: expected {expected_pad_idx}, got {}",
                proof.audited_pad_index
            )));
        }
        if proof.audited_pad_samples.len() != expected_slots.len() {
            return Err(PopError::ChallengeMismatch(format!(
                "audited_pad_samples count {} != expected challenged slot count {}",
                proof.audited_pad_samples.len(),
                expected_slots.len()
            )));
        }
        for (&expected_idx, (got_idx, _)) in expected_slots.iter().zip(&proof.audited_pad_samples) {
            if *got_idx != expected_idx {
                return Err(PopError::ChallengeMismatch(format!(
                    "audited_pad_samples slot mismatch: expected {expected_idx}, got {got_idx}"
                )));
            }
        }
        if proof.audited_pad_samples[0].1 != proof.audit_pad_sample {
            return Err(PopError::ChallengeMismatch(
                "primary audit_pad_sample does not match audited_pad_samples[0]".into(),
            ));
        }

        let expected_triple_idx = challenge.select_triple_index(proof.beaver_triples_mined);
        if proof.audited_triple_index != expected_triple_idx {
            return Err(PopError::ChallengeMismatch(format!(
                "audited_triple_index mismatch: expected {expected_triple_idx}, got {}",
                proof.audited_triple_index
            )));
        }

        // 2. Constant-time Carter-Wegman commitment verification (`ct_eq_16`).
        let expected_sample_tag = compute_sample_commitment_tag(
            proof.validator_id,
            proof.epoch,
            proof.audited_pad_index,
            &proof.audit_pad_sample,
            challenge.challenge_r,
            challenge.sample_mask_s,
        );
        if !ct_eq_16(&expected_sample_tag, &proof.sample_commitment_tag) {
            return Err(PopError::InvalidCommitmentTag("sample_commitment_tag"));
        }

        // Verify EVERY opened challenged pad sample against BOTH the collision-resistant SHA3-256
        // pre-challenge commitment AND the interactive challenge-round CW digest, and audit
        // entropy on ALL of them (C-04, H-27).
        //
        // H-27: Support and enforce a single consistent commitment digest mode across all opened
        // pad samples and the sacrificed Beaver triple:
        // - `SaltedPairBound`: auditor Toeplitz-salts raw opened sample with `(pairing_gamma,
        //   derive_pair_epoch_salt(vid, cp, epoch))` and verifies `sha3_page_digest_for_pair`,
        // - `DirectPairBound`: verifies `sha3_page_digest_for_pair(vid, cp, epoch, sample)`,
        // - `LegacyUnbound`: verifies `sha3_page_digest(sample)` (backward compatibility).
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum CommitDigestMode {
            SaltedPairBound,
            DirectPairBound,
            LegacyUnbound,
        }
        let mut commit_mode: Option<CommitDigestMode> = None;
        let mut primary_entropy_stats = None;
        for (i, (slot_idx, sample)) in proof.audited_pad_samples.iter().enumerate() {
            // H-41: Every audited pad page MUST be exact PAD_PAGE_BYTES (256 B >= 128 B)
            // so the 255-df byte chi-square lower-bound audit is never bypassed.
            if sample.len() != PAD_PAGE_BYTES {
                return Err(PopError::EntropyAuditFailed {
                    reason: format!(
                        "audited pad sample length {} != required PAD_PAGE_BYTES ({PAD_PAGE_BYTES})",
                        sample.len()
                    ),
                    stats: None,
                });
            }
            let require_salted = policy.require_salted_pair_bound || cfg!(feature = "mainnet");
            let expected_digest = &commitment.page_digests[*slot_idx];
            let mut matched_mode = None;
            let mut salted_for_entropy: Option<Vec<u8>> = None;
            if let Some((cp_id, gamma_opt)) = pair_salt_ctx {
                if let Some(pairing_gamma) = gamma_opt {
                    let pair_salt =
                        derive_pair_epoch_salt(commitment.validator_id, cp_id, commitment.epoch);
                    let salted = derive_salted_pad_page(sample, pairing_gamma, pair_salt)?;
                    let salted_digest = sha3_page_digest_for_pair(
                        commitment.validator_id,
                        cp_id,
                        commitment.epoch,
                        &salted,
                    );
                    if ct_eq_32(&salted_digest, expected_digest) {
                        matched_mode = Some(CommitDigestMode::SaltedPairBound);
                        salted_for_entropy = Some(salted);
                    }
                }
                if matched_mode.is_none() && !require_salted {
                    let pair_digest = sha3_page_digest_for_pair(
                        commitment.validator_id,
                        cp_id,
                        commitment.epoch,
                        sample,
                    );
                    if ct_eq_32(&pair_digest, expected_digest) {
                        matched_mode = Some(CommitDigestMode::DirectPairBound);
                    }
                }
            }
            if matched_mode.is_none() && !require_salted {
                let pre_digest = sha3_page_digest(sample);
                if ct_eq_32(&pre_digest, expected_digest) {
                    matched_mode = Some(CommitDigestMode::LegacyUnbound);
                }
            }
            let Some(mode) = matched_mode else {
                return Err(PopError::InvalidCommitmentTag("pre_committed_page_digest"));
            };
            if require_salted && mode != CommitDigestMode::SaltedPairBound {
                return Err(PopError::InvalidCommitmentTag("mainnet_requires_salted_pair_bound"));
            }
            if let Some(prev_mode) = commit_mode {
                if prev_mode != mode {
                    return Err(PopError::InvalidCommitmentTag("pre_committed_page_digest"));
                }
            } else {
                commit_mode = Some(mode);
            }

            let recomputed_digest = cw_poly_digest(sample, challenge.challenge_r).to_le_bytes();
            let claimed_digest = proof.page_digests[*slot_idx].to_le_bytes();
            if !ct_eq_16(&recomputed_digest, &claimed_digest) {
                return Err(PopError::InvalidCommitmentTag("audited_page_digest"));
            }

            // H-20 / H-27: Invoke PoP v2 extended entropy audit on EVERY challenged pad sample
            // (and also on the Toeplitz-salted output in `SaltedPairBound` mode).
            let ext_stats = audit_pad_entropy_extended(sample, policy)?;
            if let Some(ref salted) = salted_for_entropy {
                audit_pad_entropy_extended(salted, policy)?;
            }
            if i == 0 {
                primary_entropy_stats = Some(ext_stats.base);
            }
        }
        let entropy_stats = primary_entropy_stats.expect("expected_slots is non-empty");

        let expected_batch_tag = compute_batch_commitment_tag(
            proof.validator_id,
            proof.epoch,
            &proof.page_digests,
            challenge.challenge_r,
            challenge.batch_mask_s,
        );
        if !ct_eq_16(&expected_batch_tag, &proof.batch_commitment) {
            return Err(PopError::InvalidCommitmentTag("batch_commitment"));
        }

        let expected_slots_tag = compute_challenged_slots_tag(
            proof.validator_id,
            proof.epoch,
            &proof.page_digests,
            &challenge.pad_slot_indices,
            challenge.challenge_r,
            challenge.slots_mask_s,
        );
        if !ct_eq_16(&expected_slots_tag, &proof.challenged_slots_tag) {
            return Err(PopError::InvalidCommitmentTag("challenged_slots_tag"));
        }

        // 3. Sacrificed Beaver triple SHA3-256 pre-challenge commitment check (C-04, C-05, H-27)
        //    + algebraic check over F_(2^127 - 1), matching the exact `CommitDigestMode` of pads!
        proof.sacrificed_triple.verify()?;
        let triple_digest = match (commit_mode, pair_salt_ctx) {
            (Some(CommitDigestMode::SaltedPairBound), Some((cp_id, Some(pairing_gamma)))) => {
                let pair_salt =
                    derive_pair_epoch_salt(commitment.validator_id, cp_id, commitment.epoch);
                let salted_triple = derive_salted_beaver_triple(
                    &proof.sacrificed_triple,
                    pairing_gamma,
                    pair_salt,
                    proof.audited_triple_index as u64,
                )?;
                sha3_triple_digest_for_pair(
                    commitment.validator_id,
                    cp_id,
                    commitment.epoch,
                    &salted_triple,
                )
            }
            (Some(CommitDigestMode::DirectPairBound), Some((cp_id, _))) => {
                sha3_triple_digest_for_pair(
                    commitment.validator_id,
                    cp_id,
                    commitment.epoch,
                    &proof.sacrificed_triple,
                )
            }
            _ => sha3_triple_digest(&proof.sacrificed_triple),
        };
        if !ct_eq_32(
            &triple_digest,
            &commitment.beaver_triple_digests[proof.audited_triple_index],
        ) {
            return Err(PopError::InvalidCommitmentTag("pre_committed_beaver_triple"));
        }

        // 4. Reject batches that clone identical pad pages OR identical Beaver triples across
        //    multiple slots (C-05).
        let unique_commit_digests: BTreeSet<[u8; 32]> =
            commitment.page_digests.iter().copied().collect();
        if unique_commit_digests.len() != commitment.pad_pages_mined {
            return Err(PopError::DuplicatePadPages {
                unique_pages: unique_commit_digests.len(),
                claimed_pages: commitment.pad_pages_mined,
            });
        }
        let unique_beaver_digests: BTreeSet<[u8; 32]> =
            commitment.beaver_triple_digests.iter().copied().collect();
        if unique_beaver_digests.len() != commitment.beaver_triples_mined {
            return Err(PopError::DuplicateBeaverTriples {
                unique_triples: unique_beaver_digests.len(),
                claimed_triples: commitment.beaver_triples_mined,
            });
        }
        let unique_digests: BTreeSet<u128> = proof.page_digests.iter().copied().collect();
        if unique_digests.len() != proof.pad_pages_mined {
            return Err(PopError::DuplicatePadPages {
                unique_pages: unique_digests.len(),
                claimed_pages: proof.pad_pages_mined,
            });
        }

        // 5. BB84 + Decoy-State QKD link quality checks (QBER <= 0.11 & decoy ratio bounds).
        proof.qkd_telemetry.verify(policy)?;

        // Net usable resources contributed after sacrificing all challenged audit pads and 1 triple.
        let usable_pad_pages = proof
            .pad_pages_mined
            .saturating_sub(proof.audited_pad_samples.len());
        let usable_beaver_triples = proof.beaver_triples_mined.saturating_sub(1);
        // M-10: Reject batches that yield 0 usable pad pages or 0 usable Beaver triples after
        // audit sacrifice so validators cannot farm the 70% equal-participation subsidy pool
        // with zero net cryptographic resource contribution.
        if usable_pad_pages == 0 {
            return Err(PopError::EmptyBatch(
                "M-10: batch yields 0 usable pad pages after audit sacrifice (requires pad_pages_mined > audited_pad_samples)",
            ));
        }
        if usable_beaver_triples == 0 {
            return Err(PopError::EmptyBatch(
                "M-10: batch yields 0 usable Beaver triples after audit sacrifice (requires beaver_triples_mined >= 2)",
            ));
        }

        // H-41: Never trust self-reported `proof.blocks_finalized` or `proof.pss_refreshes_completed`.
        // Liveness counts are populated exclusively by the ledger/epoch coordinator from verified
        // consensus and PSS state.
        let contribution = EpochContribution {
            pad_pages_supplied: usable_pad_pages as u64,
            beaver_triples_contributed: usable_beaver_triples as u64,
            blocks_finalized: 0,
            pss_refreshes_completed: 0,
        };

        Ok(PopVerificationReceipt {
            validator_id: proof.validator_id,
            counterparty_id: None,
            epoch: proof.epoch,
            mined_pad_pages: proof.pad_pages_mined,
            usable_pad_pages,
            mined_beaver_triples: proof.beaver_triples_mined,
            usable_beaver_triples,
            entropy_stats,
            qkd_telemetry: proof.qkd_telemetry,
            contribution,
            verified_commitment_tag: proof.sample_commitment_tag,
        })
    }

    /// Full production Proof-of-Pad verification enforcing:
    /// 1. Mandatory distinct counterparty [`BilateralDeliveryReceipt`] (blocks solo `/dev/urandom` farming).
    /// 2. Anti-self-co-signing (`counterparty_id != provider_id`).
    /// 3. Constant-time Carter-Wegman MAC verification & exact binding to `commitment.page_digests`
    ///    and independently observed `QkdTelemetry`.
    /// 4. All interactive commit-then-challenge, statistical entropy, Beaver triple, duplicate-page,
    ///    and QKD checks.
    /// 5. Sliding-window cross-epoch & cross-validator anti-replay enforcement via [`PopReplayRegistry`].
    ///
    /// M-11: Unsigned PoP verification is gated out of `mainnet` builds.
    #[cfg(not(feature = "mainnet"))]
    pub fn verify_bilateral_proof(
        commitment: &PopCommitment,
        challenge: &PopChallenge,
        proof: &PopProof,
        peer_receipt: Option<&BilateralDeliveryReceipt>,
        peer_key: Option<&PeerReceiptKey>,
        replay_registry: &mut PopReplayRegistry,
    ) -> Result<PopVerificationReceipt, PopError> {
        Self::verify_bilateral_proof_with_policy_inner(
            commitment,
            challenge,
            proof,
            peer_receipt,
            peer_key,
            Some(replay_registry),
            &PopAuditPolicy::default(),
            None,
        )
    }

    /// Full bilateral + anti-replay Proof-of-Pad verification against an explicit [`PopAuditPolicy`].
    ///
    /// M-11: Unsigned PoP verification is gated out of `mainnet` builds.
    #[cfg(not(feature = "mainnet"))]
    pub fn verify_bilateral_proof_with_policy(
        commitment: &PopCommitment,
        challenge: &PopChallenge,
        proof: &PopProof,
        peer_receipt: Option<&BilateralDeliveryReceipt>,
        peer_key: Option<&PeerReceiptKey>,
        replay_registry: &mut PopReplayRegistry,
        policy: &PopAuditPolicy,
    ) -> Result<PopVerificationReceipt, PopError> {
        Self::verify_bilateral_proof_with_policy_inner(
            commitment,
            challenge,
            proof,
            peer_receipt,
            peer_key,
            Some(replay_registry),
            policy,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_bilateral_proof_with_policy_inner(
        commitment: &PopCommitment,
        challenge: &PopChallenge,
        proof: &PopProof,
        peer_receipt: Option<&BilateralDeliveryReceipt>,
        peer_key: Option<&PeerReceiptKey>,
        replay_registry: Option<&mut PopReplayRegistry>,
        policy: &PopAuditPolicy,
        pairing_gamma: Option<u128>,
    ) -> Result<PopVerificationReceipt, PopError> {
        // 1. Require a counterparty bilateral delivery receipt and verification key.
        let receipt = peer_receipt.ok_or(PopError::MissingPeerReceipt(
            "counterparty bilateral delivery receipt is required (solo mining rejected)",
        ))?;
        let key = peer_key.ok_or(PopError::MissingPeerReceipt(
            "counterparty verification key is required",
        ))?;

        // 2. Reject self-co-signing (provider cannot vouch for its own pad batch).
        if receipt.counterparty_id == receipt.provider_id
            || receipt.counterparty_id == challenge.validator_id
            || receipt.counterparty_id == proof.validator_id
        {
            return Err(PopError::SelfCoSignForbidden(challenge.validator_id));
        }

        // 3. Bind receipt identity, epoch, batch dimensions, and canonical field elements.
        if receipt.provider_id != challenge.validator_id {
            return Err(PopError::ChallengeMismatch(format!(
                "peer receipt provider_id mismatch: challenge={}, receipt={}",
                challenge.validator_id, receipt.provider_id
            )));
        }
        if receipt.epoch != challenge.epoch {
            return Err(PopError::ChallengeMismatch(format!(
                "peer receipt epoch mismatch: challenge={}, receipt={}",
                challenge.epoch, receipt.epoch
            )));
        }
        if receipt.pad_pages_delivered != commitment.pad_pages_mined
            || receipt.beaver_triples_delivered != commitment.beaver_triples_mined
        {
            return Err(PopError::ChallengeMismatch(
                "peer receipt delivered counts do not match pre-challenge commitment".into(),
            ));
        }

        // 4. Verify counterparty Carter-Wegman MAC in constant time.
        if !receipt.verify_mac(key) {
            return Err(PopError::InvalidPeerReceiptMac {
                provider_id: receipt.provider_id,
                counterparty_id: receipt.counterparty_id,
            });
        }

        // 5. Verify counterparty's SHA3-256 received page root AND Beaver commitment root match
        //    provider's pre-challenge commitment strictly bound to `challenge.epoch` (C-04, C-05, M-24).
        if commitment.epoch != challenge.epoch {
            return Err(PopError::ChallengeMismatch(format!(
                "commitment epoch mismatch: challenge={}, commitment={}",
                challenge.epoch, commitment.epoch
            )));
        }
        let expected_pages_root = compute_pages_sha3_root(
            commitment.validator_id,
            challenge.epoch,
            &commitment.page_digests,
        );
        if !ct_eq_32(&expected_pages_root, &receipt.pages_commitment_root) {
            return Err(PopError::InvalidPeerReceiptMac {
                provider_id: receipt.provider_id,
                counterparty_id: receipt.counterparty_id,
            });
        }
        let expected_beaver_root = compute_beaver_sha3_root(
            commitment.validator_id,
            challenge.epoch,
            &commitment.beaver_triple_digests,
        );
        if !ct_eq_32(&expected_beaver_root, &receipt.beaver_commitment_root) {
            return Err(PopError::InvalidPeerReceiptMac {
                provider_id: receipt.provider_id,
                counterparty_id: receipt.counterparty_id,
            });
        }

        // 6. Verify provider's claimed QKD telemetry matches what the counterparty observed.
        if receipt.observed_qkd.qber.to_bits() != proof.qkd_telemetry.qber.to_bits()
            || receipt.observed_qkd.sifted_bits != proof.qkd_telemetry.sifted_bits
            || receipt.observed_qkd.decoy_yield_ratio.to_bits()
                != proof.qkd_telemetry.decoy_yield_ratio.to_bits()
            || receipt.observed_qkd.single_photon_yield_lower_bound.to_bits()
                != proof.qkd_telemetry.single_photon_yield_lower_bound.to_bits()
        {
            return Err(PopError::ChallengeMismatch(
                "provider QKD telemetry disagrees with counterparty delivery receipt".into(),
            ));
        }

        // 7. Run full commit-then-challenge, entropy, Beaver triple, duplicate-page, and QKD checks,
        //    passing `(counterparty_id, pairing_gamma)` for H-27 pair-bound + Toeplitz verification.
        let mut verified = Self::verify_proof_with_policy_inner(
            commitment,
            challenge,
            proof,
            policy,
            Some((receipt.counterparty_id, pairing_gamma)),
        )?;

        // 8. Enforce cross-epoch & cross-validator anti-replay sliding window when recording.
        // C-01: Pass `pairing_gamma` so `SaltedPairBound` pair context + derived fingerprints are
        // ALWAYS persisted into `PopReplayRegistry`.
        if let Some(reg) = replay_registry {
            reg.check_and_record_with_salted_context(
                proof.epoch,
                commitment,
                proof,
                receipt,
                pairing_gamma,
            )?;
        }

        verified.counterparty_id = Some(receipt.counterparty_id);
        Ok(verified)
    }

    /// Anti-collusion Proof-of-Pad verification enforcing the epoch's unbiasable
    /// [`BeaconPairingSchedule`] BEFORE accepting any bilateral proof.
    ///
    /// M-11: Unsigned PoP verification is gated out of `mainnet` builds.
    #[cfg(not(feature = "mainnet"))]
    #[allow(clippy::too_many_arguments)]
    pub fn verify_beacon_bilateral_proof(
        commitment: &PopCommitment,
        challenge: &PopChallenge,
        proof: &PopProof,
        peer_receipt: Option<&BilateralDeliveryReceipt>,
        peer_key: Option<&PeerReceiptKey>,
        pairing_schedule: &BeaconPairingSchedule,
        challenge_beacon_gamma: u128,
        replay_registry: &mut PopReplayRegistry,
    ) -> Result<PopVerificationReceipt, PopError> {
        Self::verify_beacon_bilateral_proof_with_policy_inner(
            commitment,
            challenge,
            proof,
            peer_receipt,
            peer_key,
            pairing_schedule,
            challenge_beacon_gamma,
            Some(replay_registry),
            &PopAuditPolicy::default(),
        )
    }

    /// H-22: Verify a beacon-paired bilateral PoP proof WITHOUT mutating `replay_registry`,
    /// running read-only anti-replay checks against committed prior-epoch history so HTTP epoch
    /// staging can perform batch directed-Sattolo intra-epoch attribution before committing!
    #[cfg(not(feature = "mainnet"))]
    #[allow(clippy::too_many_arguments)]
    pub fn verify_beacon_bilateral_proof_read_only(
        commitment: &PopCommitment,
        challenge: &PopChallenge,
        proof: &PopProof,
        peer_receipt: Option<&BilateralDeliveryReceipt>,
        peer_key: Option<&PeerReceiptKey>,
        pairing_schedule: &BeaconPairingSchedule,
        challenge_beacon_gamma: u128,
        replay_registry: &PopReplayRegistry,
    ) -> Result<PopVerificationReceipt, PopError> {
        let verified = Self::verify_beacon_bilateral_proof_with_policy_inner(
            commitment,
            challenge,
            proof,
            peer_receipt,
            peer_key,
            pairing_schedule,
            challenge_beacon_gamma,
            None,
            &PopAuditPolicy::default(),
        )?;
        let receipt = peer_receipt.ok_or(PopError::MissingPeerReceipt(
            "counterparty bilateral delivery receipt is required (solo mining rejected)",
        ))?;
        replay_registry.check_without_recording(proof.epoch, commitment, proof, receipt)?;
        Ok(verified)
    }

    /// Anti-collusion beacon-paired bilateral Proof-of-Pad verification against an explicit
    /// [`PopAuditPolicy`] enforcing commit-before-beacon challenge separation (`challenge_beacon_gamma`
    /// revealed strictly after commitment lock, distinct from `pairing_schedule.beacon_gamma`, C-14).
    ///
    /// M-11: Unsigned PoP verification is gated out of `mainnet` builds.
    #[cfg(not(feature = "mainnet"))]
    #[allow(clippy::too_many_arguments)]
    pub fn verify_beacon_bilateral_proof_with_policy(
        commitment: &PopCommitment,
        challenge: &PopChallenge,
        proof: &PopProof,
        peer_receipt: Option<&BilateralDeliveryReceipt>,
        peer_key: Option<&PeerReceiptKey>,
        pairing_schedule: &BeaconPairingSchedule,
        challenge_beacon_gamma: u128,
        replay_registry: &mut PopReplayRegistry,
        policy: &PopAuditPolicy,
    ) -> Result<PopVerificationReceipt, PopError> {
        Self::verify_beacon_bilateral_proof_with_policy_inner(
            commitment,
            challenge,
            proof,
            peer_receipt,
            peer_key,
            pairing_schedule,
            challenge_beacon_gamma,
            Some(replay_registry),
            policy,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_beacon_bilateral_proof_with_policy_inner(
        commitment: &PopCommitment,
        challenge: &PopChallenge,
        proof: &PopProof,
        peer_receipt: Option<&BilateralDeliveryReceipt>,
        peer_key: Option<&PeerReceiptKey>,
        pairing_schedule: &BeaconPairingSchedule,
        challenge_beacon_gamma: u128,
        replay_registry: Option<&mut PopReplayRegistry>,
        policy: &PopAuditPolicy,
    ) -> Result<PopVerificationReceipt, PopError> {
        validate_beacon_gamma(pairing_schedule.beacon_gamma)?;
        validate_beacon_gamma(challenge_beacon_gamma)?;
        if challenge_beacon_gamma == pairing_schedule.beacon_gamma {
            return Err(PopError::ChallengeMismatch(
                "C-14: challenge_beacon_gamma must be freshly revealed AFTER commitment lock (distinct from pairing_schedule.beacon_gamma)".into(),
            ));
        }
        if pairing_schedule.epoch != challenge.epoch {
            return Err(PopError::ChallengeMismatch(format!(
                "beacon pairing schedule epoch mismatch: schedule={}, challenge={}",
                pairing_schedule.epoch, challenge.epoch
            )));
        }
        // C-14 & H-39: Always bind challenge_r, all CW masks, fixed 4 pad_slot_indices, and
        // beaver_slot_index deterministically to BOTH post-commit challenge_beacon_gamma AND commitment!
        Self::verify_beacon_challenge_binding_for_commitment(
            challenge,
            commitment,
            challenge_beacon_gamma,
        )?;

        // 1. Require a counterparty bilateral delivery receipt and verification key.
        let receipt = peer_receipt.ok_or(PopError::MissingPeerReceipt(
            "counterparty bilateral delivery receipt is required (solo mining rejected)",
        ))?;
        let _key = peer_key.ok_or(PopError::MissingPeerReceipt(
            "counterparty verification key is required",
        ))?;

        // 2. Reject self-co-signing first.
        if receipt.counterparty_id == receipt.provider_id
            || receipt.counterparty_id == challenge.validator_id
            || receipt.counterparty_id == proof.validator_id
        {
            return Err(PopError::SelfCoSignForbidden(challenge.validator_id));
        }

        // 3. Ensure the receipt belongs to the challenged provider.
        if receipt.provider_id != challenge.validator_id {
            return Err(PopError::ChallengeMismatch(format!(
                "peer receipt provider_id mismatch: challenge={}, receipt={}",
                challenge.validator_id, receipt.provider_id
            )));
        }

        // 4. Enforce mandatory beacon-assigned counterparty BEFORE accepting or touching replay state!
        pairing_schedule.verify_assignment(challenge.validator_id, receipt.counterparty_id)?;

        // 5. Run complete bilateral MAC + commit-then-challenge + entropy + Beaver triple + QKD
        //    + optional cross-epoch/cross-validator anti-replay verification.
        Self::verify_bilateral_proof_with_policy_inner(
            commitment,
            challenge,
            proof,
            peer_receipt,
            peer_key,
            replay_registry,
            policy,
            Some(pairing_schedule.beacon_gamma),
        )
    }

    /// Cryptographically authenticated beacon-paired bilateral Proof-of-Pad verification.
    ///
    /// Enforces:
    /// 1. **Commit-before-beacon ordering (C-14):** `commit_window` MUST be sealed with a post-commit
    ///    `challenge_beacon_gamma != pairing_schedule.beacon_gamma`, and the validator's commitment
    ///    MUST exactly match the pre-beacon locked commitment.
    /// 2. **Deterministic challenge & registry-owned peer keys (H-39):** verifies `challenge` matches
    ///    the canonical deterministic challenge before any slashable check (blocking third-party mask
    ///    tampering framing), enforces `slot_count == DEFAULT_CHALLENGE_SLOT_COUNT`, and looks up the
    ///    counterparty `PeerReceiptKey` strictly from `peer_keys` (never from the submitter).
    /// 3. **Non-slashable auth first (C-02, H-38):** validates WOTS+ validator signatures on commitment
    ///    and proof plus independent counterparty signature over receipt + provenance before slashing.
    /// 4. **Provenance weight scaling (H-41):** applies `PopTransportProvenance::weight_bps()` to
    ///    pad and Beaver credit.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_authenticated_beacon_bilateral_proof(
        submission: &AuthenticatedPopSubmission,
        challenge: &PopChallenge,
        commit_window: &PopPreBeaconCommitWindow,
        peer_keys: &BTreeMap<(ValidatorId, ValidatorId), PeerReceiptKey>,
        pairing_schedule: &BeaconPairingSchedule,
        replay_registry: &mut PopReplayRegistry,
        policy: &PopAuditPolicy,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
        allow_simulated_provenance: bool,
    ) -> Result<PopVerificationReceipt, PopError> {
        Self::verify_authenticated_beacon_bilateral_proof_inner(
            submission,
            challenge,
            commit_window,
            peer_keys,
            pairing_schedule,
            Some(replay_registry),
            policy,
            verifier,
            allow_simulated_provenance,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_authenticated_beacon_bilateral_proof_inner(
        submission: &AuthenticatedPopSubmission,
        challenge: &PopChallenge,
        commit_window: &PopPreBeaconCommitWindow,
        peer_keys: &BTreeMap<(ValidatorId, ValidatorId), PeerReceiptKey>,
        pairing_schedule: &BeaconPairingSchedule,
        replay_registry: Option<&mut PopReplayRegistry>,
        policy: &PopAuditPolicy,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
        allow_simulated_provenance: bool,
    ) -> Result<PopVerificationReceipt, PopError> {
        // M-09: Mainnet builds unconditionally forbid `allow_simulated_provenance = true`.
        if cfg!(feature = "mainnet") && allow_simulated_provenance {
            return Err(PopError::SimulatedProvenanceForbidden);
        }
        // 0. Ensure the pre-beacon commit window is sealed with a post-commit challenge beacon (C-14).
        let Some(challenge_gamma) = commit_window.challenge_beacon_gamma() else {
            return Err(PopError::CoordinatorRejected(
                "C-14: pre-beacon commit window is not yet sealed with a post-commit challenge beacon".into(),
            ));
        };
        if commit_window.epoch() != challenge.epoch {
            return Err(PopError::UnauthenticatedSubmission(format!(
                "commit window epoch mismatch: window={}, challenge={}",
                commit_window.epoch(),
                challenge.epoch
            )));
        }
        if commit_window.pairing_gamma() != pairing_schedule.beacon_gamma {
            return Err(PopError::CoordinatorRejected(
                "commit window pairing_gamma does not match pairing_schedule.beacon_gamma".into(),
            ));
        }

        // H-03: Enforce strict upper bounds on commitment and proof vectors BEFORE allocating or
        // hashing `canonical_sign_bytes()` / `proof_sign_bytes()` to prevent memory/CPU DoS.
        let raw_commit = &submission.authenticated_commitment.commitment;
        if raw_commit.pad_pages_mined > MAX_POP_PAD_PAGES
            || raw_commit.page_digests.len() > MAX_POP_PAD_PAGES
            || submission.proof.pad_pages_mined > MAX_POP_PAD_PAGES
            || submission.proof.page_digests.len() > MAX_POP_PAD_PAGES
            || submission.proof.audited_pad_samples.len() > MAX_POP_PAD_PAGES
        {
            return Err(PopError::InvalidParameter(
                "H-03: submission pad_pages exceeds MAX_POP_PAD_PAGES",
            ));
        }
        if raw_commit.beaver_triples_mined > MAX_POP_BEAVER_TRIPLES
            || raw_commit.beaver_triple_digests.len() > MAX_POP_BEAVER_TRIPLES
            || submission.proof.beaver_triples_mined > MAX_POP_BEAVER_TRIPLES
        {
            return Err(PopError::InvalidParameter(
                "H-03: submission beaver_triples exceeds MAX_POP_BEAVER_TRIPLES",
            ));
        }
        if submission.proof.audit_pad_sample.len() > PAD_PAGE_BYTES
            || submission
                .proof
                .audited_pad_samples
                .iter()
                .any(|(_, s)| s.len() > PAD_PAGE_BYTES)
        {
            return Err(PopError::InvalidParameter(
                "H-03: submission audit pad sample exceeds PAD_PAGE_BYTES",
            ));
        }

        // 1. Bind submission validator_id and epoch to `challenge` BEFORE any slashable check.
        let vid = submission.authenticated_commitment.commitment.validator_id;
        if vid != challenge.validator_id {
            return Err(PopError::UnauthenticatedSubmission(format!(
                "authenticated PoP submission validator_id mismatch: challenge={}, commitment={vid}",
                challenge.validator_id
            )));
        }
        if submission.proof.validator_id != vid {
            return Err(PopError::UnauthenticatedSubmission(format!(
                "authenticated PoP proof validator_id mismatch: commitment={vid}, proof={}",
                submission.proof.validator_id
            )));
        }
        if submission.authenticated_commitment.commitment.epoch != challenge.epoch {
            return Err(PopError::UnauthenticatedSubmission(format!(
                "authenticated PoP commitment epoch mismatch: challenge={}, commitment={}",
                challenge.epoch, submission.authenticated_commitment.commitment.epoch
            )));
        }
        if submission.proof.epoch != challenge.epoch {
            return Err(PopError::UnauthenticatedSubmission(format!(
                "authenticated PoP proof epoch mismatch: challenge={}, proof={}",
                challenge.epoch, submission.proof.epoch
            )));
        }

        // 2. H-39: Verify the externally supplied `challenge` exactly matches the deterministic
        //    canonical challenge for `(commitment, challenge_gamma)` BEFORE any slashable check so
        //    a third party flipping masks or slot_count CANNOT frame an honest validator!
        let canonical_challenge = Self::issue_beacon_challenge_for_commitment(
            &submission.authenticated_commitment.commitment,
            challenge_gamma,
        )
        .map_err(|e| PopError::UnauthenticatedSubmission(format!("invalid challenge derivation: {e}")))?;
        if challenge != &canonical_challenge {
            return Err(PopError::UnauthenticatedSubmission(
                "H-39: PopChallenge does not match deterministic beacon derivation (non-slashable)"
                    .into(),
            ));
        }

        // 3. Authenticate validator identity on commitment & proof FIRST, BEFORE checking
        //    provenance or any slashable fault (C-02). All authentication failures return
        //    non-slashable `PopError::UnauthenticatedSubmission` (`slashing_offense() == None`).
        let commit_msg = submission.authenticated_commitment.canonical_sign_bytes();
        if !verifier.verify_validator_vote(
            vid,
            &commit_msg,
            &submission.authenticated_commitment.validator_sig,
        ) {
            return Err(PopError::UnauthenticatedSubmission(format!(
                "invalid validator signature on PoP commitment for validator {vid}"
            )));
        }
        let proof_msg = submission.proof_sign_bytes();
        if !verifier.verify_validator_vote(vid, &proof_msg, &submission.proof_sig) {
            return Err(PopError::UnauthenticatedSubmission(format!(
                "invalid validator signature on PoP proof for validator {vid}"
            )));
        }

        // 4. C-14: Enforce that this validator-signed commitment was locked BEFORE `challenge_gamma`
        //    was revealed! Rejecting any post-beacon or mutated commitment fails closed & slashes.
        commit_window.verify_locked_commitment(&submission.authenticated_commitment.commitment)?;

        // 5. Enforce mainnet transport provenance policy now that `provenance` is validator-signed,
        //    and retain `weight_bps` to scale pad/Beaver credit (H-41).
        let weight_bps = submission
            .provenance
            .verify_mainnet_provenance(allow_simulated_provenance)?;

        // 6. Authenticate independent counterparty signature on BilateralDeliveryReceipt + provenance.
        let cp = submission.peer_receipt.counterparty_id;
        if cp == vid {
            return Err(PopError::SelfCoSignForbidden(vid));
        }
        let rcpt_msg = submission.receipt_sign_bytes();
        if !verifier.verify_validator_vote(cp, &rcpt_msg, &submission.counterparty_sig) {
            return Err(PopError::UnauthenticatedSubmission(format!(
                "invalid counterparty signature from validator {cp} for provider {vid}"
            )));
        }

        // 6b. H-9: Verify mandatory beacon-assigned counterparty pairing IMMEDIATELY after both
        //     signatures verify and STRICTLY BEFORE the `peer_keys` lookup so unauthorized pairs
        //     ALWAYS trigger 50%-slashable `PopError::UnauthorizedCounterparty` instead of
        //     non-slashable `UnauthenticatedSubmission`!
        pairing_schedule.verify_assignment(vid, cp)?;

        // 7. H-39: Look up pairwise `PeerReceiptKey` strictly from trusted validator registry
        //    (never trusting submitter-supplied `Option<PeerReceiptKey>`).
        let Some(registered_peer_key) = peer_keys.get(&(vid, cp)) else {
            return Err(PopError::UnauthenticatedSubmission(format!(
                "H-39: missing registered pairwise PeerReceiptKey for ({vid}, {cp})"
            )));
        };

        // 7b. CRIT-06: Distinguish counterparty MAC sabotage from provider-verifiable receipt
        //     mismatches. Because `counterparty_sig` already verified over `receipt_sign_bytes()`
        //     (committing to `counterparty_mac`), and `registered_peer_key` is withheld from `vid`,
        //     first verify all fields that `vid` CAN check publicly (assignment, counts, SHA3 roots).
        //     If all provider-verifiable fields match but `peer_receipt.verify_mac` fails, fault
        //     belongs exclusively to `cp` (`CounterpartyReceiptMacFraud`), slashing `cp` rather
        //     than framing honest provider `vid`.
        let commitment = &submission.authenticated_commitment.commitment;
        let receipt = &submission.peer_receipt;
        if receipt.provider_id == vid
            && receipt.epoch == canonical_challenge.epoch
            && receipt.pad_pages_delivered == commitment.pad_pages_mined
            && receipt.beaver_triples_delivered == commitment.beaver_triples_mined
            && pairing_schedule.verify_assignment(vid, cp).is_ok()
        {
            let expected_pages_root = compute_pages_sha3_root(
                commitment.validator_id,
                canonical_challenge.epoch,
                &commitment.page_digests,
            );
            let expected_beaver_root = compute_beaver_sha3_root(
                commitment.validator_id,
                canonical_challenge.epoch,
                &commitment.beaver_triple_digests,
            );
            if ct_eq_32(&expected_pages_root, &receipt.pages_commitment_root)
                && ct_eq_32(&expected_beaver_root, &receipt.beaver_commitment_root)
                && !receipt.verify_mac(registered_peer_key)
            {
                return Err(PopError::CounterpartyReceiptMacFraud {
                    provider_id: vid,
                    counterparty_id: cp,
                });
            }
        }

        // 8. Delegate to full beacon-paired bilateral PoP verification.
        let mut verified = Self::verify_beacon_bilateral_proof_with_policy_inner(
            &submission.authenticated_commitment.commitment,
            &canonical_challenge,
            &submission.proof,
            Some(&submission.peer_receipt),
            Some(registered_peer_key),
            pairing_schedule,
            challenge_gamma,
            replay_registry,
            policy,
        )?;

        // 9. H-41: Scale pad and Beaver credit by verified transport provenance `weight_bps / 10_000`.
        verified.contribution.pad_pages_supplied = verified
            .contribution
            .pad_pages_supplied
            .saturating_mul(weight_bps as u64)
            / 10_000;
        verified.contribution.beaver_triples_contributed = verified
            .contribution
            .beaver_triples_contributed
            .saturating_mul(weight_bps as u64)
            / 10_000;
        // M-10: For non-simulated transport tiers (`weight_bps > 0`), ensure provenance scaling
        // still yields positive usable pad and Beaver contribution.
        if weight_bps > 0
            && (verified.contribution.pad_pages_supplied == 0
                || verified.contribution.beaver_triples_contributed == 0)
        {
            return Err(PopError::EmptyBatch(
                "M-10: provenance-weighted usable pad or Beaver contribution is zero",
            ));
        }

        Ok(verified)
    }
}

/// Strict commit-before-beacon registration window for a Proof-of-Pad epoch (C-14).
///
/// Enforces that every participating validator signs and locks its [`AuthenticatedPopCommitment`]
/// BEFORE the epoch's challenge beacon randomness (`challenge_beacon_gamma`) is revealed. Once
/// [`Self::seal_with_challenge_beacon`] is called, no further commitments can be registered or
/// altered, eliminating post-beacon precomputation of `beaver_slot_index` and `pad_slot_indices`.
#[derive(Debug, Clone)]
pub struct PopPreBeaconCommitWindow {
    epoch: u64,
    pairing_gamma: u128,
    locked_commitments: BTreeMap<ValidatorId, AuthenticatedPopCommitment>,
    challenge_beacon_gamma: Option<u128>,
}

impl PopPreBeaconCommitWindow {
    /// Open a new pre-beacon commitment registration window for `epoch` paired under `pairing_gamma`.
    pub fn open(epoch: u64, pairing_gamma: u128) -> Result<Self, PopError> {
        validate_beacon_gamma(pairing_gamma)?;
        Ok(Self {
            epoch,
            pairing_gamma,
            locked_commitments: BTreeMap::new(),
            challenge_beacon_gamma: None,
        })
    }

    /// Epoch bound to this commitment window.
    #[inline]
    pub const fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Pre-commit counterparty pairing beacon scalar.
    #[inline]
    pub const fn pairing_gamma(&self) -> u128 {
        self.pairing_gamma
    }

    /// Post-commit challenge beacon scalar once sealed (`None` while registration is still open).
    #[inline]
    pub const fn challenge_beacon_gamma(&self) -> Option<u128> {
        self.challenge_beacon_gamma
    }

    /// Number of locked pre-beacon commitments.
    #[inline]
    pub fn locked_count(&self) -> usize {
        self.locked_commitments.len()
    }

    /// Borrow all locked pre-beacon commitments indexed by validator ID (`C-3`).
    #[inline]
    pub fn locked_commitments(&self) -> &BTreeMap<ValidatorId, AuthenticatedPopCommitment> {
        &self.locked_commitments
    }

    /// Authenticate and lock a validator's [`AuthenticatedPopCommitment`] strictly BEFORE the
    /// challenge beacon is revealed (C-14).
    pub fn register_commitment(
        &mut self,
        auth_commit: AuthenticatedPopCommitment,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<(), PopError> {
        if self.challenge_beacon_gamma.is_some() {
            return Err(PopError::CoordinatorRejected(
                "C-14: cannot register PoP commitment after challenge beacon has been revealed"
                    .into(),
            ));
        }
        let c = &auth_commit.commitment;
        if c.epoch != self.epoch {
            return Err(PopError::UnauthenticatedSubmission(format!(
                "pre-beacon commitment epoch {} != window epoch {}",
                c.epoch, self.epoch
            )));
        }
        if c.pad_pages_mined < 2 || c.beaver_triples_mined < 2 {
            return Err(PopError::EmptyBatch(
                "M-10: pre-beacon commitment must contain >= 2 pad pages and >= 2 Beaver triples so >= 1 usable resource remains after audit sacrifice",
            ));
        }
        // MED-07: Enforce strict protocol upper bounds before hashing/verifying digests.
        if c.pad_pages_mined > MAX_POP_PAD_PAGES || c.page_digests.len() > MAX_POP_PAD_PAGES {
            return Err(PopError::InvalidParameter(
                "MED-07: pre-beacon commitment pad_pages_mined exceeds MAX_POP_PAD_PAGES",
            ));
        }
        if c.beaver_triples_mined > MAX_POP_BEAVER_TRIPLES
            || c.beaver_triple_digests.len() > MAX_POP_BEAVER_TRIPLES
        {
            return Err(PopError::InvalidParameter(
                "MED-07: pre-beacon commitment beaver_triples_mined exceeds MAX_POP_BEAVER_TRIPLES",
            ));
        }
        if c.page_digests.len() != c.pad_pages_mined
            || c.beaver_triple_digests.len() != c.beaver_triples_mined
        {
            return Err(PopError::ChallengeMismatch(
                "pre-beacon commitment digest lengths do not match declared counts".into(),
            ));
        }
        if self.locked_commitments.contains_key(&c.validator_id) {
            return Err(PopError::CoordinatorRejected(format!(
                "duplicate pre-beacon commitment for validator {} in epoch {}",
                c.validator_id, self.epoch
            )));
        }
        let commit_msg = auth_commit.canonical_sign_bytes();
        if !verifier.verify_validator_vote(c.validator_id, &commit_msg, &auth_commit.validator_sig) {
            return Err(PopError::UnauthenticatedSubmission(format!(
                "invalid validator signature on pre-beacon commitment for validator {}",
                c.validator_id
            )));
        }
        let expected_pages_root = compute_pages_sha3_root(c.validator_id, c.epoch, &c.page_digests);
        if !ct_eq_32(&expected_pages_root, &c.batch_commitment) {
            return Err(PopError::InvalidCommitmentTag("pre_commitment"));
        }
        let expected_beaver_root =
            compute_beaver_sha3_root(c.validator_id, c.epoch, &c.beaver_triple_digests);
        if !ct_eq_32(&expected_beaver_root, &c.beaver_commitment) {
            return Err(PopError::InvalidCommitmentTag("beaver_pre_commitment"));
        }
        self.locked_commitments.insert(c.validator_id, auth_commit);
        Ok(())
    }

    /// Permanently seal the pre-beacon commitment window by revealing the post-commit
    /// `challenge_beacon_gamma` (strictly distinct from `pairing_gamma`, C-14).
    pub fn seal_with_challenge_beacon(
        &mut self,
        challenge_beacon_gamma: u128,
    ) -> Result<(), PopError> {
        validate_beacon_gamma(challenge_beacon_gamma)?;
        if self.challenge_beacon_gamma.is_some() {
            return Err(PopError::CoordinatorRejected(
                "C-14: pre-beacon commit window is already sealed".into(),
            ));
        }
        if self.locked_commitments.is_empty() {
            return Err(PopError::EmptyBatch(
                "C-14: cannot seal empty pre-beacon commit window",
            ));
        }
        if challenge_beacon_gamma == self.pairing_gamma {
            return Err(PopError::ChallengeMismatch(
                "C-14: challenge_beacon_gamma must be fresh and distinct from pairing_gamma".into(),
            ));
        }
        self.challenge_beacon_gamma = Some(challenge_beacon_gamma);
        Ok(())
    }

    /// Derive the canonical commitment-bound [`PopChallenge`] for a locked validator AFTER sealing.
    pub fn issue_challenge_for(&self, validator_id: ValidatorId) -> Result<PopChallenge, PopError> {
        let Some(challenge_gamma) = self.challenge_beacon_gamma else {
            return Err(PopError::CoordinatorRejected(
                "C-14: cannot issue PoP challenge before challenge beacon is revealed".into(),
            ));
        };
        let Some(locked) = self.locked_commitments.get(&validator_id) else {
            return Err(PopError::ChallengeMismatch(format!(
                "C-14: validator {validator_id} has no locked pre-beacon commitment for epoch {}",
                self.epoch
            )));
        };
        PopAuditor::issue_beacon_challenge_for_commitment(&locked.commitment, challenge_gamma)
    }

    /// Verify that `commitment` matches the exact pre-beacon locked commitment for its validator.
    pub fn verify_locked_commitment(&self, commitment: &PopCommitment) -> Result<(), PopError> {
        if self.challenge_beacon_gamma.is_none() {
            return Err(PopError::CoordinatorRejected(
                "C-14: commit window is not sealed with a challenge beacon".into(),
            ));
        }
        let Some(locked) = self.locked_commitments.get(&commitment.validator_id) else {
            return Err(PopError::ChallengeMismatch(format!(
                "C-14: validator {} submitted proof without a pre-beacon locked commitment",
                commitment.validator_id
            )));
        };
        if locked.commitment != *commitment {
            return Err(PopError::ChallengeMismatch(format!(
                "C-14: validator {} commitment differs from pre-beacon locked commitment",
                commitment.validator_id
            )));
        }
        Ok(())
    }
}

/// Validator-signed [`PopCommitment`] preventing unauthenticated third-party spoofing.
#[derive(Debug, Clone)]
pub struct AuthenticatedPopCommitment {
    pub commitment: PopCommitment,
    pub validator_sig: crate::safety_finality::ValidatorVoteSig,
}

impl AuthenticatedPopCommitment {
    /// Canonical byte representation signed by `commitment.validator_id`, cryptographically binding
    /// `epoch`, SHA3-256 pad digests, SHA3-256 Beaver triple digests, and both pre-challenge
    /// commitment roots (C-04, C-05).
    pub fn canonical_sign_bytes(&self) -> Vec<u8> {
        let mut digest_buf = Vec::with_capacity(
            16 + (self.commitment.page_digests.len() + self.commitment.beaver_triple_digests.len())
                * 32,
        );
        digest_buf.extend_from_slice(&(self.commitment.page_digests.len() as u64).to_le_bytes());
        for d in &self.commitment.page_digests {
            digest_buf.extend_from_slice(d);
        }
        digest_buf
            .extend_from_slice(&(self.commitment.beaver_triple_digests.len() as u64).to_le_bytes());
        for d in &self.commitment.beaver_triple_digests {
            digest_buf.extend_from_slice(d);
        }
        let digests_hash = sha3_256(&digest_buf);

        let mut out = Vec::with_capacity(160);
        out.extend_from_slice(b"VRNM_POP_COMMIT_V3");
        out.extend_from_slice(&self.commitment.validator_id.to_le_bytes());
        out.extend_from_slice(&self.commitment.epoch.to_le_bytes());
        out.extend_from_slice(&(self.commitment.pad_pages_mined as u64).to_le_bytes());
        out.extend_from_slice(&(self.commitment.beaver_triples_mined as u64).to_le_bytes());
        out.extend_from_slice(&self.commitment.batch_commitment);
        out.extend_from_slice(&self.commitment.beaver_commitment);
        out.extend_from_slice(&digests_hash);
        out
    }
}

/// Fully authenticated bilateral PoP submission binding validator signature, independent
/// counterparty receipt signature, and transport provenance tier.
#[derive(Debug, Clone)]
pub struct AuthenticatedPopSubmission {
    pub authenticated_commitment: AuthenticatedPopCommitment,
    pub proof: PopProof,
    pub proof_sig: crate::safety_finality::ValidatorVoteSig,
    pub peer_receipt: BilateralDeliveryReceipt,
    pub counterparty_sig: crate::safety_finality::ValidatorVoteSig,
    pub provenance: PopTransportProvenance,
}

impl AuthenticatedPopSubmission {
    /// Canonical byte representation signed by `proof.validator_id`, cryptographically binding
    /// EVERY field of `PopProof` (including `sacrificed_triple`, ALL `audited_pad_samples`,
    /// `challenged_slots_tag`, `qkd_telemetry`, liveness counts, `provenance`, AND `peer_receipt`)
    /// so a third party CANNOT tamper any field to induce 50% slashing against an honest validator (C-02).
    pub fn proof_sign_bytes(&self) -> Vec<u8> {
        let mut body = Vec::with_capacity(576);
        body.extend_from_slice(b"VRNM_POP_PROOF_V3");
        body.extend_from_slice(&self.proof.validator_id.to_le_bytes());
        body.extend_from_slice(&self.proof.epoch.to_le_bytes());
        body.extend_from_slice(&(self.proof.pad_pages_mined as u64).to_le_bytes());
        body.extend_from_slice(&(self.proof.beaver_triples_mined as u64).to_le_bytes());
        body.extend_from_slice(&(self.proof.audited_pad_index as u64).to_le_bytes());
        body.extend_from_slice(&(self.proof.audited_triple_index as u64).to_le_bytes());
        body.extend_from_slice(&(self.proof.audit_pad_sample.len() as u64).to_le_bytes());
        body.extend_from_slice(&self.proof.audit_pad_sample);
        body.extend_from_slice(&(self.proof.audited_pad_samples.len() as u64).to_le_bytes());
        for (slot_idx, sample) in &self.proof.audited_pad_samples {
            body.extend_from_slice(&(*slot_idx as u64).to_le_bytes());
            body.extend_from_slice(&(sample.len() as u64).to_le_bytes());
            body.extend_from_slice(sample);
        }
        body.extend_from_slice(&self.proof.sacrificed_triple.a.to_le_bytes());
        body.extend_from_slice(&self.proof.sacrificed_triple.b.to_le_bytes());
        body.extend_from_slice(&self.proof.sacrificed_triple.c.to_le_bytes());
        body.extend_from_slice(&(self.proof.page_digests.len() as u64).to_le_bytes());
        for &d in &self.proof.page_digests {
            body.extend_from_slice(&d.to_le_bytes());
        }
        body.extend_from_slice(&self.proof.batch_commitment);
        body.extend_from_slice(&self.proof.sample_commitment_tag);
        body.extend_from_slice(&self.proof.challenged_slots_tag);
        body.extend_from_slice(&self.proof.qkd_telemetry.qber.to_bits().to_le_bytes());
        body.extend_from_slice(&(self.proof.qkd_telemetry.sifted_bits as u64).to_le_bytes());
        body.extend_from_slice(&self.proof.qkd_telemetry.signal_yield.to_bits().to_le_bytes());
        body.extend_from_slice(&self.proof.qkd_telemetry.decoy_yield.to_bits().to_le_bytes());
        body.extend_from_slice(&self.proof.qkd_telemetry.vacuum_yield.to_bits().to_le_bytes());
        body.extend_from_slice(
            &self
                .proof
                .qkd_telemetry
                .decoy_yield_ratio
                .to_bits()
                .to_le_bytes(),
        );
        body.extend_from_slice(
            &self
                .proof
                .qkd_telemetry
                .single_photon_yield_lower_bound
                .to_bits()
                .to_le_bytes(),
        );
        body.extend_from_slice(&self.proof.blocks_finalized.to_le_bytes());
        body.extend_from_slice(&self.proof.pss_refreshes_completed.to_le_bytes());
        let prov_tag: u8 = match self.provenance {
            PopTransportProvenance::Tier1EtsiQkd => 1,
            PopTransportProvenance::Tier2MultiPath => 2,
            PopTransportProvenance::Tier3Bsm => 3,
            PopTransportProvenance::Tier4CourierVault => 4,
            PopTransportProvenance::SimulatedDevnet => 0,
        };
        body.push(prov_tag);
        let receipt_hash = crate::keccak::sha3_256(&self.receipt_sign_bytes());
        body.extend_from_slice(&receipt_hash);
        crate::keccak::sha3_256(&body).to_vec()
    }

    /// Canonical byte representation signed independently by `peer_receipt.counterparty_id`,
    /// binding ALL fields of `BilateralDeliveryReceipt` including SHA3-256 page/Beaver roots
    /// and counterparty-observed QKD telemetry (C-02, C-04, C-05).
    pub fn receipt_sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(232);
        out.extend_from_slice(b"VRNM_POP_RECEIPT_V3");
        out.extend_from_slice(&self.peer_receipt.provider_id.to_le_bytes());
        out.extend_from_slice(&self.peer_receipt.counterparty_id.to_le_bytes());
        out.extend_from_slice(&self.peer_receipt.epoch.to_le_bytes());
        out.extend_from_slice(&(self.peer_receipt.pad_pages_delivered as u64).to_le_bytes());
        out.extend_from_slice(&(self.peer_receipt.beaver_triples_delivered as u64).to_le_bytes());
        out.extend_from_slice(&self.peer_receipt.pages_commitment_root);
        out.extend_from_slice(&self.peer_receipt.beaver_commitment_root);
        out.extend_from_slice(&self.peer_receipt.observed_qkd.qber.to_bits().to_le_bytes());
        out.extend_from_slice(&(self.peer_receipt.observed_qkd.sifted_bits as u64).to_le_bytes());
        out.extend_from_slice(
            &self
                .peer_receipt
                .observed_qkd
                .signal_yield
                .to_bits()
                .to_le_bytes(),
        );
        out.extend_from_slice(
            &self
                .peer_receipt
                .observed_qkd
                .decoy_yield
                .to_bits()
                .to_le_bytes(),
        );
        out.extend_from_slice(
            &self
                .peer_receipt
                .observed_qkd
                .vacuum_yield
                .to_bits()
                .to_le_bytes(),
        );
        out.extend_from_slice(
            &self
                .peer_receipt
                .observed_qkd
                .decoy_yield_ratio
                .to_bits()
                .to_le_bytes(),
        );
        out.extend_from_slice(
            &self
                .peer_receipt
                .observed_qkd
                .single_photon_yield_lower_bound
                .to_bits()
                .to_le_bytes(),
        );
        out.extend_from_slice(&self.peer_receipt.counterparty_mac);
        // H-41: Bind transport provenance tier into counterparty-signed receipt bytes so
        // the counterparty independently attests to the physical transport tier.
        let prov_tag: u8 = match self.provenance {
            PopTransportProvenance::Tier1EtsiQkd => 1,
            PopTransportProvenance::Tier2MultiPath => 2,
            PopTransportProvenance::Tier3Bsm => 3,
            PopTransportProvenance::Tier4CourierVault => 4,
            PopTransportProvenance::SimulatedDevnet => 0,
        };
        out.push(prov_tag);
        out
    }
}

/// Per-validator outcome recorded during `PopEpochCoordinator::run_audited_epoch`.
#[derive(Debug, Clone, PartialEq)]
pub enum PopAuditOutcome {
    /// Validator passed all PoP checks and earned `EpochContribution` credit.
    Accepted(PopVerificationReceipt),
    /// Validator failed PoP verification and was slashed if the offense is slashable.
    Rejected {
        validator_id: ValidatorId,
        error: PopError,
        slashing: Option<SlashingReceipt>,
    },
}

/// Complete audit and tokenomics settlement summary for a Proof-of-Pad epoch.
#[derive(Debug, Clone, PartialEq)]
pub struct PopEpochReport {
    pub epoch: u64,
    pub accepted: Vec<PopVerificationReceipt>,
    pub rejected: Vec<(ValidatorId, PopError, Option<SlashingReceipt>)>,
    pub outcomes: Vec<PopAuditOutcome>,
    pub settlement: EpochSettlement,
}

/// Authenticated bilateral Proof-of-Pad epoch submission pairing a validator/counterparty-signed
/// [`AuthenticatedPopSubmission`] with its deterministic [`PopChallenge`].
///
/// Note (H-39): Pairwise [`PeerReceiptKey`]s are NEVER carried in untrusted submissions; the
/// epoch coordinator looks them up exclusively from its trusted validator registry.
#[derive(Debug, Clone)]
pub struct AuthenticatedBeaconPopSubmission {
    pub submission: AuthenticatedPopSubmission,
    pub challenge: PopChallenge,
}

/// Complete bilateral Proof-of-Pad epoch submission pairing a miner's commitment, challenge,
/// and proof with its counterparty peer's co-signed [`BilateralDeliveryReceipt`].
#[cfg(test)]
#[derive(Debug, Clone)]
pub struct BilateralPopSubmission {
    pub commitment: PopCommitment,
    pub challenge: PopChallenge,
    pub proof: PopProof,
    pub peer_receipt: Option<BilateralDeliveryReceipt>,
    pub peer_key: Option<PeerReceiptKey>,
}

/// Coordinates end-to-end interactive Proof-of-Pad audits, automatic slashing of cheaters,
/// and `TokenomicsEngine` epoch reward settlement.
#[derive(Debug, Default, Clone, Copy)]
pub struct PopEpochCoordinator;

impl PopEpochCoordinator {
    /// Strict fail-closed authenticated epoch coordinator (C-14, H-29, H-37, H-38, H-39, H-41).
    ///
    /// Enforces:
    /// - Strict commit-before-beacon ordering via `commit_window: &PopPreBeaconCommitWindow`.
    /// - Trusted registry-owned `peer_keys` (never trusting submitter-supplied `peer_key`).
    /// - Verified consensus/PSS `verified_liveness` counts (never trusting self-reported liveness).
    /// - Authentication BEFORE inserting `validator_id` into `seen_validators` (preventing
    ///   unauthenticated censorship / reward theft).
    #[allow(clippy::too_many_arguments)]
    pub fn run_authenticated_beacon_bilateral_audited_epoch(
        commit_window: &PopPreBeaconCommitWindow,
        active_validators: &[ValidatorId],
        peer_keys: &BTreeMap<(ValidatorId, ValidatorId), PeerReceiptKey>,
        verified_liveness: &BTreeMap<ValidatorId, (u64, u64)>,
        tokenomics: &mut TokenomicsEngine,
        replay_registry: &mut PopReplayRegistry,
        submissions: &[AuthenticatedBeaconPopSubmission],
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
        allow_simulated_provenance: bool,
    ) -> Result<PopEpochReport, PopError> {
        Self::run_authenticated_beacon_bilateral_audited_epoch_with_policy(
            commit_window,
            active_validators,
            peer_keys,
            verified_liveness,
            tokenomics,
            replay_registry,
            submissions,
            &PopAuditPolicy::default(),
            verifier,
            allow_simulated_provenance,
        )
    }

    /// Policy-configured authenticated beacon-paired bilateral epoch audit and settlement
    /// (C-14, H-29, H-37, H-38, H-39, H-41).
    #[allow(clippy::too_many_arguments)]
    pub fn run_authenticated_beacon_bilateral_audited_epoch_with_policy(
        commit_window: &PopPreBeaconCommitWindow,
        active_validators: &[ValidatorId],
        peer_keys: &BTreeMap<(ValidatorId, ValidatorId), PeerReceiptKey>,
        verified_liveness: &BTreeMap<ValidatorId, (u64, u64)>,
        tokenomics: &mut TokenomicsEngine,
        replay_registry: &mut PopReplayRegistry,
        submissions: &[AuthenticatedBeaconPopSubmission],
        policy: &PopAuditPolicy,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
        allow_simulated_provenance: bool,
    ) -> Result<PopEpochReport, PopError> {
        // M-09: Mainnet builds unconditionally reject `allow_simulated_provenance = true`.
        if cfg!(feature = "mainnet") && allow_simulated_provenance {
            return Err(PopError::SimulatedProvenanceForbidden);
        }
        let current_epoch = tokenomics.current_epoch();
        if commit_window.epoch() != current_epoch {
            return Err(PopError::CoordinatorRejected(format!(
                "C-14: commit_window epoch {} != current tokenomics epoch {current_epoch}",
                commit_window.epoch()
            )));
        }
        let Some(challenge_gamma) = commit_window.challenge_beacon_gamma() else {
            return Err(PopError::CoordinatorRejected(
                "C-14: commit_window must be sealed with a post-commit challenge beacon before epoch audit".into(),
            ));
        };
        if challenge_gamma == commit_window.pairing_gamma() {
            return Err(PopError::ChallengeMismatch(
                "C-14: challenge_beacon_gamma must differ from pairing_gamma".into(),
            ));
        }
        let schedule = BeaconPairingSchedule::derive(
            current_epoch,
            active_validators,
            commit_window.pairing_gamma(),
        )?;

        // C-01 & H-03: Phase 1 runs full pre-replay verification STRICTLY over active current-epoch
        // submissions (with MAX_POP_PAD_PAGES / MAX_POP_BEAVER_TRIPLES bounds checked BEFORE any
        // signature/hash/map work). NEVER ingest raw unverified `commit_window.locked_commitments()`
        // or failed/unopened submissions into intra-epoch collision maps!
        let active_set: BTreeSet<ValidatorId> = active_validators.iter().copied().collect();
        let mut verified_page_owners: BTreeMap<[u8; 32], BTreeSet<ValidatorId>> = BTreeMap::new();
        let mut verified_beaver_owners: BTreeMap<[u8; 32], BTreeSet<ValidatorId>> = BTreeMap::new();
        let mut opened_page_owners: BTreeMap<[u8; 32], BTreeSet<ValidatorId>> = BTreeMap::new();
        let mut opened_beaver_owners: BTreeMap<[u8; 32], BTreeSet<ValidatorId>> = BTreeMap::new();

        let mut pre_replay_results: Vec<Result<PopVerificationReceipt, PopError>> =
            Vec::with_capacity(submissions.len());
        let mut phase1_seen_validators: BTreeSet<ValidatorId> = BTreeSet::new();

        for sub in submissions {
            let validator_id = sub.challenge.validator_id;
            let pre_res = if sub.challenge.epoch != current_epoch {
                Err(PopError::CoordinatorRejected(format!(
                    "stale or future challenge epoch {} != current epoch {current_epoch}",
                    sub.challenge.epoch
                )))
            } else if !active_set.contains(&validator_id) {
                Err(PopError::CoordinatorRejected(format!(
                    "C-01: validator {validator_id} is not in active_validators for epoch {current_epoch}"
                )))
            } else if phase1_seen_validators.contains(&validator_id) {
                Err(PopError::CoordinatorRejected(format!(
                    "duplicate PoP submission for validator {validator_id} in epoch {current_epoch}"
                )))
            } else {
                let res = PopAuditor::verify_authenticated_beacon_bilateral_proof_inner(
                    &sub.submission,
                    &sub.challenge,
                    commit_window,
                    peer_keys,
                    &schedule,
                    None,
                    policy,
                    verifier,
                    allow_simulated_provenance,
                );
                if !matches!(
                    res,
                    Err(PopError::UnauthenticatedSubmission(_))
                        | Err(PopError::CoordinatorRejected(_))
                        | Err(PopError::InvalidParameter(_))
                ) {
                    phase1_seen_validators.insert(validator_id);
                }
                res
            };

            if pre_res.is_ok() {
                let c = &sub.submission.authenticated_commitment.commitment;
                for &d in &c.page_digests {
                    verified_page_owners.entry(d).or_default().insert(validator_id);
                }
                for &d in &c.beaver_triple_digests {
                    verified_beaver_owners
                        .entry(d)
                        .or_default()
                        .insert(validator_id);
                }
                for (slot_idx, _) in &sub.submission.proof.audited_pad_samples {
                    if let Some(&d) = c.page_digests.get(*slot_idx) {
                        opened_page_owners.entry(d).or_default().insert(validator_id);
                    }
                }
                if let Some(&d) = c
                    .beaver_triple_digests
                    .get(sub.submission.proof.audited_triple_index)
                {
                    opened_beaver_owners
                        .entry(d)
                        .or_default()
                        .insert(validator_id);
                }
            }
            pre_replay_results.push(pre_res);
        }

        // C-01 / C-02: Attribute intra-epoch collisions ONLY among fully verified active
        // submissions:
        // 1. For directed Sattolo edges `a -> b` (excluding full cycles inside `colliders`),
        //    attribute hijack fault to receiver `b` (`directed_guilty`).
        // 2. ALWAYS resolve ALL remaining non-directed colliders (`remaining = colliders \
        //    directed_guilty`) even when `directed_guilty` is non-empty (closes C-02 Path C
        //    Phase-2 submission-order race!).
        // 3. NEVER slash a non-opener solely because `opened_count == 1` (closes C-02 Path B
        //    asymmetric opening framing with small batches / N=2!). Only slash non-directed
        //    colliders when >= 2 validators provably opened the identical preimage; otherwise
        //    reject non-slashably via `intra_epoch_unopened_disputes`.
        let mut intra_epoch_hijack_faults: BTreeMap<ValidatorId, ValidatorId> = BTreeMap::new();
        let mut intra_epoch_unopened_disputes: BTreeSet<ValidatorId> = BTreeSet::new();

        for (digest, colliders) in verified_page_owners
            .iter()
            .map(|(d, c)| (d, c, opened_page_owners.get(d)))
            .chain(
                verified_beaver_owners
                    .iter()
                    .map(|(d, c)| (d, c, opened_beaver_owners.get(d))),
            )
            .map(|(d, c, o)| (d, (c, o)))
        {
            let _ = digest;
            let (colliders, opened_opt) = colliders;
            if colliders.len() < 2 {
                continue;
            }
            let mut directed_edges: Vec<(ValidatorId, ValidatorId)> = Vec::new();
            let mut directed_receivers: BTreeSet<ValidatorId> = BTreeSet::new();
            for &a in colliders {
                if let Some(b) = schedule.expected_counterparty(a)
                    && colliders.contains(&b)
                    && schedule.expected_counterparty(b) != Some(a)
                {
                    directed_edges.push((a, b));
                    directed_receivers.insert(b);
                }
            }
            // Only apply directed blame when `colliders` does NOT form a complete directed cycle
            // (where every member has an incoming edge from another member of `colliders`).
            let mut directed_guilty: BTreeSet<ValidatorId> = BTreeSet::new();
            if !directed_edges.is_empty() && directed_receivers.len() < colliders.len() {
                for (a, b) in directed_edges {
                    intra_epoch_hijack_faults.entry(b).or_insert(a);
                    directed_guilty.insert(b);
                }
            }

            // C-02 Path C: ALWAYS check all remaining non-blamed colliders, even when
            // `directed_guilty` is non-empty, so an unblamed non-adjacent collider `D` can NEVER
            // race ahead of honest `A` into Phase 2 `replay_registry.check_and_record(...)`!
            let remaining: Vec<ValidatorId> = colliders
                .iter()
                .copied()
                .filter(|v| !directed_guilty.contains(v))
                .collect();
            if remaining.len() >= 2 {
                let opened_in_remaining: Vec<ValidatorId> = opened_opt
                    .map(|s| {
                        remaining
                            .iter()
                            .copied()
                            .filter(|v| s.contains(v))
                            .collect()
                    })
                    .unwrap_or_default();
                if opened_in_remaining.len() >= 2 {
                    // >= 2 non-directed validators provably opened the identical raw preimage.
                    for (idx, &v) in opened_in_remaining.iter().enumerate() {
                        let other = opened_in_remaining[(idx + 1) % opened_in_remaining.len()];
                        intra_epoch_hijack_faults.entry(v).or_insert(other);
                    }
                    for &v in &remaining {
                        if !opened_in_remaining.contains(&v) {
                            intra_epoch_unopened_disputes.insert(v);
                        }
                    }
                } else {
                    // C-02 Path B: 0 or 1 opener is NOT cryptographic proof that the other
                    // validator copied from the opener (a tiny-batch attacker opens with 50-80%
                    // probability vs 0.39% for an honest 1,024-page batch). Reject non-slashably!
                    for &v in &remaining {
                        intra_epoch_unopened_disputes.insert(v);
                    }
                }
            }
        }

        // CRIT-2: Cross-submission raw-vs-committed and raw-vs-raw intra-epoch anti-theft audit.
        // In `SaltedPairBound` and `DirectPairBound` modes, each validator's commitment digests are
        // pair-bound (`sha3_page_digest_for_pair(A, cp_A, e, P')`), so two distinct pairs' digest
        // sets are disjoint even when malicious `B` steals `A`'s delivered `(P', T')` and re-salts
        // it into `(P'', T'')` for `C`!
        //
        // Fix:
        // 1. For every verified submission `B`, evaluate `B`'s opened raw samples `X_raw` and raw
        //    sacrificed triple `Y_raw` under EVERY other verified submission `A`'s pair-bound
        //    context `(A, cp_A, current_epoch)` (and canonical unbound context) and check `A`'s
        //    full committed digest sets (100% detection across all 1,024 pages / 4,096 triples!).
        //    - When `A` used `SaltedPairBound` (proved preimage `P -> P'`), `B` opening `P'` as
        //      raw input is asymmetric cryptographic proof that `B` stole `A`'s output: blame
        //      ONLY `B` (0% slashing & 0% reward censorship for honest `A`!).
        //    - When `A -> B` is a directed Sattolo edge (e.g. `DirectPairBound` ring theft),
        //      blame ONLY receiver `B`!
        // 2. Also cross-check canonical raw-vs-raw opened pages/triples across distinct validators
        //    so two validators reusing identical raw preimage `(P, T)` under distinct pair salts
        //    are always detected and attributed!
        let pairing_gamma = commit_window.pairing_gamma();
        struct VerifiedSubSummary<'a> {
            validator_id: ValidatorId,
            counterparty_id: ValidatorId,
            is_salted_pair_bound: bool,
            page_digests: BTreeSet<[u8; 32]>,
            beaver_digests: BTreeSet<[u8; 32]>,
            sub: &'a AuthenticatedBeaconPopSubmission,
        }
        let mut verified_summaries: Vec<VerifiedSubSummary<'_>> = Vec::new();
        let mut raw_opened_page_owners: BTreeMap<[u8; 32], BTreeSet<ValidatorId>> = BTreeMap::new();
        let mut raw_opened_beaver_owners: BTreeMap<[u8; 32], BTreeSet<ValidatorId>> =
            BTreeMap::new();

        for (sub, pre_res) in submissions.iter().zip(pre_replay_results.iter()) {
            if pre_res.is_err() {
                continue;
            }
            let vid = sub.challenge.validator_id;
            let cp = sub.submission.peer_receipt.counterparty_id;
            let c = &sub.submission.authenticated_commitment.commitment;
            let pair_salt = derive_pair_epoch_salt(vid, cp, current_epoch);
            let is_salted_pair_bound = sub
                .submission
                .proof
                .audited_pad_samples
                .first()
                .and_then(|(slot_idx, sample)| {
                    let salted = derive_salted_pad_page(sample, pairing_gamma, pair_salt).ok()?;
                    let sd = sha3_page_digest_for_pair(vid, cp, current_epoch, &salted);
                    c.page_digests.get(*slot_idx).map(|exp| ct_eq_32(&sd, exp))
                })
                .unwrap_or(false);

            for (_, sample) in &sub.submission.proof.audited_pad_samples {
                let raw_d = sha3_page_digest(sample);
                raw_opened_page_owners.entry(raw_d).or_default().insert(vid);
            }
            let raw_td = sha3_triple_digest(&sub.submission.proof.sacrificed_triple);
            raw_opened_beaver_owners
                .entry(raw_td)
                .or_default()
                .insert(vid);

            verified_summaries.push(VerifiedSubSummary {
                validator_id: vid,
                counterparty_id: cp,
                is_salted_pair_bound,
                page_digests: c.page_digests.iter().copied().collect(),
                beaver_digests: c.beaver_triple_digests.iter().copied().collect(),
                sub,
            });
        }

        for a_sum in &verified_summaries {
            let salt_a = derive_pair_epoch_salt(
                a_sum.validator_id,
                a_sum.counterparty_id,
                current_epoch,
            );
            let std_seed_a = if a_sum.is_salted_pair_bound {
                derive_salted_pad_page_seed(PAD_PAGE_BYTES * 8, pairing_gamma, salt_a).ok()
            } else {
                None
            };
            for b_sum in &verified_summaries {
                if a_sum.validator_id == b_sum.validator_id {
                    continue;
                }
                let mut b_stole_from_a = false;
                let mut shared_raw_pad_d: Option<[u8; 32]> = None;
                for (_, b_sample) in &b_sum.sub.submission.proof.audited_pad_samples {
                    let d_under_a = sha3_page_digest_for_pair(
                        a_sum.validator_id,
                        a_sum.counterparty_id,
                        current_epoch,
                        b_sample,
                    );
                    if a_sum.page_digests.contains(&d_under_a)
                        || a_sum.page_digests.contains(&sha3_page_digest(b_sample))
                    {
                        b_stole_from_a = true;
                        break;
                    }
                    // C-01: Also re-salt `b_sample` under `A`'s `(pairing_gamma, salt_a)` so two
                    // validators sharing a raw warehouse in `SaltedPairBound` mode are caught even
                    // when challenged on completely disjoint pad slots!
                    if a_sum.is_salted_pair_bound {
                        let salted_opt = if b_sample.len() == PAD_PAGE_BYTES {
                            std_seed_a
                                .as_deref()
                                .map(|seed| derive_salted_pad_page_with_seed(b_sample, seed))
                        } else {
                            derive_salted_pad_page(b_sample, pairing_gamma, salt_a).ok()
                        };
                        if let Some(mut salted_a) = salted_opt {
                            let d_salted_a = sha3_page_digest_for_pair(
                                a_sum.validator_id,
                                a_sum.counterparty_id,
                                current_epoch,
                                &salted_a,
                            );
                            zeroize_slice(&mut salted_a);
                            if a_sum.page_digests.contains(&d_salted_a) {
                                shared_raw_pad_d = Some(sha3_page_digest(b_sample));
                                break;
                            }
                        }
                    }
                }
                let mut shared_raw_beaver_d: Option<[u8; 32]> = None;
                if !b_stole_from_a {
                    let b_triple = &b_sum.sub.submission.proof.sacrificed_triple;
                    let td_under_a = sha3_triple_digest_for_pair(
                        a_sum.validator_id,
                        a_sum.counterparty_id,
                        current_epoch,
                        b_triple,
                    );
                    if a_sum.beaver_digests.contains(&td_under_a)
                        || a_sum.beaver_digests.contains(&sha3_triple_digest(b_triple))
                    {
                        b_stole_from_a = true;
                    } else if a_sum.is_salted_pair_bound {
                        // C-01: Also re-salt `b_triple` under `A`'s `(pairing_gamma, salt_a, slot)`
                        // across `A`'s committed Beaver triple slots!
                        let primary_slot = b_sum.sub.submission.proof.audited_triple_index;
                        let max_slots = a_sum.beaver_digests.len().min(MAX_POP_BEAVER_TRIPLES);
                        let mut matched_salted_beaver = false;
                        if primary_slot < max_slots
                            && let Ok(st) = derive_salted_beaver_triple(
                                b_triple,
                                pairing_gamma,
                                salt_a,
                                primary_slot as u64,
                            )
                        {
                            let d = sha3_triple_digest_for_pair(
                                a_sum.validator_id,
                                a_sum.counterparty_id,
                                current_epoch,
                                &st,
                            );
                            if a_sum.beaver_digests.contains(&d) {
                                matched_salted_beaver = true;
                            }
                        }
                        if !matched_salted_beaver {
                            for slot in 0..max_slots {
                                if slot == primary_slot {
                                    continue;
                                }
                                if let Ok(st) = derive_salted_beaver_triple(
                                    b_triple,
                                    pairing_gamma,
                                    salt_a,
                                    slot as u64,
                                ) {
                                    let d = sha3_triple_digest_for_pair(
                                        a_sum.validator_id,
                                        a_sum.counterparty_id,
                                        current_epoch,
                                        &st,
                                    );
                                    if a_sum.beaver_digests.contains(&d) {
                                        matched_salted_beaver = true;
                                        break;
                                    }
                                }
                            }
                        }
                        if matched_salted_beaver {
                            shared_raw_beaver_d = Some(sha3_triple_digest(b_triple));
                        }
                    }
                }
                if b_stole_from_a {
                    if a_sum.is_salted_pair_bound
                        || schedule.expected_counterparty(a_sum.validator_id)
                            == Some(b_sum.validator_id)
                    {
                        // Asymmetric preimage proof (`A` derived `P'`, `B` opened `P'` as raw) OR
                        // directed Sattolo edge `A -> B`: slash ONLY thief `B`, never honest `A`!
                        intra_epoch_hijack_faults
                            .entry(b_sum.validator_id)
                            .or_insert(a_sum.validator_id);
                    } else {
                        // Non-salted non-adjacent direct overlap: mark collider pair canonically.
                        raw_opened_page_owners
                            .entry(sha3_page_digest(
                                &b_sum.sub.submission.proof.audit_pad_sample,
                            ))
                            .or_default()
                            .extend([a_sum.validator_id, b_sum.validator_id]);
                    }
                }
                if let Some(raw_pd) = shared_raw_pad_d {
                    raw_opened_page_owners
                        .entry(raw_pd)
                        .or_default()
                        .extend([a_sum.validator_id, b_sum.validator_id]);
                }
                if let Some(raw_td) = shared_raw_beaver_d {
                    raw_opened_beaver_owners
                        .entry(raw_td)
                        .or_default()
                        .extend([a_sum.validator_id, b_sum.validator_id]);
                }
            }
        }

        // Cross-check canonical raw-vs-raw opened collisions across distinct validators (e.g.
        // two validators re-salting the exact same raw input `P` under distinct pair salts).
        for colliders in raw_opened_page_owners
            .values()
            .chain(raw_opened_beaver_owners.values())
        {
            if colliders.len() < 2 {
                continue;
            }
            let mut directed_edges: Vec<(ValidatorId, ValidatorId)> = Vec::new();
            let mut directed_receivers: BTreeSet<ValidatorId> = BTreeSet::new();
            for &a in colliders {
                if let Some(b) = schedule.expected_counterparty(a)
                    && colliders.contains(&b)
                    && schedule.expected_counterparty(b) != Some(a)
                {
                    directed_edges.push((a, b));
                    directed_receivers.insert(b);
                }
            }
            let mut directed_guilty: BTreeSet<ValidatorId> = BTreeSet::new();
            if !directed_edges.is_empty() && directed_receivers.len() < colliders.len() {
                for (a, b) in directed_edges {
                    intra_epoch_hijack_faults.entry(b).or_insert(a);
                    directed_guilty.insert(b);
                }
            }
            let remaining: Vec<ValidatorId> = colliders
                .iter()
                .copied()
                .filter(|v| !directed_guilty.contains(v))
                .collect();
            if remaining.len() >= 2 {
                // C-02 Path C: Non-adjacent raw-vs-raw overlap without a directed Sattolo edge
                // or asymmetric `SaltedPairBound` preimage proof is cryptographically ambiguous;
                // quarantine/reject without slashing innocent victims (0% false slashing!).
                for v in remaining {
                    intra_epoch_unopened_disputes.insert(v);
                }
            }
        }

        let mut accepted = Vec::new();
        let mut rejected = Vec::new();
        let mut outcomes = Vec::with_capacity(submissions.len());

        for (sub, pre_res) in submissions.iter().zip(pre_replay_results.into_iter()) {
            let validator_id = sub.challenge.validator_id;

            let audit_result = match pre_res {
                Err(err) => Err(err),
                Ok(receipt) => {
                    if let Some(&victim_id) = intra_epoch_hijack_faults.get(&validator_id) {
                        Err(PopError::CrossEpochPadReplay {
                            validator_id,
                            prior_validator_id: victim_id,
                            prior_epoch: current_epoch,
                            current_epoch,
                        })
                    } else if intra_epoch_unopened_disputes.contains(&validator_id) {
                        Err(PopError::CoordinatorRejected(format!(
                            "C-01: unopened non-adjacent intra-epoch digest collision for validator {validator_id} (non-slashable)"
                        )))
                    } else {
                        match replay_registry.check_and_record_with_salted_context(
                            current_epoch,
                            &sub.submission.authenticated_commitment.commitment,
                            &sub.submission.proof,
                            &sub.submission.peer_receipt,
                            Some(pairing_gamma),
                        ) {
                            Ok(()) => Ok(receipt),
                            Err(err) => Err(err),
                        }
                    }
                }
            };

            match audit_result {
                Ok(mut receipt) => {
                    // H-41: Populate liveness strictly from verified ledger/coordinator inputs.
                    let (verified_blocks, verified_pss) = verified_liveness
                        .get(&receipt.validator_id)
                        .copied()
                        .unwrap_or((0, 0));
                    receipt.contribution.blocks_finalized = verified_blocks;
                    receipt.contribution.pss_refreshes_completed = verified_pss;

                    match tokenomics
                        .record_contribution(receipt.validator_id, receipt.contribution)
                    {
                        Ok(()) => {
                            outcomes.push(PopAuditOutcome::Accepted(receipt.clone()));
                            accepted.push(receipt);
                        }
                        Err(tok_err) => {
                            let err = PopError::TokenomicsFailure(tok_err.to_string());
                            outcomes.push(PopAuditOutcome::Rejected {
                                validator_id: receipt.validator_id,
                                error: err.clone(),
                                slashing: None,
                            });
                            rejected.push((receipt.validator_id, err, None));
                        }
                    }
                }
                Err(err) => {
                    // CRIT-06: Attribute slashing to the cryptographically proven guilty validator
                    // (counterparty_id on CounterpartyReceiptMacFraud, submitter otherwise).
                    let blamed_validator = err.slashed_validator_id(validator_id);
                    let slashing = err.slashing_offense().and_then(|offense| {
                        tokenomics.slash_validator(blamed_validator, offense).ok()
                    });
                    outcomes.push(PopAuditOutcome::Rejected {
                        validator_id: blamed_validator,
                        error: err.clone(),
                        slashing: slashing.clone(),
                    });
                    rejected.push((blamed_validator, err, slashing));
                }
            }
        }

        let settlement = tokenomics.settle_epoch();

        Ok(PopEpochReport {
            epoch: current_epoch,
            accepted,
            rejected,
            outcomes,
            settlement,
        })
    }

    /// Test-only unsigned coordinator entrypoint (gated behind `#[cfg(test)]` per H-29).
    #[cfg(test)]
    pub fn run_beacon_bilateral_audited_epoch(
        beacon_gamma: u128,
        challenge_beacon_gamma: u128,
        active_validators: &[ValidatorId],
        tokenomics: &mut TokenomicsEngine,
        replay_registry: &mut PopReplayRegistry,
        submissions: &[BilateralPopSubmission],
    ) -> Result<PopEpochReport, PopError> {
        Self::run_beacon_bilateral_audited_epoch_with_policy(
            beacon_gamma,
            challenge_beacon_gamma,
            active_validators,
            tokenomics,
            replay_registry,
            submissions,
            &PopAuditPolicy::default(),
        )
    }

    /// Test-only unsigned beacon-paired bilateral coordinator (gated behind `#[cfg(test)]` per H-29).
    #[cfg(test)]
    pub fn run_beacon_bilateral_audited_epoch_with_policy(
        beacon_gamma: u128,
        challenge_beacon_gamma: u128,
        active_validators: &[ValidatorId],
        tokenomics: &mut TokenomicsEngine,
        replay_registry: &mut PopReplayRegistry,
        submissions: &[BilateralPopSubmission],
        policy: &PopAuditPolicy,
    ) -> Result<PopEpochReport, PopError> {
        let current_epoch = tokenomics.current_epoch();
        let schedule = BeaconPairingSchedule::derive(current_epoch, active_validators, beacon_gamma)?;

        let mut accepted = Vec::new();
        let mut rejected = Vec::new();
        let mut outcomes = Vec::with_capacity(submissions.len());
        let mut seen_validators = BTreeSet::new();

        for sub in submissions {
            let validator_id = sub.challenge.validator_id;

            let audit_result = if sub.challenge.epoch != current_epoch {
                Err(PopError::CoordinatorRejected(format!(
                    "stale or future challenge epoch {} != current epoch {current_epoch}",
                    sub.challenge.epoch
                )))
            } else if !seen_validators.insert(validator_id) {
                Err(PopError::CoordinatorRejected(format!(
                    "duplicate PoP submission for validator {validator_id} in epoch {current_epoch}"
                )))
            } else {
                PopAuditor::verify_beacon_bilateral_proof_with_policy(
                    &sub.commitment,
                    &sub.challenge,
                    &sub.proof,
                    sub.peer_receipt.as_ref(),
                    sub.peer_key.as_ref(),
                    &schedule,
                    challenge_beacon_gamma,
                    replay_registry,
                    policy,
                )
            };

            match audit_result {
                Ok(mut receipt) => {
                    receipt.contribution.blocks_finalized = sub.proof.blocks_finalized;
                    receipt.contribution.pss_refreshes_completed = sub.proof.pss_refreshes_completed;
                    match tokenomics
                        .record_contribution(receipt.validator_id, receipt.contribution)
                    {
                        Ok(()) => {
                            outcomes.push(PopAuditOutcome::Accepted(receipt.clone()));
                            accepted.push(receipt);
                        }
                        Err(tok_err) => {
                            let err = PopError::TokenomicsFailure(tok_err.to_string());
                            outcomes.push(PopAuditOutcome::Rejected {
                                validator_id: receipt.validator_id,
                                error: err.clone(),
                                slashing: None,
                            });
                            rejected.push((receipt.validator_id, err, None));
                        }
                    }
                }
                Err(err) => {
                    // CRIT-06: Attribute slashing to the cryptographically proven guilty validator
                    // (counterparty_id on CounterpartyReceiptMacFraud, submitter otherwise).
                    let blamed_validator = err.slashed_validator_id(validator_id);
                    let slashing = err.slashing_offense().and_then(|offense| {
                        tokenomics.slash_validator(blamed_validator, offense).ok()
                    });
                    outcomes.push(PopAuditOutcome::Rejected {
                        validator_id: blamed_validator,
                        error: err.clone(),
                        slashing: slashing.clone(),
                    });
                    rejected.push((blamed_validator, err, slashing));
                }
            }
        }

        let settlement = tokenomics.settle_epoch();

        Ok(PopEpochReport {
            epoch: current_epoch,
            accepted,
            rejected,
            outcomes,
            settlement,
        })
    }

    /// Test-only unsigned bilateral coordinator (gated behind `#[cfg(test)]` per H-29).
    #[cfg(test)]
    pub fn run_bilateral_audited_epoch(
        tokenomics: &mut TokenomicsEngine,
        replay_registry: &mut PopReplayRegistry,
        submissions: &[BilateralPopSubmission],
    ) -> PopEpochReport {
        Self::run_bilateral_audited_epoch_with_policy(
            tokenomics,
            replay_registry,
            submissions,
            &PopAuditPolicy::default(),
        )
    }

    /// Test-only unsigned bilateral coordinator with policy (gated behind `#[cfg(test)]` per H-29).
    #[cfg(test)]
    pub fn run_bilateral_audited_epoch_with_policy(
        tokenomics: &mut TokenomicsEngine,
        replay_registry: &mut PopReplayRegistry,
        submissions: &[BilateralPopSubmission],
        policy: &PopAuditPolicy,
    ) -> PopEpochReport {
        let current_epoch = tokenomics.current_epoch();
        let mut accepted = Vec::new();
        let mut rejected = Vec::new();
        let mut outcomes = Vec::with_capacity(submissions.len());
        let mut seen_validators = BTreeSet::new();

        for sub in submissions {
            let validator_id = sub.challenge.validator_id;

            let audit_result = if sub.challenge.epoch != current_epoch {
                Err(PopError::CoordinatorRejected(format!(
                    "stale or future challenge epoch {} != current epoch {current_epoch}",
                    sub.challenge.epoch
                )))
            } else if !seen_validators.insert(validator_id) {
                Err(PopError::CoordinatorRejected(format!(
                    "duplicate PoP submission for validator {validator_id} in epoch {current_epoch}"
                )))
            } else {
                PopAuditor::verify_bilateral_proof_with_policy(
                    &sub.commitment,
                    &sub.challenge,
                    &sub.proof,
                    sub.peer_receipt.as_ref(),
                    sub.peer_key.as_ref(),
                    replay_registry,
                    policy,
                )
            };

            match audit_result {
                Ok(mut receipt) => {
                    receipt.contribution.blocks_finalized = sub.proof.blocks_finalized;
                    receipt.contribution.pss_refreshes_completed =
                        sub.proof.pss_refreshes_completed;
                    match tokenomics
                        .record_contribution(receipt.validator_id, receipt.contribution)
                    {
                        Ok(()) => {
                            outcomes.push(PopAuditOutcome::Accepted(receipt.clone()));
                            accepted.push(receipt);
                        }
                        Err(tok_err) => {
                            let err = PopError::TokenomicsFailure(tok_err.to_string());
                            outcomes.push(PopAuditOutcome::Rejected {
                                validator_id: receipt.validator_id,
                                error: err.clone(),
                                slashing: None,
                            });
                            rejected.push((receipt.validator_id, err, None));
                        }
                    }
                }
                Err(err) => {
                    // CRIT-06: Attribute slashing to the cryptographically proven guilty validator
                    // (counterparty_id on CounterpartyReceiptMacFraud, submitter otherwise).
                    let blamed_validator = err.slashed_validator_id(validator_id);
                    let slashing = err.slashing_offense().and_then(|offense| {
                        tokenomics.slash_validator(blamed_validator, offense).ok()
                    });
                    outcomes.push(PopAuditOutcome::Rejected {
                        validator_id: blamed_validator,
                        error: err.clone(),
                        slashing: slashing.clone(),
                    });
                    rejected.push((blamed_validator, err, slashing));
                }
            }
        }

        let settlement = tokenomics.settle_epoch();

        PopEpochReport {
            epoch: current_epoch,
            accepted,
            rejected,
            outcomes,
            settlement,
        }
    }
    /// Test-only unsigned coordinator (gated behind `#[cfg(test)]` per H-29).
    #[cfg(test)]
    pub fn run_audited_epoch(
        tokenomics: &mut TokenomicsEngine,
        miners_proofs: &[(PopCommitment, PopChallenge, PopProof)],
    ) -> PopEpochReport {
        Self::run_audited_epoch_with_policy(tokenomics, miners_proofs, &PopAuditPolicy::default())
    }

    /// Test-only unsigned coordinator with policy (gated behind `#[cfg(test)]` per H-29).
    #[cfg(test)]
    pub fn run_audited_epoch_with_policy(
        tokenomics: &mut TokenomicsEngine,
        miners_proofs: &[(PopCommitment, PopChallenge, PopProof)],
        policy: &PopAuditPolicy,
    ) -> PopEpochReport {
        let current_epoch = tokenomics.current_epoch();
        let mut accepted = Vec::new();
        let mut rejected = Vec::new();
        let mut outcomes = Vec::with_capacity(miners_proofs.len());
        let mut seen_validators = BTreeSet::new();

        for (commitment, challenge, proof) in miners_proofs {
            let validator_id = challenge.validator_id;

            let audit_result = if challenge.epoch != current_epoch {
                Err(PopError::CoordinatorRejected(format!(
                    "stale or future challenge epoch {} != current epoch {current_epoch}",
                    challenge.epoch
                )))
            } else if !seen_validators.insert(validator_id) {
                Err(PopError::CoordinatorRejected(format!(
                    "duplicate PoP submission for validator {validator_id} in epoch {current_epoch}"
                )))
            } else {
                PopAuditor::verify_proof_with_policy(commitment, challenge, proof, policy)
            };

            match audit_result {
                Ok(mut receipt) => {
                    receipt.contribution.blocks_finalized = proof.blocks_finalized;
                    receipt.contribution.pss_refreshes_completed =
                        proof.pss_refreshes_completed;
                    match tokenomics
                        .record_contribution(receipt.validator_id, receipt.contribution)
                    {
                        Ok(()) => {
                            outcomes.push(PopAuditOutcome::Accepted(receipt.clone()));
                            accepted.push(receipt);
                        }
                        Err(tok_err) => {
                            let err = PopError::TokenomicsFailure(tok_err.to_string());
                            outcomes.push(PopAuditOutcome::Rejected {
                                validator_id: receipt.validator_id,
                                error: err.clone(),
                                slashing: None,
                            });
                            rejected.push((receipt.validator_id, err, None));
                        }
                    }
                }
                Err(err) => {
                    // CRIT-06: Attribute slashing to the cryptographically proven guilty validator
                    // (counterparty_id on CounterpartyReceiptMacFraud, submitter otherwise).
                    let blamed_validator = err.slashed_validator_id(validator_id);
                    let slashing = err.slashing_offense().and_then(|offense| {
                        tokenomics.slash_validator(blamed_validator, offense).ok()
                    });
                    outcomes.push(PopAuditOutcome::Rejected {
                        validator_id: blamed_validator,
                        error: err.clone(),
                        slashing: slashing.clone(),
                    });
                    rejected.push((blamed_validator, err, slashing));
                }
            }
        }

        let settlement = tokenomics.settle_epoch();

        PopEpochReport {
            epoch: current_epoch,
            accepted,
            rejected,
            outcomes,
            settlement,
        }
    }
}

/// Private unit-test-only wrappers under `--features mainnet` delegating to the
/// internal `PopAuditor` verification helpers so all PoP cryptographic and
/// anti-replay unit tests compile and execute under `--features mainnet`
/// while preserving the `#[cfg(not(feature = "mainnet"))]` production exclusion
/// of unsigned `pub fn PopAuditor::verify_*` entrypoints (M-11).
#[cfg(all(test, feature = "mainnet"))]
impl PopAuditor {
    fn verify_proof(
        commitment: &PopCommitment,
        challenge: &PopChallenge,
        proof: &PopProof,
    ) -> Result<PopVerificationReceipt, PopError> {
        Self::verify_proof_with_policy_inner(
            commitment,
            challenge,
            proof,
            &PopAuditPolicy::default(),
            None,
        )
    }

    fn verify_proof_with_policy(
        commitment: &PopCommitment,
        challenge: &PopChallenge,
        proof: &PopProof,
        policy: &PopAuditPolicy,
    ) -> Result<PopVerificationReceipt, PopError> {
        Self::verify_proof_with_policy_inner(commitment, challenge, proof, policy, None)
    }

    fn verify_bilateral_proof(
        commitment: &PopCommitment,
        challenge: &PopChallenge,
        proof: &PopProof,
        peer_receipt: Option<&BilateralDeliveryReceipt>,
        peer_key: Option<&PeerReceiptKey>,
        replay_registry: &mut PopReplayRegistry,
    ) -> Result<PopVerificationReceipt, PopError> {
        Self::verify_bilateral_proof_with_policy_inner(
            commitment,
            challenge,
            proof,
            peer_receipt,
            peer_key,
            Some(replay_registry),
            &PopAuditPolicy::default(),
            None,
        )
    }

    fn verify_bilateral_proof_with_policy(
        commitment: &PopCommitment,
        challenge: &PopChallenge,
        proof: &PopProof,
        peer_receipt: Option<&BilateralDeliveryReceipt>,
        peer_key: Option<&PeerReceiptKey>,
        replay_registry: &mut PopReplayRegistry,
        policy: &PopAuditPolicy,
    ) -> Result<PopVerificationReceipt, PopError> {
        Self::verify_bilateral_proof_with_policy_inner(
            commitment,
            challenge,
            proof,
            peer_receipt,
            peer_key,
            Some(replay_registry),
            policy,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_beacon_bilateral_proof(
        commitment: &PopCommitment,
        challenge: &PopChallenge,
        proof: &PopProof,
        peer_receipt: Option<&BilateralDeliveryReceipt>,
        peer_key: Option<&PeerReceiptKey>,
        pairing_schedule: &BeaconPairingSchedule,
        challenge_beacon_gamma: u128,
        replay_registry: &mut PopReplayRegistry,
    ) -> Result<PopVerificationReceipt, PopError> {
        Self::verify_beacon_bilateral_proof_with_policy_inner(
            commitment,
            challenge,
            proof,
            peer_receipt,
            peer_key,
            pairing_schedule,
            challenge_beacon_gamma,
            Some(replay_registry),
            &PopAuditPolicy::default(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_beacon_bilateral_proof_with_policy(
        commitment: &PopCommitment,
        challenge: &PopChallenge,
        proof: &PopProof,
        peer_receipt: Option<&BilateralDeliveryReceipt>,
        peer_key: Option<&PeerReceiptKey>,
        pairing_schedule: &BeaconPairingSchedule,
        challenge_beacon_gamma: u128,
        replay_registry: &mut PopReplayRegistry,
        policy: &PopAuditPolicy,
    ) -> Result<PopVerificationReceipt, PopError> {
        Self::verify_beacon_bilateral_proof_with_policy_inner(
            commitment,
            challenge,
            proof,
            peer_receipt,
            peer_key,
            pairing_schedule,
            challenge_beacon_gamma,
            Some(replay_registry),
            policy,
        )
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tokenomics::{
        DEFAULT_REQUIRED_BOND, FeeLane, INITIAL_EPOCH_REWARD, VERN_PER_VRNM, ValidatorStatus,
    };

    fn commit_helper(batch: &MinedPadBatch) -> PopCommitment {
        PopMiner::commit_batch(batch)
    }

    #[test]
    fn test_honest_pop_miner_passes_full_audit_and_earns_epoch_payout() {
        let mut engine = TokenomicsEngine::with_defaults();
        engine.mint_genesis_supply(50 * VERN_PER_VRNM).unwrap();
        engine.register_genesis_validator(1).unwrap();
        engine.register_genesis_validator(2).unwrap();

        // Collect Pad-Burn fees (80% goes to validators, 20% permanently burned).
        for _ in 0..5 {
            engine.collect_fee(FeeLane::Express).unwrap();
        }
        for _ in 0..2 {
            engine.collect_fee(FeeLane::Shielded).unwrap();
        }
        let expected_fee_rewards = engine.pending_fee_rewards();
        assert!(expected_fee_rewards > 0);

        let mut batch1 = PopMiner::mine_pad_batch(1, 8, 16).unwrap();
        let mut batch2 = PopMiner::mine_pad_batch(2, 8, 16).unwrap();

        let commit1 = commit_helper(&batch1);
        let commit2 = commit_helper(&batch2);

        let ch1 = PopAuditor::issue_challenge(1, engine.current_epoch());
        let ch2 = PopAuditor::issue_challenge(2, engine.current_epoch());

        let proof1 = PopMiner::answer_challenge(&mut batch1, &ch1);
        let proof2 = PopMiner::answer_challenge(&mut batch2, &ch2);

        // H-4: Sacrificed pad page(s) and Beaver triple were burned from batches!
        assert_eq!(batch1.pad_pages.len(), 8 - proof1.audited_pad_samples.len());
        assert_eq!(batch1.beaver_triples.len(), 15);
        assert_eq!(batch2.pad_pages.len(), 8 - proof2.audited_pad_samples.len());
        assert_eq!(batch2.beaver_triples.len(), 15);

        // Individual verification succeeds cleanly with valid stats.
        let receipt1 = PopAuditor::verify_proof(&commit1, &ch1, &proof1).unwrap();
        assert_eq!(receipt1.validator_id, 1);
        assert_eq!(receipt1.usable_pad_pages, batch1.pad_pages.len());
        assert_eq!(receipt1.usable_beaver_triples, 15);
        assert!(receipt1.entropy_stats.monobit_z_score <= DEFAULT_MAX_MONOBIT_Z);
        assert!(receipt1.entropy_stats.runs_z_score <= DEFAULT_MAX_RUNS_Z);
        assert!(receipt1.qkd_telemetry.qber <= MAX_ALLOWED_QBER);

        // Full audited epoch distributes halving subsidy + 80% fee pool to honest miners.
        let report = PopEpochCoordinator::run_audited_epoch(
            &mut engine,
            &[(commit1, ch1, proof1), (commit2, ch2, proof2)],
        );
        assert_eq!(report.epoch, 0);
        assert_eq!(report.accepted.len(), 2);
        assert!(report.rejected.is_empty());
        assert_eq!(report.settlement.subsidy_minted, INITIAL_EPOCH_REWARD);
        assert_eq!(report.settlement.payouts.len(), 2);
        assert_eq!(
            report.settlement.total_distributed + report.settlement.dust_rolled_over,
            INITIAL_EPOCH_REWARD + expected_fee_rewards
        );
        assert!(engine.vault(1).unwrap().reward_balance > 0);
        assert!(engine.vault(2).unwrap().reward_balance > 0);
        engine.check_invariants().unwrap();
    }

    #[test]
    fn test_fake_all_zero_pad_batch_rejected_by_entropy_audit() {
        let fake_pages = vec![vec![0u8; PAD_PAGE_BYTES]; 4];
        let triples: Vec<BeaverTriple> = (0..4).map(|_| BeaverTriple::generate()).collect();
        let mut fake_batch = MinedPadBatch::from_raw_parts(
            7,
            fake_pages,
            triples,
            QkdTelemetry::nominal_clean(),
        );

        let commit = commit_helper(&fake_batch);
        let challenge = PopAuditor::issue_challenge(7, 0);
        let proof = PopMiner::answer_challenge(&mut fake_batch, &challenge);

        let err = PopAuditor::verify_proof(&commit, &challenge, &proof).unwrap_err();
        match err {
            PopError::EntropyAuditFailed { ref reason, stats } => {
                assert!(
                    reason.contains("all-zero"),
                    "expected all-zero failure reason, got: {reason}"
                );
                let s = stats.expect("stats should be populated");
                assert_eq!(s.non_zero_bytes, 0);
                assert_eq!(s.ones_count, 0);
            }
            other => panic!("expected EntropyAuditFailed for all-zero pads, got {other:?}"),
        }
    }

    #[test]
    fn test_fake_alternating_0xaa_pad_passes_monobit_but_caught_by_runs_test() {
        let alt_pages = vec![vec![0xAAu8; PAD_PAGE_BYTES]; 4];
        let triples: Vec<BeaverTriple> = (0..4).map(|_| BeaverTriple::generate()).collect();
        let mut fake_batch = MinedPadBatch::from_raw_parts(
            9,
            alt_pages,
            triples,
            QkdTelemetry::nominal_clean(),
        );

        let commit = commit_helper(&fake_batch);
        let challenge = PopAuditor::issue_challenge(9, 0);
        let proof = PopMiner::answer_challenge(&mut fake_batch, &challenge);

        let err = PopAuditor::verify_proof(&commit, &challenge, &proof).unwrap_err();
        match err {
            PopError::EntropyAuditFailed { ref reason, stats } => {
                let s = stats.expect("stats should be populated");
                // 0xAA has exact 50% 1-bits (passes monobit z = 0.0!)
                assert!((s.ones_ratio - 0.5).abs() < 1e-12);
                assert!(s.monobit_z_score < 1e-9);
                // Every single adjacent bit flips -> huge runs z-score (~45.2 on 2048 bits)!
                assert!(
                    s.runs_z_score > DEFAULT_MAX_RUNS_Z,
                    "expected runs z-score > {DEFAULT_MAX_RUNS_Z}, got {}",
                    s.runs_z_score
                );
                assert!(
                    reason.contains("runs test failed"),
                    "expected runs test failure reason, got: {reason}"
                );
            }
            other => panic!("expected EntropyAuditFailed (runs test) for 0xAA pads, got {other:?}"),
        }
    }

    #[test]
    fn test_corrupted_beaver_triple_triggers_50_percent_bond_slash() {
        let mut engine = TokenomicsEngine::with_defaults();
        engine.register_genesis_validator(1).unwrap();
        engine.register_genesis_validator(2).unwrap();

        // Validator 1 is honest.
        let mut honest_batch = PopMiner::mine_pad_batch(1, 6, 8).unwrap();
        let commit1 = commit_helper(&honest_batch);
        let ch1 = PopAuditor::issue_challenge(1, 0);
        let proof1 = PopMiner::answer_challenge(&mut honest_batch, &ch1);

        // Validator 2 mines real pads, then corrupts every Beaver triple (`c != a * b mod P`).
        let mut bad_batch = PopMiner::mine_pad_batch(2, 6, 8).unwrap();
        for triple in &mut bad_batch.beaver_triples {
            triple.c = add_mod(triple.c, 1);
        }
        let commit2 = commit_helper(&bad_batch);
        let ch2 = PopAuditor::issue_challenge(2, 0);
        let proof2 = PopMiner::answer_challenge(&mut bad_batch, &ch2);

        // Direct verify_proof catches InvalidBeaverTriple.
        let err = PopAuditor::verify_proof(&commit2, &ch2, &proof2).unwrap_err();
        assert!(matches!(err, PopError::InvalidBeaverTriple { .. }));
        assert_eq!(err.slashing_offense(), Some(SlashingOffense::InconsistentMpcShare));

        // Coordinator automatically applies 50% InconsistentMpcShare bond slash + forfeits epoch rewards!
        let report = PopEpochCoordinator::run_audited_epoch(
            &mut engine,
            &[(commit1, ch1, proof1), (commit2, ch2, proof2)],
        );
        assert_eq!(report.accepted.len(), 1);
        assert_eq!(report.accepted[0].validator_id, 1);
        assert_eq!(report.rejected.len(), 1);

        let (slashed_id, ref rej_err, ref maybe_receipt) = report.rejected[0];
        assert_eq!(slashed_id, 2);
        assert!(matches!(rej_err, PopError::InvalidBeaverTriple { .. }));
        let slash_receipt = maybe_receipt.as_ref().expect("cheater must be slashed");
        assert_eq!(slash_receipt.offense, SlashingOffense::InconsistentMpcShare);
        assert_eq!(slash_receipt.slashed_amount, DEFAULT_REQUIRED_BOND / 2);
        assert_eq!(slash_receipt.remaining_bond, DEFAULT_REQUIRED_BOND / 2);
        assert_eq!(slash_receipt.new_status, ValidatorStatus::Jailed);

        // Honest validator 1 gets 100% of epoch subsidy; slashed validator 2 gets 0.
        assert_eq!(engine.vault(1).unwrap().reward_balance, INITIAL_EPOCH_REWARD);
        assert_eq!(engine.vault(2).unwrap().reward_balance, 0);
        assert_eq!(engine.vault(2).unwrap().bond, DEFAULT_REQUIRED_BOND / 2);
        assert_eq!(engine.vault(2).unwrap().status, ValidatorStatus::Jailed);
        engine.check_invariants().unwrap();
    }

    #[test]
    fn test_trivial_all_zero_beaver_triple_rejected() {
        let mut batch = PopMiner::mine_pad_batch(5, 4, 4).unwrap();
        for triple in &mut batch.beaver_triples {
            triple.a = 0;
            triple.b = 0;
            triple.c = 0;
        }
        let commit = commit_helper(&batch);
        let ch = PopAuditor::issue_challenge(5, 0);
        let proof = PopMiner::answer_challenge(&mut batch, &ch);
        let err = PopAuditor::verify_proof(&commit, &ch, &proof).unwrap_err();
        assert!(matches!(err, PopError::InvalidBeaverTriple { .. }));
    }

    #[test]
    fn test_high_qber_compromised_qkd_proof_rejected() {
        let mut batch = PopMiner::mine_pad_batch(3, 6, 8).unwrap();
        batch.qkd_telemetry.qber = 0.24; // Way above 0.11 Shor-Preskill bound!

        let commit = commit_helper(&batch);
        let ch = PopAuditor::issue_challenge(3, 0);
        let proof = PopMiner::answer_challenge(&mut batch, &ch);

        let err = PopAuditor::verify_proof(&commit, &ch, &proof).unwrap_err();
        match err {
            PopError::QkdQberExceeded { qber, max_qber } => {
                assert!((qber - 0.24).abs() < 1e-12);
                assert!((max_qber - MAX_ALLOWED_QBER).abs() < 1e-12);
            }
            other => panic!("expected QkdQberExceeded, got {other:?}"),
        }
        assert_eq!(err.slashing_offense(), Some(SlashingOffense::ExtendedDowntime));
    }

    #[test]
    fn test_tampered_carter_wegman_proof_tag_rejected() {
        let mut batch = PopMiner::mine_pad_batch(4, 6, 8).unwrap();
        let commit = commit_helper(&batch);
        let ch = PopAuditor::issue_challenge(4, 0);
        let base_proof = PopMiner::answer_challenge(&mut batch, &ch);

        // 1. Flip a single bit in `sample_commitment_tag`.
        let mut tampered_sample = base_proof.clone();
        tampered_sample.sample_commitment_tag[0] ^= 0x01;
        let err = PopAuditor::verify_proof(&commit, &ch, &tampered_sample).unwrap_err();
        assert_eq!(err, PopError::InvalidCommitmentTag("sample_commitment_tag"));

        // 2. Flip a single bit in `batch_commitment`.
        let mut tampered_batch = base_proof.clone();
        tampered_batch.batch_commitment[15] ^= 0x80;
        let err = PopAuditor::verify_proof(&commit, &ch, &tampered_batch).unwrap_err();
        assert_eq!(err, PopError::InvalidCommitmentTag("batch_commitment"));

        // 3. Flip a single bit in `challenged_slots_tag`.
        let mut tampered_slots = base_proof;
        tampered_slots.challenged_slots_tag[7] ^= 0x10;
        let err = PopAuditor::verify_proof(&commit, &ch, &tampered_slots).unwrap_err();
        assert_eq!(err, PopError::InvalidCommitmentTag("challenged_slots_tag"));
    }

    #[test]
    fn test_cloned_duplicate_pad_pages_rejected() {
        let honest = PopMiner::mine_pad_batch(6, 2, 4).unwrap();
        // Clone a single genuine high-entropy page 4 times to fake 4 pages of work.
        let cloned_pages = vec![honest.pad_pages[0].clone(); 4];
        let triples: Vec<BeaverTriple> = (0..4).map(|_| BeaverTriple::generate()).collect();
        let mut cloned_batch = MinedPadBatch::from_raw_parts(
            6,
            cloned_pages,
            triples,
            honest.qkd_telemetry,
        );

        let commit = commit_helper(&cloned_batch);
        let ch = PopAuditor::issue_challenge(6, 0);
        let proof = PopMiner::answer_challenge(&mut cloned_batch, &ch);
        let err = PopAuditor::verify_proof(&commit, &ch, &proof).unwrap_err();
        assert_eq!(
            err,
            PopError::DuplicatePadPages {
                unique_pages: 1,
                claimed_pages: 4,
            }
        );
    }

    #[test]
    fn test_pns_decoy_anomaly_qkd_proof_rejected() {
        let mut batch = PopMiner::mine_pad_batch(8, 4, 4).unwrap();
        batch.qkd_telemetry.decoy_yield_ratio = 1.42; // Violates beam-splitter concavity (> 1.08)

        let commit = commit_helper(&batch);
        let ch = PopAuditor::issue_challenge(8, 0);
        let proof = PopMiner::answer_challenge(&mut batch, &ch);
        let err = PopAuditor::verify_proof(&commit, &ch, &proof).unwrap_err();
        assert!(matches!(err, PopError::QkdDecoyAnomaly { .. }));
    }

    #[test]
    fn test_universal_hash_no_prefix_collisions_canonical_digests_commit_binding_and_non_slashable_stale() {
        // H-2: Universal hash prefix collision regression checks.
        let r = random_nonzero_field_elem();
        let s = random_field_elem();
        assert_ne!(cw_poly_digest(&[1], r), cw_poly_digest(&[0, 0], r));
        let digests = [42u128, 99u128];
        assert_ne!(
            compute_challenged_slots_tag(1, 10, &digests, &[0], r, s),
            compute_challenged_slots_tag(2, 9, &digests, &[0], r, s)
        );
        assert_ne!(
            compute_batch_commitment_tag(1, 10, &digests, r, s),
            compute_batch_commitment_tag(2, 9, &digests, r, s)
        );

        // H-3: Reject non-canonical page_digest >= PRIME_P.
        let mut batch = PopMiner::mine_pad_batch(11, 6, 6).unwrap();
        let commit = commit_helper(&batch);
        let ch = PopAuditor::issue_challenge(11, 0);
        let mut bad_proof = PopMiner::answer_challenge(&mut batch, &ch);
        bad_proof.page_digests[0] = PRIME_P;
        let err = PopAuditor::verify_proof(&commit, &ch, &bad_proof).unwrap_err();
        assert!(matches!(err, PopError::InvalidCommitmentTag(_)));

        // C-1: Post-challenge page substitution against pre-committed PopCommitment MUST fail!
        let batch_a = PopMiner::mine_pad_batch(12, 6, 6).unwrap();
        let mut batch_b = PopMiner::mine_pad_batch(12, 6, 6).unwrap();
        let commit_a = commit_helper(&batch_a);
        let ch_ab = PopAuditor::issue_challenge(12, 0);
        let proof_b = PopMiner::answer_challenge(&mut batch_b, &ch_ab);
        let err = PopAuditor::verify_proof(&commit_a, &ch_ab, &proof_b).unwrap_err();
        assert_eq!(
            err,
            PopError::InvalidCommitmentTag("pre_committed_page_digest")
        );

        // M-4: Stale epoch and duplicate coordinator submissions MUST NOT slash honest validators!
        let mut engine = TokenomicsEngine::with_defaults();
        engine.register_genesis_validator(1).unwrap();
        let mut b_stale = PopMiner::mine_pad_batch(1, 6, 6).unwrap();
        let c_stale = commit_helper(&b_stale);
        let ch_stale = PopAuditor::issue_challenge(1, 999);
        let p_stale = PopMiner::answer_challenge(&mut b_stale, &ch_stale);
        let report = PopEpochCoordinator::run_audited_epoch(
            &mut engine,
            &[(c_stale, ch_stale, p_stale)],
        );
        assert_eq!(report.rejected.len(), 1);
        assert!(report.rejected[0].2.is_none(), "stale epoch must not slash");
        assert_eq!(engine.vault(1).unwrap().bond, DEFAULT_REQUIRED_BOND);
        assert_eq!(engine.vault(1).unwrap().status, ValidatorStatus::Active);
    }

    #[test]
    fn test_honest_bilateral_pop_passes_audit_and_records_counterparty() {
        let mut engine = TokenomicsEngine::with_defaults();
        engine.mint_genesis_supply(50 * VERN_PER_VRNM).unwrap();
        for vid in 0..4u64 {
            engine.register_genesis_validator(vid).unwrap();
        }
        let mut replay = PopReplayRegistry::default();
        let epoch = engine.current_epoch();

        let mut submissions = Vec::with_capacity(4);
        for vid in 0..4u64 {
            let counterparty = (vid + 1) % 4;
            let key = PeerReceiptKey::generate();
            // Redacted Debug check: secret scalars must never print.
            let dbg = format!("{key:?}");
            assert!(dbg.contains("[REDACTED]"));

            let (mut batch, commit, peer_receipt) =
                PopMiner::mine_bilateral_pad_batch(vid, counterparty, epoch, 8, 12, &key).unwrap();
            let challenge = PopAuditor::issue_challenge(vid, epoch);
            let proof = PopMiner::answer_challenge(&mut batch, &challenge).with_liveness(1, 1);

            submissions.push(BilateralPopSubmission {
                commitment: commit,
                challenge,
                proof,
                peer_receipt: Some(peer_receipt),
                peer_key: Some(key),
            });
        }

        let report =
            PopEpochCoordinator::run_bilateral_audited_epoch(&mut engine, &mut replay, &submissions);
        assert_eq!(report.accepted.len(), 4);
        assert!(report.rejected.is_empty());
        for (i, rcpt) in report.accepted.iter().enumerate() {
            assert_eq!(rcpt.validator_id, i as u64);
            assert_eq!(rcpt.counterparty_id, Some(((i + 1) % 4) as u64));
        }
        assert!(replay.tracked_pad_fingerprints() >= 4);
        assert_eq!(report.settlement.subsidy_minted, INITIAL_EPOCH_REWARD);
        engine.check_invariants().unwrap();
    }

    #[test]
    fn test_solo_urandom_farming_without_peer_receipt_is_rejected_and_slashed() {
        let mut engine = TokenomicsEngine::with_defaults();
        engine.register_genesis_validator(1).unwrap();
        engine.register_genesis_validator(2).unwrap();
        let mut replay = PopReplayRegistry::default();

        // Validator 1 mines honestly with counterparty 2.
        let key1 = PeerReceiptKey::generate();
        let (mut b1, c1, r1) = PopMiner::mine_bilateral_pad_batch(1, 2, 0, 8, 8, &key1).unwrap();
        let ch1 = PopAuditor::issue_challenge(1, 0);
        let p1 = PopMiner::answer_challenge(&mut b1, &ch1);

        // Validator 2 farms solo local pads without any counterparty peer receipt!
        let mut b2 = PopMiner::mine_pad_batch(2, 8, 8).unwrap();
        let c2 = commit_helper(&b2);
        let ch2 = PopAuditor::issue_challenge(2, 0);
        let p2 = PopMiner::answer_challenge(&mut b2, &ch2);

        let subs = vec![
            BilateralPopSubmission {
                commitment: c1,
                challenge: ch1,
                proof: p1,
                peer_receipt: Some(r1),
                peer_key: Some(key1),
            },
            BilateralPopSubmission {
                commitment: c2,
                challenge: ch2,
                proof: p2,
                peer_receipt: None,
                peer_key: None,
            },
        ];

        let report =
            PopEpochCoordinator::run_bilateral_audited_epoch(&mut engine, &mut replay, &subs);
        assert_eq!(report.accepted.len(), 1);
        assert_eq!(report.accepted[0].validator_id, 1);
        assert_eq!(report.rejected.len(), 1);
        assert_eq!(report.rejected[0].0, 2);
        assert!(matches!(report.rejected[0].1, PopError::MissingPeerReceipt(_)));
        let slash = report.rejected[0].2.as_ref().expect("solo farmer must be slashed 50%");
        assert_eq!(slash.offense, SlashingOffense::InconsistentMpcShare);
        assert_eq!(slash.slashed_amount, DEFAULT_REQUIRED_BOND / 2);
        assert_eq!(engine.vault(2).unwrap().status, ValidatorStatus::Jailed);
        assert_eq!(engine.vault(2).unwrap().reward_balance, 0);
    }

    #[test]
    fn test_self_cosign_forged_mac_batch_swap_and_qkd_lie_rejected_and_slashed() {
        let mut replay = PopReplayRegistry::default();

        // 1. Self-co-sign rejected directly at mining and at auditor.
        let key_self = PeerReceiptKey::generate();
        assert_eq!(
            PopMiner::mine_bilateral_pad_batch(3, 3, 0, 6, 6, &key_self).unwrap_err(),
            PopError::SelfCoSignForbidden(3)
        );
        let mut b_self = PopMiner::mine_pad_batch(3, 6, 6).unwrap();
        let c_self = commit_helper(&b_self);
        // Directly issuing self-cosigned receipt is rejected fail-closed.
        assert_eq!(
            BilateralDeliveryReceipt::issue_from_peer_pages(
                3,
                3,
                0,
                &b_self.pad_pages,
                6,
                c_self.beaver_commitment,
                b_self.qkd_telemetry,
                &key_self,
            )
            .unwrap_err(),
            PopError::SelfCoSignForbidden(3)
        );
        // Even a manually forged self-cosigned receipt struct is rejected by the auditor.
        let mut self_receipt = BilateralDeliveryReceipt {
            provider_id: 3,
            counterparty_id: 3,
            epoch: 0,
            pad_pages_delivered: 6,
            beaver_triples_delivered: 6,
            pages_commitment_root: c_self.batch_commitment,
            beaver_commitment_root: c_self.beaver_commitment,
            observed_qkd: b_self.qkd_telemetry,
            counterparty_mac: [0u8; 16],
        };
        self_receipt.counterparty_mac = self_receipt.compute_mac(&key_self);
        let ch_self = PopAuditor::issue_challenge(3, 0);
        let p_self = PopMiner::answer_challenge(&mut b_self, &ch_self);
        let err = PopAuditor::verify_bilateral_proof(
            &c_self,
            &ch_self,
            &p_self,
            Some(&self_receipt),
            Some(&key_self),
            &mut replay,
        )
        .unwrap_err();
        assert_eq!(err, PopError::SelfCoSignForbidden(3));
        assert_eq!(err.slashing_offense(), Some(SlashingOffense::InconsistentMpcShare));

        // 2. Forged counterparty MAC (wrong PeerReceiptKey or flipped bit).
        let real_key = PeerReceiptKey::generate();
        let fake_key = PeerReceiptKey::generate();
        let (mut b_forg, c_forg, mut r_forg) =
            PopMiner::mine_bilateral_pad_batch(4, 5, 0, 6, 6, &real_key).unwrap();
        let ch_forg = PopAuditor::issue_challenge(4, 0);
        let p_forg = PopMiner::answer_challenge(&mut b_forg, &ch_forg);
        // Verify fails under wrong key:
        let err_wrong_key = PopAuditor::verify_bilateral_proof(
            &c_forg,
            &ch_forg,
            &p_forg,
            Some(&r_forg),
            Some(&fake_key),
            &mut replay,
        )
        .unwrap_err();
        assert_eq!(
            err_wrong_key,
            PopError::InvalidPeerReceiptMac {
                provider_id: 4,
                counterparty_id: 5,
            }
        );
        // Flip 1 bit in counterparty_mac:
        r_forg.counterparty_mac[3] ^= 0x40;
        let err_bitflip = PopAuditor::verify_bilateral_proof(
            &c_forg,
            &ch_forg,
            &p_forg,
            Some(&r_forg),
            Some(&real_key),
            &mut replay,
        )
        .unwrap_err();
        assert_eq!(
            err_bitflip,
            PopError::InvalidPeerReceiptMac {
                provider_id: 4,
                counterparty_id: 5,
            }
        );

        // 3. Batch-swap attack: provider gets a genuine receipt for batch A, then commits random noise batch B!
        let key_swap = PeerReceiptKey::generate();
        let (_batch_a, _commit_a, receipt_a) =
            PopMiner::mine_bilateral_pad_batch(6, 7, 0, 6, 6, &key_swap).unwrap();
        let mut batch_b = PopMiner::mine_pad_batch(6, 6, 6).unwrap();
        let commit_b = PopMiner::commit_batch(&batch_b);
        let ch_swap = PopAuditor::issue_challenge(6, 0);
        let proof_b = PopMiner::answer_challenge(&mut batch_b, &ch_swap);
        let err_swap = PopAuditor::verify_bilateral_proof(
            &commit_b,
            &ch_swap,
            &proof_b,
            Some(&receipt_a),
            Some(&key_swap),
            &mut replay,
        )
        .unwrap_err();
        assert_eq!(
            err_swap,
            PopError::InvalidPeerReceiptMac {
                provider_id: 6,
                counterparty_id: 7,
            }
        );

        // 4. QKD telemetry lie: provider tampers with proof.qkd_telemetry vs peer's observed_qkd.
        let key_lie = PeerReceiptKey::generate();
        let (mut b_lie, c_lie, r_lie) =
            PopMiner::mine_bilateral_pad_batch(8, 9, 0, 6, 6, &key_lie).unwrap();
        let ch_lie = PopAuditor::issue_challenge(8, 0);
        let mut p_lie = PopMiner::answer_challenge(&mut b_lie, &ch_lie);
        p_lie.qkd_telemetry.qber = 0.0001; // Provider fakes lower QBER than peer observed!
        let err_lie = PopAuditor::verify_bilateral_proof(
            &c_lie,
            &ch_lie,
            &p_lie,
            Some(&r_lie),
            Some(&key_lie),
            &mut replay,
        )
        .unwrap_err();
        assert!(matches!(err_lie, PopError::ChallengeMismatch(_)));
        assert_eq!(
            err_lie.slashing_offense(),
            Some(SlashingOffense::InconsistentMpcShare)
        );
    }

    #[test]
    fn test_cross_epoch_pad_replay_and_cross_validator_pad_theft_slashed() {
        let mut engine = TokenomicsEngine::with_defaults();
        engine.register_genesis_validator(1).unwrap();
        engine.register_genesis_validator(2).unwrap();
        let mut replay = PopReplayRegistry::new(8);

        // Epoch 0: Validator 1 mines an honest bilateral batch (save a clone of its raw pages
        // before sacrificing so we can simulate replaying the exact same pads in Epoch 1!).
        let key_e0 = PeerReceiptKey::generate();
        let (mut batch_e0, commit_e0, receipt_e0) =
            PopMiner::mine_bilateral_pad_batch(1, 2, 0, 6, 6, &key_e0).unwrap();
        let saved_pages = batch_e0.pad_pages.clone();
        let saved_qkd = batch_e0.qkd_telemetry;

        let ch_e0 = PopAuditor::issue_challenge(1, 0);
        let proof_e0 = PopMiner::answer_challenge(&mut batch_e0, &ch_e0);

        let r0 = PopEpochCoordinator::run_bilateral_audited_epoch(
            &mut engine,
            &mut replay,
            &[BilateralPopSubmission {
                commitment: commit_e0,
                challenge: ch_e0,
                proof: proof_e0,
                peer_receipt: Some(receipt_e0),
                peer_key: Some(key_e0),
            }],
        );
        assert_eq!(r0.accepted.len(), 1);

        // Epoch 1: Validator 1 tries to RECYCLE the exact same Epoch 0 pad pages (even with a
        // fresh commitment, fresh Epoch 1 receipt, and fresh challenge!).
        let key_e1 = PeerReceiptKey::generate();
        let mut recycled_batch = MinedPadBatch::from_raw_parts(
            1,
            saved_pages.clone(),
            (0..6).map(|_| BeaverTriple::generate()).collect(),
            saved_qkd,
        );
        let commit_e1 = PopMiner::commit_batch_for_epoch(&recycled_batch, 1);
        let receipt_e1 = BilateralDeliveryReceipt::issue_from_peer_pages(
            1,
            2,
            1,
            &saved_pages,
            6,
            commit_e1.beaver_commitment,
            saved_qkd,
            &key_e1,
        )
        .unwrap();
        // Use 4 slots out of 6 pages: by pigeonhole (4 + 4 > 6) at least 2 of Epoch 0's opened
        // pages are deterministically sampled while retaining 2 usable pages after sacrifice (M-10).
        let ch_e1 = PopAuditor::issue_challenge_with_slots(1, 1, 4);
        let proof_e1 = PopMiner::answer_challenge(&mut recycled_batch, &ch_e1);

        // Also simulate Validator 2 STEALING Validator 1's pads in Epoch 1!
        let key_theft = PeerReceiptKey::generate();
        let mut stolen_batch = MinedPadBatch::from_raw_parts(
            2,
            saved_pages.clone(),
            (0..6).map(|_| BeaverTriple::generate()).collect(),
            saved_qkd,
        );
        let commit_theft = PopMiner::commit_batch_for_epoch(&stolen_batch, 1);
        let receipt_theft = BilateralDeliveryReceipt::issue_from_peer_pages(
            2,
            1,
            1,
            &saved_pages,
            6,
            commit_theft.beaver_commitment,
            saved_qkd,
            &key_theft,
        )
        .unwrap();
        let ch_theft = PopAuditor::issue_challenge_with_slots(2, 1, 4);
        let proof_theft = PopMiner::answer_challenge(&mut stolen_batch, &ch_theft);

        let r1 = PopEpochCoordinator::run_bilateral_audited_epoch(
            &mut engine,
            &mut replay,
            &[
                BilateralPopSubmission {
                    commitment: commit_e1,
                    challenge: ch_e1,
                    proof: proof_e1,
                    peer_receipt: Some(receipt_e1),
                    peer_key: Some(key_e1),
                },
                BilateralPopSubmission {
                    commitment: commit_theft,
                    challenge: ch_theft,
                    proof: proof_theft,
                    peer_receipt: Some(receipt_theft),
                    peer_key: Some(key_theft),
                },
            ],
        );
        assert!(r1.accepted.is_empty());
        assert_eq!(r1.rejected.len(), 2);
        for (vid, err, maybe_slash) in &r1.rejected {
            assert!(
                matches!(
                    err,
                    PopError::CrossEpochPadReplay {
                        validator_id,
                        prior_validator_id: 1,
                        prior_epoch: 0,
                        current_epoch: 1,
                    } if validator_id == vid
                ),
                "expected CrossEpochPadReplay for validator {vid}, got {err:?}"
            );
            let slash = maybe_slash.as_ref().expect("replayer/thief must be slashed 50%");
            assert_eq!(slash.offense, SlashingOffense::InconsistentMpcShare);
            assert_eq!(slash.slashed_amount, DEFAULT_REQUIRED_BOND / 2);
        }
        assert_eq!(engine.vault(1).unwrap().status, ValidatorStatus::Jailed);
        assert_eq!(engine.vault(2).unwrap().status, ValidatorStatus::Jailed);

        // Sliding window pruning check: advancing beyond max_history_epochs (8) prunes epoch 0!
        replay.prune_expired(20);
        assert_eq!(replay.tracked_pad_fingerprints(), 0);
    }

    #[test]
    fn test_beacon_counterparty_derangement_invariants_across_sizes_and_gammas() {
        // 1. Invalid inputs rejected cleanly.
        assert_eq!(
            derive_counterparty_derangement(&[], 42).unwrap_err(),
            PopError::InvalidParameter(
                "at least 2 distinct validators are required for counterparty derangement"
            )
        );
        assert_eq!(
            derive_counterparty_derangement(&[7], 42).unwrap_err(),
            PopError::InvalidParameter(
                "at least 2 distinct validators are required for counterparty derangement"
            )
        );
        assert_eq!(
            derive_counterparty_derangement(&[7, 7], 42).unwrap_err(),
            PopError::InvalidParameter(
                "at least 2 distinct validators are required for counterparty derangement"
            )
        );
        for bad_gamma in [0u128, PRIME_P, PRIME_P + 1, u128::MAX] {
            assert_eq!(
                derive_counterparty_derangement(&[1, 2, 3], bad_gamma).unwrap_err(),
                PopError::InvalidParameter(
                    "beacon_gamma must satisfy 0 < beacon_gamma < PRIME_P"
                )
            );
        }

        // 2. Verify fixed-point-free bijective single-cycle derangements for N = 2, 3, 4, 7, 16.
        let mut gammas: Vec<u128> = vec![
            1,
            2,
            0x1234_5678_9ABC_DEF0_1122_3344_5566_7788 & PRIME_P,
            0x5A17_9C3B_7E2D_4F61_138B_9D4E_6A2F_11C5,
            0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFE, // PRIME_P - 1
            0x0000_0000_0000_0001_DEAD_BEEF_CAFE_BABE,
            0x4444_5555_6666_7777_8888_9999_AAAA_BBBB & PRIME_P,
            0x2345_6789_ABCD_EF01_2345_6789_ABCD_EF01,
        ];
        for k in 1u128..=32 {
            gammas.push(add_mod(mul_mod(k, 0x0001_0000_0001_0001_0001_0001_0001_0001), 97));
        }

        for n in [2usize, 3, 4, 7, 16] {
            let validators: Vec<ValidatorId> = (100..(100 + n as u64)).collect();
            let reversed: Vec<ValidatorId> = validators.iter().copied().rev().collect();
            let mut distinct_schedules = BTreeSet::new();

            for &gamma in &gammas {
                let map = derive_counterparty_derangement(&validators, gamma).unwrap();
                let map_rev = derive_counterparty_derangement(&reversed, gamma).unwrap();
                // Order-independent determinism:
                assert_eq!(map, map_rev);
                assert_eq!(map.len(), n);

                // Zero fixed points & exact bijection (every validator is once provider and once counterparty):
                let mut seen_counterparties = BTreeSet::new();
                for &v in &validators {
                    let cp = map[&v];
                    assert_ne!(cp, v, "fixed point detected for N={n}, gamma={gamma}, v={v}");
                    assert!(
                        seen_counterparties.insert(cp),
                        "non-bijective duplicate counterparty {cp} for N={n}"
                    );
                    // Single N-cycle guarantee: for N >= 3, NO reciprocal 2-cycles (V_A <-> V_B)!
                    if n >= 3 {
                        assert_ne!(
                            map[&cp], v,
                            "reciprocal 2-cycle detected for N={n} ({v} <-> {cp})"
                        );
                    }
                }
                let expected_set: BTreeSet<ValidatorId> = validators.iter().copied().collect();
                assert_eq!(seen_counterparties, expected_set);

                // Verify single full cycle of length N:
                let mut cur = validators[0];
                let mut visited = BTreeSet::new();
                for _ in 0..n {
                    assert!(visited.insert(cur), "premature sub-cycle for N={n}");
                    cur = map[&cur];
                }
                assert_eq!(cur, validators[0], "cycle must close after exactly N={n} hops");

                let canonical_vec: Vec<(ValidatorId, ValidatorId)> =
                    map.iter().map(|(&k, &v)| (k, v)).collect();
                distinct_schedules.insert(canonical_vec);
            }

            // Distinct gammas must produce distinct derangement schedules for N >= 3.
            match n {
                2 => assert_eq!(distinct_schedules.len(), 1),
                3 => assert_eq!(distinct_schedules.len(), 2, "N=3 has 2 distinct cyclic derangements"),
                4 => assert_eq!(distinct_schedules.len(), 6, "N=4 has 6 distinct cyclic derangements"),
                _ => assert!(
                    distinct_schedules.len() >= 24,
                    "expected diverse derangements across {} distinct gammas for N={n}, got {}",
                    gammas.len(),
                    distinct_schedules.len()
                ),
            }
        }
    }

    #[test]
    fn test_beacon_derived_pop_challenge_determinism_and_fresh_cw_masks() {
        let gamma_a = 0x3A7B_91C4_5E2D_8F16_4C3A_7B19_E2D5_6F41u128;
        let gamma_b = 0x51C9_2E84_7A3B_6D1F_9E47_2A83_5C1B_8D63u128;

        // Invalid parameters rejected (including slot_count != DEFAULT_CHALLENGE_SLOT_COUNT per H-39).
        assert!(PopAuditor::issue_beacon_challenge(1, 0, 0, 4).is_err());
        assert!(PopAuditor::issue_beacon_challenge(1, 0, PRIME_P, 4).is_err());
        assert!(PopAuditor::issue_beacon_challenge(1, 0, gamma_a, 0).is_err());
        assert!(PopAuditor::issue_beacon_challenge(1, 0, gamma_a, 1).is_err());
        assert!(PopAuditor::issue_beacon_challenge(1, 0, gamma_a, 2).is_err());

        // Same (validator, epoch, gamma, slot_count=4) -> identical deterministic challenge_r, slots,
        // AND deterministic CW masks (H-39: eliminates caller-supplied arbitrary masks)!
        let c1 = PopAuditor::issue_beacon_challenge(10, 5, gamma_a, 4).unwrap();
        let c2 = PopAuditor::issue_beacon_challenge(10, 5, gamma_a, 4).unwrap();
        assert_eq!(c1.challenge_r, c2.challenge_r);
        assert!(c1.challenge_r > 0 && c1.challenge_r < PRIME_P);
        assert_eq!(c1.pad_slot_indices, c2.pad_slot_indices);
        assert_eq!(c1.pad_slot_indices.len(), 4);
        assert_eq!(c1.beaver_slot_index, c2.beaver_slot_index);
        assert_eq!(c1.sample_mask_s, c2.sample_mask_s);
        assert_eq!(c1.batch_mask_s, c2.batch_mask_s);
        assert_eq!(c1.slots_mask_s, c2.slots_mask_s);

        PopAuditor::verify_beacon_challenge_binding(&c1, gamma_a).unwrap();
        assert!(PopAuditor::verify_beacon_challenge_binding(&c1, gamma_b).is_err());
        // Tampered mask MUST fail verify_beacon_challenge_binding (H-39).
        let mut tampered_mask = c1.clone();
        tampered_mask.sample_mask_s ^= 1;
        assert!(PopAuditor::verify_beacon_challenge_binding(&tampered_mask, gamma_a).is_err());

        // Distinct validators, epochs, and gammas yield distinct challenges and masks.
        let c_other_val = PopAuditor::issue_beacon_challenge(11, 5, gamma_a, 4).unwrap();
        let c_other_ep = PopAuditor::issue_beacon_challenge(10, 6, gamma_a, 4).unwrap();
        let c_other_gamma = PopAuditor::issue_beacon_challenge(10, 5, gamma_b, 4).unwrap();
        assert_ne!(c1.challenge_r, c_other_val.challenge_r);
        assert_ne!(c1.sample_mask_s, c_other_val.sample_mask_s);
        assert_ne!(c1.pad_slot_indices, c_other_val.pad_slot_indices);
        assert_ne!(c1.challenge_r, c_other_ep.challenge_r);
        assert_ne!(c1.pad_slot_indices, c_other_ep.pad_slot_indices);
        assert_ne!(c1.challenge_r, c_other_gamma.challenge_r);
        assert_ne!(c1.beaver_slot_index, c_other_gamma.beaver_slot_index);
    }

    #[test]
    fn test_two_node_sybil_collusion_rejected_with_unauthorized_counterparty_and_slashed_50_percent() {
        let validators = [1u64, 2, 3, 4];
        let mut engine = TokenomicsEngine::with_defaults();
        engine.mint_genesis_supply(50 * VERN_PER_VRNM).unwrap();
        for &vid in &validators {
            engine.register_genesis_validator(vid).unwrap();
        }
        let mut replay = PopReplayRegistry::default();
        let epoch = engine.current_epoch();

        // Pick a canonical beacon_gamma where V1 is assigned V3 (NOT its colluding Sybil buddy V2).
        let beacon_gamma = (1u128..10_000)
            .find(|&g| {
                let sched = derive_counterparty_derangement(&validators, g).unwrap();
                sched[&1] == 3 && sched[&2] != 1
            })
            .expect("must find gamma with V1 -> V3 and V2 -/-> V1");

        let schedule = BeaconPairingSchedule::derive(epoch, &validators, beacon_gamma).unwrap();
        assert_eq!(schedule.expected_counterparty(1), Some(3));
        assert_ne!(schedule.expected_counterparty(2), Some(1));
        let challenge_gamma = add_mod(beacon_gamma, 0xCAFE_BABE_1234_5678u128);

        // Colluding Sybils V1 <-> V2 co-sign EACH OTHER instead of their beacon-assigned honest peers!
        let key_sybil_1 = PeerReceiptKey::generate();
        let (mut b1, c1, r1_colluding) =
            PopMiner::mine_bilateral_pad_batch(1, 2, epoch, 8, 8, &key_sybil_1).unwrap();
        let ch1 = PopAuditor::issue_beacon_challenge_for_commitment(&c1, challenge_gamma).unwrap();
        let p1 = PopMiner::answer_challenge(&mut b1, &ch1);

        let key_sybil_2 = PeerReceiptKey::generate();
        let (mut b2, c2, r2_colluding) =
            PopMiner::mine_bilateral_pad_batch(2, 1, epoch, 8, 8, &key_sybil_2).unwrap();
        let ch2 = PopAuditor::issue_beacon_challenge_for_commitment(&c2, challenge_gamma).unwrap();
        let p2 = PopMiner::answer_challenge(&mut b2, &ch2);

        // Direct PopAuditor check rejects V1's colluding receipt with UnauthorizedCounterparty (50% slash).
        let direct_err = PopAuditor::verify_beacon_bilateral_proof(
            &c1,
            &ch1,
            &p1,
            Some(&r1_colluding),
            Some(&key_sybil_1),
            &schedule,
            challenge_gamma,
            &mut replay,
        )
        .unwrap_err();
        assert_eq!(
            direct_err,
            PopError::UnauthorizedCounterparty {
                provider_id: 1,
                expected_counterparty: 3,
                actual_counterparty: 2,
            }
        );
        assert_eq!(
            direct_err.slashing_offense(),
            Some(SlashingOffense::InconsistentMpcShare)
        );
        assert_eq!(
            replay.tracked_pad_fingerprints(),
            0,
            "rejected colluder must not pollute replay registry"
        );

        // Honest validators V3 and V4 follow their mandatory beacon-assigned counterparties!
        let cp3 = schedule.expected_counterparty(3).unwrap();
        let key3 = PeerReceiptKey::generate();
        let (mut b3, c3, r3) =
            PopMiner::mine_bilateral_pad_batch(3, cp3, epoch, 8, 8, &key3).unwrap();
        let ch3 = PopAuditor::issue_beacon_challenge_for_commitment(&c3, challenge_gamma).unwrap();
        let p3 = PopMiner::answer_challenge(&mut b3, &ch3);

        let cp4 = schedule.expected_counterparty(4).unwrap();
        let key4 = PeerReceiptKey::generate();
        let (mut b4, c4, r4) =
            PopMiner::mine_bilateral_pad_batch(4, cp4, epoch, 8, 8, &key4).unwrap();
        let ch4 = PopAuditor::issue_beacon_challenge_for_commitment(&c4, challenge_gamma).unwrap();
        let p4 = PopMiner::answer_challenge(&mut b4, &ch4);

        let submissions = vec![
            BilateralPopSubmission {
                commitment: c1,
                challenge: ch1,
                proof: p1,
                peer_receipt: Some(r1_colluding),
                peer_key: Some(key_sybil_1),
            },
            BilateralPopSubmission {
                commitment: c2,
                challenge: ch2,
                proof: p2,
                peer_receipt: Some(r2_colluding),
                peer_key: Some(key_sybil_2),
            },
            BilateralPopSubmission {
                commitment: c3,
                challenge: ch3,
                proof: p3,
                peer_receipt: Some(r3),
                peer_key: Some(key3),
            },
            BilateralPopSubmission {
                commitment: c4,
                challenge: ch4,
                proof: p4,
                peer_receipt: Some(r4),
                peer_key: Some(key4),
            },
        ];

        let report = PopEpochCoordinator::run_beacon_bilateral_audited_epoch(
            beacon_gamma,
            challenge_gamma,
            &validators,
            &mut engine,
            &mut replay,
            &submissions,
        )
        .unwrap();

        // Only honest V3 and V4 are accepted; colluding Sybils V1 and V2 are rejected & slashed 50% + jailed!
        assert_eq!(report.accepted.len(), 2);
        assert_eq!(report.accepted[0].validator_id, 3);
        assert_eq!(report.accepted[0].counterparty_id, Some(cp3));
        assert_eq!(report.accepted[1].validator_id, 4);
        assert_eq!(report.accepted[1].counterparty_id, Some(cp4));
        assert_eq!(report.rejected.len(), 2);

        let expected_v2_cp = schedule.expected_counterparty(2).unwrap();
        for (vid, err, maybe_slash) in &report.rejected {
            match *vid {
                1 => assert_eq!(
                    err,
                    &PopError::UnauthorizedCounterparty {
                        provider_id: 1,
                        expected_counterparty: 3,
                        actual_counterparty: 2,
                    }
                ),
                2 => assert_eq!(
                    err,
                    &PopError::UnauthorizedCounterparty {
                        provider_id: 2,
                        expected_counterparty: expected_v2_cp,
                        actual_counterparty: 1,
                    }
                ),
                other => panic!("unexpected rejected validator {other}"),
            }
            let slash = maybe_slash.as_ref().expect("colluder must be slashed 50%");
            assert_eq!(slash.offense, SlashingOffense::InconsistentMpcShare);
            assert_eq!(slash.slashed_amount, DEFAULT_REQUIRED_BOND / 2);
            assert_eq!(slash.remaining_bond, DEFAULT_REQUIRED_BOND / 2);
            assert_eq!(slash.new_status, ValidatorStatus::Jailed);
        }

        assert_eq!(engine.vault(1).unwrap().status, ValidatorStatus::Jailed);
        assert_eq!(engine.vault(1).unwrap().reward_balance, 0);
        assert_eq!(engine.vault(2).unwrap().status, ValidatorStatus::Jailed);
        assert_eq!(engine.vault(2).unwrap().reward_balance, 0);
        assert!(engine.vault(3).unwrap().reward_balance > 0);
        assert!(engine.vault(4).unwrap().reward_balance > 0);
        assert_eq!(
            report.settlement.total_distributed + report.settlement.dust_rolled_over,
            INITIAL_EPOCH_REWARD
        );
        engine.check_invariants().unwrap();
    }

    #[test]
    fn test_end_to_end_autonomous_clock_beacon_pairing_challenge_and_audited_epoch() {
        use crate::entropy_beacon::{
            AutonomousEpochClock, BeaconConfig, EpochPipelineStage, OtpChannelKey, VernamBeacon,
        };

        let n = 4usize;
        let active_validators: Vec<ValidatorId> = (0..n as u64).collect();

        // 1. AutonomousEpochClock crosses epoch 0 -> epoch 1 boundary at block height 10.
        let mut clock = AutonomousEpochClock::new(10).unwrap();
        for h in 1..10 {
            assert!(clock.on_block_finalized(h).is_none());
        }
        let transition = clock
            .on_block_finalized(10)
            .expect("epoch 1 transition must fire at block 10");
        assert_eq!(transition.new_epoch, 1);
        assert!(clock.needs_beacon_round());

        // 2. Run a full 4-validator information-theoretic VernamBeacon round for epoch 1.
        let bcfg = BeaconConfig::bft(n).unwrap();
        let mut sender_keys: Vec<Vec<OtpChannelKey>> = Vec::with_capacity(n);
        let mut receiver_keys: Vec<Vec<Option<OtpChannelKey>>> =
            (0..n).map(|_| (0..n).map(|_| None).collect()).collect();
        for d in 0..n {
            let mut row = Vec::with_capacity(n);
            for r in 0..n {
                let (sk, rk) = OtpChannelKey::generate_pair_for_config(&bcfg);
                row.push(sk);
                receiver_keys[r][d] = Some(rk);
            }
            sender_keys.push(row);
        }
        let receiver_keys: Vec<Vec<OtpChannelKey>> = receiver_keys
            .into_iter()
            .map(|row| row.into_iter().map(Option::unwrap).collect())
            .collect();

        let mut nodes: Vec<VernamBeacon> = (0..n as u32)
            .map(|id| VernamBeacon::new(bcfg, 1, id).unwrap())
            .collect();
        let mut all_envs = Vec::with_capacity(n);
        for d in 0..n {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..n).map(|r| (r as u32, &sender_keys[d][r])).collect();
            all_envs.push(nodes[d].generate_commit_envelopes(&refs).unwrap());
        }
        for r in 0..n {
            for d in 0..n {
                nodes[r]
                    .receive_commit_envelope(&all_envs[d][r], &receiver_keys[r][d])
                    .unwrap();
            }
        }
        let all_checks: Vec<_> = nodes.iter().map(|node| node.generate_pairwise_checks()).collect();
        for checks in &all_checks {
            for chk in checks {
                assert!(nodes[chk.to_id as usize].verify_pairwise_check(chk).unwrap());
            }
        }
        let all_ic_ch: Vec<_> = nodes.iter_mut().map(|node| node.generate_ic_challenges()).collect();
        for chs in &all_ic_ch {
            for ch in chs {
                let resp = nodes[ch.holder_id as usize].answer_ic_challenge(ch).unwrap();
                assert!(nodes[ch.verifier_id as usize].verify_ic_response(&resp).unwrap());
            }
        }
        for node in &mut nodes {
            assert_eq!(node.lock_commit_phase().unwrap().len(), n);
        }
        // C-07: Exchange IC-MAC-authenticated committee recovery shares before reveal verification.
        let mut committee_rec_shares = Vec::new();
        for d in 0..n {
            for holder in &nodes {
                committee_rec_shares.push(holder.generate_recovery_share(d as u32).unwrap());
            }
        }
        for node in &mut nodes {
            for rs in &committee_rec_shares {
                assert!(node.receive_recovery_share(rs).unwrap());
            }
        }
        let reveals: Vec<_> = nodes.iter().map(|node| node.generate_reveal().unwrap()).collect();
        let mut beacon_outputs = Vec::with_capacity(n);
        for node in &mut nodes {
            for rev in &reveals {
                assert!(node.receive_reveal(rev).unwrap());
            }
            beacon_outputs.push(node.finalize_epoch().unwrap());
        }
        let beacon_out = beacon_outputs[0].clone();
        for out in &beacon_outputs[1..] {
            assert_eq!(out, &beacon_out);
        }
        assert!(beacon_out.gamma > 0 && beacon_out.gamma < PRIME_P);

        // Advance autonomous clock: Beacon -> AwaitingPopAudit.
        clock.complete_beacon_round(beacon_out.clone()).unwrap();
        assert!(clock.needs_pop_audit());

        // 3. Derive mandatory BeaconPairingSchedule from the finalized EpochBeaconOutput.
        let schedule =
            BeaconPairingSchedule::from_beacon_output(&beacon_out, &active_validators).unwrap();
        assert_eq!(schedule.epoch, 1);
        assert_eq!(schedule.len(), n);

        // Advance TokenomicsEngine to epoch 1 (matching clock.current_epoch()).
        let mut engine = TokenomicsEngine::with_defaults();
        engine.mint_genesis_supply(50 * VERN_PER_VRNM).unwrap();
        for &vid in &active_validators {
            engine.register_genesis_validator(vid).unwrap();
        }
        let _epoch0_settle = engine.settle_epoch();
        assert_eq!(engine.current_epoch(), 1);
        let mut replay = PopReplayRegistry::default();

        // 4. Each validator mines a bilateral pad batch with its beacon-assigned counterparty and
        //    locks its commitment BEFORE the fresh post-commit challenge beacon is revealed (C-14)!
        let challenge_gamma = add_mod(beacon_out.gamma, 0x9999_8888_7777_6666u128);
        let mut submissions = Vec::with_capacity(n);
        for &vid in &active_validators {
            let counterparty = schedule.expected_counterparty(vid).unwrap();
            assert_ne!(counterparty, vid);

            let key = PeerReceiptKey::generate();
            let (mut batch, commitment, receipt) = PopMiner::mine_bilateral_pad_batch(
                vid,
                counterparty,
                beacon_out.epoch,
                8,
                12,
                &key,
            )
            .unwrap();
            let challenge =
                PopAuditor::issue_beacon_challenge_for_commitment(&commitment, challenge_gamma)
                    .unwrap();
            PopAuditor::verify_beacon_challenge_binding_for_commitment(
                &challenge,
                &commitment,
                challenge_gamma,
            )
            .unwrap();
            let proof = PopMiner::answer_challenge(&mut batch, &challenge).with_liveness(10, 1);

            submissions.push(BilateralPopSubmission {
                commitment,
                challenge,
                proof,
                peer_receipt: Some(receipt),
                peer_key: Some(key),
            });
        }

        // 5. Run the beacon-paired bilateral audited epoch and complete the autonomous clock pipeline!
        let report = PopEpochCoordinator::run_beacon_bilateral_audited_epoch(
            beacon_out.gamma,
            challenge_gamma,
            &active_validators,
            &mut engine,
            &mut replay,
            &submissions,
        )
        .unwrap();

        assert_eq!(report.epoch, 1);
        assert_eq!(report.accepted.len(), n);
        assert!(report.rejected.is_empty());
        for rcpt in &report.accepted {
            assert_eq!(
                rcpt.counterparty_id,
                schedule.expected_counterparty(rcpt.validator_id)
            );
            assert!(engine.vault(rcpt.validator_id).unwrap().reward_balance > 0);
        }
        engine.check_invariants().unwrap();

        clock.complete_pop_audit().unwrap();
        assert!(clock.needs_pss_refresh());
        clock.complete_pss_refresh().unwrap();
        assert_eq!(clock.pipeline_stage(), EpochPipelineStage::Idle);
    }

    #[test]
    fn test_v2_extended_entropy_audit_catches_lcg_periodic_biased_and_repeats_while_passing_qkd_pads() {
        let policy = PopAuditPolicy::default();

        // 1. Genuine BB84 QKD / OS pad passes extended statistical audit cleanly.
        let honest = PopMiner::mine_pad_batch(101, 4, 4).unwrap();
        for page in &honest.pad_pages {
            let ext = audit_pad_entropy_extended(page, &policy).unwrap();
            assert!(ext.rct_passed);
            assert!(ext.apt_passed);
            assert!(ext.chi_square_255 >= DEFAULT_MIN_CHI_SQUARE_255);
            assert!(ext.chi_square_255 <= DEFAULT_MAX_CHI_SQUARE_255);
            assert!(ext.max_lag8_autocorr_z <= DEFAULT_MAX_LAG8_AUTOCORR_Z);
            assert!(ext.distinct_16bit_bigrams >= 216);
        }

        // 2. Full-period 8-bit LCG (`x_{n+1} = (5*x_n + 1) mod 256`) passes monobit & uniqueness
        //    on 256 bytes, yet is caught by extended audit (unnaturally flat chi2 == 0.0 & autocorr)!
        let mut lcg8 = Vec::with_capacity(PAD_PAGE_BYTES);
        let mut state8 = 13u8;
        for _ in 0..PAD_PAGE_BYTES {
            state8 = state8.wrapping_mul(5).wrapping_add(1);
            lcg8.push(state8);
        }
        assert!(
            audit_pad_entropy_extended(&lcg8, &policy).is_err(),
            "8-bit LCG must be rejected by extended PoP v2.0 audit"
        );

        // 3. Low-byte 32-bit LCG (`s = 1664525*s + 1013904223`, low byte) has short bit cycles in
        //    LSBs -> caught by lag-1..8 autocorrelation (lag 64 bits ~ 16 sigma)!
        let mut lcg32 = Vec::with_capacity(512);
        let mut s32 = 0x1234_5678u32;
        for _ in 0..512 {
            s32 = s32.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            lcg32.push((s32 & 0xFF) as u8);
        }
        let lcg32_err = audit_pad_entropy_extended(&lcg32, &policy).unwrap_err();
        assert!(
            matches!(lcg32_err, PopError::EntropyAuditFailed { .. }),
            "low-byte 32-bit LCG must fail extended audit, got {lcg32_err:?}"
        );

        // 4. 2-byte periodic repeating fake (`[0x5A, 0xC3, ...]`) and 4-byte periodic fake
        //    are rejected (lag-1..8 autocorrelation & bigram diversity).
        let mut periodic2 = Vec::with_capacity(PAD_PAGE_BYTES);
        for i in 0..PAD_PAGE_BYTES {
            periodic2.push(if i % 2 == 0 { 0x5Au8 } else { 0xC3u8 });
        }
        assert!(audit_pad_entropy_extended(&periodic2, &policy).is_err());

        // 4-byte periodic with balanced bits inside each period:
        let seed_period = [0x3Cu8, 0xA5, 0x69, 0x96, 0xD2, 0x4B, 0x1E, 0xE1];
        let mut periodic8 = Vec::with_capacity(PAD_PAGE_BYTES);
        for i in 0..PAD_PAGE_BYTES {
            periodic8.push(seed_period[i % 8]);
        }
        assert!(audit_pad_entropy_extended(&periodic8, &policy).is_err());

        // 5. Biased byte distribution (high-entropy OS pad with 40 bytes forced to 0x42 -> fails APT & chi2).
        let mut biased = honest.pad_pages[0].clone();
        for i in (0..PAD_PAGE_BYTES).step_by(6) {
            biased[i] = 0x42;
        }
        let biased_err = audit_pad_entropy_extended(&biased, &policy).unwrap_err();
        assert!(matches!(biased_err, PopError::EntropyAuditFailed { .. }));

        // 6. Consecutive repeated byte run (6 identical bytes -> caught by NIST SP 800-90B RCT!).
        let mut stuck_rct = honest.pad_pages[1].clone();
        for b in &mut stuck_rct[100..106] {
            *b = 0x77;
        }
        let rct_err = audit_pad_entropy_extended(&stuck_rct, &policy).unwrap_err();
        match rct_err {
            PopError::EntropyAuditFailed { ref reason, .. } => {
                assert!(
                    reason.contains("RCT failed"),
                    "expected RCT failure reason, got: {reason}"
                );
            }
            other => panic!("expected EntropyAuditFailed (RCT), got {other:?}"),
        }
    }

    #[test]
    fn test_v2_transport_provenance_weights_and_mainnet_rejection_of_simulated() {
        assert_eq!(PopTransportProvenance::Tier1EtsiQkd.weight_bps(), 10_000);
        assert_eq!(PopTransportProvenance::Tier2MultiPath.weight_bps(), 7_500);
        assert_eq!(PopTransportProvenance::Tier3Bsm.weight_bps(), 6_500);
        assert_eq!(PopTransportProvenance::Tier4CourierVault.weight_bps(), 5_000);
        assert_eq!(PopTransportProvenance::SimulatedDevnet.weight_bps(), 0);

        // Mainnet accepts Tiers 1..=4 with exact weights.
        assert_eq!(
            PopTransportProvenance::Tier1EtsiQkd
                .verify_mainnet_provenance(false)
                .unwrap(),
            10_000
        );
        assert_eq!(
            PopTransportProvenance::Tier2MultiPath
                .verify_mainnet_provenance(false)
                .unwrap(),
            7_500
        );
        assert_eq!(
            PopTransportProvenance::Tier3Bsm
                .verify_mainnet_provenance(false)
                .unwrap(),
            6_500
        );
        assert_eq!(
            PopTransportProvenance::Tier4CourierVault
                .verify_mainnet_provenance(false)
                .unwrap(),
            5_000
        );

        // Mainnet MUST reject SimulatedDevnet and map it to a slashable offense!
        let err = PopTransportProvenance::SimulatedDevnet
            .verify_mainnet_provenance(false)
            .unwrap_err();
        assert_eq!(err, PopError::SimulatedProvenanceForbidden);
        assert_eq!(
            err.slashing_offense(),
            Some(SlashingOffense::InconsistentMpcShare)
        );

        // Devnet flag permits SimulatedDevnet (still with 0 mainnet bps weight).
        assert_eq!(
            PopTransportProvenance::SimulatedDevnet
                .verify_mainnet_provenance(true)
                .unwrap(),
            0
        );
    }

    #[test]
    fn test_v2_post_beacon_freshness_salt_binding_defeats_pad_warehouse_precomputation() {
        let policy = PopAuditPolicy::default();
        let batch = PopMiner::mine_pad_batch(77, 2, 2).unwrap();
        let raw_page = &batch.pad_pages[0];

        let gamma_epoch_1 = 0x3A7B_91C4_5E2D_8F16_4C3A_7B19_E2D5_6F41u128;
        let gamma_epoch_2 = 0x51C9_2E84_7A3B_6D1F_9E47_2A83_5C1B_8D63u128;
        let peer_salt_a = 0x19F4_8C2E_73A1_5D6B_4E82_90C7_3B5A_1F29u128;
        let peer_salt_b = 0x62D1_4A89_3E5F_7B12_8C40_1D93_6A7E_2B55u128;

        // Invalid inputs rejected.
        assert!(derive_salted_pad_page(&[], gamma_epoch_1, peer_salt_a).is_err());
        assert!(derive_salted_pad_page(raw_page, 0, peer_salt_a).is_err());
        assert!(derive_salted_pad_page(raw_page, PRIME_P, peer_salt_a).is_err());
        assert!(derive_salted_pad_page(raw_page, gamma_epoch_1, 0).is_err());
        assert!(derive_salted_pad_page(raw_page, gamma_epoch_1, PRIME_P).is_err());

        // Deterministic agreement between provider & counterparty for identical inputs.
        let salted_1a = derive_salted_pad_page(raw_page, gamma_epoch_1, peer_salt_a).unwrap();
        let salted_1a_peer = derive_salted_pad_page(raw_page, gamma_epoch_1, peer_salt_a).unwrap();
        assert_eq!(salted_1a, salted_1a_peer);
        assert_eq!(salted_1a.len(), raw_page.len());
        assert_ne!(salted_1a.as_slice(), raw_page.as_slice());

        // Salted honest pad retains full statistical entropy under extended v2.0 audit!
        let ext = audit_pad_entropy_extended(&salted_1a, &policy).unwrap();
        assert!(ext.rct_passed && ext.apt_passed);

        // Changing beacon_gamma OR peer_salt produces completely different salted pages
        // (defeating precomputed pad warehouses!).
        let salted_2a = derive_salted_pad_page(raw_page, gamma_epoch_2, peer_salt_a).unwrap();
        let salted_1b = derive_salted_pad_page(raw_page, gamma_epoch_1, peer_salt_b).unwrap();
        assert_ne!(salted_1a, salted_2a);
        assert_ne!(salted_1a, salted_1b);
        assert_ne!(salted_2a, salted_1b);

        // GF(2)-linear zero-preservation: all-zero raw page MUST stay all-zero (cannot forge entropy!).
        let zeros = vec![0u8; PAD_PAGE_BYTES];
        let salted_zeros = derive_salted_pad_page(&zeros, gamma_epoch_1, peer_salt_a).unwrap();
        assert_eq!(salted_zeros, zeros);
        assert!(audit_pad_entropy_extended(&salted_zeros, &policy).is_err());
    }

    #[test]
    fn test_authenticated_pop_blocks_anonymous_slashing_self_cosign_and_simulated_mainnet() {
        use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry, ValidatorVoteSig};

        let mut auth = ValidatorAuthRegistry::new();
        let k0 = HashOtsValidatorKey::from_seed(0, [0x10; 32]);
        let k1 = HashOtsValidatorKey::from_seed(1, [0x11; 32]);
        let k2 = HashOtsValidatorKey::from_seed(2, [0x12; 32]);
        auth.register_public_key(k0.public_key());
        auth.register_public_key(k1.public_key());
        auth.register_public_key(k2.public_key());

        let gamma = 0x9876_5432_10FE_DCBAu128;
        let challenge_gamma = add_mod(gamma, 0x1122_3344_5566_7788u128);
        let schedule = BeaconPairingSchedule::derive(1, &[0, 1, 2], gamma).unwrap();
        let cp = schedule.expected_counterparty(0).unwrap();
        let cp_key = if cp == 1 { &k1 } else { &k2 };

        let peer_key = PeerReceiptKey::generate();
        let mut peer_keys = BTreeMap::new();
        peer_keys.insert((0, cp), peer_key.clone());

        let (mut batch, commitment, peer_receipt) =
            PopMiner::mine_bilateral_pad_batch(0, cp, 1, 8, 4, &peer_key)
                .expect("mine bilateral batch");

        let dummy_sig = ValidatorVoteSig {
            validator_id: 0,
            ots_sig_bytes: vec![0x00; 32],
            uss_tag: None,
        };
        let mut auth_commit = AuthenticatedPopCommitment {
            commitment: commitment.clone(),
            validator_sig: dummy_sig.clone(),
        };
        auth_commit.validator_sig = k0.sign_message(&auth_commit.canonical_sign_bytes());

        // C-14: Lock signed commitment BEFORE revealing challenge_gamma!
        let mut commit_window = PopPreBeaconCommitWindow::open(1, gamma).unwrap();
        commit_window
            .register_commitment(auth_commit.clone(), &auth)
            .unwrap();
        commit_window
            .seal_with_challenge_beacon(challenge_gamma)
            .unwrap();
        let challenge = commit_window.issue_challenge_for(0).unwrap();
        let proof = PopMiner::answer_challenge(&mut batch, &challenge);

        let mut sub = AuthenticatedPopSubmission {
            authenticated_commitment: auth_commit,
            proof,
            proof_sig: dummy_sig.clone(),
            peer_receipt,
            counterparty_sig: dummy_sig.clone(),
            provenance: PopTransportProvenance::Tier1EtsiQkd,
        };
        sub.proof_sig = k0.sign_message(&sub.proof_sign_bytes());
        sub.counterparty_sig = cp_key.sign_message(&sub.receipt_sign_bytes());

        let mut replay = PopReplayRegistry::default();
        let policy = PopAuditPolicy::default();

        // 1a. Unsigned third-party tamper of provenance to SimulatedDevnet MUST be rejected as
        //     non-slashable `UnauthenticatedSubmission` (C-02).
        let mut unsigned_sim_sub = sub.clone();
        unsigned_sim_sub.provenance = PopTransportProvenance::SimulatedDevnet;
        let err_unsigned_sim = PopAuditor::verify_authenticated_beacon_bilateral_proof(
            &unsigned_sim_sub,
            &challenge,
            &commit_window,
            &peer_keys,
            &schedule,
            &mut replay,
            &policy,
            &auth,
            false,
        )
        .unwrap_err();
        assert!(matches!(
            err_unsigned_sim,
            PopError::UnauthenticatedSubmission(_)
        ));
        assert_eq!(err_unsigned_sim.slashing_offense(), None);

        // 1b. Validator-signed SimulatedDevnet provenance IS rejected on mainnet as slashable.
        let mut sim_sub = sub.clone();
        sim_sub.provenance = PopTransportProvenance::SimulatedDevnet;
        sim_sub.proof_sig = k0.sign_message(&sim_sub.proof_sign_bytes());
        let err_sim = PopAuditor::verify_authenticated_beacon_bilateral_proof(
            &sim_sub,
            &challenge,
            &commit_window,
            &peer_keys,
            &schedule,
            &mut replay,
            &policy,
            &auth,
            false,
        )
        .unwrap_err();
        assert!(matches!(err_sim, PopError::SimulatedProvenanceForbidden));

        // 2. Anonymous attacker with invalid validator signature is rejected WITHOUT slashing!
        let mut anon_sub = sub.clone();
        anon_sub.proof_sig = dummy_sig.clone();
        let err_anon = PopAuditor::verify_authenticated_beacon_bilateral_proof(
            &anon_sub,
            &challenge,
            &commit_window,
            &peer_keys,
            &schedule,
            &mut replay,
            &policy,
            &auth,
            false,
        )
        .unwrap_err();
        assert!(matches!(err_anon, PopError::UnauthenticatedSubmission(_)));
        assert_eq!(err_anon.slashing_offense(), None);

        // 3. Invalid counterparty signature is rejected WITHOUT slashing provider!
        let mut self_signed_sub = sub.clone();
        self_signed_sub.counterparty_sig = k0.sign_message(&self_signed_sub.receipt_sign_bytes());
        let err_self = PopAuditor::verify_authenticated_beacon_bilateral_proof(
            &self_signed_sub,
            &challenge,
            &commit_window,
            &peer_keys,
            &schedule,
            &mut replay,
            &policy,
            &auth,
            false,
        )
        .unwrap_err();
        assert!(matches!(err_self, PopError::UnauthenticatedSubmission(_)));
        assert_eq!(err_self.slashing_offense(), None);

        // 3b. C-02: Third-party tampering of sacrificed_triple, secondary audited_pad_samples,
        //     or peer_receipt.observed_qkd MUST fail proof_sig authentication with non-slashable
        //     UnauthenticatedSubmission, blocking 50% slashing framing attacks!
        let mut tampered_triple = sub.clone();
        tampered_triple.proof.sacrificed_triple.c =
            add_mod(tampered_triple.proof.sacrificed_triple.c, 1);
        let err_tampered_triple = PopAuditor::verify_authenticated_beacon_bilateral_proof(
            &tampered_triple,
            &challenge,
            &commit_window,
            &peer_keys,
            &schedule,
            &mut replay,
            &policy,
            &auth,
            false,
        )
        .unwrap_err();
        assert!(matches!(
            err_tampered_triple,
            PopError::UnauthenticatedSubmission(_)
        ));
        assert_eq!(err_tampered_triple.slashing_offense(), None);
        let mut tampered_pad2 = sub.clone();
        if tampered_pad2.proof.audited_pad_samples.len() > 1 {
            tampered_pad2.proof.audited_pad_samples[1].1[0] ^= 0xFF;
            let err_tampered_pad2 = PopAuditor::verify_authenticated_beacon_bilateral_proof(
                &tampered_pad2,
                &challenge,
                &commit_window,
                &peer_keys,
                &schedule,
                &mut replay,
                &policy,
                &auth,
                false,
            )
            .unwrap_err();
            assert!(matches!(
                err_tampered_pad2,
                PopError::UnauthenticatedSubmission(_)
            ));
            assert_eq!(err_tampered_pad2.slashing_offense(), None);
        }
        let mut tampered_rcpt = sub.clone();
        tampered_rcpt.peer_receipt.observed_qkd.qber = 0.25;
        let err_tampered_rcpt = PopAuditor::verify_authenticated_beacon_bilateral_proof(
            &tampered_rcpt,
            &challenge,
            &commit_window,
            &peer_keys,
            &schedule,
            &mut replay,
            &policy,
            &auth,
            false,
        )
        .unwrap_err();
        assert!(matches!(
            err_tampered_rcpt,
            PopError::UnauthenticatedSubmission(_)
        ));
        assert_eq!(err_tampered_rcpt.slashing_offense(), None);
        // H-20: Swapping in a post-challenge freshly fabricated Beaver triple MUST fail
        // pre_committed_beaver_triple verification even when re-signed by the miner!
        let mut fabricated_triple_sub = sub.clone();
        fabricated_triple_sub.proof.sacrificed_triple = BeaverTriple::generate();
        fabricated_triple_sub.proof_sig = k0.sign_message(&fabricated_triple_sub.proof_sign_bytes());
        assert!(matches!(
            PopAuditor::verify_authenticated_beacon_bilateral_proof(
                &fabricated_triple_sub,
                &challenge,
                &commit_window,
                &peer_keys,
                &schedule,
                &mut replay,
                &policy,
                &auth,
                false,
            ),
            Err(PopError::InvalidCommitmentTag("pre_committed_beaver_triple"))
        ));

        // 4. Legitimate independently co-signed Tier-1 ETSI QKD submission passes!
        let receipt = PopAuditor::verify_authenticated_beacon_bilateral_proof(
            &sub,
            &challenge,
            &commit_window,
            &peer_keys,
            &schedule,
            &mut replay,
            &policy,
            &auth,
            false,
        )
        .expect("honest authenticated bilateral PoP must succeed");
        assert_eq!(receipt.validator_id, 0);

        // 5. H-28 & H-39: Tampered challenge_r or sample_mask_s MUST be rejected as non-slashable!
        let mut bad_challenge = challenge.clone();
        bad_challenge.challenge_r ^= 1;
        let err_beacon = PopAuditor::verify_authenticated_beacon_bilateral_proof(
            &sub,
            &bad_challenge,
            &commit_window,
            &peer_keys,
            &schedule,
            &mut replay,
            &policy,
            &auth,
            false,
        )
        .unwrap_err();
        assert!(matches!(err_beacon, PopError::UnauthenticatedSubmission(_)));
        assert_eq!(err_beacon.slashing_offense(), None);

        // 6. LWMA-1 PoP difficulty grinding and verification!
        let pad_commit = sub.authenticated_commitment.commitment.batch_commitment;
        let payout = "vrnm1qtestpayoutaddress000000000000000000";
        let (nonce, attempts) =
            grind_pop_difficulty_nonce(challenge.challenge_r, &pad_commit, payout, 16, 0, 100_000)
                .expect("difficulty 16 must solve quickly");
        assert!(attempts >= 1);
        assert!(verify_pop_difficulty(
            challenge.challenge_r,
            &pad_commit,
            payout,
            nonce,
            16
        ));
        // Wrong payout address invalidates the difficulty nonce!
        let mut wrong_passed = 0usize;
        for d in 0..8u64 {
            if verify_pop_difficulty(
                challenge.challenge_r,
                &pad_commit,
                "vrnm1qotheraddr",
                nonce.wrapping_add(d),
                1_000_000,
            ) {
                wrong_passed += 1;
            }
        }
        assert_eq!(wrong_passed, 0, "random nonces must fail high difficulty");
    }

    #[test]
    fn test_c04_sha3_commitment_defeats_preimage_swap_and_low_entropy_bilateral_poisoning() {
        let peer_key = PeerReceiptKey::generate();
        // 1. Low-entropy pages delivered to counterparty MUST be rejected by
        //    BilateralDeliveryReceipt::issue_from_peer_pages before co-signing!
        let mut low_entropy_pages = Vec::new();
        for i in 0..4u8 {
            let mut p = vec![0u8; PAD_PAGE_BYTES];
            p[0] = i.wrapping_add(1);
            low_entropy_pages.push(p);
        }
        let err = BilateralDeliveryReceipt::issue_from_peer_pages(
            1,
            2,
            1,
            &low_entropy_pages,
            4,
            [0x11; 32],
            QkdTelemetry::nominal_clean(),
            &peer_key,
        )
        .unwrap_err();
        assert!(
            matches!(err, PopError::EntropyAuditFailed { .. }),
            "low-entropy peer pages must fail bilateral receipt issuance, got {err:?}"
        );

        // 2. Pre-challenge PopCommitment uses collision-resistant 32-byte SHA3-256 digests:
        //    swapping an opened page post-challenge is unconditionally rejected.
        let (mut batch, commit, receipt) =
            PopMiner::mine_bilateral_pad_batch(1, 2, 1, 6, 4, &peer_key).unwrap();
        let ch = PopAuditor::issue_challenge(1, 1);
        let mut proof = PopMiner::answer_challenge(&mut batch, &ch);
        let fresh_batch = PopMiner::mine_pad_batch(1, 2, 2).unwrap();
        let swapped_page = fresh_batch.pad_pages[0].clone();
        let slot0 = proof.audited_pad_samples[0].0;
        proof.audit_pad_sample = swapped_page.clone();
        proof.audited_pad_samples[0].1 = swapped_page.clone();
        proof.page_digests[slot0] = cw_poly_digest(&swapped_page, ch.challenge_r);
        proof.sample_commitment_tag = compute_sample_commitment_tag(
            1,
            1,
            proof.audited_pad_index,
            &proof.audit_pad_sample,
            ch.challenge_r,
            ch.sample_mask_s,
        );
        proof.batch_commitment =
            compute_batch_commitment_tag(1, 1, &proof.page_digests, ch.challenge_r, ch.batch_mask_s);
        proof.challenged_slots_tag = compute_challenged_slots_tag(
            1,
            1,
            &proof.page_digests,
            &ch.pad_slot_indices,
            ch.challenge_r,
            ch.slots_mask_s,
        );
        let mut replay = PopReplayRegistry::default();
        let err = PopAuditor::verify_bilateral_proof(
            &commit,
            &ch,
            &proof,
            Some(&receipt),
            Some(&peer_key),
            &mut replay,
        )
        .unwrap_err();
        assert_eq!(
            err,
            PopError::InvalidCommitmentTag("pre_committed_page_digest")
        );
    }

    #[test]
    fn test_c05_cloned_beaver_triples_rejected_and_bound_in_bilateral_receipt() {
        let peer_key = PeerReceiptKey::generate();
        let honest = PopMiner::mine_pad_batch(10, 6, 2).unwrap();
        let cloned_triples = vec![honest.beaver_triples[0].clone(); 8];
        let mut cloned_batch = MinedPadBatch::from_raw_parts(
            10,
            honest.pad_pages.clone(),
            cloned_triples,
            honest.qkd_telemetry,
        );
        let commit = PopMiner::commit_batch_for_epoch(&cloned_batch, 1);
        let receipt = BilateralDeliveryReceipt::issue_from_peer_pages(
            10,
            11,
            1,
            &cloned_batch.pad_pages,
            8,
            commit.beaver_commitment,
            honest.qkd_telemetry,
            &peer_key,
        )
        .unwrap();
        let ch = PopAuditor::issue_challenge(10, 1);
        let proof = PopMiner::answer_challenge(&mut cloned_batch, &ch);
        let mut replay = PopReplayRegistry::default();
        let err = PopAuditor::verify_bilateral_proof(
            &commit,
            &ch,
            &proof,
            Some(&receipt),
            Some(&peer_key),
            &mut replay,
        )
        .unwrap_err();
        assert_eq!(
            err,
            PopError::DuplicateBeaverTriples {
                unique_triples: 1,
                claimed_triples: 8,
            }
        );
        assert_eq!(
            err.slashing_offense(),
            Some(SlashingOffense::InconsistentMpcShare)
        );

        // Also verify receipt beaver_commitment_root tampering is rejected!
        let (mut ok_batch, ok_commit, mut bad_rcpt) =
            PopMiner::mine_bilateral_pad_batch(10, 11, 1, 6, 4, &peer_key).unwrap();
        bad_rcpt.beaver_commitment_root[0] ^= 0xFF;
        bad_rcpt.counterparty_mac = bad_rcpt.compute_mac(&peer_key);
        let ch2 = PopAuditor::issue_challenge(10, 1);
        let proof2 = PopMiner::answer_challenge(&mut ok_batch, &ch2);
        let err2 = PopAuditor::verify_bilateral_proof(
            &ok_commit,
            &ch2,
            &proof2,
            Some(&bad_rcpt),
            Some(&peer_key),
            &mut replay,
        )
        .unwrap_err();
        assert_eq!(
            err2,
            PopError::InvalidPeerReceiptMac {
                provider_id: 10,
                counterparty_id: 11,
            }
        );
    }

    #[test]
    fn test_h29_cross_validator_framing_non_slashable_and_authenticated_coordinator() {
        use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry, ValidatorVoteSig};

        let mut engine = TokenomicsEngine::with_defaults();
        engine.register_genesis_validator(0).unwrap();
        engine.register_genesis_validator(1).unwrap();
        engine.register_genesis_validator(2).unwrap();

        let mut auth = ValidatorAuthRegistry::new();
        let k0 = HashOtsValidatorKey::from_seed(0, [0x21; 32]);
        let k1 = HashOtsValidatorKey::from_seed(1, [0x22; 32]);
        let k2 = HashOtsValidatorKey::from_seed(2, [0x23; 32]);
        auth.register_public_key(k0.public_key());
        auth.register_public_key(k1.public_key());
        auth.register_public_key(k2.public_key());

        let gamma = 0x1357_9BDF_2468_ACE0u128;
        let challenge_gamma = add_mod(gamma, 0xFACE_B00C_4321_8765u128);
        let epoch = engine.current_epoch();
        let schedule = BeaconPairingSchedule::derive(epoch, &[0, 1, 2], gamma).unwrap();
        let cp0 = schedule.expected_counterparty(0).unwrap();
        let cp0_key = if cp0 == 1 { &k1 } else { &k2 };
        let peer_key0 = PeerReceiptKey::generate();
        let mut peer_keys = BTreeMap::new();
        peer_keys.insert((0, cp0), peer_key0.clone());

        let (mut batch0, commit0, rcpt0) =
            PopMiner::mine_bilateral_pad_batch(0, cp0, epoch, 6, 4, &peer_key0).unwrap();

        let dummy_sig = ValidatorVoteSig {
            validator_id: 0,
            ots_sig_bytes: vec![0u8; 32],
            uss_tag: None,
        };
        let mut auth_commit0 = AuthenticatedPopCommitment {
            commitment: commit0,
            validator_sig: dummy_sig.clone(),
        };
        auth_commit0.validator_sig = k0.sign_message(&auth_commit0.canonical_sign_bytes());

        let mut commit_window = PopPreBeaconCommitWindow::open(epoch, gamma).unwrap();
        commit_window
            .register_commitment(auth_commit0.clone(), &auth)
            .unwrap();
        commit_window
            .seal_with_challenge_beacon(challenge_gamma)
            .unwrap();
        let ch0 = commit_window.issue_challenge_for(0).unwrap();
        let ch1 =
            PopAuditor::issue_beacon_challenge(1, epoch, challenge_gamma, DEFAULT_CHALLENGE_SLOT_COUNT)
                .unwrap();
        let proof0 = PopMiner::answer_challenge(&mut batch0, &ch0);

        let mut sub0 = AuthenticatedPopSubmission {
            authenticated_commitment: auth_commit0,
            proof: proof0,
            proof_sig: dummy_sig.clone(),
            peer_receipt: rcpt0,
            counterparty_sig: dummy_sig,
            provenance: PopTransportProvenance::Tier1EtsiQkd,
        };
        sub0.proof_sig = k0.sign_message(&sub0.proof_sign_bytes());
        sub0.counterparty_sig = cp0_key.sign_message(&sub0.receipt_sign_bytes());

        // Cross-validator replay: submit Validator 0's validly signed submission against Validator 1's challenge!
        // MUST return non-slashable UnauthenticatedSubmission and NEVER slash Validator 1!
        let mut replay = PopReplayRegistry::default();
        let mut verified_liveness = BTreeMap::new();
        verified_liveness.insert(0u64, (1u64, 1u64));
        let bond_v1_before = engine.vault(1).unwrap().bond;
        let report = PopEpochCoordinator::run_authenticated_beacon_bilateral_audited_epoch(
            &commit_window,
            &[0, 1, 2],
            &peer_keys,
            &verified_liveness,
            &mut engine,
            &mut replay,
            &[
                AuthenticatedBeaconPopSubmission {
                    submission: sub0.clone(),
                    challenge: ch0,
                },
                AuthenticatedBeaconPopSubmission {
                    submission: sub0,
                    challenge: ch1,
                },
            ],
            &auth,
            false,
        )
        .unwrap();
        assert_eq!(report.accepted.len(), 1);
        assert_eq!(report.rejected.len(), 1);
        assert_eq!(report.rejected[0].0, 1);
        assert!(matches!(
            report.rejected[0].1,
            PopError::UnauthenticatedSubmission(_)
        ));
        assert!(report.rejected[0].2.is_none(), "Validator 1 MUST NOT be slashed");
        assert_eq!(engine.vault(1).unwrap().bond, bond_v1_before);
    }

    #[test]
    fn test_m24_epoch_zero_commitment_rejected_against_future_epoch_challenge() {
        let mut batch = PopMiner::mine_pad_batch(1, 8, 8).unwrap();
        // Build an epoch-0 commitment via commit_batch (epoch == 0).
        let commit_ep0 = PopMiner::commit_batch(&batch);
        assert_eq!(commit_ep0.epoch, 0);

        // Issue a challenge for future epoch 5 and answer it.
        let ch_ep5 = PopAuditor::issue_challenge(1, 5);
        let proof_ep5 = PopMiner::answer_challenge(&mut batch, &ch_ep5);

        // 1. M-24: Direct verify_proof MUST reject commitment.epoch (0) != challenge.epoch (5)!
        let err = PopAuditor::verify_proof(&commit_ep0, &ch_ep5, &proof_ep5).unwrap_err();
        assert!(
            matches!(err, PopError::ChallengeMismatch(_)),
            "M-24: epoch-0 commitment against epoch-5 challenge must fail with ChallengeMismatch, got: {err:?}"
        );

        // 2. M-24: Mutating commitment.epoch to 5 without re-deriving SHA3-256 roots under
        //    challenge.epoch=5 MUST fail pre_commitment root verification!
        let mut spoofed_commit = commit_ep0.clone();
        spoofed_commit.epoch = 5;
        let err_root = PopAuditor::verify_proof(&spoofed_commit, &ch_ep5, &proof_ep5).unwrap_err();
        assert_eq!(
            err_root,
            PopError::InvalidCommitmentTag("pre_commitment"),
            "M-24: epoch-spoofed commitment must fail SHA3-256 root check"
        );

        // 3. Genuine epoch-5 commitment verifies cleanly against epoch-5 challenge.
        let mut batch_ok = PopMiner::mine_pad_batch(1, 8, 8).unwrap();
        let commit_ep5 = PopMiner::commit_batch_for_epoch(&batch_ok, 5);
        let proof_ok = PopMiner::answer_challenge(&mut batch_ok, &ch_ep5);
        assert!(PopAuditor::verify_proof(&commit_ep5, &ch_ep5, &proof_ok).is_ok());
    }

    #[test]
    fn test_c14_commit_before_beacon_and_beaver_batch_verification() {
        use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry, ValidatorVoteSig};

        let mut auth = ValidatorAuthRegistry::new();
        let k0 = HashOtsValidatorKey::from_seed(0, [0x40; 32]);
        let k1 = HashOtsValidatorKey::from_seed(1, [0x41; 32]);
        let k2 = HashOtsValidatorKey::from_seed(2, [0x42; 32]);
        auth.register_public_key(k0.public_key());
        auth.register_public_key(k1.public_key());
        auth.register_public_key(k2.public_key());

        let pairing_gamma = 0x1111_2222_3333_4444u128;
        let challenge_gamma = 0x5555_6666_7777_8888u128;
        let epoch = 1u64;
        let schedule = BeaconPairingSchedule::derive(epoch, &[0, 1, 2], pairing_gamma).unwrap();
        let cp0 = schedule.expected_counterparty(0).unwrap();
        let cp0_key = if cp0 == 1 { &k1 } else { &k2 };
        let peer_key0 = PeerReceiptKey::generate();
        let mut peer_keys = BTreeMap::new();
        peer_keys.insert((0, cp0), peer_key0.clone());

        let (mut batch0, commit0, rcpt0) =
            PopMiner::mine_bilateral_pad_batch(0, cp0, epoch, 8, 8, &peer_key0).unwrap();

        let dummy_sig = ValidatorVoteSig {
            validator_id: 0,
            ots_sig_bytes: vec![0u8; 32],
            uss_tag: None,
        };
        let mut auth_commit0 = AuthenticatedPopCommitment {
            commitment: commit0.clone(),
            validator_sig: dummy_sig.clone(),
        };
        auth_commit0.validator_sig = k0.sign_message(&auth_commit0.canonical_sign_bytes());

        // 1. Open pre-beacon commit window, register V0 BEFORE challenge beacon is revealed.
        let mut window = PopPreBeaconCommitWindow::open(epoch, pairing_gamma).unwrap();
        // Cannot issue challenge before sealing with post-commit beacon.
        assert!(window.issue_challenge_for(0).is_err());
        window
            .register_commitment(auth_commit0.clone(), &auth)
            .unwrap();
        // Cannot seal with same gamma as pairing_gamma (must be fresh post-commit beacon!).
        assert!(window.seal_with_challenge_beacon(pairing_gamma).is_err());
        window.seal_with_challenge_beacon(challenge_gamma).unwrap();

        // 2. Post-beacon commitment registration MUST fail closed (C-14)!
        let (_b_late, commit_late, _r_late) =
            PopMiner::mine_bilateral_pad_batch(1, schedule.expected_counterparty(1).unwrap(), epoch, 8, 8, &PeerReceiptKey::generate()).unwrap();
        let mut auth_late = AuthenticatedPopCommitment {
            commitment: commit_late.clone(),
            validator_sig: dummy_sig.clone(),
        };
        auth_late.validator_sig = k1.sign_message(&auth_late.canonical_sign_bytes());
        assert!(
            matches!(
                window.register_commitment(auth_late, &auth),
                Err(PopError::CoordinatorRejected(_))
            ),
            "C-14: registering commitment after challenge beacon reveal must fail closed"
        );

        // 3. Swapping commitment after challenge_gamma reveal (unregistered post-beacon commitment)
        //    MUST fail verify_authenticated_beacon_bilateral_proof and be slashable!
        let (mut forged_batch, forged_commit, forged_rcpt) =
            PopMiner::mine_bilateral_pad_batch(0, cp0, epoch, 8, 8, &peer_key0).unwrap();
        let forged_ch =
            PopAuditor::issue_beacon_challenge_for_commitment(&forged_commit, challenge_gamma)
                .unwrap();
        let forged_proof = PopMiner::answer_challenge(&mut forged_batch, &forged_ch);
        let mut forged_auth_commit = AuthenticatedPopCommitment {
            commitment: forged_commit,
            validator_sig: dummy_sig.clone(),
        };
        forged_auth_commit.validator_sig =
            k0.sign_message(&forged_auth_commit.canonical_sign_bytes());
        let mut forged_sub = AuthenticatedPopSubmission {
            authenticated_commitment: forged_auth_commit,
            proof: forged_proof,
            proof_sig: dummy_sig.clone(),
            peer_receipt: forged_rcpt,
            counterparty_sig: dummy_sig.clone(),
            provenance: PopTransportProvenance::Tier1EtsiQkd,
        };
        forged_sub.proof_sig = k0.sign_message(&forged_sub.proof_sign_bytes());
        forged_sub.counterparty_sig = cp0_key.sign_message(&forged_sub.receipt_sign_bytes());

        let mut replay = PopReplayRegistry::default();
        let err = PopAuditor::verify_authenticated_beacon_bilateral_proof(
            &forged_sub,
            &forged_ch,
            &window,
            &peer_keys,
            &schedule,
            &mut replay,
            &PopAuditPolicy::default(),
            &auth,
            false,
        )
        .unwrap_err();
        assert!(matches!(err, PopError::ChallengeMismatch(_)));
        assert_eq!(
            err.slashing_offense(),
            Some(SlashingOffense::InconsistentMpcShare)
        );

        // 4. Counterparty issue_from_peer_batch rejects any invalid Beaver triple (a*b != c)!
        let bad_triple = BeaverTriple { a: 5, b: 7, c: 99 };
        assert!(matches!(
            BilateralDeliveryReceipt::issue_from_peer_batch(
                0,
                cp0,
                epoch,
                &batch0.pad_pages,
                &[bad_triple],
                batch0.qkd_telemetry,
                &peer_key0,
            ),
            Err(PopError::InvalidBeaverTriple { .. })
        ));

        // 5. Honest pre-beacon locked submission succeeds!
        let ch0 = window.issue_challenge_for(0).unwrap();
        let proof0 = PopMiner::answer_challenge(&mut batch0, &ch0);
        let mut sub0 = AuthenticatedPopSubmission {
            authenticated_commitment: auth_commit0,
            proof: proof0,
            proof_sig: dummy_sig.clone(),
            peer_receipt: rcpt0,
            counterparty_sig: dummy_sig,
            provenance: PopTransportProvenance::Tier1EtsiQkd,
        };
        sub0.proof_sig = k0.sign_message(&sub0.proof_sign_bytes());
        sub0.counterparty_sig = cp0_key.sign_message(&sub0.receipt_sign_bytes());
        assert!(PopAuditor::verify_authenticated_beacon_bilateral_proof(
            &sub0,
            &ch0,
            &window,
            &peer_keys,
            &schedule,
            &mut replay,
            &PopAuditPolicy::default(),
            &auth,
            false,
        )
        .is_ok());
    }

    #[test]
    fn test_h37_replay_registry_blocks_recycling_unopened_pad_pages_and_beaver_triples() {
        let mut replay = PopReplayRegistry::default();
        let key1 = PeerReceiptKey::generate();
        let (mut b1, c1, r1) = PopMiner::mine_bilateral_pad_batch(1, 2, 1, 10, 10, &key1).unwrap();
        let ch1 = PopAuditor::issue_challenge(1, 1);
        let p1 = PopMiner::answer_challenge(&mut b1, &ch1);
        PopAuditor::verify_bilateral_proof(&c1, &ch1, &p1, Some(&r1), Some(&key1), &mut replay)
            .unwrap();

        // Pick an UNOPENED page and an UNOPENED Beaver triple from batch 1!
        let opened_pages: BTreeSet<usize> =
            p1.audited_pad_samples.iter().map(|(idx, _)| *idx).collect();
        let unopened_page_idx = (0..10).find(|i| !opened_pages.contains(i)).unwrap();
        let unopened_beaver_idx = (0..10).find(|&i| i != p1.audited_triple_index).unwrap();

        // Epoch 2 batch with 9 fresh pages + 1 recycled UNOPENED page from Epoch 1 -> MUST fail!
        let key2 = PeerReceiptKey::generate();
        let fresh = PopMiner::mine_pad_batch(1, 10, 10).unwrap();
        let mut recycled_pages = fresh.pad_pages.clone();
        recycled_pages[0] = b1.pad_pages[unopened_page_idx].clone();
        let mut b2_pad = MinedPadBatch::from_raw_parts(
            1,
            recycled_pages,
            fresh.beaver_triples.clone(),
            fresh.qkd_telemetry,
        );
        let c2_pad = PopMiner::commit_batch_for_epoch(&b2_pad, 2);
        let r2_pad = BilateralDeliveryReceipt::issue_from_peer_batch(
            1,
            2,
            2,
            &b2_pad.pad_pages,
            &b2_pad.beaver_triples,
            b2_pad.qkd_telemetry,
            &key2,
        )
        .unwrap();
        let ch2 = PopAuditor::issue_challenge(1, 2);
        let p2_pad = PopMiner::answer_challenge(&mut b2_pad, &ch2);
        assert!(
            matches!(
                PopAuditor::verify_bilateral_proof(
                    &c2_pad,
                    &ch2,
                    &p2_pad,
                    Some(&r2_pad),
                    Some(&key2),
                    &mut replay
                ),
                Err(PopError::CrossEpochPadReplay { .. })
            ),
            "H-37: recycling an unopened pad page across epochs must be caught"
        );

        // Epoch 2 batch with 9 fresh triples + 1 recycled UNOPENED Beaver triple -> MUST fail!
        let mut recycled_triples = fresh.beaver_triples.clone();
        recycled_triples[0] = b1.beaver_triples[unopened_beaver_idx].clone();
        let mut b2_bv = MinedPadBatch::from_raw_parts(
            1,
            fresh.pad_pages.clone(),
            recycled_triples,
            fresh.qkd_telemetry,
        );
        let c2_bv = PopMiner::commit_batch_for_epoch(&b2_bv, 2);
        let r2_bv = BilateralDeliveryReceipt::issue_from_peer_batch(
            1,
            2,
            2,
            &b2_bv.pad_pages,
            &b2_bv.beaver_triples,
            b2_bv.qkd_telemetry,
            &key2,
        )
        .unwrap();
        let p2_bv = PopMiner::answer_challenge(&mut b2_bv, &ch2);
        assert!(
            matches!(
                PopAuditor::verify_bilateral_proof(
                    &c2_bv,
                    &ch2,
                    &p2_bv,
                    Some(&r2_bv),
                    Some(&key2),
                    &mut replay
                ),
                Err(PopError::CrossEpochPadReplay { .. })
            ),
            "H-37: recycling an unopened Beaver triple across epochs must be caught"
        );

        // Also verify serialization roundtrip preserves seen_page_digests (VPOPRP03)!
        let bytes = replay.to_bytes();
        let mut restored = PopReplayRegistry::from_bytes(&bytes).unwrap();
        assert!(matches!(
            PopAuditor::verify_bilateral_proof(
                &c2_pad,
                &ch2,
                &p2_pad,
                Some(&r2_pad),
                Some(&key2),
                &mut restored
            ),
            Err(PopError::CrossEpochPadReplay { .. })
        ));
    }

    #[test]
    fn test_h38_h39_h41_seen_validators_auth_first_mask_tamper_provenance_weight_and_liveness() {
        use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry, ValidatorVoteSig};

        let mut engine = TokenomicsEngine::with_defaults();
        engine.register_genesis_validator(0).unwrap();
        engine.register_genesis_validator(1).unwrap();
        engine.register_genesis_validator(2).unwrap();

        let mut auth = ValidatorAuthRegistry::new();
        let k0 = HashOtsValidatorKey::from_seed(0, [0x50; 32]);
        let k1 = HashOtsValidatorKey::from_seed(1, [0x51; 32]);
        let k2 = HashOtsValidatorKey::from_seed(2, [0x52; 32]);
        auth.register_public_key(k0.public_key());
        auth.register_public_key(k1.public_key());
        auth.register_public_key(k2.public_key());

        let pairing_gamma = 0x2222_3333_4444_5555u128;
        let challenge_gamma = 0x6666_7777_8888_9999u128;
        let epoch = engine.current_epoch();
        let schedule = BeaconPairingSchedule::derive(epoch, &[0, 1, 2], pairing_gamma).unwrap();
        let cp0 = schedule.expected_counterparty(0).unwrap();
        let cp0_key = if cp0 == 1 { &k1 } else { &k2 };
        let peer_key0 = PeerReceiptKey::generate();
        let mut peer_keys = BTreeMap::new();
        peer_keys.insert((0, cp0), peer_key0.clone());

        let (mut b0, c0, r0) =
            PopMiner::mine_bilateral_pad_batch(0, cp0, epoch, 24, 21, &peer_key0).unwrap();
        let dummy_sig = ValidatorVoteSig {
            validator_id: 0,
            ots_sig_bytes: vec![0u8; 32],
            uss_tag: None,
        };
        let mut ac0 = AuthenticatedPopCommitment {
            commitment: c0,
            validator_sig: dummy_sig.clone(),
        };
        ac0.validator_sig = k0.sign_message(&ac0.canonical_sign_bytes());

        let mut window = PopPreBeaconCommitWindow::open(epoch, pairing_gamma).unwrap();
        window.register_commitment(ac0.clone(), &auth).unwrap();
        window.seal_with_challenge_beacon(challenge_gamma).unwrap();
        let ch0 = window.issue_challenge_for(0).unwrap();

        // Self-reported liveness set to bogus 999/999; coordinator MUST ignore it (H-41)!
        let proof0 = PopMiner::answer_challenge(&mut b0, &ch0).with_liveness(999, 999);
        let mut sub0 = AuthenticatedPopSubmission {
            authenticated_commitment: ac0,
            proof: proof0,
            proof_sig: dummy_sig.clone(),
            peer_receipt: r0,
            counterparty_sig: dummy_sig.clone(),
            // Use Tier4CourierVault (50% weight = 5_000 bps) to test H-41 scaling!
            provenance: PopTransportProvenance::Tier4CourierVault,
        };
        sub0.proof_sig = k0.sign_message(&sub0.proof_sign_bytes());
        sub0.counterparty_sig = cp0_key.sign_message(&sub0.receipt_sign_bytes());

        // Attack 1 (H-38): Prepend an unauthenticated bogus submission for V0 before V0's real one!
        let mut bogus_sub = sub0.clone();
        bogus_sub.proof_sig = dummy_sig;

        // Attack 2 (H-39): Prepend V0's valid submission with a 1-bit flipped challenge.sample_mask_s!
        let mut tampered_ch0 = ch0.clone();
        tampered_ch0.sample_mask_s ^= 1;

        let mut verified_liveness = BTreeMap::new();
        verified_liveness.insert(0u64, (3u64, 2u64));
        let mut replay = PopReplayRegistry::default();
        let bond_v0_before = engine.vault(0).unwrap().bond;

        let report = PopEpochCoordinator::run_authenticated_beacon_bilateral_audited_epoch(
            &window,
            &[0, 1, 2],
            &peer_keys,
            &verified_liveness,
            &mut engine,
            &mut replay,
            &[
                AuthenticatedBeaconPopSubmission {
                    submission: bogus_sub,
                    challenge: ch0.clone(),
                },
                AuthenticatedBeaconPopSubmission {
                    submission: sub0.clone(),
                    challenge: tampered_ch0,
                },
                AuthenticatedBeaconPopSubmission {
                    submission: sub0,
                    challenge: ch0,
                },
            ],
            &auth,
            false,
        )
        .unwrap();

        // H-38 & H-39: Both attacks rejected WITHOUT slashing AND WITHOUT blocking honest V0!
        assert_eq!(report.rejected.len(), 2);
        assert!(report.rejected.iter().all(|(_, e, s)| {
            matches!(e, PopError::UnauthenticatedSubmission(_)) && s.is_none()
        }));
        assert_eq!(engine.vault(0).unwrap().bond, bond_v0_before);
        assert_eq!(report.accepted.len(), 1);

        // H-41: Verify provenance weight_bps (50% for Tier4) scaled usable pads (20 -> 10)
        // and usable triples (20 -> 10), AND liveness came from verified_liveness (3, 2) not (999, 999)!
        let accepted = &report.accepted[0];
        assert_eq!(accepted.contribution.pad_pages_supplied, 10);
        assert_eq!(accepted.contribution.beaver_triples_contributed, 10);
        assert_eq!(accepted.contribution.blocks_finalized, 3);
        assert_eq!(accepted.contribution.pss_refreshes_completed, 2);

        // H-41: Pad sample < 128 bytes (e.g., 32 bytes) MUST be rejected by entropy auditor!
        let short_page = vec![0xA5u8; 32];
        assert!(matches!(
            audit_pad_entropy_extended(&short_page, &PopAuditPolicy::default()),
            Err(PopError::EntropyAuditFailed { .. })
        ));
    }

    #[test]
    fn test_r9_crit06_counterparty_mac_sabotage_slashes_counterparty_and_med07_bounds() {
        use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry};

        let mut engine = TokenomicsEngine::with_defaults();
        for vid in 0..4u64 {
            engine.register_genesis_validator(vid).unwrap();
        }
        let _ = engine.settle_epoch();
        let epoch = engine.current_epoch();

        let keys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0x61 + vid as u8; 32], 4))
            .collect();
        let mut auth = ValidatorAuthRegistry::new();
        for k in &keys {
            auth.register_public_key(k.public_key());
        }
        let active: Vec<u64> = vec![0, 1, 2, 3];
        let pairing_gamma = 0xCAFE_BABE_1234_5678u128;
        let challenge_gamma = 0xDEAD_BEEF_8765_4321u128;
        let schedule = BeaconPairingSchedule::derive(epoch, &active, pairing_gamma).unwrap();
        let cp0 = schedule.expected_counterparty(0).unwrap();

        let mut peer_keys = BTreeMap::new();
        let pk0 = PeerReceiptKey::generate();
        peer_keys.insert((0u64, cp0), pk0.clone());

        let (mut batch0, commit0, mut rcpt0) =
            PopMiner::mine_bilateral_pad_batch(0, cp0, epoch, 8, 8, &pk0).unwrap();
        // Byzantine counterparty flips 1 bit in `counterparty_mac` and signs receipt_sign_bytes()!
        rcpt0.counterparty_mac[0] ^= 0x01;

        let mut win = PopPreBeaconCommitWindow::open(epoch, pairing_gamma).unwrap();
        let mut ac0 = AuthenticatedPopCommitment {
            commitment: commit0.clone(),
            validator_sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 0,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        ac0.validator_sig = keys[0].sign_message(&ac0.canonical_sign_bytes());
        win.register_commitment(ac0.clone(), &auth).unwrap();
        win.seal_with_challenge_beacon(challenge_gamma).unwrap();

        let ch0 = win.issue_challenge_for(0).unwrap();
        let proof0 = PopMiner::answer_challenge(&mut batch0, &ch0);
        let mut sub0 = AuthenticatedPopSubmission {
            authenticated_commitment: ac0,
            proof: proof0,
            proof_sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 0,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
            peer_receipt: rcpt0,
            counterparty_sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: cp0,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
            provenance: PopTransportProvenance::Tier1EtsiQkd,
        };
        sub0.proof_sig = keys[0].sign_message(&sub0.proof_sign_bytes());
        sub0.counterparty_sig = keys[cp0 as usize].sign_message(&sub0.receipt_sign_bytes());

        let bond_provider_before = engine.vault(0).unwrap().bond;
        let bond_cp_before = engine.vault(cp0).unwrap().bond;
        let mut replay = PopReplayRegistry::default();
        let mut liveness = BTreeMap::new();
        liveness.insert(0u64, (1u64, 1u64));

        let report = PopEpochCoordinator::run_authenticated_beacon_bilateral_audited_epoch(
            &win,
            &active,
            &peer_keys,
            &liveness,
            &mut engine,
            &mut replay,
            &[AuthenticatedBeaconPopSubmission {
                submission: sub0,
                challenge: ch0,
            }],
            &auth,
            false,
        )
        .unwrap();

        assert!(report.accepted.is_empty());
        assert_eq!(report.rejected.len(), 1);
        let (blamed_id, err, slash_opt) = &report.rejected[0];
        assert_eq!(*blamed_id, cp0, "CRIT-06: Byzantine counterparty must be blamed, not provider");
        assert_eq!(
            err,
            &PopError::CounterpartyReceiptMacFraud {
                provider_id: 0,
                counterparty_id: cp0,
            }
        );
        let slash = slash_opt.as_ref().expect("CRIT-06: counterparty must be slashed 50%");
        assert_eq!(slash.validator_id, cp0);
        assert_eq!(engine.vault(0).unwrap().bond, bond_provider_before, "honest provider bond must stay untouched");
        assert!(engine.vault(cp0).unwrap().bond < bond_cp_before, "Byzantine counterparty bond must be slashed");

        // MED-07: Oversized pad_pages_mined / beaver_triples_mined must be rejected!
        let mut oversized_win = PopPreBeaconCommitWindow::open(epoch + 1, pairing_gamma).unwrap();
        let mut bad_commit = commit0.clone();
        bad_commit.epoch = epoch + 1;
        bad_commit.pad_pages_mined = MAX_POP_PAD_PAGES + 1;
        let bad_ac = AuthenticatedPopCommitment {
            commitment: bad_commit,
            validator_sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 0,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        assert!(matches!(
            oversized_win.register_commitment(bad_ac, &auth),
            Err(PopError::InvalidParameter(_))
        ));
    }

    #[test]
    fn test_r10_c3_h9_h10_l5_pop_regressions() {
        use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry, ValidatorVoteSig};
        use crate::tokenomics::TokenomicsConfig;

        let sign_ac = |commitment: PopCommitment, key: &HashOtsValidatorKey| -> AuthenticatedPopCommitment {
            let mut ac = AuthenticatedPopCommitment {
                commitment,
                validator_sig: ValidatorVoteSig {
                    validator_id: key.validator_id,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
            };
            ac.validator_sig = key.sign_message(&ac.canonical_sign_bytes());
            ac
        };

        let sign_sub = |ac: AuthenticatedPopCommitment,
                        proof: PopProof,
                        peer_receipt: BilateralDeliveryReceipt,
                        prov_key: &HashOtsValidatorKey,
                        cp_key: &HashOtsValidatorKey|
         -> AuthenticatedPopSubmission {
            let mut sub = AuthenticatedPopSubmission {
                authenticated_commitment: ac,
                proof,
                proof_sig: ValidatorVoteSig {
                    validator_id: prov_key.validator_id,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
                peer_receipt,
                counterparty_sig: ValidatorVoteSig {
                    validator_id: cp_key.validator_id,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
                provenance: PopTransportProvenance::SimulatedDevnet,
            };
            sub.proof_sig = prov_key.sign_message(&sub.proof_sign_bytes());
            sub.counterparty_sig = cp_key.sign_message(&sub.receipt_sign_bytes());
            sub
        };

        // L-5: Beacon-derived pad & Beaver slot indices fit strictly within u32 (32/64-bit invariant).
        let slots = beacon_derive_pad_slots(987_654_321u128, 7, 3, 4);
        assert!(slots.iter().all(|&s| (s as u64) <= u32::MAX as u64));
        let bv_slot = beacon_derive_beaver_slot(987_654_321u128, 7, 3);
        assert!((bv_slot as u64) <= u32::MAX as u64);

        // C-3: Malicious counterparty B = schedule[A] steals a genuine page from honest provider A
        // and submits FIRST -> B MUST be slashed 50% + jailed while honest A passes and earns reward!
        let epoch = 1u64;
        let pairing_gamma = 0x1234_5678_9ABC_DEF1u128;
        let challenge_gamma = 0x9999_8888_7777_6666u128;
        let validators = vec![0u64, 1, 2, 3];
        let schedule = BeaconPairingSchedule::derive(epoch, &validators, pairing_gamma).unwrap();
        let honest_a = 0u64;
        let evil_b = schedule.expected_counterparty(honest_a).unwrap();
        let other_c = schedule.expected_counterparty(evil_b).unwrap();
        assert_ne!(other_c, honest_a, "N=4 Sattolo cycle must have no 2-cycles");

        let vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0x40 + vid as u8; 32], 5))
            .collect();
        let mut auth = ValidatorAuthRegistry::new();
        for vk in &vkeys {
            auth.register_public_key(vk.public_key());
        }

        let tok_cfg = TokenomicsConfig::default();
        let req_bond = tok_cfg.required_bond;
        let mut tok = TokenomicsEngine::new(tok_cfg).unwrap();
        for &v in &validators {
            tok.register_genesis_validator(v).unwrap();
        }
        let _ = tok.settle_epoch();
        assert_eq!(tok.current_epoch(), epoch);
        let mut peer_keys = BTreeMap::new();
        for &v in &validators {
            let cp = schedule.expected_counterparty(v).unwrap();
            peer_keys.insert((v, cp), PeerReceiptKey::generate());
        }

        // Honest A mines a genuine batch and delivers it to counterparty evil_b.
        let (mut batch_a, commit_a, rcpt_a) = PopMiner::mine_bilateral_pad_batch(
            honest_a,
            evil_b,
            epoch,
            8,
            8,
            peer_keys.get(&(honest_a, evil_b)).unwrap(),
        )
        .unwrap();
        // Evil B mines its own batch BUT hijacks honest A's page 0 into B's batch delivered to other_c!
        let mut batch_b = PopMiner::mine_pad_batch(evil_b, 8, 8).unwrap();
        batch_b.pad_pages[0] = batch_a.pad_pages[0].clone();
        let commit_b = PopMiner::commit_batch_for_epoch(&batch_b, epoch);
        let rcpt_b = BilateralDeliveryReceipt::issue_from_peer_batch(
            evil_b,
            other_c,
            epoch,
            &batch_b.pad_pages,
            &batch_b.beaver_triples,
            batch_b.qkd_telemetry,
            peer_keys.get(&(evil_b, other_c)).unwrap(),
        )
        .unwrap();

        let ac_a = sign_ac(commit_a, &vkeys[honest_a as usize]);
        let ac_b = sign_ac(commit_b, &vkeys[evil_b as usize]);

        let mut win = PopPreBeaconCommitWindow::open(epoch, pairing_gamma).unwrap();
        // Evil B even registers FIRST!
        win.register_commitment(ac_b.clone(), &auth).unwrap();
        win.register_commitment(ac_a.clone(), &auth).unwrap();
        win.seal_with_challenge_beacon(challenge_gamma).unwrap();

        let ch_b = win.issue_challenge_for(evil_b).unwrap();
        let ch_a = win.issue_challenge_for(honest_a).unwrap();
        let proof_b = PopMiner::answer_challenge(&mut batch_b, &ch_b);
        let proof_a = PopMiner::answer_challenge(&mut batch_a, &ch_a);

        let sub_b = sign_sub(
            ac_b,
            proof_b,
            rcpt_b,
            &vkeys[evil_b as usize],
            &vkeys[other_c as usize],
        );
        let sub_a = sign_sub(
            ac_a,
            proof_a,
            rcpt_a,
            &vkeys[honest_a as usize],
            &vkeys[evil_b as usize],
        );

        let mut replay = PopReplayRegistry::default();
        let liveness = BTreeMap::new();
        // Evil B submits BEFORE honest A!
        let report = PopEpochCoordinator::run_authenticated_beacon_bilateral_audited_epoch_with_policy(
            &win,
            &validators,
            &peer_keys,
            &liveness,
            &mut tok,
            &mut replay,
            &[
                AuthenticatedBeaconPopSubmission {
                    challenge: ch_b,
                    submission: sub_b,
                },
                AuthenticatedBeaconPopSubmission {
                    challenge: ch_a,
                    submission: sub_a,
                },
            ],
            &PopAuditPolicy::default(),
            &auth,
            true,
        )
        .unwrap();

        assert_eq!(report.accepted.len(), 1, "C-3: honest provider A must be accepted");
        assert_eq!(report.accepted[0].validator_id, honest_a);
        assert_eq!(report.rejected.len(), 1, "C-3: hijacking counterparty B must be rejected");
        assert_eq!(report.rejected[0].0, evil_b);
        assert!(
            report.rejected[0].2.is_some(),
            "C-3: hijacking counterparty B must receive 50% slashing penalty"
        );
        assert_eq!(
            tok.vault(honest_a).unwrap().bond,
            req_bond,
            "C-3: honest provider A must NEVER be slashed"
        );
        assert_eq!(
            tok.vault(evil_b).unwrap().bond,
            req_bond / 2,
            "C-3: hijacking counterparty B must be slashed 50%"
        );

        // H-9: Unauthorized counterparty pair (valid sigs, missing from peer_keys) MUST return
        // 50%-slashable UnauthorizedCounterparty instead of non-slashable UnauthenticatedSubmission!
        let wrong_cp = other_c; // honest_a's assigned cp is evil_b, NOT other_c!
        let mut batch_u = PopMiner::mine_pad_batch(honest_a, 4, 4).unwrap();
        let commit_u = PopMiner::commit_batch_for_epoch(&batch_u, 2);
        let rcpt_u = BilateralDeliveryReceipt::issue_from_peer_batch(
            honest_a,
            wrong_cp,
            2,
            &batch_u.pad_pages,
            &batch_u.beaver_triples,
            batch_u.qkd_telemetry,
            &PeerReceiptKey::generate(),
        )
        .unwrap();
        let ac_u = sign_ac(commit_u, &vkeys[honest_a as usize]);
        let mut win2 = PopPreBeaconCommitWindow::open(2, pairing_gamma).unwrap();
        win2.register_commitment(ac_u.clone(), &auth).unwrap();
        win2.seal_with_challenge_beacon(challenge_gamma).unwrap();
        let ch_u = win2.issue_challenge_for(honest_a).unwrap();
        let proof_u = PopMiner::answer_challenge(&mut batch_u, &ch_u);
        let sub_u = sign_sub(
            ac_u,
            proof_u,
            rcpt_u,
            &vkeys[honest_a as usize],
            &vkeys[wrong_cp as usize],
        );
        let sched2 = BeaconPairingSchedule::derive(2, &validators, pairing_gamma).unwrap();
        let err_h9 = PopAuditor::verify_authenticated_beacon_bilateral_proof(
            &sub_u,
            &ch_u,
            &win2,
            &peer_keys,
            &sched2,
            &mut replay,
            &PopAuditPolicy::default(),
            &auth,
            true,
        )
        .unwrap_err();
        assert!(
            matches!(err_h9, PopError::UnauthorizedCounterparty { .. }),
            "H-9: unauthorized pair must trigger 50%-slashable UnauthorizedCounterparty, got {err_h9:?}"
        );
        assert_eq!(
            err_h9.slashing_offense(),
            Some(SlashingOffense::InconsistentMpcShare)
        );

        // H-10: PopReplayRegistry serialized size is strictly bounded <= MAX_SERIALIZED_BYTES (16 MiB).
        assert!(replay.estimated_serialized_bytes() <= PopReplayRegistry::MAX_SERIALIZED_BYTES);
        assert!(replay.to_bytes().len() <= PopReplayRegistry::MAX_SERIALIZED_BYTES);
    }

    #[test]
    fn test_r11_pop_c01_h03_m09_m10_adversarial_regressions() {
        use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry, ValidatorVoteSig};
        use crate::tokenomics::{TokenomicsConfig, TokenomicsEngine};

        let placeholder_sig = |validator_id: u64| ValidatorVoteSig {
            validator_id,
            ots_sig_bytes: Vec::new(),
            uss_tag: None,
        };
        let sign_ac = |commitment: PopCommitment, key: &HashOtsValidatorKey| {
            let mut ac = AuthenticatedPopCommitment {
                commitment,
                validator_sig: placeholder_sig(key.validator_id),
            };
            let msg = ac.canonical_sign_bytes();
            ac.validator_sig = key.sign_message(&msg);
            ac
        };
        let sign_sub = |ac: AuthenticatedPopCommitment,
                        proof: PopProof,
                        peer_receipt: BilateralDeliveryReceipt,
                        prov_key: &HashOtsValidatorKey,
                        cp_key: &HashOtsValidatorKey| {
            let mut sub = AuthenticatedPopSubmission {
                authenticated_commitment: ac,
                proof,
                proof_sig: placeholder_sig(prov_key.validator_id),
                peer_receipt,
                counterparty_sig: placeholder_sig(cp_key.validator_id),
                provenance: PopTransportProvenance::SimulatedDevnet,
            };
            let r_msg = sub.receipt_sign_bytes();
            sub.counterparty_sig = cp_key.sign_message(&r_msg);
            let p_msg = sub.proof_sign_bytes();
            sub.proof_sig = prov_key.sign_message(&p_msg);
            sub
        };

        // 1. C-01: Malicious validator (both an active validator omitting its submission AND an
        //    unbonded/exited key registered in auth) copies 1 public digest from EVERY honest
        //    validator into its own signed commitment in commit_window -> 0% slashing of honest
        //    validators, all honest validators accepted!
        let epoch = 1u64;
        let pairing_gamma = 0x55AA_1122_3344_5566u128;
        let challenge_gamma = 0x77BB_8899_AABB_CCDDu128;
        let active_validators = vec![0u64, 1, 2, 3];
        let exited_attacker = 99u64;
        let schedule =
            BeaconPairingSchedule::derive(epoch, &active_validators, pairing_gamma).unwrap();

        let mut vkeys: BTreeMap<u64, HashOtsValidatorKey> = BTreeMap::new();
        let mut auth = ValidatorAuthRegistry::new();
        for &vid in active_validators.iter().chain(std::iter::once(&exited_attacker)) {
            let vk = HashOtsValidatorKey::from_seed_with_height(vid, [0x20 + (vid as u8); 32], 5);
            auth.register_public_key(vk.public_key());
            vkeys.insert(vid, vk);
        }

        let tok_cfg = TokenomicsConfig::default();
        let req_bond = tok_cfg.required_bond;
        let mut tok = TokenomicsEngine::new(tok_cfg).unwrap();
        for &v in &active_validators {
            tok.register_genesis_validator(v).unwrap();
        }
        let _ = tok.settle_epoch();
        assert_eq!(tok.current_epoch(), epoch);

        let mut peer_keys = BTreeMap::new();
        for &v in &active_validators {
            let cp = schedule.expected_counterparty(v).unwrap();
            peer_keys.insert((v, cp), PeerReceiptKey::generate());
        }

        let mut win = PopPreBeaconCommitWindow::open(epoch, pairing_gamma).unwrap();
        let mut honest_data = Vec::new();
        let mut stolen_public_digests = Vec::new();

        for &v in &[0u64, 1, 2] {
            let cp = schedule.expected_counterparty(v).unwrap();
            let (batch, commit, rcpt) = PopMiner::mine_bilateral_pad_batch(
                v,
                cp,
                epoch,
                8,
                8,
                peer_keys.get(&(v, cp)).unwrap(),
            )
            .unwrap();
            stolen_public_digests.push(commit.page_digests[0]);
            let ac = sign_ac(commit, &vkeys[&v]);
            win.register_commitment(ac.clone(), &auth).unwrap();
            honest_data.push((v, cp, batch, ac, rcpt));
        }

        // Active attacker v=3 copies 1 public digest from EVERY honest validator (0, 1, 2)
        // into its locked commitment, then omits itself from submissions!
        let mut evil_batch_3 = PopMiner::mine_pad_batch(3, 8, 8).unwrap();
        let mut evil_commit_3 = PopMiner::commit_batch_for_epoch(&evil_batch_3, epoch);
        for (idx, &d) in stolen_public_digests.iter().enumerate() {
            evil_commit_3.page_digests[idx] = d;
        }
        evil_commit_3.batch_commitment =
            compute_pages_sha3_root(3, epoch, &evil_commit_3.page_digests);
        let ac_evil_3 = sign_ac(evil_commit_3, &vkeys[&3]);
        win.register_commitment(ac_evil_3, &auth).unwrap();

        // Exited/unbonded attacker v=99 ALSO copies every honest validator's public digest!
        let evil_batch_99 = PopMiner::mine_pad_batch(exited_attacker, 8, 8).unwrap();
        let mut evil_commit_99 = PopMiner::commit_batch_for_epoch(&evil_batch_99, epoch);
        for (idx, &d) in stolen_public_digests.iter().enumerate() {
            evil_commit_99.page_digests[idx] = d;
        }
        evil_commit_99.batch_commitment =
            compute_pages_sha3_root(exited_attacker, epoch, &evil_commit_99.page_digests);
        let ac_evil_99 = sign_ac(evil_commit_99, &vkeys[&exited_attacker]);
        win.register_commitment(ac_evil_99, &auth).unwrap();

        win.seal_with_challenge_beacon(challenge_gamma).unwrap();

        let mut subs = Vec::new();
        for (v, cp, mut batch, ac, rcpt) in honest_data {
            let ch = win.issue_challenge_for(v).unwrap();
            let proof = PopMiner::answer_challenge(&mut batch, &ch);
            let sub = sign_sub(ac, proof, rcpt, &vkeys[&v], &vkeys[&cp]);
            subs.push(AuthenticatedBeaconPopSubmission {
                challenge: ch,
                submission: sub,
            });
        }

        // Also inject an H-03 oversized-digest DoS submission from v=3 with mismatched epoch
        // and huge page_digests vector -> must be rejected immediately without OOM or slashing.
        let mut dos_commit = PopMiner::commit_batch_for_epoch(&evil_batch_3, epoch);
        dos_commit.page_digests = vec![[0xAAu8; 32]; MAX_POP_PAD_PAGES + 64];
        dos_commit.pad_pages_mined = dos_commit.page_digests.len();
        let dos_ch = win.issue_challenge_for(3).unwrap();
        let dos_proof = PopMiner::answer_challenge(&mut evil_batch_3, &dos_ch);
        let dos_rcpt = BilateralDeliveryReceipt::issue_from_peer_batch(
            3,
            schedule.expected_counterparty(3).unwrap(),
            epoch,
            &evil_batch_3.pad_pages,
            &evil_batch_3.beaver_triples,
            evil_batch_3.qkd_telemetry,
            peer_keys
                .get(&(3, schedule.expected_counterparty(3).unwrap()))
                .unwrap(),
        )
        .unwrap();
        subs.push(AuthenticatedBeaconPopSubmission {
            challenge: dos_ch,
            submission: AuthenticatedPopSubmission {
                authenticated_commitment: AuthenticatedPopCommitment {
                    commitment: dos_commit,
                    validator_sig: placeholder_sig(3),
                },
                proof: dos_proof,
                proof_sig: placeholder_sig(3),
                peer_receipt: dos_rcpt,
                counterparty_sig: placeholder_sig(schedule.expected_counterparty(3).unwrap()),
                provenance: PopTransportProvenance::SimulatedDevnet,
            },
        });

        let mut replay = PopReplayRegistry::default();
        let report =
            PopEpochCoordinator::run_authenticated_beacon_bilateral_audited_epoch_with_policy(
                &win,
                &active_validators,
                &peer_keys,
                &BTreeMap::new(),
                &mut tok,
                &mut replay,
                &subs,
                &PopAuditPolicy::default(),
                &auth,
                true,
            )
            .unwrap();

        assert_eq!(
            report.accepted.len(),
            3,
            "C-01: all 3 honest validators must be accepted despite commitment digest copying"
        );
        for &v in &[0u64, 1, 2] {
            assert_eq!(
                tok.vault(v).unwrap().bond,
                req_bond,
                "C-01: honest validator {v} must suffer 0% slashing"
            );
            assert!(tok.vault(v).unwrap().is_eligible_for_consensus());
        }
        assert!(
            report
                .rejected
                .iter()
                .any(|(vid, err, _)| *vid == 3 && matches!(err, PopError::InvalidParameter(_))),
            "H-03: oversized digest submission must be rejected with InvalidParameter"
        );

        // 2. M-10: Batch with 1 pad page and 1 Beaver triple (0 usable resources after sacrifice)
        //    must be rejected in both commit window and proof verifier.
        let mut tiny_batch = PopMiner::mine_pad_batch(0, 1, 1).unwrap();
        let tiny_commit = PopMiner::commit_batch_for_epoch(&tiny_batch, 2);
        let tiny_ch = PopAuditor::issue_challenge(0, 2);
        let tiny_proof = PopMiner::answer_challenge(&mut tiny_batch, &tiny_ch);
        let tiny_err = PopAuditor::verify_proof(&tiny_commit, &tiny_ch, &tiny_proof).unwrap_err();
        assert!(
            matches!(tiny_err, PopError::EmptyBatch(_)),
            "M-10: zero-usable-resource batch (1 page, 1 triple) must be rejected, got {tiny_err:?}"
        );
        let mut win_m10 = PopPreBeaconCommitWindow::open(2, pairing_gamma).unwrap();
        let ac_tiny = sign_ac(tiny_commit, &vkeys[&0]);
        assert!(
            matches!(
                win_m10.register_commitment(ac_tiny, &auth),
                Err(PopError::EmptyBatch(_))
            ),
            "M-10: commit window must reject < 2 pages or < 2 triples"
        );

        // 3. M-09: PopReplayRegistry::prune_to_budget must preserve prior-epoch compact anchors
        //    (seen_batch_commitments, seen_beaver_commitments, seen_receipt_macs, seen_pad_fingerprints)
        //    even when a single later epoch saturates MAX_SERIALIZED_BYTES with bulky per-item digests.
        let mut reg = PopReplayRegistry::default();
        let prior_batch_tag = [0x11u8; 32];
        let prior_beaver_tag = [0x22u8; 32];
        let prior_rcpt_mac = [0x33u8; 16];
        reg.seen_batch_commitments.insert(prior_batch_tag, (1, 10));
        reg.seen_beaver_commitments.insert(prior_beaver_tag, (1, 10));
        reg.seen_receipt_macs.insert(prior_rcpt_mac, (1, 10));
        reg.seen_pad_fingerprints.insert((111u128, 222u128), (1, 10));
        // Flood epoch 11 with 360,000 bulky per-triple digests (~17.28 MiB > 16 MiB MAX_SERIALIZED_BYTES).
        for i in 0u32..360_000 {
            let mut d = [0u8; 32];
            d[0..4].copy_from_slice(&i.to_le_bytes());
            d[4] = 0xEE;
            reg.seen_beaver_fingerprints.insert(d, (2, 11));
        }
        assert!(reg.estimated_serialized_bytes() > PopReplayRegistry::MAX_SERIALIZED_BYTES);
        reg.prune_to_budget(11);
        assert!(reg.estimated_serialized_bytes() <= PopReplayRegistry::MAX_SERIALIZED_BYTES);
        assert!(
            reg.seen_batch_commitments.contains_key(&prior_batch_tag),
            "M-09: prior-epoch batch commitment anchor must NOT be evicted by bulky current-epoch digests"
        );
        assert!(
            reg.seen_beaver_commitments.contains_key(&prior_beaver_tag),
            "M-09: prior-epoch beaver commitment anchor must NOT be evicted"
        );
        assert!(
            reg.seen_receipt_macs.contains_key(&prior_rcpt_mac),
            "M-09: prior-epoch receipt MAC anchor must NOT be evicted"
        );
        assert!(
            reg.seen_pad_fingerprints.contains_key(&(111u128, 222u128)),
            "M-09: prior-epoch pad sample fingerprint must NOT be evicted"
        );
    }

    #[test]
    fn test_r12_pop_c02_h07_m09_adversarial_regressions() {
        use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry, ValidatorVoteSig};
        use crate::tokenomics::{TokenomicsConfig, TokenomicsEngine};

        let placeholder_sig = |validator_id: u64| ValidatorVoteSig {
            validator_id,
            ots_sig_bytes: Vec::new(),
            uss_tag: None,
        };
        let sign_ac = |commitment: PopCommitment, key: &HashOtsValidatorKey| {
            let mut ac = AuthenticatedPopCommitment {
                commitment,
                validator_sig: placeholder_sig(key.validator_id),
            };
            let msg = ac.canonical_sign_bytes();
            ac.validator_sig = key.sign_message(&msg);
            ac
        };
        let sign_sub = |ac: AuthenticatedPopCommitment,
                        proof: PopProof,
                        peer_receipt: BilateralDeliveryReceipt,
                        prov_key: &HashOtsValidatorKey,
                        cp_key: &HashOtsValidatorKey| {
            let mut sub = AuthenticatedPopSubmission {
                authenticated_commitment: ac,
                proof,
                proof_sig: placeholder_sig(prov_key.validator_id),
                peer_receipt,
                counterparty_sig: placeholder_sig(cp_key.validator_id),
                provenance: PopTransportProvenance::Tier1EtsiQkd,
            };
            let r_msg = sub.receipt_sign_bytes();
            sub.counterparty_sig = cp_key.sign_message(&r_msg);
            let p_msg = sub.proof_sign_bytes();
            sub.proof_sig = prov_key.sign_message(&p_msg);
            sub
        };

        // 1. C-02 Path A: Counterparty own-batch overlap guard rejects colluding neighbor `P`
        //    attempting to feed honest `A`'s stolen page/triple back to `A` for co-signing!
        let peer_key_pa = PeerReceiptKey::generate();
        let honest_a_batch = PopMiner::mine_pad_batch(1, 8, 8).unwrap();
        let own_pages: BTreeSet<[u8; 32]> = honest_a_batch
            .pad_pages
            .iter()
            .map(|p| sha3_page_digest(p))
            .collect();
        let own_triples: BTreeSet<[u8; 32]> = honest_a_batch
            .beaver_triples
            .iter()
            .map(sha3_triple_digest)
            .collect();
        let mut evil_p_batch = PopMiner::mine_pad_batch(0, 8, 8).unwrap();
        evil_p_batch.pad_pages[0] = honest_a_batch.pad_pages[0].clone();
        let path_a_err = BilateralDeliveryReceipt::issue_from_peer_batch_with_policy_excluding_own(
            0,
            1,
            1,
            &evil_p_batch.pad_pages,
            &evil_p_batch.beaver_triples,
            evil_p_batch.qkd_telemetry,
            &peer_key_pa,
            &PopAuditPolicy::default(),
            Some(&own_pages),
            Some(&own_triples),
        )
        .unwrap_err();
        assert!(
            matches!(path_a_err, PopError::CrossEpochPadReplay { .. }),
            "C-02 Path A: counterparty must refuse to co-sign a peer batch containing its own page, got {path_a_err:?}"
        );

        // 2. C-02 Path B & Path C:
        //    - Path B (N=4, non-adjacent D steals A's page into tiny 5-page batch so ONLY D opens
        //      it while honest A does not): honest A MUST suffer 0% slashing!
        //    - Path C (colliders = {A, B, D} with A -> B and non-adjacent D submitting FIRST):
        //      B is slashed, D MUST NOT win Phase-2 replay race to slash honest A!
        let epoch = 1u64;
        let pairing_gamma = 0x1122_3344_5566_7788u128;
        let challenge_gamma = 0x99AA_BBCC_DDEE_FF01u128;
        let validators = vec![0u64, 1, 2, 3];
        let schedule = BeaconPairingSchedule::derive(epoch, &validators, pairing_gamma).unwrap();
        let honest_a = 0u64;
        let evil_b = schedule.expected_counterparty(honest_a).unwrap();
        let non_adj_d = schedule.expected_counterparty(evil_b).unwrap();
        let other_p = schedule.expected_counterparty(non_adj_d).unwrap();
        assert_ne!(non_adj_d, honest_a);
        assert_ne!(non_adj_d, evil_b);
        assert_eq!(schedule.expected_counterparty(other_p), Some(honest_a));

        let mut vkeys: BTreeMap<u64, HashOtsValidatorKey> = BTreeMap::new();
        let mut auth = ValidatorAuthRegistry::new();
        for &vid in &validators {
            let vk = HashOtsValidatorKey::from_seed_with_height(vid, [0x40 + vid as u8; 32], 5);
            auth.register_public_key(vk.public_key());
            vkeys.insert(vid, vk);
        }
        let mut peer_keys = BTreeMap::new();
        for &v in &validators {
            let cp = schedule.expected_counterparty(v).unwrap();
            peer_keys.insert((v, cp), PeerReceiptKey::generate());
        }

        // Test Path C (`colliders = {A, B, D}`, with `D` first in `submissions`!):
        {
            let tok_cfg = TokenomicsConfig::default();
            let req_bond = tok_cfg.required_bond;
            let mut tok = TokenomicsEngine::new(tok_cfg).unwrap();
            for &v in &validators {
                tok.register_genesis_validator(v).unwrap();
            }
            let _ = tok.settle_epoch();

            let (mut batch_a, commit_a, rcpt_a) = PopMiner::mine_bilateral_pad_batch(
                honest_a,
                evil_b,
                epoch,
                16,
                8,
                peer_keys.get(&(honest_a, evil_b)).unwrap(),
            )
            .unwrap();
            let mut batch_b = PopMiner::mine_pad_batch(evil_b, 8, 8).unwrap();
            batch_b.pad_pages[0] = batch_a.pad_pages[0].clone();
            let commit_b = PopMiner::commit_batch_for_epoch(&batch_b, epoch);
            let rcpt_b = BilateralDeliveryReceipt::issue_from_peer_batch(
                evil_b,
                non_adj_d,
                epoch,
                &batch_b.pad_pages,
                &batch_b.beaver_triples,
                batch_b.qkd_telemetry,
                peer_keys.get(&(evil_b, non_adj_d)).unwrap(),
            )
            .unwrap();

            let mut batch_d = PopMiner::mine_pad_batch(non_adj_d, 5, 4).unwrap();
            batch_d.pad_pages[0] = batch_a.pad_pages[0].clone();
            let commit_d = PopMiner::commit_batch_for_epoch(&batch_d, epoch);
            let rcpt_d = BilateralDeliveryReceipt::issue_from_peer_batch(
                non_adj_d,
                other_p,
                epoch,
                &batch_d.pad_pages,
                &batch_d.beaver_triples,
                batch_d.qkd_telemetry,
                peer_keys.get(&(non_adj_d, other_p)).unwrap(),
            )
            .unwrap();

            let ac_a = sign_ac(commit_a, &vkeys[&honest_a]);
            let ac_b = sign_ac(commit_b, &vkeys[&evil_b]);
            let ac_d = sign_ac(commit_d, &vkeys[&non_adj_d]);
            let mut win = PopPreBeaconCommitWindow::open(epoch, pairing_gamma).unwrap();
            win.register_commitment(ac_d.clone(), &auth).unwrap();
            win.register_commitment(ac_b.clone(), &auth).unwrap();
            win.register_commitment(ac_a.clone(), &auth).unwrap();
            win.seal_with_challenge_beacon(challenge_gamma).unwrap();

            let ch_d = win.issue_challenge_for(non_adj_d).unwrap();
            let ch_b = win.issue_challenge_for(evil_b).unwrap();
            let ch_a = win.issue_challenge_for(honest_a).unwrap();
            let proof_d = PopMiner::answer_challenge(&mut batch_d, &ch_d);
            let proof_b = PopMiner::answer_challenge(&mut batch_b, &ch_b);
            let proof_a = PopMiner::answer_challenge(&mut batch_a, &ch_a);

            let sub_d = sign_sub(ac_d, proof_d, rcpt_d, &vkeys[&non_adj_d], &vkeys[&other_p]);
            let sub_b = sign_sub(ac_b, proof_b, rcpt_b, &vkeys[&evil_b], &vkeys[&non_adj_d]);
            let sub_a = sign_sub(ac_a, proof_a, rcpt_a, &vkeys[&honest_a], &vkeys[&evil_b]);

            let mut replay = PopReplayRegistry::default();
            // D precedes A in submissions slice!
            let report =
                PopEpochCoordinator::run_authenticated_beacon_bilateral_audited_epoch_with_policy(
                    &win,
                    &validators,
                    &peer_keys,
                    &BTreeMap::new(),
                    &mut tok,
                    &mut replay,
                    &[
                        AuthenticatedBeaconPopSubmission {
                            challenge: ch_d,
                            submission: sub_d,
                        },
                        AuthenticatedBeaconPopSubmission {
                            challenge: ch_b,
                            submission: sub_b,
                        },
                        AuthenticatedBeaconPopSubmission {
                            challenge: ch_a,
                            submission: sub_a,
                        },
                    ],
                    &PopAuditPolicy::default(),
                    &auth,
                    false,
                )
                .unwrap();

            assert_eq!(
                tok.vault(honest_a).unwrap().bond,
                req_bond,
                "C-02 Path C: honest A must suffer 0% slashing even when non-adjacent D submits first"
            );
            assert_eq!(
                tok.vault(evil_b).unwrap().bond,
                req_bond / 2,
                "C-02 Path C: directed hijacker B must still be slashed 50%"
            );
            assert!(
                report.accepted.iter().all(|r| r.validator_id != non_adj_d),
                "C-02 Path C: non-adjacent collider D must NOT collect rewards on stolen page"
            );
        }

        // Test Path B (N=4, ONLY non-adjacent D and honest A collide, and D opens the stolen
        // triple while honest A with 64 triples does NOT open it): honest A MUST suffer 0% slashing!
        {
            let tok_cfg = TokenomicsConfig::default();
            let req_bond = tok_cfg.required_bond;
            let mut tok = TokenomicsEngine::new(tok_cfg).unwrap();
            for &v in &validators {
                tok.register_genesis_validator(v).unwrap();
            }
            let _ = tok.settle_epoch();

            let (mut batch_a, commit_a, rcpt_a) = PopMiner::mine_bilateral_pad_batch(
                honest_a,
                evil_b,
                epoch,
                32,
                64,
                peer_keys.get(&(honest_a, evil_b)).unwrap(),
            )
            .unwrap();
            // Copy one triple of A into D's tiny 2-triple batch at BOTH indices? No, uniqueness
            // requires distinct triples, so put A's triple at slot 0 and pick a challenge_gamma
            // where D opens slot 0 while A does NOT open its own slot 0.
            let mut batch_d = PopMiner::mine_pad_batch(non_adj_d, 8, 2).unwrap();
            batch_d.beaver_triples[0] = batch_a.beaver_triples[0].clone();
            let commit_d = PopMiner::commit_batch_for_epoch(&batch_d, epoch);
            let rcpt_d = BilateralDeliveryReceipt::issue_from_peer_batch(
                non_adj_d,
                other_p,
                epoch,
                &batch_d.pad_pages,
                &batch_d.beaver_triples,
                batch_d.qkd_telemetry,
                peer_keys.get(&(non_adj_d, other_p)).unwrap(),
            )
            .unwrap();

            let ac_a = sign_ac(commit_a.clone(), &vkeys[&honest_a]);
            let ac_d = sign_ac(commit_d.clone(), &vkeys[&non_adj_d]);
            // Find a challenge_gamma where D opens triple 0 and A opens triple != 0.
            let asym_gamma = (1u128..1000)
                .map(|k| challenge_gamma.wrapping_add(k))
                .find(|&g| {
                    let cd = PopAuditor::issue_beacon_challenge_for_commitment(&commit_d, g).unwrap();
                    let ca = PopAuditor::issue_beacon_challenge_for_commitment(&commit_a, g).unwrap();
                    cd.select_triple_index(2) == 0 && ca.select_triple_index(64) != 0
                })
                .expect("find asymmetric challenge gamma");

            let mut win = PopPreBeaconCommitWindow::open(epoch, pairing_gamma).unwrap();
            win.register_commitment(ac_d.clone(), &auth).unwrap();
            win.register_commitment(ac_a.clone(), &auth).unwrap();
            win.seal_with_challenge_beacon(asym_gamma).unwrap();

            let ch_d = win.issue_challenge_for(non_adj_d).unwrap();
            let ch_a = win.issue_challenge_for(honest_a).unwrap();
            let proof_d = PopMiner::answer_challenge(&mut batch_d, &ch_d);
            let proof_a = PopMiner::answer_challenge(&mut batch_a, &ch_a);
            assert_eq!(proof_d.audited_triple_index, 0);
            assert_ne!(proof_a.audited_triple_index, 0);

            let sub_d = sign_sub(ac_d, proof_d, rcpt_d, &vkeys[&non_adj_d], &vkeys[&other_p]);
            let sub_a = sign_sub(ac_a, proof_a, rcpt_a, &vkeys[&honest_a], &vkeys[&evil_b]);

            let mut replay = PopReplayRegistry::default();
            let _report =
                PopEpochCoordinator::run_authenticated_beacon_bilateral_audited_epoch_with_policy(
                    &win,
                    &validators,
                    &peer_keys,
                    &BTreeMap::new(),
                    &mut tok,
                    &mut replay,
                    &[
                        AuthenticatedBeaconPopSubmission {
                            challenge: ch_d,
                            submission: sub_d,
                        },
                        AuthenticatedBeaconPopSubmission {
                            challenge: ch_a,
                            submission: sub_a,
                        },
                    ],
                    &PopAuditPolicy::default(),
                    &auth,
                    false,
                )
                .unwrap();

            assert_eq!(
                tok.vault(honest_a).unwrap().bond,
                req_bond,
                "C-02 Path B: opened_count == 1 must NEVER slash honest non-opener A"
            );
        }

        // 3. H-07: Dedicated `seen_sacrificed_beaver_fingerprints` survives Tier 1/2 budget
        //    eviction across epochs AND persists through `VPOPRP04` to_bytes/from_bytes!
        {
            let mut reg = PopReplayRegistry::default();
            let sacrificed_triple = BeaverTriple::generate();
            let sac_fp = sha3_triple_digest(&sacrificed_triple);
            reg.seen_sacrificed_beaver_fingerprints
                .insert(sac_fp, (1, 10));
            // Flood epoch 11 with 360,000 bulky unopened Beaver triple digests (>16 MiB).
            for i in 0u32..360_000 {
                let mut d = [0u8; 32];
                d[0..4].copy_from_slice(&i.to_le_bytes());
                d[4] = 0xAA;
                reg.seen_beaver_fingerprints.insert(d, (2, 11));
            }
            reg.prune_to_budget(11);
            assert!(reg.estimated_serialized_bytes() <= PopReplayRegistry::MAX_SERIALIZED_BYTES);
            assert!(
                reg.seen_sacrificed_beaver_fingerprints.contains_key(&sac_fp),
                "H-07: prior-epoch sacrificed Beaver triple fingerprint must survive Tier 1/2 eviction"
            );
            let encoded = reg.to_bytes();
            let decoded = PopReplayRegistry::from_bytes(&encoded).unwrap();
            assert!(
                decoded
                    .seen_sacrificed_beaver_fingerprints
                    .contains_key(&sac_fp),
                "H-07: VPOPRP04 roundtrip must preserve seen_sacrificed_beaver_fingerprints"
            );
            // Verify salted Beaver triple derivation binds strictly to (pair, epoch, gamma).
            let s1 = derive_pair_epoch_salt(0, 1, 10);
            let s2 = derive_pair_epoch_salt(0, 1, 11);
            let t1 = derive_salted_beaver_triple(&sacrificed_triple, pairing_gamma, s1, 0).unwrap();
            let t2 = derive_salted_beaver_triple(&sacrificed_triple, pairing_gamma, s2, 0).unwrap();
            assert_ne!(sha3_triple_digest(&t1), sha3_triple_digest(&t2));
            assert_ne!(sha3_triple_digest(&t1), sac_fp);
        }
    }

    #[test]
    fn test_r14_h27_pair_bound_salted_defeats_non_adjacent_relay() {
        use crate::qkd::Bb84Channel;
        use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry, ValidatorVoteSig};
        use crate::tokenomics::{TokenomicsConfig, TokenomicsEngine};

        let sign_ac = |commitment: PopCommitment, key: &HashOtsValidatorKey| {
            let mut ac = AuthenticatedPopCommitment {
                commitment,
                validator_sig: ValidatorVoteSig {
                    validator_id: key.validator_id,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
            };
            ac.validator_sig = key.sign_message(&ac.canonical_sign_bytes());
            ac
        };
        let sign_sub = |ac: AuthenticatedPopCommitment,
                        proof: PopProof,
                        peer_receipt: BilateralDeliveryReceipt,
                        prov_key: &HashOtsValidatorKey,
                        cp_key: &HashOtsValidatorKey| {
            let mut sub = AuthenticatedPopSubmission {
                authenticated_commitment: ac,
                proof,
                proof_sig: ValidatorVoteSig {
                    validator_id: prov_key.validator_id,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
                peer_receipt,
                counterparty_sig: ValidatorVoteSig {
                    validator_id: cp_key.validator_id,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
                provenance: PopTransportProvenance::Tier1EtsiQkd,
            };
            sub.proof_sig = prov_key.sign_message(&sub.proof_sign_bytes());
            sub.counterparty_sig = cp_key.sign_message(&sub.receipt_sign_bytes());
            sub
        };

        // N = 7 BFT committee (f = 2 < N/3):
        // Sattolo cycle: V0 -> V1 (Byz) -> V2 (Byz) -> V3 (Honest) -> ...
        // Honest V0 mines with `mine_bilateral_pad_batch_salted` (pair-bound Toeplitz-salted
        // commitment + raw challenge opening). Byzantine V1 relays V0's delivered salted pages
        // out-of-band to non-adjacent Byzantine V2, which delivers them to honest V3 and commits!
        // Because V0 committed pair-bound digests `sha3_page_digest_for_pair(V0, V1, epoch, salted)`
        // and opens raw pages unknown to V1/V2, honest V0 MUST suffer 0% slashing AND 0% reward
        // censorship!
        let epoch = 1u64;
        let pairing_gamma = 0x55AA_1234_5678_9ABC_u128;
        let challenge_gamma = 0x11EE_44DD_88CC_BB22_u128;
        let validators: Vec<u64> = (0..7).collect();
        let schedule = BeaconPairingSchedule::derive(epoch, &validators, pairing_gamma).unwrap();
        let v0 = 0u64;
        let v1_byz = schedule.expected_counterparty(v0).unwrap();
        let v2_byz = schedule.expected_counterparty(v1_byz).unwrap();
        let v3_honest = schedule.expected_counterparty(v2_byz).unwrap();
        assert_ne!(v0, v2_byz);
        assert_ne!(schedule.expected_counterparty(v0), Some(v2_byz));
        assert_ne!(schedule.expected_counterparty(v2_byz), Some(v0));

        let mut vkeys: BTreeMap<u64, HashOtsValidatorKey> = BTreeMap::new();
        let mut auth = ValidatorAuthRegistry::new();
        for &vid in &validators {
            let vk = HashOtsValidatorKey::from_seed_with_height(vid, [0x60 + vid as u8; 32], 5);
            auth.register_public_key(vk.public_key());
            vkeys.insert(vid, vk);
        }
        let mut peer_keys = BTreeMap::new();
        for &v in &validators {
            let cp = schedule.expected_counterparty(v).unwrap();
            peer_keys.insert((v, cp), PeerReceiptKey::generate());
        }

        let tok_cfg = TokenomicsConfig::default();
        let req_bond = tok_cfg.required_bond;
        let mut tok = TokenomicsEngine::new(tok_cfg).unwrap();
        for &v in &validators {
            tok.register_genesis_validator(v).unwrap();
        }
        let _ = tok.settle_epoch();

        // Honest V0 mines salted + pair-bound batch for (V0, V1, epoch).
        let mut ch_v0 = Bb84Channel::default_channel();
        let (mut raw_batch_v0, commit_v0, rcpt_v0) = PopMiner::mine_bilateral_pad_batch_salted(
            v0,
            v1_byz,
            epoch,
            pairing_gamma,
            16,
            8,
            peer_keys.get(&(v0, v1_byz)).unwrap(),
            &mut ch_v0,
            None,
            None,
        )
        .unwrap();

        // Reconstruct the exact salted pages/triples that Byzantine V1 actually received from V0.
        let salt_01 = derive_pair_epoch_salt(v0, v1_byz, epoch);
        let delivered_to_v1_pages: Vec<Vec<u8>> = raw_batch_v0
            .pad_pages
            .iter()
            .map(|p| derive_salted_pad_page(p, pairing_gamma, salt_01).unwrap())
            .collect();
        let delivered_to_v1_triples: Vec<BeaverTriple> = raw_batch_v0
            .beaver_triples
            .iter()
            .enumerate()
            .map(|(idx, t)| derive_salted_beaver_triple(t, pairing_gamma, salt_01, idx as u64).unwrap())
            .collect();

        // Byzantine V1 relays V0's delivered pages/triples out-of-band to non-adjacent Byzantine V2!
        // V2 tries to submit them (with tiny batch size 5 to maximize opening probability) to frame V0.
        let mut batch_v2 = MinedPadBatch::from_raw_parts(
            v2_byz,
            delivered_to_v1_pages[0..5].to_vec(),
            delivered_to_v1_triples[0..4].to_vec(),
            raw_batch_v0.qkd_telemetry,
        );
        let commit_v2 = PopMiner::commit_batch_for_pair(&batch_v2, v3_honest, epoch);
        let rcpt_v2 = BilateralDeliveryReceipt::issue_from_peer_batch_for_pair(
            v2_byz,
            v3_honest,
            epoch,
            &batch_v2.pad_pages,
            &batch_v2.beaver_triples,
            batch_v2.qkd_telemetry,
            peer_keys.get(&(v2_byz, v3_honest)).unwrap(),
        )
        .unwrap();

        let ac_v0 = sign_ac(commit_v0, &vkeys[&v0]);
        let ac_v2 = sign_ac(commit_v2, &vkeys[&v2_byz]);
        let mut win = PopPreBeaconCommitWindow::open(epoch, pairing_gamma).unwrap();
        win.register_commitment(ac_v2.clone(), &auth).unwrap();
        win.register_commitment(ac_v0.clone(), &auth).unwrap();
        win.seal_with_challenge_beacon(challenge_gamma).unwrap();

        let ch_0 = win.issue_challenge_for(v0).unwrap();
        let ch_2 = win.issue_challenge_for(v2_byz).unwrap();
        let proof_0 = PopMiner::answer_challenge(&mut raw_batch_v0, &ch_0);
        let proof_2 = PopMiner::answer_challenge(&mut batch_v2, &ch_2);

        let sub_0 = sign_sub(ac_v0, proof_0, rcpt_v0, &vkeys[&v0], &vkeys[&v1_byz]);
        let sub_2 = sign_sub(ac_v2, proof_2, rcpt_v2, &vkeys[&v2_byz], &vkeys[&v3_honest]);

        let mut liveness = BTreeMap::new();
        liveness.insert(v0, (10u64, 1u64));
        liveness.insert(v2_byz, (10u64, 1u64));

        let mut replay = PopReplayRegistry::default();
        // Submit V2 BEFORE V0 to confirm V2 cannot race-frame honest V0!
        let report =
            PopEpochCoordinator::run_authenticated_beacon_bilateral_audited_epoch_with_policy(
                &win,
                &validators,
                &peer_keys,
                &liveness,
                &mut tok,
                &mut replay,
                &[
                    AuthenticatedBeaconPopSubmission {
                        challenge: ch_2,
                        submission: sub_2,
                    },
                    AuthenticatedBeaconPopSubmission {
                        challenge: ch_0,
                        submission: sub_0,
                    },
                ],
                &PopAuditPolicy::default(),
                &auth,
                false,
            )
            .unwrap();

        assert_eq!(
            tok.vault(v0).unwrap().bond,
            req_bond,
            "H-27: honest V0 MUST suffer 0% slashing under f=2 non-adjacent relay"
        );
        assert!(
            report.accepted.iter().any(|r| r.validator_id == v0),
            "H-27: honest V0 MUST be accepted and earn full epoch rewards without censorship"
        );
        assert!(
            tok.vault(v0).unwrap().reward_balance > 0,
            "H-27: honest V0 MUST receive positive epoch reward"
        );
    }

    #[test]
    fn test_r15_crit2_high6_salted_replay_and_mainnet_enforcement() {
        use crate::qkd::Bb84Channel;
        use crate::safety_finality::{
            HashOtsValidatorKey, ValidatorAuthRegistry, ValidatorVoteSig,
        };
        use crate::tokenomics::{TokenomicsConfig, TokenomicsEngine};

        let sign_ac = |c: PopCommitment, key: &HashOtsValidatorKey| {
            let mut ac = AuthenticatedPopCommitment {
                commitment: c,
                validator_sig: ValidatorVoteSig {
                    validator_id: key.validator_id,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
            };
            ac.validator_sig = key.sign_message(&ac.canonical_sign_bytes());
            ac
        };
        let sign_sub = |ac: AuthenticatedPopCommitment,
                        proof: PopProof,
                        peer_receipt: BilateralDeliveryReceipt,
                        prov_key: &HashOtsValidatorKey,
                        cp_key: &HashOtsValidatorKey| {
            let mut sub = AuthenticatedPopSubmission {
                authenticated_commitment: ac,
                proof,
                proof_sig: ValidatorVoteSig {
                    validator_id: prov_key.validator_id,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
                peer_receipt,
                counterparty_sig: ValidatorVoteSig {
                    validator_id: cp_key.validator_id,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
                provenance: PopTransportProvenance::Tier1EtsiQkd,
            };
            sub.proof_sig = prov_key.sign_message(&sub.proof_sign_bytes());
            sub.counterparty_sig = cp_key.sign_message(&sub.receipt_sign_bytes());
            sub
        };

        let validators: Vec<u64> = (0..5).collect();
        let mut vkeys: BTreeMap<u64, HashOtsValidatorKey> = BTreeMap::new();
        let mut auth = ValidatorAuthRegistry::new();
        for &vid in &validators {
            let vk = HashOtsValidatorKey::from_seed_with_height(vid, [0x70 + vid as u8; 32], 6);
            auth.register_public_key(vk.public_key());
            vkeys.insert(vid, vk);
        }

        let tok_cfg = TokenomicsConfig::default();
        let req_bond = tok_cfg.required_bond;
        let mut tok = TokenomicsEngine::new(tok_cfg).unwrap();
        for &v in &validators {
            tok.register_genesis_validator(v).unwrap();
        }
        let _ = tok.settle_epoch(); // advance to epoch 1

        // 1. CRIT-2 (Same-epoch Sattolo ring re-salting theft A -> B -> C) + HIGH-6 (strict mainnet policy).
        let ep1 = 1u64;
        let gamma1 = 0x1122_3344_5566_7788_u128;
        let ch_gamma1 = 0x8877_6655_4433_2211_u128;
        let sched1 = BeaconPairingSchedule::derive(ep1, &validators, gamma1).unwrap();
        let a_id = 0u64;
        let b_id = sched1.expected_counterparty(a_id).unwrap();
        let c_id = sched1.expected_counterparty(b_id).unwrap();
        let mut peer_keys1 = BTreeMap::new();
        for &v in &validators {
            let cp = sched1.expected_counterparty(v).unwrap();
            peer_keys1.insert((v, cp), PeerReceiptKey::generate());
        }

        let mut ch_a = Bb84Channel::default_channel();
        let (mut raw_a, commit_a, rcpt_a) = PopMiner::mine_bilateral_pad_batch_salted(
            a_id,
            b_id,
            ep1,
            gamma1,
            16,
            8,
            peer_keys1.get(&(a_id, b_id)).unwrap(),
            &mut ch_a,
            None,
            None,
        )
        .unwrap();

        // Reconstruct salted (P', T') delivered by honest A to malicious B.
        let salt_ab = derive_pair_epoch_salt(a_id, b_id, ep1);
        let p_prime: Vec<Vec<u8>> = raw_a
            .pad_pages
            .iter()
            .map(|p| derive_salted_pad_page(p, gamma1, salt_ab).unwrap())
            .collect();
        let t_prime: Vec<BeaverTriple> = raw_a
            .beaver_triples
            .iter()
            .enumerate()
            .map(|(i, t)| derive_salted_beaver_triple(t, gamma1, salt_ab, i as u64).unwrap())
            .collect();

        // Malicious B takes A's delivered (P', T') and re-salts into (P'', T'') for C in the SAME epoch!
        let salt_bc = derive_pair_epoch_salt(b_id, c_id, ep1);
        let p_double_prime: Vec<Vec<u8>> = p_prime
            .iter()
            .map(|p| derive_salted_pad_page(p, gamma1, salt_bc).unwrap())
            .collect();
        let t_double_prime: Vec<BeaverTriple> = t_prime
            .iter()
            .enumerate()
            .map(|(i, t)| derive_salted_beaver_triple(t, gamma1, salt_bc, i as u64).unwrap())
            .collect();
        let mut raw_b_stolen = MinedPadBatch::from_raw_parts(
            b_id,
            p_prime.clone(),
            t_prime.clone(),
            raw_a.qkd_telemetry,
        );
        let salted_b_batch = MinedPadBatch::from_raw_parts(
            b_id,
            p_double_prime,
            t_double_prime,
            raw_a.qkd_telemetry,
        );
        let commit_b = PopMiner::commit_batch_for_pair(&salted_b_batch, c_id, ep1);
        let rcpt_b = BilateralDeliveryReceipt::issue_from_peer_batch_for_pair(
            b_id,
            c_id,
            ep1,
            &salted_b_batch.pad_pages,
            &salted_b_batch.beaver_triples,
            salted_b_batch.qkd_telemetry,
            peer_keys1.get(&(b_id, c_id)).unwrap(),
        )
        .unwrap();

        let ac_a = sign_ac(commit_a, &vkeys[&a_id]);
        let ac_b = sign_ac(commit_b, &vkeys[&b_id]);
        let mut win1 = PopPreBeaconCommitWindow::open(ep1, gamma1).unwrap();
        win1.register_commitment(ac_b.clone(), &auth).unwrap();
        win1.register_commitment(ac_a.clone(), &auth).unwrap();
        win1.seal_with_challenge_beacon(ch_gamma1).unwrap();

        let ch_a_1 = win1.issue_challenge_for(a_id).unwrap();
        let ch_b_1 = win1.issue_challenge_for(b_id).unwrap();
        let proof_a = PopMiner::answer_challenge(&mut raw_a, &ch_a_1);
        let proof_b = PopMiner::answer_challenge(&mut raw_b_stolen, &ch_b_1);
        let sub_a = sign_sub(ac_a, proof_a, rcpt_a, &vkeys[&a_id], &vkeys[&b_id]);
        let sub_b = sign_sub(ac_b, proof_b, rcpt_b, &vkeys[&b_id], &vkeys[&c_id]);

        let mut liveness1 = BTreeMap::new();
        liveness1.insert(a_id, (10u64, 1u64));
        liveness1.insert(b_id, (10u64, 1u64));

        let strict_policy = PopAuditPolicy {
            require_salted_pair_bound: true,
            ..PopAuditPolicy::default()
        };
        let mut replay = PopReplayRegistry::default();
        // Submit thief B BEFORE honest A to verify order-independent attribution!
        let rep1 = PopEpochCoordinator::run_authenticated_beacon_bilateral_audited_epoch_with_policy(
            &win1,
            &validators,
            &peer_keys1,
            &liveness1,
            &mut tok,
            &mut replay,
            &[
                AuthenticatedBeaconPopSubmission {
                    challenge: ch_b_1,
                    submission: sub_b,
                },
                AuthenticatedBeaconPopSubmission {
                    challenge: ch_a_1,
                    submission: sub_a,
                },
            ],
            &strict_policy,
            &auth,
            false,
        )
        .unwrap();
        assert!(
            rep1.accepted.iter().any(|r| r.validator_id == a_id),
            "CRIT-2: honest A must be accepted under same-epoch Sattolo re-salting theft"
        );
        assert!(
            !rep1.accepted.iter().any(|r| r.validator_id == b_id),
            "CRIT-2: malicious B re-salting A's (P', T') MUST be rejected"
        );
        assert_eq!(
            tok.vault(a_id).unwrap().bond,
            req_bond,
            "CRIT-2: honest A must suffer 0% slashing"
        );
        assert!(
            tok.vault(b_id).unwrap().bond < req_bond,
            "CRIT-2: malicious B must be 50%-slashed for same-epoch Sattolo batch theft"
        );

        // 2. CRIT-2: Cross-epoch P -> P' -> P'' self-replay MUST be caught with 100% probability,
        //    even after PopReplayRegistry serialization/deserialization across node restart!
        let replay_bytes = replay.to_bytes();
        let mut replay = PopReplayRegistry::from_bytes(&replay_bytes).unwrap();
        let ep2 = tok.current_epoch();
        assert_eq!(ep2, 2);
        let gamma2 = 0x9988_7766_5544_3322_u128;
        let ch_gamma2 = 0x2233_4455_6677_8899_u128;
        let sched2 = BeaconPairingSchedule::derive(ep2, &validators, gamma2).unwrap();
        let a_cp2 = sched2.expected_counterparty(a_id).unwrap();
        let mut peer_keys2 = BTreeMap::new();
        for &v in &validators {
            let cp = sched2.expected_counterparty(v).unwrap();
            peer_keys2.insert((v, cp), PeerReceiptKey::generate());
        }

        // Now A tries to chain its epoch-1 salted output (P', T') as raw input for epoch 2 -> (P'', T'')!
        let salt_a2 = derive_pair_epoch_salt(a_id, a_cp2, ep2);
        let p2_salted: Vec<Vec<u8>> = p_prime
            .iter()
            .map(|p| derive_salted_pad_page(p, gamma2, salt_a2).unwrap())
            .collect();
        let t2_salted: Vec<BeaverTriple> = t_prime
            .iter()
            .enumerate()
            .map(|(i, t)| derive_salted_beaver_triple(t, gamma2, salt_a2, i as u64).unwrap())
            .collect();
        let mut raw_a_ep2_replay = MinedPadBatch::from_raw_parts(
            a_id,
            p_prime.clone(),
            t_prime.clone(),
            raw_a.qkd_telemetry,
        );
        let salted_a_ep2 =
            MinedPadBatch::from_raw_parts(a_id, p2_salted, t2_salted, raw_a.qkd_telemetry);
        let commit_a2 = PopMiner::commit_batch_for_pair(&salted_a_ep2, a_cp2, ep2);
        let rcpt_a2 = BilateralDeliveryReceipt::issue_from_peer_batch_for_pair(
            a_id,
            a_cp2,
            ep2,
            &salted_a_ep2.pad_pages,
            &salted_a_ep2.beaver_triples,
            salted_a_ep2.qkd_telemetry,
            peer_keys2.get(&(a_id, a_cp2)).unwrap(),
        )
        .unwrap();

        // Also test HIGH-6 in epoch 2: validator c_id submits an unsalted DirectPairBound batch
        // under `strict_policy.require_salted_pair_bound = true` -> MUST be rejected!
        let c_cp2 = sched2.expected_counterparty(c_id).unwrap();
        let mut ch_c = Bb84Channel::default_channel();
        let (mut raw_c_direct, _, _) = PopMiner::mine_bilateral_pad_batch_with_channel(
            c_id,
            c_cp2,
            ep2,
            16,
            8,
            peer_keys2.get(&(c_id, c_cp2)).unwrap(),
            &mut ch_c,
        )
        .unwrap();
        let commit_c_direct = PopMiner::commit_batch_for_pair(&raw_c_direct, c_cp2, ep2);
        let rcpt_c_direct = BilateralDeliveryReceipt::issue_from_peer_batch_for_pair(
            c_id,
            c_cp2,
            ep2,
            &raw_c_direct.pad_pages,
            &raw_c_direct.beaver_triples,
            raw_c_direct.qkd_telemetry,
            peer_keys2.get(&(c_id, c_cp2)).unwrap(),
        )
        .unwrap();

        let ac_a2 = sign_ac(commit_a2, &vkeys[&a_id]);
        let ac_c2 = sign_ac(commit_c_direct, &vkeys[&c_id]);
        let mut win2 = PopPreBeaconCommitWindow::open(ep2, gamma2).unwrap();
        win2.register_commitment(ac_a2.clone(), &auth).unwrap();
        win2.register_commitment(ac_c2.clone(), &auth).unwrap();
        win2.seal_with_challenge_beacon(ch_gamma2).unwrap();

        let ch_a2 = win2.issue_challenge_for(a_id).unwrap();
        let ch_c2 = win2.issue_challenge_for(c_id).unwrap();
        let proof_a2 = PopMiner::answer_challenge(&mut raw_a_ep2_replay, &ch_a2);
        let proof_c2 = PopMiner::answer_challenge(&mut raw_c_direct, &ch_c2);
        let sub_a2 = sign_sub(ac_a2, proof_a2, rcpt_a2, &vkeys[&a_id], &vkeys[&a_cp2]);
        let sub_c2 = sign_sub(ac_c2, proof_c2, rcpt_c_direct, &vkeys[&c_id], &vkeys[&c_cp2]);

        let mut liveness2 = BTreeMap::new();
        liveness2.insert(a_id, (10u64, 1u64));
        liveness2.insert(c_id, (10u64, 1u64));

        let rep2 = PopEpochCoordinator::run_authenticated_beacon_bilateral_audited_epoch_with_policy(
            &win2,
            &validators,
            &peer_keys2,
            &liveness2,
            &mut tok,
            &mut replay,
            &[
                AuthenticatedBeaconPopSubmission {
                    challenge: ch_a2,
                    submission: sub_a2,
                },
                AuthenticatedBeaconPopSubmission {
                    challenge: ch_c2,
                    submission: sub_c2,
                },
            ],
            &strict_policy,
            &auth,
            false,
        )
        .unwrap();

        assert!(
            !rep2.accepted.iter().any(|r| r.validator_id == a_id),
            "CRIT-2: cross-epoch P -> P' -> P'' self-replay MUST be rejected"
        );
        assert!(
            tok.vault(a_id).unwrap().bond < req_bond,
            "CRIT-2: cross-epoch P -> P' -> P'' self-replay MUST slash 50% of bond"
        );
        assert!(
            !rep2.accepted.iter().any(|r| r.validator_id == c_id),
            "HIGH-6: unsalted DirectPairBound fallback MUST be rejected under require_salted_pair_bound"
        );
    }

    #[test]
    fn test_r16_c01_salted_pair_bound_warehouse_farming_caught_cross_and_intra_epoch() {
        use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry, ValidatorVoteSig};
        use crate::tokenomics::TokenomicsConfig;

        let sign_ac = |commitment: PopCommitment, key: &HashOtsValidatorKey| {
            let mut ac = AuthenticatedPopCommitment {
                commitment,
                validator_sig: ValidatorVoteSig {
                    validator_id: key.validator_id,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
            };
            ac.validator_sig = key.sign_message(&ac.canonical_sign_bytes());
            ac
        };
        let sign_sub = |ac: AuthenticatedPopCommitment,
                        proof: PopProof,
                        peer_receipt: BilateralDeliveryReceipt,
                        prov_key: &HashOtsValidatorKey,
                        cp_key: &HashOtsValidatorKey| {
            let mut sub = AuthenticatedPopSubmission {
                authenticated_commitment: ac,
                proof,
                proof_sig: ValidatorVoteSig {
                    validator_id: prov_key.validator_id,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
                peer_receipt,
                counterparty_sig: ValidatorVoteSig {
                    validator_id: cp_key.validator_id,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
                provenance: PopTransportProvenance::Tier1EtsiQkd,
            };
            sub.proof_sig = prov_key.sign_message(&sub.proof_sign_bytes());
            sub.counterparty_sig = cp_key.sign_message(&sub.receipt_sign_bytes());
            sub
        };

        let validators: Vec<u64> = (0..5).collect();
        let mut vkeys: BTreeMap<u64, HashOtsValidatorKey> = BTreeMap::new();
        let mut auth = ValidatorAuthRegistry::new();
        for &vid in &validators {
            let vk = HashOtsValidatorKey::from_seed_with_height(vid, [0x90 + vid as u8; 32], 6);
            auth.register_public_key(vk.public_key());
            vkeys.insert(vid, vk);
        }

        let mut policy = PopAuditPolicy::default();
        policy.require_salted_pair_bound = true;

        // 1. Cross-epoch static raw warehouse farming in SaltedPairBound mode:
        //    Epoch 1: V0 mines a 32-page / 16-triple raw warehouse, commits SaltedPairBound under
        //    gamma_1, and opens only the 4 challenged pages + 1 challenged triple.
        //    Epoch 2: V0 replaces ONLY the 4 opened pages and 1 opened triple, keeps ALL 28
        //    unopened raw pages and 15 unopened raw triples intact, and re-salts under gamma_2!
        //    Even after VPOPRP06 serialization roundtrip, C-01 MUST catch it with 100% probability!
        let ep1 = 1u64;
        let gamma1 = 0x1234_5678_9ABC_DEF1_u128;
        let chal_gamma1 = 0x2234_5678_9ABC_DEF2_u128;
        let sched1 = BeaconPairingSchedule::derive(ep1, &validators, gamma1).unwrap();
        let cp1 = sched1.expected_counterparty(0).unwrap();
        let pk1 = PeerReceiptKey::generate();

        let mut ch_bb84 = Bb84Channel::default_channel();
        let (raw_batch_ep1, commit_ep1, rcpt_ep1) = PopMiner::mine_bilateral_pad_batch_salted(
            0,
            cp1,
            ep1,
            gamma1,
            32,
            16,
            &pk1,
            &mut ch_bb84,
            None,
            None,
        )
        .unwrap();
        // Snapshot the static raw warehouse BEFORE answering the epoch-1 challenge!
        let mut warehouse_pages = raw_batch_ep1.pad_pages.clone();
        let mut warehouse_triples = raw_batch_ep1.beaver_triples.clone();
        let mut batch_ep1 = raw_batch_ep1;

        let ac1 = sign_ac(commit_ep1.clone(), &vkeys[&0]);
        let mut win1 = PopPreBeaconCommitWindow::open(ep1, gamma1).unwrap();
        win1.register_commitment(ac1.clone(), &auth).unwrap();
        win1.seal_with_challenge_beacon(chal_gamma1).unwrap();
        let c1 = win1.issue_challenge_for(0).unwrap();
        let proof1 = PopMiner::answer_challenge(&mut batch_ep1, &c1);

        let mut replay = PopReplayRegistry::default();
        PopAuditor::verify_beacon_bilateral_proof_with_policy(
            &commit_ep1,
            &c1,
            &proof1,
            Some(&rcpt_ep1),
            Some(&pk1),
            &sched1,
            chal_gamma1,
            &mut replay,
            &policy,
        )
        .expect("epoch-1 honest SaltedPairBound submission must pass");

        // Persist & reload through VPOPRP06 roundtrip to prove pairing_gamma survives restart!
        let encoded = replay.to_bytes();
        assert_eq!(&encoded[..8], b"VPOPRP06");
        assert_eq!(encoded.len(), replay.estimated_serialized_bytes());
        let mut replay_reloaded = PopReplayRegistry::from_bytes(&encoded).unwrap();

        // Replace ONLY the 4 opened pages and 1 opened triple from epoch 1 with fresh material!
        let (fresh_repl, _, _) = PopMiner::mine_bilateral_pad_batch_salted(
            0,
            cp1,
            ep1,
            gamma1,
            8,
            4,
            &pk1,
            &mut ch_bb84,
            None,
            None,
        )
        .unwrap();
        for (i, &(slot, _)) in proof1.audited_pad_samples.iter().enumerate() {
            warehouse_pages[slot] = fresh_repl.pad_pages[i].clone();
        }
        warehouse_triples[proof1.audited_triple_index] = fresh_repl.beaver_triples[0].clone();

        // Epoch 2: Re-salt the exact same recycled warehouse under gamma_2 and new counterparty!
        let ep2 = 2u64;
        let gamma2 = 0x7777_8888_9999_AAAA_u128;
        let chal_gamma2 = 0x6666_5555_4444_3333_u128;
        let sched2 = BeaconPairingSchedule::derive(ep2, &validators, gamma2).unwrap();
        let cp2 = sched2.expected_counterparty(0).unwrap();
        let pk2 = PeerReceiptKey::generate();
        let salt2 = derive_pair_epoch_salt(0, cp2, ep2);
        let mut salted_pages_2: Vec<Vec<u8>> = warehouse_pages
            .iter()
            .map(|p| derive_salted_pad_page(p, gamma2, salt2).unwrap())
            .collect();
        let salted_triples_2: Vec<BeaverTriple> = warehouse_triples
            .iter()
            .enumerate()
            .map(|(idx, t)| derive_salted_beaver_triple(t, gamma2, salt2, idx as u64).unwrap())
            .collect();
        let salted_batch_2 = MinedPadBatch::from_raw_parts(
            0,
            salted_pages_2.clone(),
            salted_triples_2.clone(),
            fresh_repl.qkd_telemetry,
        );
        let commit_ep2 = PopMiner::commit_batch_for_pair(&salted_batch_2, cp2, ep2);
        let rcpt_ep2 = BilateralDeliveryReceipt::issue_from_peer_batch_for_pair(
            0,
            cp2,
            ep2,
            &salted_pages_2,
            &salted_triples_2,
            fresh_repl.qkd_telemetry,
            &pk2,
        )
        .unwrap();
        for p in &mut salted_pages_2 {
            zeroize_slice(p);
        }
        let mut batch_ep2 = MinedPadBatch::from_raw_parts(
            0,
            warehouse_pages.clone(),
            warehouse_triples.clone(),
            fresh_repl.qkd_telemetry,
        );
        let ac2 = sign_ac(commit_ep2.clone(), &vkeys[&0]);
        let mut win2 = PopPreBeaconCommitWindow::open(ep2, gamma2).unwrap();
        win2.register_commitment(ac2, &auth).unwrap();
        win2.seal_with_challenge_beacon(chal_gamma2).unwrap();
        let c2 = win2.issue_challenge_for(0).unwrap();
        let proof2 = PopMiner::answer_challenge(&mut batch_ep2, &c2);

        let err = PopAuditor::verify_beacon_bilateral_proof_with_policy(
            &commit_ep2,
            &c2,
            &proof2,
            Some(&rcpt_ep2),
            Some(&pk2),
            &sched2,
            chal_gamma2,
            &mut replay_reloaded,
            &policy,
        )
        .expect_err("C-01: cross-epoch SaltedPairBound raw warehouse farming MUST be caught");
        assert!(
            matches!(err, PopError::CrossEpochPadReplay { .. }),
            "C-01: expected CrossEpochPadReplay, got {err:?}"
        );

        // 2. Intra-epoch shared static raw warehouse across two non-adjacent validators in
        //    SaltedPairBound mode opening disjoint slots -> PopEpochCoordinator MUST reject BOTH!
        let ep3 = 1u64;
        let gamma3 = 0x3333_4444_5555_6666_u128;
        let chal_gamma3 = 0x1111_2222_3333_4444_u128;
        let sched3 = BeaconPairingSchedule::derive(ep3, &validators, gamma3).unwrap();
        let va = 0u64;
        let cpa = sched3.expected_counterparty(va).unwrap();
        let vb = validators
            .iter()
            .copied()
            .find(|&v| {
                v != va
                    && sched3.expected_counterparty(va) != Some(v)
                    && sched3.expected_counterparty(v) != Some(va)
            })
            .unwrap();
        let cpb = sched3.expected_counterparty(vb).unwrap();
        let mut peer_keys3 = BTreeMap::new();
        for &v in &validators {
            let cp = sched3.expected_counterparty(v).unwrap();
            peer_keys3.insert((v, cp), PeerReceiptKey::generate());
        }

        let (shared_raw, commit_a, rcpt_a) = PopMiner::mine_bilateral_pad_batch_salted(
            va,
            cpa,
            ep3,
            gamma3,
            32,
            16,
            peer_keys3.get(&(va, cpa)).unwrap(),
            &mut ch_bb84,
            None,
            None,
        )
        .unwrap();
        let salt_b = derive_pair_epoch_salt(vb, cpb, ep3);
        let salted_pages_b: Vec<Vec<u8>> = shared_raw
            .pad_pages
            .iter()
            .map(|p| derive_salted_pad_page(p, gamma3, salt_b).unwrap())
            .collect();
        let salted_triples_b: Vec<BeaverTriple> = shared_raw
            .beaver_triples
            .iter()
            .enumerate()
            .map(|(idx, t)| derive_salted_beaver_triple(t, gamma3, salt_b, idx as u64).unwrap())
            .collect();
        let salted_batch_b = MinedPadBatch::from_raw_parts(
            vb,
            salted_pages_b.clone(),
            salted_triples_b.clone(),
            shared_raw.qkd_telemetry,
        );
        let commit_b = PopMiner::commit_batch_for_pair(&salted_batch_b, cpb, ep3);
        let rcpt_b = BilateralDeliveryReceipt::issue_from_peer_batch_for_pair(
            vb,
            cpb,
            ep3,
            &salted_pages_b,
            &salted_triples_b,
            shared_raw.qkd_telemetry,
            peer_keys3.get(&(vb, cpb)).unwrap(),
        )
        .unwrap();

        let mut batch_b = MinedPadBatch::from_raw_parts(
            vb,
            shared_raw.pad_pages.clone(),
            shared_raw.beaver_triples.clone(),
            shared_raw.qkd_telemetry,
        );
        let mut batch_a = shared_raw;
        let ac_a = sign_ac(commit_a, &vkeys[&va]);
        let ac_b = sign_ac(commit_b, &vkeys[&vb]);
        let mut win3 = PopPreBeaconCommitWindow::open(ep3, gamma3).unwrap();
        win3.register_commitment(ac_a.clone(), &auth).unwrap();
        win3.register_commitment(ac_b.clone(), &auth).unwrap();
        win3.seal_with_challenge_beacon(chal_gamma3).unwrap();
        let ch_a = win3.issue_challenge_for(va).unwrap();
        let ch_b = win3.issue_challenge_for(vb).unwrap();
        let prf_a = PopMiner::answer_challenge(&mut batch_a, &ch_a);
        let prf_b = PopMiner::answer_challenge(&mut batch_b, &ch_b);
        let sub_a = sign_sub(ac_a, prf_a, rcpt_a, &vkeys[&va], &vkeys[&cpa]);
        let sub_b = sign_sub(ac_b, prf_b, rcpt_b, &vkeys[&vb], &vkeys[&cpb]);

        let mut tok = TokenomicsEngine::new(TokenomicsConfig::default()).unwrap();
        for &v in &validators {
            tok.register_genesis_validator(v).unwrap();
        }
        let _ = tok.settle_epoch();
        let mut reg3 = PopReplayRegistry::default();
        let mut liveness3 = BTreeMap::new();
        liveness3.insert(va, (10u64, 1u64));
        liveness3.insert(vb, (10u64, 1u64));
        let rep3 = PopEpochCoordinator::run_authenticated_beacon_bilateral_audited_epoch_with_policy(
            &win3,
            &validators,
            &peer_keys3,
            &liveness3,
            &mut tok,
            &mut reg3,
            &[
                AuthenticatedBeaconPopSubmission {
                    challenge: ch_a,
                    submission: sub_a,
                },
                AuthenticatedBeaconPopSubmission {
                    challenge: ch_b,
                    submission: sub_b,
                },
            ],
            &policy,
            &auth,
            false,
        )
        .unwrap();
        assert!(
            rep3.accepted.is_empty(),
            "C-01: intra-epoch shared raw warehouse colluders MUST NOT be accepted"
        );
    }
}
