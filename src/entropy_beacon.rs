//! Unbiasable, Unabortable Information-Theoretic Distributed Entropy Beacon
//! and Autonomous Protocol Epoch Scheduler for Vernam (VRNM).
//!
//! Zero external crates, zero computational cryptography (no SHA-256, VDF, BLS,
//! RSA, ECDSA, or AES). Every security property holds unconditionally over the
//! Mersenne prime field `F_(2^127 - 1)`:
//!
//! - **Unpredictability (Perfect Secrecy):** Each validator `i` commits its
//!   uniform secret `s_i in F_p` via a symmetric bivariate polynomial
//!   `F_i(x, y)` of degree `(t - 1, t - 1)` where `t = 2f + 1` for `N = 3f + 1`.
//!   Any coalition of up to `t - 1` (hence any `<= f` Byzantine) validators
//!   learns strictly zero bits about `s_i` prior to the Reveal phase.
//! - **Commit-Phase Degree Consistency & IC-MAC Verification:** Shares are
//!   delivered over single-use OTP + Carter-Wegman MAC envelopes. Peers verify
//!   zero-leakage pairwise symmetry `F_i(x_j, x_k) == F_i(x_k, x_j)` and
//!   Rabin-Ben-Or information-checking MACs before any secret is revealed,
//!   detecting and excluding malicious dealers sending degree `> t - 1` shares.
//! - **Unabortability & Zero Bias:** Once the qualified dealer set `C` is locked
//!   at the end of Commit, even if up to `f` Byzantine validators see all honest
//!   reveals and abort (or broadcast false reveals), the remaining `N - f >= t`
//!   honest validators broadcast their IC-MAC-authenticated shares and
//!   deterministically reconstruct the aborted secret via Lagrange interpolation,
//!   yielding the exact same unbiasable beacon `Gamma_e = sum_{i in C} s_i mod p`.
//! - **Purely Information-Theoretic Derivation:** Leader schedules, Proof-of-Pad
//!   challenge scalars, and unpredictable audit slot indices are derived from
//!   `Gamma_e` using bijective polynomial mixing (`x -> x^5 mod (2^127 - 1)`)
//!   with zero modulo bias.
//! - **Autonomous Epoch Clock:** Deterministic height-driven state machine
//!   triggering `Beacon -> Proof-of-Pad Audit -> PSS Refresh` at exact epoch
//!   boundaries with zero admin APIs.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::error::Error;
use std::fmt;

use crate::field::{
    PRIME_P, add_mod, ct_eq_16, fill_os_random, mul_mod, random_field_elem,
    random_nonzero_field_elem, reduce, sub_mod, try_inv_mod, zeroize_slice, zeroize_u128,
};

// ============================================================================
// Purely Algebraic Domain Separation & Bijective Mixing Constants in F_p
// ============================================================================

const DOMAIN_LEADER_ORDER: u128 = 0x4C45_4144_4552_5F4F_5244_4552_0001;
const DOMAIN_POP_CHALLENGE: u128 = 0x504F_505F_4348_414C_4C45_4E47_0002;
const DOMAIN_AUDIT_SLOTS: u128 = 0x4155_4449_545F_534C_4F54_5300_0003;

// Distinct non-zero field constants (< PRIME_P) for bijective polynomial mixing.
const MIX_K1: u128 = 0x5A17_9C3B_7E2D_4F61_138B_9D4E_6A2F_11C5;
const MIX_K2: u128 = 0x3D6F_2A89_B41C_5E73_71A3_28E9_C54B_39D7;
const MIX_K3: u128 = 0x6B29_E147_8C35_A91D_4F72_63B8_1D9E_52A3;
const MIX_K4: u128 = 0x29E4_7C51_D38B_6A19_5E47_8B23_9F61_74C9;
const MIX_K5: u128 = 0x71C3_85A9_4E27_B61D_3A95_C4E1_278B_6D3F;
const MIX_K6: u128 = 0x48A7_3E91_6C53_D28F_1B79_E463_8A2D_5F1B;
const MIX_K7: u128 = 0x1F83_B62D_9A47_5C1E_6D39_4B85_7E12_93A7;
const MIX_K8: u128 = 0x54D9_1B73_E285_4A6C_29F1_7C48_3B6E_81D3;
const MIX_K9: u128 = 0x67E1_49C3_2B8D_75A1_8E37_51C9_4D2A_3F6B;

// ============================================================================
// Configuration, Phases, and Errors
// ============================================================================

/// Configuration for a `(threshold, num_validators)` beacon committee.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BeaconConfig {
    /// Polynomial reconstruction & privacy threshold `t` (degree `d = t - 1`).
    /// For BFT `N = 3f + 1`, `t = f + 1` (`d = f`) giving full BGW/Reed-Solomon unique-decoding
    /// distance `N - d = 2f + 1 >= 2d + 1` (C-05).
    pub threshold: usize,
    /// Total number of validators `N`.
    pub num_validators: usize,
    /// Maximum Byzantine validators `f` tolerated without aborting (`(N - 1) / 3` for BFT).
    pub max_faults: usize,
}

impl BeaconConfig {
    /// Standard BGW/BFT IT-VSS configuration for `N` validators:
    /// `f = (N - 1) / 3`, `threshold = f + 1` (polynomial degree `d = f`), and BFT quorum
    /// `quorum() = N - f = 2f + 1` so `N - f >= 2d + 1` guarantees unique decoding against `f`
    /// colluding Byzantine nodes including dealer + partner coalitions (C-05).
    pub fn bft(num_validators: usize) -> Result<Self, BeaconError> {
        if num_validators == 0 {
            return Err(BeaconError::InvalidConfig(
                "num_validators must be >= 1".to_string(),
            ));
        }
        let max_faults = (num_validators - 1) / 3;
        let threshold = max_faults + 1;
        Self::new(threshold, num_validators)
    }

    /// Custom `(threshold, num_validators)` configuration enforcing BGW unique-decoding distance
    /// `2 * (threshold - 1) + 1 <= num_validators - max_faults` (C-05).
    pub fn new(threshold: usize, num_validators: usize) -> Result<Self, BeaconError> {
        if num_validators == 0 {
            return Err(BeaconError::InvalidConfig(
                "num_validators must be >= 1".to_string(),
            ));
        }
        if num_validators > u32::MAX as usize {
            return Err(BeaconError::InvalidConfig(format!(
                "num_validators ({num_validators}) exceeds u32::MAX"
            )));
        }
        if threshold == 0 || threshold > num_validators {
            return Err(BeaconError::InvalidConfig(format!(
                "threshold ({threshold}) must satisfy 1 <= threshold <= num_validators ({num_validators})"
            )));
        }
        // Guard against overflow in bivariate matrix allocation and share payload serialization.
        if threshold.checked_mul(threshold).is_none()
            || num_validators
                .checked_mul(6)
                .and_then(|v| v.checked_add(threshold))
                .and_then(|v| v.checked_mul(16))
                .is_none()
        {
            return Err(BeaconError::InvalidConfig(
                "beacon config dimensions overflow usize".to_string(),
            ));
        }
        let max_faults = (threshold - 1)
            .min((num_validators - 1) / 3)
            .min(num_validators - threshold);
        // C-05: Enforce unique Reed-Solomon decoding distance `N - f >= 2d + 1` where `d = t - 1`.
        let degree = threshold - 1;
        let min_honest = num_validators - max_faults;
        if degree.saturating_mul(2).saturating_add(1) > min_honest {
            return Err(BeaconError::InvalidConfig(format!(
                "polynomial degree d={degree} violates BGW unique decoding bound 2d+1 <= N-f ({min_honest})"
            )));
        }
        Ok(Self {
            threshold,
            num_validators,
            max_faults,
        })
    }

    /// BFT honest-majority quorum size `N - f` (`2f + 1` for `N = 3f + 1`) required for
    /// public complaint resolutions and maximal honest-clique reconstruction (C-05).
    #[inline]
    pub const fn quorum(&self) -> usize {
        self.num_validators - self.max_faults
    }

    /// Exact plaintext byte length of a serialized `SecretShareRecord` for this config.
    pub const fn share_payload_bytes(&self) -> usize {
        // row_poly (threshold u128s) + ic_holder_tags (3*N u128s) + ic_verifier_keys (3*N u128s)
        (self.threshold + 6 * self.num_validators) * 16
    }

    #[inline]
    fn check_validator(&self, validator_id: u32) -> Result<(), BeaconError> {
        if (validator_id as usize) >= self.num_validators {
            return Err(BeaconError::InvalidValidatorId {
                validator_id,
                num_validators: self.num_validators,
            });
        }
        Ok(())
    }
}

/// Lifecycle phase of a `VernamBeacon` epoch round.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BeaconPhase {
    /// Phase 1: Secret sharing, OTP+CW-MAC delivery, pairwise symmetry checks, and IC-MAC checks.
    Commit,
    /// Phase 2: Qualified dealers locked; direct polynomial reveals and Lagrange recovery of aborts.
    Reveal,
    /// Phase 3: Unbiasable `EpochBeaconOutput` finalized.
    Finalized,
}

/// Errors returned by `VernamBeacon`, polynomial primitives, or `AutonomousEpochClock`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BeaconError {
    InvalidConfig(String),
    InvalidValidatorId {
        validator_id: u32,
        num_validators: usize,
    },
    WrongEpoch {
        expected: u64,
        got: u64,
    },
    WrongPhase {
        expected: BeaconPhase,
        got: BeaconPhase,
    },
    MacVerificationFailed {
        dealer: u32,
        recipient: u32,
    },
    OtpKeyAlreadyConsumed {
        dealer: u32,
        recipient: u32,
    },
    CorruptedPayload {
        dealer: u32,
        recipient: u32,
    },
    InconsistentShares {
        dealer: u32,
        reason: String,
    },
    InsufficientShares {
        dealer: u32,
        have: usize,
        need: usize,
    },
    InsufficientQualifiedDealers {
        have: usize,
        need: usize,
    },
    DuplicateSubmission {
        validator_id: u32,
    },
    DealerDisqualified {
        dealer: u32,
    },
    InvalidReveal {
        dealer: u32,
        reason: String,
    },
    InvalidEvaluationPoint(String),
    InvalidPipelineTransition {
        expected: EpochPipelineStage,
        got: EpochPipelineStage,
    },
    MissingBeaconOutput,
}

impl fmt::Display for BeaconError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidConfig(msg) => write!(f, "invalid beacon config: {msg}"),
            Self::InvalidValidatorId {
                validator_id,
                num_validators,
            } => write!(
                f,
                "validator_id {validator_id} out of range 0..{num_validators}"
            ),
            Self::WrongEpoch { expected, got } => {
                write!(f, "wrong epoch: expected {expected}, got {got}")
            }
            Self::WrongPhase { expected, got } => {
                write!(f, "wrong beacon phase: expected {expected:?}, got {got:?}")
            }
            Self::MacVerificationFailed { dealer, recipient } => {
                write!(
                    f,
                    "Carter-Wegman MAC verification failed for dealer {dealer} -> recipient {recipient}"
                )
            }
            Self::OtpKeyAlreadyConsumed { dealer, recipient } => {
                write!(
                    f,
                    "single-use OTP channel key already consumed for dealer {dealer} -> recipient {recipient}"
                )
            }
            Self::CorruptedPayload { dealer, recipient } => {
                write!(
                    f,
                    "corrupted share payload from dealer {dealer} -> recipient {recipient}"
                )
            }
            Self::InconsistentShares { dealer, reason } => {
                write!(f, "inconsistent shares from dealer {dealer}: {reason}")
            }
            Self::InsufficientShares { dealer, have, need } => {
                write!(
                    f,
                    "insufficient shares for dealer {dealer}: have {have}, need {need}"
                )
            }
            Self::InsufficientQualifiedDealers { have, need } => {
                write!(
                    f,
                    "insufficient qualified dealers: have {have}, need {need}"
                )
            }
            Self::DuplicateSubmission { validator_id } => {
                write!(f, "duplicate submission from validator {validator_id}")
            }
            Self::DealerDisqualified { dealer } => {
                write!(f, "dealer {dealer} is disqualified")
            }
            Self::InvalidReveal { dealer, reason } => {
                write!(f, "invalid reveal from dealer {dealer}: {reason}")
            }
            Self::InvalidEvaluationPoint(msg) => write!(f, "invalid evaluation point: {msg}"),
            Self::InvalidPipelineTransition { expected, got } => {
                write!(
                    f,
                    "invalid epoch pipeline transition: expected {expected:?}, got {got:?}"
                )
            }
            Self::MissingBeaconOutput => write!(f, "epoch beacon output not yet finalized"),
        }
    }
}

impl Error for BeaconError {}

// ============================================================================
// Field Polynomial & Lagrange Interpolation Primitives over F_(2^127 - 1)
// ============================================================================

/// Non-zero Shamir evaluation coordinate `x_j = j + 1` in `F_p` for validator `j`.
#[inline(always)]
pub const fn validator_eval_x(validator_id: u32) -> u128 {
    (validator_id as u128) + 1
}

/// Evaluate polynomial `coeffs[0] + coeffs[1]*x + ... + coeffs[d]*x^d` mod `PRIME_P` via Horner's method.
pub fn eval_poly(coeffs: &[u128], x: u128) -> u128 {
    let x = reduce(x);
    let mut acc = 0u128;
    for &c in coeffs.iter().rev() {
        acc = add_mod(mul_mod(acc, x), reduce(c));
    }
    acc
}

/// Lagrange interpolation of `(x_i, y_i)` points at arbitrary coordinate `target_x` in `F_p`.
///
/// Validates that `points` is non-empty and all `x_i` are distinct modulo `PRIME_P`.
pub fn lagrange_interpolate_at(
    points: &[(u128, u128)],
    target_x: u128,
) -> Result<u128, BeaconError> {
    if points.is_empty() {
        return Err(BeaconError::InvalidEvaluationPoint(
            "cannot interpolate empty point set".to_string(),
        ));
    }
    let target_x = reduce(target_x);

    // Check pairwise distinct x coordinates modulo PRIME_P.
    for i in 0..points.len() {
        let xi = reduce(points[i].0);
        for &(xj_raw, _) in &points[(i + 1)..] {
            if xi == reduce(xj_raw) {
                return Err(BeaconError::InvalidEvaluationPoint(format!(
                    "duplicate x coordinate {xi}"
                )));
            }
        }
    }

    let mut result = 0u128;
    for (i, &(xi_raw, yi_raw)) in points.iter().enumerate() {
        let xi = reduce(xi_raw);
        let yi = reduce(yi_raw);

        // Short-circuit if target_x coincides with an evaluation point.
        if target_x == xi {
            return Ok(yi);
        }

        let mut num = 1u128;
        let mut den = 1u128;
        for (j, &(xj_raw, _)) in points.iter().enumerate() {
            if i == j {
                continue;
            }
            let xj = reduce(xj_raw);
            num = mul_mod(num, sub_mod(target_x, xj));
            den = mul_mod(den, sub_mod(xi, xj));
        }

        let inv_den = try_inv_mod(den).ok_or_else(|| {
            BeaconError::InvalidEvaluationPoint(
                "duplicate evaluation coordinate produced zero Lagrange denominator".to_string(),
            )
        })?;
        let lambda_i = mul_mod(num, inv_den);
        result = add_mod(result, mul_mod(yi, lambda_i));
    }

    Ok(result)
}

/// Reconstruct secret `f(0)` from `(x_i, f(x_i))` points via Lagrange interpolation in `F_p`.
///
/// Validates all `x_i` are non-zero and pairwise distinct.
pub fn lagrange_interpolate_at_zero(points: &[(u128, u128)]) -> Result<u128, BeaconError> {
    for &(x_raw, _) in points {
        if reduce(x_raw) == 0 {
            return Err(BeaconError::InvalidEvaluationPoint(
                "share evaluation coordinate x cannot be 0".to_string(),
            ));
        }
    }
    lagrange_interpolate_at(points, 0)
}

/// Verify that ALL supplied points `(x_i, y_i)` lie on a single polynomial of
/// degree `<= threshold - 1` over `F_(2^127 - 1)`.
///
/// Returns `Ok(true)` if consistent, `Ok(false)` if any point deviates from the
/// unique degree-`(threshold - 1)` polynomial interpolated from the first `threshold` points.
pub fn verify_degree_consistency(
    points: &[(u128, u128)],
    threshold: usize,
) -> Result<bool, BeaconError> {
    if threshold == 0 {
        return Err(BeaconError::InvalidConfig(
            "threshold must be >= 1".to_string(),
        ));
    }
    if points.len() < threshold {
        return Err(BeaconError::InsufficientShares {
            dealer: 0,
            have: points.len(),
            need: threshold,
        });
    }

    // Validate distinctness across ALL points.
    for i in 0..points.len() {
        let xi = reduce(points[i].0);
        for &(xj_raw, _) in &points[(i + 1)..] {
            if xi == reduce(xj_raw) {
                return Err(BeaconError::InvalidEvaluationPoint(format!(
                    "duplicate x coordinate {xi}"
                )));
            }
        }
    }

    let basis = &points[..threshold];
    for &(xk, yk) in &points[threshold..] {
        let expected = lagrange_interpolate_at(basis, xk)?;
        if expected != reduce(yk) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Bijective power map `x -> x^5 mod (2^127 - 1)`.
///
/// Since `2^126 - 1 === 3 (mod 5)`, `gcd(5, PRIME_P - 1) = 1`, making `x -> x^5`
/// an exact permutation on `F_(2^127 - 1)` in 3 field multiplications.
#[inline(always)]
fn pow5_mod(x: u128) -> u128 {
    let x = reduce(x);
    let x2 = mul_mod(x, x);
    let x4 = mul_mod(x2, x2);
    mul_mod(x4, x)
}

/// Purely information-theoretic bijective derivation over `F_(2^127 - 1)`.
///
/// For any fixed `(epoch, domain, subject, counter)`, the map `gamma -> output`
/// is a composition of invertible affine maps and the bijection `x -> x^5`,
/// hence an exact bijection on `F_p` (zero statistical bias whenever `gamma` is uniform).
#[inline]
fn derive_field_elem_raw(
    gamma: u128,
    epoch: u64,
    domain: u128,
    subject: u64,
    counter: u64,
) -> u128 {
    let s0 = pow5_mod(add_mod(reduce(gamma), MIX_K1));
    let s1 = pow5_mod(add_mod(
        mul_mod(s0, MIX_K2),
        add_mod(reduce(epoch as u128), MIX_K3),
    ));
    let s2 = pow5_mod(add_mod(
        mul_mod(s1, MIX_K4),
        add_mod(reduce(domain), MIX_K5),
    ));
    let s3 = pow5_mod(add_mod(
        mul_mod(s2, MIX_K6),
        add_mod(reduce(subject as u128), MIX_K7),
    ));
    pow5_mod(add_mod(
        mul_mod(s3, MIX_K8),
        add_mod(reduce(counter as u128), MIX_K9),
    ))
}

// ============================================================================
// Single-Use OTP + Carter-Wegman MAC Envelope (100% IT-Secure)
// ============================================================================

/// Carter-Wegman polynomial universal MAC over `F_(2^127 - 1)` (Encrypt-then-MAC).
///
/// Encodes `(epoch, dealer_id, recipient_id, ciphertext.len())` plus 15-byte
/// (120-bit, strictly `< PRIME_P`) ciphertext blocks via Horner evaluation, then
/// adds the single-use pad `cw_mask`. Forgery probability `<= (blocks + 5) / (2^127 - 1)`.
pub fn cw_mac_envelope(
    cw_r: u128,
    cw_mask: u128,
    epoch: u64,
    dealer_id: u32,
    recipient_id: u32,
    ciphertext: &[u8],
) -> [u8; 16] {
    let r = reduce(cw_r);
    let mut acc = 0u128;

    // Bind structured header fields and exact byte length (prevents truncation/padding collisions).
    let header_elems = [
        reduce(epoch as u128),
        reduce(dealer_id as u128),
        reduce(recipient_id as u128),
        reduce(ciphertext.len() as u128),
    ];
    for elem in header_elems {
        acc = mul_mod(add_mod(acc, elem), r);
    }

    // Absorb ciphertext in 15-byte blocks (120 bits < 2^127 - 1).
    for chunk in ciphertext.chunks(15) {
        let mut buf = [0u8; 16];
        buf[..chunk.len()].copy_from_slice(chunk);
        let block = u128::from_le_bytes(buf);
        acc = mul_mod(add_mod(acc, block), r);
    }

    let tag = add_mod(acc, reduce(cw_mask));
    tag.to_le_bytes()
}

fn cw_mac_envelope_with_auth(
    cw_r: u128,
    cw_mask: u128,
    epoch: u64,
    dealer_id: u32,
    recipient_id: u32,
    ciphertext: &[u8],
    retransmit_auth_ct: Option<&[u8; 32]>,
) -> [u8; 16] {
    let r = reduce(cw_r);
    let mut acc = 0u128;

    // Bind structured header fields, exact byte length, and retransmit-auth flag (prevents
    // truncation/padding collisions and stripping or injecting `retransmit_auth_ct`, H-18).
    let header_elems = [
        reduce(epoch as u128),
        reduce(dealer_id as u128),
        reduce(recipient_id as u128),
        reduce(ciphertext.len() as u128),
        if retransmit_auth_ct.is_some() { 1u128 } else { 0u128 },
    ];
    for elem in header_elems {
        acc = mul_mod(add_mod(acc, elem), r);
    }

    // Absorb ciphertext in 15-byte blocks (120 bits < 2^127 - 1).
    for chunk in ciphertext.chunks(15) {
        let mut buf = [0u8; 16];
        buf[..chunk.len()].copy_from_slice(chunk);
        let block = u128::from_le_bytes(buf);
        acc = mul_mod(add_mod(acc, block), r);
    }

    if let Some(auth_ct) = retransmit_auth_ct {
        for chunk in auth_ct.chunks(15) {
            let mut buf = [0u8; 16];
            buf[..chunk.len()].copy_from_slice(chunk);
            let block = u128::from_le_bytes(buf);
            acc = mul_mod(add_mod(acc, block), r);
        }
    }

    let tag = add_mod(acc, reduce(cw_mask));
    tag.to_le_bytes()
}

/// Derive a one-time 32-byte keystream from a fresh single-use `OtpChannelKey`'s CW MAC scalars
/// to transport the dealer's initial pairwise auth key `(cw_r, cw_mask)` inside a retransmitted
/// Commit envelope without increasing OTP pad length (`H-18`).
fn derive_retransmit_auth_keystream(
    fresh_cw_r: u128,
    fresh_cw_mask: u128,
    epoch: u64,
    dealer_id: u32,
    recipient_id: u32,
) -> [u8; 32] {
    let mut pre = [0u8; 24 + 16 + 16 + 8 + 4 + 4];
    pre[0..24].copy_from_slice(b"VRNM_BEACON_RETX_AUTH_V1");
    pre[24..40].copy_from_slice(&fresh_cw_r.to_le_bytes());
    pre[40..56].copy_from_slice(&fresh_cw_mask.to_le_bytes());
    pre[56..64].copy_from_slice(&epoch.to_le_bytes());
    pre[64..68].copy_from_slice(&dealer_id.to_le_bytes());
    pre[68..72].copy_from_slice(&recipient_id.to_le_bytes());
    let ks = crate::keccak::sha3_256(&pre);
    zeroize_slice(&mut pre);
    ks
}

struct OtpChannelSecret {
    otp_pad: Vec<u8>,
    cw_r: u128,
    cw_mask: u128,
}

impl Drop for OtpChannelSecret {
    fn drop(&mut self) {
        zeroize_slice(&mut self.otp_pad);
        zeroize_u128(&mut self.cw_r);
        zeroize_u128(&mut self.cw_mask);
    }
}

/// Single-use pairwise OTP encryption pad + Carter-Wegman MAC key.
///
/// Strictly one-shot (MED-09): the first `seal`/`open` atomically takes and volatile-zeroizes
/// the pad material; any reuse attempt fails closed with `BeaconError::OtpKeyAlreadyConsumed`.
/// `Debug` output is redacted.
pub struct OtpChannelKey {
    pad_len: usize,
    secret: std::sync::Mutex<Option<OtpChannelSecret>>,
}

impl OtpChannelKey {
    /// Generate a fresh single-use OTP+CW-MAC key of exact `pad_len` bytes from OS entropy.
    pub fn generate(pad_len: usize) -> Self {
        let mut otp_pad = vec![0u8; pad_len];
        fill_os_random(&mut otp_pad);
        let cw_r = random_nonzero_field_elem();
        let cw_mask = random_field_elem();
        Self {
            pad_len,
            secret: std::sync::Mutex::new(Some(OtpChannelSecret {
                otp_pad,
                cw_r,
                cw_mask,
            })),
        }
    }

    /// Generate a matched pair `(sender_key, recipient_key)` for a single peer-to-peer message.
    pub fn generate_pair(pad_len: usize) -> (Self, Self) {
        let mut otp_pad = vec![0u8; pad_len];
        fill_os_random(&mut otp_pad);
        let cw_r = random_nonzero_field_elem();
        let cw_mask = random_field_elem();
        let sender = Self {
            pad_len,
            secret: std::sync::Mutex::new(Some(OtpChannelSecret {
                otp_pad: otp_pad.clone(),
                cw_r,
                cw_mask,
            })),
        };
        let recipient = Self {
            pad_len,
            secret: std::sync::Mutex::new(Some(OtpChannelSecret {
                otp_pad,
                cw_r,
                cw_mask,
            })),
        };
        (sender, recipient)
    }

    /// Generate a matched pair sized exactly for a `BeaconConfig` share envelope.
    pub fn generate_pair_for_config(config: &BeaconConfig) -> (Self, Self) {
        Self::generate_pair(config.share_payload_bytes())
    }

    /// Length of the single-use OTP pad in bytes.
    pub fn pad_len(&self) -> usize {
        self.pad_len
    }

    /// Returns `true` if this single-use key has already been consumed and wiped.
    pub fn is_consumed(&self) -> bool {
        self.secret
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .is_none()
    }

    fn take_secret(&self) -> Option<OtpChannelSecret> {
        self.secret
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take()
    }
}

impl Drop for OtpChannelKey {
    fn drop(&mut self) {
        let _ = self.take_secret();
    }
}

impl fmt::Debug for OtpChannelKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OtpChannelKey")
            .field("pad_len", &self.pad_len)
            .field("consumed", &self.is_consumed())
            .field("otp_pad", &"<REDACTED>")
            .field("cw_r", &"<REDACTED>")
            .field("cw_mask", &"<REDACTED>")
            .finish()
    }
}

/// Information-theoretically encrypted & authenticated share envelope.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShareEnvelope {
    pub epoch: u64,
    pub dealer_id: u32,
    pub recipient_id: u32,
    pub ciphertext: Vec<u8>,
    pub mac_tag: [u8; 16],
    /// H-18: On Commit envelope retransmission, carries the dealer's initial `(cw_r, cw_mask)`
    /// pairwise auth key masked under the fresh single-use channel key and authenticated by
    /// `mac_tag`, preventing permanent pairwise auth desync when the original envelope was lost.
    pub retransmit_auth_ct: Option<[u8; 32]>,
}

impl ShareEnvelope {
    /// Encrypt `plaintext` with single-use OTP and authenticate ciphertext with Carter-Wegman MAC,
    /// atomically consuming and zeroizing `key` so pad/MAC reuse is impossible (MED-09).
    pub fn seal(
        epoch: u64,
        dealer_id: u32,
        recipient_id: u32,
        plaintext: &[u8],
        key: &OtpChannelKey,
    ) -> Result<Self, BeaconError> {
        let (env, _auth) =
            Self::seal_extract_auth(epoch, dealer_id, recipient_id, plaintext, key, None)?;
        Ok(env)
    }

    /// Move-only variant of [`ShareEnvelope::seal`] consuming `key` by value (MED-09).
    pub fn seal_once(
        epoch: u64,
        dealer_id: u32,
        recipient_id: u32,
        plaintext: &[u8],
        key: OtpChannelKey,
    ) -> Result<Self, BeaconError> {
        Self::seal(epoch, dealer_id, recipient_id, plaintext, &key)
    }

    fn seal_extract_auth(
        epoch: u64,
        dealer_id: u32,
        recipient_id: u32,
        plaintext: &[u8],
        key: &OtpChannelKey,
        preserve_initial_auth: Option<(u128, u128)>,
    ) -> Result<(Self, (u128, u128)), BeaconError> {
        if key.pad_len < plaintext.len() {
            return Err(BeaconError::CorruptedPayload {
                dealer: dealer_id,
                recipient: recipient_id,
            });
        }
        let Some(secret) = key.take_secret() else {
            return Err(BeaconError::OtpKeyAlreadyConsumed {
                dealer: dealer_id,
                recipient: recipient_id,
            });
        };
        if secret.otp_pad.len() < plaintext.len() {
            return Err(BeaconError::CorruptedPayload {
                dealer: dealer_id,
                recipient: recipient_id,
            });
        }
        let mut ciphertext = vec![0u8; plaintext.len()];
        for i in 0..plaintext.len() {
            ciphertext[i] = plaintext[i] ^ secret.otp_pad[i];
        }
        let retransmit_auth_ct = preserve_initial_auth.map(|(init_r, init_mask)| {
            let mut ks = derive_retransmit_auth_keystream(
                secret.cw_r,
                secret.cw_mask,
                epoch,
                dealer_id,
                recipient_id,
            );
            let mut plain_auth = [0u8; 32];
            plain_auth[0..16].copy_from_slice(&init_r.to_le_bytes());
            plain_auth[16..32].copy_from_slice(&init_mask.to_le_bytes());
            let mut ct = [0u8; 32];
            for i in 0..32 {
                ct[i] = plain_auth[i] ^ ks[i];
            }
            zeroize_slice(&mut plain_auth);
            zeroize_slice(&mut ks);
            ct
        });
        let mac_tag = cw_mac_envelope_with_auth(
            secret.cw_r,
            secret.cw_mask,
            epoch,
            dealer_id,
            recipient_id,
            &ciphertext,
            retransmit_auth_ct.as_ref(),
        );
        let auth = preserve_initial_auth.unwrap_or((secret.cw_r, secret.cw_mask));
        // `secret` drops here and volatile-zeroizes `otp_pad`, `cw_r`, and `cw_mask`.
        Ok((
            Self {
                epoch,
                dealer_id,
                recipient_id,
                ciphertext,
                mac_tag,
                retransmit_auth_ct,
            },
            auth,
        ))
    }

    /// Verify Carter-Wegman MAC in constant time (`ct_eq_16`) and decrypt via OTP XOR,
    /// atomically consuming and zeroizing `key` (MED-09).
    pub fn open(&self, key: &OtpChannelKey) -> Result<Vec<u8>, BeaconError> {
        let (pt, _auth) = self.open_extract_auth(key)?;
        Ok(pt)
    }

    /// Move-only variant of [`ShareEnvelope::open`] consuming `key` by value (MED-09).
    pub fn open_once(&self, key: OtpChannelKey) -> Result<Vec<u8>, BeaconError> {
        self.open(&key)
    }

    fn open_extract_auth(
        &self,
        key: &OtpChannelKey,
    ) -> Result<(Vec<u8>, (u128, u128)), BeaconError> {
        // H-02: Peek and verify Carter-Wegman MAC under the mutex lock BEFORE checking ciphertext
        // length or consuming `OtpChannelSecret` so an unauthenticated oversized packet NEVER
        // records a permanent `CorruptedPayload` complaint and NEVER destroys the honest key!
        let secret = {
            let mut guard = key.secret.lock().unwrap_or_else(|e| e.into_inner());
            let Some(ref peeked) = *guard else {
                return Err(BeaconError::OtpKeyAlreadyConsumed {
                    dealer: self.dealer_id,
                    recipient: self.recipient_id,
                });
            };
            let expected_tag = cw_mac_envelope_with_auth(
                peeked.cw_r,
                peeked.cw_mask,
                self.epoch,
                self.dealer_id,
                self.recipient_id,
                &self.ciphertext,
                self.retransmit_auth_ct.as_ref(),
            );
            if !ct_eq_16(&expected_tag, &self.mac_tag) {
                return Err(BeaconError::MacVerificationFailed {
                    dealer: self.dealer_id,
                    recipient: self.recipient_id,
                });
            }
            if key.pad_len < self.ciphertext.len() || peeked.otp_pad.len() < self.ciphertext.len() {
                return Err(BeaconError::CorruptedPayload {
                    dealer: self.dealer_id,
                    recipient: self.recipient_id,
                });
            }
            guard.take().expect("secret verified present under mutex lock")
        };
        let mut plaintext = vec![0u8; self.ciphertext.len()];
        for i in 0..self.ciphertext.len() {
            plaintext[i] = self.ciphertext[i] ^ secret.otp_pad[i];
        }
        let auth = if let Some(auth_ct) = self.retransmit_auth_ct {
            let mut ks = derive_retransmit_auth_keystream(
                secret.cw_r,
                secret.cw_mask,
                self.epoch,
                self.dealer_id,
                self.recipient_id,
            );
            let mut plain_auth = [0u8; 32];
            for i in 0..32 {
                plain_auth[i] = auth_ct[i] ^ ks[i];
            }
            zeroize_slice(&mut ks);
            let mut r_buf = [0u8; 16];
            let mut m_buf = [0u8; 16];
            r_buf.copy_from_slice(&plain_auth[0..16]);
            m_buf.copy_from_slice(&plain_auth[16..32]);
            let init_r = u128::from_le_bytes(r_buf);
            let init_mask = u128::from_le_bytes(m_buf);
            zeroize_slice(&mut plain_auth);
            zeroize_slice(&mut r_buf);
            zeroize_slice(&mut m_buf);
            if init_r == 0 || init_r >= PRIME_P || init_mask >= PRIME_P {
                zeroize_slice(&mut plaintext);
                return Err(BeaconError::CorruptedPayload {
                    dealer: self.dealer_id,
                    recipient: self.recipient_id,
                });
            }
            (init_r, init_mask)
        } else {
            (secret.cw_r, secret.cw_mask)
        };
        // `secret` drops here and volatile-zeroizes `otp_pad`, `cw_r`, and `cw_mask`.
        Ok((plaintext, auth))
    }
}

// ============================================================================
// Rabin-Ben-Or Information-Checking (IC) MAC & Secret Contributions
// ============================================================================

/// Holder-side Rabin-Ben-Or IC-MAC record for authenticating a share `y_j` to a verifier `v`.
///
/// Holds single-use blinding scalar `z`, share tag `tag_y = r*y_j + a1`, mask tag
/// `tag_z = r*z + a2`, and one-time consumption flag `used` (C-04: `z` and `tag_z` are
/// immediately volatile-zeroized on the first `answer_ic_challenge`).
#[derive(Clone)]
pub struct IcHolderTag {
    z: u128,
    tag_y: u128,
    tag_z: u128,
    used: bool,
}

impl IcHolderTag {
    /// Return the share authentication tag `tag_y` for reveal/recovery verification.
    #[inline]
    pub fn share_tag(&self) -> u128 {
        self.tag_y
    }
}

impl Drop for IcHolderTag {
    fn drop(&mut self) {
        zeroize_u128(&mut self.z);
        zeroize_u128(&mut self.tag_y);
        zeroize_u128(&mut self.tag_z);
    }
}

impl fmt::Debug for IcHolderTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("IcHolderTag")
            .field("z", &"<REDACTED>")
            .field("tag_y", &"<REDACTED>")
            .field("tag_z", &"<REDACTED>")
            .finish()
    }
}

/// Verifier-side Rabin-Ben-Or IC-MAC key `(r, a1, a2)` for verifying a peer's share.
#[derive(Clone, PartialEq, Eq)]
pub struct IcVerifierKey {
    r: u128,
    a1: u128,
    a2: u128,
}

impl IcVerifierKey {
    /// Verify a revealed/recovered share `y` against its holder's `tag_y`.
    ///
    /// Strictly rejects degenerate zero MAC keys (`r == 0`) and non-canonical field elements (`>= PRIME_P`).
    #[inline]
    pub fn verify_share_tag(&self, share_y: u128, tag_y: u128) -> bool {
        if self.r == 0 || self.r >= PRIME_P || share_y >= PRIME_P || tag_y >= PRIME_P {
            return false;
        }
        let expected = add_mod(mul_mod(self.r, share_y), self.a1);
        let a_bytes = expected.to_le_bytes();
        let b_bytes = tag_y.to_le_bytes();
        ct_eq_16(&a_bytes, &b_bytes)
    }

    /// Verify a Commit-phase zero-knowledge masked response `(m, tag_m)` for challenge `c`.
    ///
    /// Strictly rejects degenerate zero MAC keys (`r == 0`), zero challenges, and non-canonical
    /// field elements (`>= PRIME_P`).
    #[inline]
    pub fn verify_masked_response(&self, challenge_c: u128, masked_m: u128, tag_m: u128) -> bool {
        if self.r == 0
            || self.r >= PRIME_P
            || challenge_c == 0
            || challenge_c >= PRIME_P
            || masked_m >= PRIME_P
            || tag_m >= PRIME_P
        {
            return false;
        }
        let rhs = add_mod(
            mul_mod(self.r, masked_m),
            add_mod(mul_mod(challenge_c, self.a1), self.a2),
        );
        let a_bytes = rhs.to_le_bytes();
        let b_bytes = tag_m.to_le_bytes();
        ct_eq_16(&a_bytes, &b_bytes)
    }
}

impl Drop for IcVerifierKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.a1);
        zeroize_u128(&mut self.a2);
    }
}

impl fmt::Debug for IcVerifierKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("IcVerifierKey")
            .field("r", &"<REDACTED>")
            .field("a1", &"<REDACTED>")
            .field("a2", &"<REDACTED>")
            .finish()
    }
}

/// Derive a pairwise authentication tag for an [`IcChallenge`] using the shared
/// `(verifier_id -> holder_id)` channel secret (C-04).
fn compute_ic_challenge_tag(
    cw_r: u128,
    cw_mask: u128,
    epoch: u64,
    dealer_id: u32,
    holder_id: u32,
    verifier_id: u32,
    challenge_c: u128,
) -> [u8; 16] {
    let mut pre = [0u8; 22 + 16 + 16 + 8 + 4 + 4 + 4 + 16];
    pre[0..22].copy_from_slice(b"VRNM_BEACON_IC_CH_V1__");
    pre[22..38].copy_from_slice(&cw_r.to_le_bytes());
    pre[38..54].copy_from_slice(&cw_mask.to_le_bytes());
    pre[54..62].copy_from_slice(&epoch.to_le_bytes());
    pre[62..66].copy_from_slice(&dealer_id.to_le_bytes());
    pre[66..70].copy_from_slice(&holder_id.to_le_bytes());
    pre[70..74].copy_from_slice(&verifier_id.to_le_bytes());
    pre[74..90].copy_from_slice(&challenge_c.to_le_bytes());
    let digest = crate::keccak::sha3_256(&pre);
    zeroize_slice(&mut pre);
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&digest[..16]);
    tag
}

/// Commit-phase zero-knowledge challenge sent by `verifier_id` to `holder_id` for `dealer_id`,
/// sender-authenticated under the `(verifier_id -> holder_id)` pairwise channel secret (C-04).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IcChallenge {
    pub epoch: u64,
    pub dealer_id: u32,
    pub holder_id: u32,
    pub verifier_id: u32,
    pub challenge_c: u128,
    /// Pairwise authentication tag proving `verifier_id` authored this challenge (C-04).
    pub auth_tag: [u8; 16],
}

/// Derive a pairwise authentication tag for an [`IcResponse`] using the shared
/// `(holder_id -> verifier_id)` channel secret (H-07).
#[allow(clippy::too_many_arguments)]
fn compute_ic_response_tag(
    cw_r: u128,
    cw_mask: u128,
    epoch: u64,
    dealer_id: u32,
    holder_id: u32,
    verifier_id: u32,
    masked_m: u128,
    masked_tag: u128,
) -> [u8; 16] {
    let mut pre = [0u8; 22 + 16 + 16 + 8 + 4 + 4 + 4 + 16 + 16];
    pre[0..22].copy_from_slice(b"VRNM_BEACON_IC_RS_V1__");
    pre[22..38].copy_from_slice(&cw_r.to_le_bytes());
    pre[38..54].copy_from_slice(&cw_mask.to_le_bytes());
    pre[54..62].copy_from_slice(&epoch.to_le_bytes());
    pre[62..66].copy_from_slice(&dealer_id.to_le_bytes());
    pre[66..70].copy_from_slice(&holder_id.to_le_bytes());
    pre[70..74].copy_from_slice(&verifier_id.to_le_bytes());
    pre[74..90].copy_from_slice(&masked_m.to_le_bytes());
    pre[90..106].copy_from_slice(&masked_tag.to_le_bytes());
    let digest = crate::keccak::sha3_256(&pre);
    zeroize_slice(&mut pre);
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&digest[..16]);
    tag
}

/// Commit-phase zero-knowledge response proving `dealer_id` gave `holder_id` a valid IC-MAC
/// without leaking a single bit of `holder_id`'s share `y_j`, sender-authenticated under the
/// `(holder_id -> verifier_id)` pairwise channel secret (H-07).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IcResponse {
    pub epoch: u64,
    pub dealer_id: u32,
    pub holder_id: u32,
    pub verifier_id: u32,
    pub masked_m: u128,
    pub masked_tag: u128,
    /// Pairwise authentication tag proving `holder_id` authored this response (H-07).
    pub auth_tag: [u8; 16],
}

/// Secret symmetric bivariate polynomial `F(x, y) = sum_{a,b < t} c_{a,b} x^a y^b`
/// with `c_{a,b} = c_{b,a}` and `F(0, 0) = secret`.
///
/// Volatile-zeroized on `Drop`; `Debug` output redacts all secret values.
pub struct SecretContribution {
    epoch: u64,
    dealer_id: u32,
    threshold: usize,
    secret: u128,
    /// Flattened `threshold x threshold` symmetric matrix `coeffs[a * threshold + b]`.
    bivariate_coeffs: Vec<u128>,
}

impl SecretContribution {
    /// Sample a uniform random secret and symmetric bivariate polynomial of degree `(t-1, t-1)`.
    pub fn generate(epoch: u64, dealer_id: u32, threshold: usize) -> Self {
        let secret = random_field_elem();
        Self::from_secret(epoch, dealer_id, threshold, secret)
    }

    /// Construct a symmetric bivariate polynomial of degree `(t-1, t-1)` hiding `secret`.
    pub fn from_secret(epoch: u64, dealer_id: u32, threshold: usize, secret: u128) -> Self {
        assert!(threshold >= 1, "threshold must be >= 1");
        let matrix_len = threshold
            .checked_mul(threshold)
            .expect("bivariate polynomial threshold^2 overflow");
        let secret = reduce(secret);
        let mut coeffs = vec![0u128; matrix_len];
        coeffs[0] = secret;
        for a in 0..threshold {
            for b in a..threshold {
                if a == 0 && b == 0 {
                    continue;
                }
                let v = random_field_elem();
                coeffs[a * threshold + b] = v;
                coeffs[b * threshold + a] = v;
            }
        }
        Self {
            epoch,
            dealer_id,
            threshold,
            secret,
            bivariate_coeffs: coeffs,
        }
    }

    /// Evaluate the univariate row polynomial `g_j(y) = F(x_j, y)` of degree `<= threshold - 1`.
    /// Its constant term `g_j(0) = F(x_j, 0)` is peer `j`'s Shamir share of `secret`.
    pub fn row_poly_for_validator(&self, recipient_id: u32) -> Vec<u128> {
        let x = validator_eval_x(recipient_id);
        let t = self.threshold;
        let mut row = vec![0u128; t];
        for b in 0..t {
            // Coefficient of y^b in F(x, y) is sum_{a=0}^{t-1} c_{a,b} x^a.
            let mut acc = 0u128;
            for a in (0..t).rev() {
                acc = add_mod(mul_mod(acc, x), self.bivariate_coeffs[a * t + b]);
            }
            row[b] = acc;
        }
        row
    }

    /// Univariate secret polynomial `f(x) = F(x, 0)` of degree `<= threshold - 1`.
    pub fn secret_univariate_poly(&self) -> Vec<u128> {
        let t = self.threshold;
        (0..t).map(|a| self.bivariate_coeffs[a * t]).collect()
    }

    /// Secret value `s_i = F(0, 0)`.
    #[inline]
    pub fn secret(&self) -> u128 {
        self.secret
    }
}

impl Drop for SecretContribution {
    fn drop(&mut self) {
        zeroize_u128(&mut self.secret);
        for c in &mut self.bivariate_coeffs {
            zeroize_u128(c);
        }
    }
}

impl fmt::Debug for SecretContribution {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SecretContribution")
            .field("epoch", &self.epoch)
            .field("dealer_id", &self.dealer_id)
            .field("threshold", &self.threshold)
            .field("secret", &"<REDACTED>")
            .field("bivariate_coeffs", &"<REDACTED>")
            .finish()
    }
}

/// Decrypted secret share record held by `recipient_id` for `dealer_id`.
///
/// Volatile-zeroized on `Drop`; `Debug` output is redacted.
pub struct SecretShareRecord {
    epoch: u64,
    dealer_id: u32,
    recipient_id: u32,
    /// Univariate row polynomial `g_j(y) = F_dealer(x_j, y)` of length `threshold`.
    row_poly: Vec<u128>,
    /// Tags authenticating `row_poly[0]` to each verifier `v in 0..N`.
    ic_holder_tags: Vec<IcHolderTag>,
    /// Verification keys for verifying each peer `w in 0..N`'s share of `dealer_id`.
    ic_verifier_keys: Vec<IcVerifierKey>,
}

impl SecretShareRecord {
    /// Shamir share `y_j = g_j(0) = F_dealer(x_j, 0)`.
    #[inline]
    pub fn share_value(&self) -> u128 {
        self.row_poly[0]
    }

    /// Evaluate `g_j(x_peer) = F_dealer(x_j, x_peer)` for pairwise consistency checks.
    #[inline]
    pub fn eval_at_peer(&self, peer_id: u32) -> u128 {
        eval_poly(&self.row_poly, validator_eval_x(peer_id))
    }

    /// Serialize into canonical fixed-size byte representation for OTP envelope encryption.
    pub fn encode(&self) -> Vec<u8> {
        let total = (self.row_poly.len() + 3 * self.ic_holder_tags.len() + 3 * self.ic_verifier_keys.len()) * 16;
        let mut out = Vec::with_capacity(total);
        for &c in &self.row_poly {
            out.extend_from_slice(&c.to_le_bytes());
        }
        for t in &self.ic_holder_tags {
            out.extend_from_slice(&t.z.to_le_bytes());
            out.extend_from_slice(&t.tag_y.to_le_bytes());
            out.extend_from_slice(&t.tag_z.to_le_bytes());
        }
        for k in &self.ic_verifier_keys {
            out.extend_from_slice(&k.r.to_le_bytes());
            out.extend_from_slice(&k.a1.to_le_bytes());
            out.extend_from_slice(&k.a2.to_le_bytes());
        }
        out
    }

    /// Decode and strictly validate bounds (`< PRIME_P` and exact payload length).
    pub fn decode(
        epoch: u64,
        dealer_id: u32,
        recipient_id: u32,
        config: &BeaconConfig,
        bytes: &[u8],
    ) -> Result<Self, BeaconError> {
        let expected_len = config.share_payload_bytes();
        if bytes.len() != expected_len {
            return Err(BeaconError::CorruptedPayload {
                dealer: dealer_id,
                recipient: recipient_id,
            });
        }

        let mut offset = 0usize;
        let read_elem = |off: &mut usize| -> Result<u128, BeaconError> {
            let mut buf = [0u8; 16];
            buf.copy_from_slice(&bytes[*off..(*off + 16)]);
            *off += 16;
            let v = u128::from_le_bytes(buf);
            zeroize_slice(&mut buf);
            if v >= PRIME_P {
                return Err(BeaconError::CorruptedPayload {
                    dealer: dealer_id,
                    recipient: recipient_id,
                });
            }
            Ok(v)
        };

        let mut row_poly = Vec::with_capacity(config.threshold);
        for _ in 0..config.threshold {
            row_poly.push(read_elem(&mut offset)?);
        }

        let mut ic_holder_tags = Vec::with_capacity(config.num_validators);
        for _ in 0..config.num_validators {
            let z = read_elem(&mut offset)?;
            let tag_y = read_elem(&mut offset)?;
            let tag_z = read_elem(&mut offset)?;
            ic_holder_tags.push(IcHolderTag {
                z,
                tag_y,
                tag_z,
                used: false,
            });
        }

        let mut ic_verifier_keys = Vec::with_capacity(config.num_validators);
        for _ in 0..config.num_validators {
            let r = read_elem(&mut offset)?;
            let a1 = read_elem(&mut offset)?;
            let a2 = read_elem(&mut offset)?;
            // Reject degenerate r == 0 IC-MAC keys which would authenticate any forged share.
            if r == 0 {
                return Err(BeaconError::CorruptedPayload {
                    dealer: dealer_id,
                    recipient: recipient_id,
                });
            }
            ic_verifier_keys.push(IcVerifierKey { r, a1, a2 });
        }

        Ok(Self {
            epoch,
            dealer_id,
            recipient_id,
            row_poly,
            ic_holder_tags,
            ic_verifier_keys,
        })
    }
}

impl Drop for SecretShareRecord {
    fn drop(&mut self) {
        for c in &mut self.row_poly {
            zeroize_u128(c);
        }
        // ic_holder_tags and ic_verifier_keys zeroize via their own Drop impls.
    }
}

impl fmt::Debug for SecretShareRecord {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SecretShareRecord")
            .field("epoch", &self.epoch)
            .field("dealer_id", &self.dealer_id)
            .field("recipient_id", &self.recipient_id)
            .field("row_poly", &"<REDACTED>")
            .field("ic_holder_tags", &"<REDACTED>")
            .field("ic_verifier_keys", &"<REDACTED>")
            .finish()
    }
}

// ============================================================================
// Commit, Complaint, Resolution, Reveal, and Recovery Wire Messages
// ============================================================================

/// Derive a per-(epoch, dealer_id, from_id, to_id) pairwise Carter-Wegman MAC tag authenticating
/// a [`PairwiseConsistencyCheck`] using the pair's shared `OtpChannelKey` secrets (C-12).
fn compute_pairwise_check_tag(
    cw_r: u128,
    cw_mask: u128,
    epoch: u64,
    dealer_id: u32,
    from_id: u32,
    to_id: u32,
    eval_point: u128,
) -> [u8; 16] {
    let mut pre = [0u8; 22 + 16 + 16 + 8 + 4 + 4 + 4 + 16];
    pre[0..22].copy_from_slice(b"VRNM_BEACON_PW_AUTH_V1");
    pre[22..38].copy_from_slice(&cw_r.to_le_bytes());
    pre[38..54].copy_from_slice(&cw_mask.to_le_bytes());
    pre[54..62].copy_from_slice(&epoch.to_le_bytes());
    pre[62..66].copy_from_slice(&dealer_id.to_le_bytes());
    pre[66..70].copy_from_slice(&from_id.to_le_bytes());
    pre[70..74].copy_from_slice(&to_id.to_le_bytes());
    pre[74..90].copy_from_slice(&eval_point.to_le_bytes());
    let digest = crate::keccak::sha3_256(&pre);
    zeroize_slice(&mut pre);
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&digest[..16]);
    tag
}

/// Pairwise symmetry check `g_from(x_to) == g_to(x_from)` exchanged between two peers,
/// pairwise-authenticated under the `(from_id, to_id)` shared channel key (C-12).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PairwiseConsistencyCheck {
    pub epoch: u64,
    pub dealer_id: u32,
    pub from_id: u32,
    pub to_id: u32,
    pub eval_point: u128,
    /// Pairwise authentication tag bound to `(epoch, dealer_id, from_id, to_id, eval_point)` (C-12).
    pub auth_tag: [u8; 16],
}

/// Reason a validator filed a Commit-phase complaint against a dealer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ComplaintReason {
    InvalidEnvelopeMac,
    CorruptedPayload,
    /// C-05: Commit deadline elapsed with no Commit envelope received from `dealer_id`.
    MissingEnvelope,
    PairwiseMismatch { peer_id: u32 },
    /// C-08: Carries the blinded IC-MAC transcript `(challenge_c, masked_m, masked_tag)` so
    /// the dispute is resolved via `IcMacResolution` WITHOUT ever revealing another holder's
    /// secret row polynomial `g_holder(y)`!
    InvalidIcMac {
        holder_id: u32,
        challenge_c: u128,
        masked_m: u128,
        masked_tag: u128,
    },
}

/// Non-repudiably signed withdrawal of a direct Commit-envelope complaint (`InvalidEnvelopeMac`,
/// `CorruptedPayload`, or `MissingEnvelope`) emitted by `accuser_id` strictly after successfully
/// receiving and verifying a retransmitted Commit envelope from `dealer_id` (`M-05`).
///
/// Allows an honest dealer and honest complainant to recover from a dropped or corrupted Commit
/// packet with ZERO public share disclosure and ZERO Byzantine resolution votes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComplaintWithdrawal {
    pub epoch: u64,
    pub dealer_id: u32,
    pub accuser_id: u32,
    pub sig: crate::safety_finality::ValidatorVoteSig,
}

impl ComplaintWithdrawal {
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(48);
        out.extend_from_slice(b"VRNM_BEACON_COMPLAINT_WITHDRAW_V1");
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.dealer_id.to_le_bytes());
        out.extend_from_slice(&self.accuser_id.to_le_bytes());
        out
    }

    pub fn signed_with(
        mut self,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Self {
        let msg = self.sign_bytes();
        self.sig = signer.sign_message(&msg);
        self
    }
}

/// Zero-leakage, dealer-signed resolution for a `PairwiseMismatch` dispute
/// `(dealer_id, accuser_id, peer_id)` (C-07, C-10): publishes ONLY the single disputed
/// cross-evaluation scalar `F_dealer(x_accuser, x_peer)` signed non-repudiably by `dealer_id`!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PairwiseDisputeResolution {
    pub epoch: u64,
    pub dealer_id: u32,
    pub accuser_id: u32,
    pub peer_id: u32,
    pub cross_point: u128,
    /// Non-repudiable signature from `dealer_id` preventing third-party cap-poisoning & fake
    /// equivocation (C-07).
    pub sig: crate::safety_finality::ValidatorVoteSig,
}

impl PairwiseDisputeResolution {
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(64);
        out.extend_from_slice(b"VRNM_BEACON_PW_RES_V2");
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.dealer_id.to_le_bytes());
        out.extend_from_slice(&self.accuser_id.to_le_bytes());
        out.extend_from_slice(&self.peer_id.to_le_bytes());
        out.extend_from_slice(&self.cross_point.to_le_bytes());
        out
    }

    pub fn signed_with(
        mut self,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Self {
        let msg = self.sign_bytes();
        self.sig = signer.sign_message(&msg);
        self
    }
}

/// Cryptographically signed confirmation vote cast by `accuser_id` or `peer_id` on a
/// [`PairwiseDisputeResolution`] (C-10, C-12).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PairwiseDisputeVote {
    pub epoch: u64,
    pub dealer_id: u32,
    pub accuser_id: u32,
    pub peer_id: u32,
    pub voter_id: u32,
    pub valid: bool,
    pub sig: crate::safety_finality::ValidatorVoteSig,
}

impl PairwiseDisputeVote {
    pub fn sign_bytes(&self, cross_point: u128) -> Vec<u8> {
        let mut out = Vec::with_capacity(64);
        out.extend_from_slice(b"VRNM_BEACON_PW_VOTE_V1");
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.dealer_id.to_le_bytes());
        out.extend_from_slice(&self.accuser_id.to_le_bytes());
        out.extend_from_slice(&self.peer_id.to_le_bytes());
        out.extend_from_slice(&self.voter_id.to_le_bytes());
        out.push(u8::from(self.valid));
        out.extend_from_slice(&cross_point.to_le_bytes());
        out
    }
}

/// Blinded, dealer-signed resolution for an `InvalidIcMac` dispute `(dealer_id, holder_id, accuser_id)`
/// (C-06, C-08): publishes ONLY `accuser_id`'s `IcVerifierKey` signed non-repudiably by `dealer_id`
/// so a Byzantine holder can NEVER fabricate an `IcMacResolution` to overwrite honest verifiers' keys!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IcMacResolution {
    pub epoch: u64,
    pub dealer_id: u32,
    pub holder_id: u32,
    pub accuser_id: u32,
    pub verifier_key: IcVerifierKey,
    /// Non-repudiable signature from `dealer_id` (C-06).
    pub sig: crate::safety_finality::ValidatorVoteSig,
}

impl IcMacResolution {
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(96);
        out.extend_from_slice(b"VRNM_BEACON_ICMAC_RES_V2");
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.dealer_id.to_le_bytes());
        out.extend_from_slice(&self.holder_id.to_le_bytes());
        out.extend_from_slice(&self.accuser_id.to_le_bytes());
        out.extend_from_slice(&self.verifier_key.r.to_le_bytes());
        out.extend_from_slice(&self.verifier_key.a1.to_le_bytes());
        out.extend_from_slice(&self.verifier_key.a2.to_le_bytes());
        out
    }

    pub fn signed_with(
        mut self,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Self {
        let msg = self.sign_bytes();
        self.sig = signer.sign_message(&msg);
        self
    }
}

/// Cryptographically signed confirmation vote cast by `holder_id` or `accuser_id` on an
/// [`IcMacResolution`] (C-08, C-12).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IcMacResolutionVote {
    pub epoch: u64,
    pub dealer_id: u32,
    pub holder_id: u32,
    pub accuser_id: u32,
    pub voter_id: u32,
    pub valid: bool,
    pub sig: crate::safety_finality::ValidatorVoteSig,
}

impl IcMacResolutionVote {
    pub fn sign_bytes(&self, vk: &IcVerifierKey) -> Vec<u8> {
        let mut out = Vec::with_capacity(96);
        out.extend_from_slice(b"VRNM_BEACON_ICMAC_VOTE_V2");
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.dealer_id.to_le_bytes());
        out.extend_from_slice(&self.holder_id.to_le_bytes());
        out.extend_from_slice(&self.accuser_id.to_le_bytes());
        out.extend_from_slice(&self.voter_id.to_le_bytes());
        out.push(u8::from(self.valid));
        out.extend_from_slice(&vk.r.to_le_bytes());
        out.extend_from_slice(&vk.a1.to_le_bytes());
        out.extend_from_slice(&vk.a2.to_le_bytes());
        out
    }
}

/// Cryptographically signed Commit-phase complaint raised by `accuser_id` against `dealer_id` (C-12).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommitComplaint {
    pub epoch: u64,
    pub dealer_id: u32,
    pub accuser_id: u32,
    pub reason: ComplaintReason,
    pub sig: crate::safety_finality::ValidatorVoteSig,
}

impl CommitComplaint {
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(112);
        out.extend_from_slice(b"VRNM_BEACON_COMPLAINT_V2");
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.dealer_id.to_le_bytes());
        out.extend_from_slice(&self.accuser_id.to_le_bytes());
        match &self.reason {
            ComplaintReason::InvalidEnvelopeMac => out.push(1),
            ComplaintReason::CorruptedPayload => out.push(2),
            ComplaintReason::MissingEnvelope => out.push(5),
            ComplaintReason::PairwiseMismatch { peer_id } => {
                out.push(3);
                out.extend_from_slice(&peer_id.to_le_bytes());
            }
            ComplaintReason::InvalidIcMac {
                holder_id,
                challenge_c,
                masked_m,
                masked_tag,
            } => {
                out.push(4);
                out.extend_from_slice(&holder_id.to_le_bytes());
                out.extend_from_slice(&challenge_c.to_le_bytes());
                out.extend_from_slice(&masked_m.to_le_bytes());
                out.extend_from_slice(&masked_tag.to_le_bytes());
            }
        }
        out
    }

    /// Sign this complaint with `signer` (whose `validator_id` must match `self.accuser_id`).
    pub fn signed_with(
        mut self,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Self {
        let msg = self.sign_bytes();
        self.sig = signer.sign_message(&msg);
        self
    }
}

/// Dealer's public, non-repudiably signed resolution to a complaint by `target_id`
/// (publishes `g_target(y)` signed by `dealer_id`, closing H-01).
///
/// An honest dealer resolving a false complaint from a Byzantine `target_id` leaks
/// zero new information (the Byzantine node already possessed `g_target(y)`), while
/// all honest peers independently verify `sig` from `dealer_id` and check
/// `eval_poly(&row_poly, x_peer) == g_peer(x_target)`.
/// Derive a domain-separated SHA3-256 commitment binding a qualified dealer's Commit-phase
/// `DealerResolution` to its exact Phase-2 `SecretReveal` univariate polynomial `f_dealer(x)`
/// (R16 HIGH-14 / MED-02).
fn compute_reveal_commitment(epoch: u64, dealer_id: u32, univariate_poly: &[u128]) -> [u8; 32] {
    let mut pre = Vec::with_capacity(48 + univariate_poly.len() * 16);
    pre.extend_from_slice(b"VRNM_BEACON_REVEAL_COMMIT_V1");
    pre.extend_from_slice(&epoch.to_le_bytes());
    pre.extend_from_slice(&dealer_id.to_le_bytes());
    pre.extend_from_slice(&(univariate_poly.len() as u32).to_le_bytes());
    for &c in univariate_poly {
        pre.extend_from_slice(&c.to_le_bytes());
    }
    let digest = crate::keccak::sha3_256(&pre);
    zeroize_slice(&mut pre);
    digest
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DealerResolution {
    pub epoch: u64,
    pub dealer_id: u32,
    pub target_id: u32,
    pub row_poly: Vec<u128>,
    /// SHA3-256 commitment to `f_dealer(x) = F_dealer(x, 0)` signed by `dealer_id` so a publicly
    /// resolved validator without `inbound_pairwise_auth[dealer_id]` can still authenticate
    /// `SecretReveal` in `receive_reveal` without halting `finalize_epoch` (R16 HIGH-14).
    pub reveal_commitment: [u8; 32],
    pub sig: crate::safety_finality::ValidatorVoteSig,
}

impl DealerResolution {
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(80 + self.row_poly.len() * 16);
        out.extend_from_slice(b"VRNM_BEACON_DEALER_RES_V2");
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.dealer_id.to_le_bytes());
        out.extend_from_slice(&self.target_id.to_le_bytes());
        out.extend_from_slice(&self.reveal_commitment);
        out.extend_from_slice(&(self.row_poly.len() as u32).to_le_bytes());
        for &c in &self.row_poly {
            out.extend_from_slice(&c.to_le_bytes());
        }
        out
    }

    pub fn signed_with(
        mut self,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Self {
        let msg = self.sign_bytes();
        self.sig = signer.sign_message(&msg);
        self
    }
}

/// Cryptographically signed peer verification vote on a `DealerResolution` (C-12).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolutionVote {
    pub epoch: u64,
    pub dealer_id: u32,
    pub target_id: u32,
    pub voter_id: u32,
    pub valid: bool,
    pub sig: crate::safety_finality::ValidatorVoteSig,
}

impl ResolutionVote {
    pub fn sign_bytes(&self, row_poly: &[u128]) -> Vec<u8> {
        let mut out = Vec::with_capacity(64 + row_poly.len() * 16);
        out.extend_from_slice(b"VRNM_BEACON_RES_VOTE_V2");
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.dealer_id.to_le_bytes());
        out.extend_from_slice(&self.target_id.to_le_bytes());
        out.extend_from_slice(&self.voter_id.to_le_bytes());
        out.push(u8::from(self.valid));
        out.extend_from_slice(&(row_poly.len() as u32).to_le_bytes());
        for &c in row_poly {
            out.extend_from_slice(&c.to_le_bytes());
        }
        out
    }
}

/// Derive a pairwise authentication tag for a [`SecretReveal`] using the shared
/// `(dealer_id -> verifier_id)` channel secret (C-05).
fn compute_secret_reveal_auth_tag(
    cw_r: u128,
    cw_mask: u128,
    epoch: u64,
    dealer_id: u32,
    verifier_id: u32,
    univariate_poly: &[u128],
) -> [u8; 16] {
    let mut pre = Vec::with_capacity(64 + univariate_poly.len() * 16);
    pre.extend_from_slice(b"VRNM_BEACON_REVEAL_AUTH_V1");
    pre.extend_from_slice(&cw_r.to_le_bytes());
    pre.extend_from_slice(&cw_mask.to_le_bytes());
    pre.extend_from_slice(&epoch.to_le_bytes());
    pre.extend_from_slice(&dealer_id.to_le_bytes());
    pre.extend_from_slice(&verifier_id.to_le_bytes());
    pre.extend_from_slice(&(univariate_poly.len() as u32).to_le_bytes());
    for &c in univariate_poly {
        pre.extend_from_slice(&c.to_le_bytes());
    }
    let digest = crate::keccak::sha3_256(&pre);
    zeroize_slice(&mut pre);
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&digest[..16]);
    tag
}

/// Derive a pairwise authentication tag for a [`RecoveryShare`] using the independent
/// `(holder_id -> verifier_id)` channel secret (unknown to `dealer_id` when `holder_id != dealer_id`)
/// (C-05: defeats Byzantine dealer spoofing of honest holders' recovery shares!).
#[allow(clippy::too_many_arguments)]
fn compute_recovery_share_auth_tag(
    cw_r: u128,
    cw_mask: u128,
    epoch: u64,
    dealer_id: u32,
    holder_id: u32,
    verifier_id: u32,
    share_y: u128,
    row_poly: &[u128],
    ic_tags: &[u128],
) -> [u8; 16] {
    let mut pre = Vec::with_capacity(80 + (row_poly.len() + ic_tags.len()) * 16);
    pre.extend_from_slice(b"VRNM_BEACON_RECSHARE_AUTH_V1");
    pre.extend_from_slice(&cw_r.to_le_bytes());
    pre.extend_from_slice(&cw_mask.to_le_bytes());
    pre.extend_from_slice(&epoch.to_le_bytes());
    pre.extend_from_slice(&dealer_id.to_le_bytes());
    pre.extend_from_slice(&holder_id.to_le_bytes());
    pre.extend_from_slice(&verifier_id.to_le_bytes());
    pre.extend_from_slice(&share_y.to_le_bytes());
    pre.extend_from_slice(&(row_poly.len() as u32).to_le_bytes());
    for &c in row_poly {
        pre.extend_from_slice(&c.to_le_bytes());
    }
    pre.extend_from_slice(&(ic_tags.len() as u32).to_le_bytes());
    for &t in ic_tags {
        pre.extend_from_slice(&t.to_le_bytes());
    }
    let digest = crate::keccak::sha3_256(&pre);
    zeroize_slice(&mut pre);
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&digest[..16]);
    tag
}

/// Direct Phase-2 reveal broadcast by a qualified dealer `dealer_id`, cryptographically
/// authenticated to every verifier via per-peer channel tags AND optional non-repudiable
/// `ValidatorVoteSig` (C-05).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SecretReveal {
    pub epoch: u64,
    pub dealer_id: u32,
    /// Univariate secret polynomial `f_dealer(x) = F_dealer(x, 0)` of length `threshold`.
    pub univariate_poly: Vec<u128>,
    /// Per-verifier pairwise channel authentication tags (`peer_auth_tags[v]` authenticates
    /// `dealer_id -> v`; C-05).
    pub peer_auth_tags: Vec<[u8; 16]>,
    /// Optional non-repudiable `ValidatorVoteSig` from `dealer_id` (required by
    /// `receive_reveal_verified`; C-05).
    pub sig: Option<crate::safety_finality::ValidatorVoteSig>,
}

impl SecretReveal {
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(48 + self.univariate_poly.len() * 16);
        out.extend_from_slice(b"VRNM_BEACON_REVEAL_SIG_V1");
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.dealer_id.to_le_bytes());
        out.extend_from_slice(&(self.univariate_poly.len() as u32).to_le_bytes());
        for &c in &self.univariate_poly {
            out.extend_from_slice(&c.to_le_bytes());
        }
        out
    }

    pub fn signed_with(
        mut self,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Self {
        let msg = self.sign_bytes();
        self.sig = Some(signer.sign_message(&msg));
        self
    }
}

/// IC-MAC + bivariate row-polynomial + holder-authenticated recovery share broadcast by `holder_id`
/// when `dealer_id` aborts or sends an invalid reveal in Phase 2 (C-05, C-09).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecoveryShare {
    pub epoch: u64,
    pub dealer_id: u32,
    pub holder_id: u32,
    pub share_y: u128,
    /// Holder's Commit-phase symmetric bivariate row polynomial `g_holder(y)` (`row_poly[0] == share_y`)
    /// so every honest verifier `v` checks `g_holder(x_v) == g_v(x_holder)` directly against `v`'s
    /// private Commit share, preventing Byzantine dealers from forging `RecoveryShare`s via
    /// dealer-generated IC-MACs alone (C-09).
    pub row_poly: Vec<u128>,
    /// `ic_tags[v]` is the Rabin-Ben-Or tag authenticating `share_y` to verifier `v`.
    pub ic_tags: Vec<u128>,
    /// Per-verifier pairwise authentication tags (`peer_auth_tags[v]` uses the independent
    /// `holder_id -> v` channel secret unknown to `dealer_id`; C-05).
    pub peer_auth_tags: Vec<[u8; 16]>,
    /// Optional non-repudiable `ValidatorVoteSig` from `holder_id` (required by
    /// `receive_recovery_share_verified`; C-05).
    pub sig: Option<crate::safety_finality::ValidatorVoteSig>,
}

impl RecoveryShare {
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(64 + (self.row_poly.len() + self.ic_tags.len()) * 16);
        out.extend_from_slice(b"VRNM_BEACON_RECSHARE_SIG_V1");
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.dealer_id.to_le_bytes());
        out.extend_from_slice(&self.holder_id.to_le_bytes());
        out.extend_from_slice(&self.share_y.to_le_bytes());
        out.extend_from_slice(&(self.row_poly.len() as u32).to_le_bytes());
        for &c in &self.row_poly {
            out.extend_from_slice(&c.to_le_bytes());
        }
        out.extend_from_slice(&(self.ic_tags.len() as u32).to_le_bytes());
        for &t in &self.ic_tags {
            out.extend_from_slice(&t.to_le_bytes());
        }
        out
    }

    pub fn signed_with(
        mut self,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Self {
        let msg = self.sign_bytes();
        self.sig = Some(signer.sign_message(&msg));
        self
    }
}

// ============================================================================
// Unbiasable Beacon Output & Purely IT-Secure Parameter Derivation
// ============================================================================

/// Finalized, unbiasable distributed entropy beacon output for a single epoch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EpochBeaconOutput {
    pub epoch: u64,
    /// Unbiasable beacon scalar `Gamma_e = sum_{i in C} s_i mod (2^127 - 1)`.
    pub gamma: u128,
    /// Sorted list of qualified dealers `C` whose secrets were summed into `gamma`.
    pub qualified_validators: Vec<u32>,
    /// Sorted subset of `qualified_validators` who aborted or lied in Reveal and were
    /// forcibly reconstructed via Lagrange interpolation by honest peers.
    pub reconstructed_validators: Vec<u32>,
    /// Sorted list of malicious dealers caught and excluded during Commit.
    pub disqualified_validators: Vec<u32>,
}

impl EpochBeaconOutput {
    /// Validate that this beacon output contains a canonical non-zero scalar `0 < gamma < PRIME_P`
    /// and a non-empty qualified validator committee.
    pub fn validate(&self) -> Result<(), BeaconError> {
        if self.gamma == 0 || self.gamma >= PRIME_P {
            return Err(BeaconError::InvalidEvaluationPoint(
                "beacon output gamma must satisfy 0 < gamma < PRIME_P".to_string(),
            ));
        }
        if self.qualified_validators.is_empty() {
            return Err(BeaconError::InsufficientQualifiedDealers { have: 0, need: 1 });
        }
        Ok(())
    }

    /// Derive a uniform field element in `[0, PRIME_P)` for `(domain, subject, counter)`
    /// using purely algebraic bijective polynomial mixing in `F_(2^127 - 1)`.
    #[inline]
    pub fn derive_field_elem(&self, domain: u128, subject: u64, counter: u64) -> u128 {
        derive_field_elem_raw(self.gamma, self.epoch, domain, subject, counter)
    }

    /// Derive a uniform index in `[0, bound)` with zero modulo bias via rejection sampling.
    fn derive_uniform_index(&self, domain: u128, subject: u64, bound: usize) -> usize {
        debug_assert!(bound > 0);
        if bound == 1 {
            return 0;
        }
        let b = bound as u128;
        let limit = PRIME_P - (PRIME_P % b);
        let mut counter = 0u64;
        loop {
            let v = self.derive_field_elem(domain, subject, counter);
            if v < limit {
                return (v % b) as usize;
            }
            counter = counter.wrapping_add(1);
        }
    }

    /// Deterministic Fisher-Yates leader permutation of `0..num_validators` seeded by `Gamma_e`.
    pub fn epoch_leader_order(&self, num_validators: usize) -> Vec<u32> {
        let mut order: Vec<u32> = (0..num_validators as u32).collect();
        if num_validators <= 1 {
            return order;
        }
        for i in (1..num_validators).rev() {
            let j = self.derive_uniform_index(DOMAIN_LEADER_ORDER, i as u64, i + 1);
            order.swap(i, j);
        }
        order
    }

    /// Derive a non-zero Proof-of-Pad challenge scalar in `[1, PRIME_P)` unique to
    /// `(self.epoch, validator_id)`.
    pub fn derive_pop_challenge_r(&self, validator_id: u64) -> u128 {
        let mut counter = 0u64;
        loop {
            let v = self.derive_field_elem(DOMAIN_POP_CHALLENGE, validator_id, counter);
            if v != 0 {
                return v;
            }
            counter = counter.wrapping_add(1);
        }
    }

    /// Derive `min(num_slots, max_index)` distinct unpredictable audit indices in `0..max_index`
    /// for Proof-of-Pad & Beaver triple auditing of `validator_id`, in `O(num_slots)` time and memory
    /// using sparse Fisher-Yates sampling with zero modulo bias.
    pub fn derive_audit_slots(
        &self,
        validator_id: u64,
        num_slots: usize,
        max_index: usize,
    ) -> Vec<usize> {
        if num_slots == 0 || max_index == 0 {
            return Vec::new();
        }
        let k = num_slots.min(max_index);
        let mut result = Vec::with_capacity(k);
        let mut swapped: HashMap<usize, usize> = HashMap::with_capacity(k * 2);

        for step in 0..k {
            let remaining = max_index - step;
            // Combine validator_id and step cleanly across two separate algebraic channels:
            // fold step into domain offset so every (validator_id, step) is distinct.
            let step_domain = add_mod(DOMAIN_AUDIT_SLOTS, reduce((step as u128) + 1));
            let offset = self.derive_uniform_index(step_domain, validator_id, remaining);
            let pick = step + offset;

            let val_pick = swapped.get(&pick).copied().unwrap_or(pick);
            let val_step = swapped.get(&step).copied().unwrap_or(step);
            swapped.insert(pick, val_step);
            result.push(val_pick);
        }

        result
    }
}

// ============================================================================
// VernamBeacon: Decentralized Threshold Commit-Reveal State Machine
// ============================================================================

/// Per-validator decentralized state machine for one epoch of the `VernamBeacon` protocol.
///
/// Each validator instantiates its own `VernamBeacon` with its own `validator_id`.
/// No trusted coordinator or admin API exists anywhere in the protocol.
pub struct VernamBeacon {
    config: BeaconConfig,
    epoch: u64,
    validator_id: u32,
    phase: BeaconPhase,

    /// Local validator's own secret bivariate polynomial (zeroized on Drop).
    local_contribution: Option<SecretContribution>,
    /// Pairwise outbound CW auth secrets (`peer_id -> (cw_r, cw_mask)`) captured from
    /// `outgoing_keys` during Commit to authenticate `PairwiseConsistencyCheck`s (C-12).
    outbound_pairwise_auth: BTreeMap<u32, (u128, u128)>,
    /// Pairwise inbound CW auth secrets (`peer_id -> (cw_r, cw_mask)`) captured from
    /// `incoming_key` during Commit to authenticate inbound `PairwiseConsistencyCheck`s (C-12).
    inbound_pairwise_auth: BTreeMap<u32, (u128, u128)>,
    /// Received & verified Commit-phase share records, keyed by `dealer_id`.
    received_shares: BTreeMap<u32, SecretShareRecord>,
    /// Dealer's own Commit-phase IC-MAC verifier keys (`(holder_id, verifier_id) -> IcVerifierKey`)
    /// retained locally so an honest dealer can answer `InvalidIcMac` disputes with 0-bit row
    /// leakage via `generate_ic_mac_resolution` (C-08).
    local_dealer_ic_keys: BTreeMap<(u32, u32), IcVerifierKey>,
    /// Locally generated IC-MAC challenges sent by this validator: `(dealer_id, holder_id) -> c`.
    sent_ic_challenges: BTreeMap<(u32, u32), u128>,
    /// Pairs `(dealer_id, holder_id)` whose Commit-phase IC-MAC response already verified
    /// cleanly, ignoring any subsequent replayed/conflicting responses (H-07).
    verified_ic_responses: BTreeSet<(u32, u32)>,
    /// Public blinded IC-MAC transcripts `(c, masked_m, masked_tag)` recorded when this holder
    /// answered `(dealer_id, verifier_id)` (allows `verify_ic_mac_resolution` after `tag.z` and
    /// `tag.tag_z` are immediately volatile-zeroized on single-use `answer_ic_challenge`; C-04).
    answered_ic_transcripts: BTreeMap<(u32, u32), (u128, u128, u128)>,

    /// Complaints filed locally by this validator (deduplicated by `local_complaint_keys`; M-01).
    local_complaints: Vec<CommitComplaint>,
    /// Deduplication keys `(dealer_id, reason_kind, peer_or_holder_id)` bounding `local_complaints`
    /// to `O(N^2)` and preventing OTS leaf exhaustion from repeated invalid peer messages (M-01).
    local_complaint_keys: BTreeSet<(u32, u8, u32)>,
    /// Distinct accusers who complained per dealer: `dealer_id -> set of accuser_ids`.
    complaint_accusers_by_dealer: BTreeMap<u32, BTreeSet<u32>>,
    /// Direct envelope/payload row-polynomial resolution targets per dealer (`InvalidEnvelopeMac` /
    /// `CorruptedPayload` / `MissingEnvelope` ONLY; NEVER populated by `PairwiseMismatch` or `InvalidIcMac`, C-08, C-10).
    complaints_by_dealer: BTreeMap<u32, BTreeSet<u32>>,
    /// Authenticated withdrawals `(dealer_id, accuser_id)` clearing direct envelope complaints after
    /// successful Commit-envelope retransmission (`M-05`).
    withdrawn_direct_complaints: BTreeSet<(u32, u32)>,
    /// Encoded per-recipient Commit share records retained ONLY during `BeaconPhase::Commit` to
    /// support zero-leakage authenticated Commit-envelope retransmission (`M-05`), volatile-zeroized
    /// on `lock_commit_phase` and `Drop`.
    local_dealer_encoded_records: BTreeMap<u32, Vec<u8>>,
    /// Zero-leak pairwise mismatch disputes `(dealer_id, accuser_id, peer_id)` (C-10, C-11).
    pairwise_disputes: BTreeSet<(u32, u32, u32)>,
    /// Authenticated pairwise cross-point resolution votes stored as an order-independent
    /// join-semilattice: `(dealer_id, accuser_id, peer_id) -> cross_point -> ((acc_saw_true,
    /// acc_saw_false), (peer_saw_true, peer_saw_false))` (R15 CRIT-08: eliminates first-writer-wins
    /// arrival-order forks under Byzantine voter equivocation!).
    pairwise_resolutions:
        BTreeMap<(u32, u32, u32), BTreeMap<u128, ((bool, bool), (bool, bool))>>,
    /// Distinct dealer-signed `PairwiseDisputeResolution` cross-points observed per canonical
    /// unordered pair `(dealer_id, min(a, p), max(a, p))` (C-01 / C-07: `len() > 1` is
    /// non-repudiable cryptographic proof of dealer equivocation -> disqualify dealer without
    /// disclosing any honest peer's row!).
    pairwise_signed_by_dealer: BTreeMap<(u32, u32, u32), BTreeSet<u128>>,
    /// Validators proven by non-repudiable WOTS+ signatures to have equivocated by signing BOTH
    /// `valid = true` and `valid = false` on the same pairwise resolution cross-point (R15 CRIT-08:
    /// deterministically detected and disqualified independent of message arrival order).
    equivocating_voters: BTreeSet<u32>,
    /// Distinct dealer-signed `DealerResolution` row polynomials observed per `(dealer_id,
    /// target_id)` (H-01: `len() > 1` proves dealer equivocation -> disqualify dealer!).
    dealer_resolution_signed_by_dealer: BTreeMap<(u32, u32), BTreeSet<Vec<u128>>>,
    /// Distinct dealer-signed `DealerResolution.reveal_commitment`s observed per `dealer_id`
    /// (R16 HIGH-14: `len() > 1` proves dealer equivocation; unique value authenticates
    /// `SecretReveal` for publicly resolved validators lacking `inbound_pairwise_auth`).
    dealer_resolution_reveal_commits: BTreeMap<u32, BTreeSet<[u8; 32]>>,
    /// Blinded IC-MAC disputes `(dealer_id, holder_id, accuser_id) -> (c, masked_m, masked_tag)` (C-08).
    ic_mac_disputes: BTreeMap<(u32, u32, u32), (u128, u128, u128)>,
    /// Published dealer-signed IC-MAC resolutions keyed per candidate `(vk.r, vk.a1, vk.a2)` ->
    /// `(holder_ok, accuser_ok)` (C-06, C-08).
    ic_mac_resolutions: BTreeMap<(u32, u32, u32), BTreeMap<(u128, u128, u128), (bool, bool)>>,
    /// Distinct dealer-signed `IcMacResolution` keys observed per dispute (C-06: `len() > 1` is
    /// non-repudiable proof of dealer equivocation -> disqualify dealer!).
    ic_mac_signed_by_dealer: BTreeMap<(u32, u32, u32), BTreeSet<(u128, u128, u128)>>,
    /// Per `(dealer_id, holder_id, accuser_id)` voters who already cast a `valid == true` IC-MAC
    /// resolution vote (bounds candidates per dispute to at most 2: holder and accuser, C-06).
    ic_mac_resolution_voters: BTreeMap<(u32, u32, u32), BTreeSet<u32>>,
    /// Approved resolutions keyed per candidate `row_poly` so a Byzantine first-writer
    /// cannot poison honest resolution votes for `(dealer_id, target_id)`.
    resolution_votes: BTreeMap<(u32, u32), BTreeMap<Vec<u128>, BTreeSet<u32>>>,
    /// Per `(dealer_id, target_id)` set of voters who have already cast a valid resolution vote
    /// (bounds candidate entries per complaint to at most `num_validators`).
    resolution_voters: BTreeMap<(u32, u32), BTreeSet<u32>>,
    /// Publicly resolved shares (when a dealer resolved a complaint by publishing a row).
    public_resolved_shares: BTreeMap<(u32, u32), u128>,
    /// Publicly resolved row polynomials `(dealer_id, target_id) -> row_poly` (C-09).
    public_resolved_rows: BTreeMap<(u32, u32), Vec<u128>>,
    /// Consensus-adopted `DealerResolution.reveal_commitment` per dealer (R16 HIGH-14).
    public_resolved_reveal_commits: BTreeMap<u32, [u8; 32]>,

    /// Locked qualified dealer set `C` (populated in `lock_commit_phase`).
    qualified_dealers: BTreeSet<u32>,
    /// Disqualified dealers excluded prior to Reveal.
    disqualified_dealers: BTreeSet<u32>,

    /// Verified direct reveals from qualified dealers: `dealer_id -> s_dealer`.
    verified_reveals: BTreeMap<u32, u128>,
    /// Verified direct reveal polynomials `dealer_id -> f_dealer(x)` (R16 MED-02: used to reject
    /// and retroactively purge forged `RecoveryShare`s on publicly resolved validators).
    verified_reveal_polys: BTreeMap<u32, Vec<u128>>,
    /// Bounded buffered authenticated `SecretReveal` candidate polynomials per dealer awaiting
    /// enough verified recovery points (`min_required`) to promote into `verified_reveals` (H-08, H-07).
    pending_reveals: BTreeMap<u32, Vec<Vec<u128>>>,
    /// Verified recovery shares per dealer: `dealer_id -> (holder_id -> y_holder)`.
    verified_recovery_shares: BTreeMap<u32, BTreeMap<u32, u128>>,
    /// Verified recovery row polynomials per dealer: `dealer_id -> (holder_id -> row_poly)` (C-09).
    verified_recovery_rows: BTreeMap<u32, BTreeMap<u32, Vec<u128>>>,

    /// Finalized beacon output once `finalize_epoch` succeeds.
    finalized_output: Option<EpochBeaconOutput>,
}

impl VernamBeacon {
    /// Create a new decentralized beacon instance for `validator_id` at `epoch`.
    pub fn new(config: BeaconConfig, epoch: u64, validator_id: u32) -> Result<Self, BeaconError> {
        config.check_validator(validator_id)?;
        Ok(Self {
            config,
            epoch,
            validator_id,
            phase: BeaconPhase::Commit,
            local_contribution: None,
            outbound_pairwise_auth: BTreeMap::new(),
            inbound_pairwise_auth: BTreeMap::new(),
            received_shares: BTreeMap::new(),
            local_dealer_ic_keys: BTreeMap::new(),
            sent_ic_challenges: BTreeMap::new(),
            verified_ic_responses: BTreeSet::new(),
            answered_ic_transcripts: BTreeMap::new(),
            local_complaints: Vec::new(),
            local_complaint_keys: BTreeSet::new(),
            complaint_accusers_by_dealer: BTreeMap::new(),
            complaints_by_dealer: BTreeMap::new(),
            withdrawn_direct_complaints: BTreeSet::new(),
            local_dealer_encoded_records: BTreeMap::new(),
            pairwise_disputes: BTreeSet::new(),
            pairwise_resolutions: BTreeMap::new(),
            pairwise_signed_by_dealer: BTreeMap::new(),
            equivocating_voters: BTreeSet::new(),
            dealer_resolution_signed_by_dealer: BTreeMap::new(),
            dealer_resolution_reveal_commits: BTreeMap::new(),
            ic_mac_disputes: BTreeMap::new(),
            ic_mac_resolutions: BTreeMap::new(),
            ic_mac_signed_by_dealer: BTreeMap::new(),
            ic_mac_resolution_voters: BTreeMap::new(),
            resolution_votes: BTreeMap::new(),
            resolution_voters: BTreeMap::new(),
            public_resolved_shares: BTreeMap::new(),
            public_resolved_rows: BTreeMap::new(),
            public_resolved_reveal_commits: BTreeMap::new(),
            qualified_dealers: BTreeSet::new(),
            disqualified_dealers: BTreeSet::new(),
            verified_reveals: BTreeMap::new(),
            verified_reveal_polys: BTreeMap::new(),
            pending_reveals: BTreeMap::new(),
            verified_recovery_shares: BTreeMap::new(),
            verified_recovery_rows: BTreeMap::new(),
            finalized_output: None,
        })
    }

    pub fn config(&self) -> BeaconConfig {
        self.config
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    pub fn validator_id(&self) -> u32 {
        self.validator_id
    }

    /// Validators proven by non-repudiable signatures to have equivocated on pairwise dispute
    /// resolution votes during the Commit phase (R15 CRIT-08).
    pub fn equivocating_voters(&self) -> &BTreeSet<u32> {
        &self.equivocating_voters
    }

    pub fn phase(&self) -> BeaconPhase {
        self.phase
    }

    /// Locally raised Commit-phase complaints (sign with `sign_local_complaints` before broadcast).
    pub fn local_complaints(&self) -> &[CommitComplaint] {
        &self.local_complaints
    }

    /// Return all locally raised Commit-phase complaints cryptographically signed by `signer` (C-12).
    pub fn sign_local_complaints(
        &self,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Vec<CommitComplaint> {
        self.local_complaints
            .iter()
            .cloned()
            .map(|c| c.signed_with(signer))
            .collect()
    }

    /// Locked qualified dealer IDs (available after `lock_commit_phase`).
    pub fn qualified_dealers(&self) -> Vec<u32> {
        self.qualified_dealers.iter().copied().collect()
    }

    /// Disqualified dealer IDs excluded before Reveal.
    pub fn disqualified_dealers(&self) -> Vec<u32> {
        self.disqualified_dealers.iter().copied().collect()
    }

    /// Finalized output if the round has completed.
    pub fn output(&self) -> Option<&EpochBeaconOutput> {
        self.finalized_output.as_ref()
    }

    fn require_phase(&self, expected: BeaconPhase) -> Result<(), BeaconError> {
        if self.phase != expected {
            return Err(BeaconError::WrongPhase {
                expected,
                got: self.phase,
            });
        }
        Ok(())
    }

    fn require_epoch(&self, got: u64) -> Result<(), BeaconError> {
        if got != self.epoch {
            return Err(BeaconError::WrongEpoch {
                expected: self.epoch,
                got,
            });
        }
        Ok(())
    }

    // ------------------------------------------------------------------------
    // Phase 1: Commit (Symmetric Bivariate Sharing + OTP+CW-MAC + IC-MAC)
    // ------------------------------------------------------------------------

    /// Sample a fresh uniform secret `s_i in F_p`, construct its symmetric bivariate
    /// polynomial `F_i(x, y)` + Rabin-Ben-Or IC-MACs, and seal one `ShareEnvelope`
    /// per peer using the provided single-use `OtpChannelKey`s.
    pub fn generate_commit_envelopes(
        &mut self,
        outgoing_keys: &[(u32, &OtpChannelKey)],
    ) -> Result<Vec<ShareEnvelope>, BeaconError> {
        let secret = random_field_elem();
        self.generate_commit_envelopes_with_secret(secret, outgoing_keys)
    }

    /// Same as `generate_commit_envelopes`, using an explicit secret scalar `secret`.
    pub fn generate_commit_envelopes_with_secret(
        &mut self,
        secret: u128,
        outgoing_keys: &[(u32, &OtpChannelKey)],
    ) -> Result<Vec<ShareEnvelope>, BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        // MED-09: Reject repeated Commit dealing once a local contribution has been dealt.
        if self.local_contribution.is_some() {
            return Err(BeaconError::DuplicateSubmission {
                validator_id: self.validator_id,
            });
        }
        if secret >= PRIME_P {
            return Err(BeaconError::InvalidEvaluationPoint(
                "dealer secret must be canonical (< PRIME_P)".to_string(),
            ));
        }
        let n = self.config.num_validators;
        if outgoing_keys.len() != n {
            return Err(BeaconError::InvalidConfig(format!(
                "expected {n} outgoing OTP keys, got {}",
                outgoing_keys.len()
            )));
        }

        let payload_len = self.config.share_payload_bytes();
        let mut key_map: BTreeMap<u32, &OtpChannelKey> = BTreeMap::new();
        for &(recipient_id, key) in outgoing_keys {
            self.config.check_validator(recipient_id)?;
            if key_map.insert(recipient_id, key).is_some() {
                return Err(BeaconError::DuplicateSubmission {
                    validator_id: recipient_id,
                });
            }
            if key.is_consumed() {
                return Err(BeaconError::OtpKeyAlreadyConsumed {
                    dealer: self.validator_id,
                    recipient: recipient_id,
                });
            }
            if key.pad_len() < payload_len {
                return Err(BeaconError::CorruptedPayload {
                    dealer: self.validator_id,
                    recipient: recipient_id,
                });
            }
        }

        let contrib = SecretContribution::from_secret(
            self.epoch,
            self.validator_id,
            self.config.threshold,
            secret,
        );

        // Compute every recipient's row polynomial and Shamir share y_j = g_j(0).
        let mut row_polys: Vec<Vec<u128>> = Vec::with_capacity(n);
        let mut shares_y: Vec<u128> = Vec::with_capacity(n);
        for j in 0..n as u32 {
            let row = contrib.row_poly_for_validator(j);
            shares_y.push(row[0]);
            row_polys.push(row);
        }

        // Generate Rabin-Ben-Or IC-MACs for every (holder j, verifier v) pair.
        let mut all_holder_tags: Vec<Vec<IcHolderTag>> = (0..n)
            .map(|_| Vec::with_capacity(n))
            .collect();
        let mut all_verifier_keys: Vec<Vec<IcVerifierKey>> = (0..n)
            .map(|_| Vec::with_capacity(n))
            .collect();

        for j in 0..n {
            let y_j = shares_y[j];
            for v in 0..n {
                let r = random_nonzero_field_elem();
                let a1 = random_field_elem();
                let a2 = random_field_elem();
                let z = random_field_elem();

                let tag_y = add_mod(mul_mod(r, y_j), a1);
                let tag_z = add_mod(mul_mod(r, z), a2);

                all_holder_tags[j].push(IcHolderTag {
                    z,
                    tag_y,
                    tag_z,
                    used: false,
                });
                let vk = IcVerifierKey { r, a1, a2 };
                self.local_dealer_ic_keys
                    .insert((j as u32, v as u32), vk.clone());
                all_verifier_keys[v].push(vk);
            }
        }

        let mut envelopes = Vec::with_capacity(n);
        let mut seal_err: Option<BeaconError> = None;
        for j in 0..n {
            let recipient_id = j as u32;
            let record = SecretShareRecord {
                epoch: self.epoch,
                dealer_id: self.validator_id,
                recipient_id,
                row_poly: std::mem::take(&mut row_polys[j]),
                ic_holder_tags: std::mem::take(&mut all_holder_tags[j]),
                ic_verifier_keys: std::mem::take(&mut all_verifier_keys[j]),
            };
            let encoded = record.encode();
            let key = key_map[&recipient_id];
            let env_res = ShareEnvelope::seal_extract_auth(
                self.epoch,
                self.validator_id,
                recipient_id,
                &encoded,
                key,
                None,
            );
            match env_res {
                Ok((env, auth)) => {
                    // C-12 + MED-09: Capture outbound pairwise auth pair atomically while consuming
                    // and zeroizing the single-use OTP pad.
                    self.outbound_pairwise_auth.insert(recipient_id, auth);
                    // M-05: Retain encoded record strictly during Commit for zero-leakage retransmission.
                    self.local_dealer_encoded_records.insert(recipient_id, encoded);
                    envelopes.push(env);
                }
                Err(err) => {
                    let mut encoded_wipe = encoded;
                    zeroize_slice(&mut encoded_wipe);
                    seal_err = Some(err);
                    break;
                }
            }
        }

        for row in &mut row_polys {
            for c in row {
                zeroize_u128(c);
            }
        }
        for y in &mut shares_y {
            zeroize_u128(y);
        }

        if let Some(err) = seal_err {
            return Err(err);
        }

        self.local_contribution = Some(contrib);
        Ok(envelopes)
    }

    /// Receive, authenticate (Carter-Wegman MAC), decrypt (OTP), and store a Commit-phase
    /// `ShareEnvelope` from `envelope.dealer_id`.
    ///
    /// If MAC verification or payload validation fails, automatically records a local
    /// `CommitComplaint` against `envelope.dealer_id` and returns the error.
    pub fn receive_commit_envelope(
        &mut self,
        envelope: &ShareEnvelope,
        incoming_key: &OtpChannelKey,
    ) -> Result<(), BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.require_epoch(envelope.epoch)?;
        self.config.check_validator(envelope.dealer_id)?;
        if envelope.recipient_id != self.validator_id {
            return Err(BeaconError::InvalidValidatorId {
                validator_id: envelope.recipient_id,
                num_validators: self.config.num_validators,
            });
        }
        if self.received_shares.contains_key(&envelope.dealer_id) {
            return Err(BeaconError::DuplicateSubmission {
                validator_id: envelope.dealer_id,
            });
        }
        let (mut plaintext, inbound_auth) = match envelope.open_extract_auth(incoming_key) {
            Ok(pair) => pair,
            Err(err @ BeaconError::OtpKeyAlreadyConsumed { .. }) => {
                return Err(err);
            }
            Err(err @ BeaconError::MacVerificationFailed { .. }) => {
                self.record_local_complaint(envelope.dealer_id, ComplaintReason::InvalidEnvelopeMac);
                return Err(err);
            }
            Err(err) => {
                self.record_local_complaint(envelope.dealer_id, ComplaintReason::CorruptedPayload);
                return Err(err);
            }
        };
        // C-12 + MED-09: Record inbound pairwise auth secret extracted during atomic single-use open.
        self.inbound_pairwise_auth
            .insert(envelope.dealer_id, inbound_auth);

        let decoded = SecretShareRecord::decode(
            self.epoch,
            envelope.dealer_id,
            self.validator_id,
            &self.config,
            &plaintext,
        );
        zeroize_slice(&mut plaintext);

        match decoded {
            Ok(record) => {
                // H-02 / C-05 / M-05: Clear any tentative local direct envelope complaints
                // (`InvalidEnvelopeMac`, `CorruptedPayload`, `MissingEnvelope`) now that an
                // authenticated valid Commit envelope from `envelope.dealer_id` has succeeded!
                let cleared_mac = self
                    .local_complaint_keys
                    .remove(&(envelope.dealer_id, 1, self.validator_id));
                let cleared_corrupt = self
                    .local_complaint_keys
                    .remove(&(envelope.dealer_id, 2, self.validator_id));
                let cleared_missing = self
                    .local_complaint_keys
                    .remove(&(envelope.dealer_id, 5, self.validator_id));
                if cleared_mac || cleared_corrupt || cleared_missing {
                    self.local_complaints.retain(|c| {
                        !(c.dealer_id == envelope.dealer_id
                            && c.accuser_id == self.validator_id
                            && matches!(
                                c.reason,
                                ComplaintReason::InvalidEnvelopeMac
                                    | ComplaintReason::CorruptedPayload
                                    | ComplaintReason::MissingEnvelope
                            ))
                    });
                    if let Some(s) = self.complaints_by_dealer.get_mut(&envelope.dealer_id) {
                        s.remove(&self.validator_id);
                    }
                    let has_any_local = self.local_complaints.iter().any(|c| {
                        c.dealer_id == envelope.dealer_id && c.accuser_id == self.validator_id
                    });
                    if !has_any_local {
                        if let Some(s) = self
                            .complaint_accusers_by_dealer
                            .get_mut(&envelope.dealer_id)
                        {
                            s.remove(&self.validator_id);
                        }
                    }
                }
                self.received_shares.insert(envelope.dealer_id, record);
                Ok(())
            }
            Err(err) => {
                self.record_local_complaint(envelope.dealer_id, ComplaintReason::CorruptedPayload);
                Err(err)
            }
        }
    }

    /// Retransmit this dealer's exact already-committed Commit `ShareEnvelope` to `recipient_id`
    /// under a fresh single-use [`OtpChannelKey`] (`M-05`).
    ///
    /// Allows an honest dealer and honest recipient to recover from a dropped or corrupted Commit
    /// envelope privately with ZERO public share disclosure and ZERO Byzantine resolution votes.
    pub fn retransmit_commit_envelope(
        &mut self,
        recipient_id: u32,
        fresh_key: &OtpChannelKey,
    ) -> Result<ShareEnvelope, BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.config.check_validator(recipient_id)?;
        let encoded = self
            .local_dealer_encoded_records
            .get(&recipient_id)
            .ok_or(BeaconError::InsufficientShares {
                dealer: self.validator_id,
                have: 0,
                need: 1,
            })?;
        let initial_auth = self.outbound_pairwise_auth.get(&recipient_id).copied();
        let (env, auth) = ShareEnvelope::seal_extract_auth(
            self.epoch,
            self.validator_id,
            recipient_id,
            encoded,
            fresh_key,
            initial_auth,
        )?;
        // HIGH-20 + H-18: Preserve the initial `outbound_pairwise_auth[recipient_id]` AND
        // transport it inside the fresh-key-authenticated `retransmit_auth_ct` field so whether
        // the recipient opens the delayed original envelope OR the retransmitted envelope, both
        // peers hold the exact same pairwise authentication key!
        self.outbound_pairwise_auth
            .entry(recipient_id)
            .or_insert(auth);
        Ok(env)
    }

    /// Emit non-repudiably signed `MissingEnvelope` [`CommitComplaint`]s for every dealer `d`
    /// from whom this validator has neither received a valid Commit envelope nor adopted a public
    /// resolution prior to the Commit deadline (`C-05`).
    ///
    /// Calling this at the Commit deadline and broadcasting the returned complaints guarantees
    /// that a single Byzantine dealer silently withholding an envelope from one honest validator
    /// can NEVER split `qualified_dealers` or fork `EpochBeaconOutput.gamma`.
    pub fn complain_missing_envelopes(
        &mut self,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Result<Vec<CommitComplaint>, BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        let mut emitted = Vec::new();
        for dealer_id in 0..self.config.num_validators as u32 {
            if self.received_shares.contains_key(&dealer_id)
                || self
                    .public_resolved_shares
                    .contains_key(&(dealer_id, self.validator_id))
            {
                continue;
            }
            self.record_local_complaint(dealer_id, ComplaintReason::MissingEnvelope);
            emitted.push(
                CommitComplaint {
                    epoch: self.epoch,
                    dealer_id,
                    accuser_id: self.validator_id,
                    reason: ComplaintReason::MissingEnvelope,
                    sig: crate::safety_finality::ValidatorVoteSig {
                        validator_id: self.validator_id as u64,
                        ots_sig_bytes: Vec::new(),
                        uss_tag: None,
                    },
                }
                .signed_with(signer),
            );
        }
        Ok(emitted)
    }

    /// Emit a signed [`ComplaintWithdrawal`] clearing our prior direct Commit-envelope complaint
    /// against `dealer_id` after receiving a valid retransmitted Commit envelope (`M-05`).
    pub fn generate_complaint_withdrawal(
        &mut self,
        dealer_id: u32,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Result<ComplaintWithdrawal, BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.config.check_validator(dealer_id)?;
        if !self.received_shares.contains_key(&dealer_id) {
            return Err(BeaconError::InsufficientShares {
                dealer: dealer_id,
                have: 0,
                need: 1,
            });
        }
        let withdrawal = ComplaintWithdrawal {
            epoch: self.epoch,
            dealer_id,
            accuser_id: self.validator_id,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: self.validator_id as u64,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        }
        .signed_with(signer);
        self.withdrawn_direct_complaints
            .insert((dealer_id, self.validator_id));
        if let Some(s) = self.complaints_by_dealer.get_mut(&dealer_id) {
            s.remove(&self.validator_id);
        }
        Ok(withdrawal)
    }

    /// Authenticate and record a peer's broadcast [`ComplaintWithdrawal`] clearing that accuser's
    /// direct Commit-envelope complaint against `withdrawal.dealer_id` (`M-05`).
    pub fn register_complaint_withdrawal(
        &mut self,
        withdrawal: &ComplaintWithdrawal,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<(), BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.require_epoch(withdrawal.epoch)?;
        self.config.check_validator(withdrawal.dealer_id)?;
        self.config.check_validator(withdrawal.accuser_id)?;
        if withdrawal.sig.validator_id != withdrawal.accuser_id as u64
            || !verifier.verify_validator_vote_non_repudiable(
                withdrawal.accuser_id as u64,
                &withdrawal.sign_bytes(),
                &withdrawal.sig,
            )
        {
            return Err(BeaconError::MacVerificationFailed {
                dealer: withdrawal.dealer_id,
                recipient: withdrawal.accuser_id,
            });
        }
        self.withdrawn_direct_complaints
            .insert((withdrawal.dealer_id, withdrawal.accuser_id));
        if let Some(s) = self.complaints_by_dealer.get_mut(&withdrawal.dealer_id) {
            s.remove(&withdrawal.accuser_id);
        }
        Ok(())
    }

    /// Generate pairwise-authenticated, zero-leakage symmetry checks `g_me(x_peer)` for every dealer
    /// whose envelope we successfully received and every peer `peer != me` (C-12).
    pub fn generate_pairwise_checks(&self) -> Vec<PairwiseConsistencyCheck> {
        let mut checks = Vec::new();
        if self.phase != BeaconPhase::Commit {
            return checks;
        }
        for (&dealer_id, record) in &self.received_shares {
            for peer_id in 0..self.config.num_validators as u32 {
                if peer_id == self.validator_id {
                    continue;
                }
                let Some(&(cw_r, cw_mask)) = self.outbound_pairwise_auth.get(&peer_id) else {
                    continue;
                };
                let eval_point = record.eval_at_peer(peer_id);
                let auth_tag = compute_pairwise_check_tag(
                    cw_r,
                    cw_mask,
                    self.epoch,
                    dealer_id,
                    self.validator_id,
                    peer_id,
                    eval_point,
                );
                checks.push(PairwiseConsistencyCheck {
                    epoch: self.epoch,
                    dealer_id,
                    from_id: self.validator_id,
                    to_id: peer_id,
                    eval_point,
                    auth_tag,
                });
            }
        }
        checks
    }

    /// Authenticate a peer's pairwise check under the shared `(from_id, to_id)` pairwise key (C-12)
    /// and verify `g_from(x_me) == g_me(x_from)` for `check.dealer_id`.
    ///
    /// Fails closed with `Err(MacVerificationFailed)` if the pairwise tag is missing or invalid
    /// (preventing unauthenticated spoofed checks from filing complaints!). Returns `Ok(true)` if
    /// consistent, or `Ok(false)` on authenticated mismatch (recording a `PairwiseMismatch` dispute).
    pub fn verify_pairwise_check(
        &mut self,
        check: &PairwiseConsistencyCheck,
    ) -> Result<bool, BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.require_epoch(check.epoch)?;
        self.config.check_validator(check.dealer_id)?;
        self.config.check_validator(check.from_id)?;
        if check.to_id != self.validator_id {
            return Err(BeaconError::InvalidValidatorId {
                validator_id: check.to_id,
                num_validators: self.config.num_validators,
            });
        }

        // C-12: Strict fail-closed pairwise authentication BEFORE touching any complaint state!
        let &(cw_r, cw_mask) = self
            .inbound_pairwise_auth
            .get(&check.from_id)
            .ok_or(BeaconError::MacVerificationFailed {
                dealer: check.from_id,
                recipient: self.validator_id,
            })?;
        let expected_tag = compute_pairwise_check_tag(
            cw_r,
            cw_mask,
            check.epoch,
            check.dealer_id,
            check.from_id,
            check.to_id,
            check.eval_point,
        );
        if !ct_eq_16(&check.auth_tag, &expected_tag) {
            return Err(BeaconError::MacVerificationFailed {
                dealer: check.from_id,
                recipient: self.validator_id,
            });
        }

        let Some(record) = self.received_shares.get(&check.dealer_id) else {
            self.record_local_complaint(check.dealer_id, ComplaintReason::MissingEnvelope);
            return Ok(false);
        };
        let expected = record.eval_at_peer(check.from_id);
        if check.eval_point < PRIME_P && expected == check.eval_point {
            Ok(true)
        } else {
            self.record_local_complaint(
                check.dealer_id,
                ComplaintReason::PairwiseMismatch {
                    peer_id: check.from_id,
                },
            );
            Ok(false)
        }
    }

    /// Generate sender-authenticated Rabin-Ben-Or zero-knowledge IC-MAC challenges for every
    /// `(dealer, holder)` pair (C-04).
    pub fn generate_ic_challenges(&mut self) -> Vec<IcChallenge> {
        let mut challenges = Vec::new();
        if self.phase != BeaconPhase::Commit {
            return challenges;
        }
        let dealers: Vec<u32> = self.received_shares.keys().copied().collect();
        for dealer_id in dealers {
            for holder_id in 0..self.config.num_validators as u32 {
                // L-06: Never overwrite an already-sent challenge `c` for `(dealer_id, holder_id)`
                // on repeated incremental Commit-phase calls!
                if self.sent_ic_challenges.contains_key(&(dealer_id, holder_id)) {
                    continue;
                }
                let Some(&(cw_r, cw_mask)) = self.outbound_pairwise_auth.get(&holder_id) else {
                    continue;
                };
                let c = random_nonzero_field_elem();
                self.sent_ic_challenges.insert((dealer_id, holder_id), c);
                let auth_tag = compute_ic_challenge_tag(
                    cw_r,
                    cw_mask,
                    self.epoch,
                    dealer_id,
                    holder_id,
                    self.validator_id,
                    c,
                );
                challenges.push(IcChallenge {
                    epoch: self.epoch,
                    dealer_id,
                    holder_id,
                    verifier_id: self.validator_id,
                    challenge_c: c,
                    auth_tag,
                });
            }
        }
        challenges
    }

    /// Answer a sender-authenticated verifier's Commit-phase IC-MAC challenge strictly ONCE per
    /// `(dealer_id, verifier_id)` without revealing our share `y_j` (C-04).
    ///
    /// Authenticates `challenge.verifier_id` against `inbound_pairwise_auth` in constant time,
    /// rejects any second query against the same `(dealer_id, verifier_id)` (preventing two-query
    /// OTP blinding cancellation `y = (m1 - m2)/(c1 - c2)`), and immediately volatile-zeroizes
    /// `IcHolderTag.z` and `IcHolderTag.tag_z` after computing the single blinded response.
    pub fn answer_ic_challenge(
        &mut self,
        challenge: &IcChallenge,
    ) -> Result<IcResponse, BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.require_epoch(challenge.epoch)?;
        self.config.check_validator(challenge.dealer_id)?;
        self.config.check_validator(challenge.verifier_id)?;
        if challenge.holder_id != self.validator_id {
            return Err(BeaconError::InvalidValidatorId {
                validator_id: challenge.holder_id,
                num_validators: self.config.num_validators,
            });
        }
        if challenge.challenge_c == 0 || challenge.challenge_c >= PRIME_P {
            return Err(BeaconError::InvalidEvaluationPoint(
                "IC challenge scalar c must satisfy 0 < c < PRIME_P".to_string(),
            ));
        }

        // C-04: Authenticate `challenge.verifier_id` via pairwise channel secret BEFORE touching
        // any one-time blinding scalar `IcHolderTag.z`!
        let &(cw_r, cw_mask) = self
            .inbound_pairwise_auth
            .get(&challenge.verifier_id)
            .ok_or(BeaconError::MacVerificationFailed {
                dealer: challenge.verifier_id,
                recipient: self.validator_id,
            })?;
        let expected_tag = compute_ic_challenge_tag(
            cw_r,
            cw_mask,
            challenge.epoch,
            challenge.dealer_id,
            challenge.holder_id,
            challenge.verifier_id,
            challenge.challenge_c,
        );
        if !ct_eq_16(&challenge.auth_tag, &expected_tag) {
            return Err(BeaconError::MacVerificationFailed {
                dealer: challenge.verifier_id,
                recipient: self.validator_id,
            });
        }

        let &(out_cw_r, out_cw_mask) = self
            .outbound_pairwise_auth
            .get(&challenge.verifier_id)
            .ok_or(BeaconError::MacVerificationFailed {
                dealer: self.validator_id,
                recipient: challenge.verifier_id,
            })?;

        let c = challenge.challenge_c;

        let record = self
            .received_shares
            .get_mut(&challenge.dealer_id)
            .ok_or(BeaconError::InsufficientShares {
                dealer: challenge.dealer_id,
                have: 0,
                need: 1,
            })?;
        let y = record.share_value();
        let tag = &mut record.ic_holder_tags[challenge.verifier_id as usize];
        if tag.used {
            return Err(BeaconError::DuplicateSubmission {
                validator_id: challenge.verifier_id,
            });
        }

        let masked_m = add_mod(mul_mod(c, y), tag.z);
        let masked_tag = add_mod(mul_mod(c, tag.tag_y), tag.tag_z);

        // C-04: Consume and immediately volatile-zeroize one-time blinding scalars `z` and `tag_z`!
        tag.used = true;
        zeroize_u128(&mut tag.z);
        zeroize_u128(&mut tag.tag_z);

        self.answered_ic_transcripts.insert(
            (challenge.dealer_id, challenge.verifier_id),
            (c, masked_m, masked_tag),
        );

        let auth_tag = compute_ic_response_tag(
            out_cw_r,
            out_cw_mask,
            self.epoch,
            challenge.dealer_id,
            self.validator_id,
            challenge.verifier_id,
            masked_m,
            masked_tag,
        );

        Ok(IcResponse {
            epoch: self.epoch,
            dealer_id: challenge.dealer_id,
            holder_id: self.validator_id,
            verifier_id: challenge.verifier_id,
            masked_m,
            masked_tag,
            auth_tag,
        })
    }

    /// Verify a holder's Commit-phase zero-knowledge IC-MAC response.
    ///
    /// Authenticates `response.holder_id` under `inbound_pairwise_auth` BEFORE checking
    /// `verify_masked_response` or recording any `InvalidIcMac` complaint (H-07), and ignores
    /// subsequent replayed/spoofed responses once `(dealer_id, holder_id)` already succeeded.
    ///
    /// Returns `Ok(true)` if valid, `Ok(false)` if invalid (and records a `CommitComplaint`).
    pub fn verify_ic_response(&mut self, response: &IcResponse) -> Result<bool, BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.require_epoch(response.epoch)?;
        self.config.check_validator(response.dealer_id)?;
        self.config.check_validator(response.holder_id)?;
        if response.verifier_id != self.validator_id {
            return Err(BeaconError::InvalidValidatorId {
                validator_id: response.verifier_id,
                num_validators: self.config.num_validators,
            });
        }

        // H-07: Strictly authenticate `response.holder_id` via pairwise channel secret BEFORE
        // checking `verify_masked_response` or recording any `InvalidIcMac` complaint!
        let &(cw_r, cw_mask) = self
            .inbound_pairwise_auth
            .get(&response.holder_id)
            .ok_or(BeaconError::MacVerificationFailed {
                dealer: response.holder_id,
                recipient: self.validator_id,
            })?;
        let expected_tag = compute_ic_response_tag(
            cw_r,
            cw_mask,
            response.epoch,
            response.dealer_id,
            response.holder_id,
            response.verifier_id,
            response.masked_m,
            response.masked_tag,
        );
        if !ct_eq_16(&response.auth_tag, &expected_tag) {
            return Err(BeaconError::MacVerificationFailed {
                dealer: response.holder_id,
                recipient: self.validator_id,
            });
        }

        if self
            .verified_ic_responses
            .contains(&(response.dealer_id, response.holder_id))
        {
            return Ok(true);
        }

        let Some(&c) = self
            .sent_ic_challenges
            .get(&(response.dealer_id, response.holder_id))
        else {
            return Err(BeaconError::InvalidEvaluationPoint(
                "no matching IC challenge recorded".to_string(),
            ));
        };
        let Some(record) = self.received_shares.get(&response.dealer_id) else {
            self.record_local_complaint(response.dealer_id, ComplaintReason::MissingEnvelope);
            return Ok(false);
        };
        let key = &record.ic_verifier_keys[response.holder_id as usize];
        if key.verify_masked_response(c, response.masked_m, response.masked_tag) {
            self.verified_ic_responses
                .insert((response.dealer_id, response.holder_id));
            Ok(true)
        } else {
            self.record_local_complaint(
                response.dealer_id,
                ComplaintReason::InvalidIcMac {
                    holder_id: response.holder_id,
                    challenge_c: c,
                    masked_m: response.masked_m,
                    masked_tag: response.masked_tag,
                },
            );
            Ok(false)
        }
    }

    fn record_local_complaint(&mut self, dealer_id: u32, reason: ComplaintReason) {
        // M-01: Deduplicate local complaints by `(dealer_id, reason_kind, peer_or_holder_id)` so
        // repeated invalid peer messages can NEVER grow memory unboundedly or exhaust OTS leaves!
        let dedup_key = match &reason {
            ComplaintReason::InvalidEnvelopeMac => (dealer_id, 1u8, self.validator_id),
            ComplaintReason::CorruptedPayload => (dealer_id, 2u8, self.validator_id),
            ComplaintReason::PairwiseMismatch { peer_id } => (dealer_id, 3u8, *peer_id),
            ComplaintReason::InvalidIcMac { holder_id, .. } => (dealer_id, 4u8, *holder_id),
            ComplaintReason::MissingEnvelope => (dealer_id, 5u8, self.validator_id),
        };
        if !self.local_complaint_keys.insert(dedup_key) {
            return;
        }
        let complaint = CommitComplaint {
            epoch: self.epoch,
            dealer_id,
            accuser_id: self.validator_id,
            reason: reason.clone(),
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: self.validator_id as u64,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        self.complaint_accusers_by_dealer
            .entry(dealer_id)
            .or_default()
            .insert(self.validator_id);
        match reason {
            ComplaintReason::InvalidIcMac {
                holder_id,
                challenge_c,
                masked_m,
                masked_tag,
            } => {
                // C-08: NEVER insert `holder_id` into `complaints_by_dealer` (row-polynomial
                // reveal set)! Record as a blinded IC-MAC dispute instead.
                self.ic_mac_disputes.insert(
                    (dealer_id, holder_id, self.validator_id),
                    (challenge_c, masked_m, masked_tag),
                );
            }
            ComplaintReason::PairwiseMismatch { peer_id } => {
                // C-10: NEVER insert honest `accuser_id` into `complaints_by_dealer` (row-polynomial
                // reveal set)! Resolve via single cross-point `PairwiseDisputeResolution` instead!
                self.pairwise_disputes
                    .insert((dealer_id, self.validator_id, peer_id));
            }
            ComplaintReason::InvalidEnvelopeMac
            | ComplaintReason::CorruptedPayload
            | ComplaintReason::MissingEnvelope => {
                self.complaints_by_dealer
                    .entry(dealer_id)
                    .or_default()
                    .insert(self.validator_id);
            }
        }
        self.local_complaints.push(complaint);
    }

    /// Authenticate and register a peer's broadcast `CommitComplaint` during the Commit phase (C-10, C-12).
    pub fn register_complaint(
        &mut self,
        complaint: CommitComplaint,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<(), BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.require_epoch(complaint.epoch)?;
        self.config.check_validator(complaint.dealer_id)?;
        self.config.check_validator(complaint.accuser_id)?;
        // C-12: Strictly authenticate `complaint.sig` BEFORE mutating any complaint state!
        if complaint.sig.validator_id != complaint.accuser_id as u64 {
            return Err(BeaconError::MacVerificationFailed {
                dealer: complaint.dealer_id,
                recipient: complaint.accuser_id,
            });
        }
        let sign_msg = complaint.sign_bytes();
        if !verifier.verify_validator_vote_non_repudiable(
            complaint.accuser_id as u64,
            &sign_msg,
            &complaint.sig,
        ) {
            return Err(BeaconError::MacVerificationFailed {
                dealer: complaint.dealer_id,
                recipient: complaint.accuser_id,
            });
        }
        match complaint.reason {
            ComplaintReason::InvalidIcMac {
                holder_id,
                challenge_c,
                masked_m,
                masked_tag,
            } => {
                self.config.check_validator(holder_id)?;
                if challenge_c == 0
                    || challenge_c >= PRIME_P
                    || masked_m >= PRIME_P
                    || masked_tag >= PRIME_P
                {
                    return Err(BeaconError::InconsistentShares {
                        dealer: complaint.dealer_id,
                        reason: "non-canonical InvalidIcMac blinded transcript".to_string(),
                    });
                }
                // C-08: Record as blinded IC-MAC dispute WITHOUT forcing dealer to reveal
                // `g_holder_id(y)`!
                self.complaint_accusers_by_dealer
                    .entry(complaint.dealer_id)
                    .or_default()
                    .insert(complaint.accuser_id);
                self.ic_mac_disputes.insert(
                    (complaint.dealer_id, holder_id, complaint.accuser_id),
                    (challenge_c, masked_m, masked_tag),
                );
            }
            ComplaintReason::PairwiseMismatch { peer_id } => {
                self.config.check_validator(peer_id)?;
                // C-10: Record as zero-leak pairwise cross-point dispute WITHOUT inserting
                // `accuser_id` into `complaints_by_dealer`!
                self.complaint_accusers_by_dealer
                    .entry(complaint.dealer_id)
                    .or_default()
                    .insert(complaint.accuser_id);
                self.pairwise_disputes
                    .insert((complaint.dealer_id, complaint.accuser_id, peer_id));
            }
            ComplaintReason::InvalidEnvelopeMac
            | ComplaintReason::CorruptedPayload
            | ComplaintReason::MissingEnvelope => {
                self.complaint_accusers_by_dealer
                    .entry(complaint.dealer_id)
                    .or_default()
                    .insert(complaint.accuser_id);
                if !self
                    .withdrawn_direct_complaints
                    .contains(&(complaint.dealer_id, complaint.accuser_id))
                {
                    self.complaints_by_dealer
                        .entry(complaint.dealer_id)
                        .or_default()
                        .insert(complaint.accuser_id);
                }
            }
        }
        Ok(())
    }

    /// Generate a zero-leakage, dealer-signed [`PairwiseDisputeResolution`] answering a
    /// `PairwiseMismatch` dispute `(accuser_id, peer_id)` by publishing ONLY the single
    /// cross-point scalar `F_dealer(x_accuser, x_peer)` signed by `dealer_id` (C-07, C-10).
    pub fn generate_pairwise_resolution(
        &self,
        accuser_id: u32,
        peer_id: u32,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Result<PairwiseDisputeResolution, BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.config.check_validator(accuser_id)?;
        self.config.check_validator(peer_id)?;
        let contrib = self
            .local_contribution
            .as_ref()
            .ok_or(BeaconError::InsufficientShares {
                dealer: self.validator_id,
                have: 0,
                need: 1,
            })?;
        let mut row = contrib.row_poly_for_validator(accuser_id);
        let cross_point = eval_poly(&row, validator_eval_x(peer_id));
        for c in row.iter_mut() {
            zeroize_u128(c);
        }
        let res = PairwiseDisputeResolution {
            epoch: self.epoch,
            dealer_id: self.validator_id,
            accuser_id,
            peer_id,
            cross_point,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: self.validator_id as u64,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        }
        .signed_with(signer);
        Ok(res)
    }

    /// Verify a dealer-signed [`PairwiseDisputeResolution`] locally and emit a signed
    /// [`PairwiseDisputeVote`] (C-07, C-10, C-12).
    pub fn verify_pairwise_resolution(
        &mut self,
        resolution: &PairwiseDisputeResolution,
        signer: &crate::safety_finality::HashOtsValidatorKey,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<PairwiseDisputeVote, BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.require_epoch(resolution.epoch)?;
        self.config.check_validator(resolution.dealer_id)?;
        self.config.check_validator(resolution.accuser_id)?;
        self.config.check_validator(resolution.peer_id)?;

        // C-07: Strictly verify dealer's non-repudiable signature on `resolution` FIRST!
        if resolution.sig.validator_id != resolution.dealer_id as u64
            || !verifier.verify_validator_vote_non_repudiable(
                resolution.dealer_id as u64,
                &resolution.sign_bytes(),
                &resolution.sig,
            )
        {
            return Err(BeaconError::MacVerificationFailed {
                dealer: resolution.dealer_id,
                recipient: self.validator_id,
            });
        }

        let valid = if resolution.cross_point >= PRIME_P {
            false
        } else if self.validator_id == resolution.accuser_id {
            self.received_shares
                .get(&resolution.dealer_id)
                .is_some_and(|rec| rec.eval_at_peer(resolution.peer_id) == resolution.cross_point)
        } else if self.validator_id == resolution.peer_id {
            self.received_shares
                .get(&resolution.dealer_id)
                .is_some_and(|rec| rec.eval_at_peer(resolution.accuser_id) == resolution.cross_point)
        } else {
            false
        };

        let mut vote = PairwiseDisputeVote {
            epoch: self.epoch,
            dealer_id: resolution.dealer_id,
            accuser_id: resolution.accuser_id,
            peer_id: resolution.peer_id,
            voter_id: self.validator_id,
            valid,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: self.validator_id as u64,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        let msg = vote.sign_bytes(resolution.cross_point);
        vote.sig = signer.sign_message(&msg);
        self.register_pairwise_resolution_vote(resolution, vote.clone(), verifier)?;
        Ok(vote)
    }

    /// Authenticate both `resolution` (signed by `dealer_id`) and `vote` (signed by `voter_id`),
    /// and tally the participant's [`PairwiseDisputeVote`] (C-07, C-10, C-12).
    pub fn register_pairwise_resolution_vote(
        &mut self,
        resolution: &PairwiseDisputeResolution,
        vote: PairwiseDisputeVote,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<(), BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.require_epoch(resolution.epoch)?;
        self.require_epoch(vote.epoch)?;
        self.config.check_validator(resolution.dealer_id)?;
        self.config.check_validator(resolution.accuser_id)?;
        self.config.check_validator(resolution.peer_id)?;
        self.config.check_validator(vote.voter_id)?;

        // C-07: Strictly verify `resolution.sig` from `dealer_id` BEFORE touching ANY map!
        // Prevents Byzantine accusers from poisoning the candidate cap or fabricating fake
        // equivocations on behalf of honest dealers!
        if resolution.sig.validator_id != resolution.dealer_id as u64
            || !verifier.verify_validator_vote_non_repudiable(
                resolution.dealer_id as u64,
                &resolution.sign_bytes(),
                &resolution.sig,
            )
        {
            return Err(BeaconError::MacVerificationFailed {
                dealer: resolution.dealer_id,
                recipient: vote.voter_id,
            });
        }

        if vote.dealer_id != resolution.dealer_id
            || vote.accuser_id != resolution.accuser_id
            || vote.peer_id != resolution.peer_id
        {
            return Err(BeaconError::InconsistentShares {
                dealer: resolution.dealer_id,
                reason: "pairwise resolution vote target mismatch".to_string(),
            });
        }
        // C-12: Strictly authenticate vote.sig BEFORE mutating voters_seen!
        if vote.sig.validator_id != vote.voter_id as u64 {
            return Err(BeaconError::MacVerificationFailed {
                dealer: resolution.dealer_id,
                recipient: vote.voter_id,
            });
        }
        let msg = vote.sign_bytes(resolution.cross_point);
        if !verifier.verify_validator_vote_non_repudiable(vote.voter_id as u64, &msg, &vote.sig) {
            return Err(BeaconError::MacVerificationFailed {
                dealer: resolution.dealer_id,
                recipient: vote.voter_id,
            });
        }
        if resolution.cross_point >= PRIME_P {
            return Ok(());
        }
        let key = (resolution.dealer_id, resolution.accuser_id, resolution.peer_id);
        // C-01 / C-07: Canonicalize unordered pair `(min(a, p), max(a, p))` so a dealer signing
        // conflicting cross-points for `(D, a, p)` vs `(D, p, a)` is detected as equivocating!
        let canonical_pair_key = (
            resolution.dealer_id,
            resolution.accuser_id.min(resolution.peer_id),
            resolution.accuser_id.max(resolution.peer_id),
        );
        let signed_cps = self
            .pairwise_signed_by_dealer
            .entry(canonical_pair_key)
            .or_default();
        if signed_cps.len() < 2 {
            signed_cps.insert(resolution.cross_point);
        }

        if vote.voter_id != resolution.accuser_id && vote.voter_id != resolution.peer_id {
            return Ok(());
        }
        let cands_map = self.pairwise_resolutions.entry(key).or_default();
        if !cands_map.contains_key(&resolution.cross_point) && cands_map.len() >= 4 {
            return Ok(());
        }
        // R15 CRIT-08: Order-independent join-semilattice `(saw_true, saw_false)` per participant.
        // Never drop a conflicting second vote (first-writer-wins): if a Byzantine validator signs
        // BOTH `valid = true` and `valid = false` on distinct WOTS+ leaves for the same
        // `(dealer, accuser, peer, cross_point)`, record both bits and slash/disqualify the
        // equivocating validator identically on every honest node regardless of arrival order!
        let entry = cands_map
            .entry(resolution.cross_point)
            .or_insert(((false, false), (false, false)));
        if vote.voter_id == resolution.accuser_id {
            if vote.valid {
                entry.0.0 = true;
            } else {
                entry.0.1 = true;
            }
            if entry.0.0 && entry.0.1 {
                self.equivocating_voters.insert(vote.voter_id);
            }
        }
        if vote.voter_id == resolution.peer_id {
            if vote.valid {
                entry.1.0 = true;
            } else {
                entry.1.1 = true;
            }
            if entry.1.0 && entry.1.1 {
                self.equivocating_voters.insert(vote.voter_id);
            }
        }
        Ok(())
    }

    /// Generate a zero-leakage, dealer-signed blinded [`IcMacResolution`] answering an
    /// `InvalidIcMac` dispute for `(holder_id, accuser_id)` by publishing ONLY `accuser_id`'s
    /// `IcVerifierKey` signed by `dealer_id` (C-06, C-08).
    pub fn generate_ic_mac_resolution(
        &self,
        holder_id: u32,
        accuser_id: u32,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Result<IcMacResolution, BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.config.check_validator(holder_id)?;
        self.config.check_validator(accuser_id)?;
        let verifier_key = self
            .local_dealer_ic_keys
            .get(&(holder_id, accuser_id))
            .cloned()
            .ok_or(BeaconError::InsufficientShares {
                dealer: self.validator_id,
                have: 0,
                need: 1,
            })?;
        let res = IcMacResolution {
            epoch: self.epoch,
            dealer_id: self.validator_id,
            holder_id,
            accuser_id,
            verifier_key,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: self.validator_id as u64,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        }
        .signed_with(signer);
        Ok(res)
    }

    /// Verify a dealer-signed [`IcMacResolution`] locally and emit a signed [`IcMacResolutionVote`]
    /// (C-04, C-06, C-08, C-12).
    ///
    /// - Strictly verifies `resolution.sig` from `dealer_id` first (C-06).
    /// - If `self.validator_id == holder_id`: checks `r * y + a1 == tag_y` AND either
    ///   `r * z + a2 == tag_z` (if not yet challenged) OR `vk.verify_masked_response(c, m, tag_m)`
    ///   using the recorded single-use transcript (since `z` and `tag_z` were volatile-zeroized
    ///   upon `answer_ic_challenge`; algebraically 100% equivalent!).
    /// - If `self.validator_id == accuser_id`: checks whether `resolution.verifier_key` equals
    ///   the `IcVerifierKey` the dealer originally sent `accuser_id`.
    pub fn verify_ic_mac_resolution(
        &mut self,
        resolution: &IcMacResolution,
        signer: &crate::safety_finality::HashOtsValidatorKey,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<IcMacResolutionVote, BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.require_epoch(resolution.epoch)?;
        self.config.check_validator(resolution.dealer_id)?;
        self.config.check_validator(resolution.holder_id)?;
        self.config.check_validator(resolution.accuser_id)?;

        // C-06: Strictly verify dealer's non-repudiable signature on `resolution` FIRST!
        if resolution.sig.validator_id != resolution.dealer_id as u64
            || !verifier.verify_validator_vote_non_repudiable(
                resolution.dealer_id as u64,
                &resolution.sign_bytes(),
                &resolution.sig,
            )
        {
            return Err(BeaconError::MacVerificationFailed {
                dealer: resolution.dealer_id,
                recipient: self.validator_id,
            });
        }

        let vk = &resolution.verifier_key;
        let canonical = vk.r != 0 && vk.r < PRIME_P && vk.a1 < PRIME_P && vk.a2 < PRIME_P;
        let valid = if !canonical {
            false
        } else if self.validator_id == resolution.holder_id {
            if let Some(rec) = self.received_shares.get(&resolution.dealer_id) {
                let tag = &rec.ic_holder_tags[resolution.accuser_id as usize];
                let y = rec.share_value();
                let tag_y_ok = add_mod(mul_mod(vk.r, y), vk.a1) == tag.tag_y;
                let tag_z_ok = if tag.used {
                    self.answered_ic_transcripts
                        .get(&(resolution.dealer_id, resolution.accuser_id))
                        .is_some_and(|&(c, masked_m, masked_tag)| {
                            vk.verify_masked_response(c, masked_m, masked_tag)
                        })
                } else {
                    add_mod(mul_mod(vk.r, tag.z), vk.a2) == tag.tag_z
                };
                tag_y_ok && tag_z_ok
            } else {
                false
            }
        } else if self.validator_id == resolution.accuser_id {
            self.received_shares
                .get(&resolution.dealer_id)
                .is_some_and(|rec| &rec.ic_verifier_keys[resolution.holder_id as usize] == vk)
        } else {
            false
        };

        let mut vote = IcMacResolutionVote {
            epoch: self.epoch,
            dealer_id: resolution.dealer_id,
            holder_id: resolution.holder_id,
            accuser_id: resolution.accuser_id,
            voter_id: self.validator_id,
            valid,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: self.validator_id as u64,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        let msg = vote.sign_bytes(&resolution.verifier_key);
        vote.sig = signer.sign_message(&msg);
        self.register_ic_mac_resolution_vote(resolution, vote.clone(), verifier)?;
        Ok(vote)
    }

    /// Authenticate both `resolution` (signed by `dealer_id`) and `vote` (signed by `voter_id`),
    /// and tally the peer's [`IcMacResolutionVote`] (C-06, C-08, C-12).
    pub fn register_ic_mac_resolution_vote(
        &mut self,
        resolution: &IcMacResolution,
        vote: IcMacResolutionVote,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<(), BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.require_epoch(resolution.epoch)?;
        self.require_epoch(vote.epoch)?;
        self.config.check_validator(resolution.dealer_id)?;
        self.config.check_validator(resolution.holder_id)?;
        self.config.check_validator(resolution.accuser_id)?;
        self.config.check_validator(vote.voter_id)?;

        // C-06: Strictly authenticate `resolution.sig` from `dealer_id` BEFORE touching state!
        // Prevents Byzantine holders from fabricating `IcMacResolution`s with bogus `vk`!
        if resolution.sig.validator_id != resolution.dealer_id as u64
            || !verifier.verify_validator_vote_non_repudiable(
                resolution.dealer_id as u64,
                &resolution.sign_bytes(),
                &resolution.sig,
            )
        {
            return Err(BeaconError::MacVerificationFailed {
                dealer: resolution.dealer_id,
                recipient: vote.voter_id,
            });
        }

        if vote.dealer_id != resolution.dealer_id
            || vote.holder_id != resolution.holder_id
            || vote.accuser_id != resolution.accuser_id
        {
            return Err(BeaconError::InconsistentShares {
                dealer: resolution.dealer_id,
                reason: "IC-MAC resolution vote target mismatch".to_string(),
            });
        }
        // C-12: Strictly authenticate vote.sig BEFORE touching voters_seen!
        if vote.sig.validator_id != vote.voter_id as u64 {
            return Err(BeaconError::MacVerificationFailed {
                dealer: resolution.dealer_id,
                recipient: vote.voter_id,
            });
        }
        let msg = vote.sign_bytes(&resolution.verifier_key);
        if !verifier.verify_validator_vote_non_repudiable(vote.voter_id as u64, &msg, &vote.sig) {
            return Err(BeaconError::MacVerificationFailed {
                dealer: resolution.dealer_id,
                recipient: vote.voter_id,
            });
        }
        let vk = &resolution.verifier_key;
        if vk.r == 0 || vk.r >= PRIME_P || vk.a1 >= PRIME_P || vk.a2 >= PRIME_P {
            return Ok(());
        }
        let key = (resolution.dealer_id, resolution.holder_id, resolution.accuser_id);
        let vk_tuple = (vk.r, vk.a1, vk.a2);
        // C-06: Track distinct dealer-signed `vk`s (cap at 2; >= 2 proves dealer equivocation!).
        let signed_vks = self.ic_mac_signed_by_dealer.entry(key).or_default();
        if signed_vks.len() < 2 {
            signed_vks.insert(vk_tuple);
        }

        if !vote.valid {
            return Ok(());
        }
        if vote.voter_id != resolution.holder_id && vote.voter_id != resolution.accuser_id {
            return Ok(());
        }
        let voters_seen = self.ic_mac_resolution_voters.entry(key).or_default();
        if !voters_seen.insert(vote.voter_id) {
            return Ok(());
        }
        let entry = self
            .ic_mac_resolutions
            .entry(key)
            .or_default()
            .entry(vk_tuple)
            .or_insert((false, false));
        if vote.voter_id == resolution.holder_id {
            entry.0 = true;
        }
        if vote.voter_id == resolution.accuser_id {
            entry.1 = true;
        }
        Ok(())
    }

    /// Generate a public, dealer-signed `DealerResolution` answering a complaint from `target_id`
    /// against this validator's own dealing (H-01).
    pub fn generate_complaint_resolution(
        &self,
        target_id: u32,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Result<DealerResolution, BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.config.check_validator(target_id)?;
        let contrib = self
            .local_contribution
            .as_ref()
            .ok_or(BeaconError::InsufficientShares {
                dealer: self.validator_id,
                have: 0,
                need: 1,
            })?;
        let reveal_poly = contrib.secret_univariate_poly();
        let reveal_commitment =
            compute_reveal_commitment(self.epoch, self.validator_id, &reveal_poly);
        Ok(DealerResolution {
            epoch: self.epoch,
            dealer_id: self.validator_id,
            target_id,
            row_poly: contrib.row_poly_for_validator(target_id),
            reveal_commitment,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: self.validator_id as u64,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        }
        .signed_with(signer))
    }

    /// Verify a dealer's signed public `DealerResolution` against our own committed row polynomial
    /// (`eval_poly(&resolution.row_poly, x_me) == g_me(x_target)`) and emit a signed
    /// `ResolutionVote` (C-12, H-01).
    pub fn verify_complaint_resolution(
        &mut self,
        resolution: &DealerResolution,
        signer: &crate::safety_finality::HashOtsValidatorKey,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<ResolutionVote, BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.require_epoch(resolution.epoch)?;
        self.config.check_validator(resolution.dealer_id)?;
        self.config.check_validator(resolution.target_id)?;

        // H-01: Strictly authenticate the dealer's non-repudiable signature on `resolution` FIRST!
        if resolution.sig.validator_id != resolution.dealer_id as u64
            || !verifier.verify_validator_vote_non_repudiable(
                resolution.dealer_id as u64,
                &resolution.sign_bytes(),
                &resolution.sig,
            )
        {
            return Err(BeaconError::MacVerificationFailed {
                dealer: resolution.dealer_id,
                recipient: self.validator_id,
            });
        }

        let valid = if resolution.row_poly.len() != self.config.threshold
            || resolution.row_poly.iter().any(|&c| c >= PRIME_P)
        {
            false
        } else if let Some(record) = self.received_shares.get(&resolution.dealer_id) {
            let lhs = eval_poly(&resolution.row_poly, validator_eval_x(self.validator_id));
            let rhs = record.eval_at_peer(resolution.target_id);
            lhs == rhs
        } else {
            false
        };

        let mut vote = ResolutionVote {
            epoch: self.epoch,
            dealer_id: resolution.dealer_id,
            target_id: resolution.target_id,
            voter_id: self.validator_id,
            valid,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: self.validator_id as u64,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        let msg = vote.sign_bytes(&resolution.row_poly);
        vote.sig = signer.sign_message(&msg);
        self.register_resolution_vote(resolution, vote.clone(), verifier)?;
        Ok(vote)
    }

    /// Authenticate both `resolution` (signed by `dealer_id`, H-01) and `vote` (signed by
    /// `voter_id`, C-12), and tally the peer's `ResolutionVote`.
    pub fn register_resolution_vote(
        &mut self,
        resolution: &DealerResolution,
        vote: ResolutionVote,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<(), BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;
        self.require_epoch(resolution.epoch)?;
        self.require_epoch(vote.epoch)?;
        self.config.check_validator(resolution.dealer_id)?;
        self.config.check_validator(resolution.target_id)?;
        self.config.check_validator(vote.voter_id)?;

        // H-01: Strictly authenticate `resolution.sig` from `dealer_id` BEFORE touching
        // `resolution_voters` so a Byzantine validator can NEVER burn honest voters' slots with
        // unsigned counterfeit polynomials!
        if resolution.sig.validator_id != resolution.dealer_id as u64
            || !verifier.verify_validator_vote_non_repudiable(
                resolution.dealer_id as u64,
                &resolution.sign_bytes(),
                &resolution.sig,
            )
        {
            return Err(BeaconError::MacVerificationFailed {
                dealer: resolution.dealer_id,
                recipient: vote.voter_id,
            });
        }

        if vote.dealer_id != resolution.dealer_id || vote.target_id != resolution.target_id {
            return Err(BeaconError::InconsistentShares {
                dealer: resolution.dealer_id,
                reason: "resolution vote target mismatch".to_string(),
            });
        }
        // C-12: Strictly authenticate vote.sig BEFORE touching voters_seen!
        if vote.sig.validator_id != vote.voter_id as u64 {
            return Err(BeaconError::MacVerificationFailed {
                dealer: resolution.dealer_id,
                recipient: vote.voter_id,
            });
        }
        let msg = vote.sign_bytes(&resolution.row_poly);
        if !verifier.verify_validator_vote_non_repudiable(vote.voter_id as u64, &msg, &vote.sig) {
            return Err(BeaconError::MacVerificationFailed {
                dealer: resolution.dealer_id,
                recipient: vote.voter_id,
            });
        }
        if resolution.row_poly.len() != self.config.threshold
            || resolution.row_poly.iter().any(|&c| c >= PRIME_P)
        {
            return Ok(());
        }

        // H-01 / R16 HIGH-14: Track distinct dealer-signed `row_poly`s and `reveal_commitment`s
        // (cap at 2; >= 2 proves dealer equivocation!).
        let key = (resolution.dealer_id, resolution.target_id);
        let signed_rows = self
            .dealer_resolution_signed_by_dealer
            .entry(key)
            .or_default();
        if signed_rows.len() < 2 {
            signed_rows.insert(resolution.row_poly.clone());
        }
        let signed_commits = self
            .dealer_resolution_reveal_commits
            .entry(resolution.dealer_id)
            .or_default();
        if signed_commits.len() < 2 {
            signed_commits.insert(resolution.reveal_commitment);
        }

        if vote.valid {
            let voters_seen = self.resolution_voters.entry(key).or_default();
            if voters_seen.insert(vote.voter_id) {
                self.resolution_votes
                    .entry(key)
                    .or_default()
                    .entry(resolution.row_poly.clone())
                    .or_default()
                    .insert(vote.voter_id);
            }
        }
        Ok(())
    }

    /// Lock the Commit phase, deterministically computing the qualified dealer set `C`
    /// and disqualifying any malicious dealers BEFORE any secret is revealed (C-10, C-11, C-12).
    ///
    /// A dealer `d` is qualified iff:
    /// 1. At most `max_faults` (`f`) direct envelope/payload complaints (`InvalidEnvelopeMac` /
    ///    `CorruptedPayload`) were filed against `d` AND every direct complaint has a `>= quorum`
    ///    authenticated `DealerResolution`, AND
    /// 2. Every `PairwiseMismatch` dispute against `d` is resolved via zero-leakage
    ///    `PairwiseDisputeResolution` (with optional row-escalation strictly on a disagreeing party)
    ///    WITHOUT counting raw pre-resolution pairwise complaints against `max_faults` (C-10, C-11), AND
    /// 3. Every blinded `InvalidIcMac` dispute against `d` is resolved via `IcMacResolution`
    ///    WITHOUT counting raw pre-resolution IC-MAC complaints against `max_faults` (C-11), AND
    /// 4. This validator holds either a decrypted share from `d` or an approved public resolution.
    pub fn lock_commit_phase(&mut self) -> Result<Vec<u32>, BeaconError> {
        self.require_phase(BeaconPhase::Commit)?;

        let mut qualified = BTreeSet::new();
        let mut disqualified = BTreeSet::new();
        let quorum = self.config.quorum();
        // R15 MED-06: Stage all per-dealer row and IC-VK mutations locally until EVERY fallible
        // check across all dealers succeeds, keeping `self` 100% atomic on error.
        let mut commit_staged_rows: Vec<(u32, BTreeMap<u32, Vec<u128>>)> = Vec::new();
        let mut commit_reveal_commits: Vec<(u32, [u8; 32])> = Vec::new();
        let mut commit_ic_vk_updates: Vec<(u32, Vec<(u32, IcVerifierKey)>)> = Vec::new();

        for dealer_id in 0..self.config.num_validators as u32 {
            // C-11: Count ONLY direct envelope/payload complaints (`InvalidEnvelopeMac` /
            // `CorruptedPayload`) against `max_faults` prior to resolution! PairwiseMismatch and
            // InvalidIcMac disputes are evaluated AFTER resolution so 1 Byzantine peer sending
            // garbage to f + 1 honest verifiers can NEVER disqualify honest dealers or halt the beacon!
            let direct_targets: Vec<u32> = self
                .complaints_by_dealer
                .get(&dealer_id)
                .map(|s| {
                    s.iter()
                        .copied()
                        .filter(|&accuser_id| {
                            !self
                                .withdrawn_direct_complaints
                                .contains(&(dealer_id, accuser_id))
                        })
                        .collect()
                })
                .unwrap_or_default();
            let mut dealer_ok = direct_targets.len() <= self.config.max_faults;

            // R15 CRIT-08: Deterministically disqualify any validator proven to have equivocated on
            // pairwise dispute resolution votes (signed both `valid = true` and `valid = false`).
            if self.equivocating_voters.contains(&dealer_id) {
                dealer_ok = false;
            }

            // H-01 / C-01 / R16 HIGH-14: Disqualify immediately if `dealer_id` equivocated by
            // signing >= 2 distinct `DealerResolution` row polynomials, >= 2 distinct
            // `reveal_commitment`s, OR >= 2 distinct `PairwiseDisputeResolution` cross-points.
            if dealer_ok
                && (self
                    .dealer_resolution_signed_by_dealer
                    .iter()
                    .any(|(&(d, _), rows)| d == dealer_id && rows.len() > 1)
                    || self
                        .dealer_resolution_reveal_commits
                        .get(&dealer_id)
                        .is_some_and(|cs| cs.len() > 1)
                    || self
                        .pairwise_signed_by_dealer
                        .iter()
                        .any(|(&(d, _, _), cps)| d == dealer_id && cps.len() > 1))
            {
                dealer_ok = false;
            }

            // Stage adopted rows locally so we can enforce C-01 caps and mutual bivariate symmetry
            // before committing them to `self.public_resolved_rows` / `self.received_shares`.
            let mut staged_rows: BTreeMap<u32, Vec<u128>> = BTreeMap::new();
            let mut pending_ic_vk_updates: Vec<(u32, IcVerifierKey)> = Vec::new();

            let adopt_approved_row =
                |this: &Self, staged: &mut BTreeMap<u32, Vec<u128>>, d_id: u32, t_id: u32| -> bool {
                    if staged.contains_key(&t_id) {
                        return true;
                    }
                    let approved_row = this
                        .resolution_votes
                        .get(&(d_id, t_id))
                        .and_then(|candidates| {
                            candidates
                                .iter()
                                .find(|(_, voters)| voters.len() >= quorum)
                                .map(|(row_poly, _)| row_poly.clone())
                        });
                    match approved_row {
                        Some(row_poly) => {
                            staged.insert(t_id, row_poly);
                            true
                        }
                        None => false,
                    }
                };

            if dealer_ok {
                for target_id in direct_targets {
                    if !adopt_approved_row(self, &mut staged_rows, dealer_id, target_id) {
                        dealer_ok = false;
                        break;
                    }
                }
            }

            // C-01, C-10, C-11 & CRIT-07: Verify every `PairwiseMismatch` dispute against `dealer_id`.
            if dealer_ok {
                let pw_disputes: Vec<(u32, u32)> = self
                    .pairwise_disputes
                    .iter()
                    .filter(|&&(d, _, _)| d == dealer_id)
                    .map(|&(_, a, p)| (a, p))
                    .collect();
                for (accuser_id, peer_id) in pw_disputes {
                    let canonical_pair_key = (
                        dealer_id,
                        accuser_id.min(peer_id),
                        accuser_id.max(peer_id),
                    );
                    let dealer_equivocated = self
                        .pairwise_signed_by_dealer
                        .get(&canonical_pair_key)
                        .is_some_and(|s| s.len() > 1);
                    if dealer_equivocated {
                        dealer_ok = false;
                        break;
                    }
                    let project_vote = |(saw_true, saw_false): (bool, bool)| -> Option<bool> {
                        if saw_true {
                            Some(true)
                        } else if saw_false {
                            Some(false)
                        } else {
                            None
                        }
                    };
                    let cands: Vec<(Option<bool>, Option<bool>)> = self
                        .pairwise_resolutions
                        .get(&(dealer_id, accuser_id, peer_id))
                        .map(|m| {
                            m.values()
                                .map(|&(acc_lat, peer_lat)| {
                                    (project_vote(acc_lat), project_vote(peer_lat))
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                    let acc_pos_count = cands.iter().filter(|&&(a, _)| a == Some(true)).count();
                    let peer_pos_count = cands.iter().filter(|&&(_, p)| p == Some(true)).count();
                    let has_joint_match = cands
                        .iter()
                        .any(|&(a, p)| a == Some(true) && p == Some(true));
                    let equivocated_cross_point =
                        !has_joint_match && acc_pos_count > 0 && peer_pos_count > 0;

                    let mut resolved = false;
                    if !equivocated_cross_point && has_joint_match {
                        resolved = true;
                    }
                    if !resolved && !equivocated_cross_point {
                        for (acc_v, peer_v) in &cands {
                            match (*acc_v, *peer_v) {
                                (Some(true), Some(false)) | (Some(true), None) => {
                                    if adopt_approved_row(
                                        self,
                                        &mut staged_rows,
                                        dealer_id,
                                        peer_id,
                                    ) {
                                        resolved = true;
                                        break;
                                    }
                                }
                                (Some(false), Some(true)) | (None, Some(true)) => {
                                    if adopt_approved_row(
                                        self,
                                        &mut staged_rows,
                                        dealer_id,
                                        accuser_id,
                                    ) {
                                        resolved = true;
                                        break;
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    if !resolved
                        && !equivocated_cross_point
                        && adopt_approved_row(self, &mut staged_rows, dealer_id, accuser_id)
                        && adopt_approved_row(self, &mut staged_rows, dealer_id, peer_id)
                    {
                        resolved = true;
                    }
                    if !resolved {
                        dealer_ok = false;
                        break;
                    }
                }
            }

            // C-02, C-06, C-08, C-11 & CRIT-08: Verify every blinded `InvalidIcMac` dispute against
            // `dealer_id` strictly deterministically from the public transcript (ZERO node-identity
            // dependence on `self.validator_id == accuser_id`!).
            if dealer_ok {
                let disputes: Vec<(u32, u32)> = self
                    .ic_mac_disputes
                    .keys()
                    .filter(|&&(d, _, _)| d == dealer_id)
                    .map(|&(_, h, a)| (h, a))
                    .collect();
                for (holder_id, accuser_id) in disputes {
                    let dealer_equivocated = self
                        .ic_mac_signed_by_dealer
                        .get(&(dealer_id, holder_id, accuser_id))
                        .is_some_and(|s| s.len() > 1);
                    if dealer_equivocated {
                        dealer_ok = false;
                        break;
                    }
                    let confirmed = self
                        .ic_mac_resolutions
                        .get(&(dealer_id, holder_id, accuser_id))
                        .and_then(|cands| {
                            cands
                                .iter()
                                .find(|(_, (holder_ok, _))| *holder_ok)
                                .map(|(&(r, a1, a2), &(_, accuser_ok))| {
                                    (IcVerifierKey { r, a1, a2 }, accuser_ok)
                                })
                        });
                    if let Some((vk, accuser_ok)) = confirmed {
                        // C-02: Qualification is 100% identical across all honest validators when
                        // `holder_ok == true` on the unique non-equivocated dealer-signed `vk`.
                        // If we are `accuser_id` and our local envelope carried a mismatched key,
                        // adopt the holder-verified dealer-signed `vk` for Phase 2 recovery.
                        if self.validator_id == accuser_id && !accuser_ok {
                            pending_ic_vk_updates.push((holder_id, vk));
                        }
                    } else if !adopt_approved_row(self, &mut staged_rows, dealer_id, holder_id) {
                        dealer_ok = false;
                        break;
                    }
                }
            }

            // C-01: Cap total distinct adopted rows per dealer at `max_faults` AND verify mutual
            // bivariate symmetry across all adopted rows and all dealer-signed cross-points!
            if dealer_ok && staged_rows.len() > self.config.max_faults {
                dealer_ok = false;
            }
            if dealer_ok && !staged_rows.is_empty() {
                let adopted_vec: Vec<(u32, &Vec<u128>)> =
                    staged_rows.iter().map(|(&t, r)| (t, r)).collect();
                'sym_check: for i in 0..adopted_vec.len() {
                    let (ti, ri) = adopted_vec[i];
                    for &(tj, rj) in adopted_vec.iter().skip(i + 1) {
                        if eval_poly(ri, validator_eval_x(tj)) != eval_poly(rj, validator_eval_x(ti))
                        {
                            dealer_ok = false;
                            break 'sym_check;
                        }
                    }
                    for (&(d, lo, hi), cps) in &self.pairwise_signed_by_dealer {
                        if d != dealer_id {
                            continue;
                        }
                        for &cp in cps {
                            if ti == lo && eval_poly(ri, validator_eval_x(hi)) != cp {
                                dealer_ok = false;
                                break 'sym_check;
                            }
                            if ti == hi && eval_poly(ri, validator_eval_x(lo)) != cp {
                                dealer_ok = false;
                                break 'sym_check;
                            }
                        }
                    }
                }
            }

            // C-05: Never allow a purely local missing share (`has_local_share == false`) to
            // silently flip a broadcast-qualified dealer to `disqualified` and split
            // `qualified_dealers` across honest validators! If the broadcast transcript did not
            // disqualify `dealer_id`, yet this validator lacks a share for `dealer_id`, fail
            // closed so the caller must emit `complain_missing_envelopes` and resolve via
            // broadcast before locking Commit.
            if dealer_ok {
                let has_local_share = self.received_shares.contains_key(&dealer_id)
                    || staged_rows.contains_key(&self.validator_id)
                    || self
                        .public_resolved_shares
                        .contains_key(&(dealer_id, self.validator_id));
                if !has_local_share {
                    return Err(BeaconError::InsufficientShares {
                        dealer: dealer_id,
                        have: 0,
                        need: 1,
                    });
                }
            }

            if dealer_ok {
                if !staged_rows.is_empty() {
                    if let Some(commits) = self.dealer_resolution_reveal_commits.get(&dealer_id)
                        && commits.len() == 1
                        && let Some(&c) = commits.iter().next()
                    {
                        commit_reveal_commits.push((dealer_id, c));
                    }
                    commit_staged_rows.push((dealer_id, staged_rows));
                }
                if !pending_ic_vk_updates.is_empty() {
                    commit_ic_vk_updates.push((dealer_id, pending_ic_vk_updates));
                }
                qualified.insert(dealer_id);
            } else {
                disqualified.insert(dealer_id);
            }
        }

        // Need at least `max_faults + 1` qualified dealers so at least 1 honest validator
        // is guaranteed to contribute uniform entropy to `Gamma_e`.
        let min_qualified = self.config.max_faults + 1;
        if qualified.len() < min_qualified {
            return Err(BeaconError::InsufficientQualifiedDealers {
                have: qualified.len(),
                need: min_qualified,
            });
        }

        // R15 MED-06: All fallible checks have succeeded; now commit staged mutations atomically.
        for (dealer_id, staged_rows) in commit_staged_rows {
            for (t_id, row_poly) in staged_rows {
                self.public_resolved_shares.insert((dealer_id, t_id), row_poly[0]);
                self.public_resolved_rows
                    .insert((dealer_id, t_id), row_poly.clone());
                if t_id == self.validator_id
                    && let Some(rec) = self.received_shares.get_mut(&dealer_id)
                {
                    rec.row_poly = row_poly;
                }
            }
        }
        for (dealer_id, rev_commit) in commit_reveal_commits {
            self.public_resolved_reveal_commits
                .insert(dealer_id, rev_commit);
        }
        for (dealer_id, pending_ic_vk_updates) in commit_ic_vk_updates {
            if let Some(rec) = self.received_shares.get_mut(&dealer_id) {
                for (holder_id, vk) in pending_ic_vk_updates {
                    if let Some(slot) = rec.ic_verifier_keys.get_mut(holder_id as usize) {
                        *slot = vk;
                    }
                }
            }
        }

        // Purge any share material for disqualified dealers and Commit-only retransmission cache.
        for &bad_dealer in &disqualified {
            self.received_shares.remove(&bad_dealer);
        }
        for mut buf in self.local_dealer_encoded_records.values_mut().map(std::mem::take) {
            zeroize_slice(&mut buf);
        }
        self.local_dealer_encoded_records.clear();

        self.qualified_dealers = qualified;
        self.disqualified_dealers = disqualified;
        self.phase = BeaconPhase::Reveal;
        Ok(self.qualified_dealers.iter().copied().collect())
    }

    // ------------------------------------------------------------------------
    // Phase 2: Reveal & Unabortable Lagrange Recovery
    // ------------------------------------------------------------------------

    /// Generate this validator's Phase-2 `SecretReveal` (its univariate polynomial `f_i(x)`),
    /// authenticated to every verifier via pairwise channel tags (C-05).
    pub fn generate_reveal(&self) -> Result<SecretReveal, BeaconError> {
        self.require_phase(BeaconPhase::Reveal)?;
        if !self.qualified_dealers.contains(&self.validator_id) {
            return Err(BeaconError::DealerDisqualified {
                dealer: self.validator_id,
            });
        }
        let contrib = self
            .local_contribution
            .as_ref()
            .ok_or(BeaconError::InvalidReveal {
                dealer: self.validator_id,
                reason: "local contribution not initialized".to_string(),
            })?;
        let univariate_poly = contrib.secret_univariate_poly();
        let n = self.config.num_validators;
        let mut peer_auth_tags = Vec::with_capacity(n);
        for v in 0..n as u32 {
            let tag = match self.outbound_pairwise_auth.get(&v) {
                Some(&(cw_r, cw_mask)) => compute_secret_reveal_auth_tag(
                    cw_r,
                    cw_mask,
                    self.epoch,
                    self.validator_id,
                    v,
                    &univariate_poly,
                ),
                None => [0u8; 16],
            };
            peer_auth_tags.push(tag);
        }
        Ok(SecretReveal {
            epoch: self.epoch,
            dealer_id: self.validator_id,
            univariate_poly,
            peer_auth_tags,
            sig: None,
        })
    }

    /// Generate this validator's Phase-2 `SecretReveal` signed non-repudiably with `signer` (C-05).
    pub fn generate_reveal_signed(
        &self,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Result<SecretReveal, BeaconError> {
        Ok(self.generate_reveal()?.signed_with(signer))
    }

    /// Collect all locally verified `(holder_id, eval_x, share_y)` points for `dealer_id`
    /// from own committed share, publicly resolved shares, and IC-MAC-verified recovery shares.
    fn collect_verified_dealer_points(&self, dealer_id: u32) -> Vec<(u32, u128, u128)> {
        let mut by_holder: BTreeMap<u32, u128> = BTreeMap::new();
        if let Some(share_map) = self.verified_recovery_shares.get(&dealer_id) {
            for (&holder_id, &y) in share_map {
                by_holder.insert(holder_id, y);
            }
        }
        for (&(d, target), &pub_y) in &self.public_resolved_shares {
            if d == dealer_id {
                by_holder.insert(target, pub_y);
            }
        }
        if let Some(rec) = self.received_shares.get(&dealer_id) {
            by_holder.entry(self.validator_id).or_insert_with(|| rec.share_value());
        } else if let Some(&pub_y) = self
            .public_resolved_shares
            .get(&(dealer_id, self.validator_id))
        {
            by_holder.entry(self.validator_id).or_insert(pub_y);
        }
        by_holder
            .into_iter()
            .map(|(h, y)| (h, validator_eval_x(h), y))
            .collect()
    }

    /// Verify and accept a qualified dealer's direct `SecretReveal` with cryptographic
    /// dealer authentication (C-05, C-07).
    ///
    /// Authenticates `reveal` against `inbound_pairwise_auth[dealer_id]` (when a Commit envelope
    /// was received), rejects conflicting overwrites of already-verified reveals, and performs
    /// full-committee degree-`(t - 1)` polynomial consistency verification.
    pub fn receive_reveal(&mut self, reveal: &SecretReveal) -> Result<bool, BeaconError> {
        self.receive_reveal_inner(reveal, None)
    }

    /// Verify and accept a qualified dealer's direct `SecretReveal` requiring BOTH non-repudiable
    /// `ValidatorVoteSig` from `dealer_id` via `verifier` AND committee degree checks (C-05).
    pub fn receive_reveal_verified(
        &mut self,
        reveal: &SecretReveal,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<bool, BeaconError> {
        self.receive_reveal_inner(reveal, Some(verifier))
    }

    fn receive_reveal_inner(
        &mut self,
        reveal: &SecretReveal,
        verifier: Option<&dyn crate::safety_finality::ConsensusAuthVerifier>,
    ) -> Result<bool, BeaconError> {
        self.require_phase(BeaconPhase::Reveal)?;
        self.require_epoch(reveal.epoch)?;
        self.config.check_validator(reveal.dealer_id)?;

        if !self.qualified_dealers.contains(&reveal.dealer_id) {
            return Err(BeaconError::DealerDisqualified {
                dealer: reveal.dealer_id,
            });
        }
        if reveal.univariate_poly.len() != self.config.threshold
            || reveal.univariate_poly.iter().any(|&c| c >= PRIME_P)
        {
            return Ok(false);
        }

        // C-05 / H-07: Cryptographically authenticate `dealer_id` authorship of `SecretReveal`!
        let mut sig_verified = false;
        if let Some(v) = verifier {
            let Some(ref sig) = reveal.sig else {
                return Err(BeaconError::MacVerificationFailed {
                    dealer: reveal.dealer_id,
                    recipient: self.validator_id,
                });
            };
            if sig.validator_id != reveal.dealer_id as u64
                || !v.verify_validator_vote_non_repudiable(
                    reveal.dealer_id as u64,
                    &reveal.sign_bytes(),
                    sig,
                )
            {
                return Err(BeaconError::MacVerificationFailed {
                    dealer: reveal.dealer_id,
                    recipient: self.validator_id,
                });
            }
            sig_verified = true;
        }
        // HIGH-20: When a non-repudiable WOTS+ `ValidatorVoteSig` has already verified
        // (`sig_verified == true`), treat it as sufficient without failing on legacy pairwise
        // channel tags (which can legitimately differ after Commit-envelope retransmissions).
        if !sig_verified {
            if let Some(&(cw_r, cw_mask)) = self.inbound_pairwise_auth.get(&reveal.dealer_id) {
                if reveal.peer_auth_tags.len() != self.config.num_validators {
                    return Ok(false);
                }
                let expected_tag = compute_secret_reveal_auth_tag(
                    cw_r,
                    cw_mask,
                    reveal.epoch,
                    reveal.dealer_id,
                    self.validator_id,
                    &reveal.univariate_poly,
                );
                if !ct_eq_16(
                    &reveal.peer_auth_tags[self.validator_id as usize],
                    &expected_tag,
                ) {
                    return Ok(false);
                }
            } else if self
                .public_resolved_rows
                .contains_key(&(reveal.dealer_id, self.validator_id))
                && let Some(&expected_commit) =
                    self.public_resolved_reveal_commits.get(&reveal.dealer_id)
            {
                // R16 HIGH-14: Authenticate `SecretReveal` against the dealer's WOTS+-signed
                // Commit-phase `DealerResolution.reveal_commitment` when `inbound_pairwise_auth`
                // is absent. Rejects forged reveals with `MacVerificationFailed` (preserving H-07)
                // while preventing permanent per-validator `finalize_epoch` halts on `receive_reveal`!
                let actual_commit = compute_reveal_commitment(
                    reveal.epoch,
                    reveal.dealer_id,
                    &reveal.univariate_poly,
                );
                if !vernam_mem::ct_eq_bytes_barrier(&actual_commit, &expected_commit) {
                    return Err(BeaconError::MacVerificationFailed {
                        dealer: reveal.dealer_id,
                        recipient: self.validator_id,
                    });
                }
            } else {
                // H-07: Fail closed when neither a verified non-repudiable `ValidatorVoteSig`,
                // an established `inbound_pairwise_auth` channel, nor a signed `DealerResolution`
                // reveal commitment exists. Prevents unauthenticated `pending_reveals` squatting!
                return Err(BeaconError::MacVerificationFailed {
                    dealer: reveal.dealer_id,
                    recipient: self.validator_id,
                });
            }
        }

        // C-05: Forbid overwriting an already-verified reveal with a conflicting secret!
        if let Some(&existing_s) = self.verified_reveals.get(&reveal.dealer_id) {
            return Ok(existing_s == reveal.univariate_poly[0]);
        }

        let expected_my_share = if let Some(rec) = self.received_shares.get(&reveal.dealer_id) {
            rec.share_value()
        } else if let Some(&pub_share) = self
            .public_resolved_shares
            .get(&(reveal.dealer_id, self.validator_id))
        {
            pub_share
        } else {
            return Ok(false);
        };

        let eval_at_me = eval_poly(&reveal.univariate_poly, validator_eval_x(self.validator_id));
        if eval_at_me != expected_my_share {
            return Ok(false);
        }

        // H-07: Immediately promote this authenticated reveal if enough verified share points
        // already exist so an unpromoted earlier entry can NEVER block a valid reveal!
        if self.try_promote_reveal_poly(reveal.dealer_id, &reveal.univariate_poly)? {
            return Ok(true);
        }

        // H-08 / H-07: Buffer authenticated `SecretReveal` candidates matching `expected_my_share`
        // (capped at 2 distinct candidates per dealer) so out-of-order arrival before
        // `RecoveryShare`s never drops an honest dealer's reveal and an unpromoted candidate
        // cannot squat and block a subsequent valid authenticated reveal.
        let candidates = self.pending_reveals.entry(reveal.dealer_id).or_default();
        if !candidates.iter().any(|p| p == &reveal.univariate_poly) && candidates.len() < 2 {
            candidates.push(reveal.univariate_poly.clone());
        }

        self.try_promote_pending_reveal(reveal.dealer_id)
    }

    fn try_promote_reveal_poly(
        &mut self,
        dealer_id: u32,
        poly: &[u128],
    ) -> Result<bool, BeaconError> {
        if self.verified_reveals.contains_key(&dealer_id) {
            self.pending_reveals.remove(&dealer_id);
            return Ok(true);
        }
        // C-05, C-07 & C-09: Verify `poly` (degree d = f) against collected bivariate + IC-MAC
        // verified share points. Require at least `quorum - 1 = 2f` matching verified non-dealer
        // points (or `quorum = 2f + 1` when `self.validator_id == dealer_id`).
        let holder_points = self.collect_verified_dealer_points(dealer_id);
        let min_required = if self.validator_id == dealer_id {
            self.config.quorum()
        } else {
            self.config
                .quorum()
                .saturating_sub(1)
                .max(self.config.threshold)
        };
        if holder_points.len() < min_required {
            return Ok(false);
        }

        let mut matching_xy = Vec::with_capacity(holder_points.len());
        let mut matching_holders = Vec::with_capacity(holder_points.len());
        for &(holder_id, x_h, y_h) in &holder_points {
            if eval_poly(poly, x_h) == y_h {
                matching_xy.push((x_h, y_h));
                matching_holders.push((holder_id, x_h));
            }
        }
        if matching_xy.len() < min_required {
            return Ok(false);
        }
        if matching_xy.len() >= self.config.threshold
            && !verify_degree_consistency(&matching_xy, self.config.threshold)?
        {
            return Ok(false);
        }
        // R16 MED-02: When verifying without local IC-MAC keys (publicly resolved validator),
        // require mutual bivariate row symmetry across the matching recovery holders before
        // promoting `poly`.
        if self.received_shares.get(&dealer_id).is_none() {
            for i in 0..matching_holders.len() {
                let (hi, xi) = matching_holders[i];
                let Some(ri) = self.verified_row_poly_for(dealer_id, hi) else {
                    continue;
                };
                for &(hj, xj) in &matching_holders[i + 1..] {
                    if let Some(rj) = self.verified_row_poly_for(dealer_id, hj)
                        && eval_poly(ri, xj) != eval_poly(rj, xi)
                    {
                        return Ok(false);
                    }
                }
            }
        }

        let secret = poly[0];
        self.verified_reveals.insert(dealer_id, secret);
        self.verified_reveal_polys.insert(dealer_id, poly.to_vec());
        self.pending_reveals.remove(&dealer_id);
        // R16 MED-02: On a publicly resolved validator lacking private IC-MAC verifier keys for
        // `dealer_id`, retroactively purge any previously buffered forged `RecoveryShare`s whose
        // `share_y` contradicts the dealer-authenticated `SecretReveal` polynomial `poly`!
        if self.received_shares.get(&dealer_id).is_none() {
            let mut bad_holders = Vec::new();
            if let Some(smap) = self.verified_recovery_shares.get(&dealer_id) {
                for (&h_id, &y_h) in smap {
                    if eval_poly(poly, validator_eval_x(h_id)) != y_h {
                        bad_holders.push(h_id);
                    }
                }
            }
            if !bad_holders.is_empty() {
                if let Some(smap) = self.verified_recovery_shares.get_mut(&dealer_id) {
                    for &h_id in &bad_holders {
                        smap.remove(&h_id);
                    }
                }
                if let Some(rmap) = self.verified_recovery_rows.get_mut(&dealer_id) {
                    for &h_id in &bad_holders {
                        rmap.remove(&h_id);
                    }
                }
            }
        }
        Ok(true)
    }

    /// Promote any buffered authenticated `SecretReveal` candidate for `dealer_id` into
    /// `verified_reveals` once `>= min_required` verified share points agree on its degree-`(t - 1)`
    /// polynomial (H-08, H-07).
    fn try_promote_pending_reveal(&mut self, dealer_id: u32) -> Result<bool, BeaconError> {
        if self.verified_reveals.contains_key(&dealer_id) {
            self.pending_reveals.remove(&dealer_id);
            return Ok(true);
        }
        let Some(candidates) = self.pending_reveals.get(&dealer_id).cloned() else {
            return Ok(false);
        };
        for poly in &candidates {
            if self.try_promote_reveal_poly(dealer_id, poly)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// List qualified dealers who have not yet produced a valid direct reveal
    /// (e.g., Byzantine last-revealer aborts) and therefore require Lagrange recovery.
    pub fn missing_reveals(&self) -> Vec<u32> {
        self.qualified_dealers
            .iter()
            .copied()
            .filter(|d| !self.verified_reveals.contains_key(d))
            .collect()
    }

    /// Broadcast this validator's holder-authenticated, IC-MAC + bivariate-bound `RecoveryShare`
    /// to forcibly reconstruct an aborted (or lying) qualified dealer's secret (C-05, C-09).
    pub fn generate_recovery_share(&self, dealer_id: u32) -> Result<RecoveryShare, BeaconError> {
        self.require_phase(BeaconPhase::Reveal)?;
        self.config.check_validator(dealer_id)?;
        if !self.qualified_dealers.contains(&dealer_id) {
            return Err(BeaconError::DealerDisqualified { dealer: dealer_id });
        }

        let (share_y, row_poly, ic_tags) = if let Some(record) = self.received_shares.get(&dealer_id)
        {
            let ic_tags: Vec<u128> = record
                .ic_holder_tags
                .iter()
                .map(IcHolderTag::share_tag)
                .collect();
            (record.share_value(), record.row_poly.clone(), ic_tags)
        } else if let Some(pub_row) = self
            .public_resolved_rows
            .get(&(dealer_id, self.validator_id))
        {
            (pub_row[0], pub_row.clone(), Vec::new())
        } else {
            return Err(BeaconError::InsufficientShares {
                dealer: dealer_id,
                have: 0,
                need: 1,
            });
        };

        let n = self.config.num_validators;
        let mut peer_auth_tags = Vec::with_capacity(n);
        for v in 0..n as u32 {
            let tag = match self.outbound_pairwise_auth.get(&v) {
                Some(&(cw_r, cw_mask)) => compute_recovery_share_auth_tag(
                    cw_r,
                    cw_mask,
                    self.epoch,
                    dealer_id,
                    self.validator_id,
                    v,
                    share_y,
                    &row_poly,
                    &ic_tags,
                ),
                None => [0u8; 16],
            };
            peer_auth_tags.push(tag);
        }

        Ok(RecoveryShare {
            epoch: self.epoch,
            dealer_id,
            holder_id: self.validator_id,
            share_y,
            row_poly,
            ic_tags,
            peer_auth_tags,
            sig: None,
        })
    }

    /// Broadcast this validator's `RecoveryShare` signed non-repudiably with `signer` (C-05).
    pub fn generate_recovery_share_signed(
        &self,
        dealer_id: u32,
        signer: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Result<RecoveryShare, BeaconError> {
        Ok(self.generate_recovery_share(dealer_id)?.signed_with(signer))
    }

    /// Receive and verify a peer's holder-authenticated `RecoveryShare` for a qualified dealer
    /// using holder authentication (`holder_id -> self` independent channel secret), direct
    /// Commit-phase bivariate symmetry (`g_holder(x_me) == g_me(x_holder)`), write-once
    /// non-overwrite enforcement, and Rabin-Ben-Or `IcVerifierKey` (C-05, C-09, H-01).
    pub fn receive_recovery_share(
        &mut self,
        recovery: &RecoveryShare,
    ) -> Result<bool, BeaconError> {
        self.receive_recovery_share_inner(recovery, None)
    }

    /// Receive and verify a peer's `RecoveryShare` requiring non-repudiable `ValidatorVoteSig`
    /// from `holder_id` via `verifier` in addition to bivariate & IC-MAC verification (C-05, H-01).
    pub fn receive_recovery_share_verified(
        &mut self,
        recovery: &RecoveryShare,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<bool, BeaconError> {
        self.receive_recovery_share_inner(recovery, Some(verifier))
    }

    fn receive_recovery_share_inner(
        &mut self,
        recovery: &RecoveryShare,
        verifier: Option<&dyn crate::safety_finality::ConsensusAuthVerifier>,
    ) -> Result<bool, BeaconError> {
        self.require_phase(BeaconPhase::Reveal)?;
        self.require_epoch(recovery.epoch)?;
        self.config.check_validator(recovery.dealer_id)?;
        self.config.check_validator(recovery.holder_id)?;

        if !self.qualified_dealers.contains(&recovery.dealer_id) {
            return Err(BeaconError::DealerDisqualified {
                dealer: recovery.dealer_id,
            });
        }
        if recovery.share_y >= PRIME_P
            || recovery.row_poly.len() != self.config.threshold
            || recovery.row_poly.iter().any(|&c| c >= PRIME_P)
            || recovery.row_poly[0] != recovery.share_y
        {
            return Ok(false);
        }

        // C-05: Cryptographically authenticate `recovery.holder_id` authorship BEFORE accepting!
        // When `verifier` is provided, require a valid non-repudiable `ValidatorVoteSig` from
        // `holder_id`. Always verify the independent `(holder_id -> self)` pairwise channel MAC
        // when `holder_id` established an inbound channel (unknown to `dealer_id` when
        // `holder_id != dealer_id`, defeating Byzantine dealer spoofing of honest holders!).
        let mut sig_verified = false;
        if let Some(v) = verifier {
            let Some(ref sig) = recovery.sig else {
                return Err(BeaconError::MacVerificationFailed {
                    dealer: recovery.dealer_id,
                    recipient: recovery.holder_id,
                });
            };
            if sig.validator_id != recovery.holder_id as u64
                || !v.verify_validator_vote_non_repudiable(
                    recovery.holder_id as u64,
                    &recovery.sign_bytes(),
                    sig,
                )
            {
                return Err(BeaconError::MacVerificationFailed {
                    dealer: recovery.dealer_id,
                    recipient: recovery.holder_id,
                });
            }
            sig_verified = true;
        }
        let is_publicly_resolved_holder = self
            .public_resolved_shares
            .contains_key(&(recovery.dealer_id, recovery.holder_id));
        // HIGH-20: Treat a verified non-repudiable WOTS+ `ValidatorVoteSig` (`sig_verified == true`)
        // as sufficient without failing on legacy pairwise channel tags.
        if !sig_verified {
            if let Some(&(cw_r, cw_mask)) = self.inbound_pairwise_auth.get(&recovery.holder_id) {
                if recovery.peer_auth_tags.len() != self.config.num_validators {
                    return Ok(false);
                }
                let expected_tag = compute_recovery_share_auth_tag(
                    cw_r,
                    cw_mask,
                    recovery.epoch,
                    recovery.dealer_id,
                    recovery.holder_id,
                    self.validator_id,
                    recovery.share_y,
                    &recovery.row_poly,
                    &recovery.ic_tags,
                );
                if !ct_eq_16(
                    &recovery.peer_auth_tags[self.validator_id as usize],
                    &expected_tag,
                ) {
                    return Ok(false);
                }
            } else if !is_publicly_resolved_holder {
                // Neither a verified ValidatorVoteSig, nor a pairwise holder channel, nor a consensus
                // public resolution exists -> reject unauthenticated RecoveryShare fail-closed!
                return Ok(false);
            }
        }

        // C-05: Forbid overwriting an already-verified recovery share with a conflicting value!
        if let Some(existing_y) = self
            .verified_recovery_shares
            .get(&recovery.dealer_id)
            .and_then(|m| m.get(&recovery.holder_id))
            .copied()
        {
            let existing_row = self
                .verified_recovery_rows
                .get(&recovery.dealer_id)
                .and_then(|m| m.get(&recovery.holder_id));
            return Ok(existing_y == recovery.share_y
                && existing_row.is_some_and(|r| r == &recovery.row_poly));
        }

        // C-09: Verify bivariate row symmetry directly against our own Commit-phase share
        // `g_me(y)`: `g_holder(x_me) == g_me(x_holder)`.
        let my_row_eval_at_holder = if let Some(rec) = self.received_shares.get(&recovery.dealer_id)
        {
            Some(rec.eval_at_peer(recovery.holder_id))
        } else {
            self.public_resolved_rows
                .get(&(recovery.dealer_id, self.validator_id))
                .map(|r| eval_poly(r, validator_eval_x(recovery.holder_id)))
        };
        let Some(expected_cross) = my_row_eval_at_holder else {
            return Ok(false);
        };
        if eval_poly(&recovery.row_poly, validator_eval_x(self.validator_id)) != expected_cross {
            return Ok(false);
        }

        // If this holder's share was publicly resolved during Commit, verify against that.
        if let Some(&pub_y) = self
            .public_resolved_shares
            .get(&(recovery.dealer_id, recovery.holder_id))
        {
            if recovery.share_y != pub_y {
                return Ok(false);
            }
            if let Some(pub_row) = self
                .public_resolved_rows
                .get(&(recovery.dealer_id, recovery.holder_id))
                && pub_row != &recovery.row_poly
            {
                return Ok(false);
            }
            // C-09: Never admit dealer-self (`holder_id == dealer_id`) shares into the recovery
            // reconstruction pool; only independent non-dealer peers contribute to reconstruction!
            if recovery.holder_id != recovery.dealer_id {
                self.verified_recovery_shares
                    .entry(recovery.dealer_id)
                    .or_default()
                    .insert(recovery.holder_id, recovery.share_y);
                self.verified_recovery_rows
                    .entry(recovery.dealer_id)
                    .or_default()
                    .insert(recovery.holder_id, recovery.row_poly.clone());
                let _ = self.try_promote_pending_reveal(recovery.dealer_id);
            }
            return Ok(true);
        }

        // H-01: If this validator's own share from `dealer_id` was publicly resolved via
        // `DealerResolution` (so `received_shares.get(&dealer_id)` is `None` while
        // `public_resolved_rows` IS present), we ALREADY verified holder authentication AND
        // bivariate symmetry against our consensus-approved `public_resolved_rows[(dealer_id, me)]`,
        // so accept the RecoveryShare cleanly instead of permanently bricking Phase 2!
        if let Some(record) = self.received_shares.get(&recovery.dealer_id) {
            if recovery.ic_tags.len() != self.config.num_validators {
                return Ok(false);
            }
            let key = &record.ic_verifier_keys[recovery.holder_id as usize];
            let tag_for_me = recovery.ic_tags[self.validator_id as usize];
            if tag_for_me >= PRIME_P || !key.verify_share_tag(recovery.share_y, tag_for_me) {
                return Ok(false);
            }
        } else if self
            .public_resolved_rows
            .contains_key(&(recovery.dealer_id, self.validator_id))
        {
            // R16 MED-02: Without private IC-MAC verifier keys (publicly resolved validator),
            // bind recovery share admission to BOTH all known publicly resolved rows for
            // `dealer_id` AND the dealer-authenticated `verified_reveal_polys[dealer_id]`
            // whenever available (rejecting forged `Delta(x, y)` perturbations immediately!).
            let x_holder = validator_eval_x(recovery.holder_id);
            for (&(d, pub_h), pub_row) in &self.public_resolved_rows {
                if d != recovery.dealer_id {
                    continue;
                }
                if eval_poly(&recovery.row_poly, validator_eval_x(pub_h))
                    != eval_poly(pub_row, x_holder)
                {
                    return Ok(false);
                }
            }
            if let Some(f_dealer) = self.verified_reveal_polys.get(&recovery.dealer_id)
                && eval_poly(f_dealer, x_holder) != recovery.share_y
            {
                return Ok(false);
            }
        } else {
            return Ok(false);
        }

        // C-09: A dealer can NEVER contribute a recovery share toward reconstructing its own
        // secret (it generated all IC-MAC keys!). Return Ok(true) after full verification for
        // wire compatibility, while strictly excluding `holder_id == dealer_id` from storage.
        if recovery.holder_id != recovery.dealer_id {
            self.verified_recovery_shares
                .entry(recovery.dealer_id)
                .or_default()
                .insert(recovery.holder_id, recovery.share_y);
            self.verified_recovery_rows
                .entry(recovery.dealer_id)
                .or_default()
                .insert(recovery.holder_id, recovery.row_poly.clone());
            let _ = self.try_promote_pending_reveal(recovery.dealer_id);
        }
        Ok(true)
    }

    /// Look up the verified row polynomial for `(dealer_id, holder_id)` from local shares,
    /// publicly resolved rows, or verified recovery rows (C-09).
    fn verified_row_poly_for(&self, dealer_id: u32, holder_id: u32) -> Option<&[u128]> {
        if holder_id == self.validator_id {
            if let Some(rec) = self.received_shares.get(&dealer_id) {
                return Some(&rec.row_poly);
            }
        }
        if let Some(row) = self.public_resolved_rows.get(&(dealer_id, holder_id)) {
            return Some(row.as_slice());
        }
        self.verified_recovery_rows
            .get(&dealer_id)
            .and_then(|m| m.get(&holder_id))
            .map(Vec::as_slice)
    }

    /// Finalize the epoch beacon: combine all qualified dealers' secrets (either directly
    /// revealed or Lagrange-reconstructed from `>= threshold` bivariate + IC-MAC verified recovery
    /// shares) into the unbiasable `Gamma_e = sum_{i in C} s_i mod (2^127 - 1)`.
    pub fn finalize_epoch(&mut self) -> Result<EpochBeaconOutput, BeaconError> {
        self.require_phase(BeaconPhase::Reveal)?;

        let mut gamma = 0u128;
        let mut reconstructed = Vec::new();
        let qualified: Vec<u32> = self.qualified_dealers.iter().copied().collect();

        for &dealer_id in &qualified {
            let _ = self.try_promote_pending_reveal(dealer_id);
            let holder_points = self.collect_verified_dealer_points(dealer_id);
            let min_clique = if self.verified_reveals.contains_key(&dealer_id) {
                self.config
                    .quorum()
                    .saturating_sub(1)
                    .max(self.config.threshold)
            } else {
                self.config.quorum()
            };
            if holder_points.len() < min_clique {
                return Err(BeaconError::InsufficientShares {
                    dealer: dealer_id,
                    have: holder_points.len(),
                    need: min_clique,
                });
            }

            // C-05 & C-09: With `threshold = f + 1` (degree `d = f`) and `N = 3f + 1`, the
            // `2f + 1 = quorum()` honest nodes form the UNIQUE maximum-cardinality bivariate- and
            // degree-`f`-consistent clique (any Byzantine partner's forged degree-`f` row matches
            // at most `f` honest nodes, yielding a clique of size `<= 2f - 1 < 2f + 1`).
            let all_bivariate_consistent = |pts: &[(u32, u128, u128)]| -> bool {
                for i in 0..pts.len() {
                    let (hi, xi, _) = pts[i];
                    let Some(ri) = self.verified_row_poly_for(dealer_id, hi) else {
                        continue;
                    };
                    for &(hj, xj, _) in &pts[i + 1..] {
                        if let Some(rj) = self.verified_row_poly_for(dealer_id, hj) {
                            if eval_poly(ri, xj) != eval_poly(rj, xi) {
                                return false;
                            }
                        }
                    }
                }
                true
            };

            let t = self.config.threshold;
            let xy_all: Vec<(u128, u128)> = holder_points.iter().map(|&(_, x, y)| (x, y)).collect();
            let recovered_s = if verify_degree_consistency(&xy_all, t)?
                && all_bivariate_consistent(&holder_points)
            {
                lagrange_interpolate_at_zero(&xy_all[..t])?
            } else {
                // Select the maximum-cardinality bivariate-consistent AND degree-(t - 1)-consistent
                // clique of size `>= min_clique` (eliminates Byzantine dealer+partner grinding and
                // split-brain on all N = 3f + 1, including N >= 7!).
                let candidates: Vec<(u32, u128, u128)> = holder_points
                    .iter()
                    .copied()
                    .filter(|&(h, _, _)| h != dealer_id || h == self.validator_id)
                    .collect();
                let mut found: Option<u128> = None;
                if candidates.len() >= min_clique {
                    let mut compat_deg = vec![0usize; candidates.len()];
                    for i in 0..candidates.len() {
                        for j in 0..candidates.len() {
                            if i == j {
                                continue;
                            }
                            let (hi, xi, _) = candidates[i];
                            let (hj, xj, _) = candidates[j];
                            let ok = match (
                                self.verified_row_poly_for(dealer_id, hi),
                                self.verified_row_poly_for(dealer_id, hj),
                            ) {
                                (Some(ri), Some(rj)) => eval_poly(ri, xj) == eval_poly(rj, xi),
                                _ => true,
                            };
                            if ok {
                                compat_deg[i] += 1;
                            }
                        }
                    }
                    let mut order: Vec<usize> = (0..candidates.len()).collect();
                    order.sort_by(|&a, &b| {
                        let a_self = usize::from(candidates[a].0 == self.validator_id);
                        let b_self = usize::from(candidates[b].0 == self.validator_id);
                        b_self
                            .cmp(&a_self)
                            .then_with(|| compat_deg[b].cmp(&compat_deg[a]))
                            .then_with(|| candidates[a].0.cmp(&candidates[b].0))
                    });
                    // Fast path: check all holders with `compat_deg + 1 >= min_clique`.
                    let high_deg: Vec<(u32, u128, u128)> = order
                        .iter()
                        .copied()
                        .filter(|&i| compat_deg[i] + 1 >= min_clique)
                        .map(|i| candidates[i])
                        .collect();
                    if high_deg.len() >= min_clique && all_bivariate_consistent(&high_deg) {
                        let xy_hd: Vec<(u128, u128)> =
                            high_deg.iter().map(|&(_, x, y)| (x, y)).collect();
                        if verify_degree_consistency(&xy_hd, t)? {
                            found = Some(lagrange_interpolate_at_zero(&xy_hd[..t])?);
                        }
                    }
                    // Exact maximum-cardinality clique search from `candidates.len()` down to `min_clique`.
                    // C-06: Never let a tied `target_k`-clique override a `SecretReveal` when
                    // another `target_k`-clique agrees with `preferred_reveal`!
                    let preferred_reveal = self.verified_reveals.get(&dealer_id).copied();
                    if found.is_none() {
                        #[allow(clippy::too_many_arguments)]
                        fn search_clique_of_size(
                            beacon: &VernamBeacon,
                            dealer_id: u32,
                            ordered: &[(u32, u128, u128)],
                            target_k: usize,
                            t: usize,
                            start: usize,
                            chosen: &mut Vec<(u32, u128, u128)>,
                            budget: &mut usize,
                            preferred_reveal: Option<u128>,
                            fallback: &mut Option<u128>,
                        ) -> Result<Option<u128>, BeaconError> {
                            if *budget == 0 {
                                return Ok(None);
                            }
                            if chosen.len() == target_k {
                                *budget -= 1;
                                let xy: Vec<(u128, u128)> =
                                    chosen.iter().map(|&(_, x, y)| (x, y)).collect();
                                if verify_degree_consistency(&xy, t)? {
                                    let s = lagrange_interpolate_at_zero(&xy[..t])?;
                                    if preferred_reveal.is_none() || preferred_reveal == Some(s) {
                                        return Ok(Some(s));
                                    }
                                    if fallback.is_none() {
                                        *fallback = Some(s);
                                    }
                                }
                                return Ok(None);
                            }
                            let need = target_k - chosen.len();
                            if start + need > ordered.len() {
                                return Ok(None);
                            }
                            for i in start..=ordered.len() - need {
                                let cand = ordered[i];
                                let mut compat = true;
                                if let Some(rc) = beacon.verified_row_poly_for(dealer_id, cand.0) {
                                    for &(hp, xp, _) in chosen.iter() {
                                        if let Some(rp) = beacon.verified_row_poly_for(dealer_id, hp)
                                            && eval_poly(rc, xp) != eval_poly(rp, cand.1)
                                        {
                                            compat = false;
                                            break;
                                        }
                                    }
                                }
                                if compat {
                                    chosen.push(cand);
                                    if let Some(s) = search_clique_of_size(
                                        beacon,
                                        dealer_id,
                                        ordered,
                                        target_k,
                                        t,
                                        i + 1,
                                        chosen,
                                        budget,
                                        preferred_reveal,
                                        fallback,
                                    )? {
                                        return Ok(Some(s));
                                    }
                                    chosen.pop();
                                }
                            }
                            Ok(None)
                        }
                        let ordered_cands: Vec<(u32, u128, u128)> =
                            order.iter().map(|&i| candidates[i]).collect();
                        for target_k in (min_clique..=ordered_cands.len()).rev() {
                            let mut chosen = Vec::with_capacity(target_k);
                            let mut budget = 4_096usize;
                            let mut fallback = None;
                            if let Some(s) = search_clique_of_size(
                                self,
                                dealer_id,
                                &ordered_cands,
                                target_k,
                                t,
                                0,
                                &mut chosen,
                                &mut budget,
                                preferred_reveal,
                                &mut fallback,
                            )? {
                                found = Some(s);
                                break;
                            }
                            if let Some(s) = fallback {
                                found = Some(s);
                                break;
                            }
                        }
                    }
                }
                found.ok_or_else(|| BeaconError::InconsistentShares {
                    dealer: dealer_id,
                    reason: "recovery shares failed maximal-clique bivariate and degree-(t-1) consistency check"
                        .to_string(),
                })?
            };

            let dealer_secret = if let Some(&s) = self.verified_reveals.get(&dealer_id) {
                if s == recovered_s {
                    s
                } else {
                    reconstructed.push(dealer_id);
                    recovered_s
                }
            } else {
                reconstructed.push(dealer_id);
                recovered_s
            };

            gamma = add_mod(gamma, dealer_secret);
        }

        // In the 1 / (2^127 - 1) event of exact zero-sum cancellation, deterministically
        // fold the epoch and domain constant via the x -> x^5 bijection so the finalized
        // beacon ALWAYS satisfies canonical `0 < gamma < PRIME_P` without aborting.
        if gamma == 0 {
            gamma = pow5_mod(add_mod(reduce(self.epoch as u128), MIX_K1));
        }

        let output = EpochBeaconOutput {
            epoch: self.epoch,
            gamma,
            qualified_validators: qualified,
            reconstructed_validators: reconstructed,
            disqualified_validators: self.disqualified_dealers.iter().copied().collect(),
        };

        // Zeroize local secret material and per-epoch auth keys immediately after finalization
        // (R15 LOW-06).
        self.local_contribution = None;
        self.received_shares.clear();
        for vk in self.local_dealer_ic_keys.values_mut() {
            zeroize_u128(&mut vk.r);
            zeroize_u128(&mut vk.a1);
            zeroize_u128(&mut vk.a2);
        }
        self.local_dealer_ic_keys.clear();
        for (r, s) in self.outbound_pairwise_auth.values_mut() {
            zeroize_u128(r);
            zeroize_u128(s);
        }
        self.outbound_pairwise_auth.clear();
        for (r, s) in self.inbound_pairwise_auth.values_mut() {
            zeroize_u128(r);
            zeroize_u128(s);
        }
        self.inbound_pairwise_auth.clear();
        for c in self.sent_ic_challenges.values_mut() {
            zeroize_u128(c);
        }
        self.sent_ic_challenges.clear();
        for candidates in self.pending_reveals.values_mut() {
            for poly in candidates.iter_mut() {
                for c in poly.iter_mut() {
                    zeroize_u128(c);
                }
            }
        }
        self.pending_reveals.clear();
        for poly in self.verified_reveal_polys.values_mut() {
            for c in poly.iter_mut() {
                zeroize_u128(c);
            }
        }
        self.verified_reveal_polys.clear();

        self.phase = BeaconPhase::Finalized;
        self.finalized_output = Some(output.clone());
        Ok(output)
    }
}

impl Drop for VernamBeacon {
    fn drop(&mut self) {
        self.local_contribution = None;
        self.received_shares.clear();
        for vk in self.local_dealer_ic_keys.values_mut() {
            zeroize_u128(&mut vk.r);
            zeroize_u128(&mut vk.a1);
            zeroize_u128(&mut vk.a2);
        }
        self.local_dealer_ic_keys.clear();
        for (r, s) in self.outbound_pairwise_auth.values_mut() {
            zeroize_u128(r);
            zeroize_u128(s);
        }
        for (r, s) in self.inbound_pairwise_auth.values_mut() {
            zeroize_u128(r);
            zeroize_u128(s);
        }
        for c in self.sent_ic_challenges.values_mut() {
            zeroize_u128(c);
        }
        for buf in self.local_dealer_encoded_records.values_mut() {
            zeroize_slice(buf);
        }
        self.local_dealer_encoded_records.clear();
        for candidates in self.pending_reveals.values_mut() {
            for poly in candidates.iter_mut() {
                for c in poly.iter_mut() {
                    zeroize_u128(c);
                }
            }
        }
        for poly in self.verified_reveal_polys.values_mut() {
            for c in poly.iter_mut() {
                zeroize_u128(c);
            }
        }
    }
}

impl fmt::Debug for VernamBeacon {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VernamBeacon")
            .field("config", &self.config)
            .field("epoch", &self.epoch)
            .field("validator_id", &self.validator_id)
            .field("phase", &self.phase)
            .field("local_contribution", &self.local_contribution.as_ref().map(|_| "<REDACTED>"))
            .field("received_shares_count", &self.received_shares.len())
            .field("qualified_dealers", &self.qualified_dealers)
            .field("disqualified_dealers", &self.disqualified_dealers)
            .field("finalized_output", &self.finalized_output)
            .finish()
    }
}

// ============================================================================
// Autonomous Protocol Epoch Scheduler (Zero-Admin State Machine)
// ============================================================================

/// Deterministic stage of the autonomous epoch-boundary maintenance pipeline.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EpochPipelineStage {
    /// Normal block finalization inside the current epoch.
    Idle,
    /// Step 1: Execute distributed `VernamBeacon` round for `current_epoch`.
    AwaitingBeacon,
    /// Step 2: Execute Proof-of-Pad audit using beacon-derived challenges & audit slots.
    AwaitingPopAudit,
    /// Step 3: Execute Proactive Secret Sharing (PSS) key refresh for `current_epoch`.
    AwaitingPssRefresh,
}

/// Event emitted when `on_block_finalized(height)` crosses an epoch boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EpochTransitionEvent {
    pub previous_epoch: u64,
    pub new_epoch: u64,
    pub trigger_height: u64,
}

/// Unpredictable Proof-of-Pad audit parameters derived from the epoch beacon for a validator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PopAuditPlan {
    pub epoch: u64,
    pub validator_id: u64,
    pub challenge_r: u128,
    pub audit_slots: Vec<usize>,
}

/// Pure deterministic block-height-driven epoch scheduler with ZERO admin APIs.
///
/// Whenever `on_block_finalized(height)` crosses a multiple of `blocks_per_epoch`,
/// it automatically advances `current_epoch` and drives the mandatory protocol
/// pipeline:
/// `Distributed VernamBeacon -> Proof-of-Pad Audit -> PSS Refresh`.
#[derive(Debug, Clone)]
pub struct AutonomousEpochClock {
    blocks_per_epoch: u64,
    current_epoch: u64,
    blocks_in_epoch: u64,
    last_finalized_height: Option<u64>,
    stage: EpochPipelineStage,
    current_beacon_output: Option<EpochBeaconOutput>,
}

impl AutonomousEpochClock {
    /// Create a new autonomous epoch clock advancing every `blocks_per_epoch` finalized blocks.
    pub fn new(blocks_per_epoch: u64) -> Result<Self, BeaconError> {
        if blocks_per_epoch == 0 {
            return Err(BeaconError::InvalidConfig(
                "blocks_per_epoch must be >= 1".to_string(),
            ));
        }
        Ok(Self {
            blocks_per_epoch,
            current_epoch: 0,
            blocks_in_epoch: 0,
            last_finalized_height: None,
            stage: EpochPipelineStage::Idle,
            current_beacon_output: None,
        })
    }

    pub fn blocks_per_epoch(&self) -> u64 {
        self.blocks_per_epoch
    }

    pub fn current_epoch(&self) -> u64 {
        self.current_epoch
    }

    pub fn blocks_in_epoch(&self) -> u64 {
        self.blocks_in_epoch
    }

    pub fn blocks_until_next_epoch(&self) -> u64 {
        self.blocks_per_epoch.saturating_sub(self.blocks_in_epoch)
    }

    pub fn last_finalized_height(&self) -> Option<u64> {
        self.last_finalized_height
    }

    pub fn pipeline_stage(&self) -> EpochPipelineStage {
        self.stage
    }

    /// True when an epoch boundary was crossed and the distributed beacon must run.
    pub fn needs_beacon_round(&self) -> bool {
        self.stage == EpochPipelineStage::AwaitingBeacon
    }

    /// True once the epoch beacon has finalized and Proof-of-Pad auditing must run.
    pub fn needs_pop_audit(&self) -> bool {
        self.stage == EpochPipelineStage::AwaitingPopAudit
    }

    /// True once Proof-of-Pad auditing has completed and PSS share refresh must run.
    pub fn needs_pss_refresh(&self) -> bool {
        self.stage == EpochPipelineStage::AwaitingPssRefresh
    }

    /// Latest finalized `EpochBeaconOutput` for `current_epoch`, if available.
    pub fn current_beacon_output(&self) -> Option<&EpochBeaconOutput> {
        self.current_beacon_output.as_ref()
    }

    /// Fallible epoch-clock advance enforcing strict pipeline completion and contiguous epoch
    /// progression (`MED-14`).
    ///
    /// Fails closed WITHOUT mutating clock state if crossing an epoch boundary while
    /// `self.stage != EpochPipelineStage::Idle` (preventing silent abandonment of mandatory PoP
    /// Audit or PSS Refresh stages) or if `new_epoch > self.current_epoch + 1` (preventing
    /// skipped epochs).
    pub fn try_on_block_finalized(
        &mut self,
        height: u64,
    ) -> Result<Option<EpochTransitionEvent>, BeaconError> {
        if let Some(prev) = self.last_finalized_height {
            if height <= prev {
                return Ok(None);
            }
        }
        let new_epoch = height / self.blocks_per_epoch;
        if new_epoch > self.current_epoch {
            if self.stage != EpochPipelineStage::Idle {
                return Err(BeaconError::InvalidPipelineTransition {
                    expected: EpochPipelineStage::Idle,
                    got: self.stage,
                });
            }
            let expected_next = self.current_epoch.saturating_add(1);
            if new_epoch > expected_next {
                return Err(BeaconError::WrongEpoch {
                    expected: expected_next,
                    got: new_epoch,
                });
            }
            let previous_epoch = self.current_epoch;
            self.last_finalized_height = Some(height);
            self.blocks_in_epoch = height % self.blocks_per_epoch;
            self.current_epoch = new_epoch;
            self.stage = EpochPipelineStage::AwaitingBeacon;
            self.current_beacon_output = None;
            Ok(Some(EpochTransitionEvent {
                previous_epoch,
                new_epoch,
                trigger_height: height,
            }))
        } else {
            self.last_finalized_height = Some(height);
            self.blocks_in_epoch = height % self.blocks_per_epoch;
            Ok(None)
        }
    }

    /// Advance the deterministic clock upon block finalization at `height`.
    ///
    /// Ignores stale or duplicate heights (`height <= last_finalized_height`) and fails closed
    /// (`None`, preserving current epoch and pending pipeline stage) if an epoch boundary is
    /// crossed while `stage != EpochPipelineStage::Idle` or epochs would be skipped (`MED-14`).
    /// Prefer [`Self::try_on_block_finalized`] for explicit `BeaconError` diagnostics.
    pub fn on_block_finalized(&mut self, height: u64) -> Option<EpochTransitionEvent> {
        self.try_on_block_finalized(height).ok().flatten()
    }

    /// Record completion of the distributed `VernamBeacon` round for `current_epoch`,
    /// advancing the pipeline to `AwaitingPopAudit`.
    pub fn complete_beacon_round(
        &mut self,
        output: EpochBeaconOutput,
    ) -> Result<(), BeaconError> {
        if self.stage != EpochPipelineStage::AwaitingBeacon {
            return Err(BeaconError::InvalidPipelineTransition {
                expected: EpochPipelineStage::AwaitingBeacon,
                got: self.stage,
            });
        }
        if output.epoch != self.current_epoch {
            return Err(BeaconError::WrongEpoch {
                expected: self.current_epoch,
                got: output.epoch,
            });
        }
        output.validate()?;
        self.current_beacon_output = Some(output);
        self.stage = EpochPipelineStage::AwaitingPopAudit;
        Ok(())
    }

    /// Derive the unpredictable Proof-of-Pad audit challenge and challenged pad/Beaver
    /// slot indices for `validator_id` from the finalized beacon of `current_epoch`.
    pub fn pop_audit_plan(
        &self,
        validator_id: u64,
        num_slots: usize,
        max_index: usize,
    ) -> Result<PopAuditPlan, BeaconError> {
        let output = self
            .current_beacon_output
            .as_ref()
            .ok_or(BeaconError::MissingBeaconOutput)?;
        Ok(PopAuditPlan {
            epoch: output.epoch,
            validator_id,
            challenge_r: output.derive_pop_challenge_r(validator_id),
            audit_slots: output.derive_audit_slots(validator_id, num_slots, max_index),
        })
    }

    /// Record completion of Proof-of-Pad auditing, advancing the pipeline to `AwaitingPssRefresh`.
    pub fn complete_pop_audit(&mut self) -> Result<(), BeaconError> {
        if self.stage != EpochPipelineStage::AwaitingPopAudit {
            return Err(BeaconError::InvalidPipelineTransition {
                expected: EpochPipelineStage::AwaitingPopAudit,
                got: self.stage,
            });
        }
        self.stage = EpochPipelineStage::AwaitingPssRefresh;
        Ok(())
    }

    /// Record completion of Proactive Secret Sharing refresh, returning to `Idle`.
    pub fn complete_pss_refresh(&mut self) -> Result<(), BeaconError> {
        if self.stage != EpochPipelineStage::AwaitingPssRefresh {
            return Err(BeaconError::InvalidPipelineTransition {
                expected: EpochPipelineStage::AwaitingPssRefresh,
                got: self.stage,
            });
        }
        self.stage = EpochPipelineStage::Idle;
        Ok(())
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::pow_mod;

    /// Helper: generate an N x N matrix of matched single-use pairwise OTP keys.
    /// `sender_keys[dealer][recipient]` matches `receiver_keys[recipient][dealer]`.
    fn make_beacon_auth(
        n: usize,
        seed_offset: u8,
    ) -> (
        Vec<crate::safety_finality::HashOtsValidatorKey>,
        crate::safety_finality::ValidatorAuthRegistry,
    ) {
        let mut reg = crate::safety_finality::ValidatorAuthRegistry::new();
        let mut keys = Vec::with_capacity(n);
        for vid in 0..n as u64 {
            let mut seed = [0u8; 32];
            seed[0] = (vid as u8).wrapping_add(seed_offset);
            seed[1] = seed_offset;
            let k = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(vid, seed, 6);
            reg.register_public_key(k.public_key());
            keys.push(k);
        }
        (keys, reg)
    }

    fn make_pairwise_otp_matrix(
        config: &BeaconConfig,
    ) -> (Vec<Vec<OtpChannelKey>>, Vec<Vec<OtpChannelKey>>) {
        let n = config.num_validators;
        let mut sender_keys: Vec<Vec<Option<OtpChannelKey>>> =
            (0..n).map(|_| (0..n).map(|_| None).collect()).collect();
        let mut receiver_keys: Vec<Vec<Option<OtpChannelKey>>> =
            (0..n).map(|_| (0..n).map(|_| None).collect()).collect();

        for dealer in 0..n {
            for recipient in 0..n {
                let (sk, rk) = OtpChannelKey::generate_pair_for_config(config);
                sender_keys[dealer][recipient] = Some(sk);
                receiver_keys[recipient][dealer] = Some(rk);
            }
        }

        let sks = sender_keys
            .into_iter()
            .map(|row| row.into_iter().map(Option::unwrap).collect())
            .collect();
        let rks = receiver_keys
            .into_iter()
            .map(|row| row.into_iter().map(Option::unwrap).collect())
            .collect();
        (sks, rks)
    }

    /// Run a complete Commit phase across `nodes` using given per-dealer secrets.
    fn run_honest_commit_phase(
        nodes: &mut [VernamBeacon],
        secrets: &[u128],
        sender_keys: &[Vec<OtpChannelKey>],
        receiver_keys: &[Vec<OtpChannelKey>],
    ) {
        let n = nodes.len();

        // 1. Deal OTP+CW-MAC envelopes.
        let mut all_envelopes: Vec<Vec<ShareEnvelope>> = Vec::with_capacity(n);
        for d in 0..n {
            let refs: Vec<(u32, &OtpChannelKey)> = (0..n)
                .map(|r| (r as u32, &sender_keys[d][r]))
                .collect();
            let envs = nodes[d]
                .generate_commit_envelopes_with_secret(secrets[d], &refs)
                .expect("deal commit envelopes");
            all_envelopes.push(envs);
        }

        // 2. Receive and open envelopes.
        for r in 0..n {
            for d in 0..n {
                nodes[r]
                    .receive_commit_envelope(&all_envelopes[d][r], &receiver_keys[r][d])
                    .expect("open commit envelope");
            }
        }

        // 3. Pairwise symmetry checks.
        let all_checks: Vec<Vec<PairwiseConsistencyCheck>> =
            nodes.iter().map(|node| node.generate_pairwise_checks()).collect();
        for checks in &all_checks {
            for check in checks {
                let ok = nodes[check.to_id as usize]
                    .verify_pairwise_check(check)
                    .expect("verify pairwise check");
                assert!(ok, "honest pairwise check must succeed");
            }
        }

        // 4. Zero-knowledge Rabin-Ben-Or IC-MAC checks.
        let all_challenges: Vec<Vec<IcChallenge>> = nodes
            .iter_mut()
            .map(|node| node.generate_ic_challenges())
            .collect();
        for challenges in &all_challenges {
            for ch in challenges {
                let resp = nodes[ch.holder_id as usize]
                    .answer_ic_challenge(ch)
                    .expect("answer IC challenge");
                let ok = nodes[ch.verifier_id as usize]
                    .verify_ic_response(&resp)
                    .expect("verify IC response");
                assert!(ok, "honest IC-MAC check must succeed");
            }
        }

        // 5. Lock Commit phase on every node.
        for node in nodes.iter_mut() {
            let qualified = node.lock_commit_phase().expect("lock commit");
            assert_eq!(qualified.len(), n);
        }
    }

    /// Broadcast IC-MAC-authenticated committee share openings from `holders` to `recipients`
    /// for each dealer in `dealers` so `receive_reveal` performs full-committee degree-(t-1)
    /// consistency verification (C-07).
    fn exchange_committee_recovery_shares(
        nodes: &mut [VernamBeacon],
        dealers: &[u32],
        holders: &[usize],
        recipients: &[usize],
    ) {
        let mut shares = Vec::new();
        for &d in dealers {
            for &h in holders {
                // C-09: A dealer never submits a RecoveryShare for itself.
                if h as u32 == d {
                    continue;
                }
                shares.push(nodes[h].generate_recovery_share(d).expect("generate recovery share"));
            }
        }
        for &r in recipients {
            for rs in &shares {
                assert!(
                    nodes[r].receive_recovery_share(rs).expect("receive recovery share"),
                    "honest recovery share must verify"
                );
            }
        }
    }

    #[test]
    fn test_field_poly_lagrange_and_pow5_bijection() {
        // Verify x -> x^5 is an exact bijection on F_(2^127 - 1):
        // inv_5 = 5^(-1) mod (2^127 - 2).
        // Since 2^127 - 2 = 2 * (2^126 - 1) and (2^127 - 2) === 1 (mod 5):
        // Check: 2^127 - 2 = 2 * (2^126 - 1); 2^126 === 4 (mod 5) => 2^126 - 1 === 3 (mod 5)
        // => 2 * 3 = 6 === 1 (mod 5).
        // Therefore 4 * (2^127 - 2) + 1 is divisible by 5, and
        // inv_5 = (4 * (PRIME_P - 1) + 1) / 5.
        let p_minus_1 = PRIME_P - 1;
        assert_eq!(p_minus_1 % 5, 1);
        // Compute (4*(p-1) + 1)/5 without overflow:
        // (p-1) = 5*q + 1 => 4*(p-1) + 1 = 20*q + 5 => /5 = 4*q + 1.
        let inv_5 = 4 * (p_minus_1 / 5) + 1;
        // Verify 5 * inv_5 === 1 (mod PRIME_P - 1) without u128 overflow:
        let mut five_inv = 0u128;
        for _ in 0..5 {
            five_inv = (five_inv + inv_5) % p_minus_1;
        }
        assert_eq!(five_inv, 1);

        for x in [0u128, 1, 2, 42, PRIME_P - 1, random_field_elem(), random_field_elem()] {
            let y = pow5_mod(x);
            assert_eq!(pow_mod(y, inv_5), x, "x -> x^5 must be bijective on F_p");
        }

        // Verify Lagrange interpolation and degree consistency check.
        let coeffs = [random_field_elem(), random_field_elem(), random_field_elem()];
        let points: Vec<(u128, u128)> = (0..5u32)
            .map(|id| {
                let x = validator_eval_x(id);
                (x, eval_poly(&coeffs, x))
            })
            .collect();

        assert!(verify_degree_consistency(&points, 3).unwrap());
        assert_eq!(lagrange_interpolate_at_zero(&points[..3]).unwrap(), coeffs[0]);
        assert_eq!(lagrange_interpolate_at_zero(&points[2..5]).unwrap(), coeffs[0]);

        // Corrupt one share -> degree > 2 detected immediately!
        let mut corrupted = points.clone();
        corrupted[4].1 = add_mod(corrupted[4].1, 1);
        assert!(!verify_degree_consistency(&corrupted, 3).unwrap());
    }

    #[test]
    fn test_honest_4_validator_beacon_round() {
        let config = BeaconConfig::bft(4).unwrap();
        assert_eq!(config.threshold, 2);
        assert_eq!(config.max_faults, 1);
        assert_eq!(config.quorum(), 3);

        let epoch = 7;
        let secrets: Vec<u128> = (0..4).map(|_| random_field_elem()).collect();
        let expected_gamma = secrets.iter().copied().fold(0u128, add_mod);

        let (sender_keys, receiver_keys) = make_pairwise_otp_matrix(&config);
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();

        run_honest_commit_phase(&mut nodes, &secrets, &sender_keys, &receiver_keys);

        // Phase 2: Honest reveals verified across full committee shares (C-07).
        exchange_committee_recovery_shares(&mut nodes, &[0, 1, 2, 3], &[0, 1, 2, 3], &[0, 1, 2, 3]);
        let reveals: Vec<SecretReveal> = nodes
            .iter()
            .map(|node| node.generate_reveal().unwrap())
            .collect();

        for node in &mut nodes {
            for rev in &reveals {
                assert!(node.receive_reveal(rev).unwrap());
            }
            assert!(node.missing_reveals().is_empty());
        }

        let outputs: Vec<EpochBeaconOutput> = nodes
            .iter_mut()
            .map(|node| node.finalize_epoch().unwrap())
            .collect();

        for out in &outputs {
            assert_eq!(out.epoch, epoch);
            assert_eq!(out.gamma, expected_gamma);
            assert_eq!(out.qualified_validators, vec![0, 1, 2, 3]);
            assert!(out.reconstructed_validators.is_empty());
            assert!(out.disqualified_validators.is_empty());
            assert_eq!(out, &outputs[0]);
        }

        // Verify deterministic leader order is a valid permutation of 0..4.
        let leaders = outputs[0].epoch_leader_order(4);
        let mut sorted_leaders = leaders.clone();
        sorted_leaders.sort();
        assert_eq!(sorted_leaders, vec![0, 1, 2, 3]);
        for out in &outputs[1..] {
            assert_eq!(out.epoch_leader_order(4), leaders);
        }

        // Verify PoP challenge scalars are non-zero and distinct per validator.
        let pop_challenges: Vec<u128> = (0..4u64)
            .map(|v| outputs[0].derive_pop_challenge_r(v))
            .collect();
        for &r in &pop_challenges {
            assert!(r >= 1 && r < PRIME_P);
        }
        let unique_pop: BTreeSet<u128> = pop_challenges.iter().copied().collect();
        assert_eq!(unique_pop.len(), 4);

        // Verify audit slots are distinct and in bounds.
        let slots = outputs[0].derive_audit_slots(2, 16, 1000);
        assert_eq!(slots.len(), 16);
        let unique_slots: BTreeSet<usize> = slots.iter().copied().collect();
        assert_eq!(unique_slots.len(), 16);
        assert!(slots.iter().all(|&s| s < 1000));
    }

    #[test]
    fn test_honest_7_validator_beacon_round() {
        let config = BeaconConfig::bft(7).unwrap();
        assert_eq!(config.threshold, 3);
        assert_eq!(config.max_faults, 2);
        assert_eq!(config.quorum(), 5);

        let epoch = 42;
        let secrets: Vec<u128> = (0..7).map(|_| random_field_elem()).collect();
        let expected_gamma = secrets.iter().copied().fold(0u128, add_mod);

        let (sender_keys, receiver_keys) = make_pairwise_otp_matrix(&config);
        let mut nodes: Vec<VernamBeacon> = (0..7u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();

        run_honest_commit_phase(&mut nodes, &secrets, &sender_keys, &receiver_keys);

        let all7: Vec<usize> = (0..7).collect();
        let dealers7: Vec<u32> = (0..7).collect();
        exchange_committee_recovery_shares(&mut nodes, &dealers7, &all7, &all7);

        let reveals: Vec<SecretReveal> = nodes
            .iter()
            .map(|node| node.generate_reveal().unwrap())
            .collect();
        for node in &mut nodes {
            for rev in &reveals {
                assert!(node.receive_reveal(rev).unwrap());
            }
        }

        let outputs: Vec<EpochBeaconOutput> = nodes
            .iter_mut()
            .map(|node| node.finalize_epoch().unwrap())
            .collect();

        for out in &outputs {
            assert_eq!(out.gamma, expected_gamma);
            assert_eq!(out.qualified_validators, vec![0, 1, 2, 3, 4, 5, 6]);
            assert!(out.reconstructed_validators.is_empty());
            assert_eq!(out, &outputs[0]);
        }

        let leaders = outputs[0].epoch_leader_order(7);
        let mut sorted = leaders.clone();
        sorted.sort();
        assert_eq!(sorted, vec![0, 1, 2, 3, 4, 5, 6]);
    }

    #[test]
    fn test_byzantine_abort_last_revealer_attack_defeated() {
        // 4-validator BFT (t=3, N=4, f=1):
        // Malicious V3 commits honestly in Phase 1, sees V0..V2's reveals, and
        // ABORTS (refuses to reveal) to try to bias Gamma_e!
        let config = BeaconConfig::bft(4).unwrap();
        let epoch = 100;
        let secrets: Vec<u128> = (0..4).map(|_| random_field_elem()).collect();
        let unbiasable_gamma = secrets.iter().copied().fold(0u128, add_mod);

        let (sender_keys, receiver_keys) = make_pairwise_otp_matrix(&config);
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();

        run_honest_commit_phase(&mut nodes, &secrets, &sender_keys, &receiver_keys);

        // Phase 2: Honest V0, V1, V2 exchange committee shares for honest dealers & reveal.
        // Malicious V3 sees their reveals and ABORTS!
        exchange_committee_recovery_shares(&mut nodes, &[0, 1, 2], &[0, 1, 2], &[0, 1, 2]);
        let honest_reveals: Vec<SecretReveal> = (0..3)
            .map(|id| nodes[id].generate_reveal().unwrap())
            .collect();

        for h in 0..3 {
            for rev in &honest_reveals {
                assert!(nodes[h].receive_reveal(rev).unwrap());
            }
            // Even if V3 tries sending a FORGED reveal instead of staying silent, it is rejected!
            let forged_reveal = SecretReveal {
                epoch,
                dealer_id: 3,
                univariate_poly: vec![add_mod(secrets[3], 999), 123],
                peer_auth_tags: vec![[0u8; 16]; 4],
                sig: None,
            };
            assert!(
                !nodes[h].receive_reveal(&forged_reveal).unwrap(),
                "forged reveal from V3 must be rejected"
            );
            assert_eq!(nodes[h].missing_reveals(), vec![3]);
        }

        // Honest V0, V1, V2 broadcast IC-MAC-authenticated RecoveryShares for V3.
        let recovery_shares: Vec<RecoveryShare> = (0..3)
            .map(|h| nodes[h].generate_recovery_share(3).unwrap())
            .collect();

        for h in 0..3 {
            for rec in &recovery_shares {
                assert!(nodes[h].receive_recovery_share(rec).unwrap());
            }
        }

        // Honest V0, V1, V2 finalize and recover the EXACT SAME unbiasable Gamma_e!
        let honest_outputs: Vec<EpochBeaconOutput> = (0..3)
            .map(|h| nodes[h].finalize_epoch().unwrap())
            .collect();

        for out in &honest_outputs {
            assert_eq!(out.gamma, unbiasable_gamma);
            assert_eq!(out.qualified_validators, vec![0, 1, 2, 3]);
            assert_eq!(out.reconstructed_validators, vec![3]);
            assert!(out.disqualified_validators.is_empty());
            assert_eq!(out, &honest_outputs[0]);
        }

        // Also verify 7-validator BFT (t=5, N=7, f=2) with TWO Byzantine validators (V5 & V6) aborting!
        let cfg7 = BeaconConfig::bft(7).unwrap();
        let secrets7: Vec<u128> = (0..7).map(|_| random_field_elem()).collect();
        let expected7 = secrets7.iter().copied().fold(0u128, add_mod);
        let (sk7, rk7) = make_pairwise_otp_matrix(&cfg7);
        let mut nodes7: Vec<VernamBeacon> = (0..7u32)
            .map(|id| VernamBeacon::new(cfg7, 101, id).unwrap())
            .collect();

        run_honest_commit_phase(&mut nodes7, &secrets7, &sk7, &rk7);

        exchange_committee_recovery_shares(&mut nodes7, &[0, 1, 2, 3, 4], &[0, 1, 2, 3, 4], &[0, 1, 2, 3, 4]);
        let rev7: Vec<SecretReveal> = (0..5)
            .map(|id| nodes7[id].generate_reveal().unwrap())
            .collect();
        for h in 0..5 {
            for r in &rev7 {
                assert!(nodes7[h].receive_reveal(r).unwrap());
            }
            assert_eq!(nodes7[h].missing_reveals(), vec![5, 6]);
        }

        for aborted in [5u32, 6u32] {
            let recs: Vec<RecoveryShare> = (0..5)
                .map(|h| nodes7[h].generate_recovery_share(aborted).unwrap())
                .collect();
            for h in 0..5 {
                for rec in &recs {
                    assert!(nodes7[h].receive_recovery_share(rec).unwrap());
                }
            }
        }

        for h in 0..5 {
            let out = nodes7[h].finalize_epoch().unwrap();
            assert_eq!(out.gamma, expected7);
            assert_eq!(out.reconstructed_validators, vec![5, 6]);
        }
    }

    #[test]
    fn test_forged_recovery_share_rejected_by_ic_mac() {
        let config = BeaconConfig::bft(7).unwrap();
        let epoch = 55;
        let secrets: Vec<u128> = (0..7).map(|_| random_field_elem()).collect();
        let expected_gamma = secrets.iter().copied().fold(0u128, add_mod);

        let (sk, rk) = make_pairwise_otp_matrix(&config);
        let mut nodes: Vec<VernamBeacon> = (0..7u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();

        run_honest_commit_phase(&mut nodes, &secrets, &sk, &rk);

        // V0..V5 exchange committee shares & reveal; V6 aborts; Byzantine V5 tries to poison V6's recovery!
        exchange_committee_recovery_shares(&mut nodes, &[0, 1, 2, 3, 4, 5], &[0, 1, 2, 3, 4], &[0, 1, 2, 3, 4]);
        let reveals: Vec<SecretReveal> = (0..6)
            .map(|id| nodes[id].generate_reveal().unwrap())
            .collect();
        for h in 0..5 {
            for r in &reveals {
                assert!(nodes[h].receive_reveal(r).unwrap());
            }
        }

        // V5 forges its recovery share for V6 by adding 1 to share_y while keeping/guessing tags.
        let mut forged_rec = nodes[5].generate_recovery_share(6).unwrap();
        forged_rec.share_y = add_mod(forged_rec.share_y, 1);

        for h in 0..5 {
            assert!(
                !nodes[h].receive_recovery_share(&forged_rec).unwrap(),
                "forged recovery share must be caught by Rabin-Ben-Or IC-MAC"
            );
        }

        // Honest V0..V4 broadcast valid recovery shares -> exact Gamma_e reconstructed!
        let honest_recs: Vec<RecoveryShare> = (0..5)
            .map(|h| nodes[h].generate_recovery_share(6).unwrap())
            .collect();
        for h in 0..5 {
            for rec in &honest_recs {
                assert!(nodes[h].receive_recovery_share(rec).unwrap());
            }
            let out = nodes[h].finalize_epoch().unwrap();
            assert_eq!(out.gamma, expected_gamma);
            assert_eq!(out.reconstructed_validators, vec![6]);
        }
    }

    #[test]
    fn test_corrupted_share_attack_caught_before_reveal() {
        // 4-validator BFT (t=3, N=4):
        // Malicious dealer V3 corrupts V0's share so shares do not lie on a degree-2 polynomial.
        let config = BeaconConfig::bft(4).unwrap();
        let epoch = 200;
        let secrets: Vec<u128> = (0..4).map(|_| random_field_elem()).collect();
        let expected_honest_gamma = add_mod(add_mod(secrets[0], secrets[1]), secrets[2]);

        let (sender_keys, mut receiver_keys) = make_pairwise_otp_matrix(&config);
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();

        // Deal envelopes for all 4 validators.
        let mut all_envelopes: Vec<Vec<ShareEnvelope>> = Vec::with_capacity(4);
        for d in 0..4 {
            let refs: Vec<(u32, &OtpChannelKey)> = (0..4)
                .map(|r| (r as u32, &sender_keys[d][r]))
                .collect();
            let envs = nodes[d]
                .generate_commit_envelopes_with_secret(secrets[d], &refs)
                .unwrap();
            all_envelopes.push(envs);
        }

        // Malicious V3 tampers with the decrypted share sent to V0 (re-sealing with a fresh single-use
        // OTP+CW-MAC pair so it passes transport MAC, simulating a genuinely malicious dealer!).
        let mut tampered_plain = all_envelopes[3][0].open(&receiver_keys[0][3]).unwrap();
        let mut mutated_record =
            SecretShareRecord::decode(epoch, 3, 0, &config, &tampered_plain).unwrap();
        zeroize_slice(&mut tampered_plain);
        mutated_record.row_poly[0] = add_mod(mutated_record.row_poly[0], 777);
        let mut mutated_bytes = mutated_record.encode();
        let (fresh_sk30, fresh_rk03) = OtpChannelKey::generate_pair_for_config(&config);
        all_envelopes[3][0] = ShareEnvelope::seal_once(
            epoch,
            3,
            0,
            &mutated_bytes,
            fresh_sk30,
        )
        .unwrap();
        receiver_keys[0][3] = fresh_rk03;
        zeroize_slice(&mut mutated_bytes);

        // Also verify transport-level CW-MAC tamper detection on a dedicated fresh envelope:
        let (mac_sk, mac_rk) = OtpChannelKey::generate_pair(32);
        let mut bad_mac_env =
            ShareEnvelope::seal_once(epoch, 0, 1, &[0x42u8; 32], mac_sk).unwrap();
        bad_mac_env.ciphertext[0] ^= 0x01;
        assert!(matches!(
            bad_mac_env.open_once(mac_rk),
            Err(BeaconError::MacVerificationFailed {
                dealer: 0,
                recipient: 1
            })
        ));

        // All validators open envelopes.
        for r in 0..4 {
            for d in 0..4 {
                nodes[r]
                    .receive_commit_envelope(&all_envelopes[d][r], &receiver_keys[r][d])
                    .unwrap();
            }
        }
        // Sync V3's outbound pairwise MAC key with the fresh OTP pair used for tampered envelope (3->0).
        let auth_03 = nodes[0].inbound_pairwise_auth[&3];
        nodes[3].outbound_pairwise_auth.insert(0, auth_03);

        // Pairwise symmetry checks catch V3's corrupted share immediately!
        let all_checks: Vec<Vec<PairwiseConsistencyCheck>> =
            nodes.iter().map(|node| node.generate_pairwise_checks()).collect();
        let mut mismatch_count = 0usize;
        for checks in &all_checks {
            for check in checks {
                let ok = nodes[check.to_id as usize]
                    .verify_pairwise_check(check)
                    .unwrap();
                if !ok {
                    assert_eq!(check.dealer_id, 3, "only malicious dealer V3 should mismatch");
                    mismatch_count += 1;
                }
            }
        }
        assert!(
            mismatch_count >= 4,
            "corrupted share must trigger pairwise mismatches on both ends"
        );

        // Broadcast signed complaints from honest V0..V2 to all nodes (C-12).
        let (bkeys, bauth) = make_beacon_auth(4, 11);
        let complaints: Vec<CommitComplaint> = (0..3)
            .flat_map(|h| nodes[h].sign_local_complaints(&bkeys[h]))
            .collect();
        for node in &mut nodes {
            for c in &complaints {
                node.register_complaint(c.clone(), &bauth).unwrap();
            }
        }

        // Lock Commit phase: malicious V3 is DISQUALIFIED before Reveal!
        for h in 0..3 {
            let qualified = nodes[h].lock_commit_phase().unwrap();
            assert_eq!(qualified, vec![0, 1, 2]);
            assert_eq!(nodes[h].disqualified_dealers(), vec![3]);
        }

        // Honest V0..V2 reveal and finalize cleanly without V3!
        exchange_committee_recovery_shares(&mut nodes, &[0, 1, 2], &[0, 1, 2], &[0, 1, 2]);
        let reveals: Vec<SecretReveal> = (0..3)
            .map(|h| nodes[h].generate_reveal().unwrap())
            .collect();
        for h in 0..3 {
            for r in &reveals {
                assert!(nodes[h].receive_reveal(r).unwrap());
            }
            let out = nodes[h].finalize_epoch().unwrap();
            assert_eq!(out.gamma, expected_honest_gamma);
            assert_eq!(out.qualified_validators, vec![0, 1, 2]);
            assert_eq!(out.disqualified_validators, vec![3]);
        }
    }

    #[test]
    fn test_false_complaint_against_honest_dealer_resolved() {
        let config = BeaconConfig::bft(4).unwrap();
        let epoch = 300;
        let secrets: Vec<u128> = (0..4).map(|_| random_field_elem()).collect();
        let expected_gamma = secrets.iter().copied().fold(0u128, add_mod);

        let (sk, rk) = make_pairwise_otp_matrix(&config);
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();

        // Deal and receive all envelopes.
        let mut all_envs = Vec::new();
        for d in 0..4 {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk[d][r])).collect();
            all_envs.push(
                nodes[d]
                    .generate_commit_envelopes_with_secret(secrets[d], &refs)
                    .unwrap(),
            );
        }
        for r in 0..4 {
            for d in 0..4 {
                nodes[r]
                    .receive_commit_envelope(&all_envs[d][r], &rk[r][d])
                    .unwrap();
            }
        }
        let re_sealed_auth = nodes[0].inbound_pairwise_auth[&3];
        nodes[3].outbound_pairwise_auth.insert(0, re_sealed_auth);

        // Byzantine V3 files a signed FALSE complaint against honest dealer V0!
        let (bkeys, bauth) = make_beacon_auth(4, 21);
        let false_complaint = CommitComplaint {
            epoch,
            dealer_id: 0,
            accuser_id: 3,
            reason: ComplaintReason::InvalidEnvelopeMac,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 3,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        }
        .signed_with(&bkeys[3]);
        for node in &mut nodes {
            node.register_complaint(false_complaint.clone(), &bauth).unwrap();
        }

        // Honest dealer V0 publishes resolution for V3 (leaking zero new info to V3).
        let resolution = nodes[0].generate_complaint_resolution(3, &bkeys[0]).unwrap();
        let votes: Vec<ResolutionVote> = (0..3)
            .map(|h| nodes[h].verify_complaint_resolution(&resolution, &bkeys[h], &bauth).unwrap())
            .collect();
        assert!(votes.iter().all(|v| v.valid));

        for h in 0..3 {
            for v in &votes {
                nodes[h]
                    .register_resolution_vote(&resolution, v.clone(), &bauth)
                    .unwrap();
            }
            // V0 remains QUALIFIED because >= threshold (3) honest validators approved!
            let qualified = nodes[h].lock_commit_phase().unwrap();
            assert_eq!(qualified, vec![0, 1, 2, 3]);
        }

        // Complete honest reveal and confirm V0 contributed to Gamma_e.
        nodes[3].lock_commit_phase().unwrap();
        exchange_committee_recovery_shares(&mut nodes, &[0, 1, 2, 3], &[0, 1, 2], &[0, 1, 2]);
        let reveals: Vec<SecretReveal> = nodes
            .iter()
            .map(|n| n.generate_reveal().unwrap())
            .collect();
        for h in 0..3 {
            for r in &reveals {
                assert!(nodes[h].receive_reveal(r).unwrap());
            }
            let out = nodes[h].finalize_epoch().unwrap();
            assert_eq!(out.gamma, expected_gamma);
        }
    }

    #[test]
    fn test_autonomous_epoch_clock_full_pipeline() {
        let mut clock = AutonomousEpochClock::new(10).unwrap();
        assert_eq!(clock.current_epoch(), 0);
        assert_eq!(clock.blocks_in_epoch(), 0);
        assert!(!clock.needs_beacon_round());
        assert!(!clock.needs_pop_audit());
        assert!(!clock.needs_pss_refresh());

        // Blocks 1..=9 remain in epoch 0 with zero triggers.
        for h in 1..=9 {
            assert!(clock.on_block_finalized(h).is_none());
            assert_eq!(clock.current_epoch(), 0);
            assert_eq!(clock.blocks_in_epoch(), h);
            assert!(!clock.needs_beacon_round());
        }

        // Stale/duplicate height is ignored deterministically.
        assert!(clock.on_block_finalized(9).is_none());
        assert!(clock.on_block_finalized(5).is_none());

        // Block 10 crosses into epoch 1 automatically!
        let ev1 = clock
            .on_block_finalized(10)
            .expect("epoch 1 boundary must fire at height 10");
        assert_eq!(
            ev1,
            EpochTransitionEvent {
                previous_epoch: 0,
                new_epoch: 1,
                trigger_height: 10,
            }
        );
        assert_eq!(clock.current_epoch(), 1);
        assert_eq!(clock.blocks_in_epoch(), 0);
        assert_eq!(clock.blocks_until_next_epoch(), 10);
        assert!(clock.needs_beacon_round());
        assert!(!clock.needs_pop_audit());
        assert!(!clock.needs_pss_refresh());

        // Run a real 4-validator VernamBeacon for epoch 1.
        let config = BeaconConfig::bft(4).unwrap();
        let secrets1: Vec<u128> = (0..4).map(|_| random_field_elem()).collect();
        let (sk1, rk1) = make_pairwise_otp_matrix(&config);
        let mut nodes1: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, 1, id).unwrap())
            .collect();
        run_honest_commit_phase(&mut nodes1, &secrets1, &sk1, &rk1);
        exchange_committee_recovery_shares(&mut nodes1, &[0, 1, 2, 3], &[0, 1, 2, 3], &[0]);
        let revs1: Vec<SecretReveal> = nodes1.iter().map(|n| n.generate_reveal().unwrap()).collect();
        for r in &revs1 {
            nodes1[0].receive_reveal(r).unwrap();
        }
        let beacon_ep1 = nodes1[0].finalize_epoch().unwrap();

        // Pipeline step 1 -> step 2 (PoP Audit).
        clock.complete_beacon_round(beacon_ep1.clone()).unwrap();
        assert!(!clock.needs_beacon_round());
        assert!(clock.needs_pop_audit());
        assert!(!clock.needs_pss_refresh());

        // Derive distinct unpredictable PoP challenges per validator for epoch 1.
        let plan_e1_v0 = clock.pop_audit_plan(0, 8, 512).unwrap();
        let plan_e1_v1 = clock.pop_audit_plan(1, 8, 512).unwrap();
        assert_eq!(plan_e1_v0.epoch, 1);
        assert_ne!(plan_e1_v0.challenge_r, plan_e1_v1.challenge_r);
        assert_ne!(plan_e1_v0.audit_slots, plan_e1_v1.audit_slots);
        assert!(plan_e1_v0.challenge_r >= 1 && plan_e1_v0.challenge_r < PRIME_P);

        // Pipeline step 2 -> step 3 (PSS Refresh).
        clock.complete_pop_audit().unwrap();
        assert!(!clock.needs_beacon_round());
        assert!(!clock.needs_pop_audit());
        assert!(clock.needs_pss_refresh());

        // Pipeline step 3 -> Idle.
        clock.complete_pss_refresh().unwrap();
        assert_eq!(clock.pipeline_stage(), EpochPipelineStage::Idle);
        assert!(!clock.needs_beacon_round());
        assert!(!clock.needs_pop_audit());
        assert!(!clock.needs_pss_refresh());

        // Blocks 11..=19 stay in epoch 1; block 20 autonomously triggers epoch 2!
        for h in 11..=19 {
            assert!(clock.on_block_finalized(h).is_none());
        }
        let ev2 = clock
            .on_block_finalized(20)
            .expect("epoch 2 boundary must fire at height 20");
        assert_eq!(ev2.new_epoch, 2);
        assert!(clock.needs_beacon_round());

        // Epoch 2 beacon produces distinct PoP challenge for the same validator_id.
        let beacon_ep2 = EpochBeaconOutput {
            epoch: 2,
            gamma: random_nonzero_field_elem(),
            qualified_validators: vec![0, 1, 2, 3],
            reconstructed_validators: vec![],
            disqualified_validators: vec![],
        };
        clock.complete_beacon_round(beacon_ep2).unwrap();
        let plan_e2_v0 = clock.pop_audit_plan(0, 8, 512).unwrap();
        assert_eq!(plan_e2_v0.epoch, 2);
        assert_ne!(plan_e1_v0.challenge_r, plan_e2_v0.challenge_r);
        assert_ne!(plan_e1_v0.audit_slots, plan_e2_v0.audit_slots);
    }

    #[test]
    fn test_redacted_debug_and_zeroization() {
        let secret = 0x1234_5678_9ABC_DEF0_1122_3344_5566_7788u128 & PRIME_P;
        let contrib = SecretContribution::from_secret(1, 0, 3, secret);
        let dbg_contrib = format!("{contrib:?}");
        assert!(dbg_contrib.contains("<REDACTED>"));
        assert!(!dbg_contrib.contains(&secret.to_string()));

        let key = OtpChannelKey::generate(64);
        let dbg_key = format!("{key:?}");
        assert!(dbg_key.contains("<REDACTED>"));

        let config = BeaconConfig::bft(4).unwrap();
        let beacon = VernamBeacon::new(config, 1, 0).unwrap();
        let dbg_beacon = format!("{beacon:?}");
        assert!(dbg_beacon.contains("VernamBeacon"));
    }

    #[test]
    fn test_non_canonical_inputs_zero_r_ic_mac_zero_gamma_and_resolution_equivocation() {
        // 1. IcVerifierKey rejects r == 0 and non-canonical >= PRIME_P inputs.
        let zero_r_key = IcVerifierKey { r: 0, a1: 42, a2: 99 };
        assert!(!zero_r_key.verify_share_tag(12345, 42));
        assert!(!zero_r_key.verify_masked_response(7, 100, add_mod(mul_mod(7, 42), 99)));

        let valid_key = IcVerifierKey { r: 17, a1: 5, a2: 9 };
        let valid_tag = add_mod(mul_mod(17, 10), 5);
        assert!(valid_key.verify_share_tag(10, valid_tag));
        assert!(!valid_key.verify_share_tag(10 + PRIME_P, valid_tag));
        assert!(!valid_key.verify_share_tag(10, valid_tag + PRIME_P));
        assert!(!valid_key.verify_masked_response(0, 1, 1));
        assert!(!valid_key.verify_masked_response(PRIME_P + 1, 1, 1));

        // 2. SecretShareRecord::decode rejects r == 0 in IC verifier keys.
        let config = BeaconConfig::bft(4).unwrap();
        let mut raw_payload = vec![0u8; config.share_payload_bytes()];
        // All zeros has r == 0 -> must fail decode!
        assert!(matches!(
            SecretShareRecord::decode(1, 0, 1, &config, &raw_payload),
            Err(BeaconError::CorruptedPayload { dealer: 0, recipient: 1 })
        ));
        raw_payload.fill(0xFF); // >= PRIME_P -> must also fail decode!
        assert!(matches!(
            SecretShareRecord::decode(1, 0, 1, &config, &raw_payload),
            Err(BeaconError::CorruptedPayload { dealer: 0, recipient: 1 })
        ));

        // 3. AutonomousEpochClock rejects gamma == 0, gamma >= PRIME_P, and empty committees.
        let mut clock = AutonomousEpochClock::new(5).unwrap();
        clock.on_block_finalized(5).unwrap();
        let zero_gamma_out = EpochBeaconOutput {
            epoch: 1,
            gamma: 0,
            qualified_validators: vec![0, 1, 2, 3],
            reconstructed_validators: vec![],
            disqualified_validators: vec![],
        };
        assert!(matches!(
            clock.complete_beacon_round(zero_gamma_out),
            Err(BeaconError::InvalidEvaluationPoint(_))
        ));
        let non_canon_out = EpochBeaconOutput {
            epoch: 1,
            gamma: PRIME_P + 7,
            qualified_validators: vec![0, 1, 2, 3],
            reconstructed_validators: vec![],
            disqualified_validators: vec![],
        };
        assert!(matches!(
            clock.complete_beacon_round(non_canon_out),
            Err(BeaconError::InvalidEvaluationPoint(_))
        ));
        let empty_committee_out = EpochBeaconOutput {
            epoch: 1,
            gamma: 42,
            qualified_validators: vec![],
            reconstructed_validators: vec![],
            disqualified_validators: vec![],
        };
        assert!(matches!(
            clock.complete_beacon_round(empty_committee_out),
            Err(BeaconError::InsufficientQualifiedDealers { have: 0, need: 1 })
        ));

        // 4. Zero-sum cancellation across dealers still yields deterministic non-zero canonical gamma.
        let cancel_secrets = vec![100u128, PRIME_P - 100, 55, PRIME_P - 55];
        let (sk_c, rk_c) = make_pairwise_otp_matrix(&config);
        let mut nodes_c: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, 9, id).unwrap())
            .collect();
        run_honest_commit_phase(&mut nodes_c, &cancel_secrets, &sk_c, &rk_c);
        exchange_committee_recovery_shares(&mut nodes_c, &[0, 1, 2, 3], &[0, 1, 2, 3], &[0, 1, 2, 3]);
        let revs_c: Vec<SecretReveal> = nodes_c.iter().map(|n| n.generate_reveal().unwrap()).collect();
        let mut outs_c = Vec::new();
        for node in &mut nodes_c {
            for r in &revs_c {
                assert!(node.receive_reveal(r).unwrap());
            }
            outs_c.push(node.finalize_epoch().unwrap());
        }
        for out in &outs_c {
            assert!(out.gamma > 0 && out.gamma < PRIME_P);
            assert_eq!(out.gamma, outs_c[0].gamma);
            out.validate().unwrap();
        }

        // 5. Byzantine first-writer-wins fake resolution vote CANNOT poison an honest dealer!
        let secrets = vec![11u128, 22, 33, 44];
        let (sk, rk) = make_pairwise_otp_matrix(&config);
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, 12, id).unwrap())
            .collect();
        let mut all_envs = Vec::new();
        for d in 0..4 {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk[d][r])).collect();
            all_envs.push(
                nodes[d]
                    .generate_commit_envelopes_with_secret(secrets[d], &refs)
                    .unwrap(),
            );
        }
        for r in 0..4 {
            for d in 0..4 {
                nodes[r]
                    .receive_commit_envelope(&all_envs[d][r], &rk[r][d])
                    .unwrap();
            }
        }
        let re_sealed_auth = nodes[0].inbound_pairwise_auth[&3];
        nodes[3].outbound_pairwise_auth.insert(0, re_sealed_auth);
        // Non-canonical pairwise eval_point >= PRIME_P:
        // (a) Tampered without sender's pairwise key -> Err(MacVerificationFailed) (C-12)!
        let mut bad_pw = nodes[1].generate_pairwise_checks()[0].clone();
        bad_pw.eval_point += PRIME_P;
        let target_idx = bad_pw.to_id as usize;
        assert!(matches!(
            nodes[target_idx].verify_pairwise_check(&bad_pw),
            Err(BeaconError::MacVerificationFailed { .. })
        ));
        // (b) Re-signed with sender's own pairwise key -> authenticated non-canonical check returns Ok(false)!
        let (pw_r, pw_mask) = nodes[1].outbound_pairwise_auth[&(target_idx as u32)];
        bad_pw.auth_tag = compute_pairwise_check_tag(
            pw_r,
            pw_mask,
            bad_pw.epoch,
            bad_pw.dealer_id,
            bad_pw.from_id,
            bad_pw.to_id,
            bad_pw.eval_point,
        );
        assert!(!nodes[target_idx].verify_pairwise_check(&bad_pw).unwrap());
        // Clear local complaint side-effect by running fresh nodes for equivocation test.
        let mut nodes_eq: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, 13, id).unwrap())
            .collect();
        let (sk_eq, rk_eq) = make_pairwise_otp_matrix(&config);
        let mut envs_eq = Vec::new();
        for d in 0..4 {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk_eq[d][r])).collect();
            envs_eq.push(
                nodes_eq[d]
                    .generate_commit_envelopes_with_secret(secrets[d], &refs)
                    .unwrap(),
            );
        }
        for r in 0..4 {
            for d in 0..4 {
                nodes_eq[r]
                    .receive_commit_envelope(&envs_eq[d][r], &rk_eq[r][d])
                    .unwrap();
            }
        }
        // Byzantine V3 files signed false complaint against honest V0 AND pre-stuffs a FAKE resolution vote first!
        let (bkeys, bauth) = make_beacon_auth(4, 31);
        let complaint = CommitComplaint {
            epoch: 13,
            dealer_id: 0,
            accuser_id: 3,
            reason: ComplaintReason::InvalidEnvelopeMac,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 3,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        }
        .signed_with(&bkeys[3]);
        let fake_res = DealerResolution {
            epoch: 13,
            dealer_id: 0,
            target_id: 3,
            row_poly: vec![999, 888],
            reveal_commitment: [0u8; 32],
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 0,
                ots_sig_bytes: vec![0xEE; 64],
                uss_tag: None,
            },
        };
        let mut fake_vote = ResolutionVote {
            epoch: 13,
            dealer_id: 0,
            target_id: 3,
            voter_id: 3,
            valid: true,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 3,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        fake_vote.sig = bkeys[3].sign_message(&fake_vote.sign_bytes(&fake_res.row_poly));
        let real_res = nodes_eq[0].generate_complaint_resolution(3, &bkeys[0]).unwrap();
        for node in &mut nodes_eq {
            node.register_complaint(complaint.clone(), &bauth).unwrap();
            // H-01: Unsigned/forged DealerResolution from Byzantine V3 MUST be rejected upfront!
            assert!(node.register_resolution_vote(&fake_res, fake_vote.clone(), &bauth).is_err());
        }
        let honest_votes: Vec<ResolutionVote> = (0..3)
            .map(|h| nodes_eq[h].verify_complaint_resolution(&real_res, &bkeys[h], &bauth).unwrap())
            .collect();
        assert!(honest_votes.iter().all(|v| v.valid));
        for h in 0..3 {
            for v in &honest_votes {
                nodes_eq[h].register_resolution_vote(&real_res, v.clone(), &bauth).unwrap();
            }
            let qualified = nodes_eq[h].lock_commit_phase().unwrap();
            assert_eq!(qualified, vec![0, 1, 2, 3], "honest V0 must survive Byzantine first-writer resolution poisoning");
        }
    }

    #[test]
    fn test_committee_size_edge_cases_n2_and_n16() {
        for n in [2usize, 16usize] {
            let config = BeaconConfig::bft(n).unwrap();
            let epoch = n as u64;
            let secrets: Vec<u128> = (0..n).map(|_| random_nonzero_field_elem()).collect();
            let (sk, rk) = make_pairwise_otp_matrix(&config);
            let mut nodes: Vec<VernamBeacon> = (0..n as u32)
                .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
                .collect();
            run_honest_commit_phase(&mut nodes, &secrets, &sk, &rk);
            let all_dealers: Vec<u32> = (0..n as u32).collect();
            let all_idx: Vec<usize> = (0..n).collect();
            exchange_committee_recovery_shares(&mut nodes, &all_dealers, &all_idx, &all_idx);
            let reveals: Vec<SecretReveal> = nodes.iter().map(|node| node.generate_reveal().unwrap()).collect();
            let mut outputs = Vec::with_capacity(n);
            for node in &mut nodes {
                for r in &reveals {
                    assert!(node.receive_reveal(r).unwrap());
                }
                outputs.push(node.finalize_epoch().unwrap());
            }
            for out in &outputs {
                assert!(out.gamma > 0 && out.gamma < PRIME_P);
                assert_eq!(out.gamma, outputs[0].gamma);
                assert_eq!(out.qualified_validators.len(), n);
            }
        }
    }

    #[test]
    fn test_c07_single_point_reveal_forgery_and_consensus_split_defeated() {
        // C-07 / C-05: In N=4, t=2 (degree 1), f=1, quorum=3, Byzantine dealer V3 participates
        // honestly in Commit, then crafts a fake degree-1 line f*(x) interpolating (0, s'*) and
        // (x_0, y_0) so it agrees with V0's local share while disagreeing with V1 and V2's shares
        // and yielding a biased secret s'* != s_3.
        let config = BeaconConfig::bft(4).unwrap();
        let epoch = 707;
        let secrets: Vec<u128> = (0..4).map(|_| random_nonzero_field_elem()).collect();
        let honest_gamma = secrets.iter().copied().fold(0u128, add_mod);

        let (sk, rk) = make_pairwise_otp_matrix(&config);
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();
        run_honest_commit_phase(&mut nodes, &secrets, &sk, &rk);

        // Extract V0's genuine share of V3's committed polynomial to construct degree-1 f*(x).
        let y0 = nodes[0].received_shares[&3].share_value();
        let s_forged = add_mod(secrets[3], 0xDEAD_BEEFu128);
        let x0 = validator_eval_x(0); // 1
        // f*(x) = s_forged + a1*x matching f*(1) = y0
        let a1 = sub_mod(y0, s_forged);
        let forged_poly = vec![s_forged, a1];
        assert_eq!(eval_poly(&forged_poly, x0), y0);

        let forged_reveal = SecretReveal {
            epoch,
            dealer_id: 3,
            univariate_poly: forged_poly,
            peer_auth_tags: vec![[0u8; 16]; 4],
            sig: None,
        };

        // 1. Before committee recovery shares arrive, V0, V1, V2 MUST NOT accept single-point reveal!
        assert!(!nodes[0].receive_reveal(&forged_reveal).unwrap());
        assert!(!nodes[1].receive_reveal(&forged_reveal).unwrap());
        assert!(!nodes[2].receive_reveal(&forged_reveal).unwrap());

        // 2. Honest V0, V1, V2 exchange IC-MAC-verified committee shares for all qualified dealers.
        exchange_committee_recovery_shares(&mut nodes, &[0, 1, 2, 3], &[0, 1, 2], &[0, 1, 2]);
        let honest_revs: Vec<SecretReveal> = (0..3)
            .map(|h| nodes[h].generate_reveal().unwrap())
            .collect();

        // 3. Even after V0 has full committee shares, forged_reveal contradicts V1 and V2's shares
        //    so ALL honest validators reject forged_reveal and finalize the EXACT SAME honest_gamma!
        for h in 0..3 {
            for r in &honest_revs {
                assert!(nodes[h].receive_reveal(r).unwrap());
            }
            assert!(
                !nodes[h].receive_reveal(&forged_reveal).unwrap(),
                "V{h} must reject forged degree-1 polynomial that contradicts V1/V2 verified shares"
            );
            let out = nodes[h].finalize_epoch().unwrap();
            assert_eq!(out.gamma, honest_gamma);
            assert_eq!(out.reconstructed_validators, vec![3]);
        }
    }

    #[test]
    fn test_h28_invalid_ic_mac_resolves_holder_id_not_accuser_id() {
        // H-28: Byzantine dealer V3 corrupts V0's IC verifier key for holder V1.
        // V0 files ComplaintReason::InvalidIcMac { holder_id: 1 }.
        // lock_commit_phase MUST require resolving target_id = 1 (holder_id), NOT 0 (accuser_id)!
        let config = BeaconConfig::bft(4).unwrap();
        let epoch = 808;
        let secrets: Vec<u128> = (0..4).map(|_| random_nonzero_field_elem()).collect();
        let (sk, mut rk) = make_pairwise_otp_matrix(&config);
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();

        let mut all_envs: Vec<Vec<ShareEnvelope>> = Vec::with_capacity(4);
        for d in 0..4 {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk[d][r])).collect();
            all_envs.push(
                nodes[d]
                    .generate_commit_envelopes_with_secret(secrets[d], &refs)
                    .unwrap(),
            );
        }

        // V3 corrupts ONLY V0's IC verifier key for holder V1 (re-sealed with fresh OTP pair).
        let mut plain_v0 = all_envs[3][0].open(&rk[0][3]).unwrap();
        let mut rec_v0 = SecretShareRecord::decode(epoch, 3, 0, &config, &plain_v0).unwrap();
        zeroize_slice(&mut plain_v0);
        rec_v0.ic_verifier_keys[1].a1 = add_mod(rec_v0.ic_verifier_keys[1].a1, 1);
        let mut tampered_bytes = rec_v0.encode();
        let (fsk, frk) = OtpChannelKey::generate_pair_for_config(&config);
        all_envs[3][0] = ShareEnvelope::seal_once(epoch, 3, 0, &tampered_bytes, fsk).unwrap();
        rk[0][3] = frk;
        zeroize_slice(&mut tampered_bytes);

        for r in 0..4 {
            for d in 0..4 {
                nodes[r]
                    .receive_commit_envelope(&all_envs[d][r], &rk[r][d])
                    .unwrap();
            }
        }
        let re_sealed_auth = nodes[0].inbound_pairwise_auth[&3];
        nodes[3].outbound_pairwise_auth.insert(0, re_sealed_auth);

        // Run IC-MAC challenges: V0 catches bad IC-MAC for dealer=3, holder=1!
        let all_challenges: Vec<Vec<IcChallenge>> = nodes
            .iter_mut()
            .map(|n| n.generate_ic_challenges())
            .collect();
        let mut caught = false;
        for chs in &all_challenges {
            for ch in chs {
                let resp = nodes[ch.holder_id as usize].answer_ic_challenge(ch).unwrap();
                let ok = nodes[ch.verifier_id as usize]
                    .verify_ic_response(&resp)
                    .unwrap();
                if !ok {
                    assert_eq!(ch.dealer_id, 3);
                    assert_eq!(ch.holder_id, 1);
                    assert_eq!(ch.verifier_id, 0);
                    caught = true;
                }
            }
        }
        assert!(caught, "V0 must catch corrupted IC-MAC for holder V1");

        // Broadcast V0's signed complaint to all nodes.
        let (bkeys, bauth) = make_beacon_auth(4, 41);
        let complaints = nodes[0].sign_local_complaints(&bkeys[0]);
        assert_eq!(complaints.len(), 1);
        for node in &mut nodes {
            for c in &complaints {
                node.register_complaint(c.clone(), &bauth).unwrap();
            }
        }

        // Byzantine V3 tries the old H-28 exploit: resolve accuser_id=0 instead of holder_id=1!
        let wrong_res = nodes[3].generate_complaint_resolution(0, &bkeys[3]).unwrap();
        let wrong_votes: Vec<ResolutionVote> = (0..3)
            .map(|h| nodes[h].verify_complaint_resolution(&wrong_res, &bkeys[h], &bauth).unwrap())
            .collect();
        for h in 0..3 {
            for v in &wrong_votes {
                nodes[h]
                    .register_resolution_vote(&wrong_res, v.clone(), &bauth)
                    .unwrap();
            }
            // V3 MUST be disqualified because holder_id=1 was NOT resolved!
            let qualified = nodes[h].lock_commit_phase().unwrap();
            assert_eq!(
                qualified,
                vec![0, 1, 2],
                "V3 must be disqualified when only accuser_id=0 was resolved instead of holder_id=1"
            );
            assert_eq!(nodes[h].disqualified_dealers(), vec![3]);
        }
    }

    #[test]
    fn test_c08_forged_invalid_ic_mac_never_leaks_peer_rows_or_halts_beacon() {
        // C-08: On N = 4, f = 1, t = 3, Byzantine V3 files bogus InvalidIcMac complaints against
        // honest dealer V0 targeting honest holders V0 and V1. Honest V0 resolves via blinded
        // IcMacResolution (leaking 0 bits of g_0(y) or g_1(y)!), honest holders confirm, and all
        // honest dealers {0, 1, 2} stay qualified with ZERO row polynomials revealed!
        let config = BeaconConfig::bft(4).unwrap();
        let epoch = 909;
        let secrets: Vec<u128> = (0..4).map(|_| random_nonzero_field_elem()).collect();
        let (sk, rk) = make_pairwise_otp_matrix(&config);
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();

        let mut all_envs = Vec::with_capacity(4);
        for d in 0..4 {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk[d][r])).collect();
            all_envs.push(
                nodes[d]
                    .generate_commit_envelopes_with_secret(secrets[d], &refs)
                    .unwrap(),
            );
        }
        for r in 0..4 {
            for d in 0..4 {
                nodes[r]
                    .receive_commit_envelope(&all_envs[d][r], &rk[r][d])
                    .unwrap();
            }
        }
        let re_sealed_auth = nodes[0].inbound_pairwise_auth[&3];
        nodes[3].outbound_pairwise_auth.insert(0, re_sealed_auth);

        // Byzantine V3 files 2 signed forged InvalidIcMac complaints against honest dealer V0 for holders 0 and 1.
        let (bkeys, bauth) = make_beacon_auth(4, 51);
        for target_holder in [0u32, 1u32] {
            let fake_c = CommitComplaint {
                epoch,
                dealer_id: 0,
                accuser_id: 3,
                reason: ComplaintReason::InvalidIcMac {
                    holder_id: target_holder,
                    challenge_c: 7,
                    masked_m: 123,
                    masked_tag: 456,
                },
                sig: crate::safety_finality::ValidatorVoteSig {
                    validator_id: 3,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
            }
            .signed_with(&bkeys[3]);
            for node in &mut nodes {
                node.register_complaint(fake_c.clone(), &bauth).unwrap();
            }
            // Honest dealer V0 publishes ONLY blinded dealer-signed IcMacResolution (NEVER g_0(y) or g_1(y)!).
            let res = nodes[0]
                .generate_ic_mac_resolution(target_holder, 3, &bkeys[0])
                .unwrap();
            let holder_vote = nodes[target_holder as usize]
                .verify_ic_mac_resolution(&res, &bkeys[target_holder as usize], &bauth)
                .unwrap();
            assert!(holder_vote.valid, "honest holder must confirm honest dealer's IcVerifierKey");
            for node in &mut nodes {
                node.register_ic_mac_resolution_vote(&res, holder_vote.clone(), &bauth)
                    .unwrap();
            }
        }

        for h in 0..3 {
            let qualified = nodes[h].lock_commit_phase().unwrap();
            assert_eq!(
                qualified,
                vec![0, 1, 2, 3],
                "C-08: honest dealer V0 must remain qualified without revealing any row polynomial"
            );
            assert!(
                nodes[h].public_resolved_shares.is_empty(),
                "C-08: ZERO secret row polynomials may be publicly revealed for InvalidIcMac"
            );
        }
    }

    #[test]
    fn test_c09_forged_recovery_share_cannot_split_n4_or_halt_n7() {
        // Part 1 (N = 4, f = 1, t = 3): Byzantine dealer V3 deals honestly in Commit, then in
        // Reveal sends V0 a forged RecoveryShare(dealer=3, holder=3, fake_y) with valid IC-MACs
        // BEFORE V2 arrives. V0 MUST reject holder_id == dealer_id and agree with V2!
        let cfg4 = BeaconConfig::bft(4).unwrap();
        let epoch4 = 910;
        let secrets4: Vec<u128> = (0..4).map(|_| random_nonzero_field_elem()).collect();
        let expected_gamma4 = secrets4.iter().fold(0u128, |acc, &s| add_mod(acc, s));
        let (sk4, rk4) = make_pairwise_otp_matrix(&cfg4);
        let mut nodes4: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(cfg4, epoch4, id).unwrap())
            .collect();
        for d in 0..4 {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk4[d][r])).collect();
            let envs = nodes4[d]
                .generate_commit_envelopes_with_secret(secrets4[d], &refs)
                .unwrap();
            for r in 0..4 {
                nodes4[r]
                    .receive_commit_envelope(&envs[r], &rk4[r][d])
                    .unwrap();
            }
        }
        for n in &mut nodes4 {
            n.lock_commit_phase().unwrap();
        }
        // V3 forges a dealer-self RecoveryShare(dealer=3, holder=3, fake_y) with valid dealer IC-MACs!
        let mut forged_self = nodes4[3].generate_recovery_share(3).unwrap();
        let fake_y3 = add_mod(forged_self.share_y, 999_999);
        forged_self.share_y = fake_y3;
        forged_self.row_poly[0] = fake_y3;
        for v in 0..4u32 {
            let vk = &nodes4[3].local_dealer_ic_keys[&(3, v)];
            forged_self.ic_tags[v as usize] = add_mod(mul_mod(vk.r, fake_y3), vk.a1);
        }
        assert!(
            !nodes4[0].receive_recovery_share(&forged_self).unwrap(),
            "C-09: receive_recovery_share MUST reject forged dealer-self recovery share"
        );
        // Even an honest dealer-self RecoveryShare MUST NEVER be stored in verified_recovery_shares!
        let honest_self = nodes4[3].generate_recovery_share(3).unwrap();
        assert!(nodes4[0].receive_recovery_share(&honest_self).unwrap());
        assert!(
            !nodes4[0]
                .verified_recovery_shares
                .get(&3)
                .is_some_and(|m| m.contains_key(&3)),
            "C-09: dealer-self share must NEVER be admitted into reconstruction storage"
        );
        // Honest V0, V1, V2 exchange non-dealer recovery shares + honest reveals -> identical Gamma_e!
        for d in 0..4u32 {
            let recs: Vec<RecoveryShare> = (0..3)
                .filter(|&h| h as u32 != d)
                .map(|h| nodes4[h].generate_recovery_share(d).unwrap())
                .collect();
            for h in 0..3 {
                for rec in &recs {
                    assert!(nodes4[h].receive_recovery_share(rec).unwrap());
                }
            }
        }
        let revs4: Vec<SecretReveal> = (0..3).map(|h| nodes4[h].generate_reveal().unwrap()).collect();
        for h in 0..3 {
            for r in &revs4 {
                assert!(nodes4[h].receive_reveal(r).unwrap());
            }
            let out = nodes4[h].finalize_epoch().unwrap();
            assert_eq!(out.gamma, expected_gamma4);
        }

        // Part 2 (N = 7, f = 2, t = 5): Byzantine dealer V6 colludes with partner V5 (holder=5 != 6)
        // forging a RecoveryShare with valid dealer-generated IC-MACs. Honest V0..V4 MUST reject it
        // (or isolate the honest 5-clique) and finalize exact Gamma_e without halting!
        let cfg7 = BeaconConfig::bft(7).unwrap();
        let epoch7 = 911;
        let secrets7: Vec<u128> = (0..7).map(|_| random_nonzero_field_elem()).collect();
        let expected_gamma7 = secrets7.iter().fold(0u128, |acc, &s| add_mod(acc, s));
        let (sk7, rk7) = make_pairwise_otp_matrix(&cfg7);
        let mut nodes7: Vec<VernamBeacon> = (0..7u32)
            .map(|id| VernamBeacon::new(cfg7, epoch7, id).unwrap())
            .collect();
        for d in 0..7 {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..7).map(|r| (r as u32, &sk7[d][r])).collect();
            let envs = nodes7[d]
                .generate_commit_envelopes_with_secret(secrets7[d], &refs)
                .unwrap();
            for r in 0..7 {
                nodes7[r]
                    .receive_commit_envelope(&envs[r], &rk7[r][d])
                    .unwrap();
            }
        }
        for n in &mut nodes7 {
            n.lock_commit_phase().unwrap();
        }
        // V6 hands V5 a forged share_y with 100% valid dealer-forged IC-MACs for all 7 verifiers!
        let mut forged_v5 = nodes7[5].generate_recovery_share(6).unwrap();
        let fake_y5 = add_mod(forged_v5.share_y, 42_424);
        forged_v5.share_y = fake_y5;
        forged_v5.row_poly[0] = fake_y5;
        for v in 0..7u32 {
            let vk = &nodes7[6].local_dealer_ic_keys[&(5, v)];
            forged_v5.ic_tags[v as usize] = add_mod(mul_mod(vk.r, fake_y5), vk.a1);
        }
        for h in 0..5 {
            assert!(
                !nodes7[h].receive_recovery_share(&forged_v5).unwrap(),
                "C-09: bivariate symmetry check MUST reject V5's forged RecoveryShare even with valid IC-MACs"
            );
        }
        // Honest V0..V4 exchange non-dealer recovery shares + honest reveals -> finalize without halt!
        for d in 0..7u32 {
            let recs: Vec<RecoveryShare> = (0..5)
                .filter(|&h| h as u32 != d)
                .map(|h| nodes7[h].generate_recovery_share(d).unwrap())
                .collect();
            for h in 0..5 {
                for rec in &recs {
                    assert!(nodes7[h].receive_recovery_share(rec).unwrap());
                }
            }
        }
        let revs7: Vec<SecretReveal> = (0..5).map(|h| nodes7[h].generate_reveal().unwrap()).collect();
        for h in 0..5 {
            for r in &revs7 {
                assert!(nodes7[h].receive_reveal(r).unwrap());
            }
            let out = nodes7[h].finalize_epoch().unwrap();
            assert_eq!(out.gamma, expected_gamma7);
        }
    }

    #[test]
    fn test_c05_n7_byzantine_dealer_plus_partner_forged_bivariate_row_cannot_grind_or_split() {
        // C-05: On N = 7, f = 2, t = 3 (degree d = 2), quorum = 5:
        // Coalition = Byzantine dealer V1 + Byzantine partner V0 (lowest ID = 0!).
        // Honest validators = {V2, V3, V4, V5, V6}.
        // V1 + V0 interpolate a forged degree-2 row polynomial g*_0(y) passing through (0, y*_0)
        // AND matching honest V2 and V3's cross-points (g_2(x_0), g_3(x_0)), with valid dealer-forged
        // IC-MACs for every verifier! Because d = f = 2, g*_0(y) can match AT MOST 2 honest nodes
        // ({V0, V2, V3} = size 3 < quorum 5), while honest {V2..V6} form the unique maximal clique
        // of size 5 -> ALL 5 honest nodes agree on the exact unbiasable expected_gamma!
        let cfg = BeaconConfig::bft(7).unwrap();
        assert_eq!(cfg.threshold, 3);
        assert_eq!(cfg.max_faults, 2);
        assert_eq!(cfg.quorum(), 5);
        // Also prove BeaconConfig::new rejects the old vulnerable (t=5, N=7) config!
        assert!(BeaconConfig::new(5, 7).is_err());

        let epoch = 950;
        let secrets: Vec<u128> = (0..7).map(|_| random_nonzero_field_elem()).collect();
        let expected_gamma = secrets.iter().fold(0u128, |acc, &s| add_mod(acc, s));
        let (sk, rk) = make_pairwise_otp_matrix(&cfg);
        let mut nodes: Vec<VernamBeacon> = (0..7u32)
            .map(|id| VernamBeacon::new(cfg, epoch, id).unwrap())
            .collect();
        run_honest_commit_phase(&mut nodes, &secrets, &sk, &rk);

        // Construct V0's forged degree-2 row g*_0(y) matching (0, y*_0), (x_2, g_2(x_0)), (x_3, g_3(x_0))
        // with y*_0 != true y_0 and valid V1-forged IC-MAC tags for all 7 verifiers!
        let true_y0 = nodes[0].received_shares[&1].share_value();
        let fake_y0 = add_mod(true_y0, 0x1337_CAFEu128);
        let x2 = validator_eval_x(2); // 3
        let x3 = validator_eval_x(3); // 4
        let g2_at_x0 = nodes[2].received_shares[&1].eval_at_peer(0);
        let g3_at_x0 = nodes[3].received_shares[&1].eval_at_peer(0);
        // Solve g*(y) = c0 + c1*y + c2*y^2 with c0 = fake_y0, g*(x2) = g2_at_x0, g*(x3) = g3_at_x0:
        // d2 = (g2_at_x0 - c0) / x2 = c1 + c2*x2
        // d3 = (g3_at_x0 - c0) / x3 = c1 + c2*x3
        let d2 = mul_mod(sub_mod(g2_at_x0, fake_y0), try_inv_mod(x2).unwrap());
        let d3 = mul_mod(sub_mod(g3_at_x0, fake_y0), try_inv_mod(x3).unwrap());
        let c2 = mul_mod(sub_mod(d3, d2), try_inv_mod(sub_mod(x3, x2)).unwrap());
        let c1 = sub_mod(d2, mul_mod(c2, x2));
        let forged_row = vec![fake_y0, c1, c2];
        assert_eq!(eval_poly(&forged_row, 0), fake_y0);
        assert_eq!(eval_poly(&forged_row, x2), g2_at_x0);
        assert_eq!(eval_poly(&forged_row, x3), g3_at_x0);

        let mut forged_tags = Vec::with_capacity(7);
        for v in 0..7u32 {
            let vk = &nodes[1].local_dealer_ic_keys[&(0, v)];
            forged_tags.push(add_mod(mul_mod(vk.r, fake_y0), vk.a1));
        }
        let mut forged_peer_tags = Vec::with_capacity(7);
        for v in 0..7u32 {
            let (cw_r, cw_mask) = nodes[0].outbound_pairwise_auth[&v];
            forged_peer_tags.push(compute_recovery_share_auth_tag(
                cw_r,
                cw_mask,
                epoch,
                1,
                0,
                v,
                fake_y0,
                &forged_row,
                &forged_tags,
            ));
        }
        let forged_rec_v0 = RecoveryShare {
            epoch,
            dealer_id: 1,
            holder_id: 0,
            share_y: fake_y0,
            row_poly: forged_row,
            ic_tags: forged_tags,
            peer_auth_tags: forged_peer_tags,
            sig: None,
        };

        // Honest V2, V3 actually accept V0's forged share individually (cross-point matches!),
        // while honest V4, V5, V6 reject it!
        assert!(nodes[2].receive_recovery_share(&forged_rec_v0).unwrap());
        assert!(nodes[3].receive_recovery_share(&forged_rec_v0).unwrap());
        assert!(!nodes[4].receive_recovery_share(&forged_rec_v0).unwrap());
        assert!(!nodes[5].receive_recovery_share(&forged_rec_v0).unwrap());
        assert!(!nodes[6].receive_recovery_share(&forged_rec_v0).unwrap());

        // Honest {V2..V6} exchange their true recovery shares for all dealers (V0 & V1 abort reveal).
        exchange_committee_recovery_shares(
            &mut nodes,
            &[0, 1, 2, 3, 4, 5, 6],
            &[2, 3, 4, 5, 6],
            &[2, 3, 4, 5, 6],
        );
        let honest_revs: Vec<SecretReveal> = (2..7)
            .map(|h| nodes[h].generate_reveal().unwrap())
            .collect();
        for h in 2..7 {
            for r in &honest_revs {
                assert!(nodes[h].receive_reveal(r).unwrap());
            }
            let out = nodes[h]
                .finalize_epoch()
                .expect("C-05: honest nodes must isolate unique 5-clique and finalize");
            assert_eq!(
                out.gamma, expected_gamma,
                "C-05: honest V{h} must reconstruct exact unbiasable Gamma_e without grinding or split"
            );
            assert_eq!(out.reconstructed_validators, vec![0, 1]);
        }
    }

    #[test]
    fn test_c06_ic_mac_resolution_first_writer_poisoning_cannot_halt_beacon() {
        // C-06: On N = 4, f = 1, Byzantine V3 files bogus InvalidIcMac complaints against ALL 3
        // honest dealers {0, 1, 2} AND sends dummy IcMacResolution(vk_fake) + valid:false (and even
        // valid:true from accuser V3) BEFORE honest dealers' real IcMacResolution + honest holder's
        // valid:true vote arrive! All 3 honest dealers MUST stay qualified and never halt!
        let cfg = BeaconConfig::bft(4).unwrap();
        let epoch = 960;
        let secrets: Vec<u128> = (0..4).map(|_| random_nonzero_field_elem()).collect();
        let (sk, rk) = make_pairwise_otp_matrix(&cfg);
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(cfg, epoch, id).unwrap())
            .collect();
        for d in 0..4 {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk[d][r])).collect();
            let envs = nodes[d]
                .generate_commit_envelopes_with_secret(secrets[d], &refs)
                .unwrap();
            for r in 0..4 {
                nodes[r]
                    .receive_commit_envelope(&envs[r], &rk[r][d])
                    .unwrap();
            }
        }

        let (bkeys, bauth) = make_beacon_auth(4, 61);
        for dealer in 0..3u32 {
            let fake_complaint = CommitComplaint {
                epoch,
                dealer_id: dealer,
                accuser_id: 3,
                reason: ComplaintReason::InvalidIcMac {
                    holder_id: 1,
                    challenge_c: 1,
                    masked_m: 1,
                    masked_tag: 1,
                },
                sig: crate::safety_finality::ValidatorVoteSig {
                    validator_id: 3,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
            }
            .signed_with(&bkeys[3]);
            let dummy_res = IcMacResolution {
                epoch,
                dealer_id: dealer,
                holder_id: 1,
                accuser_id: 3,
                verifier_key: IcVerifierKey {
                    r: 42,
                    a1: 43,
                    a2: 44,
                },
                sig: crate::safety_finality::ValidatorVoteSig {
                    validator_id: dealer as u64,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
            };
            let mut poison_neg_vote = IcMacResolutionVote {
                epoch,
                dealer_id: dealer,
                holder_id: 1,
                accuser_id: 3,
                voter_id: 3,
                valid: false,
                sig: crate::safety_finality::ValidatorVoteSig {
                    validator_id: 3,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
            };
            poison_neg_vote.sig = bkeys[3].sign_message(&poison_neg_vote.sign_bytes(&dummy_res.verifier_key));
            let mut poison_accuser_pos_vote = IcMacResolutionVote {
                epoch,
                dealer_id: dealer,
                holder_id: 1,
                accuser_id: 3,
                voter_id: 3,
                valid: true,
                sig: crate::safety_finality::ValidatorVoteSig {
                    validator_id: 3,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
            };
            poison_accuser_pos_vote.sig =
                bkeys[3].sign_message(&poison_accuser_pos_vote.sign_bytes(&dummy_res.verifier_key));
            let real_res = nodes[dealer as usize]
                .generate_ic_mac_resolution(1, 3, &bkeys[dealer as usize])
                .unwrap();
            for node in &mut nodes {
                node.register_complaint(fake_complaint.clone(), &bauth).unwrap();
                // C-06: Unsigned fabricated `dummy_res` from Byzantine V3 MUST be rejected upfront!
                assert!(
                    node.register_ic_mac_resolution_vote(&dummy_res, poison_neg_vote.clone(), &bauth)
                        .is_err()
                );
                assert!(
                    node.register_ic_mac_resolution_vote(
                        &dummy_res,
                        poison_accuser_pos_vote.clone(),
                        &bauth,
                    )
                    .is_err()
                );
            }
            let holder_vote = nodes[1]
                .verify_ic_mac_resolution(&real_res, &bkeys[1], &bauth)
                .unwrap();
            assert!(holder_vote.valid);
            for node in &mut nodes {
                node.register_ic_mac_resolution_vote(&real_res, holder_vote.clone(), &bauth)
                    .unwrap();
            }
        }

        for h in 0..3 {
            let qualified = nodes[h]
                .lock_commit_phase()
                .expect("C-06: first-writer IC-MAC poisoning MUST NOT halt beacon");
            assert_eq!(
                qualified,
                vec![0, 1, 2, 3],
                "C-06: all honest dealers must stay qualified despite Byzantine first-writer poisoning"
            );
        }
    }

    #[test]
    fn test_c10_c11_c12_zero_leak_pairwise_resolution_no_complaint_halt_and_auth_enforcement() {
        // Unified regression for C-10, C-11, and C-12 on N = 4, f = 1, t = 2:
        // 1. C-12: Spoofed unauthenticated CommitComplaint, ResolutionVote, IcMacResolutionVote,
        //    and PairwiseConsistencyCheck MUST be rejected BEFORE mutating any state or voters_seen!
        // 2. C-10: Byzantine V3 sends bogus PairwiseConsistencyChecks to honest V0 and V1 for EVERY
        //    honest dealer (V0, V1, V2). Honest dealers resolve via single cross-point scalar ONLY
        //    (public_resolved_shares stays EMPTY -> 0 bits of g_V0(y) or g_V1(y) leaked!).
        // 3. C-11: Byzantine V3 ALSO sends bogus IcResponses to f + 1 = 2 honest verifiers (V0, V1)
        //    for every honest dealer (causing 2 > f = 1 complaints per dealer!). Because disputes
        //    resolve cleanly, ALL honest dealers {0, 1, 2} stay QUALIFIED (ZERO beacon halt!).
        let config = BeaconConfig::bft(4).unwrap();
        let epoch = 1010;
        let secrets: Vec<u128> = (0..4).map(|_| random_nonzero_field_elem()).collect();
        let (sk, rk) = make_pairwise_otp_matrix(&config);
        let (bkeys, bauth) = make_beacon_auth(4, 77);
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();

        let mut all_envs = Vec::with_capacity(4);
        for d in 0..4 {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk[d][r])).collect();
            all_envs.push(
                nodes[d]
                    .generate_commit_envelopes_with_secret(secrets[d], &refs)
                    .unwrap(),
            );
        }
        for r in 0..4 {
            for d in 0..4 {
                nodes[r]
                    .receive_commit_envelope(&all_envs[d][r], &rk[r][d])
                    .unwrap();
            }
        }
        let re_sealed_auth = nodes[0].inbound_pairwise_auth[&3];
        nodes[3].outbound_pairwise_auth.insert(0, re_sealed_auth);

        // C-12: Spoofed unauthenticated CommitComplaint claiming accuser_id = 0 MUST fail!
        let spoofed_c = CommitComplaint {
            epoch,
            dealer_id: 1,
            accuser_id: 0,
            reason: ComplaintReason::InvalidEnvelopeMac,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 0,
                ots_sig_bytes: vec![0xDE; 64],
                uss_tag: None,
            },
        };
        assert!(nodes[2].register_complaint(spoofed_c, &bauth).is_err());

        // C-12: Spoofed first-writer ResolutionVote claiming voter_id = 0 MUST fail without poisoning voters_seen!
        let fake_res = DealerResolution {
            epoch,
            dealer_id: 0,
            target_id: 3,
            row_poly: vec![1, 2],
            reveal_commitment: [0u8; 32],
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 0,
                ots_sig_bytes: vec![0xBB; 64],
                uss_tag: None,
            },
        };
        let spoofed_rv = ResolutionVote {
            epoch,
            dealer_id: 0,
            target_id: 3,
            voter_id: 0,
            valid: true,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 0,
                ots_sig_bytes: vec![0xAD; 64],
                uss_tag: None,
            },
        };
        assert!(nodes[2].register_resolution_vote(&fake_res, spoofed_rv, &bauth).is_err());
        assert!(nodes[2].resolution_voters.is_empty());

        // C-10 & C-11: Byzantine V3 sends legitimately-authenticated bogus PairwiseConsistencyChecks
        // AND bogus IcResponses to f + 1 = 2 honest verifiers (V0 and V1) for EVERY honest dealer!
        let all_challenges: Vec<Vec<IcChallenge>> = nodes
            .iter_mut()
            .map(|n| n.generate_ic_challenges())
            .collect();
        for d in 0..3u32 {
            for target_v in [0usize, 1usize] {
                let bogus_eval = 123_456_789u128;
                let (pw_r, pw_mask) = nodes[3].outbound_pairwise_auth[&(target_v as u32)];
                let pw_tag = compute_pairwise_check_tag(
                    pw_r,
                    pw_mask,
                    epoch,
                    d,
                    3,
                    target_v as u32,
                    bogus_eval,
                );
                let bogus_pw = PairwiseConsistencyCheck {
                    epoch,
                    dealer_id: d,
                    from_id: 3,
                    to_id: target_v as u32,
                    eval_point: bogus_eval,
                    auth_tag: pw_tag,
                };
                assert!(!nodes[target_v].verify_pairwise_check(&bogus_pw).unwrap());
                // Also send authenticated garbage IcResponse from holder V3 to verifier target_v!
                let ch = all_challenges[target_v]
                    .iter()
                    .find(|c| c.dealer_id == d && c.holder_id == 3)
                    .unwrap();
                let ic_tag = compute_ic_response_tag(
                    pw_r,
                    pw_mask,
                    epoch,
                    d,
                    3,
                    ch.verifier_id,
                    0,
                    0,
                );
                let bogus_ic = IcResponse {
                    epoch,
                    dealer_id: d,
                    holder_id: 3,
                    verifier_id: ch.verifier_id,
                    masked_m: 0,
                    masked_tag: 0,
                    auth_tag: ic_tag,
                };
                assert!(!nodes[target_v].verify_ic_response(&bogus_ic).unwrap());
            }
        }

        // Broadcast all signed complaints from V0 and V1 (2 = f + 1 complaints against every honest dealer!).
        let mut all_complaints = Vec::new();
        for v in [0usize, 1usize] {
            all_complaints.extend(nodes[v].sign_local_complaints(&bkeys[v]));
        }
        for node in &mut nodes {
            for c in &all_complaints {
                node.register_complaint(c.clone(), &bauth).unwrap();
            }
        }

        // Honest dealers (0, 1, 2) resolve EVERY PairwiseMismatch with ONLY the single cross-point
        // scalar (C-10: NEVER revealing g_V0 or g_V1!) and EVERY InvalidIcMac with blinded IcMacResolution!
        for d in 0..3u32 {
            for target_v in [0u32, 1u32] {
                let pw_res = nodes[d as usize]
                    .generate_pairwise_resolution(target_v, 3, &bkeys[d as usize])
                    .unwrap();
                let acc_vote = nodes[target_v as usize]
                    .verify_pairwise_resolution(&pw_res, &bkeys[target_v as usize], &bauth)
                    .unwrap();
                assert!(acc_vote.valid, "honest accuser must confirm honest dealer's cross_point");
                for node in &mut nodes {
                    node.register_pairwise_resolution_vote(&pw_res, acc_vote.clone(), &bauth)
                        .unwrap();
                }

                let ic_res = nodes[d as usize]
                    .generate_ic_mac_resolution(3, target_v, &bkeys[d as usize])
                    .unwrap();
                let ic_acc_vote = nodes[target_v as usize]
                    .verify_ic_mac_resolution(&ic_res, &bkeys[target_v as usize], &bauth)
                    .unwrap();
                assert!(ic_acc_vote.valid, "honest verifier must confirm honest dealer's IcVerifierKey");
                for node in &mut nodes {
                    node.register_ic_mac_resolution_vote(&ic_res, ic_acc_vote.clone(), &bauth)
                        .unwrap();
                }
            }
            // CRIT-07 & CRIT-08: Because Byzantine V3 stayed silent on both PairwiseDisputeResolution
            // and IcMacResolution, honest dealer `d` escalates strictly on silent Byzantine V3's row
            // (0 bits of honest V0/V1/V2 rows are ever revealed!).
            let v3_row_res = nodes[d as usize].generate_complaint_resolution(3, &bkeys[d as usize]).unwrap();
            for voter in 0..3usize {
                let rvote = nodes[voter]
                    .verify_complaint_resolution(&v3_row_res, &bkeys[voter], &bauth)
                    .unwrap();
                assert!(rvote.valid);
                for node in &mut nodes {
                    node.register_resolution_vote(&v3_row_res, rvote.clone(), &bauth)
                        .unwrap();
                }
            }
        }

        // Lock Commit on all honest nodes:
        // - C-11: ALL honest dealers {0, 1, 2} stay QUALIFIED despite f + 1 = 2 complaints each!
        // - C-10: ZERO honest validator row polynomials (0, 1, 2) were ever disclosed (only Byzantine V3's row)!
        for h in 0..3 {
            let qualified = nodes[h]
                .lock_commit_phase()
                .expect("C-11: resolved pairwise & IC-MAC disputes from f+1 verifiers MUST NOT halt beacon");
            assert!(qualified.contains(&0) && qualified.contains(&1) && qualified.contains(&2));
            for &(_dealer, target) in nodes[h].public_resolved_shares.keys() {
                assert_eq!(
                    target, 3,
                    "C-10: ZERO honest row polynomials may be revealed during Commit pairwise/IC-MAC resolution"
                );
            }
        }
    }

    #[test]
    fn test_crit07_single_byzantine_dealer_pairwise_equivocation_cannot_halt_beacon() {
        // CRIT-07 adversarial regression (N = 4, f = 1, t = 2):
        // Single Byzantine dealer D = 3 deals mutually inconsistent rows to honest V0, V1, V2,
        // then equivocates PairwiseDisputeResolution (sending res_A matching V0 to V0, and res_B
        // matching V1 to V1) so V0 confirms res_A and V1 confirms res_B.
        // MUST disqualify D = 3 across all honest nodes and finalize Gamma_e cleanly!
        let config = BeaconConfig::bft(4).unwrap();
        let epoch = 1011;
        let secrets = vec![101u128, 202, 303, 404];
        let (sk, mut rk) = make_pairwise_otp_matrix(&config);
        let (bkeys, bauth) = make_beacon_auth(4, 88);
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();

        let mut all_envs = Vec::with_capacity(4);
        for d in 0..4 {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk[d][r])).collect();
            all_envs.push(
                nodes[d]
                    .generate_commit_envelopes_with_secret(secrets[d], &refs)
                    .unwrap(),
            );
        }

        // Byzantine D = 3 corrupts EVERY honest validator's row differently so g_i(x_j) != g_j(x_i).
        for (target, delta) in [(0usize, 111u128), (1usize, 222u128), (2usize, 333u128)] {
            let mut plain = all_envs[3][target].open(&rk[target][3]).unwrap();
            let mut rec = SecretShareRecord::decode(epoch, 3, target as u32, &config, &plain).unwrap();
            zeroize_slice(&mut plain);
            rec.row_poly[0] = add_mod(rec.row_poly[0], delta);
            let mut bytes = rec.encode();
            let (fsk, frk) = OtpChannelKey::generate_pair_for_config(&config);
            all_envs[3][target] =
                ShareEnvelope::seal_once(epoch, 3, target as u32, &bytes, fsk).unwrap();
            rk[target][3] = frk;
            zeroize_slice(&mut bytes);
        }

        for r in 0..4 {
            for d in 0..4 {
                nodes[r]
                    .receive_commit_envelope(&all_envs[d][r], &rk[r][d])
                    .unwrap();
            }
        }
        let re_sealed_auth = nodes[0].inbound_pairwise_auth[&3];
        nodes[3].outbound_pairwise_auth.insert(0, re_sealed_auth);
        for target in [0u32, 1u32, 2u32] {
            let auth = nodes[target as usize].inbound_pairwise_auth[&3];
            nodes[3].outbound_pairwise_auth.insert(target, auth);
        }

        // Honest nodes run pairwise checks -> detect mismatches against D = 3 and complain!
        let checks: Vec<Vec<PairwiseConsistencyCheck>> =
            nodes.iter().map(|n| n.generate_pairwise_checks()).collect();
        for ch_list in &checks {
            for ch in ch_list {
                let _ = nodes[ch.to_id as usize].verify_pairwise_check(ch).unwrap();
            }
        }
        let mut complaints = Vec::new();
        for h in 0..3 {
            complaints.extend(nodes[h].sign_local_complaints(&bkeys[h]));
        }
        for node in &mut nodes {
            for c in &complaints {
                node.register_complaint(c.clone(), &bauth).unwrap();
            }
        }

        // D = 3 attempts the CRIT-07 equivocation attack on every honest pair (a, p):
        // Sends res_a with g_a(x_p) to `a` and res_p with g_p(x_a) to `p`, plus tries both
        // vote orderings (including positive votes first followed by negative votes).
        let disputes: Vec<(u32, u32)> = nodes[0]
            .pairwise_disputes
            .iter()
            .filter(|&&(d, _, _)| d == 3)
            .map(|&(_, a, p)| (a, p))
            .collect();
        assert!(!disputes.is_empty());
        for (a, p) in disputes {
            let ca = nodes[a as usize].received_shares[&3].eval_at_peer(p);
            let cp = nodes[p as usize].received_shares[&3].eval_at_peer(a);
            assert_ne!(ca, cp);
            let res_a = PairwiseDisputeResolution {
                epoch,
                dealer_id: 3,
                accuser_id: a,
                peer_id: p,
                cross_point: ca,
                sig: crate::safety_finality::ValidatorVoteSig {
                    validator_id: 3,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
            }
            .signed_with(&bkeys[3]);
            let res_p = PairwiseDisputeResolution {
                epoch,
                dealer_id: 3,
                accuser_id: a,
                peer_id: p,
                cross_point: cp,
                sig: crate::safety_finality::ValidatorVoteSig {
                    validator_id: 3,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
            }
            .signed_with(&bkeys[3]);
            let vote_a_pos = nodes[a as usize]
                .verify_pairwise_resolution(&res_a, &bkeys[a as usize], &bauth)
                .unwrap();
            let vote_p_pos = nodes[p as usize]
                .verify_pairwise_resolution(&res_p, &bkeys[p as usize], &bauth)
                .unwrap();
            let vote_a_neg = nodes[a as usize]
                .verify_pairwise_resolution(&res_p, &bkeys[a as usize], &bauth)
                .unwrap();
            let vote_p_neg = nodes[p as usize]
                .verify_pairwise_resolution(&res_a, &bkeys[p as usize], &bauth)
                .unwrap();
            assert!(vote_a_pos.valid && vote_p_pos.valid);
            assert!(!vote_a_neg.valid && !vote_p_neg.valid);
            for h in 0..3 {
                nodes[h]
                    .register_pairwise_resolution_vote(&res_a, vote_a_pos.clone(), &bauth)
                    .unwrap();
                nodes[h]
                    .register_pairwise_resolution_vote(&res_p, vote_p_pos.clone(), &bauth)
                    .unwrap();
                nodes[h]
                    .register_pairwise_resolution_vote(&res_p, vote_a_neg.clone(), &bauth)
                    .unwrap();
                nodes[h]
                    .register_pairwise_resolution_vote(&res_a, vote_p_neg.clone(), &bauth)
                    .unwrap();
            }
        }

        // Lock Commit on all honest nodes: D = 3 MUST be disqualified, honest {0, 1, 2} finalize!
        for h in 0..3 {
            let qualified = nodes[h].lock_commit_phase().unwrap();
            assert_eq!(qualified, vec![0, 1, 2], "CRIT-07: equivocating dealer D=3 must be disqualified");
        }
        let revs: Vec<SecretReveal> = (0..3).map(|h| nodes[h].generate_reveal().unwrap()).collect();
        exchange_committee_recovery_shares(&mut nodes, &[0, 1, 2], &[0, 1, 2], &[0, 1, 2]);
        let mut gammas = Vec::new();
        for h in 0..3 {
            for r in &revs {
                assert!(nodes[h].receive_reveal(r).unwrap());
            }
            gammas.push(nodes[h].finalize_epoch().unwrap().gamma);
        }
        assert_eq!(gammas[0], gammas[1]);
        assert_eq!(gammas[1], gammas[2]);
    }

    #[test]
    fn test_crit08_single_byzantine_dealer_fake_ic_vk_cannot_self_vindicate_or_split() {
        // CRIT-08 adversarial regression (N = 4, f = 1, t = 2):
        // Single Byzantine dealer D = 3 deals valid rows + valid holder tags to honest V0, V1, V2,
        // but gives honest V0 bogus `vk_fake` for holders V1 and V2. When V0 files InvalidIcMac,
        // D = 3 publishes `vk_fake`, getting `accuser_ok = true` from V0 while V1/V2 vote `false`.
        // MUST disqualify D = 3 across all honest nodes (no consensus split, no Reveal halt!).
        let config = BeaconConfig::bft(4).unwrap();
        let epoch = 1012;
        let secrets = vec![501u128, 602, 703, 804];
        let (sk, mut rk) = make_pairwise_otp_matrix(&config);
        let (bkeys, bauth) = make_beacon_auth(4, 99);
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();

        let mut all_envs = Vec::with_capacity(4);
        for d in 0..4 {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk[d][r])).collect();
            all_envs.push(
                nodes[d]
                    .generate_commit_envelopes_with_secret(secrets[d], &refs)
                    .unwrap(),
            );
        }

        // D = 3 corrupts V0's IcVerifierKeys for BOTH honest holders V1 and V2.
        let mut plain_v0 = all_envs[3][0].open(&rk[0][3]).unwrap();
        let mut rec_v0 = SecretShareRecord::decode(epoch, 3, 0, &config, &plain_v0).unwrap();
        zeroize_slice(&mut plain_v0);
        rec_v0.ic_verifier_keys[1].a1 = add_mod(rec_v0.ic_verifier_keys[1].a1, 7);
        rec_v0.ic_verifier_keys[2].a1 = add_mod(rec_v0.ic_verifier_keys[2].a1, 9);
        let vk_fake_1 = rec_v0.ic_verifier_keys[1].clone();
        let vk_fake_2 = rec_v0.ic_verifier_keys[2].clone();
        let mut bytes_v0 = rec_v0.encode();
        let (fsk, frk) = OtpChannelKey::generate_pair_for_config(&config);
        all_envs[3][0] = ShareEnvelope::seal_once(epoch, 3, 0, &bytes_v0, fsk).unwrap();
        rk[0][3] = frk;
        zeroize_slice(&mut bytes_v0);

        for r in 0..4 {
            for d in 0..4 {
                nodes[r]
                    .receive_commit_envelope(&all_envs[d][r], &rk[r][d])
                    .unwrap();
            }
        }
        let re_sealed_auth = nodes[0].inbound_pairwise_auth[&3];
        nodes[3].outbound_pairwise_auth.insert(0, re_sealed_auth);

        // Honest IC challenges & responses: V0 detects InvalidIcMac against D = 3 for holders 1 and 2.
        let challenges: Vec<Vec<IcChallenge>> =
            nodes.iter_mut().map(|n| n.generate_ic_challenges()).collect();
        for ch_list in &challenges {
            for ch in ch_list {
                if ch.holder_id < 3 && ch.verifier_id < 3 {
                    let resp = nodes[ch.holder_id as usize]
                        .answer_ic_challenge(ch)
                        .unwrap();
                    let _ = nodes[ch.verifier_id as usize]
                        .verify_ic_response(&resp)
                        .unwrap();
                }
            }
        }
        let complaints_v0 = nodes[0].sign_local_complaints(&bkeys[0]);
        assert!(complaints_v0.len() >= 2);
        for node in &mut nodes {
            for c in &complaints_v0 {
                node.register_complaint(c.clone(), &bauth).unwrap();
            }
        }

        // D = 3 attempts CRIT-08 self-vindication by publishing `vk_fake`!
        for (holder_id, vk_fake) in [(1u32, vk_fake_1), (2u32, vk_fake_2)] {
            let fake_res = IcMacResolution {
                epoch,
                dealer_id: 3,
                holder_id,
                accuser_id: 0,
                verifier_key: vk_fake,
                sig: crate::safety_finality::ValidatorVoteSig {
                    validator_id: 3,
                    ots_sig_bytes: Vec::new(),
                    uss_tag: None,
                },
            }
            .signed_with(&bkeys[3]);
            let acc_vote = nodes[0]
                .verify_ic_mac_resolution(&fake_res, &bkeys[0], &bauth)
                .unwrap();
            let holder_vote = nodes[holder_id as usize]
                .verify_ic_mac_resolution(&fake_res, &bkeys[holder_id as usize], &bauth)
                .unwrap();
            assert!(acc_vote.valid, "V0 sees vk_fake matching what D=3 sent");
            assert!(!holder_vote.valid, "honest holder rejects vk_fake");
            for h in 0..3 {
                nodes[h]
                    .register_ic_mac_resolution_vote(&fake_res, acc_vote.clone(), &bauth)
                    .unwrap();
                nodes[h]
                    .register_ic_mac_resolution_vote(&fake_res, holder_vote.clone(), &bauth)
                    .unwrap();
            }
        }

        // All honest nodes MUST agree to disqualify D = 3 and finalize identically!
        for h in 0..3 {
            let qualified = nodes[h].lock_commit_phase().unwrap();
            assert_eq!(
                qualified,
                vec![0, 1, 2],
                "CRIT-08: bogus vk_fake must NEVER self-vindicate Byzantine dealer D=3"
            );
        }
        let revs: Vec<SecretReveal> = (0..3).map(|h| nodes[h].generate_reveal().unwrap()).collect();
        exchange_committee_recovery_shares(&mut nodes, &[0, 1, 2], &[0, 1, 2], &[0, 1, 2]);
        let mut gammas = Vec::new();
        for h in 0..3 {
            for r in &revs {
                assert!(nodes[h].receive_reveal(r).unwrap());
            }
            gammas.push(nodes[h].finalize_epoch().unwrap().gamma);
        }
        assert_eq!(gammas[0], gammas[1]);
        assert_eq!(gammas[1], gammas[2]);
    }

    #[test]
    fn test_med09_single_use_otp_key_and_no_repeatable_commit_dealing() {
        let config = BeaconConfig::bft(4).unwrap();
        let (sk, rk) = OtpChannelKey::generate_pair(32);
        let env = ShareEnvelope::seal(1, 0, 1, &[0xAB; 32], &sk).unwrap();
        assert!(sk.is_consumed());
        // Reusing sender key MUST fail closed!
        assert!(matches!(
            ShareEnvelope::seal(1, 0, 1, &[0xCD; 32], &sk),
            Err(BeaconError::OtpKeyAlreadyConsumed {
                dealer: 0,
                recipient: 1
            })
        ));
        let pt = env.open(&rk).unwrap();
        assert_eq!(pt, vec![0xAB; 32]);
        assert!(rk.is_consumed());
        // Reusing receiver key MUST fail closed!
        assert!(matches!(
            env.open(&rk),
            Err(BeaconError::OtpKeyAlreadyConsumed {
                dealer: 0,
                recipient: 1
            })
        ));

        // Repeatable generate_commit_envelopes_with_secret MUST fail closed!
        let (sk1, _) = make_pairwise_otp_matrix(&config);
        let (sk2, _) = make_pairwise_otp_matrix(&config);
        let mut node = VernamBeacon::new(config, 55, 0).unwrap();
        let refs1: Vec<(u32, &OtpChannelKey)> = (0..4).map(|r| (r as u32, &sk1[0][r])).collect();
        let refs2: Vec<(u32, &OtpChannelKey)> = (0..4).map(|r| (r as u32, &sk2[0][r])).collect();
        assert!(node.generate_commit_envelopes_with_secret(123, &refs1).is_ok());
        assert!(matches!(
            node.generate_commit_envelopes_with_secret(456, &refs2),
            Err(BeaconError::DuplicateSubmission { validator_id: 0 })
        ));
        // Second key set was NOT consumed because repeatable dealing was rejected upfront!
        assert!(!sk2[0][0].is_consumed());
    }

    #[test]
    fn test_r9_c04_c05_c06_c07_h01_h02_m01_beacon_security_regressions() {
        let cfg = BeaconConfig::bft(4).unwrap();
        let epoch = 2026;
        let secrets = vec![1001u128, 2002, 3003, 4004];
        let expected_gamma = secrets.iter().fold(0u128, |acc, &s| add_mod(acc, s));
        let (sk, rk) = make_pairwise_otp_matrix(&cfg);
        let (bkeys, bauth) = make_beacon_auth(4, 123);
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(cfg, epoch, id).unwrap())
            .collect();

        let mut all_envs = Vec::with_capacity(4);
        for d in 0..4 {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk[d][r])).collect();
            all_envs.push(
                nodes[d]
                    .generate_commit_envelopes_with_secret(secrets[d], &refs)
                    .unwrap(),
            );
        }

        // H-02: Active network attacker injects a bogus ShareEnvelope with bad MAC BEFORE honest
        // dealer 0's real envelope arrives at V1 -> MUST NOT burn rk[1][0], and real envelope MUST
        // succeed and clear tentative InvalidEnvelopeMac complaint!
        let mut spoofed_env = all_envs[0][1].clone();
        spoofed_env.mac_tag[0] ^= 0xFF;
        assert!(matches!(
            nodes[1].receive_commit_envelope(&spoofed_env, &rk[1][0]),
            Err(BeaconError::MacVerificationFailed { .. })
        ));
        assert!(
            !rk[1][0].is_consumed(),
            "H-02: invalid CW-MAC must NOT consume single-use OtpChannelKey"
        );
        // Real envelope from dealer 0 succeeds cleanly on the unconsumed key!
        nodes[1]
            .receive_commit_envelope(&all_envs[0][1], &rk[1][0])
            .expect("H-02: honest envelope must open after spoofed packet");
        assert!(rk[1][0].is_consumed());
        assert!(
            nodes[1].local_complaints().is_empty(),
            "H-02: tentative InvalidEnvelopeMac complaint must clear once real envelope opens"
        );

        // Deliver remaining envelopes, EXCEPT corrupt dealer 3's envelope to honest V2 (testing H-01!).
        for r in 0..4 {
            for d in 0..4 {
                if r == 1 && d == 0 {
                    continue;
                }
                if r == 2 && d == 3 {
                    let mut bad_env = all_envs[3][2].clone();
                    bad_env.mac_tag[0] ^= 0x55;
                    assert!(nodes[2].receive_commit_envelope(&bad_env, &rk[2][3]).is_err());
                    continue;
                }
                nodes[r]
                    .receive_commit_envelope(&all_envs[d][r], &rk[r][d])
                    .unwrap();
            }
        }

        // C-04: Single-use + sender-authenticated `answer_ic_challenge`!
        let chs_v3 = nodes[3].generate_ic_challenges();
        let ch_d0_h1 = chs_v3
            .iter()
            .find(|c| c.dealer_id == 0 && c.holder_id == 1)
            .unwrap()
            .clone();
        // Spoofed challenge with bad auth_tag rejected BEFORE touching IcHolderTag.z!
        let mut spoofed_ch = ch_d0_h1.clone();
        spoofed_ch.auth_tag[0] ^= 0xFF;
        assert!(matches!(
            nodes[1].answer_ic_challenge(&spoofed_ch),
            Err(BeaconError::MacVerificationFailed { .. })
        ));
        // First genuine challenge succeeds and immediately consumes + zeroizes IcHolderTag.z!
        let resp1 = nodes[1].answer_ic_challenge(&ch_d0_h1).unwrap();
        assert!(nodes[3].verify_ic_response(&resp1).unwrap());
        // Second challenge c2 != c1 from same verifier MUST fail DuplicateSubmission (zero share leak)!
        let c2 = add_mod(ch_d0_h1.challenge_c, 1);
        let (cw_r, cw_mask) = nodes[3].outbound_pairwise_auth[&1];
        let ch2 = IcChallenge {
            epoch,
            dealer_id: 0,
            holder_id: 1,
            verifier_id: 3,
            challenge_c: c2,
            auth_tag: compute_ic_challenge_tag(cw_r, cw_mask, epoch, 0, 1, 3, c2),
        };
        assert!(matches!(
            nodes[1].answer_ic_challenge(&ch2),
            Err(BeaconError::DuplicateSubmission { validator_id: 3 })
        ));

        // M-01: Repeated invalid PairwiseConsistencyCheck messages MUST deduplicate local_complaints!
        let (pw_r, pw_mask) = nodes[3].outbound_pairwise_auth[&0];
        let bad_pw = PairwiseConsistencyCheck {
            epoch,
            dealer_id: 0,
            from_id: 3,
            to_id: 0,
            eval_point: 999_999,
            auth_tag: compute_pairwise_check_tag(pw_r, pw_mask, epoch, 0, 3, 0, 999_999),
        };
        for _ in 0..20 {
            assert!(!nodes[0].verify_pairwise_check(&bad_pw).unwrap());
        }
        assert_eq!(
            nodes[0].local_complaints().len(),
            1,
            "M-01: repeated invalid checks must not grow local_complaints unboundedly"
        );

        // C-07: Unsigned fabricated PairwiseDisputeResolution from Byzantine V3 MUST be rejected
        // (cannot poison 4-candidate cap or force honest peer row disclosure)!
        let fake_pw_res = PairwiseDisputeResolution {
            epoch,
            dealer_id: 0,
            accuser_id: 0,
            peer_id: 3,
            cross_point: 12_345,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 0,
                ots_sig_bytes: vec![0xAA; 64],
                uss_tag: None,
            },
        };
        let mut fake_pw_vote = PairwiseDisputeVote {
            epoch,
            dealer_id: 0,
            accuser_id: 0,
            peer_id: 3,
            voter_id: 3,
            valid: false,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 3,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        fake_pw_vote.sig = bkeys[3].sign_message(&fake_pw_vote.sign_bytes(12_345));
        assert!(
            nodes[1]
                .register_pairwise_resolution_vote(&fake_pw_res, fake_pw_vote, &bauth)
                .is_err(),
            "C-07: unsigned/forged PairwiseDisputeResolution must be rejected"
        );

        // Resolve V0's pairwise dispute against D=0 (V3 silent -> escalate V3's row) AND V2's direct
        // complaint against D=3 (H-01: V2 has NO received_shares[3], only public_resolved_rows[(3,2)]!).
        let c_v0 = nodes[0].sign_local_complaints(&bkeys[0]);
        let c_v2 = nodes[2].sign_local_complaints(&bkeys[2]);
        for node in &mut nodes {
            for c in c_v0.iter().chain(c_v2.iter()) {
                node.register_complaint(c.clone(), &bauth).unwrap();
            }
        }
        // D=0 resolves pairwise dispute with signed cross_point + escalates silent V3's row.
        let pw_res_0 = nodes[0].generate_pairwise_resolution(0, 3, &bkeys[0]).unwrap();
        let pw_v0 = nodes[0]
            .verify_pairwise_resolution(&pw_res_0, &bkeys[0], &bauth)
            .unwrap();
        for node in &mut nodes {
            node.register_pairwise_resolution_vote(&pw_res_0, pw_v0.clone(), &bauth)
                .unwrap();
        }
        let d0_v3_row = nodes[0].generate_complaint_resolution(3, &bkeys[0]).unwrap();
        for voter in 0..3usize {
            let rv = nodes[voter]
                .verify_complaint_resolution(&d0_v3_row, &bkeys[voter], &bauth)
                .unwrap();
            for node in &mut nodes {
                node.register_resolution_vote(&d0_v3_row, rv.clone(), &bauth)
                    .unwrap();
            }
        }
        // D=3 resolves V2's direct InvalidEnvelopeMac complaint via DealerResolution(3, 2, row_2).
        let d3_v2_row = nodes[3].generate_complaint_resolution(2, &bkeys[3]).unwrap();
        for voter in [0usize, 1, 3] {
            let rv = nodes[voter]
                .verify_complaint_resolution(&d3_v2_row, &bkeys[voter], &bauth)
                .unwrap();
            assert!(rv.valid);
            for node in &mut nodes {
                node.register_resolution_vote(&d3_v2_row, rv.clone(), &bauth)
                    .unwrap();
            }
        }

        // Lock Commit on all honest nodes V0, V1, V2!
        for h in 0..3 {
            let q = nodes[h].lock_commit_phase().unwrap();
            assert_eq!(q, vec![0, 1, 2, 3]);
        }
        assert!(
            !nodes[2].received_shares.contains_key(&3),
            "H-01 setup: V2 has no private received_shares[3], only public_resolved_rows[(3,2)]"
        );

        // C-05: Byzantine dealer 3 tries to spoof a RecoveryShare claiming holder_id = 0 (honest V0)
        // with forged row matching V1's cross-point and dealer-forged IC-MAC -> REJECTED because D=3
        // lacks V0->V1 pairwise channel auth AND cannot overwrite V0's verified recovery share!
        let honest_rec_v0_for_d3 = nodes[0].generate_recovery_share_signed(3, &bkeys[0]).unwrap();
        let mut spoofed_rec = honest_rec_v0_for_d3.clone();
        spoofed_rec.share_y = add_mod(spoofed_rec.share_y, 777);
        spoofed_rec.row_poly[0] = spoofed_rec.share_y;
        spoofed_rec.peer_auth_tags = vec![[0u8; 16]; 4];
        assert!(
            !nodes[1].receive_recovery_share(&spoofed_rec).unwrap(),
            "C-05: dealer-spoofed RecoveryShare under honest holder_id must be rejected"
        );
        assert!(
            nodes[1]
                .receive_recovery_share_verified(&spoofed_rec, &bauth)
                .is_err(),
            "C-05: tampered RecoveryShare must fail non-repudiable ValidatorVoteSig check"
        );
        // Accept honest V0's signed RecoveryShare, then prove conflicting overwrite is forbidden!
        assert!(
            nodes[1]
                .receive_recovery_share_verified(&honest_rec_v0_for_d3, &bauth)
                .unwrap()
        );
        let mut conflicting_same_holder = honest_rec_v0_for_d3.clone();
        conflicting_same_holder.share_y = add_mod(conflicting_same_holder.share_y, 1);
        conflicting_same_holder.row_poly[0] = conflicting_same_holder.share_y;
        assert!(
            !nodes[1].receive_recovery_share(&conflicting_same_holder).unwrap(),
            "C-05: conflicting RecoveryShare must NEVER overwrite already-verified share"
        );

        // H-01: Honest V0, V1, V2 exchange RecoveryShares for all dealers (D=3 aborts Reveal!).
        // Even V2 (whose Commit envelope from D=3 failed and was publicly resolved!) MUST accept
        // honest V0 and V1's RecoveryShares and finalize the EXACT SAME expected_gamma!
        for d in 0..4u32 {
            let recs: Vec<RecoveryShare> = (0..3)
                .map(|h| nodes[h].generate_recovery_share_signed(d, &bkeys[h]).unwrap())
                .collect();
            for h in 0..3 {
                for r in &recs {
                    assert!(
                        nodes[h].receive_recovery_share_verified(r, &bauth).unwrap(),
                        "H-01: honest V{h} (including publicly resolved V2) must accept signed RecoveryShare from holder {} for dealer {d}",
                        r.holder_id
                    );
                }
            }
        }
        let honest_revs: Vec<SecretReveal> = (0..3)
            .map(|h| nodes[h].generate_reveal_signed(&bkeys[h]).unwrap())
            .collect();
        for h in 0..3 {
            for rev in &honest_revs {
                assert!(nodes[h].receive_reveal_verified(rev, &bauth).unwrap());
            }
            let out = nodes[h]
                .finalize_epoch()
                .expect("H-01: all honest nodes including publicly resolved V2 must finalize!");
            assert_eq!(out.gamma, expected_gamma);
            assert_eq!(out.reconstructed_validators, vec![3]);
        }
    }

    #[test]
    fn test_r10_c01_c02_h01_h02_beacon_adversarial_regressions() {
        let cfg = BeaconConfig::bft(4).unwrap();
        let epoch = 4040;
        let (sk, rk) = make_pairwise_otp_matrix(&cfg);
        let (bkeys, bauth) = make_beacon_auth(4, 211);

        // 1. H-02: Oversized unauthenticated ShareEnvelope must return MacVerificationFailed (NOT
        //    permanent CorruptedPayload), preserve the single-use OTP key, and clear cleanly when
        //    the honest dealer's real envelope arrives!
        let mut nodes_h02: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(cfg, epoch, id).unwrap())
            .collect();
        let mut envs_h02 = Vec::new();
        for d in 0..4 {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk[d][r])).collect();
            envs_h02.push(
                nodes_h02[d]
                    .generate_commit_envelopes_with_secret(100 + d as u128, &refs)
                    .unwrap(),
            );
        }
        let oversized_fake = ShareEnvelope {
            epoch,
            dealer_id: 0,
            recipient_id: 1,
            ciphertext: vec![0xAAu8; cfg.share_payload_bytes() + 64],
            mac_tag: [0x11u8; 16],
            retransmit_auth_ct: None,
        };
        assert!(matches!(
            nodes_h02[1].receive_commit_envelope(&oversized_fake, &rk[1][0]),
            Err(BeaconError::MacVerificationFailed {
                dealer: 0,
                recipient: 1
            })
        ));
        assert!(!rk[1][0].is_consumed());
        nodes_h02[1]
            .receive_commit_envelope(&envs_h02[0][1], &rk[1][0])
            .expect("H-02: honest envelope must open after oversized spoofed packet");
        assert!(
            nodes_h02[1].local_complaints().is_empty(),
            "H-02: oversized unauthenticated packet must not leave permanent CorruptedPayload"
        );

        // 2. C-01: Byzantine dealer 3 signs conflicting cross-points for ordered (3, 0, 1) and
        //    (3, 1, 0) -> canonical unordered pair key MUST detect equivocation and disqualify 3!
        let (sk2, rk2) = make_pairwise_otp_matrix(&cfg);
        let mut nodes_c01: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(cfg, epoch + 1, id).unwrap())
            .collect();
        let mut envs_c01 = Vec::new();
        for d in 0..4 {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk2[d][r])).collect();
            envs_c01.push(
                nodes_c01[d]
                    .generate_commit_envelopes_with_secret(200 + d as u128, &refs)
                    .unwrap(),
            );
        }
        for r in 0..4 {
            for d in 0..4 {
                nodes_c01[r]
                    .receive_commit_envelope(&envs_c01[d][r], &rk2[r][d])
                    .unwrap();
            }
        }
        let cp_a = PairwiseDisputeResolution {
            epoch: epoch + 1,
            dealer_id: 3,
            accuser_id: 0,
            peer_id: 1,
            cross_point: 11_111,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 3,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        }
        .signed_with(&bkeys[3]);
        let cp_b = PairwiseDisputeResolution {
            epoch: epoch + 1,
            dealer_id: 3,
            accuser_id: 1,
            peer_id: 0,
            cross_point: 22_222,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 3,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        }
        .signed_with(&bkeys[3]);
        let mut v_a = PairwiseDisputeVote {
            epoch: epoch + 1,
            dealer_id: 3,
            accuser_id: 0,
            peer_id: 1,
            voter_id: 0,
            valid: false,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 0,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        v_a.sig = bkeys[0].sign_message(&v_a.sign_bytes(cp_a.cross_point));
        let mut v_b = PairwiseDisputeVote {
            epoch: epoch + 1,
            dealer_id: 3,
            accuser_id: 1,
            peer_id: 0,
            voter_id: 1,
            valid: false,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 1,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        v_b.sig = bkeys[1].sign_message(&v_b.sign_bytes(cp_b.cross_point));
        for h in 0..3 {
            nodes_c01[h]
                .register_pairwise_resolution_vote(&cp_a, v_a.clone(), &bauth)
                .unwrap();
            nodes_c01[h]
                .register_pairwise_resolution_vote(&cp_b, v_b.clone(), &bauth)
                .unwrap();
            let q = nodes_c01[h].lock_commit_phase().unwrap();
            assert_eq!(
                q,
                vec![0, 1, 2],
                "C-01: conflicting cross-points across (3,0,1) and (3,1,0) must disqualify dealer 3"
            );
        }

        // 3. C-02: Dealer 3 sends mismatched ic_verifier_keys[1] to honest V0, then signs unique
        //    real IcMacResolution confirmed by honest holder V1 (accuser V0 votes valid=false).
        //    ALL honest nodes V0, V1, V2 MUST agree on qualified_dealers (NO split-brain!) and
        //    finalize identical Gamma_e!
        let (sk3, mut rk3) = make_pairwise_otp_matrix(&cfg);
        let mut nodes_c02: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(cfg, epoch + 2, id).unwrap())
            .collect();
        let mut envs_c02 = Vec::new();
        for d in 0..4 {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk3[d][r])).collect();
            envs_c02.push(
                nodes_c02[d]
                    .generate_commit_envelopes_with_secret(300 + d as u128, &refs)
                    .unwrap(),
            );
        }
        // Corrupt only V0's ic_verifier_keys[1] inside dealer 3's envelope.
        let mut pt = envs_c02[3][0].open(&rk3[0][3]).unwrap();
        let mut rec = SecretShareRecord::decode(epoch + 2, 3, 0, &cfg, &pt).unwrap();
        zeroize_slice(&mut pt);
        rec.ic_verifier_keys[1].a1 = add_mod(rec.ic_verifier_keys[1].a1, 42);
        let mut encoded = rec.encode();
        let (fsk, frk) = OtpChannelKey::generate_pair_for_config(&cfg);
        envs_c02[3][0] = ShareEnvelope::seal_once(epoch + 2, 3, 0, &encoded, fsk).unwrap();
        rk3[0][3] = frk;
        zeroize_slice(&mut encoded);
        for r in 0..4 {
            for d in 0..4 {
                nodes_c02[r]
                    .receive_commit_envelope(&envs_c02[d][r], &rk3[r][d])
                    .unwrap();
            }
        }
        let chs_v0 = nodes_c02[0].generate_ic_challenges();
        let ch_3_1 = chs_v0
            .iter()
            .find(|c| c.dealer_id == 3 && c.holder_id == 1)
            .unwrap()
            .clone();
        let resp_1 = nodes_c02[1].answer_ic_challenge(&ch_3_1).unwrap();
        assert!(!nodes_c02[0].verify_ic_response(&resp_1).unwrap());
        let ic_c = nodes_c02[0]
            .local_complaints()
            .iter()
            .find(|c| c.dealer_id == 3 && matches!(c.reason, ComplaintReason::InvalidIcMac { holder_id: 1, .. }))
            .unwrap()
            .clone()
            .signed_with(&bkeys[0]);
        let ic_res = nodes_c02[3]
            .generate_ic_mac_resolution(1, 0, &bkeys[3])
            .unwrap();
        let h_vote = nodes_c02[1]
            .verify_ic_mac_resolution(&ic_res, &bkeys[1], &bauth)
            .unwrap();
        let a_vote = nodes_c02[0]
            .verify_ic_mac_resolution(&ic_res, &bkeys[0], &bauth)
            .unwrap();
        assert!(h_vote.valid);
        assert!(!a_vote.valid);
        for h in 0..3 {
            nodes_c02[h].register_complaint(ic_c.clone(), &bauth).unwrap();
            nodes_c02[h]
                .register_ic_mac_resolution_vote(&ic_res, h_vote.clone(), &bauth)
                .unwrap();
            nodes_c02[h]
                .register_ic_mac_resolution_vote(&ic_res, a_vote.clone(), &bauth)
                .unwrap();
        }
        let q0 = nodes_c02[0].lock_commit_phase().unwrap();
        let q1 = nodes_c02[1].lock_commit_phase().unwrap();
        let q2 = nodes_c02[2].lock_commit_phase().unwrap();
        assert_eq!(q0, q1, "C-02: V0 and V1 must NEVER split-brain on qualified_dealers");
        assert_eq!(q1, q2, "C-02: V1 and V2 must NEVER split-brain on qualified_dealers");
        assert_eq!(q0, vec![0, 1, 2, 3]);
        // Confirm V0 adopted holder-verified vk and accepts V1's recovery share for dealer 3!
        let rec_v1_d3 = nodes_c02[1].generate_recovery_share_signed(3, &bkeys[1]).unwrap();
        assert!(nodes_c02[0].receive_recovery_share_verified(&rec_v1_d3, &bauth).unwrap());
    }

    #[test]
    fn test_r11_h07_h08_l06_ic_response_auth_out_of_order_reveal_and_idempotent_challenges() {
        let cfg = BeaconConfig::bft(4).unwrap(); // N=4, f=1, quorum=3, threshold=2
        let epoch = 99u64;
        let (bkeys, bauth) = make_beacon_auth(4, 0x77);
        let (sk, rk) = make_pairwise_otp_matrix(&cfg);
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(cfg, epoch, id).unwrap())
            .collect();

        let all_envelopes: Vec<Vec<ShareEnvelope>> = (0..4)
            .map(|d| {
                let refs: Vec<(u32, &OtpChannelKey)> =
                    (0..4).map(|r| (r as u32, &sk[d][r])).collect();
                nodes[d]
                    .generate_commit_envelopes_with_secret(100 + d as u128, &refs)
                    .unwrap()
            })
            .collect();
        for d in 0..4 {
            for r in 0..4 {
                nodes[r]
                    .receive_commit_envelope(&all_envelopes[d][r], &rk[r][d])
                    .unwrap();
            }
        }
        // Pairwise consistency checks.
        let pw_all: Vec<Vec<PairwiseConsistencyCheck>> = nodes
            .iter()
            .map(|n| n.generate_pairwise_checks())
            .collect();
        for checks in &pw_all {
            for chk in checks {
                assert!(nodes[chk.to_id as usize].verify_pairwise_check(chk).unwrap());
            }
        }

        // L-06: Calling generate_ic_challenges() a second time MUST NOT overwrite sent_ic_challenges!
        let ch1 = nodes[0].generate_ic_challenges();
        let snapshot_challenges = nodes[0].sent_ic_challenges.clone();
        let ch2 = nodes[0].generate_ic_challenges();
        assert!(
            ch2.is_empty(),
            "L-06: repeated generate_ic_challenges must not re-issue/overwrite existing challenges"
        );
        assert_eq!(nodes[0].sent_ic_challenges, snapshot_challenges);

        // H-07: Spoofed unauthenticated IcResponse impersonating honest holder 1 for honest dealer 0
        // MUST be rejected with MacVerificationFailed and MUST NOT record an InvalidIcMac complaint!
        let spoofed_ic = IcResponse {
            epoch,
            dealer_id: 0,
            holder_id: 1,
            verifier_id: 0,
            masked_m: 0,
            masked_tag: 0,
            auth_tag: [0xEEu8; 16],
        };
        assert!(
            matches!(
                nodes[0].verify_ic_response(&spoofed_ic),
                Err(BeaconError::MacVerificationFailed { dealer: 1, recipient: 0 })
            ),
            "H-07: unauthenticated IcResponse must fail closed before recording complaint"
        );
        assert!(
            nodes[0].local_complaints().is_empty(),
            "H-07: spoofed IcResponse must NOT record InvalidIcMac complaint"
        );

        // Legitimate IC challenges & responses succeed.
        let mut all_ch = vec![ch1];
        for v in 1..4 {
            all_ch.push(nodes[v].generate_ic_challenges());
        }
        for chs in &all_ch {
            for ch in chs {
                let resp = nodes[ch.holder_id as usize].answer_ic_challenge(ch).unwrap();
                assert!(nodes[ch.verifier_id as usize].verify_ic_response(&resp).unwrap());
                // H-07: Once (dealer, holder) verified, a replayed/corrupted response even with
                // valid auth_tag from a compromised later message must NOT add a complaint!
                if ch.verifier_id == 0 && ch.dealer_id == 0 && ch.holder_id == 1 {
                    let (r, m) = nodes[1].outbound_pairwise_auth[&0];
                    let replay_tag = compute_ic_response_tag(r, m, epoch, 0, 1, 0, 0, 0);
                    let replay = IcResponse {
                        epoch,
                        dealer_id: 0,
                        holder_id: 1,
                        verifier_id: 0,
                        masked_m: 0,
                        masked_tag: 0,
                        auth_tag: replay_tag,
                    };
                    assert!(nodes[0].verify_ic_response(&replay).unwrap());
                    assert!(nodes[0].local_complaints().is_empty());
                }
            }
        }

        // Lock commit phase on all honest validators {0, 1, 2}.
        for v in 0..3 {
            let q = nodes[v].lock_commit_phase().unwrap();
            assert_eq!(q, vec![0, 1, 2, 3]);
        }

        // H-08: Honest dealers {0, 1, 2} broadcast SecretReveal BEFORE ANY RecoveryShares arrive,
        // while Byzantine validator 3 stays completely silent in Phase 2!
        let honest_reveals: Vec<SecretReveal> = (0..3)
            .map(|d| nodes[d].generate_reveal_signed(&bkeys[d]).unwrap())
            .collect();
        for v in 0..3 {
            for rev in &honest_reveals {
                // Buffered in pending_reveals while < min_required recovery points exist.
                let _ = nodes[v].receive_reveal_verified(rev, &bauth).unwrap();
            }
        }
        // Now honest validators {0, 1, 2} broadcast RecoveryShares for ALL qualified dealers {0..=3}
        // (Byzantine validator 3 stays silent).
        for d in 0..4u32 {
            for h in 0..3usize {
                let rs = nodes[h].generate_recovery_share_signed(d, &bkeys[h]).unwrap();
                for v in 0..3usize {
                    assert!(nodes[v].receive_recovery_share_verified(&rs, &bauth).unwrap());
                }
            }
        }
        // All 3 honest validators MUST promote buffered SecretReveals and finalize identically!
        let out0 = nodes[0].finalize_epoch().expect("H-08: V0 must finalize");
        let out1 = nodes[1].finalize_epoch().expect("H-08: V1 must finalize");
        let out2 = nodes[2].finalize_epoch().expect("H-08: V2 must finalize");
        assert_eq!(out0.gamma, out1.gamma);
        assert_eq!(out1.gamma, out2.gamma);
        assert_eq!(out0.qualified_validators, vec![0, 1, 2, 3]);
    }

    #[test]
    fn test_r12_c05_h07_m05_silent_withholding_reveal_squatting_and_retransmission_recovery() {
        let config = BeaconConfig::bft(4).unwrap();
        let epoch = 1205u64;
        let (bkeys, bauth) = make_beacon_auth(4, 105);

        // =====================================================================
        // 1. C-05: Byzantine dealer 3 deals valid Commit envelopes to {0, 2, 3}
        //    and silently omits honest validator 1.
        //    (a) Calling lock_commit_phase on V1 without complaining MUST fail
        //        closed instead of silently forking qualified_dealers / gamma.
        //    (b) Calling complain_missing_envelopes() on V1 and broadcasting
        //        disqualifies dealer 3 identically across ALL honest nodes {0,1,2}!
        // =====================================================================
        let secrets = [111u128, 222, 333, 444];
        let (sk, rk) = make_pairwise_otp_matrix(&config);
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();
        for d in 0..4usize {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk[d][r])).collect();
            let envs = nodes[d]
                .generate_commit_envelopes_with_secret(secrets[d], &refs)
                .unwrap();
            for (r, env) in envs.into_iter().enumerate() {
                if d == 3 && r == 1 {
                    // Byzantine dealer 3 silently withholds Commit envelope from honest V1!
                    continue;
                }
                nodes[r].receive_commit_envelope(&env, &rk[r][d]).unwrap();
            }
        }
        // (a) Before V1 complains, lock_commit_phase on V1 MUST fail closed (never fork!).
        assert!(
            matches!(
                nodes[1].lock_commit_phase(),
                Err(BeaconError::InsufficientShares { dealer: 3, .. })
            ),
            "C-05: V1 must fail closed instead of silently diverging qualified_dealers"
        );
        // (b) V1 emits signed MissingEnvelope complaint at Commit deadline and broadcasts.
        let missing_complaints = nodes[1].complain_missing_envelopes(&bkeys[1]).unwrap();
        assert_eq!(missing_complaints.len(), 1);
        assert_eq!(missing_complaints[0].dealer_id, 3);
        assert_eq!(missing_complaints[0].reason, ComplaintReason::MissingEnvelope);
        for h in 0..3 {
            for c in &missing_complaints {
                nodes[h].register_complaint(c.clone(), &bauth).unwrap();
            }
        }
        // Dealer 3 refuses to resolve -> ALL honest validators {0, 1, 2} disqualify dealer 3!
        for h in 0..3 {
            let q = nodes[h].lock_commit_phase().unwrap();
            assert_eq!(q, vec![0, 1, 2], "C-05: all honest nodes must agree on qualified_dealers");
        }
        exchange_committee_recovery_shares(&mut nodes, &[0, 1, 2], &[0, 1, 2], &[0, 1, 2]);
        let revs: Vec<SecretReveal> = (0..3)
            .map(|h| nodes[h].generate_reveal().unwrap())
            .collect();
        for h in 0..3 {
            for r in &revs {
                assert!(nodes[h].receive_reveal(r).unwrap());
            }
        }
        let g0 = nodes[0].finalize_epoch().unwrap();
        let g1 = nodes[1].finalize_epoch().unwrap();
        let g2 = nodes[2].finalize_epoch().unwrap();
        assert_eq!(g0.gamma, g1.gamma);
        assert_eq!(g1.gamma, g2.gamma);
        assert_eq!(g0.gamma, add_mod(add_mod(111, 222), 333));

        // =====================================================================
        // 2. H-07: Validator V2 obtained its share for dealer 0 via public
        //    DealerResolution (`inbound_pairwise_auth.get(&0)` is None).
        //    An unauthenticated forged SecretReveal MUST fail closed instead of
        //    squatting `pending_reveals[0]` and bricking `finalize_epoch()`.
        // =====================================================================
        let epoch_h07 = 1207u64;
        let (bkeys2, bauth2) = make_beacon_auth(4, 107);
        let (sk2, rk2) = make_pairwise_otp_matrix(&config);
        let mut nodes2: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch_h07, id).unwrap())
            .collect();
        for d in 0..4usize {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk2[d][r])).collect();
            let envs = nodes2[d]
                .generate_commit_envelopes_with_secret(secrets[d], &refs)
                .unwrap();
            for (r, env) in envs.into_iter().enumerate() {
                if d == 0 && r == 2 {
                    // Simulate V2 missing dealer 0's envelope so it resolves via public DealerResolution.
                    continue;
                }
                nodes2[r].receive_commit_envelope(&env, &rk2[r][d]).unwrap();
            }
        }
        let c_v2 = nodes2[2].complain_missing_envelopes(&bkeys2[2]).unwrap();
        for n in &mut nodes2 {
            for c in &c_v2 {
                n.register_complaint(c.clone(), &bauth2).unwrap();
            }
        }
        let res_d0_v2 = nodes2[0]
            .generate_complaint_resolution(2, &bkeys2[0])
            .unwrap();
        for voter in [0usize, 1, 3] {
            let rv = nodes2[voter]
                .verify_complaint_resolution(&res_d0_v2, &bkeys2[voter], &bauth2)
                .unwrap();
            assert!(rv.valid);
            for n in &mut nodes2 {
                n.register_resolution_vote(&res_d0_v2, rv.clone(), &bauth2)
                    .unwrap();
            }
        }
        for v in 0..3 {
            assert_eq!(nodes2[v].lock_commit_phase().unwrap(), vec![0, 1, 2, 3]);
        }
        assert!(!nodes2[2].inbound_pairwise_auth.contains_key(&0));
        // Attacker crafts bogus degree-1 polynomial g(x) != f_0(x) matching public y_2 = res_d0_v2.row_poly[0].
        let y2 = res_d0_v2.row_poly[0];
        let x2 = validator_eval_x(2);
        let bogus_slope = 999_999u128;
        let bogus_s0 = crate::field::sub_mod(y2, mul_mod(bogus_slope, x2));
        let forged_reveal = SecretReveal {
            epoch: epoch_h07,
            dealer_id: 0,
            univariate_poly: vec![bogus_s0, bogus_slope],
            peer_auth_tags: Vec::new(),
            sig: None,
        };
        assert!(
            matches!(
                nodes2[2].receive_reveal(&forged_reveal),
                Err(BeaconError::MacVerificationFailed { dealer: 0, recipient: 2 })
            ),
            "H-07: unauthenticated SecretReveal must fail closed when inbound_pairwise_auth is absent"
        );
        // Honest dealer 0's signed reveal succeeds via receive_reveal_verified, and V2 finalizes!
        let honest_rev0 = nodes2[0].generate_reveal_signed(&bkeys2[0]).unwrap();
        let _ = nodes2[2]
            .receive_reveal_verified(&honest_rev0, &bauth2)
            .unwrap();
        for d in 1..3usize {
            let rev = nodes2[d].generate_reveal_signed(&bkeys2[d]).unwrap();
            for v in 0..3usize {
                let _ = nodes2[v].receive_reveal_verified(&rev, &bauth2).unwrap();
            }
        }
        for v in 0..2usize {
            let _ = nodes2[v]
                .receive_reveal_verified(&honest_rev0, &bauth2)
                .unwrap();
        }
        for d in 0..4u32 {
            for h in 0..3usize {
                let rs = nodes2[h]
                    .generate_recovery_share_signed(d, &bkeys2[h])
                    .unwrap();
                for v in 0..3usize {
                    assert!(nodes2[v].receive_recovery_share_verified(&rs, &bauth2).unwrap());
                }
            }
        }
        let out2_0 = nodes2[0].finalize_epoch().unwrap();
        let out2_1 = nodes2[1].finalize_epoch().unwrap();
        let out2_2 = nodes2[2].finalize_epoch().unwrap();
        assert_eq!(out2_0.gamma, out2_1.gamma);
        assert_eq!(out2_1.gamma, out2_2.gamma);

        // =====================================================================
        // 3. M-05: Honest dealer 0's initial envelope to honest V1 is corrupted
        //    in transit AND Byzantine V3 completely abstains from voting.
        //    Honest dealer 0 retransmits under a fresh OtpChannelKey, V1 opens
        //    it and broadcasts ComplaintWithdrawal -> ALL honest nodes qualify
        //    dealer 0 with ZERO Byzantine votes and ZERO public share leakage!
        // =====================================================================
        let epoch_m05 = 1208u64;
        let (bkeys3, bauth3) = make_beacon_auth(4, 108);
        let (sk3, rk3) = make_pairwise_otp_matrix(&config);
        let mut nodes3: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch_m05, id).unwrap())
            .collect();
        for d in 0..4usize {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk3[d][r])).collect();
            let envs = nodes3[d]
                .generate_commit_envelopes_with_secret(secrets[d], &refs)
                .unwrap();
            for (r, mut env) in envs.into_iter().enumerate() {
                if d == 0 && r == 1 {
                    // Corrupt initial envelope MAC in transit!
                    env.mac_tag[0] ^= 0xFF;
                    assert!(nodes3[r].receive_commit_envelope(&env, &rk3[r][d]).is_err());
                    continue;
                }
                nodes3[r].receive_commit_envelope(&env, &rk3[r][d]).unwrap();
            }
        }
        // V1 broadcasts its direct complaint against honest dealer 0.
        let c_v1 = nodes3[1].sign_local_complaints(&bkeys3[1]);
        assert_eq!(c_v1.len(), 1);
        for h in 0..3 {
            nodes3[h].register_complaint(c_v1[0].clone(), &bauth3).unwrap();
        }
        // Byzantine V3 abstains completely! Honest dealer 0 retransmits privately to honest V1.
        let (fresh_sk, fresh_rk) = OtpChannelKey::generate_pair_for_config(&config);
        let retrans_env = nodes3[0].retransmit_commit_envelope(1, &fresh_sk).unwrap();
        nodes3[1]
            .receive_commit_envelope(&retrans_env, &fresh_rk)
            .unwrap();
        let withdrawal = nodes3[1]
            .generate_complaint_withdrawal(0, &bkeys3[1])
            .unwrap();
        for h in 0..3 {
            nodes3[h]
                .register_complaint_withdrawal(&withdrawal, &bauth3)
                .unwrap();
        }
        // All 3 honest nodes qualify dealer 0 with 0 Byzantine votes and 0 public shares leaked!
        for h in 0..3 {
            let q = nodes3[h].lock_commit_phase().unwrap();
            assert_eq!(q, vec![0, 1, 2, 3]);
            assert!(nodes3[h].public_resolved_shares.is_empty());
        }
    }

    /// HIGH-20 + MED-14 adversarial regression test:
    /// 1. HIGH-20: Honest dealer `V0` calls `retransmit_commit_envelope` for `V1` under a fresh
    ///    key, while the delayed original envelope arrives FIRST at `V1` (pinning the initial
    ///    `inbound_pairwise_auth` and rejecting retransmission as `DuplicateSubmission`).
    ///    - `V0` preserves its initial `outbound_pairwise_auth[1]`, so Commit-phase pairwise auth
    ///      stays synchronized!
    ///    - Furthermore, even if pairwise tags on a WOTS+-signed `SecretReveal` or `RecoveryShare`
    ///      are mismatched/corrupted, a verified non-repudiable `ValidatorVoteSig` is sufficient,
    ///      so `V1` accepts `V0`'s reveal/recovery shares and `finalize_epoch` succeeds under
    ///      `f = 1` withholding!
    /// 2. MED-14: `AutonomousEpochClock::try_on_block_finalized` (and `on_block_finalized`) MUST
    ///    fail closed without mutating epoch/stage when crossing an epoch boundary while
    ///    `stage != EpochPipelineStage::Idle` or when skipping an epoch (`new_epoch > current + 1`).
    #[test]
    fn test_high20_med14_retransmit_auth_preservation_wots_phase2_and_epoch_clock_fail_closed() {
        // --- Part 1: HIGH-20 ---
        let config = BeaconConfig::bft(4).unwrap();
        let epoch = 2020u64;
        let (bkeys, bauth) = make_beacon_auth(4, 220);
        let (sk, rk) = make_pairwise_otp_matrix(&config);
        let secrets = [111u128, 222, 333, 444];
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();

        let mut saved_env_0_to_1 = None;
        for d in 0..4usize {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk[d][r])).collect();
            let envs = nodes[d]
                .generate_commit_envelopes_with_secret(secrets[d], &refs)
                .unwrap();
            for (r, env) in envs.into_iter().enumerate() {
                if d == 0 && r == 1 {
                    // Delay V0 -> V1's original envelope until after V0 retransmits!
                    saved_env_0_to_1 = Some(env);
                    continue;
                }
                nodes[r].receive_commit_envelope(&env, &rk[r][d]).unwrap();
            }
        }

        // V0 retransmits under a fresh key BEFORE delayed original arrives at V1.
        let initial_out_auth = nodes[0].outbound_pairwise_auth[&1];
        let (fresh_sk, fresh_rk) = OtpChannelKey::generate_pair_for_config(&config);
        let retrans_env = nodes[0].retransmit_commit_envelope(1, &fresh_sk).unwrap();
        assert_eq!(
            nodes[0].outbound_pairwise_auth[&1], initial_out_auth,
            "HIGH-20: retransmit_commit_envelope must preserve initial outbound_pairwise_auth"
        );

        // Delayed original arrives FIRST at V1, pinning initial inbound_pairwise_auth, then
        // retransmission arrives and is rejected as DuplicateSubmission.
        nodes[1]
            .receive_commit_envelope(&saved_env_0_to_1.unwrap(), &rk[1][0])
            .unwrap();
        assert!(matches!(
            nodes[1].receive_commit_envelope(&retrans_env, &fresh_rk),
            Err(BeaconError::DuplicateSubmission { validator_id: 0 })
        ));

        // Commit-phase PairwiseCheck from V0 to V1 still authenticates cleanly!
        let checks0 = nodes[0].generate_pairwise_checks();
        let chk_to_1 = checks0
            .iter()
            .find(|c| c.dealer_id == 0 && c.to_id == 1)
            .expect("V0 generates pairwise check for V1");
        assert!(
            nodes[1].verify_pairwise_check(chk_to_1).unwrap(),
            "HIGH-20: pairwise check must authenticate after retransmit + delayed original"
        );

        for h in 0..3 {
            assert_eq!(nodes[h].lock_commit_phase().unwrap(), vec![0, 1, 2, 3]);
        }

        // Phase 2: V0, V1, V2 emit WOTS+-signed reveals AND recovery shares while Byzantine V3
        // withholds! Corrupt V0's pairwise tag for V1 (simulating key desync) on BOTH SecretReveal
        // AND RecoveryShares: V1 MUST still buffer/accept V0's validly WOTS+-signed messages and
        // finalize the exact same epoch beacon gamma!
        let mut reveals: Vec<SecretReveal> = (0..3)
            .map(|h| nodes[h].generate_reveal_signed(&bkeys[h]).unwrap())
            .collect();
        reveals[0].peer_auth_tags[1][0] ^= 0xFF;

        for h in 0..3 {
            for rev in &reveals {
                // Returns Ok(false) until >= 2f+1 recovery points promote pending_reveals,
                // and MUST NOT reject on stale pairwise tag!
                let _ = nodes[h].receive_reveal_verified(rev, &bauth).unwrap();
            }
        }
        assert!(
            nodes[1].pending_reveals.contains_key(&0),
            "HIGH-20: V1 must buffer V0's validly WOTS+-signed SecretReveal despite stale pairwise tag"
        );

        // Broadcast signed RecoveryShares from honest V0, V1, V2 for all 4 dealers (including
        // withholding Byzantine V3), corrupting V0's pairwise tag for V1 on every RecoveryShare!
        for dealer in 0..4u32 {
            let mut recs: Vec<RecoveryShare> = (0..3)
                .map(|h| {
                    nodes[h]
                        .generate_recovery_share_signed(dealer, &bkeys[h])
                        .unwrap()
                })
                .collect();
            recs[0].peer_auth_tags[1][0] ^= 0xFF;
            for h in 0..3 {
                for rec in &recs {
                    assert!(
                        nodes[h].receive_recovery_share_verified(rec, &bauth).unwrap(),
                        "HIGH-20: verified WOTS+ RecoveryShare (dealer={dealer}) must succeed despite stale pairwise tag"
                    );
                }
            }
        }
        let out0 = nodes[0].finalize_epoch().unwrap();
        let out1 = nodes[1].finalize_epoch().unwrap();
        let out2 = nodes[2].finalize_epoch().unwrap();
        assert_eq!(out0.gamma, out1.gamma);
        assert_eq!(out1.gamma, out2.gamma);

        // --- Part 2: MED-14 ---
        let mut clock = AutonomousEpochClock::new(10).unwrap();
        // Skipping directly to epoch 2 (height 20 > epoch 1) MUST fail closed!
        assert!(matches!(
            clock.try_on_block_finalized(20),
            Err(BeaconError::WrongEpoch {
                expected: 1,
                got: 2
            })
        ));
        assert_eq!(clock.current_epoch(), 0);
        assert_eq!(clock.stage, EpochPipelineStage::Idle);
        assert!(clock.on_block_finalized(20).is_none());
        assert_eq!(clock.current_epoch(), 0);

        // Legitimate epoch 0 -> 1 transition at height 10 moves stage to AwaitingBeacon.
        let ev1 = clock.try_on_block_finalized(10).unwrap().unwrap();
        assert_eq!(ev1.new_epoch, 1);
        assert_eq!(clock.stage, EpochPipelineStage::AwaitingBeacon);

        // Attempting to cross into epoch 2 at height 20 while still in AwaitingBeacon
        // (or AwaitingPopAudit / AwaitingPssRefresh) MUST fail closed without skipping stages!
        assert!(matches!(
            clock.try_on_block_finalized(20),
            Err(BeaconError::InvalidPipelineTransition {
                expected: EpochPipelineStage::Idle,
                got: EpochPipelineStage::AwaitingBeacon,
            })
        ));
        assert!(clock.on_block_finalized(20).is_none());
        assert_eq!(clock.current_epoch(), 1);
        assert_eq!(clock.stage, EpochPipelineStage::AwaitingBeacon);
    }

    #[test]
    fn test_r14_h18_retransmit_commit_envelope_preserves_pairwise_auth_when_original_dropped() {
        let config = BeaconConfig::bft(4).unwrap();
        let epoch = 2026u64;
        let (sk, rk) = make_pairwise_otp_matrix(&config);
        let secrets = [101u128, 202, 303, 404];
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();

        for d in 0..4usize {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk[d][r])).collect();
            let envs = nodes[d]
                .generate_commit_envelopes_with_secret(secrets[d], &refs)
                .unwrap();
            for (r, env) in envs.into_iter().enumerate() {
                if d == 0 && r == 1 {
                    // Simulate original V0 -> V1 Commit envelope dropped on the wire!
                    continue;
                }
                nodes[r].receive_commit_envelope(&env, &rk[r][d]).unwrap();
            }
        }

        // V0 retransmits under a fresh single-use OTP key; V1 opens ONLY the retransmitted envelope.
        let initial_out_auth = nodes[0].outbound_pairwise_auth[&1];
        let (fresh_sk, fresh_rk) = OtpChannelKey::generate_pair_for_config(&config);
        let retrans_env = nodes[0].retransmit_commit_envelope(1, &fresh_sk).unwrap();
        assert!(retrans_env.retransmit_auth_ct.is_some());

        // Tampering or stripping retransmit_auth_ct MUST fail CW-MAC without burning fresh_rk!
        let mut stripped = retrans_env.clone();
        stripped.retransmit_auth_ct = None;
        assert!(matches!(
            nodes[1].receive_commit_envelope(&stripped, &fresh_rk),
            Err(BeaconError::MacVerificationFailed { dealer: 0, recipient: 1 })
        ));
        assert!(!fresh_rk.is_consumed());

        // Opening genuine retransmitted envelope synchronizes V1.inbound_pairwise_auth[0] == V0.outbound_pairwise_auth[1]!
        nodes[1]
            .receive_commit_envelope(&retrans_env, &fresh_rk)
            .unwrap();
        assert_eq!(nodes[0].outbound_pairwise_auth[&1], initial_out_auth);
        assert_eq!(
            nodes[1].inbound_pairwise_auth[&0], initial_out_auth,
            "H-18: retransmitted envelope must restore exact initial pairwise auth key at recipient"
        );

        // Commit-phase PairwiseConsistencyCheck from V0 -> V1 authenticates across ALL dealers!
        let checks0 = nodes[0].generate_pairwise_checks();
        for chk in checks0.iter().filter(|c| c.to_id == 1) {
            assert!(
                nodes[1].verify_pairwise_check(chk).unwrap(),
                "H-18: V0 -> V1 pairwise check must succeed for dealer {}",
                chk.dealer_id
            );
        }

        // Commit-phase IcChallenge (V1 -> V0) and IcResponse (V0 -> V1) MUST succeed without
        // burning V0's one-time IcHolderTag.z on a desynchronized MAC!
        let challenges_1 = nodes[1].generate_ic_challenges();
        let chal_1_to_0 = challenges_1
            .iter()
            .find(|c| c.dealer_id == 2 && c.holder_id == 0)
            .expect("V1 generates IC challenge for V0");
        let resp_0_to_1 = nodes[0].answer_ic_challenge(chal_1_to_0).unwrap();
        assert!(
            nodes[1].verify_ic_response(&resp_0_to_1).unwrap(),
            "H-18: V0 -> V1 IC response must authenticate cleanly after retransmit!"
        );
    }

    #[test]
    fn test_r15_crit08_med06_low06_pairwise_vote_equivocation_atomic_lock_and_zeroize() {
        // --- Part 1 (CRIT-08): Byzantine V3 signs BOTH valid=true and valid=false on distinct
        // WOTS+ leaves for honest dealer V0's PairwiseDisputeResolution. Honest nodes V0, V1, V2
        // receive the two votes in OPPOSITE arrival orders: all honest nodes MUST converge on the
        // EXACT same qualified_dealers (keeping honest V0 qualified and disqualifying equivocating
        // V3) and finalize the EXACT same EpochBeaconOutput.gamma!
        let config = BeaconConfig::bft(4).unwrap();
        let epoch = 6108u64;
        let (bkeys, bauth) = make_beacon_auth(4, 108);
        let (sk, rk) = make_pairwise_otp_matrix(&config);
        let secrets = [10_001u128, 20_002, 30_003, 40_004];
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();
        for d in 0..4usize {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk[d][r])).collect();
            let envs = nodes[d]
                .generate_commit_envelopes_with_secret(secrets[d], &refs)
                .unwrap();
            for (r, env) in envs.into_iter().enumerate() {
                nodes[r].receive_commit_envelope(&env, &rk[r][d]).unwrap();
            }
        }
        // Byzantine V3 files a PairwiseMismatch dispute (dealer=0, accuser=3, peer=1).
        let fake_dispute = CommitComplaint {
            epoch,
            dealer_id: 0,
            accuser_id: 3,
            reason: ComplaintReason::PairwiseMismatch { peer_id: 1 },
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 3,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        }
        .signed_with(&bkeys[3]);
        for node in &mut nodes {
            node.register_complaint(fake_dispute.clone(), &bauth).unwrap();
        }
        // Honest dealer V0 publishes the zero-leakage PairwiseDisputeResolution for (3, 1).
        let pw_res = nodes[0]
            .generate_pairwise_resolution(3, 1, &bkeys[0])
            .unwrap();
        // Honest peer V1 votes valid=true.
        let v1_vote = nodes[1]
            .verify_pairwise_resolution(&pw_res, &bkeys[1], &bauth)
            .unwrap();
        assert!(v1_vote.valid);

        // Byzantine V3 signs BOTH valid=true AND valid=false on distinct WOTS+ leaves!
        let mut v3_vote_true = PairwiseDisputeVote {
            epoch,
            dealer_id: 0,
            accuser_id: 3,
            peer_id: 1,
            voter_id: 3,
            valid: true,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 3,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        let msg_true = v3_vote_true.sign_bytes(pw_res.cross_point);
        v3_vote_true.sig = bkeys[3].sign_message(&msg_true);

        let mut v3_vote_false = PairwiseDisputeVote {
            valid: false,
            ..v3_vote_true.clone()
        };
        let msg_false = v3_vote_false.sign_bytes(pw_res.cross_point);
        v3_vote_false.sig = bkeys[3].sign_message(&msg_false);

        // Deliver v1_vote to all honest nodes, and deliver (v3_vote_true, v3_vote_false) in
        // OPPOSITE orders to V0/V1 vs V2!
        for h in 0..3usize {
            if h != 1 {
                nodes[h]
                    .register_pairwise_resolution_vote(&pw_res, v1_vote.clone(), &bauth)
                    .unwrap();
            }
        }
        // V0 and V1 receive true THEN false:
        for h in [0usize, 1] {
            nodes[h]
                .register_pairwise_resolution_vote(&pw_res, v3_vote_true.clone(), &bauth)
                .unwrap();
            nodes[h]
                .register_pairwise_resolution_vote(&pw_res, v3_vote_false.clone(), &bauth)
                .unwrap();
        }
        // V2 receives false THEN true (previously forked V2 to disqualify honest V0!):
        nodes[2]
            .register_pairwise_resolution_vote(&pw_res, v3_vote_false.clone(), &bauth)
            .unwrap();
        nodes[2]
            .register_pairwise_resolution_vote(&pw_res, v3_vote_true.clone(), &bauth)
            .unwrap();

        for h in 0..3usize {
            assert!(
                nodes[h].equivocating_voters().contains(&3),
                "CRIT-08: honest node V{h} must detect Byzantine V3 equivocation independent of arrival order"
            );
            let qual = nodes[h].lock_commit_phase().unwrap();
            assert_eq!(
                qual,
                vec![0, 1, 2],
                "CRIT-08: all honest nodes must keep honest V0 qualified and disqualify equivocating V3"
            );
        }

        // Complete Reveal + Recovery + Finalize and verify identical gamma + LOW-06 key clearing!
        let reveals: Vec<SecretReveal> = (0..3)
            .map(|h| nodes[h].generate_reveal_signed(&bkeys[h]).unwrap())
            .collect();
        for h in 0..3usize {
            for rev in &reveals {
                let _ = nodes[h].receive_reveal_verified(rev, &bauth).unwrap();
            }
        }
        for dealer in 0..3u32 {
            let recs: Vec<RecoveryShare> = (0..3)
                .map(|h| {
                    nodes[h]
                        .generate_recovery_share_signed(dealer, &bkeys[h])
                        .unwrap()
                })
                .collect();
            for h in 0..3usize {
                for rec in &recs {
                    assert!(
                        nodes[h].receive_recovery_share_verified(rec, &bauth).unwrap(),
                        "CRIT-08: honest recovery share for dealer {dealer} must verify"
                    );
                }
            }
        }
        let outputs: Vec<EpochBeaconOutput> = (0..3)
            .map(|h| nodes[h].finalize_epoch().unwrap())
            .collect();
        assert_eq!(outputs[0].gamma, outputs[1].gamma);
        assert_eq!(outputs[1].gamma, outputs[2].gamma);
        // LOW-06: Per-epoch auth keys MUST be cleared immediately upon finalize_epoch.
        for h in 0..3usize {
            assert!(nodes[h].local_dealer_ic_keys.is_empty());
            assert!(nodes[h].outbound_pairwise_auth.is_empty());
            assert!(nodes[h].inbound_pairwise_auth.is_empty());
            assert!(nodes[h].sent_ic_challenges.is_empty());
        }

        // --- Part 2 (MED-06): lock_commit_phase failure MUST NOT partially mutate Commit state ---
        let epoch2 = 6109u64;
        let (bkeys2, bauth2) = make_beacon_auth(4, 109);
        let (sk2, rk2) = make_pairwise_otp_matrix(&config);
        let mut nodes2: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch2, id).unwrap())
            .collect();
        // Deliver envelopes from dealers 0, 1, 2 to all; withhold dealer 3's envelope from V1 so
        // dealer 3 triggers Err(InsufficientShares) AFTER dealer 0's resolution is evaluated!
        for d in 0..4usize {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk2[d][r])).collect();
            let envs = nodes2[d]
                .generate_commit_envelopes_with_secret(secrets[d], &refs)
                .unwrap();
            for (r, env) in envs.into_iter().enumerate() {
                if d == 3 && r == 1 {
                    continue;
                }
                nodes2[r].receive_commit_envelope(&env, &rk2[r][d]).unwrap();
            }
        }
        // File a direct complaint against dealer 0 from V2 and resolve it via quorum votes so
        // dealer 0 produces a staged row update before dealer 3 errors on V1.
        let c0 = CommitComplaint {
            epoch: epoch2,
            dealer_id: 0,
            accuser_id: 2,
            reason: ComplaintReason::CorruptedPayload,
            sig: crate::safety_finality::ValidatorVoteSig {
                validator_id: 2,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        }
        .signed_with(&bkeys2[2]);
        for node in &mut nodes2 {
            node.register_complaint(c0.clone(), &bauth2).unwrap();
        }
        let res0 = nodes2[0]
            .generate_complaint_resolution(2, &bkeys2[0])
            .unwrap();
        let votes0: Vec<ResolutionVote> = (0..4)
            .map(|h| {
                nodes2[h]
                    .verify_complaint_resolution(&res0, &bkeys2[h], &bauth2)
                    .unwrap()
            })
            .collect();
        for v in &votes0 {
            nodes2[1]
                .register_resolution_vote(&res0, v.clone(), &bauth2)
                .unwrap();
        }
        assert!(matches!(
            nodes2[1].lock_commit_phase(),
            Err(BeaconError::InsufficientShares { dealer: 3, .. })
        ));
        assert_eq!(nodes2[1].phase(), BeaconPhase::Commit);
        assert!(
            nodes2[1].public_resolved_shares.is_empty(),
            "MED-06: failed lock_commit_phase must NOT leak partial public_resolved_shares!"
        );
        assert!(
            nodes2[1].public_resolved_rows.is_empty(),
            "MED-06: failed lock_commit_phase must NOT leak partial public_resolved_rows!"
        );
    }

    #[test]
    fn test_r16_high14_receive_reveal_after_dealer_resolution_and_med02_forged_recovery_purge() {
        // =====================================================================
        // 1. HIGH-14: Honest validator V2 resolves honest dealer D=0 via
        //    Commit-phase DealerResolution (so `inbound_pairwise_auth[0]` is
        //    absent). Byzantine V3 withholds Phase-2 RecoveryShares for D=0.
        //    Calling plain `receive_reveal(&honest_rev0)` MUST authenticate via
        //    DealerResolution.reveal_commitment, reject forged reveals, and
        //    let V2 finalize the EXACT same Gamma_e as V0 and V1 (no halt!).
        // =====================================================================
        let config = BeaconConfig::new(2, 4).unwrap();
        let epoch = 1614u64;
        let secrets = [101u128, 202, 303, 404];
        let (bkeys, bauth) = make_beacon_auth(4, 164);
        let (sk, rk) = make_pairwise_otp_matrix(&config);
        let mut nodes: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch, id).unwrap())
            .collect();

        for d in 0..4usize {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk[d][r])).collect();
            let envs = nodes[d]
                .generate_commit_envelopes_with_secret(secrets[d], &refs)
                .unwrap();
            for (r, env) in envs.into_iter().enumerate() {
                if d == 0 && r == 2 {
                    // Drop D=0's Commit envelope to V2 -> V2 resolves via DealerResolution.
                    continue;
                }
                nodes[r].receive_commit_envelope(&env, &rk[r][d]).unwrap();
            }
        }
        let c_v2 = nodes[2].complain_missing_envelopes(&bkeys[2]).unwrap();
        for n in &mut nodes {
            for c in &c_v2 {
                n.register_complaint(c.clone(), &bauth).unwrap();
            }
        }
        let res_d0_v2 = nodes[0]
            .generate_complaint_resolution(2, &bkeys[0])
            .unwrap();
        for voter in [0usize, 1, 3] {
            let rv = nodes[voter]
                .verify_complaint_resolution(&res_d0_v2, &bkeys[voter], &bauth)
                .unwrap();
            assert!(rv.valid);
            for n in &mut nodes {
                n.register_resolution_vote(&res_d0_v2, rv.clone(), &bauth)
                    .unwrap();
            }
        }
        for v in 0..3 {
            assert_eq!(nodes[v].lock_commit_phase().unwrap(), vec![0, 1, 2, 3]);
        }
        assert!(!nodes[2].inbound_pairwise_auth.contains_key(&0));

        // Forged reveal MUST STILL be rejected with MacVerificationFailed!
        let y2 = res_d0_v2.row_poly[0];
        let x2 = validator_eval_x(2);
        let bogus_slope = 555_555u128;
        let bogus_s0 = crate::field::sub_mod(y2, mul_mod(bogus_slope, x2));
        let forged_rev = SecretReveal {
            epoch,
            dealer_id: 0,
            univariate_poly: vec![bogus_s0, bogus_slope],
            peer_auth_tags: vec![[0u8; 16]; 4],
            sig: None,
        };
        assert!(matches!(
            nodes[2].receive_reveal(&forged_rev),
            Err(BeaconError::MacVerificationFailed { dealer: 0, recipient: 2 })
        ));

        // Plain `receive_reveal` (NOT `receive_reveal_verified`!) on honest dealer reveals MUST
        // authenticate D=0 on V2 via `reveal_commitment`!
        let honest_revs: Vec<SecretReveal> = (0..3usize)
            .map(|d| nodes[d].generate_reveal().unwrap())
            .collect();
        for rev in &honest_revs {
            for v in 0..3usize {
                let _ = nodes[v].receive_reveal(rev).unwrap();
            }
        }
        // Phase 2 recovery shares: Byzantine V3 completely withholds RecoveryShares!
        // Honest V0, V1, V2 send signed RecoveryShares (for D=0, V0's self-share is excluded,
        // leaving 2f = 2 honest non-dealer points {V1, V2} on V2). Without the HIGH-14 fix,
        // plain `receive_reveal(&honest_revs[0])` failed on V2 -> `min_clique` stayed `2f + 1 = 3`
        // -> V2 halted permanently with `InsufficientShares { dealer: 0, have: 2, need: 3 }`!
        for d in 0..4u32 {
            for h in 0..3usize {
                let rs = nodes[h]
                    .generate_recovery_share_signed(d, &bkeys[h])
                    .unwrap();
                for v in 0..3usize {
                    assert!(
                        nodes[v]
                            .receive_recovery_share_verified(&rs, &bauth)
                            .unwrap(),
                        "honest recovery share from h={h} for d={d} must verify on v={v}"
                    );
                }
            }
        }
        let o0 = nodes[0].finalize_epoch().unwrap();
        let o1 = nodes[1].finalize_epoch().unwrap();
        let o2 = nodes[2].finalize_epoch().unwrap();
        assert_eq!(o0.gamma, o1.gamma);
        assert_eq!(
            o1.gamma, o2.gamma,
            "HIGH-14: publicly resolved V2 using receive_reveal must finalize identical Gamma_e without halting!"
        );

        // =====================================================================
        // 2. MED-02: On publicly resolved V2 (missing private IcVerifierKeys for D=0),
        //    Byzantine V3 perturbs its share by Delta(x, y) = alpha * (x - x_2) * (y - x_2)
        //    so it passes V2's bivariate check `g'_3(x_2) == g_2(x_3)`!
        //    (a) If V3's forged RecoveryShare arrives BEFORE D=0's SecretReveal promotes,
        //        promoting D=0's reveal MUST retroactively purge V3's forged share!
        //    (b) If V3's forged RecoveryShare arrives AFTER D=0's SecretReveal promotes,
        //        `receive_recovery_share` MUST immediately reject it with `Ok(false)`!
        // =====================================================================
        let epoch_m02 = 1615u64;
        let (bkeys_m, bauth_m) = make_beacon_auth(4, 165);
        let (sk_m, rk_m) = make_pairwise_otp_matrix(&config);
        let mut nm: Vec<VernamBeacon> = (0..4u32)
            .map(|id| VernamBeacon::new(config, epoch_m02, id).unwrap())
            .collect();
        for d in 0..4usize {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..4).map(|r| (r as u32, &sk_m[d][r])).collect();
            let envs = nm[d]
                .generate_commit_envelopes_with_secret(secrets[d], &refs)
                .unwrap();
            for (r, env) in envs.into_iter().enumerate() {
                if d == 0 && r == 2 {
                    continue;
                }
                nm[r].receive_commit_envelope(&env, &rk_m[r][d]).unwrap();
            }
        }
        let cm = nm[2].complain_missing_envelopes(&bkeys_m[2]).unwrap();
        for n in &mut nm {
            for c in &cm {
                n.register_complaint(c.clone(), &bauth_m).unwrap();
            }
        }
        let res_m = nm[0].generate_complaint_resolution(2, &bkeys_m[0]).unwrap();
        for voter in [0usize, 1, 3] {
            let rv = nm[voter]
                .verify_complaint_resolution(&res_m, &bkeys_m[voter], &bauth_m)
                .unwrap();
            for n in &mut nm {
                n.register_resolution_vote(&res_m, rv.clone(), &bauth_m)
                    .unwrap();
            }
        }
        for v in 0..4 {
            assert_eq!(nm[v].lock_commit_phase().unwrap(), vec![0, 1, 2, 3]);
        }
        // Construct exact MED-02 forged RecoveryShare from V3 for dealer 0:
        // Delta(x, y) = alpha * (x - x_2) * (y - x_2), where x_2 = validator_eval_x(2), x_3 = validator_eval_x(3).
        let x2_m = validator_eval_x(2);
        let x3_m = validator_eval_x(3);
        let alpha = 777_777u128;
        let factor_x3 = crate::field::sub_mod(x3_m, x2_m);
        let delta_const = mul_mod(alpha, mul_mod(factor_x3, crate::field::sub_mod(0, x2_m)));
        let delta_slope = mul_mod(alpha, factor_x3);
        let mut forged_rs = nm[3].generate_recovery_share(0).unwrap();
        forged_rs.row_poly[0] = add_mod(forged_rs.row_poly[0], delta_const);
        forged_rs.row_poly[1] = add_mod(forged_rs.row_poly[1], delta_slope);
        forged_rs.share_y = forged_rs.row_poly[0];
        // Re-sign forged_rs with V3's key so holder auth passes!
        let forged_rs_signed = forged_rs.signed_with(&bkeys_m[3]);
        assert_eq!(
            eval_poly(&forged_rs_signed.row_poly, x2_m),
            eval_poly(&res_m.row_poly, x3_m),
            "MED-02 setup: forged share must satisfy bivariate check against V2's public row"
        );

        // (a) Forged share arrives BEFORE D=0's reveal promotes, then V1's honest share + D=0's reveal arrive!
        let _ = nm[2]
            .receive_recovery_share_verified(&forged_rs_signed, &bauth_m)
            .unwrap();
        let honest_rs_v1 = nm[1]
            .generate_recovery_share_signed(0, &bkeys_m[1])
            .unwrap();
        assert!(
            nm[2]
                .receive_recovery_share_verified(&honest_rs_v1, &bauth_m)
                .unwrap()
        );
        let rev0_m = nm[0].generate_reveal_signed(&bkeys_m[0]).unwrap();
        assert!(nm[2].receive_reveal_verified(&rev0_m, &bauth_m).unwrap());
        assert!(
            !nm[2]
                .verified_recovery_shares
                .get(&0)
                .is_some_and(|m| m.contains_key(&3)),
            "MED-02: promoting D=0's authenticated SecretReveal MUST retroactively purge V3's forged RecoveryShare!"
        );

        // (b) Re-submitting V3's forged RecoveryShare AFTER D=0's reveal promoted MUST be rejected immediately!
        assert!(
            !nm[2]
                .receive_recovery_share_verified(&forged_rs_signed, &bauth_m)
                .unwrap(),
            "MED-02: forged RecoveryShare arriving after verified reveal MUST be rejected with Ok(false)!"
        );
    }
}
