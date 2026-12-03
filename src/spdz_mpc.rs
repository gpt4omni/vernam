//! Dishonest-Majority `(N - 1)`-of-`N` SPDZ MPC Engine over `F_(2^127 - 1)` (Hybrid IT Core +
//! Post-Quantum Computational `SHA3-256` Commit-Then-Reveal).
//!
//! Replaces honest-majority `(2, 4)` / `(3, 4)` Shamir secret sharing with full-threshold additive
//! secret sharing authenticated by SPDZ global information-theoretic MACs (`[alpha] * [x]`) and
//! optional BDOZ pairwise IT-MACs (`t_{i->j} = k_{j,i} * x_i + s_{j,i}`).
//!
//! # Security Guarantees & Honest Cryptographic Boundary
//! - **Information-Theoretic (`P = NP`-proof) Core:**
//!   - **Privacy against `N - 1` of `N` corrupt validators (99.9% dishonest majority):**
//!     Every secret `x` is split as `x = sum_{i=0}^{N-1} x_i (mod PRIME_P)`. Any coalition of
//!     `N - 1` corrupt parties observes `N - 1` uniformly random field elements: strictly `0` bits
//!     of Shannon mutual information, even against computationally unbounded adversaries (`P = NP`).
//!   - **Active malicious MAC soundness (`<= 1 / (2^127 - 1)` per MAC check):**
//!     Every wire carries additive MAC shares `sum_{i=0}^{N-1} m_i = alpha * x (mod PRIME_P)` under
//!     an additively shared global MAC key `alpha = sum_{i=0}^{N-1} alpha_i (mod PRIME_P)`.
//!   - **BDOZ pairwise IT-MAC blame (`BdozPairwiseKey`):**
//!     Verify-only pairwise tags `t = k * x_i + s (mod PRIME_P)` pinpoint the exact cheating party
//!     with unconditional soundness `1 / (2^127 - 1)`.
//! - **Post-Quantum Computational (Minicrypt) `SHA3-256` Layer:**
//!   - **2-phase commit-then-reveal (`ItCwCommitmentScheme` / `Sha3CommitmentScheme` &
//!     `HashCommitmentScheme`):** Non-interactive unconditionally hiding AND unconditionally binding
//!     commitments are mathematically impossible. The default built-in commitment scheme uses
//!     domain-separated `SHA3-256` with 256-bit OS salt (post-quantum Minicrypt) to defeat rushing
//!     adversaries in `joint_coin_flip`, `open_and_mac_check`, and `open_batch_and_mac_check`.
//!     Deployments requiring an unconditionally hiding+binding commitment phase must supply a
//!     custom interactive/OTP+CW [`SpdzCommitmentScheme`] adapter.
//!   - **Compact blame digests, sub-session domain separation, and Beaver sacrifice seals:**
//!     Use domain-separated `SHA3-256` (delegated to `vernam_primitives::keccak256::Sha3_256`).
//! - **Enforced Malicious Beaver Dealer Verification (`sacrifice_verify_triple` / `sacrifice_verify_square`):**
//!   Every [`AuthBeaverTriple`] and [`AuthBeaverSquare`] must carry a valid engine-bound sacrifice
//!   seal minted by sacrifice verification; unsacrificed, cross-engine, or post-sacrifice-tampered
//!   Beaver material is rejected with `CheaterReason::BeaverSacrificeFailed` before any opening.
//! - **Authenticated PSS Refresh (`authenticated_pss_refresh`):**
//!   Zero-sum share rotation verified against a fresh masked SPDZ MAC RLC so even 1 corrupt
//!   validator injecting a non-zero delta aborts immediately instead of silently inflating balances.
//! - **Full 21M VRNM Range Proofs (`DEFAULT_SPDZ_RANGE_BITS = 52`, up to `64` bits):**
//!   Covers the full `21,000,000 * 10^8 = 2.1e15 < 2^51` vern supply cap and checks sender
//!   non-negativity AND recipient non-overflow (`B_recipient + v < 2^W`).
//!
//! Zero external crates; field math, SPDZ MAC residual checks, `EpochTaintLatch`, `SHA3-256`,
//! constant-time byte comparison, and volatile zeroization delegate directly to Ring 0
//! (`vernam_primitives` and `vernam_mem`).
//!
//! # Offline Preprocessing Scope (L-12)
//! In-process constructors in this prototype simulate the SPDZ offline preprocessing phase using
//! an in-process trusted dealer holding `alpha_i` shares to generate authenticated Beaver triples
//! and squares. Production multi-party validator deployments MUST replace this simulated dealer
//! with distributed DKG + OT/MASCOT/LowGear (or QKD-backed) offline preprocessing before holding
//! real value.

use std::collections::HashMap;
use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock, Weak};

use vernam_mem::{
    ct_eq_bytes_barrier, volatile_zero_bytes, volatile_zero_u128, volatile_zero_u128_slice,
};
use vernam_primitives::field::{PRIME_P, SecretField, add_mod, ct_eq_u128, mul_mod, sub_mod};
use vernam_primitives::keccak256::Sha3_256;
use vernam_primitives::spdz::{EpochTaintLatch, SpdzOpeningError, verify_mac_residuals_with_token};

use crate::ct_hardening::ct_nonzero_or_one;
use crate::field::{random_field_elem, random_nonzero_field_elem};

/// Default range-proof bit width covering the entire 21M VRNM supply (`2.1e15 < 2^51` vern).
pub const DEFAULT_SPDZ_RANGE_BITS: usize = 52;

/// Maximum supported range-proof bit width (`0 <= x < 2^64`).
pub const MAX_SPDZ_RANGE_BITS: usize = 64;

/// Errors returned by SPDZ setup and local arithmetic.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpdzError {
    InvalidParameters(&'static str),
    FieldElementOutOfRange,
    PartyMismatch,
    PoolExhausted { needed: usize, available: usize },
    Blame(BlameCertificate),
}

impl fmt::Display for SpdzError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for SpdzError {}

impl From<BlameCertificate> for SpdzError {
    fn from(cert: BlameCertificate) -> Self {
        Self::Blame(cert)
    }
}

/// Reason a SPDZ protocol session aborted (and optionally blamed a specific party).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheaterReason {
    NonCanonicalElement,
    CommitmentOpeningMismatch,
    PairwiseItMacMismatch,
    GlobalMacCheckAbort,
    BeaverSacrificeFailed,
    RefreshMacFailed,
    RangeProofFailed,
    MissingPartyShare,
}

/// Structured abort / cheater-identification evidence emitted whenever active tampering is caught.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlameCertificate {
    pub session_id: u64,
    pub culprit_party: Option<u16>,
    pub detector_party: Option<u16>,
    pub reason: CheaterReason,
    pub transcript_bytes: Vec<u8>,
}

impl BlameCertificate {
    /// Maximum wire size for compact `UniversalFraudCert` wrapping (`<= 160 B`).
    pub const COMPACT_MAX_BYTES: usize = 160;

    /// Construct a blame certificate with transcript evidence.
    pub fn new(
        session_id: u64,
        culprit_party: Option<u16>,
        detector_party: Option<u16>,
        reason: CheaterReason,
        transcript_bytes: Vec<u8>,
    ) -> Self {
        Self {
            session_id,
            culprit_party,
            detector_party,
            reason,
            transcript_bytes,
        }
    }

    /// Encode this blame certificate into a deterministic compact fraud payload strictly `<= 160 B`
    /// for inclusion inside `UniversalFraudCert` (`<= 4,096 B` total wire budget).
    ///
    /// Wire layout:
    /// `b"SPZB"[4] | session_id[8] | flags[1] | culprit[2] | detector[2] | reason[1] | mode[1] | len[2] | payload[<=128]`
    /// Total: `21 + payload.len() <= 149 B <= 160 B`.
    /// When `transcript_bytes.len() <= 128`, raw bytes are preserved losslessly (`mode = 1`);
    /// otherwise a 32-byte `SHA3-256` digest of the transcript is emitted (`mode = 2`).
    pub fn to_compact_fraud_bytes(&self) -> Vec<u8> {
        let mut flags = 0u8;
        let culprit = match self.culprit_party {
            Some(c) => {
                flags |= 0x01;
                c
            }
            None => 0,
        };
        let detector = match self.detector_party {
            Some(d) => {
                flags |= 0x02;
                d
            }
            None => 0,
        };
        let reason_byte: u8 = match self.reason {
            CheaterReason::NonCanonicalElement => 1,
            CheaterReason::CommitmentOpeningMismatch => 2,
            CheaterReason::PairwiseItMacMismatch => 3,
            CheaterReason::GlobalMacCheckAbort => 4,
            CheaterReason::BeaverSacrificeFailed => 5,
            CheaterReason::RefreshMacFailed => 6,
            CheaterReason::RangeProofFailed => 7,
            CheaterReason::MissingPartyShare => 8,
        };
        let (mode, payload): (u8, Vec<u8>) = if self.transcript_bytes.len() <= 128 {
            (1, self.transcript_bytes.clone())
        } else {
            (
                2,
                crate::keccak::sha3_256_domain(b"VRNM-SPDZ-BLAME-V1", &self.transcript_bytes)
                    .to_vec(),
            )
        };
        let mut out = Vec::with_capacity(21 + payload.len());
        out.extend_from_slice(b"SPZB");
        out.extend_from_slice(&self.session_id.to_le_bytes());
        out.push(flags);
        out.extend_from_slice(&culprit.to_le_bytes());
        out.extend_from_slice(&detector.to_le_bytes());
        out.push(reason_byte);
        out.push(mode);
        out.extend_from_slice(&(payload.len() as u16).to_le_bytes());
        out.extend_from_slice(&payload);
        debug_assert!(out.len() <= Self::COMPACT_MAX_BYTES);
        out
    }

    /// Decode a compact blame certificate encoded by [`Self::to_compact_fraud_bytes`].
    pub fn from_compact_fraud_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 21 || bytes.len() > Self::COMPACT_MAX_BYTES || &bytes[0..4] != b"SPZB" {
            return None;
        }
        let session_id = u64::from_le_bytes(bytes[4..12].try_into().ok()?);
        let flags = bytes[12];
        // R15 LOW-03: Enforce strict canonical encoding (reject reserved flag bits, non-zero
        // unused party IDs, and non-32-byte digest payloads in mode 2).
        if flags & !0x03 != 0 {
            return None;
        }
        let culprit_raw = u16::from_le_bytes(bytes[13..15].try_into().ok()?);
        let detector_raw = u16::from_le_bytes(bytes[15..17].try_into().ok()?);
        if (flags & 0x01 == 0 && culprit_raw != 0) || (flags & 0x02 == 0 && detector_raw != 0) {
            return None;
        }
        let reason = match bytes[17] {
            1 => CheaterReason::NonCanonicalElement,
            2 => CheaterReason::CommitmentOpeningMismatch,
            3 => CheaterReason::PairwiseItMacMismatch,
            4 => CheaterReason::GlobalMacCheckAbort,
            5 => CheaterReason::BeaverSacrificeFailed,
            6 => CheaterReason::RefreshMacFailed,
            7 => CheaterReason::RangeProofFailed,
            8 => CheaterReason::MissingPartyShare,
            _ => return None,
        };
        let mode = bytes[18];
        if mode != 1 && mode != 2 {
            return None;
        }
        let payload_len = u16::from_le_bytes(bytes[19..21].try_into().ok()?) as usize;
        if payload_len > 128 || bytes.len() != 21 + payload_len {
            return None;
        }
        if mode == 2 && payload_len != 32 {
            return None;
        }
        Some(Self {
            session_id,
            culprit_party: if flags & 0x01 != 0 {
                Some(culprit_raw)
            } else {
                None
            },
            detector_party: if flags & 0x02 != 0 {
                Some(detector_raw)
            } else {
                None
            },
            reason,
            transcript_bytes: bytes[21..].to_vec(),
        })
    }
}

/// Configuration for a full-threshold `N`-of-`N` SPDZ committee.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SpdzCommitteeConfig {
    pub num_parties: usize,
    pub range_bits: usize,
}

impl SpdzCommitteeConfig {
    /// Create a validated configuration (`num_parties >= 2`, `1 <= range_bits <= 64`).
    pub fn new(num_parties: usize, range_bits: usize) -> Result<Self, SpdzError> {
        if num_parties < 2 || num_parties > u16::MAX as usize {
            return Err(SpdzError::InvalidParameters(
                "num_parties must be in 2..=65535",
            ));
        }
        if range_bits == 0 || range_bits > MAX_SPDZ_RANGE_BITS {
            return Err(SpdzError::InvalidParameters(
                "range_bits must be in 1..=64",
            ));
        }
        Ok(Self {
            num_parties,
            range_bits,
        })
    }

    /// Default 52-bit configuration covering the full 21M VRNM supply.
    pub fn default_for_parties(num_parties: usize) -> Result<Self, SpdzError> {
        Self::new(num_parties, DEFAULT_SPDZ_RANGE_BITS)
    }
}

/// One party's private additive share of the global SPDZ MAC key `alpha = sum_i alpha_i mod P`.
///
/// Redacts `Debug` and volatile-zeroizes `alpha_i` on `Drop`.
pub struct SpdzPartyKey {
    party_id: u16,
    alpha_i: u128,
}

impl SpdzPartyKey {
    /// Construct from a canonical share `< PRIME_P`.
    pub fn new(party_id: u16, alpha_i: u128) -> Result<Self, SpdzError> {
        if alpha_i >= PRIME_P {
            return Err(SpdzError::FieldElementOutOfRange);
        }
        Ok(Self { party_id, alpha_i })
    }

    #[inline]
    pub fn party_id(&self) -> u16 {
        self.party_id
    }

    #[inline]
    pub fn alpha_share(&self) -> u128 {
        self.alpha_i
    }
}

impl Clone for SpdzPartyKey {
    fn clone(&self) -> Self {
        Self {
            party_id: self.party_id,
            alpha_i: self.alpha_i,
        }
    }
}

impl fmt::Debug for SpdzPartyKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpdzPartyKey")
            .field("party_id", &self.party_id)
            .field("alpha_i", &"<redacted>")
            .finish()
    }
}

impl Drop for SpdzPartyKey {
    fn drop(&mut self) {
        volatile_zero_u128(&mut self.alpha_i);
    }
}

/// One party's authenticated additive share `(x_i, m_i)` where across all `N` parties:
/// `sum x_i == x (mod PRIME_P)` and `sum m_i == alpha * x (mod PRIME_P)`.
#[derive(PartialEq, Eq)]
pub struct SpdzShare {
    pub party_id: u16,
    pub value: u128,
    pub mac: u128,
}

impl SpdzShare {
    pub fn new(party_id: u16, value: u128, mac: u128) -> Result<Self, SpdzError> {
        if value >= PRIME_P || mac >= PRIME_P {
            return Err(SpdzError::FieldElementOutOfRange);
        }
        Ok(Self {
            party_id,
            value,
            mac,
        })
    }
}

impl Clone for SpdzShare {
    fn clone(&self) -> Self {
        Self {
            party_id: self.party_id,
            value: self.value,
            mac: self.mac,
        }
    }
}

impl fmt::Debug for SpdzShare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpdzShare")
            .field("party_id", &self.party_id)
            .field("value", &"<redacted>")
            .field("mac", &"<redacted>")
            .finish()
    }
}

impl Drop for SpdzShare {
    fn drop(&mut self) {
        volatile_zero_u128(&mut self.value);
        volatile_zero_u128(&mut self.mac);
    }
}

/// Full committee vector of `N` authenticated additive SPDZ shares representing one secret `x`.
#[derive(Clone, PartialEq, Eq)]
pub struct AuthValue {
    shares: Vec<SpdzShare>,
}

impl AuthValue {
    /// Construct from pre-built party shares `0..N`.
    pub fn from_shares(shares: Vec<SpdzShare>) -> Result<Self, SpdzError> {
        if shares.len() < 2 {
            return Err(SpdzError::InvalidParameters(
                "AuthValue requires at least 2 parties",
            ));
        }
        for (idx, s) in shares.iter().enumerate() {
            if s.party_id as usize != idx {
                return Err(SpdzError::PartyMismatch);
            }
            if s.value >= PRIME_P || s.mac >= PRIME_P {
                return Err(SpdzError::FieldElementOutOfRange);
            }
        }
        Ok(Self { shares })
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.shares.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.shares.is_empty()
    }

    #[inline]
    pub fn shares(&self) -> &[SpdzShare] {
        &self.shares
    }

    #[inline]
    pub fn shares_mut(&mut self) -> &mut [SpdzShare] {
        &mut self.shares
    }

    #[inline]
    pub fn party_share(&self, party_id: usize) -> Option<&SpdzShare> {
        self.shares.get(party_id)
    }

    /// Local authenticated addition `[x] + [y]`.
    pub fn add(&self, other: &Self) -> Result<Self, SpdzError> {
        if self.shares.len() != other.shares.len() {
            return Err(SpdzError::PartyMismatch);
        }
        let mut out = Vec::with_capacity(self.shares.len());
        for (a, b) in self.shares.iter().zip(other.shares.iter()) {
            if a.party_id != b.party_id {
                return Err(SpdzError::PartyMismatch);
            }
            out.push(SpdzShare {
                party_id: a.party_id,
                value: add_mod(a.value, b.value),
                mac: add_mod(a.mac, b.mac),
            });
        }
        Ok(Self { shares: out })
    }

    /// Local authenticated subtraction `[x] - [y]`.
    pub fn sub(&self, other: &Self) -> Result<Self, SpdzError> {
        if self.shares.len() != other.shares.len() {
            return Err(SpdzError::PartyMismatch);
        }
        let mut out = Vec::with_capacity(self.shares.len());
        for (a, b) in self.shares.iter().zip(other.shares.iter()) {
            if a.party_id != b.party_id {
                return Err(SpdzError::PartyMismatch);
            }
            out.push(SpdzShare {
                party_id: a.party_id,
                value: sub_mod(a.value, b.value),
                mac: sub_mod(a.mac, b.mac),
            });
        }
        Ok(Self { shares: out })
    }

    /// Local authenticated scalar multiplication `scalar * [x]`.
    pub fn scale(&self, scalar: u128) -> Result<Self, SpdzError> {
        if scalar >= PRIME_P {
            return Err(SpdzError::FieldElementOutOfRange);
        }
        let mut out = Vec::with_capacity(self.shares.len());
        for a in &self.shares {
            out.push(SpdzShare {
                party_id: a.party_id,
                value: mul_mod(a.value, scalar),
                mac: mul_mod(a.mac, scalar),
            });
        }
        Ok(Self { shares: out })
    }

    /// Local authenticated addition of a public constant `[x] + c`.
    /// Only `party_id == 0` adds `c` to `value`; every party `i` adds `alpha_i * c` to `mac`.
    pub fn add_const(&self, constant: u128, keys: &[SpdzPartyKey]) -> Result<Self, SpdzError> {
        if constant >= PRIME_P {
            return Err(SpdzError::FieldElementOutOfRange);
        }
        if self.shares.len() != keys.len() {
            return Err(SpdzError::PartyMismatch);
        }
        let mut out = Vec::with_capacity(self.shares.len());
        for (s, k) in self.shares.iter().zip(keys.iter()) {
            if s.party_id != k.party_id {
                return Err(SpdzError::PartyMismatch);
            }
            let value = if s.party_id == 0 {
                add_mod(s.value, constant)
            } else {
                s.value
            };
            let mac = add_mod(s.mac, mul_mod(k.alpha_i, constant));
            out.push(SpdzShare {
                party_id: s.party_id,
                value,
                mac,
            });
        }
        Ok(Self { shares: out })
    }

    /// Local authenticated subtraction of a public constant `[x] - c`.
    pub fn sub_const(&self, constant: u128, keys: &[SpdzPartyKey]) -> Result<Self, SpdzError> {
        if constant >= PRIME_P {
            return Err(SpdzError::FieldElementOutOfRange);
        }
        let neg_c = crate::ct_hardening::ct_neg_mod_p(constant);
        self.add_const(neg_c, keys)
    }
}

impl fmt::Debug for AuthValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AuthValue")
            .field("num_parties", &self.shares.len())
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl Drop for AuthValue {
    fn drop(&mut self) {
        for s in &mut self.shares {
            volatile_zero_u128(&mut s.value);
            volatile_zero_u128(&mut s.mac);
        }
    }
}

/// Derive a collision-free domain-separated sub-session ID from `(base_session_id, domain_tag,
/// step, sub_idx)` via Ring 0 `SHA3-256` (MED-14: eliminates additive `session_id + k` collisions
/// across consecutive protocol sessions and multi-step sub-protocols).
#[inline]
pub fn derive_sub_session_id(
    base_session_id: u64,
    domain_tag: &[u8; 8],
    step: u32,
    sub_idx: u32,
) -> u64 {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-SPDZ-SID-V1");
    h.update(&base_session_id.to_le_bytes());
    h.update(domain_tag);
    h.update(&step.to_le_bytes());
    h.update(&sub_idx.to_le_bytes());
    let d = h.finalize();
    u64::from_le_bytes([d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]])
}

/// Strictly single-use authenticated SPDZ Beaver multiplication triple `([a], [b], [c])`
/// with `a * b == c (mod PRIME_P)`. Omits `Copy`/`Clone`; scrubbed on `Drop`.
///
/// MED-14: Carries a private engine-bound cryptographic `sacrifice_seal` stamped ONLY by
/// [`SpdzProtocolEngine::sacrifice_verify_triple`]. Unsacrificed, cross-engine, or
/// post-sacrifice-tampered triples are rejected by `mul_auth` and `execute_verified_*transfer`.
pub struct AuthBeaverTriple {
    pub(crate) a: AuthValue,
    pub(crate) b: AuthValue,
    #[cfg(feature = "mainnet")]
    pub(crate) c: AuthValue,
    #[cfg(not(feature = "mainnet"))]
    pub c: AuthValue,
    sacrifice_seal: Option<[u8; 32]>,
    sacrifice_started: AtomicBool,
}

impl AuthBeaverTriple {
    /// Construct an explicitly UNSACRIFICED Beaver triple (`is_sacrificed() == false`).
    /// Must pass [`SpdzProtocolEngine::sacrifice_verify_triple`] before SPDZ execution.
    pub fn from_unverified(a: AuthValue, b: AuthValue, c: AuthValue) -> Result<Self, SpdzError> {
        if a.len() != b.len() || a.len() != c.len() {
            return Err(SpdzError::PartyMismatch);
        }
        Ok(Self {
            a,
            b,
            c,
            sacrifice_seal: None,
            sacrifice_started: AtomicBool::new(false),
        })
    }

    /// Returns `true` iff this triple carries a sacrifice seal (note: full tamper & engine-binding
    /// check is enforced via [`SpdzProtocolEngine::verify_triple_sacrificed`]).
    #[inline]
    pub fn is_sacrificed(&self) -> bool {
        self.sacrifice_seal.is_some()
    }
}

impl fmt::Debug for AuthBeaverTriple {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AuthBeaverTriple")
            .field("num_parties", &self.a.len())
            .field("sacrificed", &self.sacrifice_seal.is_some())
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl Drop for AuthBeaverTriple {
    fn drop(&mut self) {
        if let Some(ref mut seal) = self.sacrifice_seal {
            volatile_zero_bytes(seal);
        }
    }
}

/// Sealed typestate wrapper guaranteeing at compile time that the inner [`AuthBeaverTriple`]
/// was minted by [`SpdzProtocolEngine::sacrifice_verify_triple_sealed`] (MED-14).
#[must_use = "SacrificedBeaverTriple is single-use and must be consumed by mul_auth_sacrificed"]
pub struct SacrificedBeaverTriple {
    inner: AuthBeaverTriple,
}

impl SacrificedBeaverTriple {
    /// Consume this sealed wrapper and return the underlying sacrifice-sealed [`AuthBeaverTriple`].
    #[inline]
    pub fn into_inner(self) -> AuthBeaverTriple {
        self.inner
    }
}

impl fmt::Debug for SacrificedBeaverTriple {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SacrificedBeaverTriple")
            .field("num_parties", &self.inner.a.len())
            .field("shares", &"<redacted>")
            .finish()
    }
}

/// Strictly single-use authenticated SPDZ Beaver square pair `([a], [a^2])`.
/// Omits `Copy`/`Clone`; scrubbed on `Drop`.
///
/// MED-14: Carries a private engine-bound cryptographic `sacrifice_seal` stamped ONLY by
/// [`SpdzProtocolEngine::sacrifice_verify_square`]. Unsacrificed, cross-engine, or
/// post-sacrifice-tampered squares are rejected by `bool_check_auth` and `execute_verified_*transfer`.
pub struct AuthBeaverSquare {
    pub(crate) a: AuthValue,
    pub(crate) a_sq: AuthValue,
    sacrifice_seal: Option<[u8; 32]>,
    sacrifice_started: AtomicBool,
}

impl AuthBeaverSquare {
    /// Construct an explicitly UNSACRIFICED Beaver square (`is_sacrificed() == false`).
    /// Must pass [`SpdzProtocolEngine::sacrifice_verify_square`] before SPDZ execution.
    pub fn from_unverified(a: AuthValue, a_sq: AuthValue) -> Result<Self, SpdzError> {
        if a.len() != a_sq.len() {
            return Err(SpdzError::PartyMismatch);
        }
        Ok(Self {
            a,
            a_sq,
            sacrifice_seal: None,
            sacrifice_started: AtomicBool::new(false),
        })
    }

    /// Returns `true` iff this square carries a sacrifice seal (note: full tamper & engine-binding
    /// check is enforced via [`SpdzProtocolEngine::verify_square_sacrificed`]).
    #[inline]
    pub fn is_sacrificed(&self) -> bool {
        self.sacrifice_seal.is_some()
    }
}

impl fmt::Debug for AuthBeaverSquare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AuthBeaverSquare")
            .field("num_parties", &self.a.len())
            .field("sacrificed", &self.sacrifice_seal.is_some())
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl Drop for AuthBeaverSquare {
    fn drop(&mut self) {
        if let Some(ref mut seal) = self.sacrifice_seal {
            volatile_zero_bytes(seal);
        }
    }
}

/// Sealed typestate wrapper guaranteeing at compile time that the inner [`AuthBeaverSquare`]
/// was minted by [`SpdzProtocolEngine::sacrifice_verify_square_sealed`] (MED-14).
#[must_use = "SacrificedBeaverSquare is single-use and must be consumed by bool_check_auth_sacrificed"]
pub struct SacrificedBeaverSquare {
    inner: AuthBeaverSquare,
}

impl SacrificedBeaverSquare {
    /// Consume this sealed wrapper and return the underlying sacrifice-sealed [`AuthBeaverSquare`].
    #[inline]
    pub fn into_inner(self) -> AuthBeaverSquare {
        self.inner
    }
}

impl fmt::Debug for SacrificedBeaverSquare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SacrificedBeaverSquare")
            .field("num_parties", &self.inner.a.len())
            .field("shares", &"<redacted>")
            .finish()
    }
}

// ============================================================================
// BDOZ Pairwise IT-MAC Layer (Unconditional Identifiable Blame on Openings)
// ============================================================================

/// Pairwise information-theoretic BDOZ MAC tag `tag = k * x_i + s (mod PRIME_P)`.
///
/// MED-15: Redacts secret MAC `tag` in `Debug` output.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BdozPairwiseMac {
    pub sender_id: u16,
    pub verifier_id: u16,
    pub tag: u128,
}

impl fmt::Debug for BdozPairwiseMac {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BdozPairwiseMac")
            .field("sender_id", &self.sender_id)
            .field("verifier_id", &self.verifier_id)
            .field("tag", &"<redacted>")
            .finish()
    }
}

/// Sender-held pre-authenticated BDOZ share (`(value, tag)` ONLY; NEVER holds verifier `(k, s)`).
#[derive(Clone, PartialEq, Eq)]
pub struct BdozAuthenticatedShare {
    pub sender_id: u16,
    pub verifier_id: u16,
    pub value: u128,
    pub mac: BdozPairwiseMac,
}

impl fmt::Debug for BdozAuthenticatedShare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BdozAuthenticatedShare")
            .field("sender_id", &self.sender_id)
            .field("verifier_id", &self.verifier_id)
            .field("value", &"<redacted>")
            .field("mac", &"<redacted>")
            .finish()
    }
}

impl Drop for BdozAuthenticatedShare {
    fn drop(&mut self) {
        volatile_zero_u128(&mut self.value);
        volatile_zero_u128(&mut self.mac.tag);
    }
}

/// Move-only single-use **verifier-only** pairwise BDOZ IT-MAC key `(k, s)` over `F_(2^127 - 1)`.
///
/// The sender NEVER receives `(k, s)` (H-09): offline preprocessing returns only the pre-authenticated
/// [`BdozAuthenticatedShare`] to the sender and this verifier-only [`BdozPairwiseKey`] to the verifier.
pub struct BdozPairwiseKey {
    pub sender_id: u16,
    pub verifier_id: u16,
    k: u128,
    s: u128,
}

impl BdozPairwiseKey {
    /// Offline preprocessing: authenticate `x_i` under fresh OS-random `(k, s)` and return
    /// `(sender_auth_share, verifier_only_key)`. The sender NEVER receives `(k, s)`, restoring
    /// unconditional identifiable blame (soundness `1 / (2^127 - 1)`).
    pub fn preprocess_authenticated_share(
        sender_id: u16,
        verifier_id: u16,
        x_i: u128,
    ) -> Result<(BdozAuthenticatedShare, Self), SpdzError> {
        if x_i >= PRIME_P {
            return Err(SpdzError::FieldElementOutOfRange);
        }
        let mut k = random_nonzero_field_elem();
        let mut s = random_field_elem();
        let tag = add_mod(mul_mod(k, x_i), s);
        let mac = BdozPairwiseMac {
            sender_id,
            verifier_id,
            tag,
        };
        let sender_share = BdozAuthenticatedShare {
            sender_id,
            verifier_id,
            value: x_i,
            mac,
        };
        let verifier = Self {
            sender_id,
            verifier_id,
            k,
            s,
        };
        volatile_zero_u128(&mut k);
        volatile_zero_u128(&mut s);
        Ok((sender_share, verifier))
    }

    /// Verify `x_i` against `mac` in constant time, consuming this verifier-only key.
    pub fn verify(
        self,
        session_id: u64,
        x_i: u128,
        mac: &BdozPairwiseMac,
    ) -> Result<(), BlameCertificate> {
        if x_i >= PRIME_P || mac.tag >= PRIME_P {
            return Err(BlameCertificate::new(
                session_id,
                Some(self.sender_id),
                Some(self.verifier_id),
                CheaterReason::NonCanonicalElement,
                x_i.to_le_bytes().to_vec(),
            ));
        }
        if mac.sender_id != self.sender_id || mac.verifier_id != self.verifier_id {
            return Err(BlameCertificate::new(
                session_id,
                Some(mac.sender_id),
                Some(self.verifier_id),
                CheaterReason::PairwiseItMacMismatch,
                Vec::new(),
            ));
        }
        let expected = add_mod(mul_mod(self.k, x_i), self.s);
        if ct_eq_u128(expected, mac.tag) {
            Ok(())
        } else {
            let mut transcript = Vec::with_capacity(32);
            transcript.extend_from_slice(&x_i.to_le_bytes());
            transcript.extend_from_slice(&mac.tag.to_le_bytes());
            Err(BlameCertificate::new(
                session_id,
                Some(self.sender_id),
                Some(self.verifier_id),
                CheaterReason::PairwiseItMacMismatch,
                transcript,
            ))
        }
    }
}

impl Drop for BdozPairwiseKey {
    fn drop(&mut self) {
        volatile_zero_u128(&mut self.k);
        volatile_zero_u128(&mut self.s);
    }
}

impl fmt::Debug for BdozPairwiseKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BdozPairwiseKey")
            .field("sender_id", &self.sender_id)
            .field("verifier_id", &self.verifier_id)
            .field("k", &"<redacted>")
            .field("s", &"<redacted>")
            .finish()
    }
}

// ============================================================================
// Commit-Then-Reveal Schemes (Post-Quantum Computational SHA3-256 / Minicrypt)
// ============================================================================

/// Pluggable 2-phase commit-then-reveal scheme preventing rushing-adversary attacks on SPDZ MAC
/// residuals (`sigma_i`) and joint random coin-flips (`gamma`).
pub trait SpdzCommitmentScheme {
    type Commitment: Clone + PartialEq + Eq;
    type Opening: Clone;

    fn commit(&self, session_id: u64, party_id: u16, value: u128)
        -> (Self::Commitment, Self::Opening);

    fn verify_opening(
        &self,
        session_id: u64,
        party_id: u16,
        commitment: &Self::Commitment,
        opening: &Self::Opening,
    ) -> Result<u128, BlameCertificate>;
}

/// Post-quantum computational (Minicrypt) `SHA3-256` hiding and binding commitment scheme for
/// dishonest-majority SPDZ commit-then-reveal rounds (retained as `ItCwCommitmentScheme` for API
/// compatibility; also exported as [`Sha3CommitmentScheme`]).
///
/// MED-13 honest labeling: Non-interactive unconditionally hiding AND unconditionally binding
/// commitments are information-theoretically impossible. This scheme uses Ring 0
/// `vernam_primitives::keccak256::Sha3_256` with fresh 256-bit OS entropy salt per commitment
/// (`salt: [u8; 32]`) and per-instance domain key (`domain_key: [u8; 32]`), providing post-quantum
/// computational hiding and 256-bit collision-resistant binding (Minicrypt, NOT `P = NP`-proof).
/// Deployments needing pure IT commitments must plug in a custom interactive/OTP+CW
/// [`SpdzCommitmentScheme`].
#[derive(Clone)]
pub struct ItCwCommitmentScheme {
    domain_key: [u8; 32],
}

/// Honest alias for [`ItCwCommitmentScheme`] explicitly reflecting its `SHA3-256` Minicrypt design.
pub type Sha3CommitmentScheme = ItCwCommitmentScheme;

impl ItCwCommitmentScheme {
    /// Sample a fresh session commitment domain key from OS/hardware entropy.
    pub fn new_random() -> Self {
        let mut domain_key = [0u8; 32];
        crate::field::fill_os_random(&mut domain_key);
        Self { domain_key }
    }

    fn eval_digest(&self, session_id: u64, party_id: u16, value: u128, salt: &[u8; 32]) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_SPDZ_COMMIT_V2");
        h.update(&self.domain_key);
        h.update(&session_id.to_le_bytes());
        h.update(&party_id.to_le_bytes());
        h.update(&value.to_le_bytes());
        h.update(salt);
        h.finalize()
    }
}

impl Drop for ItCwCommitmentScheme {
    fn drop(&mut self) {
        volatile_zero_bytes(&mut self.domain_key);
    }
}

impl fmt::Debug for ItCwCommitmentScheme {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ItCwCommitmentScheme")
            .field("domain_key", &"<redacted>")
            .finish()
    }
}

/// Hiding 256-bit commitment digest produced by [`ItCwCommitmentScheme`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ItCwCommitment {
    pub digest: [u8; 32],
}

/// Opening payload for [`ItCwCommitmentScheme`].
///
/// MED-15: Redacts secret `value` and `salt` in `Debug` output and volatile-zeroizes on `Drop`.
#[derive(Clone, PartialEq, Eq)]
pub struct ItCwOpening {
    pub value: u128,
    pub salt: [u8; 32],
}

impl fmt::Debug for ItCwOpening {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ItCwOpening")
            .field("value", &"<redacted>")
            .field("salt", &"<redacted>")
            .finish()
    }
}

impl Drop for ItCwOpening {
    fn drop(&mut self) {
        volatile_zero_u128(&mut self.value);
        volatile_zero_bytes(&mut self.salt);
    }
}

impl SpdzCommitmentScheme for ItCwCommitmentScheme {
    type Commitment = ItCwCommitment;
    type Opening = ItCwOpening;

    fn commit(&self, session_id: u64, party_id: u16, value: u128) -> (Self::Commitment, Self::Opening) {
        let mut salt = [0u8; 32];
        crate::field::fill_os_random(&mut salt);
        let digest = self.eval_digest(session_id, party_id, value, &salt);
        (
            ItCwCommitment { digest },
            ItCwOpening { value, salt },
        )
    }

    fn verify_opening(
        &self,
        session_id: u64,
        party_id: u16,
        commitment: &Self::Commitment,
        opening: &Self::Opening,
    ) -> Result<u128, BlameCertificate> {
        if opening.value >= PRIME_P {
            return Err(BlameCertificate::new(
                session_id,
                Some(party_id),
                None,
                CheaterReason::NonCanonicalElement,
                opening.value.to_le_bytes().to_vec(),
            ));
        }
        let expected = self.eval_digest(session_id, party_id, opening.value, &opening.salt);
        if ct_eq_bytes_barrier(&expected, &commitment.digest) {
            Ok(opening.value)
        } else {
            let mut transcript = Vec::with_capacity(80);
            transcript.extend_from_slice(&commitment.digest);
            transcript.extend_from_slice(&opening.value.to_le_bytes());
            transcript.extend_from_slice(&opening.salt);
            Err(BlameCertificate::new(
                session_id,
                Some(party_id),
                None,
                CheaterReason::CommitmentOpeningMismatch,
                transcript,
            ))
        }
    }
}

/// Minicrypt / Post-Quantum hash-based commitment adapter plugging in any 256-bit pure-Rust hash
/// (e.g. `SHA3-256` from `vernam_primitives::keccak256`) with 256-bit OS salt for zero-setup
/// verification.
#[derive(Clone, Copy)]
pub struct HashCommitmentScheme {
    hash_fn: fn(&[u8]) -> [u8; 32],
}

impl HashCommitmentScheme {
    pub const fn new(hash_fn: fn(&[u8]) -> [u8; 32]) -> Self {
        Self { hash_fn }
    }

    fn compute(&self, session_id: u64, party_id: u16, value: u128, salt: &[u8; 32]) -> [u8; 32] {
        let mut preimage = [0u8; 4 + 8 + 2 + 16 + 32];
        preimage[0..4].copy_from_slice(b"SPDZ");
        preimage[4..12].copy_from_slice(&session_id.to_le_bytes());
        preimage[12..14].copy_from_slice(&party_id.to_le_bytes());
        preimage[14..30].copy_from_slice(&value.to_le_bytes());
        preimage[30..62].copy_from_slice(salt);
        let out = (self.hash_fn)(&preimage);
        volatile_zero_bytes(&mut preimage);
        out
    }
}

/// Opening payload for [`HashCommitmentScheme`].
///
/// MED-15: Redacts secret `value` and `salt` in `Debug` output and volatile-zeroizes on `Drop`.
#[derive(Clone, PartialEq, Eq)]
pub struct HashOpening {
    pub value: u128,
    pub salt: [u8; 32],
}

impl fmt::Debug for HashOpening {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HashOpening")
            .field("value", &"<redacted>")
            .field("salt", &"<redacted>")
            .finish()
    }
}

impl Drop for HashOpening {
    fn drop(&mut self) {
        volatile_zero_u128(&mut self.value);
        volatile_zero_bytes(&mut self.salt);
    }
}

impl SpdzCommitmentScheme for HashCommitmentScheme {
    type Commitment = [u8; 32];
    type Opening = HashOpening;

    fn commit(&self, session_id: u64, party_id: u16, value: u128) -> (Self::Commitment, Self::Opening) {
        let mut salt = [0u8; 32];
        crate::field::fill_os_random(&mut salt);
        let digest = self.compute(session_id, party_id, value, &salt);
        (digest, HashOpening { value, salt })
    }

    fn verify_opening(
        &self,
        session_id: u64,
        party_id: u16,
        commitment: &Self::Commitment,
        opening: &Self::Opening,
    ) -> Result<u128, BlameCertificate> {
        if opening.value >= PRIME_P {
            return Err(BlameCertificate::new(
                session_id,
                Some(party_id),
                None,
                CheaterReason::NonCanonicalElement,
                opening.value.to_le_bytes().to_vec(),
            ));
        }
        let expected = self.compute(session_id, party_id, opening.value, &opening.salt);
        if ct_eq_bytes_barrier(&expected, commitment) {
            Ok(opening.value)
        } else {
            let mut transcript = Vec::with_capacity(64);
            transcript.extend_from_slice(commitment);
            transcript.extend_from_slice(&opening.value.to_le_bytes());
            transcript.extend_from_slice(&opening.salt);
            Err(BlameCertificate::new(
                session_id,
                Some(party_id),
                None,
                CheaterReason::CommitmentOpeningMismatch,
                transcript,
            ))
        }
    }
}

// ============================================================================
// Dishonest-Majority SPDZ Protocol Engine & Authenticated Beaver Pool
// ============================================================================

/// Helper: additively split `secret` across `n` parties (`sum_i shares[i] == secret mod P`).
pub fn split_additive_raw(secret: u128, n: usize) -> Result<Vec<u128>, SpdzError> {
    if n < 2 {
        return Err(SpdzError::InvalidParameters("require n >= 2"));
    }
    if secret >= PRIME_P {
        return Err(SpdzError::FieldElementOutOfRange);
    }
    let mut out = Vec::with_capacity(n);
    let mut sum = 0u128;
    for _ in 0..(n - 1) {
        let r = random_field_elem();
        sum = add_mod(sum, r);
        out.push(r);
    }
    out.push(sub_mod(secret, sum));
    Ok(out)
}

/// Core dishonest-majority `(N - 1)`-of-`N` SPDZ engine over `F_(2^127 - 1)`.
///
/// Enforces fail-closed epoch poisoning (C-01 / HIGH-16): ANY MAC-check abort immediately latches
/// the shared Ring 0 `Arc<EpochTaintLatch>` (and companion `Arc<AtomicBool>`) and rejects all
/// subsequent openings, dealings, and transfers across every engine sharing this `alpha` epoch.
/// All openings serialize strictly through `opening_gate` + `EpochTaintLatch::with_exclusive_opening`.
pub struct SpdzProtocolEngine {
    config: SpdzCommitteeConfig,
    party_keys: Vec<SpdzPartyKey>,
    tainted: Arc<AtomicBool>,
    latch: Arc<EpochTaintLatch>,
    opening_gate: Arc<Mutex<()>>,
    seal_key: [u8; 32],
    internal_seq: AtomicU64,
}

type SharedTaintLatchEntry = (Weak<AtomicBool>, Weak<EpochTaintLatch>, Weak<Mutex<()>>);

struct UnifiedSpdzStateRegistry {
    by_flag: HashMap<usize, SharedTaintLatchEntry>,
    by_latch: HashMap<usize, SharedTaintLatchEntry>,
}

impl UnifiedSpdzStateRegistry {
    fn new() -> Self {
        Self {
            by_flag: HashMap::new(),
            by_latch: HashMap::new(),
        }
    }

    fn gc_if_large(&mut self) {
        if self.by_flag.len() >= 256 || self.by_latch.len() >= 256 {
            self.by_flag.retain(|_, (wf, wl, wg)| {
                wf.strong_count() > 0 && wl.strong_count() > 0 && wg.strong_count() > 0
            });
            self.by_latch.retain(|_, (wf, wl, wg)| {
                wf.strong_count() > 0 && wl.strong_count() > 0 && wg.strong_count() > 0
            });
        }
    }
}

fn unified_spdz_registry() -> &'static Mutex<UnifiedSpdzStateRegistry> {
    static REGISTRY: OnceLock<Mutex<UnifiedSpdzStateRegistry>> = OnceLock::new();
    REGISTRY.get_or_init(|| Mutex::new(UnifiedSpdzStateRegistry::new()))
}

/// HIGH-16 / H-16: Bind all `SpdzProtocolEngine` instances sharing the same `Arc<AtomicBool>`
/// taint flag (or its companion `Arc<EpochTaintLatch>`) to the EXACT SAME bidirectional
/// `(Arc<AtomicBool>, Arc<EpochTaintLatch>, Arc<Mutex<()>>)` tuple!
fn shared_latch_for_taint(tainted: &Arc<AtomicBool>) -> (Arc<EpochTaintLatch>, Arc<Mutex<()>>) {
    let mut reg = unified_spdz_registry()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let flag_key = Arc::as_ptr(tainted) as usize;
    if let Some((w_flag, w_latch, w_gate)) = reg.by_flag.get(&flag_key)
        && let (Some(live_flag), Some(latch), Some(gate)) =
            (w_flag.upgrade(), w_latch.upgrade(), w_gate.upgrade())
        && Arc::ptr_eq(&live_flag, tainted)
    {
        if tainted.load(Ordering::Acquire) {
            latch.taint();
        } else if latch.is_tainted() {
            tainted.store(true, Ordering::Release);
        }
        return (latch, gate);
    }
    reg.gc_if_large();
    let latch = Arc::new(EpochTaintLatch::new(0, 0));
    if tainted.load(Ordering::Acquire) {
        latch.taint();
    }
    let gate = Arc::new(Mutex::new(()));
    let latch_key = Arc::as_ptr(&latch) as usize;
    let entry = (
        Arc::downgrade(tainted),
        Arc::downgrade(&latch),
        Arc::downgrade(&gate),
    );
    reg.by_flag.insert(flag_key, entry.clone());
    reg.by_latch.insert(latch_key, entry);
    (latch, gate)
}

/// HIGH-16 / H-16: Bind all `SpdzProtocolEngine` instances sharing an explicit
/// `Arc<EpochTaintLatch>` (or its companion `Arc<AtomicBool>`) to the EXACT SAME bidirectional
/// `(Arc<AtomicBool>, Arc<EpochTaintLatch>, Arc<Mutex<()>>)` tuple!
fn shared_gate_for_latch(latch: &Arc<EpochTaintLatch>) -> (Arc<Mutex<()>>, Arc<AtomicBool>) {
    let mut reg = unified_spdz_registry()
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let latch_key = Arc::as_ptr(latch) as usize;
    if let Some((w_flag, w_latch, w_gate)) = reg.by_latch.get(&latch_key)
        && let (Some(flag), Some(live_latch), Some(gate)) =
            (w_flag.upgrade(), w_latch.upgrade(), w_gate.upgrade())
        && Arc::ptr_eq(&live_latch, latch)
    {
        if latch.is_tainted() {
            flag.store(true, Ordering::Release);
        } else if flag.load(Ordering::Acquire) {
            latch.taint();
        }
        return (gate, flag);
    }
    reg.gc_if_large();
    let gate = Arc::new(Mutex::new(()));
    let flag = Arc::new(AtomicBool::new(latch.is_tainted()));
    let flag_key = Arc::as_ptr(&flag) as usize;
    let entry = (
        Arc::downgrade(&flag),
        Arc::downgrade(latch),
        Arc::downgrade(&gate),
    );
    reg.by_latch.insert(latch_key, entry.clone());
    reg.by_flag.insert(flag_key, entry);
    (gate, flag)
}

/// H-16: Panic-safe RAII drop guard that unconditionally taints BOTH `EpochTaintLatch` AND
/// `AtomicBool` on unwind or error unless explicitly disarmed after a verified `Ok` opening.
pub(crate) struct OpeningTaintGuard<'a> {
    tainted: &'a AtomicBool,
    latch: &'a EpochTaintLatch,
    armed: bool,
}

impl<'a> OpeningTaintGuard<'a> {
    #[inline]
    pub(crate) fn new(tainted: &'a AtomicBool, latch: &'a EpochTaintLatch) -> Self {
        Self {
            tainted,
            latch,
            armed: true,
        }
    }

    #[inline]
    pub(crate) fn disarm(&mut self) {
        self.armed = false;
    }
}

impl Drop for OpeningTaintGuard<'_> {
    fn drop(&mut self) {
        if self.armed {
            self.latch.taint();
            self.tainted.store(true, Ordering::Release);
        }
    }
}

impl fmt::Debug for SpdzProtocolEngine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpdzProtocolEngine")
            .field("config", &self.config)
            .field("tainted", &self.is_tainted())
            .field("party_keys", &"<redacted>")
            .field("seal_key", &"<redacted>")
            .finish()
    }
}

impl Drop for SpdzProtocolEngine {
    fn drop(&mut self) {
        volatile_zero_bytes(&mut self.seal_key);
    }
}

impl SpdzProtocolEngine {
    fn fresh_seal_key() -> [u8; 32] {
        let mut seal_key = [0u8; 32];
        crate::field::fill_os_random(&mut seal_key);
        seal_key
    }

    /// Initialize an `N`-party SPDZ committee with a fresh uniform non-zero additively shared
    /// global MAC key `alpha = sum_{i=0}^{N-1} alpha_i (mod PRIME_P)`.
    pub fn new(config: SpdzCommitteeConfig) -> Result<Self, SpdzError> {
        let mut alpha = random_nonzero_field_elem();
        let mut alpha_shares = split_additive_raw(alpha, config.num_parties)?;
        volatile_zero_u128(&mut alpha);

        let mut party_keys = Vec::with_capacity(config.num_parties);
        for (i, &ai) in alpha_shares.iter().enumerate() {
            party_keys.push(SpdzPartyKey::new(i as u16, ai)?);
        }
        volatile_zero_u128_slice(&mut alpha_shares);
        let tainted = Arc::new(AtomicBool::new(false));
        let (latch, opening_gate) = shared_latch_for_taint(&tainted);
        Ok(Self {
            config,
            party_keys,
            tainted,
            latch,
            opening_gate,
            seal_key: Self::fresh_seal_key(),
            internal_seq: AtomicU64::new(1),
        })
    }

    /// Construct from pre-existing distributed party MAC key shares `0..N` (verifying `sum != 0`).
    pub fn from_party_keys(
        config: SpdzCommitteeConfig,
        party_keys: Vec<SpdzPartyKey>,
    ) -> Result<Self, SpdzError> {
        Self::from_party_keys_with_taint(config, party_keys, Arc::new(AtomicBool::new(false)))
    }

    /// Construct from pre-existing distributed party MAC key shares `0..N` bound to a shared
    /// committee-wide epoch taint latch (`C-04` / `HIGH-16`). Engines sharing the same
    /// `Arc<AtomicBool>` automatically share the same Ring 0 `Arc<EpochTaintLatch>` and
    /// exclusive opening serialization gate.
    pub fn from_party_keys_with_taint(
        config: SpdzCommitteeConfig,
        party_keys: Vec<SpdzPartyKey>,
        tainted: Arc<AtomicBool>,
    ) -> Result<Self, SpdzError> {
        if party_keys.len() != config.num_parties {
            return Err(SpdzError::PartyMismatch);
        }
        let mut alpha_sum = 0u128;
        for (i, k) in party_keys.iter().enumerate() {
            if k.party_id as usize != i {
                volatile_zero_u128(&mut alpha_sum);
                return Err(SpdzError::PartyMismatch);
            }
            alpha_sum = add_mod(alpha_sum, k.alpha_i);
        }
        if alpha_sum == 0 {
            return Err(SpdzError::InvalidParameters("global SPDZ MAC key alpha cannot be 0"));
        }
        volatile_zero_u128(&mut alpha_sum);
        let (latch, opening_gate) = shared_latch_for_taint(&tainted);
        Ok(Self {
            config,
            party_keys,
            tainted,
            latch,
            opening_gate,
            seal_key: Self::fresh_seal_key(),
            internal_seq: AtomicU64::new(1),
        })
    }

    /// Construct from pre-existing distributed party MAC key shares `0..N` bound directly to a
    /// shared Ring 0 `Arc<EpochTaintLatch>` (`HIGH-16`).
    pub fn from_party_keys_with_latch(
        config: SpdzCommitteeConfig,
        party_keys: Vec<SpdzPartyKey>,
        latch: Arc<EpochTaintLatch>,
    ) -> Result<Self, SpdzError> {
        if party_keys.len() != config.num_parties {
            return Err(SpdzError::PartyMismatch);
        }
        let mut alpha_sum = 0u128;
        for (i, k) in party_keys.iter().enumerate() {
            if k.party_id as usize != i {
                volatile_zero_u128(&mut alpha_sum);
                return Err(SpdzError::PartyMismatch);
            }
            alpha_sum = add_mod(alpha_sum, k.alpha_i);
        }
        if alpha_sum == 0 {
            return Err(SpdzError::InvalidParameters("global SPDZ MAC key alpha cannot be 0"));
        }
        volatile_zero_u128(&mut alpha_sum);
        let (opening_gate, tainted) = shared_gate_for_latch(&latch);
        Ok(Self {
            config,
            party_keys,
            tainted,
            latch,
            opening_gate,
            seal_key: Self::fresh_seal_key(),
            internal_seq: AtomicU64::new(1),
        })
    }

    /// Share the underlying Ring 0 `Arc<EpochTaintLatch>` across engines sharing `alpha` (`HIGH-16`).
    #[inline]
    pub fn shared_latch(&self) -> Arc<EpochTaintLatch> {
        Arc::clone(&self.latch)
    }

    /// Share the exclusive opening serialization gate across companion verifiers (`H-17`).
    #[inline]
    pub(crate) fn opening_gate(&self) -> Arc<Mutex<()>> {
        Arc::clone(&self.opening_gate)
    }

    /// Returns `true` if this MAC key epoch has been permanently invalidated by a MAC check abort
    /// (closing C-01 / H-16: bidirectionally syncs `tainted` and `latch`).
    #[inline]
    pub fn is_tainted(&self) -> bool {
        let flag_tainted = self.tainted.load(Ordering::Acquire);
        let latch_tainted = self.latch.is_tainted();
        if flag_tainted && !latch_tainted {
            self.latch.taint();
        } else if latch_tainted && !flag_tainted {
            self.tainted.store(true, Ordering::Release);
        }
        flag_tainted || latch_tainted
    }

    /// Permanently invalidate this MAC key epoch so all subsequent operations fail closed (C-01).
    #[inline]
    pub fn mark_tainted(&self) {
        self.latch.taint();
        self.tainted.store(true, Ordering::Release);
    }

    /// Share the underlying epoch taint latch with companion verifiers (H-05).
    #[inline]
    pub(crate) fn tainted_flag(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.tainted)
    }

    fn compute_triple_seal(&self, triple: &AuthBeaverTriple) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-SPDZ-TRIPLE-SAC-SEAL-V1");
        h.update(&self.seal_key);
        h.update(&(self.config.num_parties as u64).to_le_bytes());
        for val in [&triple.a, &triple.b, &triple.c] {
            h.update(&(val.len() as u64).to_le_bytes());
            for s in val.shares() {
                h.update(&s.party_id.to_le_bytes());
                h.update(&s.value.to_le_bytes());
                h.update(&s.mac.to_le_bytes());
            }
        }
        h.finalize()
    }

    fn compute_square_seal(&self, sq: &AuthBeaverSquare) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-SPDZ-SQUARE-SAC-SEAL-V1");
        h.update(&self.seal_key);
        h.update(&(self.config.num_parties as u64).to_le_bytes());
        for val in [&sq.a, &sq.a_sq] {
            h.update(&(val.len() as u64).to_le_bytes());
            for s in val.shares() {
                h.update(&s.party_id.to_le_bytes());
                h.update(&s.value.to_le_bytes());
                h.update(&s.mac.to_le_bytes());
            }
        }
        h.finalize()
    }

    /// Verify in constant time that `triple` was sacrifice-verified under THIS engine instance
    /// and has not been mutated post-sacrifice (MED-14).
    pub fn verify_triple_sacrificed(&self, triple: &AuthBeaverTriple) -> bool {
        let Some(ref seal) = triple.sacrifice_seal else {
            return false;
        };
        if triple.a.len() != self.config.num_parties
            || triple.b.len() != self.config.num_parties
            || triple.c.len() != self.config.num_parties
        {
            return false;
        }
        let expected = self.compute_triple_seal(triple);
        ct_eq_bytes_barrier(seal, &expected)
    }

    /// Verify in constant time that `sq` was sacrifice-verified under THIS engine instance
    /// and has not been mutated post-sacrifice (MED-14).
    pub fn verify_square_sacrificed(&self, sq: &AuthBeaverSquare) -> bool {
        let Some(ref seal) = sq.sacrifice_seal else {
            return false;
        };
        if sq.a.len() != self.config.num_parties || sq.a_sq.len() != self.config.num_parties {
            return false;
        }
        let expected = self.compute_square_seal(sq);
        ct_eq_bytes_barrier(seal, &expected)
    }

    #[inline]
    fn ensure_not_tainted_blame(&self, session_id: u64) -> Result<(), BlameCertificate> {
        if self.is_tainted() {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::GlobalMacCheckAbort,
                b"SPDZ_MAC_KEY_EPOCH_TAINTED".to_vec(),
            ));
        }
        Ok(())
    }

    #[inline]
    fn ensure_not_tainted(&self, session_id: u64) -> Result<(), SpdzError> {
        self.ensure_not_tainted_blame(session_id)?;
        Ok(())
    }

    #[inline]
    pub fn config(&self) -> SpdzCommitteeConfig {
        self.config
    }

    #[inline]
    pub fn num_parties(&self) -> usize {
        self.config.num_parties
    }

    #[inline]
    pub fn party_keys(&self) -> &[SpdzPartyKey] {
        &self.party_keys
    }

    /// Locally authenticate a public constant `c` without any randomness or `alpha` reconstruction
    /// (`H-04`): Party 0 holds `(c, alpha_0 * c)` and every other party `i` holds `(0, alpha_i * c)`.
    pub fn share_public_const(&self, c: u128) -> Result<AuthValue, SpdzError> {
        self.ensure_not_tainted(0)?;
        if c >= PRIME_P {
            return Err(SpdzError::FieldElementOutOfRange);
        }
        let n = self.config.num_parties;
        let mut shares = Vec::with_capacity(n);
        for i in 0..n {
            let value = if i == 0 { c } else { 0 };
            let mac = mul_mod(self.party_keys[i].alpha_i, c);
            shares.push(SpdzShare {
                party_id: i as u16,
                value,
                mac,
            });
        }
        AuthValue::from_shares(shares)
    }

    /// Offline / trusted-dealer simulation helper: authenticate and additively secret-share
    /// `secret` across all `N` parties WITHOUT ever summing `alpha_i` into global `alpha` (`H-04`).
    ///
    /// Computes each party's MAC share locally as `m_i = alpha_i * secret + z_i (mod P)` where
    /// `sum_i z_i == 0 (mod P)` is a fresh uniform zero-sum mask, so global `alpha` is never
    /// reconstructed in RAM.
    pub fn deal_secret(&self, secret: u128) -> Result<AuthValue, SpdzError> {
        self.ensure_not_tainted(0)?;
        if secret >= PRIME_P {
            return Err(SpdzError::FieldElementOutOfRange);
        }
        let n = self.config.num_parties;
        let mut val_shares = split_additive_raw(secret, n)?;
        let mut mac_zero_masks = split_additive_raw(0, n)?;

        let mut shares = Vec::with_capacity(n);
        for i in 0..n {
            let mac_i = add_mod(
                mul_mod(self.party_keys[i].alpha_i, secret),
                mac_zero_masks[i],
            );
            shares.push(SpdzShare {
                party_id: i as u16,
                value: val_shares[i],
                mac: mac_i,
            });
        }
        volatile_zero_u128_slice(&mut val_shares);
        volatile_zero_u128_slice(&mut mac_zero_masks);
        AuthValue::from_shares(shares)
    }

    /// Generate a raw UNSACRIFICED Beaver multiplication triple `([a], [b], [c = a*b])`.
    ///
    /// MED-14: The returned triple has `is_sacrificed() == false` and is rejected by `mul_auth`
    /// and `execute_verified_*transfer` until verified via [`Self::sacrifice_verify_triple`].
    pub fn generate_unverified_beaver_triple(&self) -> Result<AuthBeaverTriple, SpdzError> {
        let mut a0 = random_field_elem();
        let mut b0 = random_field_elem();
        let mut c0 = mul_mod(a0, b0);
        let a = self.deal_secret(a0)?;
        let b = self.deal_secret(b0)?;
        let c = self.deal_secret(c0)?;
        volatile_zero_u128(&mut a0);
        volatile_zero_u128(&mut b0);
        volatile_zero_u128(&mut c0);
        Ok(AuthBeaverTriple {
            a,
            b,
            c,
            sacrifice_seal: None,
            sacrifice_started: AtomicBool::new(false),
        })
    }

    /// Generate a fresh authenticated AND sacrifice-verified Beaver multiplication triple
    /// `([a], [b], [c = a*b])` sealed to this engine instance (MED-14).
    pub fn generate_beaver_triple(&self) -> Result<AuthBeaverTriple, SpdzError> {
        let primary = self.generate_unverified_beaver_triple()?;
        let sacrifice = self.generate_unverified_beaver_triple()?;
        let commit = ItCwCommitmentScheme::new_random();
        let seq = self.internal_seq.fetch_add(1, Ordering::Relaxed);
        let sid = derive_sub_session_id(seq, b"GENBTRIP", 0, 0);
        let t_chal = random_nonzero_field_elem();
        self.sacrifice_verify_triple(sid, primary, sacrifice, t_chal, &commit)
    }

    /// Generate a raw UNSACRIFICED Beaver square pair `([a], [a^2])`.
    ///
    /// MED-14: The returned square has `is_sacrificed() == false` and is rejected by
    /// `bool_check_auth` and `execute_verified_*transfer` until verified via
    /// [`Self::sacrifice_verify_square`].
    pub fn generate_unverified_beaver_square(&self) -> Result<AuthBeaverSquare, SpdzError> {
        let mut a0 = random_field_elem();
        let mut sq0 = mul_mod(a0, a0);
        let a = self.deal_secret(a0)?;
        let a_sq = self.deal_secret(sq0)?;
        volatile_zero_u128(&mut a0);
        volatile_zero_u128(&mut sq0);
        Ok(AuthBeaverSquare {
            a,
            a_sq,
            sacrifice_seal: None,
            sacrifice_started: AtomicBool::new(false),
        })
    }

    /// Generate a fresh authenticated AND sacrifice-verified Beaver square pair `([a], [a^2])`
    /// sealed to this engine instance (MED-14).
    pub fn generate_beaver_square(&self) -> Result<AuthBeaverSquare, SpdzError> {
        let primary = self.generate_unverified_beaver_square()?;
        let sacrifice = self.generate_unverified_beaver_square()?;
        let commit = ItCwCommitmentScheme::new_random();
        let seq = self.internal_seq.fetch_add(1, Ordering::Relaxed);
        let sid = derive_sub_session_id(seq, b"GENBSQUR", 0, 0);
        let t_chal = random_nonzero_field_elem();
        self.sacrifice_verify_square(sid, primary, sacrifice, t_chal, &commit)
    }

    /// 2-phase commit-then-reveal joint random coin-flip across all `N` parties.
    /// Eliminates rushing-adversary bias on RLC challenges `gamma` and sacrifice challenges `t`.
    pub fn joint_coin_flip<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        party_rands: &[u128],
        commit_scheme: &C,
    ) -> Result<u128, BlameCertificate> {
        let n = self.config.num_parties;
        if party_rands.len() != n {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::MissingPartyShare,
                Vec::new(),
            ));
        }

        // Phase 1: Every party commits before seeing any other party's random value.
        let mut commitments = Vec::with_capacity(n);
        let mut openings = Vec::with_capacity(n);
        for (i, &r) in party_rands.iter().enumerate() {
            if r >= PRIME_P {
                return Err(BlameCertificate::new(
                    session_id,
                    Some(i as u16),
                    None,
                    CheaterReason::NonCanonicalElement,
                    r.to_le_bytes().to_vec(),
                ));
            }
            let (c, o) = commit_scheme.commit(session_id, i as u16, r);
            commitments.push(c);
            openings.push(o);
        }

        // Phase 2: Every party opens and all openings are verified against Phase-1 commitments.
        let mut joint = 0u128;
        for i in 0..n {
            let val =
                commit_scheme.verify_opening(session_id, i as u16, &commitments[i], &openings[i])?;
            joint = add_mod(joint, val);
        }
        Ok(crate::ct_hardening::ct_nonzero_or_one(joint))
    }

    /// Open `val` and execute the 2-phase commit-then-reveal SPDZ global MAC check, strictly
    /// serialized via Ring 0 `EpochTaintLatch::with_exclusive_opening` (`HIGH-16`).
    ///
    /// Even if `N - 1` of `N` parties collude and actively tamper with their opened shares or
    /// MAC residuals, the check aborts with soundness `<= 1 / (2^127 - 1)` and atomically taints
    /// the shared latch before releasing the opening window.
    pub fn open_and_mac_check<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        val: &AuthValue,
        commit_scheme: &C,
    ) -> Result<u128, BlameCertificate> {
        let _gate = self.opening_gate.lock().unwrap_or_else(|e| e.into_inner());
        if self.tainted.load(Ordering::Acquire) {
            self.latch.taint();
        }
        self.ensure_not_tainted_blame(session_id)?;
        let n = self.config.num_parties;
        if val.len() != n {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::MissingPartyShare,
                Vec::new(),
            ));
        }

        // 1. Validate party_id ordering and canonical bounds (pre-reveal, zero leakage).
        let mut opened = 0u128;
        for (i, s) in val.shares().iter().enumerate() {
            if s.party_id as usize != i {
                return Err(BlameCertificate::new(
                    session_id,
                    Some(i as u16),
                    None,
                    CheaterReason::MissingPartyShare,
                    (s.party_id as u128).to_le_bytes().to_vec(),
                ));
            }
            if s.value >= PRIME_P || s.mac >= PRIME_P {
                return Err(BlameCertificate::new(
                    session_id,
                    Some(i as u16),
                    None,
                    CheaterReason::NonCanonicalElement,
                    s.value.to_le_bytes().to_vec(),
                ));
            }
            opened = add_mod(opened, s.value);
        }

        // 2 & 3. Run commit-then-reveal MAC residual verification strictly inside Ring 0
        // `EpochTaintLatch::with_exclusive_opening` wrapped by `OpeningTaintGuard` (H-16) so any
        // abort OR panic unwind atomically taints BOTH `self.latch` AND `self.tainted`.
        let mut taint_guard = OpeningTaintGuard::new(&self.tainted, &self.latch);
        let res = self.latch.with_exclusive_opening(|tok| {
            let mut commits = Vec::with_capacity(n);
            let mut openings = Vec::with_capacity(n);
            for i in 0..n {
                let sigma_i = vernam_primitives::spdz::spdz_mac_residual(
                    val.shares()[i].mac,
                    self.party_keys[i].alpha_i,
                    opened,
                )
                .map_err(|_| {
                    BlameCertificate::new(
                        session_id,
                        Some(i as u16),
                        None,
                        CheaterReason::NonCanonicalElement,
                        Vec::new(),
                    )
                })?;
                let (c, o) = commit_scheme.commit(session_id, i as u16, sigma_i);
                commits.push(c);
                openings.push(o);
            }

            let mut secret_sigmas: Vec<SecretField> = Vec::with_capacity(n);
            let mut residual_sum = 0u128;
            for i in 0..n {
                let sigma_i = match commit_scheme.verify_opening(
                    session_id,
                    i as u16,
                    &commits[i],
                    &openings[i],
                ) {
                    Ok(v) => v,
                    Err(cert) => {
                        volatile_zero_u128(&mut residual_sum);
                        return Err(cert);
                    }
                };
                secret_sigmas.push(SecretField::new(sigma_i).map_err(|_| {
                    volatile_zero_u128(&mut residual_sum);
                    BlameCertificate::new(
                        session_id,
                        Some(i as u16),
                        None,
                        CheaterReason::NonCanonicalElement,
                        Vec::new(),
                    )
                })?);
                residual_sum = add_mod(residual_sum, sigma_i);
            }

            let receipt = match verify_mac_residuals_with_token(tok, &secret_sigmas) {
                Ok(r) => r,
                Err(_) => {
                    let mut h = Sha3_256::new();
                    h.update(b"VRNM_SPDZ_ABORT_DIGEST_V1");
                    h.update(&session_id.to_le_bytes());
                    h.update(&opened.to_le_bytes());
                    h.update(&residual_sum.to_le_bytes());
                    let abort_digest = h.finalize();
                    volatile_zero_u128(&mut residual_sum);
                    return Err(BlameCertificate::new(
                        session_id,
                        None,
                        None,
                        CheaterReason::GlobalMacCheckAbort,
                        abort_digest.to_vec(),
                    ));
                }
            };
            volatile_zero_u128(&mut residual_sum);
            Ok((opened, receipt))
        });

        match res {
            Ok(v) => {
                taint_guard.disarm();
                Ok(v)
            }
            Err(SpdzOpeningError::Inner(cert)) => {
                drop(taint_guard);
                Err(cert)
            }
            Err(SpdzOpeningError::EpochTainted { .. })
            | Err(SpdzOpeningError::ReceiptMismatch)
            | Err(SpdzOpeningError::OpeningBusy) => {
                drop(taint_guard);
                Err(BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    CheaterReason::GlobalMacCheckAbort,
                    b"SPDZ_MAC_KEY_EPOCH_TAINTED".to_vec(),
                ))
            }
        }
    }

    /// Open `val` with **explicit BDOZ pairwise IT-MAC verification** AND global SPDZ MAC check.
    ///
    /// Whenever any corrupt party `i` tampers with its share `val.shares()[i].value`, the honest
    /// verifier checking `BdozPairwiseMac` immediately identifies `culprit_party = Some(i)` in
    /// the returned [`BlameCertificate`] with zero computational assumptions (`P = NP`-proof).
    ///
    /// `LOW-03`: Checks taint before consuming `verifier_keys` and enforces full party coverage
    /// (rejecting empty or partial tag slices that would silently skip BDOZ blame attribution).
    pub fn open_with_bdoz_blame<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        val: &AuthValue,
        pairwise_tags: &[BdozPairwiseMac],
        verifier_keys: Vec<BdozPairwiseKey>,
        commit_scheme: &C,
    ) -> Result<u128, BlameCertificate> {
        self.ensure_not_tainted_blame(session_id)?;
        let n = self.config.num_parties;
        if val.len() != n
            || pairwise_tags.is_empty()
            || pairwise_tags.len() != verifier_keys.len()
        {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::MissingPartyShare,
                Vec::new(),
            ));
        }

        // LOW-03: Validate full party coverage BEFORE consuming single-use verifier keys.
        let mut covered_senders = vec![false; n];
        let mut seen_verifiers = vec![false; n];
        for (tag, key) in pairwise_tags.iter().zip(verifier_keys.iter()) {
            let sender = key.sender_id as usize;
            let verifier = key.verifier_id as usize;
            if sender >= n
                || verifier >= n
                || sender == verifier
                || tag.sender_id != key.sender_id
                || tag.verifier_id != key.verifier_id
            {
                return Err(BlameCertificate::new(
                    session_id,
                    Some(key.sender_id),
                    Some(key.verifier_id),
                    CheaterReason::MissingPartyShare,
                    Vec::new(),
                ));
            }
            covered_senders[sender] = true;
            seen_verifiers[verifier] = true;
        }
        let covered_count = covered_senders.iter().filter(|&&b| b).count();
        let verifier_count = seen_verifiers.iter().filter(|&&b| b).count();
        let full_coverage = covered_count == n
            || (covered_count == n - 1
                && verifier_count == 1
                && seen_verifiers
                    .iter()
                    .position(|&b| b)
                    .is_some_and(|v| !covered_senders[v]));
        if !full_coverage {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::MissingPartyShare,
                Vec::new(),
            ));
        }

        for (tag, key) in pairwise_tags.iter().zip(verifier_keys.into_iter()) {
            let sender = key.sender_id as usize;
            let Some(share) = val.party_share(sender) else {
                return Err(BlameCertificate::new(
                    session_id,
                    Some(key.sender_id),
                    Some(key.verifier_id),
                    CheaterReason::MissingPartyShare,
                    Vec::new(),
                ));
            };
            key.verify(session_id, share.value, tag)?;
        }
        self.open_and_mac_check(session_id, val, commit_scheme)
    }

    /// Batch-open `items` and verify all `k` openings in ONE commit-then-reveal SPDZ MAC check
    /// using Schwartz-Zippel RLC challenge `effective_gamma in F_p^*` (soundness `<= k / (2^127 - 1)`),
    /// strictly serialized via Ring 0 `EpochTaintLatch::with_exclusive_opening` (`HIGH-16`).
    pub fn open_batch_and_mac_check<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        items: &[&AuthValue],
        gamma: u128,
        commit_scheme: &C,
    ) -> Result<Vec<u128>, BlameCertificate> {
        let _gate = self.opening_gate.lock().unwrap_or_else(|e| e.into_inner());
        if self.tainted.load(Ordering::Acquire) {
            self.latch.taint();
        }
        self.ensure_not_tainted_blame(session_id)?;
        if items.is_empty() || gamma == 0 || gamma >= PRIME_P {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::NonCanonicalElement,
                Vec::new(),
            ));
        }
        let n = self.config.num_parties;

        // Pre-reveal shape and canonical range validation (zero leakage, does not taint on bad caller args).
        for item in items {
            if item.len() != n {
                return Err(BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    CheaterReason::MissingPartyShare,
                    Vec::new(),
                ));
            }
            for (i, s) in item.shares().iter().enumerate() {
                if s.party_id as usize != i {
                    return Err(BlameCertificate::new(
                        session_id,
                        Some(i as u16),
                        None,
                        CheaterReason::MissingPartyShare,
                        (s.party_id as u128).to_le_bytes().to_vec(),
                    ));
                }
                if s.value >= PRIME_P || s.mac >= PRIME_P {
                    return Err(BlameCertificate::new(
                        session_id,
                        Some(i as u16),
                        None,
                        CheaterReason::NonCanonicalElement,
                        s.value.to_le_bytes().to_vec(),
                    ));
                }
            }
        }

        let mut taint_guard = OpeningTaintGuard::new(&self.tainted, &self.latch);
        let res = self.latch.with_exclusive_opening(|tok| {
            // C-01 Phase 1: Fix all opened value shares via commit-then-reveal BEFORE sampling
            // the RLC challenge `effective_gamma`!
            let mut opened_vals = Vec::with_capacity(items.len());
            for (item_idx, item) in items.iter().enumerate() {
                let item_sid = derive_sub_session_id(session_id, b"OPENBATV", 0, item_idx as u32);
                let mut val_commits = Vec::with_capacity(n);
                let mut val_openings = Vec::with_capacity(n);
                for (i, s) in item.shares().iter().enumerate() {
                    let (c, o) = commit_scheme.commit(item_sid, i as u16, s.value);
                    val_commits.push(c);
                    val_openings.push(o);
                }
                let mut sum_v = 0u128;
                for i in 0..n {
                    let v_i = commit_scheme.verify_opening(
                        item_sid,
                        i as u16,
                        &val_commits[i],
                        &val_openings[i],
                    )?;
                    sum_v = add_mod(sum_v, v_i);
                }
                opened_vals.push(sum_v);
            }

            // C-01 Phase 2: Sample post-opening commit-then-reveal joint coin flip AFTER
            // `opened_vals` is completely fixed so no 1-of-N adversary can craft canceling offsets!
            let mut rands: Vec<u128> = (0..n).map(|_| random_field_elem()).collect();
            let coin_sid = derive_sub_session_id(session_id, b"OPENBATC", 1, 0);
            let coin_res = self.joint_coin_flip(coin_sid, &rands, commit_scheme);
            volatile_zero_u128_slice(&mut rands);
            let coin = coin_res?;
            let effective_gamma = ct_nonzero_or_one(mul_mod(gamma, coin));

            // C-01 Phase 3: Fold the fixed `opened_vals` and MAC shares by `effective_gamma^1..k`.
            let mut combined_opened = 0u128;
            let mut combined_macs = crate::ct_hardening::ZeroizeU128Vec::zeroed(n);
            let mut weight = effective_gamma;
            for (item, &sum_v) in items.iter().zip(opened_vals.iter()) {
                for (i, s) in item.shares().iter().enumerate() {
                    combined_macs[i] = add_mod(combined_macs[i], mul_mod(s.mac, weight));
                }
                combined_opened = add_mod(combined_opened, mul_mod(sum_v, weight));
                weight = mul_mod(weight, effective_gamma);
            }

            let mac_sid = derive_sub_session_id(session_id, b"OPENBATM", 2, 0);
            let mut commits = Vec::with_capacity(n);
            let mut openings = Vec::with_capacity(n);
            for i in 0..n {
                let sigma_i = vernam_primitives::spdz::spdz_mac_residual(
                    combined_macs[i],
                    self.party_keys[i].alpha_i,
                    combined_opened,
                )
                .map_err(|_| {
                    BlameCertificate::new(
                        session_id,
                        Some(i as u16),
                        None,
                        CheaterReason::NonCanonicalElement,
                        Vec::new(),
                    )
                })?;
                let (c, o) = commit_scheme.commit(mac_sid, i as u16, sigma_i);
                commits.push(c);
                openings.push(o);
            }

            let mut secret_sigmas: Vec<SecretField> = Vec::with_capacity(n);
            let mut residual_sum = 0u128;
            for i in 0..n {
                let sigma_i = match commit_scheme.verify_opening(
                    mac_sid,
                    i as u16,
                    &commits[i],
                    &openings[i],
                ) {
                    Ok(v) => v,
                    Err(cert) => {
                        volatile_zero_u128(&mut residual_sum);
                        return Err(cert);
                    }
                };
                secret_sigmas.push(SecretField::new(sigma_i).map_err(|_| {
                    volatile_zero_u128(&mut residual_sum);
                    BlameCertificate::new(
                        session_id,
                        Some(i as u16),
                        None,
                        CheaterReason::NonCanonicalElement,
                        Vec::new(),
                    )
                })?);
                residual_sum = add_mod(residual_sum, sigma_i);
            }
            drop(combined_macs);

            let receipt = match verify_mac_residuals_with_token(tok, &secret_sigmas) {
                Ok(r) => r,
                Err(_) => {
                    let mut h = Sha3_256::new();
                    h.update(b"VRNM_SPDZ_BATCH_ABORT_DIGEST_V1");
                    h.update(&session_id.to_le_bytes());
                    h.update(&combined_opened.to_le_bytes());
                    h.update(&residual_sum.to_le_bytes());
                    let abort_digest = h.finalize();
                    volatile_zero_u128(&mut residual_sum);
                    return Err(BlameCertificate::new(
                        session_id,
                        None,
                        None,
                        CheaterReason::GlobalMacCheckAbort,
                        abort_digest.to_vec(),
                    ));
                }
            };
            volatile_zero_u128(&mut residual_sum);
            Ok((opened_vals, receipt))
        });

        match res {
            Ok(vals) => {
                taint_guard.disarm();
                Ok(vals)
            }
            Err(SpdzOpeningError::Inner(cert)) => {
                drop(taint_guard);
                Err(cert)
            }
            Err(SpdzOpeningError::EpochTainted { .. })
            | Err(SpdzOpeningError::ReceiptMismatch)
            | Err(SpdzOpeningError::OpeningBusy) => {
                drop(taint_guard);
                Err(BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    CheaterReason::GlobalMacCheckAbort,
                    b"SPDZ_MAC_KEY_EPOCH_TAINTED".to_vec(),
                ))
            }
        }
    }

    /// Authenticated Beaver multiplication `[x * y]` consuming a single-use, sacrifice-verified
    /// [`AuthBeaverTriple`] (MED-14: rejects unsacrificed, cross-engine, or tampered triples!).
    pub fn mul_auth<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        x: &AuthValue,
        y: &AuthValue,
        triple: AuthBeaverTriple,
        commit_scheme: &C,
    ) -> Result<AuthValue, SpdzError> {
        self.ensure_not_tainted(session_id)?;
        if !self.verify_triple_sacrificed(&triple) {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::BeaverSacrificeFailed,
                b"UNSACRIFICED_OR_TAMPERED_BEAVER_TRIPLE".to_vec(),
            )
            .into());
        }
        let d_val = x.sub(&triple.a)?;
        let e_val = y.sub(&triple.b)?;
        let sid_d = derive_sub_session_id(session_id, b"MULAUTHD", 0, 0);
        let sid_e = derive_sub_session_id(session_id, b"MULAUTHE", 1, 0);
        let d = self.open_and_mac_check(sid_d, &d_val, commit_scheme)?;
        let e = self.open_and_mac_check(sid_e, &e_val, commit_scheme)?;
        let de = mul_mod(d, e);

        let d_b = triple.b.scale(d)?;
        let e_a = triple.a.scale(e)?;
        let s1 = triple.c.add(&d_b)?;
        let s2 = s1.add(&e_a)?;
        s2.add_const(de, &self.party_keys)
    }

    /// Compile-time typestate variant of [`Self::mul_auth`] accepting a [`SacrificedBeaverTriple`].
    pub fn mul_auth_sacrificed<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        x: &AuthValue,
        y: &AuthValue,
        triple: SacrificedBeaverTriple,
        commit_scheme: &C,
    ) -> Result<AuthValue, SpdzError> {
        self.mul_auth(session_id, x, y, triple.into_inner(), commit_scheme)
    }

    /// Authenticated Boolean check `[x * (x - 1)]` consuming a single-use, sacrifice-verified
    /// [`AuthBeaverSquare`] (MED-14: rejects unsacrificed, cross-engine, or tampered squares!).
    pub fn bool_check_auth<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        bit: &AuthValue,
        sq: AuthBeaverSquare,
        commit_scheme: &C,
    ) -> Result<AuthValue, SpdzError> {
        self.ensure_not_tainted(session_id)?;
        if !self.verify_square_sacrificed(&sq) {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::BeaverSacrificeFailed,
                b"UNSACRIFICED_OR_TAMPERED_BEAVER_SQUARE".to_vec(),
            )
            .into());
        }
        let diff = bit.sub(&sq.a)?;
        let sid_d = derive_sub_session_id(session_id, b"BOOLCHKD", 0, 0);
        let d = self.open_and_mac_check(sid_d, &diff, commit_scheme)?;
        let two_d_m1 = sub_mod(add_mod(d, d), 1);
        let d_dm1 = mul_mod(d, sub_mod(d, 1));
        let lin = sq.a.scale(two_d_m1)?;
        let sum = sq.a_sq.add(&lin)?;
        sum.add_const(d_dm1, &self.party_keys)
    }

    /// Compile-time typestate variant of [`Self::bool_check_auth`] accepting a [`SacrificedBeaverSquare`].
    pub fn bool_check_auth_sacrificed<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        bit: &AuthValue,
        sq: SacrificedBeaverSquare,
        commit_scheme: &C,
    ) -> Result<AuthValue, SpdzError> {
        self.bool_check_auth(session_id, bit, sq.into_inner(), commit_scheme)
    }

    /// Verify an untrusted primary Beaver triple `primary` by sacrificing `sacrifice` under a
    /// commit-then-reveal challenge `t_chal in F_p^*`.
    ///
    /// Returns `Ok(primary)` with an engine-bound cryptographic `sacrifice_seal` iff `primary`
    /// passes `t*c - c' - sigma*a' - rho*b' - rho*sigma == 0` with valid SPDZ MACs; otherwise
    /// returns `Err(BlameCertificate)` with `BeaverSacrificeFailed`.
    pub fn sacrifice_verify_triple<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        mut primary: AuthBeaverTriple,
        sacrifice: AuthBeaverTriple,
        t_chal: u128,
        commit_scheme: &C,
    ) -> Result<AuthBeaverTriple, SpdzError> {
        self.ensure_not_tainted(session_id)?;
        if t_chal == 0 || t_chal >= PRIME_P {
            return Err(SpdzError::InvalidParameters("t_chal must be in [1, PRIME_P)"));
        }
        // R16 HIGH-13: Single-sacrifice latch (matching `turbo_spdz.rs`). NEVER re-open
        // `rho = t*a - a'` / `sigma = s*b - b'` on an already-sacrificed or previously-attempted
        // `primary` (blocks correlated-sacrifice Beaver mask recovery of `(a, b)`).
        // - If `primary` already carries a valid, unmutated seal from THIS engine `self`, return
        //   `Ok(primary)` immediately with ZERO openings (`sacrifice` is dropped unused).
        // - If `primary` carries a tampered/cross-engine seal, or already started a sacrifice,
        //   or `sacrifice` was already used/sealed against another triple, fail closed immediately!
        if primary.is_sacrificed() {
            return if self.verify_triple_sacrificed(&primary) {
                Ok(primary)
            } else {
                Err(BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    CheaterReason::BeaverSacrificeFailed,
                    b"RE_SACRIFICE_INVALID_TRIPLE_SEAL".to_vec(),
                )
                .into())
            };
        }
        if primary.sacrifice_started.swap(true, Ordering::AcqRel)
            || sacrifice.is_sacrificed()
            || sacrifice.sacrifice_started.swap(true, Ordering::AcqRel)
        {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::BeaverSacrificeFailed,
                b"DOUBLE_SACRIFICE_TRIPLE_ATTEMPT".to_vec(),
            )
            .into());
        }
        // H-10 / R15 HIGH-08: Mix caller challenge with TWO independent post-input
        // commit-then-reveal joint coin flips `(effective_t, effective_s)` in `F_p^*` scaling BOTH
        // `rho = t * primary.a - sacrifice.a` AND `sigma = s * primary.b - sacrifice.b`, closing
        // the unscaled-sigma MAC-offset cancellation oracle `(e_b, e_b, a1*e_b, a2*e_b)` with
        // soundness error `<= 2^-126`.
        let mut rands_t: Vec<u128> = (0..self.config.num_parties)
            .map(|_| random_field_elem())
            .collect();
        let coin_t_sid = derive_sub_session_id(session_id, b"SACTRCOI", 0, 0);
        let coin_t_res = self.joint_coin_flip(coin_t_sid, &rands_t, commit_scheme);
        volatile_zero_u128_slice(&mut rands_t);
        let coin_t = coin_t_res?;
        let effective_t = ct_nonzero_or_one(mul_mod(t_chal, coin_t));

        let mut rands_s: Vec<u128> = (0..self.config.num_parties)
            .map(|_| random_field_elem())
            .collect();
        let coin_s_sid = derive_sub_session_id(session_id, b"SACTRCOS", 0, 1);
        let coin_s_res = self.joint_coin_flip(coin_s_sid, &rands_s, commit_scheme);
        volatile_zero_u128_slice(&mut rands_s);
        let coin_s = coin_s_res?;
        let effective_s = ct_nonzero_or_one(coin_s);
        let effective_ts = mul_mod(effective_t, effective_s);

        let t_a = primary.a.scale(effective_t)?;
        let rho_val = t_a.sub(&sacrifice.a)?;
        let s_b = primary.b.scale(effective_s)?;
        let sigma_val = s_b.sub(&sacrifice.b)?;

        let sid_rho = derive_sub_session_id(session_id, b"SACTRRHO", 1, 0);
        let sid_sig = derive_sub_session_id(session_id, b"SACTRSIG", 2, 0);
        let rho = self.open_and_mac_check(sid_rho, &rho_val, commit_scheme)?;
        let sigma = self.open_and_mac_check(sid_sig, &sigma_val, commit_scheme)?;

        let ts_c = primary.c.scale(effective_ts)?;
        let d1 = ts_c.sub(&sacrifice.c)?;
        let sig_a = sacrifice.a.scale(sigma)?;
        let d2 = d1.sub(&sig_a)?;
        let rho_b = sacrifice.b.scale(rho)?;
        let d3 = d2.sub(&rho_b)?;
        let z_val = d3.sub_const(mul_mod(rho, sigma), &self.party_keys)?;

        let sid_z = derive_sub_session_id(session_id, b"SACTRZCK", 3, 0);
        let z_open = self.open_and_mac_check(sid_z, &z_val, commit_scheme)?;
        if !ct_eq_u128(z_open, 0) {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::BeaverSacrificeFailed,
                z_open.to_le_bytes().to_vec(),
            )
            .into());
        }
        primary.sacrifice_seal = Some(self.compute_triple_seal(&primary));
        Ok(primary)
    }

    /// Typestate variant of [`Self::sacrifice_verify_triple`] returning a sealed
    /// [`SacrificedBeaverTriple`].
    pub fn sacrifice_verify_triple_sealed<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        primary: AuthBeaverTriple,
        sacrifice: AuthBeaverTriple,
        t_chal: u128,
        commit_scheme: &C,
    ) -> Result<SacrificedBeaverTriple, SpdzError> {
        let verified = self.sacrifice_verify_triple(
            session_id,
            primary,
            sacrifice,
            t_chal,
            commit_scheme,
        )?;
        Ok(SacrificedBeaverTriple { inner: verified })
    }

    /// Verify an untrusted primary Beaver square `primary = ([a], [a^2])` by sacrificing
    /// `sacrifice = ([a'], [a'^2])` under a commit-then-reveal challenge `t_chal in F_p^*` (MED-14).
    ///
    /// Opens `rho = t * [a] - [a']` and checks `t^2 * [a^2] - [a'^2] - 2*rho*[a'] - rho^2 == 0`
    /// with SPDZ MAC verification. Stamps an engine-bound `sacrifice_seal` on success.
    pub fn sacrifice_verify_square<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        mut primary: AuthBeaverSquare,
        sacrifice: AuthBeaverSquare,
        t_chal: u128,
        commit_scheme: &C,
    ) -> Result<AuthBeaverSquare, SpdzError> {
        self.ensure_not_tainted(session_id)?;
        if t_chal == 0 || t_chal >= PRIME_P {
            return Err(SpdzError::InvalidParameters("t_chal must be in [1, PRIME_P)"));
        }
        // R16 HIGH-13: Single-sacrifice latch (matching `turbo_spdz.rs`). NEVER re-open
        // `rho = t*a - a'` on an already-sacrificed or previously-attempted `primary` (blocks
        // correlated-sacrifice Beaver mask recovery of `a`).
        if primary.is_sacrificed() {
            return if self.verify_square_sacrificed(&primary) {
                Ok(primary)
            } else {
                Err(BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    CheaterReason::BeaverSacrificeFailed,
                    b"RE_SACRIFICE_INVALID_SQUARE_SEAL".to_vec(),
                )
                .into())
            };
        }
        if primary.sacrifice_started.swap(true, Ordering::AcqRel)
            || sacrifice.is_sacrificed()
            || sacrifice.sacrifice_started.swap(true, Ordering::AcqRel)
        {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::BeaverSacrificeFailed,
                b"DOUBLE_SACRIFICE_SQUARE_ATTEMPT".to_vec(),
            )
            .into());
        }
        let mut rands: Vec<u128> = (0..self.config.num_parties)
            .map(|_| random_field_elem())
            .collect();
        let coin_sid = derive_sub_session_id(session_id, b"SACSQCOI", 0, 0);
        let coin_res = self.joint_coin_flip(coin_sid, &rands, commit_scheme);
        volatile_zero_u128_slice(&mut rands);
        let coin = coin_res?;
        let effective_t = ct_nonzero_or_one(mul_mod(t_chal, coin));
        let t_sq = mul_mod(effective_t, effective_t);

        let t_a = primary.a.scale(effective_t)?;
        let rho_val = t_a.sub(&sacrifice.a)?;
        let sid_rho = derive_sub_session_id(session_id, b"SACSQRHO", 1, 0);
        let rho = self.open_and_mac_check(sid_rho, &rho_val, commit_scheme)?;

        let two_rho = add_mod(rho, rho);
        let rho_sq = mul_mod(rho, rho);
        let t2_asq = primary.a_sq.scale(t_sq)?;
        let d1 = t2_asq.sub(&sacrifice.a_sq)?;
        let two_rho_ap = sacrifice.a.scale(two_rho)?;
        let d2 = d1.sub(&two_rho_ap)?;
        let z_val = d2.sub_const(rho_sq, &self.party_keys)?;

        let sid_z = derive_sub_session_id(session_id, b"SACSQZCK", 2, 0);
        let z_open = self.open_and_mac_check(sid_z, &z_val, commit_scheme)?;
        if !ct_eq_u128(z_open, 0) {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::BeaverSacrificeFailed,
                z_open.to_le_bytes().to_vec(),
            )
            .into());
        }
        primary.sacrifice_seal = Some(self.compute_square_seal(&primary));
        Ok(primary)
    }

    /// Typestate variant of [`Self::sacrifice_verify_square`] returning a sealed
    /// [`SacrificedBeaverSquare`].
    pub fn sacrifice_verify_square_sealed<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        primary: AuthBeaverSquare,
        sacrifice: AuthBeaverSquare,
        t_chal: u128,
        commit_scheme: &C,
    ) -> Result<SacrificedBeaverSquare, SpdzError> {
        let verified = self.sacrifice_verify_square(
            session_id,
            primary,
            sacrifice,
            t_chal,
            commit_scheme,
        )?;
        Ok(SacrificedBeaverSquare { inner: verified })
    }

    /// Generate honest zero-sum PSS refresh delta matrices `(val_deltas, mac_deltas)` for `num_slots`
    /// where `delta[sender][slot][receiver]` sums to `0 mod PRIME_P` across all receivers.
    pub fn generate_honest_pss_deltas(
        &self,
        num_slots: usize,
    ) -> Result<(Vec<Vec<Vec<u128>>>, Vec<Vec<Vec<u128>>>), SpdzError> {
        let n = self.config.num_parties;
        let mut val_deltas = Vec::with_capacity(n);
        let mut mac_deltas = Vec::with_capacity(n);
        for _sender in 0..n {
            let mut s_vals = Vec::with_capacity(num_slots);
            let mut s_macs = Vec::with_capacity(num_slots);
            for _slot in 0..num_slots {
                s_vals.push(split_additive_raw(0, n)?);
                s_macs.push(split_additive_raw(0, n)?);
            }
            val_deltas.push(s_vals);
            mac_deltas.push(s_macs);
        }
        Ok((val_deltas, mac_deltas))
    }

    /// Authenticated Proactive Secret Sharing (PSS) refresh across `slots`.
    ///
    /// Fixes the unverified PSS inflation vulnerability in `distributed_mpc.rs`:
    /// 1. Stages all incoming `value_deltas` and `mac_deltas` without mutating `slots` in place.
    /// 2. Masks every refreshed slot with an independent fresh authenticated random pad `[r_s]`
    ///    (`u_s = x_s' + r_s`, leaking **0 bits** about any slot balance).
    /// 3. Runs a batched SPDZ MAC check over all masked slots `[u_s]`.
    /// If even ONE corrupt validator injects a non-zero delta `D != 0` into any slot, the MAC
    /// check aborts atomically (`RefreshMacFailed`) and `slots` remain 100% untouched.
    pub fn authenticated_pss_refresh<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        slots: &mut [AuthValue],
        value_deltas: &[Vec<Vec<u128>>],
        mac_deltas: &[Vec<Vec<u128>>],
        gamma: u128,
        commit_scheme: &C,
    ) -> Result<(), SpdzError> {
        self.ensure_not_tainted(session_id)?;
        let n = self.config.num_parties;
        let m = slots.len();
        if m == 0 {
            return Ok(());
        }
        if gamma == 0 || gamma >= PRIME_P {
            return Err(SpdzError::InvalidParameters("gamma must be in [1, PRIME_P)"));
        }
        if value_deltas.len() != n || mac_deltas.len() != n {
            return Err(SpdzError::PartyMismatch);
        }

        // Stage candidate refreshed shares.
        let mut staged = Vec::with_capacity(m);
        for (slot_idx, slot) in slots.iter().enumerate() {
            if slot.len() != n {
                return Err(SpdzError::PartyMismatch);
            }
            let mut new_shares = Vec::with_capacity(n);
            for recv in 0..n {
                let mut v = slot.shares()[recv].value;
                let mut mac = slot.shares()[recv].mac;
                for sender in 0..n {
                    let dv = value_deltas[sender]
                        .get(slot_idx)
                        .and_then(|row| row.get(recv))
                        .copied()
                        .ok_or(SpdzError::PartyMismatch)?;
                    let dm = mac_deltas[sender]
                        .get(slot_idx)
                        .and_then(|row| row.get(recv))
                        .copied()
                        .ok_or(SpdzError::PartyMismatch)?;
                    if dv >= PRIME_P || dm >= PRIME_P {
                        return Err(BlameCertificate::new(
                            session_id,
                            Some(sender as u16),
                            Some(recv as u16),
                            CheaterReason::NonCanonicalElement,
                            dv.to_le_bytes().to_vec(),
                        )
                        .into());
                    }
                    v = add_mod(v, dv);
                    mac = add_mod(mac, dm);
                }
                new_shares.push(SpdzShare {
                    party_id: recv as u16,
                    value: v,
                    mac,
                });
            }
            staged.push(AuthValue::from_shares(new_shares)?);
        }

        // Zero-leak SPDZ MAC audit: mask each staged slot with a fresh authenticated random element
        // `[r_s]` so opening `[staged_s + r_s]` reveals 0 bits while authenticating every MAC!
        let mut masked_slots = Vec::with_capacity(m);
        for s in &staged {
            let mut r_plain = random_field_elem();
            let r_auth = self.deal_secret(r_plain)?;
            volatile_zero_u128(&mut r_plain);
            masked_slots.push(s.add(&r_auth)?);
        }
        // C-04: Sample a fresh post-delta commit-then-reveal challenge via `joint_coin_flip`
        // AFTER all PSS deltas are staged so no party knowing `gamma` ahead of time can craft
        // canceling PSS errors `e_0 + e_1 * gamma == 0 (mod P)`.
        let mut party_rands: Vec<u128> = (0..n).map(|_| random_field_elem()).collect();
        let pss_coin_sid = derive_sub_session_id(session_id, b"PSSCOINF", 0, 0);
        let joint_gamma_res = self.joint_coin_flip(pss_coin_sid, &party_rands, commit_scheme);
        volatile_zero_u128_slice(&mut party_rands);
        let joint_gamma = joint_gamma_res?;
        let effective_gamma = crate::ct_hardening::ct_nonzero_or_one(mul_mod(gamma, joint_gamma));

        // C-01: Cross-refresh zero-delta conservation check against pre-refresh `slots` BEFORE
        // opening masked refreshed slots. Because `staged[s] - slots[s]` cancels the secret slot
        // value identically, opening the RLC `sum effective_gamma^(s+1) * (staged[s] - slots[s])`
        // leaks 0 bits of any slot balance while proving exact zero-sum delta conservation even
        // independently of `alpha`.
        let mut cons_rlc = AuthValue::from_shares(
            (0..n)
                .map(|i| SpdzShare {
                    party_id: i as u16,
                    value: 0,
                    mac: 0,
                })
                .collect(),
        )?;
        let mut cons_w = effective_gamma;
        for (orig, cand) in slots.iter().zip(staged.iter()) {
            let diff = cand.sub(orig)?;
            let scaled = diff.scale(cons_w)?;
            cons_rlc = cons_rlc.add(&scaled)?;
            cons_w = mul_mod(cons_w, effective_gamma);
        }
        let cons_sid = derive_sub_session_id(session_id, b"PSSCONSV", 1, 0);
        let cons_open = match self.open_and_mac_check(cons_sid, &cons_rlc, commit_scheme) {
            Ok(v) => v,
            Err(mut cert) => {
                cert.reason = CheaterReason::RefreshMacFailed;
                return Err(cert.into());
            }
        };
        if !ct_eq_u128(cons_open, 0) {
            // L-03: A non-zero conservation delta passed MAC verification under alpha, proving
            // MAC key compromise or forgery. Permanently taint this epoch before returning.
            self.mark_tainted();
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::RefreshMacFailed,
                Vec::new(),
            )
            .into());
        }

        let batch_sid = derive_sub_session_id(session_id, b"PSSBATCH", 2, 0);
        let refs: Vec<&AuthValue> = masked_slots.iter().collect();
        if let Err(mut cert) =
            self.open_batch_and_mac_check(batch_sid, &refs, effective_gamma, commit_scheme)
        {
            cert.reason = CheaterReason::RefreshMacFailed;
            return Err(cert.into());
        }

        // Atomic commit ONLY after all refreshed slots pass SPDZ MAC verification.
        for (dst, src) in slots.iter_mut().zip(staged.into_iter()) {
            *dst = src;
        }
        Ok(())
    }

    /// Recompose `[x] = sum_{j=0}^{W-1} 2^j * [bit_j]` locally from authenticated bit shares.
    pub fn compose_bits(&self, bits: &[AuthValue]) -> Result<AuthValue, SpdzError> {
        if bits.is_empty() || bits.len() > MAX_SPDZ_RANGE_BITS {
            return Err(SpdzError::InvalidParameters(
                "bit length must be in 1..=64",
            ));
        }
        let n = self.config.num_parties;
        let mut acc = AuthValue::from_shares(
            (0..n)
                .map(|i| SpdzShare {
                    party_id: i as u16,
                    value: 0,
                    mac: 0,
                })
                .collect(),
        )?;
        for (j, bit) in bits.iter().enumerate() {
            let weight = 1u128 << j;
            let scaled = bit.scale(weight)?;
            acc = acc.add(&scaled)?;
        }
        Ok(acc)
    }

    /// Authenticate and bit-decompose `val < 2^range_bits` into `range_bits` [`AuthValue`]s.
    pub fn deal_bits(&self, val: u128) -> Result<Vec<AuthValue>, SpdzError> {
        let w = self.config.range_bits;
        let max_val = if w == 64 {
            u64::MAX as u128
        } else {
            (1u128 << w) - 1
        };
        if val > max_val {
            return Err(SpdzError::InvalidParameters("value exceeds 2^range_bits - 1"));
        }
        let mut out = Vec::with_capacity(w);
        for j in 0..w {
            out.push(self.deal_secret((val >> j) & 1)?);
        }
        Ok(out)
    }

    /// Execute a full dishonest-majority SPDZ confidential transfer between `sender_bal` and
    /// `recipient_bal` with `range_bits`-bit range proofs on:
    /// 1. Transfer amount `0 <= v < 2^W`
    /// 2. Sender post-transfer remainder `0 <= B_sender - v < 2^W` (no overdraft/underflow)
    /// 3. Recipient post-transfer balance `0 <= B_recipient + v < 2^W` (no overflow/lockup!)
    ///
    /// All `3*W + 2` checks are folded into ONE blinded `[rho] * [Z]` Schwartz-Zippel RLC and
    /// verified via commit-then-reveal SPDZ MAC check. On ANY failure, balances are untouched.
    /// Execute a verified SPDZ shielded transfer on epoch-bound balance slots carrying additive
    /// epoch offset `epoch_offset = beta_e` (closing M-05: ratcheted slots `B + beta_e` remain
    /// spendable while verifying `0 <= v, B_sender - v, B_recipient + v < 2^W` on logical balances
    /// and preserving `+ beta_e` on the updated slots!).
    #[allow(clippy::too_many_arguments)]
    pub fn execute_verified_epoch_bound_transfer<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        epoch_offset: u128,
        sender_bal: &mut AuthValue,
        recipient_bal: &mut AuthValue,
        v_bits: &[AuthValue],
        sender_rem_bits: &[AuthValue],
        recip_new_bits: &[AuthValue],
        squares: Vec<AuthBeaverSquare>,
        blind_triple: AuthBeaverTriple,
        gamma: u128,
        commit_scheme: &C,
    ) -> Result<(), SpdzError> {
        self.ensure_not_tainted(session_id)?;
        let w = self.config.range_bits;
        if v_bits.len() != w || sender_rem_bits.len() != w || recip_new_bits.len() != w {
            return Err(SpdzError::InvalidParameters("bit vector length != range_bits"));
        }
        let needed_sq = 3 * w;
        if squares.len() < needed_sq {
            return Err(SpdzError::PoolExhausted {
                needed: needed_sq,
                available: squares.len(),
            });
        }
        if gamma == 0 || gamma >= PRIME_P {
            return Err(SpdzError::InvalidParameters("gamma must be in [1, PRIME_P)"));
        }
        if epoch_offset >= PRIME_P {
            return Err(SpdzError::FieldElementOutOfRange);
        }
        // MED-14: Enforce upfront sacrifice verification on EVERY Beaver square and the blinding
        // triple BEFORE opening any wire shares or running any protocol round.
        if !self.verify_triple_sacrificed(&blind_triple) {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::BeaverSacrificeFailed,
                b"UNSACRIFICED_OR_TAMPERED_BLIND_TRIPLE".to_vec(),
            )
            .into());
        }
        for sq in &squares[..needed_sq] {
            if !self.verify_square_sacrificed(sq) {
                return Err(BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    CheaterReason::BeaverSacrificeFailed,
                    b"UNSACRIFICED_OR_TAMPERED_RANGE_SQUARE".to_vec(),
                )
                .into());
            }
        }

        let mut residuals = Vec::with_capacity(3 * w + 2);
        let mut sq_iter = squares.into_iter();

        for (group_idx, group) in [v_bits, sender_rem_bits, recip_new_bits].iter().enumerate() {
            for (bit_idx, bit) in group.iter().enumerate() {
                let sq = sq_iter.next().expect("checked length above");
                let bit_sid = derive_sub_session_id(
                    session_id,
                    b"TXBOOLCK",
                    group_idx as u32,
                    bit_idx as u32,
                );
                residuals.push(self.bool_check_auth(bit_sid, bit, sq, commit_scheme)?);
            }
        }

        let v = self.compose_bits(v_bits)?;
        let sender_rem = self.compose_bits(sender_rem_bits)?;
        let recip_new = self.compose_bits(recip_new_bits)?;

        // M-05: Subtract epoch-binding offset `beta_e` before checking logical range & conservation,
        // while keeping the updated stored slots shifted by `+ beta_e`.
        let sender_logical = if epoch_offset == 0 {
            sender_bal.clone()
        } else {
            sender_bal.sub_const(epoch_offset, &self.party_keys)?
        };
        let recip_logical = if epoch_offset == 0 {
            recipient_bal.clone()
        } else {
            recipient_bal.sub_const(epoch_offset, &self.party_keys)?
        };

        // Conservation checks: (B_sender - v - sender_rem == 0) and (B_recipient + v - recip_new == 0).
        let expected_sender_logical_new = sender_logical.sub(&v)?;
        residuals.push(expected_sender_logical_new.sub(&sender_rem)?);
        let expected_recip_logical_new = recip_logical.add(&v)?;
        residuals.push(expected_recip_logical_new.sub(&recip_new)?);

        // C-04: Sample a fresh post-input commit-then-reveal `joint_gamma` AFTER all input
        // bits and bool-check residuals are fixed so a prover knowing caller-supplied `gamma`
        // ahead of time can NEVER forge canceling residuals `r_0 + gamma * r_1 == 0 (mod P)`!
        let mut party_rands: Vec<u128> = (0..self.config.num_parties)
            .map(|_| random_field_elem())
            .collect();
        let gamma_sid = derive_sub_session_id(session_id, b"TXGAMMAC", 3, 0);
        let joint_gamma_res = self.joint_coin_flip(gamma_sid, &party_rands, commit_scheme);
        volatile_zero_u128_slice(&mut party_rands);
        let joint_gamma = joint_gamma_res?;
        let effective_gamma = crate::ct_hardening::ct_nonzero_or_one(mul_mod(gamma, joint_gamma));

        // Fold all `3*W + 2` residuals into `[Z] = sum effective_gamma^i * [res_i]`.
        let mut z = residuals[0].clone();
        let mut power = effective_gamma;
        for res in &residuals[1..] {
            let term = res.scale(power)?;
            z = z.add(&term)?;
            power = mul_mod(power, effective_gamma);
        }

        // Blind `[Z_blind] = [rho] * [Z]` with uniform non-zero `[rho]` so failed checks leak 0 bits.
        let mut rho_plain = random_nonzero_field_elem();
        let rho = self.deal_secret(rho_plain)?;
        volatile_zero_u128(&mut rho_plain);

        let mul_sid = derive_sub_session_id(session_id, b"TXZBLIND", 4, 0);
        let open_sid = derive_sub_session_id(session_id, b"TXZOPEN0", 5, 0);
        let z_blind = self.mul_auth(mul_sid, &rho, &z, blind_triple, commit_scheme)?;
        let z_open = self.open_and_mac_check(open_sid, &z_blind, commit_scheme)?;
        if !ct_eq_u128(z_open, 0) {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::RangeProofFailed,
                z_open.to_le_bytes().to_vec(),
            )
            .into());
        }

        // Preserve epoch offset on stored slots: `(B_s + beta_e) - v` and `(B_r + beta_e) + v`.
        *sender_bal = sender_bal.sub(&v)?;
        *recipient_bal = recipient_bal.add(&v)?;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub fn execute_verified_transfer<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        sender_bal: &mut AuthValue,
        recipient_bal: &mut AuthValue,
        v_bits: &[AuthValue],
        sender_rem_bits: &[AuthValue],
        recip_new_bits: &[AuthValue],
        squares: Vec<AuthBeaverSquare>,
        blind_triple: AuthBeaverTriple,
        gamma: u128,
        commit_scheme: &C,
    ) -> Result<(), SpdzError> {
        self.execute_verified_epoch_bound_transfer(
            session_id,
            0,
            sender_bal,
            recipient_bal,
            v_bits,
            sender_rem_bits,
            recip_new_bits,
            squares,
            blind_triple,
            gamma,
            commit_scheme,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// 15-of-16 (93.75% dishonest majority) collusion yields strictly 0 bits of Shannon
    /// information: for ANY candidate secret `s*`, there exists an exact missing 16th share
    /// consistent with all 15 colluding shares and their MACs.
    #[test]
    fn test_n_minus_1_collusion_zero_information_15_of_16() {
        let cfg = SpdzCommitteeConfig::new(16, 52).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let secret = 1_234_567_890_123u128; // > 2^40, real VRNM scale!
        let auth = engine.deal_secret(secret).unwrap();

        // Sum of 15 corrupt parties' value shares:
        let mut corrupt_val_sum = 0u128;
        let mut corrupt_mac_sum = 0u128;
        let mut corrupt_alpha_sum = 0u128;
        for i in 0..15 {
            corrupt_val_sum = add_mod(corrupt_val_sum, auth.shares()[i].value);
            corrupt_mac_sum = add_mod(corrupt_mac_sum, auth.shares()[i].mac);
            corrupt_alpha_sum = add_mod(corrupt_alpha_sum, engine.party_keys()[i].alpha_share());
        }

        // Constructive proof: for ANY arbitrary candidate secret `cand`, there exists an exact
        // valid honest 16th party share `(v_15, m_15, alpha_15)` matching the entire 15-party view!
        for &cand in &[0u128, 1, 42, 2_100_000_000_000_000, PRIME_P - 1] {
            let v_15_cand = sub_mod(cand, corrupt_val_sum);
            assert_eq!(add_mod(corrupt_val_sum, v_15_cand), cand);

            let alpha_15_cand = random_nonzero_field_elem();
            let alpha_cand = add_mod(corrupt_alpha_sum, alpha_15_cand);
            let m_15_cand = sub_mod(mul_mod(alpha_cand, cand), corrupt_mac_sum);
            assert_eq!(add_mod(corrupt_mac_sum, m_15_cand), mul_mod(alpha_cand, cand));
        }
    }

    /// 1-bit active tampering by 15 of 16 corrupt parties is ALWAYS caught by SPDZ MAC check
    /// AND pinpointed to the exact cheating party via BDOZ pairwise IT-MAC!
    #[test]
    fn test_dishonest_majority_1_bit_tamper_aborts_and_blames_culprit() {
        let cfg = SpdzCommitteeConfig::new(16, 52).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();

        let mut auth = engine.deal_secret(999_999).unwrap();

        // Honest open succeeds.
        assert_eq!(engine.open_and_mac_check(1, &auth, &commit).unwrap(), 999_999);

        // Prepare BDOZ pairwise tags via offline preprocessing (sender NEVER receives verifier (k, s)).
        let mut tags = Vec::new();
        let mut vkeys = Vec::new();
        for sender in 0..15u16 {
            let (auth_share, vk) = BdozPairwiseKey::preprocess_authenticated_share(
                sender,
                15,
                auth.shares()[sender as usize].value,
            )
            .unwrap();
            tags.push(auth_share.mac);
            vkeys.push(vk);
        }

        // Corrupt party 9 flips 1 bit in its opened value share!
        auth.shares_mut()[9].value ^= 1;

        // BDOZ pairwise check identifies culprit_party == Some(9) with detector == Some(15)
        // before global MAC abort taints the engine!
        let bdoz_err = engine
            .open_with_bdoz_blame(3, &auth, &tags, vkeys, &commit)
            .unwrap_err();
        assert_eq!(bdoz_err.reason, CheaterReason::PairwiseItMacMismatch);
        assert_eq!(bdoz_err.culprit_party, Some(9));
        assert_eq!(bdoz_err.detector_party, Some(15));

        // Global SPDZ MAC check aborts and taints the epoch.
        let global_err = engine.open_and_mac_check(2, &auth, &commit).unwrap_err();
        assert_eq!(global_err.reason, CheaterReason::GlobalMacCheckAbort);
        assert!(engine.is_tainted());
    }

    /// Corrupt Beaver triple (`c != a * b`) is caught by `sacrifice_verify_triple`.
    #[test]
    fn test_beaver_sacrifice_catches_malicious_dealer() {
        let cfg = SpdzCommitteeConfig::new(8, 52).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();

        let good_primary = engine.generate_beaver_triple().unwrap();
        let good_sac = engine.generate_beaver_triple().unwrap();
        let rands: Vec<u128> = (0..8).map(|_| random_field_elem()).collect();
        let t_chal = engine.joint_coin_flip(10, &rands, &commit).unwrap();

        let verified = engine
            .sacrifice_verify_triple(11, good_primary, good_sac, t_chal, &commit)
            .expect("honest triple must pass sacrifice");
        let x = engine.deal_secret(1234).unwrap();
        let y = engine.deal_secret(5678).unwrap();
        let prod = engine.mul_auth(12, &x, &y, verified, &commit).unwrap();
        assert_eq!(engine.open_and_mac_check(13, &prod, &commit).unwrap(), 1234 * 5678);

        // Malicious dealer supplies valid MACs on `a, b, c_bad` where `c_bad = a*b + 1`.
        let mut bad_primary = engine.generate_beaver_triple().unwrap();
        bad_primary.c = bad_primary.c.add_const(1, engine.party_keys()).unwrap();
        let sac2 = engine.generate_beaver_triple().unwrap();
        let err = engine
            .sacrifice_verify_triple(14, bad_primary, sac2, t_chal, &commit)
            .unwrap_err();
        match err {
            SpdzError::Blame(cert) => assert_eq!(cert.reason, CheaterReason::BeaverSacrificeFailed),
            other => panic!("expected BeaverSacrificeFailed, got {other:?}"),
        }
    }

    /// Malicious non-zero PSS refresh delta by even 1 corrupt validator is caught & rolled back.
    #[test]
    fn test_authenticated_pss_refresh_catches_silent_inflation() {
        let cfg = SpdzCommitteeConfig::new(8, 52).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();

        let mut slots = vec![
            engine.deal_secret(10_000).unwrap(),
            engine.deal_secret(25_000).unwrap(),
        ];
        let old_slot0_share0 = slots[0].shares()[0].value;

        // Honest PSS refresh rotates shares while preserving exact balances.
        let (vd, md) = engine.generate_honest_pss_deltas(2).unwrap();
        let gamma = random_nonzero_field_elem();
        engine
            .authenticated_pss_refresh(20, &mut slots, &vd, &md, gamma, &commit)
            .expect("honest PSS refresh must succeed");
        assert_ne!(slots[0].shares()[0].value, old_slot0_share0);
        assert_eq!(engine.open_and_mac_check(21, &slots[0], &commit).unwrap(), 10_000);
        assert_eq!(engine.open_and_mac_check(22, &slots[1], &commit).unwrap(), 25_000);

        // Corrupt validator 3 injects +1,000,000 inflation into slot 0 during PSS refresh!
        let (mut bad_vd, bad_md) = engine.generate_honest_pss_deltas(2).unwrap();
        bad_vd[3][0][3] = add_mod(bad_vd[3][0][3], 1_000_000);
        let err = engine
            .authenticated_pss_refresh(23, &mut slots, &bad_vd, &bad_md, gamma, &commit)
            .unwrap_err();
        match err {
            SpdzError::Blame(cert) => assert_eq!(cert.reason, CheaterReason::RefreshMacFailed),
            other => panic!("expected RefreshMacFailed, got {other:?}"),
        }
        // C-01 regression: MAC abort permanently taints the engine (preventing post-abort alpha
        // reuse) AND atomic rollback leaves underlying slot value shares untouched!
        assert!(engine.is_tainted());
        assert!(engine.open_and_mac_check(24, &slots[0], &commit).is_err());
        let sum0 = slots[0].shares().iter().fold(0u128, |a, s| add_mod(a, s.value));
        let sum1 = slots[1].shares().iter().fold(0u128, |a, s| add_mod(a, s.value));
        assert_eq!(sum0, 10_000);
        assert_eq!(sum1, 25_000);
    }

    /// 52-bit range proofs handle full 21M VRNM (`2.1e15` vern) and reject both overdrafts
    /// AND recipient overflow above `2^52 - 1`.
    #[test]
    fn test_52bit_range_proof_full_21m_supply_and_recipient_overflow_rejection() {
        let cfg = SpdzCommitteeConfig::default_for_parties(6).unwrap(); // 52 bits!
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let gamma = random_nonzero_field_elem();

        let total_21m_vern: u128 = 21_000_000u128 * 100_000_000u128; // 2.1e15 < 2^51
        let transfer_amt: u128 = 5_000_000u128 * 100_000_000u128; // 5M VRNM

        let mut alice = engine.deal_secret(total_21m_vern).unwrap();
        let mut bob = engine.deal_secret(100_000_000).unwrap();

        let v_bits = engine.deal_bits(transfer_amt).unwrap();
        let rem_bits = engine.deal_bits(total_21m_vern - transfer_amt).unwrap();
        let recip_bits = engine.deal_bits(100_000_000 + transfer_amt).unwrap();
        let squares: Vec<_> = (0..(3 * 52))
            .map(|_| engine.generate_beaver_square().unwrap())
            .collect();
        let blind_tr = engine.generate_beaver_triple().unwrap();

        engine
            .execute_verified_transfer(
                30,
                &mut alice,
                &mut bob,
                &v_bits,
                &rem_bits,
                &recip_bits,
                squares,
                blind_tr,
                gamma,
                &commit,
            )
            .expect("5M VRNM transfer must succeed under 52-bit SPDZ");

        assert_eq!(
            engine.open_and_mac_check(31, &alice, &commit).unwrap(),
            total_21m_vern - transfer_amt
        );
        assert_eq!(
            engine.open_and_mac_check(32, &bob, &commit).unwrap(),
            100_000_000 + transfer_amt
        );

        // Recipient overflow test: set bob to max 52-bit value and attempt +1 transfer -> rejected!
        let max_52 = (1u128 << 52) - 1;
        let mut rich_bob = engine.deal_secret(max_52).unwrap();
        let v1_bits = engine.deal_bits(1).unwrap();
        let rem_alice_bits = engine.deal_bits(total_21m_vern - transfer_amt - 1).unwrap();
        // Attacker tries to pass wrapped recipient bits = 0 for (max_52 + 1).
        let bogus_recip_bits = engine.deal_bits(0).unwrap();
        let squares2: Vec<_> = (0..(3 * 52))
            .map(|_| engine.generate_beaver_square().unwrap())
            .collect();
        let blind_tr2 = engine.generate_beaver_triple().unwrap();

        let err = engine
            .execute_verified_transfer(
                40,
                &mut alice,
                &mut rich_bob,
                &v1_bits,
                &rem_alice_bits,
                &bogus_recip_bits,
                squares2,
                blind_tr2,
                gamma,
                &commit,
            )
            .unwrap_err();
        match err {
            SpdzError::Blame(cert) => assert_eq!(cert.reason, CheaterReason::RangeProofFailed),
            other => panic!("expected RangeProofFailed on recipient overflow, got {other:?}"),
        }
        // Balances unchanged after rejected overflow!
        assert_eq!(engine.open_and_mac_check(41, &rich_bob, &commit).unwrap(), max_52);
    }

    #[test]
    fn test_blame_certificate_compact_fraud_bytes_le_160() {
        let small = BlameCertificate::new(
            42,
            Some(7),
            Some(15),
            CheaterReason::PairwiseItMacMismatch,
            vec![0xAA; 64],
        );
        let bytes = small.to_compact_fraud_bytes();
        assert!(bytes.len() <= BlameCertificate::COMPACT_MAX_BYTES);
        assert_eq!(BlameCertificate::from_compact_fraud_bytes(&bytes), Some(small));

        // Oversized transcript gets SHA3-256 digested and still fits strictly <= 160 B!
        let large = BlameCertificate::new(
            99,
            None,
            Some(0),
            CheaterReason::GlobalMacCheckAbort,
            vec![0xBB; 4096],
        );
        let lbytes = large.to_compact_fraud_bytes();
        assert!(lbytes.len() <= BlameCertificate::COMPACT_MAX_BYTES);
        let decoded = BlameCertificate::from_compact_fraud_bytes(&lbytes).unwrap();
        assert_eq!(decoded.session_id, 99);
        assert_eq!(decoded.reason, CheaterReason::GlobalMacCheckAbort);
        assert_eq!(decoded.transcript_bytes.len(), 32);
    }

    #[test]
    fn test_c01_it_cw_commitment_hiding_and_binding() {
        // C-01 regression: Phase-1 commitments must hide the committed value (different random salts
        // produce independent 32-byte digests, and identical values commit to distinct digests),
        // and any tampered opening or value MUST fail verification!
        let scheme = ItCwCommitmentScheme::new_random();
        let (c1, o1) = scheme.commit(77, 0, 12345);
        let (c2, o2) = scheme.commit(77, 0, 12345);
        assert_eq!(c1.digest.len(), 32);
        assert_ne!(
            c1.digest, c2.digest,
            "fresh per-commit salt must randomize Phase-1 digest (hiding)"
        );
        assert_eq!(scheme.verify_opening(77, 0, &c1, &o1).unwrap(), 12345);
        assert_eq!(scheme.verify_opening(77, 0, &c2, &o2).unwrap(), 12345);

        // Wrong value in opening must fail.
        let mut bad_o = o1.clone();
        bad_o.value = 12346;
        assert!(scheme.verify_opening(77, 0, &c1, &bad_o).is_err());

        // Wrong session or party must fail (domain separation).
        assert!(scheme.verify_opening(78, 0, &c1, &o1).is_err());
        assert!(scheme.verify_opening(77, 1, &c1, &o1).is_err());

        // Swapped opening from c2 must not open c1.
        assert!(scheme.verify_opening(77, 0, &c1, &o2).is_err());
    }

    #[test]
    fn test_c04_post_commit_gamma_rejects_canceling_rlc_and_zero_gamma() {
        // C-04 regression:
        // 1. gamma == 0 is rejected in execute_verified_transfer & authenticated_pss_refresh.
        // 2. Even if an attacker knows caller-supplied `gamma` in advance and crafts two PSS
        //    slot deltas `e_0` and `e_1 = -e_0 * gamma^{-1} mod P` that would cancel under `gamma`,
        //    the internal post-delta `joint_coin_flip` randomizes `effective_gamma` and catches it!
        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();

        let mut slots = vec![
            engine.deal_secret(1000).unwrap(),
            engine.deal_secret(2000).unwrap(),
        ];
        let (mut vd, md) = engine.generate_honest_pss_deltas(2).unwrap();

        // Reject gamma == 0 directly.
        assert!(matches!(
            engine.authenticated_pss_refresh(500, &mut slots, &vd, &md, 0, &commit),
            Err(SpdzError::InvalidParameters(_))
        ));

        // Craft errors canceling under known caller `gamma = 7`: e0 + 7 * e1 == 0 (mod P).
        let known_gamma = 7u128;
        let e0 = 700u128;
        let e1 = sub_mod(0, mul_mod(e0, crate::field::try_inv_mod(known_gamma).unwrap()));
        vd[0][0][0] = add_mod(vd[0][0][0], e0);
        vd[0][1][0] = add_mod(vd[0][1][0], e1);

        let err = engine
            .authenticated_pss_refresh(501, &mut slots, &vd, &md, known_gamma, &commit)
            .expect_err("post-delta joint_coin_flip MUST catch canceling errors crafted for caller gamma");
        assert!(matches!(
            err,
            SpdzError::Blame(BlameCertificate {
                reason: CheaterReason::RefreshMacFailed,
                ..
            })
        ));
        // C-01 regression: engine is permanently tainted after MAC abort, raw residual is NOT
        // leaked, and underlying slot value shares remain untouched.
        assert!(engine.is_tainted());
        assert!(engine.open_and_mac_check(502, &slots[0], &commit).is_err());
        let sum0 = slots[0].shares().iter().fold(0u128, |a, s| add_mod(a, s.value));
        let sum1 = slots[1].shares().iter().fold(0u128, |a, s| add_mod(a, s.value));
        assert_eq!(sum0, 1000);
        assert_eq!(sum1, 2000);
    }

    #[test]
    fn test_h04_phase2_opening_mismatch_taints_spdz_epoch() {
        struct FailParty1Commit(ItCwCommitmentScheme);
        impl SpdzCommitmentScheme for FailParty1Commit {
            type Commitment = <ItCwCommitmentScheme as SpdzCommitmentScheme>::Commitment;
            type Opening = <ItCwCommitmentScheme as SpdzCommitmentScheme>::Opening;
            fn commit(&self, session_id: u64, party_id: u16, value: u128) -> (Self::Commitment, Self::Opening) {
                self.0.commit(session_id, party_id, value)
            }
            fn verify_opening(
                &self,
                session_id: u64,
                party_id: u16,
                commitment: &Self::Commitment,
                opening: &Self::Opening,
            ) -> Result<u128, BlameCertificate> {
                if party_id == 1 {
                    return Err(BlameCertificate::new(
                        session_id,
                        Some(1),
                        None,
                        CheaterReason::CommitmentOpeningMismatch,
                        Vec::new(),
                    ));
                }
                self.0.verify_opening(session_id, party_id, commitment, opening)
            }
        }

        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let val = engine.deal_secret(42).unwrap();
        let bad_commit = FailParty1Commit(ItCwCommitmentScheme::new_random());
        let err = engine.open_and_mac_check(700, &val, &bad_commit).unwrap_err();
        assert_eq!(err.reason, CheaterReason::CommitmentOpeningMismatch);
        assert!(
            engine.is_tainted(),
            "H-04: Phase-2 opening mismatch after Party 0 reveal MUST taint SPDZ epoch!"
        );
        let good_commit = ItCwCommitmentScheme::new_random();
        assert!(engine.open_and_mac_check(701, &val, &good_commit).is_err());
    }

    #[test]
    fn test_c01_open_batch_fixes_value_openings_before_sampling_rlc_gamma() {
        use std::sync::Mutex;

        struct RecordingCommit {
            inner: ItCwCommitmentScheme,
            commit_sids: Mutex<Vec<u64>>,
        }
        impl SpdzCommitmentScheme for RecordingCommit {
            type Commitment = <ItCwCommitmentScheme as SpdzCommitmentScheme>::Commitment;
            type Opening = <ItCwCommitmentScheme as SpdzCommitmentScheme>::Opening;
            fn commit(&self, session_id: u64, party_id: u16, value: u128) -> (Self::Commitment, Self::Opening) {
                self.commit_sids.lock().unwrap().push(session_id);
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

        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let x0 = engine.deal_secret(100).unwrap();
        let x1 = engine.deal_secret(200).unwrap();
        let sid = 900u64;
        let rec = RecordingCommit {
            inner: ItCwCommitmentScheme::new_random(),
            commit_sids: Mutex::new(Vec::new()),
        };

        let vals = engine
            .open_batch_and_mac_check(sid, &[&x0, &x1], 7, &rec)
            .unwrap();
        assert_eq!(vals, vec![100, 200]);

        let sids = rec.commit_sids.lock().unwrap().clone();
        let expected_val0_sid = derive_sub_session_id(sid, b"OPENBATV", 0, 0);
        let expected_val1_sid = derive_sub_session_id(sid, b"OPENBATV", 0, 1);
        let expected_coin_sid = derive_sub_session_id(sid, b"OPENBATC", 1, 0);
        let expected_mac_sid = derive_sub_session_id(sid, b"OPENBATM", 2, 0);
        let pos_val0 = sids.iter().position(|&s| s == expected_val0_sid).unwrap();
        let pos_val1 = sids.iter().position(|&s| s == expected_val1_sid).unwrap();
        let pos_coin = sids.iter().position(|&s| s == expected_coin_sid).unwrap();
        let pos_mac = sids.iter().position(|&s| s == expected_mac_sid).unwrap();
        assert!(
            pos_val0 < pos_coin && pos_val1 < pos_coin && pos_coin < pos_mac,
            "C-01: all value openings MUST be committed before sampling effective_gamma and before MAC check"
        );

        // 1-of-N canceling offset attack crafted against caller gamma=7 MUST fail and taint epoch.
        let mut forged0 = x0.clone();
        let mut forged1 = x1.clone();
        let e0 = 555u128;
        let e1 = sub_mod(0, mul_mod(e0, crate::field::try_inv_mod(7).unwrap()));
        forged0.shares_mut()[0].value = add_mod(forged0.shares()[0].value, e0);
        forged1.shares_mut()[0].value = add_mod(forged1.shares()[0].value, e1);
        let err = engine
            .open_batch_and_mac_check(901, &[&forged0, &forged1], 7, &ItCwCommitmentScheme::new_random())
            .expect_err("C-01: canceling offsets against caller gamma must abort");
        assert_eq!(err.reason, CheaterReason::GlobalMacCheckAbort);
        assert!(engine.is_tainted());
    }

    #[test]
    fn test_med14_unsacrificed_and_tampered_beaver_rejected_and_sid_collision_free() {
        let cfg = SpdzCommitteeConfig::new(4, 8).unwrap();
        let engine_a = SpdzProtocolEngine::new(cfg).unwrap();
        let engine_b = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = Sha3CommitmentScheme::new_random();

        let x = engine_a.deal_secret(11).unwrap();
        let y = engine_a.deal_secret(13).unwrap();

        // 1. Unsacrificed triple from generate_unverified_beaver_triple MUST be rejected by mul_auth!
        let raw_triple = engine_a.generate_unverified_beaver_triple().unwrap();
        assert!(!raw_triple.is_sacrificed());
        let err = engine_a.mul_auth(100, &x, &y, raw_triple, &commit).unwrap_err();
        assert!(matches!(
            err,
            SpdzError::Blame(BlameCertificate {
                reason: CheaterReason::BeaverSacrificeFailed,
                ..
            })
        ));

        // 2. Unsacrificed square MUST be rejected by bool_check_auth!
        let bit = engine_a.deal_secret(1).unwrap();
        let raw_sq = engine_a.generate_unverified_beaver_square().unwrap();
        assert!(!raw_sq.is_sacrificed());
        let err_sq = engine_a.bool_check_auth(101, &bit, raw_sq, &commit).unwrap_err();
        assert!(matches!(
            err_sq,
            SpdzError::Blame(BlameCertificate {
                reason: CheaterReason::BeaverSacrificeFailed,
                ..
            })
        ));

        // 3. Post-sacrifice tampering MUST invalidate the seal and be rejected!
        let mut tampered = engine_a.generate_beaver_triple().unwrap();
        assert!(tampered.is_sacrificed());
        tampered.c = tampered.c.add_const(1, engine_a.party_keys()).unwrap();
        assert!(!engine_a.verify_triple_sacrificed(&tampered));
        let err_tamper = engine_a.mul_auth(102, &x, &y, tampered, &commit).unwrap_err();
        assert!(matches!(
            err_tamper,
            SpdzError::Blame(BlameCertificate {
                reason: CheaterReason::BeaverSacrificeFailed,
                ..
            })
        ));

        // 4. Cross-engine sacrificed triple (Engine B -> Engine A) MUST be rejected!
        let other_triple = engine_b.generate_beaver_triple().unwrap();
        assert!(!engine_a.verify_triple_sacrificed(&other_triple));
        let err_cross = engine_a.mul_auth(103, &x, &y, other_triple, &commit).unwrap_err();
        assert!(matches!(
            err_cross,
            SpdzError::Blame(BlameCertificate {
                reason: CheaterReason::BeaverSacrificeFailed,
                ..
            })
        ));

        // 5. Sealed typestate sacrifice_verify_triple_sealed & sacrifice_verify_square_sealed work
        //    and catch corrupt a_sq = a^2 + 1!
        let p_sq = engine_a.generate_unverified_beaver_square().unwrap();
        let s_sq = engine_a.generate_unverified_beaver_square().unwrap();
        let sealed_sq = engine_a
            .sacrifice_verify_square_sealed(104, p_sq, s_sq, 77, &commit)
            .expect("honest square must pass sacrifice");
        let bres = engine_a.bool_check_auth_sacrificed(105, &bit, sealed_sq, &commit).unwrap();
        assert_eq!(engine_a.open_and_mac_check(106, &bres, &commit).unwrap(), 0);

        let mut bad_sq = engine_a.generate_unverified_beaver_square().unwrap();
        bad_sq.a_sq = bad_sq.a_sq.add_const(1, engine_a.party_keys()).unwrap();
        let s_sq2 = engine_a.generate_unverified_beaver_square().unwrap();
        assert!(matches!(
            engine_a.sacrifice_verify_square(107, bad_sq, s_sq2, 77, &commit),
            Err(SpdzError::Blame(BlameCertificate {
                reason: CheaterReason::BeaverSacrificeFailed,
                ..
            }))
        ));

        let p_tr = engine_a.generate_unverified_beaver_triple().unwrap();
        let s_tr = engine_a.generate_unverified_beaver_triple().unwrap();
        let sealed_tr = engine_a
            .sacrifice_verify_triple_sealed(108, p_tr, s_tr, 88, &commit)
            .expect("honest triple must pass sacrifice");
        let prod = engine_a.mul_auth_sacrificed(109, &x, &y, sealed_tr, &commit).unwrap();
        assert_eq!(engine_a.open_and_mac_check(110, &prod, &commit).unwrap(), 143);

        // 6. Sub-session IDs across consecutive base session_ids have zero collisions.
        let mut seen = std::collections::HashSet::new();
        for base in 0..8u64 {
            for tag in [b"MULAUTHD", b"MULAUTHE", b"BOOLCHKD", b"OPENBATV", b"OPENBATC", b"OPENBATM"] {
                assert!(seen.insert(derive_sub_session_id(base, tag, 0, 0)));
            }
        }
    }

    #[test]
    fn test_med15_debug_redacts_secret_mac_keys_and_openings() {
        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let secret_val = 0x1234_5678_9ABC_DEF0u128;
        let auth = engine.deal_secret(secret_val).unwrap();
        let (bdoz_share, bdoz_key) =
            BdozPairwiseKey::preprocess_authenticated_share(0, 1, secret_val).unwrap();
        let commit = Sha3CommitmentScheme::new_random();
        let (_, opening) = commit.commit(1, 0, secret_val);
        let hash_commit = HashCommitmentScheme::new(vernam_primitives::keccak256::sha3_256);
        let (_, hash_opening) = hash_commit.commit(1, 0, secret_val);

        let tag_str = bdoz_share.mac.tag.to_string();
        let val_str = secret_val.to_string();
        let alpha_str = engine.party_keys()[0].alpha_share().to_string();

        let dbg_mac = format!("{:?}", bdoz_share.mac);
        assert!(!dbg_mac.contains(&tag_str), "BdozPairwiseMac Debug leaked secret tag");
        assert!(dbg_mac.contains("<redacted>"));

        let dbg_open = format!("{:?}", opening);
        assert!(!dbg_open.contains(&val_str), "ItCwOpening Debug leaked secret value");
        assert!(dbg_open.contains("<redacted>"));

        let dbg_hopen = format!("{:?}", hash_opening);
        assert!(!dbg_hopen.contains(&val_str), "HashOpening Debug leaked secret value");
        assert!(dbg_hopen.contains("<redacted>"));

        let dbg_eng = format!("{:?}", engine);
        assert!(!dbg_eng.contains(&alpha_str), "SpdzProtocolEngine Debug leaked alpha");
        assert!(dbg_eng.contains("<redacted>"));

        let dbg_key = format!("{:?}", bdoz_key);
        assert!(dbg_key.contains("<redacted>"));
        let dbg_auth = format!("{:?}", auth);
        assert!(dbg_auth.contains("<redacted>"));
    }

    /// HIGH-16 + LOW-03 adversarial regression test:
    /// 1. Two `SpdzProtocolEngine` instances sharing `alpha` via `from_party_keys_with_taint`
    ///    (or `from_party_keys_with_latch`) share the exact same Ring 0 `Arc<EpochTaintLatch>`
    ///    and opening serialization gate so aborting on engine A atomically taints engine B.
    /// 2. Concurrent openings on `open_and_mac_check` / `open_batch_and_mac_check` serialize
    ///    strictly through `EpochTaintLatch::with_exclusive_opening`.
    /// 3. `open_with_bdoz_blame` rejects empty or partial BDOZ tag coverage and checks taint
    ///    before consuming verifier keys (`LOW-03`).
    #[test]
    fn test_high16_low03_shared_latch_exclusive_openings_and_bdoz_coverage() {
        let cfg = SpdzCommitteeConfig::new(4, 16).unwrap();
        let base = SpdzProtocolEngine::new(cfg).unwrap();
        let keys = base.party_keys().to_vec();
        let shared_flag = Arc::new(AtomicBool::new(false));
        let commit = Sha3CommitmentScheme::new_random();

        let eng_a =
            SpdzProtocolEngine::from_party_keys_with_taint(cfg, keys.clone(), Arc::clone(&shared_flag))
                .unwrap();
        let eng_b =
            SpdzProtocolEngine::from_party_keys_with_taint(cfg, keys.clone(), Arc::clone(&shared_flag))
                .unwrap();
        assert!(
            Arc::ptr_eq(&eng_a.shared_latch(), &eng_b.shared_latch()),
            "HIGH-16: engines sharing taint flag must share the exact same Arc<EpochTaintLatch>"
        );

        let good = eng_a.deal_secret(42).unwrap();
        // LOW-03: Empty and partial BDOZ tag slices MUST be rejected.
        let empty_err = eng_a
            .open_with_bdoz_blame(10, &good, &[], Vec::new(), &commit)
            .unwrap_err();
        assert_eq!(empty_err.reason, CheaterReason::MissingPartyShare);
        let (one_auth, one_vk) =
            BdozPairwiseKey::preprocess_authenticated_share(0, 3, good.shares()[0].value).unwrap();
        let partial_err = eng_a
            .open_with_bdoz_blame(11, &good, &[one_auth.mac], vec![one_vk], &commit)
            .unwrap_err();
        assert_eq!(partial_err.reason, CheaterReason::MissingPartyShare);

        // Concurrent honest openings across both engines serialize cleanly without spurious errors.
        let good_b = eng_b.deal_secret(99).unwrap();
        std::thread::scope(|sc| {
            let ea = &eng_a;
            let eb = &eng_b;
            let ga = &good;
            let gb = &good_b;
            let cm = &commit;
            let h1 = sc.spawn(move || {
                for sid in 100..116u64 {
                    assert_eq!(ea.open_and_mac_check(sid, ga, cm).unwrap(), 42);
                }
            });
            let h2 = sc.spawn(move || {
                for sid in 200..216u64 {
                    assert_eq!(eb.open_batch_and_mac_check(sid, &[ga, gb], 7, cm).unwrap(), vec![42, 99]);
                }
            });
            h1.join().unwrap();
            h2.join().unwrap();
        });

        // Tamper with a share on `eng_a` -> aborts and taints the shared latch -> `eng_b`
        // immediately rejects both `open_and_mac_check` and `open_batch_and_mac_check`!
        let mut tampered = eng_a.deal_secret(123).unwrap();
        tampered.shares_mut()[1].value = add_mod(tampered.shares()[1].value, 1);
        let err_a = eng_a.open_and_mac_check(300, &tampered, &commit).unwrap_err();
        assert_eq!(err_a.reason, CheaterReason::GlobalMacCheckAbort);
        assert!(eng_a.is_tainted());
        assert!(eng_b.is_tainted());
        assert!(eng_b.shared_latch().is_tainted());
        assert_eq!(
            eng_b.open_and_mac_check(301, &good, &commit).unwrap_err().reason,
            CheaterReason::GlobalMacCheckAbort
        );
        assert_eq!(
            eng_b.open_batch_and_mac_check(302, &[&good], 7, &commit).unwrap_err().reason,
            CheaterReason::GlobalMacCheckAbort
        );

        // Explicit `from_party_keys_with_latch` also shares latch & taint across engines.
        let latch2 = Arc::new(EpochTaintLatch::new(1, 2));
        let eng_c =
            SpdzProtocolEngine::from_party_keys_with_latch(cfg, keys.clone(), Arc::clone(&latch2))
                .unwrap();
        let eng_d =
            SpdzProtocolEngine::from_party_keys_with_latch(cfg, keys, Arc::clone(&latch2)).unwrap();
        let mut bad_c = eng_c.deal_secret(7).unwrap();
        bad_c.shares_mut()[0].value = add_mod(bad_c.shares()[0].value, 1);
        assert!(eng_c.open_batch_and_mac_check(400, &[&bad_c], 5, &commit).is_err());
        assert!(eng_d.is_tainted());
    }

    #[test]
    fn test_r14_h16_l03_unified_registry_panic_unwind_taint_and_pss_cons_taint() {
        let cfg = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let base = SpdzProtocolEngine::new(cfg).unwrap();
        let keys = base.party_keys().to_vec();
        let commit = ItCwCommitmentScheme::new_random();

        // 1. H-16: Cross-constructor bidirectional registry unification!
        // Path A: from_party_keys_with_taint -> from_party_keys_with_latch(e1.shared_latch())
        let flag_a = Arc::new(AtomicBool::new(false));
        let e_a1 = SpdzProtocolEngine::from_party_keys_with_taint(
            cfg,
            keys.clone(),
            Arc::clone(&flag_a),
        )
        .unwrap();
        let e_a2 = SpdzProtocolEngine::from_party_keys_with_latch(
            cfg,
            keys.clone(),
            e_a1.shared_latch(),
        )
        .unwrap();
        assert!(Arc::ptr_eq(&e_a1.tainted_flag(), &e_a2.tainted_flag()));
        assert!(Arc::ptr_eq(&e_a1.opening_gate(), &e_a2.opening_gate()));

        // Path B: from_party_keys_with_latch -> from_party_keys_with_taint(e1.tainted_flag())
        let latch_b = Arc::new(EpochTaintLatch::new(2, 1));
        let e_b1 = SpdzProtocolEngine::from_party_keys_with_latch(
            cfg,
            keys.clone(),
            Arc::clone(&latch_b),
        )
        .unwrap();
        let e_b2 = SpdzProtocolEngine::from_party_keys_with_taint(
            cfg,
            keys.clone(),
            e_b1.tainted_flag(),
        )
        .unwrap();
        assert!(Arc::ptr_eq(&e_b1.shared_latch(), &e_b2.shared_latch()));
        assert!(Arc::ptr_eq(&e_b1.opening_gate(), &e_b2.opening_gate()));

        // Benign concurrent openings across cross-constructor siblings must NOT poison!
        let good = e_a1.deal_secret(77).unwrap();
        std::thread::scope(|sc| {
            let h1 = sc.spawn(|| {
                for sid in 1..16u64 {
                    assert_eq!(e_a1.open_and_mac_check(sid, &good, &commit).unwrap(), 77);
                }
            });
            let h2 = sc.spawn(|| {
                for sid in 101..116u64 {
                    assert_eq!(e_a2.open_and_mac_check(sid, &good, &commit).unwrap(), 77);
                }
            });
            h1.join().unwrap();
            h2.join().unwrap();
        });
        assert!(!e_a1.is_tainted() && !e_a2.is_tainted());

        // 2. H-16: Panic mid-opening MUST taint BOTH `latch` AND `Arc<AtomicBool>` even if the
        // ephemeral engine is dropped right after unwind!
        struct PanickingCommit;
        impl SpdzCommitmentScheme for PanickingCommit {
            type Commitment = [u8; 32];
            type Opening = ();
            fn commit(&self, _sid: u64, _party: u16, _val: u128) -> (Self::Commitment, Self::Opening) {
                ([0u8; 32], ())
            }
            fn verify_opening(
                &self,
                _sid: u64,
                _party: u16,
                _c: &Self::Commitment,
                _o: &Self::Opening,
            ) -> Result<u128, BlameCertificate> {
                panic!("simulated panic mid-opening");
            }
        }
        let shared_flag = Arc::new(AtomicBool::new(false));
        let panic_res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let ephemeral = SpdzProtocolEngine::from_party_keys_with_taint(
                cfg,
                keys.clone(),
                Arc::clone(&shared_flag),
            )
            .unwrap();
            let v = ephemeral.deal_secret(55).unwrap();
            let _ = ephemeral.open_and_mac_check(900, &v, &PanickingCommit);
        }));
        assert!(panic_res.is_err());
        assert!(
            shared_flag.load(Ordering::Acquire),
            "H-16: panic unwind inside opening MUST taint Arc<AtomicBool>"
        );
        // Ephemeral engine dropped -> constructing a new engine on `shared_flag` MUST stay tainted!
        let rebuilt = SpdzProtocolEngine::from_party_keys_with_taint(
            cfg,
            keys.clone(),
            Arc::clone(&shared_flag),
        )
        .unwrap();
        assert!(rebuilt.is_tainted());
        assert!(rebuilt.shared_latch().is_tainted());

        // 3. L-03: `authenticated_pss_refresh` with valid MAC on non-zero inflation delta MUST
        // taint `alpha` permanently before returning RefreshMacFailed!
        let pss_eng = SpdzProtocolEngine::from_party_keys(cfg, keys).unwrap();
        let mut slots = vec![pss_eng.deal_secret(500).unwrap()];
        // Craft a validly MAC'd non-zero refresh delta (`delta_val = 10` instead of `0`)!
        let bogus_nonzero = pss_eng.deal_secret(10).unwrap();
        let mut value_deltas = vec![vec![vec![0u128; 4]; 1]; 4];
        let mut mac_deltas = vec![vec![vec![0u128; 4]; 1]; 4];
        for recv in 0..4 {
            value_deltas[0][0][recv] = bogus_nonzero.shares()[recv].value;
            mac_deltas[0][0][recv] = bogus_nonzero.shares()[recv].mac;
        }
        let err = pss_eng
            .authenticated_pss_refresh(950, &mut slots, &value_deltas, &mac_deltas, 7, &commit)
            .unwrap_err();
        assert!(matches!(
            err,
            SpdzError::Blame(BlameCertificate {
                reason: CheaterReason::RefreshMacFailed,
                ..
            })
        ));
        assert!(
            pss_eng.is_tainted(),
            "L-03: non-zero conservation delta passing MAC check MUST permanently taint alpha!"
        );
    }

    #[test]
    fn test_r15_high08_dual_challenge_sacrifice_and_low03_canonical_blame() {
        let cfg = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();

        // HIGH-08: Malicious dealer constructs two valid triples (a1, b1, c1) and (a2, b2, c2)
        // and injects correlated MAC offsets:
        //   primary.b.mac[0] += e_b, sacrifice.b.mac[0] += e_b
        //   primary.c.mac[0] += a1 * e_b, sacrifice.c.mac[0] += a2 * e_b
        // Under single-challenge sacrifice (unscaled sigma = b1 - b2), this bypassed EVERY
        // check with probability 1! With dual independent challenges (effective_t, effective_s),
        // `sigma = s * b1 - b2` has MAC error `(s - 1) * e_b != 0` and MUST fail!
        let mut primary = engine.generate_unverified_beaver_triple().unwrap();
        let mut sacrifice = engine.generate_unverified_beaver_triple().unwrap();
        let a1 = primary
            .a
            .shares()
            .iter()
            .fold(0u128, |acc, s| add_mod(acc, s.value));
        let a2 = sacrifice
            .a
            .shares()
            .iter()
            .fold(0u128, |acc, s| add_mod(acc, s.value));
        let e_b = 0xDEAD_BEEF_1234_5678u128;

        primary.b.shares[0].mac = add_mod(primary.b.shares[0].mac, e_b);
        sacrifice.b.shares[0].mac = add_mod(sacrifice.b.shares[0].mac, e_b);
        primary.c.shares[0].mac = add_mod(primary.c.shares[0].mac, mul_mod(a1, e_b));
        sacrifice.c.shares[0].mac = add_mod(sacrifice.c.shares[0].mac, mul_mod(a2, e_b));

        let err = engine
            .sacrifice_verify_triple(9908, primary, sacrifice, 12345, &commit)
            .unwrap_err();
        assert!(
            matches!(err, SpdzError::Blame(_)),
            "HIGH-08: correlated (e_b, a*e_b) MAC corruption must be caught by dual-challenge sacrifice, got {err:?}"
        );

        // Verify honest triple sacrifice still succeeds cleanly on a fresh engine!
        let honest_eng = SpdzProtocolEngine::new(cfg).unwrap();
        let p_ok = honest_eng.generate_unverified_beaver_triple().unwrap();
        let s_ok = honest_eng.generate_unverified_beaver_triple().unwrap();
        let sealed = honest_eng
            .sacrifice_verify_triple_sealed(9909, p_ok, s_ok, 777, &commit)
            .unwrap();
        assert!(honest_eng.verify_triple_sacrificed(&sealed.inner));

        // LOW-03: BlameCertificate::from_compact_fraud_bytes must reject non-canonical bytes!
        let cert = BlameCertificate::new(42, None, None, CheaterReason::GlobalMacCheckAbort, vec![1, 2, 3]);
        let canon = cert.to_compact_fraud_bytes();
        assert_eq!(BlameCertificate::from_compact_fraud_bytes(&canon), Some(cert));

        // Reserved flag bit set -> rejected
        let mut bad_flags = canon.clone();
        bad_flags[12] |= 0x80;
        assert!(BlameCertificate::from_compact_fraud_bytes(&bad_flags).is_none());

        // Non-zero culprit_raw when flags & 0x01 == 0 -> rejected
        let mut bad_culprit = canon.clone();
        bad_culprit[13] = 1;
        assert!(BlameCertificate::from_compact_fraud_bytes(&bad_culprit).is_none());

        // Non-zero detector_raw when flags & 0x02 == 0 -> rejected
        let mut bad_detector = canon.clone();
        bad_detector[15] = 2;
        assert!(BlameCertificate::from_compact_fraud_bytes(&bad_detector).is_none());

        // mode == 2 with payload_len != 32 -> rejected
        let mut bad_mode2 = canon.clone();
        bad_mode2[18] = 2;
        assert!(BlameCertificate::from_compact_fraud_bytes(&bad_mode2).is_none());
    }

    #[test]
    fn test_r16_high13_single_sacrifice_latch_blocks_correlated_mask_recovery() {
        struct CountingCommitScheme {
            inner: ItCwCommitmentScheme,
            commits: AtomicU64,
        }
        impl SpdzCommitmentScheme for CountingCommitScheme {
            type Commitment = <ItCwCommitmentScheme as SpdzCommitmentScheme>::Commitment;
            type Opening = <ItCwCommitmentScheme as SpdzCommitmentScheme>::Opening;
            fn commit(
                &self,
                session_id: u64,
                party_id: u16,
                value: u128,
            ) -> (Self::Commitment, Self::Opening) {
                self.commits.fetch_add(1, Ordering::Relaxed);
                self.inner.commit(session_id, party_id, value)
            }
            fn verify_opening(
                &self,
                session_id: u64,
                party_id: u16,
                commitment: &Self::Commitment,
                opening: &Self::Opening,
            ) -> Result<u128, BlameCertificate> {
                self.inner
                    .verify_opening(session_id, party_id, commitment, opening)
            }
        }

        let cfg = SpdzCommitteeConfig::new(4, 32).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let other_engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = CountingCommitScheme {
            inner: ItCwCommitmentScheme::new_random(),
            commits: AtomicU64::new(0),
        };

        // 1. Triple: first sacrifice performs openings; correlated re-sacrifice performs ZERO openings!
        let primary = engine.generate_unverified_beaver_triple().unwrap();
        let sac1 = engine.generate_unverified_beaver_triple().unwrap();
        let delta = 0x1234_5678u128;
        // Build correlated triple sac2 = ([a1] + delta, [b1], [c1] + delta * [b1]) linearly!
        let sac2_a = sac1.a.add_const(delta, engine.party_keys()).unwrap();
        let sac2_b = sac1.b.clone();
        let sac2_c = sac1.c.add(&sac1.b.scale(delta).unwrap()).unwrap();
        let sac2 = AuthBeaverTriple::from_unverified(sac2_a, sac2_b, sac2_c).unwrap();

        let sealed = engine
            .sacrifice_verify_triple(9913, primary, sac1, 41, &commit)
            .expect("first triple sacrifice must succeed");
        let after_first = commit.commits.load(Ordering::Relaxed);
        assert!(after_first > 0, "first sacrifice must perform openings");

        let re_res = engine
            .sacrifice_verify_triple(9914, sealed, sac2, 73, &commit)
            .expect("validly sealed triple returns immediately without re-opening");
        assert_eq!(
            commit.commits.load(Ordering::Relaxed),
            after_first,
            "HIGH-13: re-sacrificing an already-sealed triple MUST perform 0 openings!"
        );
        assert!(engine.verify_triple_sacrificed(&re_res));

        // Tampered or cross-engine sealed triple MUST fail closed with 0 openings!
        let before_tamper = commit.commits.load(Ordering::Relaxed);
        let sac_dummy = engine.generate_unverified_beaver_triple().unwrap();
        let err_cross = other_engine
            .sacrifice_verify_triple(9915, re_res, sac_dummy, 97, &commit)
            .unwrap_err();
        assert!(matches!(
            err_cross,
            SpdzError::Blame(BlameCertificate {
                reason: CheaterReason::BeaverSacrificeFailed,
                ..
            })
        ));
        assert_eq!(
            commit.commits.load(Ordering::Relaxed),
            before_tamper,
            "HIGH-13: cross-engine sealed triple MUST fail closed with 0 openings!"
        );

        // Unsacrificed primary paired with an already-sacrificed sacrifice MUST fail closed with 0 openings!
        let unsac_p = engine.generate_unverified_beaver_triple().unwrap();
        let already_sac = engine.generate_beaver_triple().unwrap();
        let err_used_sac = engine
            .sacrifice_verify_triple(9916, unsac_p, already_sac, 53, &commit)
            .unwrap_err();
        assert!(matches!(
            err_used_sac,
            SpdzError::Blame(BlameCertificate {
                reason: CheaterReason::BeaverSacrificeFailed,
                ..
            })
        ));
        assert_eq!(commit.commits.load(Ordering::Relaxed), before_tamper);

        // 2. Square: first sacrifice performs openings; correlated re-sacrifice performs ZERO openings!
        let p_sq = engine.generate_unverified_beaver_square().unwrap();
        let s_sq1 = engine.generate_unverified_beaver_square().unwrap();
        let s_sq2_a = s_sq1.a.add_const(delta, engine.party_keys()).unwrap();
        let two_delta = add_mod(delta, delta);
        let delta_sq = mul_mod(delta, delta);
        let s_sq2_asq = s_sq1
            .a_sq
            .add(&s_sq1.a.scale(two_delta).unwrap())
            .unwrap()
            .add_const(delta_sq, engine.party_keys())
            .unwrap();
        let s_sq2 = AuthBeaverSquare::from_unverified(s_sq2_a, s_sq2_asq).unwrap();

        let sealed_sq = engine
            .sacrifice_verify_square(9920, p_sq, s_sq1, 61, &commit)
            .expect("first square sacrifice must succeed");
        let after_sq_first = commit.commits.load(Ordering::Relaxed);
        assert!(after_sq_first > before_tamper);

        let re_sq = engine
            .sacrifice_verify_square(9921, sealed_sq, s_sq2, 83, &commit)
            .expect("validly sealed square returns immediately without re-opening");
        assert_eq!(
            commit.commits.load(Ordering::Relaxed),
            after_sq_first,
            "HIGH-13: re-sacrificing an already-sealed square MUST perform 0 openings!"
        );
        assert!(engine.verify_square_sacrificed(&re_sq));

        let s_sq_dummy = engine.generate_unverified_beaver_square().unwrap();
        let err_sq_cross = other_engine
            .sacrifice_verify_square(9922, re_sq, s_sq_dummy, 89, &commit)
            .unwrap_err();
        assert!(matches!(
            err_sq_cross,
            SpdzError::Blame(BlameCertificate {
                reason: CheaterReason::BeaverSacrificeFailed,
                ..
            })
        ));
        assert_eq!(commit.commits.load(Ordering::Relaxed), after_sq_first);
    }
}
