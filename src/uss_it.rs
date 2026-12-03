//! Pure Information-Theoretic (`P = NP`-Proof) Unconditionally Secure One-Time Signatures (`ItUss`)
//! over the Mersenne prime field `F_(2^127 - 1)` (Hanaoka-Shikata-Zheng-Imai / Desmedt-Frankel-Yung
//! Multireceiver Polynomial Authentication).
//!
//! # Honest Threat Model & Mathematical Guarantee
//! - **Zero computational assumptions**: Zero SHA/Keccak, zero ECC, zero RSA, zero lattices, zero
//!   external crates. Security rests strictly on Shannon information theory over `F_(2^127 - 1)`.
//! - **Survives `N - 1` of `N` (99.9%) colluding verifiers + `P = NP` + infinite quantum compute**:
//!   * For `N` verifiers at distinct public points `v_j = j` (`1..=N`) and polynomial degree
//!     `k = N - 1` (default [`UssParams::full_dishonest_majority`]):
//!   * Signer generates `L + 1` uniform degree-`k` polynomials `A_0(X), ..., A_L(X) in F_p[X]`
//!     **100% offline** on an air-gapped machine, using hardware QRNG / OS CSPRNG.
//!   * Each verifier `V_j` receives **ONLY** its independent evaluation vector
//!     `vk_j = (v_j, A_0(v_j), ..., A_L(v_j))` (176 bytes/slot) over a private pairwise channel
//!     (QKD / TieredKeyMesh / offline split courier). No central server ever generates user keys
//!     or observes another verifier's share.
//!   * To sign a canonical injective message vector `M = (m_1, ..., m_L) in F_p^L` (zero hashing!),
//!     the signer durably burns `slot_id` in [`UssWalBook`] (`fsync` + disk zero-wipe BEFORE emit)
//!     and outputs a single degree-`k` polynomial:
//!     `sigma(X) = A_0(X) + sum_{l=1..L} m_l * A_l(X) mod (2^127 - 1)`.
//!   * Honest verifier `V_h` evaluates `sigma(v_h)` via Horner's rule and checks in constant time
//!     (`ct_eq_u128`): `sigma(v_h) == A_0(v_h) + sum_{l=1..L} m_l * A_l(v_h) mod (2^127 - 1)`,
//!     permanently burning `slot_id`.
//!   * **Exact Unconditional Forgery Bound**: Even if `N - 1` corrupt verifiers pool ALL their
//!     `vk_j` shares, observe 1 valid signature `(sigma, M)`, and possess unbounded compute (`P = NP`),
//!     forging a valid signature for ANY `M' != M` accepted by the single remaining honest verifier
//!     `V_h` succeeds with probability **exactly `1 / (2^127 - 1) < 2^-126.99`**.
//! - **Honest Trade-off**: Because zero-setup public-key cryptography mathematically implies
//!   one-way functions, pure-IT `ItUss` requires delivering each verifier's independent `vk_j`
//!   share before spending. For zero-contact offline receiving without pre-distributed shares,
//!   pair with `AuthTier::OtsHash` or `AuthTier::HybridDual` (`crate::ots_sig`).

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64"
    )
))]
const UNIX_O_NOFOLLOW: i32 = 0o100000;

#[cfg(all(
    target_os = "linux",
    not(any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64"
    ))
))]
const UNIX_O_NOFOLLOW: i32 = 0o400000;

#[cfg(any(
    target_os = "macos",
    target_os = "freebsd",
    target_os = "openbsd",
    target_os = "netbsd",
    target_os = "dragonfly"
))]
const UNIX_O_NOFOLLOW: i32 = 0x0100;

#[cfg(all(
    unix,
    not(any(
        target_os = "linux",
        target_os = "macos",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    ))
))]
const UNIX_O_NOFOLLOW: i32 = 0;

/// Companion MAC-authenticated USS WAL + next_slot_id high-water mark magic (`M-16`, `M-17`).
const USS_HWM_MAGIC: &[u8; 8] = b"VRUSSHW1";
/// Fixed byte length of `<path>.hwm`: magic(8) + wal_seq(8) + last_wal_mac(32) + min_next_slot_id(8) + mac(32).
const USS_HWM_LEN: usize = 8 + 8 + 32 + 8 + 32;

use crate::field::{
    PRIME_P, add_mod, ct_eq_u128, mul_mod, random_field_elem, zeroize_slice, zeroize_u128,
};
use crate::hw_entropy::discover_best_entropy_source;
use crate::qkd::EntropySource;

/// Number of canonical 120-bit field message limbs per `ItUss` signature (`10 * 15 = 150` bytes
/// injective capacity - zero hashing required for canonical Vernam transactions!).
pub const USS_MSG_LIMBS: usize = 10;

/// Number of polynomials per one-time signing slot (`A_0` pad polynomial + `A_1..A_10` message polynomials).
pub const USS_NUM_POLYS: usize = USS_MSG_LIMBS + 1;

/// Maximum byte length directly packable via [`UssMessageLimbs::pack_bytes_injective`]
/// (`2` length bytes + `148` payload bytes = `150` bytes = `10` limbs strictly `< 2^120 < PRIME_P`).
pub const USS_MAX_INJECTIVE_BYTES: usize = USS_MSG_LIMBS * 15 - 2;

/// Maximum verifier committee size supported by `ItUss` (DoS / memory guard).
pub const USS_MAX_VERIFIERS: usize = 1_024;

// Binary storage constants for `UssWalBook` v2 (authenticated + optional passphrase encryption).
const USS_DATA_MAGIC: &[u8; 8] = b"VRNMUSS1";
const USS_DATA_VERSION: u32 = 2;
const USS_FLAG_ENCRYPTED: u32 = 0x0000_0001;
// magic(8) + ver(4) + num_v(4) + k(4) + flags(4) + rounds(4) + salt(32) + wal_mac_key_box(32) + hdr_mac(32)
const USS_DATA_HEADER_LEN: u64 = 124;
const USS_SLOT_BURNED: u8 = 0x00;
const USS_SLOT_ACTIVE: u8 = 0x01;

const USS_WAL_MAGIC: &[u8; 8] = b"VRNMUW03";
const USS_WAL_HEADER_LEN: u64 = 8;
const USS_WAL_OP_BURN: u8 = 0xC1;
// M-03: op(1) + seq(8) + slot_id(8) + !slot_id(8) + chained SHA3-256 MAC(32) = 57 bytes.
const USS_WAL_RECORD_BODY_LEN: usize = 1 + 8 + 8 + 8;
const USS_WAL_RECORD_LEN: usize = USS_WAL_RECORD_BODY_LEN + 32;

const USS_STORE_MAGIC_V2: &[u8; 8] = b"VRNMUV02";

/// Errors returned by Pure-IT Unconditionally Secure One-Time Signatures (`ItUss`).
#[derive(Debug)]
pub enum UssError {
    /// Invalid `UssParams` (e.g., `num_verifiers == 0`, `k >= num_verifiers`, or `> USS_MAX_VERIFIERS`).
    InvalidParams(String),
    /// Message byte slice exceeded [`USS_MAX_INJECTIVE_BYTES`].
    MessageTooLong { len: usize, max: usize },
    /// Field scalar was non-canonical (`>= PRIME_P = 2^127 - 1`).
    NonCanonicalFieldElement,
    /// Verifier coordinate `verifier_x` is zero or out of range `1..=num_verifiers`.
    InvalidVerifierPoint { verifier_x: u64, max: usize },
    /// Signature slot ID did not match the verifier share's slot ID.
    SlotIdMismatch { expected: u64, got: u64 },
    /// Signature polynomial degree did not match the expected threshold `k`.
    DegreeMismatch { expected_k: usize, got_k: usize },
    /// Constant-time polynomial verification failed (forgery or tampering detected).
    VerificationFailed,
    /// Slot ID was already burned (replay or two-time-sign forbidden).
    SlotAlreadyBurned(u64),
    /// Requested slot ID was not found in the verifier store or WAL book.
    SlotNotFound(u64),
    /// Duplicate slot ID rejected during insertion.
    DuplicateSlotId(u64),
    /// No unused one-time USS slots remain in the WAL book.
    SlotsExhausted,
    /// Malformed binary encoding.
    InvalidEncoding(String),
    /// Another process already holds the exclusive `.uss.lock` file on this keystore.
    LockContention(String),
    /// On-disk WAL or data file is corrupted or missing its companion WAL.
    CorruptStorage(String),
    /// Underlying filesystem I/O error.
    Io(io::Error),
}

impl fmt::Display for UssError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidParams(msg) => write!(f, "invalid USS parameters: {msg}"),
            Self::MessageTooLong { len, max } => {
                write!(f, "USS injective message length {len} exceeds max {max}")
            }
            Self::NonCanonicalFieldElement => {
                write!(f, "non-canonical F_(2^127 - 1) field element (>= PRIME_P)")
            }
            Self::InvalidVerifierPoint { verifier_x, max } => {
                write!(f, "invalid verifier point x={verifier_x} (must be in 1..={max})")
            }
            Self::SlotIdMismatch { expected, got } => {
                write!(f, "USS slot_id mismatch: expected {expected}, got {got}")
            }
            Self::DegreeMismatch { expected_k, got_k } => {
                write!(f, "USS polynomial degree mismatch: expected k={expected_k}, got {got_k}")
            }
            Self::VerificationFailed => {
                write!(f, "information-theoretic USS signature verification failed")
            }
            Self::SlotAlreadyBurned(id) => {
                write!(f, "USS one-time slot {id} already burned (replay/reuse forbidden)")
            }
            Self::SlotNotFound(id) => write!(f, "USS slot {id} not found"),
            Self::DuplicateSlotId(id) => write!(f, "duplicate USS slot_id {id}"),
            Self::SlotsExhausted => write!(f, "USS WAL book exhausted: no unused slots remaining"),
            Self::InvalidEncoding(msg) => write!(f, "invalid USS encoding: {msg}"),
            Self::LockContention(msg) => write!(f, "USS exclusive lock contention: {msg}"),
            Self::CorruptStorage(msg) => write!(f, "corrupt USS storage: {msg}"),
            Self::Io(err) => write!(f, "USS storage I/O error: {err}"),
        }
    }
}

impl Error for UssError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Io(err) => Some(err),
            _ => None,
        }
    }
}

impl From<io::Error> for UssError {
    fn from(err: io::Error) -> Self {
        Self::Io(err)
    }
}

/// Draw `count` unbiased uniform elements in `[0, PRIME_P)` from the best available physical QRNG
/// (`/dev/hwrng` or `VRNM_QRNG_DEVICE` with NIST SP 800-90B continuous health tests) mixed with OS
/// entropy, falling back cleanly to OS CSPRNG.
///
/// Uses RAII volatile-zeroizing guards (`ZeroizeBytes`, `ZeroizeBuf`, `ZeroizeU128Vec`) so secret
/// polynomial draws cannot linger in heap/stack memory even on panic or early exit.
fn sample_best_field_elems(count: usize) -> Vec<u128> {
    let mut source = discover_best_entropy_source();
    let mut raw = crate::ct_hardening::ZeroizeBytes::zeroed(count * 16);
    let hw_ok = source.fill_random(raw.as_mut_slice()).is_ok();
    let mut out = crate::ct_hardening::ZeroizeU128Vec::with_capacity(count);
    if hw_ok {
        for chunk in raw.as_slice().chunks_exact(16) {
            let mut arr = crate::ct_hardening::ZeroizeBuf::<16>::zeroed();
            arr.as_mut_bytes().copy_from_slice(chunk);
            let cand = u128::from_le_bytes(*arr.as_bytes()) & PRIME_P;
            out.push(if cand < PRIME_P {
                cand
            } else {
                random_field_elem()
            });
        }
    } else {
        for _ in 0..count {
            out.push(random_field_elem());
        }
    }
    out.into_inner()
}

/// Evaluate polynomial `coeffs[0] + coeffs[1]*x + ... + coeffs[k]*x^k (mod PRIME_P)` via Horner's rule.
#[inline]
fn eval_poly_horner(coeffs: &[u128], x: u128) -> u128 {
    let mut acc = 0u128;
    for &c in coeffs.iter().rev() {
        acc = add_mod(mul_mod(acc, x), c);
    }
    acc
}

/// Parameters for a Pure-IT Unconditionally Secure One-Time Signature committee.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UssParams {
    /// Total number of verifiers `N` (`1..=USS_MAX_VERIFIERS`).
    pub num_verifiers: usize,
    /// Polynomial degree `k` = maximum number of colluding malicious verifiers tolerated unconditionally.
    /// Setting `k = num_verifiers - 1` achieves full `(N - 1)-of-N` dishonest-majority security!
    pub collusion_threshold_k: usize,
}

impl UssParams {
    /// Construct maximum dishonest-majority parameters `k = num_verifiers - 1` surviving up to
    /// `N - 1` of `N` (99.9%) colluding verifiers against a `P = NP` unbounded adversary.
    ///
    /// **Consensus Transferability Boundary (H-02):** Because degree `k = N - 1` has zero algebraic
    /// redundancy over `N` verifier points, a dishonest signer holding `A_0..A_L` can interpolate a
    /// polynomial accepted by an arbitrary subset `S` of verifiers and rejected by `N \ S`.
    /// Standalone `k = N - 1` USS is therefore **non-transferable** against a dishonest signer;
    /// consensus-critical settlement MUST use `AuthTier::HybridDual` or gate irreversible slot burn
    /// behind a BFT quorum (or choose `k + max_faults < num_verifiers`).
    pub fn full_dishonest_majority(num_verifiers: usize) -> Result<Self, UssError> {
        if num_verifiers == 0 || num_verifiers > USS_MAX_VERIFIERS {
            return Err(UssError::InvalidParams(format!(
                "num_verifiers must be in 1..={USS_MAX_VERIFIERS}, got {num_verifiers}"
            )));
        }
        Ok(Self {
            num_verifiers,
            collusion_threshold_k: num_verifiers - 1,
        })
    }

    /// Returns `true` iff `(num_verifiers, collusion_threshold_k)` prevents a dishonest signer
    /// colluding with `max_faults` Byzantine verifiers from reaching a split BFT quorum of size
    /// `Q = num_verifiers - max_faults` (requires `k + 2 * max_faults < num_verifiers`, H-01).
    /// Always `false` for `full_dishonest_majority` when `max_faults >= 1`.
    #[inline]
    pub const fn is_consensus_transferable(&self, max_faults: usize) -> bool {
        self.collusion_threshold_k
            .saturating_add(max_faults.saturating_mul(2))
            < self.num_verifiers
    }

    /// Construct custom `(num_verifiers, collusion_threshold_k)` parameters with `k < num_verifiers`.
    pub fn new(num_verifiers: usize, collusion_threshold_k: usize) -> Result<Self, UssError> {
        if num_verifiers == 0 || num_verifiers > USS_MAX_VERIFIERS {
            return Err(UssError::InvalidParams(format!(
                "num_verifiers must be in 1..={USS_MAX_VERIFIERS}, got {num_verifiers}"
            )));
        }
        if collusion_threshold_k >= num_verifiers {
            return Err(UssError::InvalidParams(format!(
                "collusion_threshold_k ({collusion_threshold_k}) must be < num_verifiers ({num_verifiers})"
            )));
        }
        Ok(Self {
            num_verifiers,
            collusion_threshold_k,
        })
    }

    /// Number of coefficients per degree-`k` polynomial (`k + 1`).
    #[inline]
    pub const fn poly_len(&self) -> usize {
        self.collusion_threshold_k + 1
    }
}

/// Strictly injective fixed-width message vector `M = (m_1, ..., m_10) in F_(2^127 - 1)^10`.
///
/// Packs up to `148` arbitrary message bytes (length-prefixed into 15-byte limbs strictly `< 2^120`)
/// with **zero hashing** so even an adversary with `P = NP` / unbounded compute cannot find a
/// message collision.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UssMessageLimbs([u128; USS_MSG_LIMBS]);

impl UssMessageLimbs {
    /// Injectively pack `bytes` (`<= 148` bytes) with a 2-byte big-endian length prefix into 10
    /// canonical `F_(2^127 - 1)` elements strictly `< 2^120`.
    pub fn pack_bytes_injective(bytes: &[u8]) -> Result<Self, UssError> {
        if bytes.len() > USS_MAX_INJECTIVE_BYTES {
            return Err(UssError::MessageTooLong {
                len: bytes.len(),
                max: USS_MAX_INJECTIVE_BYTES,
            });
        }
        let mut padded = [0u8; USS_MSG_LIMBS * 15];
        padded[0..2].copy_from_slice(&(bytes.len() as u16).to_be_bytes());
        padded[2..2 + bytes.len()].copy_from_slice(bytes);

        let mut limbs = [0u128; USS_MSG_LIMBS];
        for (i, chunk) in padded.chunks_exact(15).enumerate() {
            let mut buf = [0u8; 16];
            buf[..15].copy_from_slice(chunk);
            limbs[i] = u128::from_le_bytes(buf);
        }
        Ok(Self(limbs))
    }

    /// Construct directly from 10 canonical `F_(2^127 - 1)` elements (`< PRIME_P`).
    pub fn from_canonical(limbs: [u128; USS_MSG_LIMBS]) -> Result<Self, UssError> {
        if limbs.iter().any(|&v| v >= PRIME_P) {
            return Err(UssError::NonCanonicalFieldElement);
        }
        Ok(Self(limbs))
    }

    /// Borrow the 10 canonical field elements.
    #[inline]
    pub const fn as_limbs(&self) -> &[u128; USS_MSG_LIMBS] {
        &self.0
    }
}

/// One verifier's independent private verification vector `vk_j = (v_j, A_0(v_j), ..., A_L(v_j))`
/// for a single one-time slot `slot_id`.
///
/// Redacted in `Debug` and volatile-zeroized on `Drop`.
#[derive(Clone, PartialEq, Eq)]
pub struct UssVerifierShare {
    pub slot_id: u64,
    /// Non-zero public evaluation coordinate `v_j in 1..=num_verifiers`.
    pub verifier_x: u64,
    pub params: UssParams,
    /// Optional required `AuthTier` discriminant (`0` = unspecified, `1` = `ItUss`, `2` = `OtsHash`,
    /// `3` = `HybridDual`, H-03). Persisted in the high byte of the 32-bit `num_verifiers` header
    /// field so wire `BYTE_LEN` stays 200 bytes while preventing pre-first-spend downgrades!
    required_auth_tier_u8: u8,
    /// `[A_0(v_j), A_1(v_j), ..., A_10(v_j)]` in `F_(2^127 - 1)`.
    evals: [u128; USS_NUM_POLYS],
}

impl UssVerifierShare {
    /// Serialized binary byte length of one `UssVerifierShare`:
    /// `slot_id(8) + verifier_x(8) + (tier<<24 | num_verifiers)(4) + degree_k(4) + 11 * 16 = 200` bytes.
    pub const BYTE_LEN: usize = 8 + 8 + 4 + 4 + USS_NUM_POLYS * 16;

    /// Construct a validated verifier share from raw canonical evaluations.
    pub fn from_raw(
        slot_id: u64,
        verifier_x: u64,
        params: UssParams,
        evals: [u128; USS_NUM_POLYS],
    ) -> Result<Self, UssError> {
        Self::from_raw_with_tier(slot_id, verifier_x, params, evals, 0)
    }

    /// Construct a validated verifier share carrying an explicit required `AuthTier` tag (H-03).
    pub fn from_raw_with_tier(
        slot_id: u64,
        verifier_x: u64,
        params: UssParams,
        evals: [u128; USS_NUM_POLYS],
        required_auth_tier_u8: u8,
    ) -> Result<Self, UssError> {
        if verifier_x == 0 || verifier_x > params.num_verifiers as u64 {
            return Err(UssError::InvalidVerifierPoint {
                verifier_x,
                max: params.num_verifiers,
            });
        }
        // L-04: USS verifier shares only support unset (0), ItUss (1), or HybridDual (3);
        // OtsHash (2) is rejected to prevent tier downgrades away from IT-USS.
        if required_auth_tier_u8 != 0 && required_auth_tier_u8 != 1 && required_auth_tier_u8 != 3 {
            return Err(UssError::InvalidEncoding(format!(
                "invalid required_auth_tier_u8 {required_auth_tier_u8} for USS share"
            )));
        }
        if evals.iter().any(|&v| v >= PRIME_P) {
            return Err(UssError::NonCanonicalFieldElement);
        }
        Ok(Self {
            slot_id,
            verifier_x,
            params,
            required_auth_tier_u8,
            evals,
        })
    }

    /// Return the required `AuthTier` discriminant if pinned on this share (`1..=3`, H-03).
    #[inline]
    pub fn required_auth_tier_u8(&self) -> Option<u8> {
        if self.required_auth_tier_u8 == 0 {
            None
        } else {
            Some(self.required_auth_tier_u8)
        }
    }

    /// Tag this share with an explicit required `AuthTier` discriminant (`1` = ItUss or `3` = HybridDual).
    /// Rejects `OtsHash (2)` and monotonic downgrades from `HybridDual (3)` (`L-04`).
    pub fn set_required_auth_tier_u8(&mut self, tier_u8: u8) -> Result<(), UssError> {
        if tier_u8 != 1 && tier_u8 != 3 {
            return Err(UssError::InvalidEncoding(format!(
                "invalid required_auth_tier_u8 {tier_u8} for USS share (must be 1 or 3)"
            )));
        }
        if self.required_auth_tier_u8 == 3 && tier_u8 != 3 {
            return Err(UssError::InvalidParams(
                "cannot downgrade pinned HybridDual USS verifier share".into(),
            ));
        }
        self.required_auth_tier_u8 = tier_u8;
        Ok(())
    }

    /// Borrow the private evaluation vector `[A_0(v_j), ..., A_L(v_j)]` (for testing/auditing).
    #[inline]
    pub fn evals(&self) -> &[u128; USS_NUM_POLYS] {
        &self.evals
    }

    /// Verify a `UssSignature` against `msg` in constant time (`ct_eq_u128`).
    ///
    /// Checks `sigma(v_j) == A_0(v_j) + sum_{l=1..L} m_l * A_l(v_j) (mod 2^127 - 1)`.
    pub fn verify(&self, msg: &UssMessageLimbs, sig: &UssSignature) -> Result<(), UssError> {
        if sig.slot_id != self.slot_id {
            return Err(UssError::SlotIdMismatch {
                expected: self.slot_id,
                got: sig.slot_id,
            });
        }
        if (sig.degree_k as usize) != self.params.collusion_threshold_k
            || sig.coeffs.len() != self.params.poly_len()
        {
            return Err(UssError::DegreeMismatch {
                expected_k: self.params.collusion_threshold_k,
                got_k: sig.degree_k as usize,
            });
        }
        if sig.coeffs.iter().any(|&c| c >= PRIME_P) {
            return Err(UssError::NonCanonicalFieldElement);
        }

        let lhs = eval_poly_horner(&sig.coeffs, self.verifier_x as u128);
        let mut rhs = self.evals[0];
        for (i, &m_l) in msg.0.iter().enumerate() {
            if m_l >= PRIME_P {
                return Err(UssError::NonCanonicalFieldElement);
            }
            rhs = add_mod(rhs, mul_mod(m_l, self.evals[i + 1]));
        }

        if ct_eq_u128(lhs, rhs) {
            Ok(())
        } else {
            Err(UssError::VerificationFailed)
        }
    }

    /// Serialize this verifier share into canonical big-endian bytes (preserving `required_auth_tier_u8`, H-03).
    pub fn to_bytes(&self) -> [u8; Self::BYTE_LEN] {
        let mut out = [0u8; Self::BYTE_LEN];
        out[0..8].copy_from_slice(&self.slot_id.to_be_bytes());
        out[8..16].copy_from_slice(&self.verifier_x.to_be_bytes());
        let packed_nv = ((self.required_auth_tier_u8 as u32) << 24) | (self.params.num_verifiers as u32);
        out[16..20].copy_from_slice(&packed_nv.to_be_bytes());
        out[20..24].copy_from_slice(&(self.params.collusion_threshold_k as u32).to_be_bytes());
        for (i, &v) in self.evals.iter().enumerate() {
            let off = 24 + i * 16;
            out[off..off + 16].copy_from_slice(&v.to_be_bytes());
        }
        out
    }

    /// Deserialize and validate a canonical `UssVerifierShare`.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, UssError> {
        if bytes.len() != Self::BYTE_LEN {
            return Err(UssError::InvalidEncoding(format!(
                "UssVerifierShare length {} != expected {}",
                bytes.len(),
                Self::BYTE_LEN
            )));
        }
        let slot_id = u64::from_be_bytes(bytes[0..8].try_into().unwrap());
        let verifier_x = u64::from_be_bytes(bytes[8..16].try_into().unwrap());
        let packed_nv = u32::from_be_bytes(bytes[16..20].try_into().unwrap());
        let required_auth_tier_u8 = (packed_nv >> 24) as u8;
        let num_verifiers = (packed_nv & 0x00FF_FFFF) as usize;
        let degree_k = u32::from_be_bytes(bytes[20..24].try_into().unwrap()) as usize;
        let params = UssParams::new(num_verifiers, degree_k)?;
        let mut evals = [0u128; USS_NUM_POLYS];
        for (i, dst) in evals.iter_mut().enumerate() {
            let off = 24 + i * 16;
            *dst = u128::from_be_bytes(bytes[off..off + 16].try_into().unwrap());
        }
        Self::from_raw_with_tier(slot_id, verifier_x, params, evals, required_auth_tier_u8)
    }
}

impl fmt::Debug for UssVerifierShare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UssVerifierShare")
            .field("slot_id", &self.slot_id)
            .field("verifier_x", &self.verifier_x)
            .field("params", &self.params)
            .field("evals", &"[REDACTED]")
            .finish()
    }
}

impl Drop for UssVerifierShare {
    fn drop(&mut self) {
        for v in &mut self.evals {
            zeroize_u128(v);
        }
    }
}

/// Public degree-`k` polynomial signature `sigma(X) = A_0(X) + sum(m_l * A_l(X))` over `F_(2^127 - 1)`.
///
/// Wire size is `10 + (k + 1) * 16` bytes (e.g., `74` bytes for `N=4, k=3`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UssSignature {
    pub slot_id: u64,
    pub degree_k: u16,
    /// Coefficients `[c_0, c_1, ..., c_k]` in `F_(2^127 - 1)`.
    pub coeffs: Vec<u128>,
}

impl UssSignature {
    /// Serialize into canonical big-endian bytes (`slot_id(8) || degree_k(2) || coeffs((k+1)*16)`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(10 + self.coeffs.len() * 16);
        out.extend_from_slice(&self.slot_id.to_be_bytes());
        out.extend_from_slice(&self.degree_k.to_be_bytes());
        for &c in &self.coeffs {
            out.extend_from_slice(&c.to_be_bytes());
        }
        out
    }

    /// Deserialize and validate canonical field bounds and coefficient count.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, UssError> {
        if bytes.len() < 10 {
            return Err(UssError::InvalidEncoding("UssSignature truncated header".into()));
        }
        let slot_id = u64::from_be_bytes(bytes[0..8].try_into().unwrap());
        let degree_k = u16::from_be_bytes(bytes[8..10].try_into().unwrap());
        let poly_len = (degree_k as usize) + 1;
        if poly_len > USS_MAX_VERIFIERS {
            return Err(UssError::InvalidEncoding(format!(
                "UssSignature degree_k={degree_k} exceeds max verifiers {USS_MAX_VERIFIERS}"
            )));
        }
        let expected_len = 10 + poly_len * 16;
        if bytes.len() != expected_len {
            return Err(UssError::InvalidEncoding(format!(
                "UssSignature length {} != expected {expected_len}",
                bytes.len()
            )));
        }
        let mut coeffs = Vec::with_capacity(poly_len);
        for i in 0..poly_len {
            let off = 10 + i * 16;
            let c = u128::from_be_bytes(bytes[off..off + 16].try_into().unwrap());
            if c >= PRIME_P {
                return Err(UssError::NonCanonicalFieldElement);
            }
            coeffs.push(c);
        }
        Ok(Self {
            slot_id,
            degree_k,
            coeffs,
        })
    }
}

/// One-time secret signing slot holding `L + 1 = 11` uniform degree-`k` polynomials over `F_(2^127 - 1)`.
///
/// Intentionally does **NOT** implement `Clone` or `Copy`: [`Self::sign_and_consume`] moves and
/// volatile-zeroizes all secret polynomial coefficients immediately after producing one signature.
pub struct UssSigningSlot {
    pub slot_id: u64,
    pub params: UssParams,
    /// Flat row-major `(USS_NUM_POLYS) x (k + 1)` polynomial coefficients in `[0, PRIME_P)`.
    coeffs: Vec<u128>,
}

impl UssSigningSlot {
    /// Generate a fresh one-time `UssSigningSlot` **100% offline** using hardware QRNG / OS entropy.
    pub fn generate(slot_id: u64, params: UssParams) -> Result<Self, UssError> {
        let total = USS_NUM_POLYS * params.poly_len();
        let coeffs = sample_best_field_elems(total);
        Ok(Self {
            slot_id,
            params,
            coeffs,
        })
    }

    /// Construct from validated raw row-major coefficients (`USS_NUM_POLYS * (k + 1)` scalars).
    pub fn from_raw(slot_id: u64, params: UssParams, coeffs: Vec<u128>) -> Result<Self, UssError> {
        let expected = USS_NUM_POLYS * params.poly_len();
        if coeffs.len() != expected {
            return Err(UssError::InvalidEncoding(format!(
                "UssSigningSlot coeff len {} != expected {expected}",
                coeffs.len()
            )));
        }
        if coeffs.iter().any(|&c| c >= PRIME_P) {
            return Err(UssError::NonCanonicalFieldElement);
        }
        Ok(Self {
            slot_id,
            params,
            coeffs,
        })
    }

    /// Derive a single verifier's independent private share `vk_j` at point `verifier_x = verifier_id + 1`.
    pub fn derive_verifier_share(&self, verifier_id: usize) -> Result<UssVerifierShare, UssError> {
        if verifier_id >= self.params.num_verifiers {
            return Err(UssError::InvalidVerifierPoint {
                verifier_x: (verifier_id as u64) + 1,
                max: self.params.num_verifiers,
            });
        }
        let verifier_x = (verifier_id as u64) + 1;
        let x = verifier_x as u128;
        let poly_len = self.params.poly_len();
        let mut evals = [0u128; USS_NUM_POLYS];
        for (l, dst) in evals.iter_mut().enumerate() {
            let start = l * poly_len;
            *dst = eval_poly_horner(&self.coeffs[start..start + poly_len], x);
        }
        UssVerifierShare::from_raw(self.slot_id, verifier_x, self.params, evals)
    }

    /// Derive all `N` independent verifier shares `[vk_1, ..., vk_N]` offline for split delivery.
    pub fn derive_all_verifier_shares(&self) -> Result<Vec<UssVerifierShare>, UssError> {
        let mut shares = Vec::with_capacity(self.params.num_verifiers);
        for vid in 0..self.params.num_verifiers {
            shares.push(self.derive_verifier_share(vid)?);
        }
        Ok(shares)
    }

    /// Consume this one-time signing slot to sign `msg`, immediately volatile-zeroizing all secret
    /// polynomial coefficients on drop.
    pub fn sign_and_consume(self, msg: &UssMessageLimbs) -> UssSignature {
        // L-10: Enforce canonical field elements strictly `< PRIME_P` on every message limb.
        assert!(
            msg.0.iter().all(|&m_l| m_l < PRIME_P),
            "L-10: non-canonical message limb >= PRIME_P"
        );
        let poly_len = self.params.poly_len();
        let mut sig_coeffs = crate::ct_hardening::ZeroizeU128Vec::zeroed(poly_len);

        // Start with A_0(X) (the uniform one-time pad polynomial).
        sig_coeffs.as_mut_slice().copy_from_slice(&self.coeffs[..poly_len]);

        // Add sum_{l=1..=10} m_l * A_l(X) mod PRIME_P.
        for (l, &m_l) in msg.0.iter().enumerate() {
            let base = (l + 1) * poly_len;
            for (dst, &a_coeff) in sig_coeffs
                .as_mut_slice()
                .iter_mut()
                .zip(&self.coeffs[base..base + poly_len])
            {
                *dst = add_mod(*dst, mul_mod(m_l, a_coeff));
            }
        }

        let sig = UssSignature {
            slot_id: self.slot_id,
            degree_k: self.params.collusion_threshold_k as u16,
            coeffs: sig_coeffs.into_inner(),
        };
        // `self` drops here and volatile-zeroizes every coefficient!
        drop(self);
        sig
    }

    fn raw_coeffs(&self) -> &[u128] {
        &self.coeffs
    }
}

impl fmt::Debug for UssSigningSlot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UssSigningSlot")
            .field("slot_id", &self.slot_id)
            .field("params", &self.params)
            .field("coeffs", &"[REDACTED]")
            .finish()
    }
}

impl Drop for UssSigningSlot {
    fn drop(&mut self) {
        for c in &mut self.coeffs {
            zeroize_u128(c);
        }
    }
}

/// Per-verifier single-use USS key registry holding ONLY this single verifier's independent shares.
///
/// Enforces strict one-time burning (`burned_slots`) and serializes cleanly for crash-safe
/// persistence inside `CrashSafeChainStore`.
pub struct UssVerifierKeyStore {
    verifier_x: u64,
    active_shares: BTreeMap<([u8; 32], u64), UssVerifierShare>,
    burned_slots: BTreeSet<([u8; 32], u64)>,
    /// Per-account pinned `AuthTier` discriminant (`1` = `ItUss`, `2` = `OtsHash`,
    /// `3` = `HybridDual`, H-03) persisted across restarts to block pre-first-spend downgrades.
    required_tiers: BTreeMap<[u8; 32], u8>,
}

impl UssVerifierKeyStore {
    /// Create a new single-verifier key store for evaluation coordinate `verifier_x >= 1`.
    pub fn new(verifier_x: u64) -> Result<Self, UssError> {
        if verifier_x == 0 || verifier_x > USS_MAX_VERIFIERS as u64 {
            return Err(UssError::InvalidVerifierPoint {
                verifier_x,
                max: USS_MAX_VERIFIERS,
            });
        }
        Ok(Self {
            verifier_x,
            active_shares: BTreeMap::new(),
            burned_slots: BTreeSet::new(),
            required_tiers: BTreeMap::new(),
        })
    }

    /// This verifier's evaluation point `v_h >= 1`.
    #[inline]
    pub fn verifier_x(&self) -> u64 {
        self.verifier_x
    }

    /// Return the pinned `AuthTier` discriminant for `account_id`, if any (H-03).
    #[inline]
    pub fn required_auth_tier_u8(&self, account_id: [u8; 32]) -> Option<u8> {
        self.required_tiers.get(&account_id).copied()
    }

    /// Pin a required `AuthTier` discriminant (`1` = ItUss or `3` = HybridDual) for `account_id`.
    /// Rejects `OtsHash (2)` on USS verifier shares and enforces monotonic `1 -> 3` upgrades only (`L-04`).
    pub fn set_required_auth_tier_u8(
        &mut self,
        account_id: [u8; 32],
        tier_u8: u8,
    ) -> Result<(), UssError> {
        if tier_u8 != 1 && tier_u8 != 3 {
            return Err(UssError::InvalidEncoding(format!(
                "invalid required_auth_tier_u8 {tier_u8} for UssVerifierKeyStore (must be 1 or 3)"
            )));
        }
        if let Some(&existing) = self.required_tiers.get(&account_id)
            && existing == 3
            && tier_u8 != 3
        {
            return Err(UssError::InvalidParams(
                "cannot downgrade pinned HybridDual account in UssVerifierKeyStore".into(),
            ));
        }
        self.required_tiers.insert(account_id, tier_u8);
        Ok(())
    }

    /// Total number of distinct enrolled accounts (active, burned, or tier-pinned).
    pub fn enrolled_account_count(&self) -> usize {
        let mut accts = BTreeSet::new();
        for &(acct, _) in self.active_shares.keys() {
            accts.insert(acct);
        }
        for &(acct, _) in &self.burned_slots {
            accts.insert(acct);
        }
        for &acct in self.required_tiers.keys() {
            accts.insert(acct);
        }
        accts.len()
    }

    /// Total number of active unburned USS shares across all accounts.
    #[inline]
    pub fn active_slot_count(&self) -> usize {
        self.active_shares.len()
    }

    /// Install a user-provisioned verifier share for `account_id`, rejecting wrong `verifier_x`,
    /// duplicates, tier downgrades, or previously burned slots.
    pub fn install_share(
        &mut self,
        account_id: [u8; 32],
        share: UssVerifierShare,
    ) -> Result<(), UssError> {
        if share.verifier_x != self.verifier_x {
            return Err(UssError::InvalidVerifierPoint {
                verifier_x: share.verifier_x,
                max: self.verifier_x as usize,
            });
        }
        let key = (account_id, share.slot_id);
        if self.burned_slots.contains(&key) {
            return Err(UssError::SlotAlreadyBurned(share.slot_id));
        }
        if self.active_shares.contains_key(&key) {
            return Err(UssError::DuplicateSlotId(share.slot_id));
        }
        if let Some(tier_u8) = share.required_auth_tier_u8() {
            self.set_required_auth_tier_u8(account_id, tier_u8)?;
        }
        self.active_shares.insert(key, share);
        Ok(())
    }

    /// Verify `sig` over `msg` for `account_id` in constant time, IMMEDIATELY removing (and
    /// volatile-zeroizing on drop) and marking `(account_id, sig.slot_id)` permanently burned.
    pub fn verify_and_burn(
        &mut self,
        account_id: [u8; 32],
        msg: &UssMessageLimbs,
        sig: &UssSignature,
    ) -> Result<(), UssError> {
        let key = (account_id, sig.slot_id);
        if self.burned_slots.contains(&key) {
            return Err(UssError::SlotAlreadyBurned(sig.slot_id));
        }
        let Some(share) = self.active_shares.get(&key) else {
            return Err(UssError::SlotNotFound(sig.slot_id));
        };
        share.verify(msg, sig)?;

        // Verified in constant time - permanently burn and zeroize share immediately!
        let consumed = self.active_shares.remove(&key);
        drop(consumed);
        self.burned_slots.insert(key);
        Ok(())
    }

    /// Returns `true` if `(account_id, slot_id)` has already been permanently burned.
    pub fn is_burned(&self, account_id: [u8; 32], slot_id: u64) -> bool {
        self.burned_slots.contains(&(account_id, slot_id))
    }

    /// Number of active unused shares stored for `account_id` (`M-12`: O(log N + k) BTree range).
    pub fn remaining_slots(&self, account_id: [u8; 32]) -> usize {
        self.active_shares
            .range((account_id, 0u64)..=(account_id, u64::MAX))
            .count()
    }

    /// Returns `true` if `account_id` has ANY enrolled (active or previously burned) USS share
    /// in this verifier store (used to forbid `HybridDual -> OtsHash` AuthTier downgrades, C-17).
    /// M-12: Uses O(log N) BTree range lookup instead of O(N) full-table scan.
    pub fn has_enrolled_account(&self, account_id: [u8; 32]) -> bool {
        self.active_shares
            .range((account_id, 0u64)..=(account_id, u64::MAX))
            .next()
            .is_some()
            || self
                .burned_slots
                .range((account_id, 0u64)..=(account_id, u64::MAX))
                .next()
                .is_some()
    }

    /// Serialize entire verifier store (active shares, burned set, and required AuthTiers) for
    /// crash-safe persistence (H-03).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(USS_STORE_MAGIC_V2);
        out.extend_from_slice(&self.verifier_x.to_be_bytes());
        out.extend_from_slice(&(self.active_shares.len() as u32).to_be_bytes());
        out.extend_from_slice(&(self.burned_slots.len() as u32).to_be_bytes());
        for (&(acct, _), share) in &self.active_shares {
            out.extend_from_slice(&acct);
            out.extend_from_slice(&share.to_bytes());
        }
        for &(acct, slot_id) in &self.burned_slots {
            out.extend_from_slice(&acct);
            out.extend_from_slice(&slot_id.to_be_bytes());
        }
        out.extend_from_slice(&(self.required_tiers.len() as u32).to_be_bytes());
        for (&acct, &tier_u8) in &self.required_tiers {
            out.extend_from_slice(&acct);
            out.push(tier_u8);
        }
        out
    }

    /// Restore verifier store from v2 bytes produced by [`Self::to_bytes`] (`VRNMUV02`), strictly
    /// rejecting legacy tier-strippable `VRNMUV01` blobs (L-06), duplicates, and active/burned
    /// overlap (H-03, L-05).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, UssError> {
        if bytes.len() < 24 || &bytes[0..8] != USS_STORE_MAGIC_V2 {
            return Err(UssError::InvalidEncoding(
                "L-06: invalid or unsupported legacy UssVerifierKeyStore header (VRNMUV02 required)"
                    .into(),
            ));
        }
        let verifier_x = u64::from_be_bytes(bytes[8..16].try_into().unwrap());
        let active_count = usize::try_from(u32::from_be_bytes(bytes[16..20].try_into().unwrap()))
            .map_err(|_| UssError::InvalidEncoding("active_count exceeds usize".into()))?;
        let burned_count = usize::try_from(u32::from_be_bytes(bytes[20..24].try_into().unwrap()))
            .map_err(|_| UssError::InvalidEncoding("burned_count exceeds usize".into()))?;

        let active_entry_len = 32 + UssVerifierShare::BYTE_LEN;
        let burned_entry_len = 32 + 8;
        let base_len = 24usize
            .checked_add(
                active_count
                    .checked_mul(active_entry_len)
                    .ok_or_else(|| UssError::InvalidEncoding("active_count overflow".into()))?,
            )
            .and_then(|v| {
                v.checked_add(
                    burned_count
                        .checked_mul(burned_entry_len)
                        .ok_or_else(|| UssError::InvalidEncoding("burned_count overflow".into()))
                        .ok()?,
                )
            })
            .ok_or_else(|| UssError::InvalidEncoding("store size overflow".into()))?;
        let v2_min_len = base_len
            .checked_add(4)
            .ok_or_else(|| UssError::InvalidEncoding("v2 header size overflow".into()))?;
        if bytes.len() < v2_min_len {
            return Err(UssError::InvalidEncoding(
                "truncated UssVerifierKeyStore v2 required_tiers header".into(),
            ));
        }

        let mut store = Self::new(verifier_x)?;
        let mut cursor = 24;
        for _ in 0..active_count {
            let mut acct = [0u8; 32];
            acct.copy_from_slice(&bytes[cursor..cursor + 32]);
            cursor += 32;
            let share = UssVerifierShare::from_bytes(&bytes[cursor..cursor + UssVerifierShare::BYTE_LEN])?;
            cursor += UssVerifierShare::BYTE_LEN;
            store.install_share(acct, share)?;
        }
        for _ in 0..burned_count {
            let mut acct = [0u8; 32];
            acct.copy_from_slice(&bytes[cursor..cursor + 32]);
            cursor += 32;
            let slot_id = u64::from_be_bytes(bytes[cursor..cursor + 8].try_into().unwrap());
            cursor += 8;
            // L-05: Reject active/burned overlap and duplicate burned entries on decode!
            if store.active_shares.contains_key(&(acct, slot_id)) {
                return Err(UssError::InvalidEncoding(format!(
                    "UssVerifierKeyStore slot {slot_id} present in both active_shares and burned_slots"
                )));
            }
            if !store.burned_slots.insert((acct, slot_id)) {
                return Err(UssError::InvalidEncoding(format!(
                    "duplicate burned slot {slot_id} in UssVerifierKeyStore"
                )));
            }
        }
        let tier_count = u32::from_be_bytes(bytes[cursor..cursor + 4].try_into().unwrap()) as usize;
        cursor += 4;
        let expected_len = cursor
            .checked_add(
                tier_count
                    .checked_mul(33)
                    .ok_or_else(|| UssError::InvalidEncoding("tier_count overflow".into()))?,
            )
            .ok_or_else(|| UssError::InvalidEncoding("store size overflow".into()))?;
        if bytes.len() != expected_len {
            return Err(UssError::InvalidEncoding(format!(
                "UssVerifierKeyStore v2 len {} != expected {expected_len}",
                bytes.len()
            )));
        }
        let mut seen_tier_accts = BTreeSet::new();
        for _ in 0..tier_count {
            let mut acct = [0u8; 32];
            acct.copy_from_slice(&bytes[cursor..cursor + 32]);
            let tier_u8 = bytes[cursor + 32];
            cursor += 33;
            if !seen_tier_accts.insert(acct) {
                return Err(UssError::InvalidEncoding(
                    "duplicate account in UssVerifierKeyStore required_tiers".into(),
                ));
            }
            store.set_required_auth_tier_u8(acct, tier_u8)?;
        }
        Ok(store)
    }
}

impl fmt::Debug for UssVerifierKeyStore {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UssVerifierKeyStore")
            .field("verifier_x", &self.verifier_x)
            .field("active_shares", &self.active_shares.len())
            .field("burned_slots", &self.burned_slots.len())
            .finish()
    }
}

/// Kernel-managed exclusive advisory lock guard (`File::try_lock` / `flock`), automatically
/// released by the OS on drop or `SIGKILL` (eliminating stale-lock deadlocks, M-06).
struct ExclusiveLockGuard {
    _file: File,
}

impl ExclusiveLockGuard {
    fn acquire(path: PathBuf) -> Result<Self, UssError> {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            create_owner_dir_all(parent)?;
        }
        let mut opts = OpenOptions::new();
        opts.read(true).write(true).create(true);
        #[cfg(unix)]
        {
            opts.mode(0o600);
            if UNIX_O_NOFOLLOW != 0 {
                opts.custom_flags(UNIX_O_NOFOLLOW);
            }
        }
        let file = opts.open(&path)?;
        // H-09: Verify regular file via fstat before locking or changing permissions.
        if !file.metadata()?.file_type().is_file() {
            return Err(UssError::CorruptStorage(format!(
                "H-09: USS lock path {} is not a regular file",
                path.display()
            )));
        }
        #[cfg(unix)]
        file.set_permissions(fs::Permissions::from_mode(0o600))?;
        file.try_lock().map_err(|_| {
            UssError::LockContention(format!(
                "lockfile {} already held by another process",
                path.display()
            ))
        })?;
        Ok(Self { _file: file })
    }
}

fn compute_uss_hwm_mac(wal_mac_key: &[u8; 32], body: &[u8; 56]) -> [u8; 32] {
    let mut h = crate::keccak::Sha3_256::new();
    h.update(b"VRNM_USS_HWM_V1");
    h.update(wal_mac_key);
    h.update(body);
    h.finalize()
}

fn encode_uss_hwm(
    wal_mac_key: &[u8; 32],
    wal_seq: u64,
    last_wal_mac: &[u8; 32],
    min_next_slot_id: u64,
) -> [u8; USS_HWM_LEN] {
    let mut body = [0u8; 56];
    body[0..8].copy_from_slice(USS_HWM_MAGIC);
    body[8..16].copy_from_slice(&wal_seq.to_be_bytes());
    body[16..48].copy_from_slice(last_wal_mac);
    body[48..56].copy_from_slice(&min_next_slot_id.to_be_bytes());
    let mac = compute_uss_hwm_mac(wal_mac_key, &body);
    let mut out = [0u8; USS_HWM_LEN];
    out[..56].copy_from_slice(&body);
    out[56..88].copy_from_slice(&mac);
    out
}

fn persist_uss_hwm_atomic(
    hwm_path: &Path,
    wal_mac_key: &[u8; 32],
    wal_seq: u64,
    last_wal_mac: &[u8; 32],
    min_next_slot_id: u64,
) -> io::Result<()> {
    let payload = encode_uss_hwm(wal_mac_key, wal_seq, last_wal_mac, min_next_slot_id);
    let mut nonce = [0u8; 8];
    crate::field::fill_os_random(&mut nonce);
    let rand_u64 = u64::from_le_bytes(nonce);
    let mut tmp_os = hwm_path.as_os_str().to_os_string();
    tmp_os.push(format!(".tmp.{}.{rand_u64:016x}", std::process::id()));
    let tmp_path = PathBuf::from(tmp_os);
    let mut tmp_file = open_owner_file_create_new(&tmp_path)?;
    let write_res = (|| -> io::Result<()> {
        tmp_file.write_all(&payload)?;
        tmp_file.sync_all()?;
        Ok(())
    })();
    drop(tmp_file);
    if let Err(e) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(e);
    }
    if let Err(e) = fs::rename(&tmp_path, hwm_path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(e);
    }
    sync_parent_dir(hwm_path)?;
    Ok(())
}

/// Read and authenticate `<path>.hwm` (`O_NOFOLLOW` + regular-file + exact size + MAC, `H-09`, `M-16`, `M-17`).
/// Returns `Ok(None)` strictly if the file does not exist (`NotFound`).
fn read_and_verify_uss_hwm(
    hwm_path: &Path,
    wal_mac_key: &[u8; 32],
) -> Result<Option<(u64, [u8; 32], u64)>, UssError> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    if UNIX_O_NOFOLLOW != 0 {
        opts.custom_flags(UNIX_O_NOFOLLOW);
    }
    let mut f = match opts.open(hwm_path) {
        Ok(file) => file,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e.into()),
    };
    let meta = f.metadata()?;
    if !meta.file_type().is_file() {
        return Err(UssError::CorruptStorage(format!(
            "H-09: USS HWM path {} is not a regular file",
            hwm_path.display()
        )));
    }
    if meta.len() != USS_HWM_LEN as u64 {
        return Err(UssError::CorruptStorage(format!(
            "M-16: USS HWM {} has invalid length {} (expected {USS_HWM_LEN})",
            hwm_path.display(),
            meta.len()
        )));
    }
    let mut buf = [0u8; USS_HWM_LEN];
    f.read_exact(&mut buf)?;
    if &buf[0..8] != USS_HWM_MAGIC {
        return Err(UssError::CorruptStorage("M-16: invalid USS HWM magic".into()));
    }
    let body: [u8; 56] = buf[..56].try_into().unwrap();
    let stored_mac: [u8; 32] = buf[56..88].try_into().unwrap();
    let expected_mac = compute_uss_hwm_mac(wal_mac_key, &body);
    if !crate::keccak::ct_eq_32(&expected_mac, &stored_mac) {
        return Err(UssError::CorruptStorage(
            "M-16: USS HWM MAC verification failed (tampered anchor)".into(),
        ));
    }
    let wal_seq = u64::from_be_bytes(buf[8..16].try_into().unwrap());
    let mut last_wal_mac = [0u8; 32];
    last_wal_mac.copy_from_slice(&buf[16..48]);
    let min_next_slot_id = u64::from_be_bytes(buf[48..56].try_into().unwrap());
    Ok(Some((wal_seq, last_wal_mac, min_next_slot_id)))
}

fn xor_uss_stream(domain: &[u8], enc_key: &[u8; 32], salt: &[u8; 32], tweak: &[u8], buf: &mut [u8]) {
    let mut seed = crate::ct_hardening::ZeroizeBytes::with_capacity(domain.len() + 64 + tweak.len());
    seed.extend_from_slice(domain);
    seed.extend_from_slice(enc_key);
    seed.extend_from_slice(salt);
    seed.extend_from_slice(tweak);
    let mut mask = crate::ct_hardening::ZeroizeBytes::zeroed(buf.len());
    crate::keccak::shake256(seed.as_slice(), mask.as_mut_slice());
    for (b, &m) in buf.iter_mut().zip(mask.as_slice().iter()) {
        *b ^= m;
    }
}

fn compute_uss_wal_record_mac(
    wal_mac_key: &[u8; 32],
    prev_mac: &[u8; 32],
    rec_body: &[u8; USS_WAL_RECORD_BODY_LEN],
) -> [u8; 32] {
    let mut h = crate::keccak::Sha3_256::new();
    h.update(b"VRNM_USS_WAL_V3");
    h.update(wal_mac_key);
    h.update(prev_mac);
    h.update(rec_body);
    h.finalize()
}

fn compute_uss_slot_mac(wal_mac_key: &[u8; 32], rec_prefix: &[u8]) -> [u8; 32] {
    let mut h = crate::keccak::Sha3_256::new();
    h.update(b"VRNM_USS_REC_V2");
    h.update(wal_mac_key);
    h.update(rec_prefix);
    h.finalize()
}

/// Crash-safe, burn-before-sign WAL keystore for Pure-IT `UssSigningSlot`s (`0600` files,
/// kernel-managed exclusive lock, optional passphrase encryption at rest, MACed WAL `fsync` +
/// in-place disk zeroization BEFORE releasing any slot).
pub struct UssWalBook {
    data_path: PathBuf,
    wal_path: PathBuf,
    hwm_path: PathBuf,
    _lock: ExclusiveLockGuard,
    data_file: File,
    wal_file: File,
    params: UssParams,
    encrypted: bool,
    salt: [u8; 32],
    enc_key: [u8; 32],
    wal_mac_key: [u8; 32],
    slots: BTreeMap<u64, UssSigningSlot>,
    slot_offsets: BTreeMap<u64, u64>,
    burned: BTreeSet<u64>,
    total_records: u64,
    next_slot_id: u64,
    wal_seq: u64,
    last_wal_mac: [u8; 32],
}

impl Drop for UssWalBook {
    fn drop(&mut self) {
        zeroize_slice(&mut self.enc_key);
        zeroize_slice(&mut self.wal_mac_key);
        zeroize_slice(&mut self.salt);
    }
}

impl UssWalBook {
    /// Companion WAL path (`<path>.wal`).
    pub fn wal_path_for(path: &Path) -> PathBuf {
        let mut os = path.as_os_str().to_os_string();
        os.push(".wal");
        PathBuf::from(os)
    }

    /// Companion MAC-authenticated high-water mark path (`<path>.hwm`, `M-16`, `M-17`).
    pub fn hwm_path_for(path: &Path) -> PathBuf {
        let mut os = path.as_os_str().to_os_string();
        os.push(".hwm");
        PathBuf::from(os)
    }

    /// Companion exclusive lockfile path (`<path>.lock`).
    pub fn lock_path_for(path: &Path) -> PathBuf {
        let mut os = path.as_os_str().to_os_string();
        os.push(".lock");
        PathBuf::from(os)
    }

    #[inline]
    fn record_bytes_for(params: UssParams) -> usize {
        // slot_id(8) + state(1) + USS_NUM_POLYS * (k + 1) * 16 + record_mac(32)
        9 + USS_NUM_POLYS * params.poly_len() * 16 + 32
    }

    /// Create a fresh crash-safe `UssWalBook` with `num_slots` offline-generated one-time slots
    /// (unencrypted; use [`Self::create_offline_encrypted`] when a passphrase is present).
    pub fn create_offline(
        path: impl AsRef<Path>,
        params: UssParams,
        num_slots: usize,
    ) -> Result<(Self, Vec<Vec<UssVerifierShare>>), UssError> {
        Self::create_offline_encrypted(path, params, num_slots, None, 0)
    }

    /// Create a fresh crash-safe `UssWalBook`, encrypting all polynomial slots and the WAL MAC key
    /// at rest under the shared memory-hard passphrase KDF when `passphrase.is_some()` (C-17).
    /// Fails closed if `path` or `<path>.wal` already exists (M-03).
    pub fn create_offline_encrypted(
        path: impl AsRef<Path>,
        params: UssParams,
        num_slots: usize,
        passphrase: Option<&[u8]>,
        kdf_rounds: u32,
    ) -> Result<(Self, Vec<Vec<UssVerifierShare>>), UssError> {
        #[cfg(feature = "mainnet")]
        if passphrase.is_none() {
            return Err(UssError::InvalidEncoding(
                "H-10: plaintext unencrypted UssWalBook creation is forbidden in mainnet builds; supply a non-empty passphrase"
                    .into(),
            ));
        }
        if kdf_rounds > crate::ots_wal::MAX_KDF_ROUNDS {
            return Err(UssError::InvalidParams(format!(
                "kdf_rounds {kdf_rounds} exceeds MAX_KDF_ROUNDS"
            )));
        }
        let data_path = path.as_ref().to_path_buf();
        let wal_path = Self::wal_path_for(&data_path);
        let hwm_path = Self::hwm_path_for(&data_path);
        let lock_path = Self::lock_path_for(&data_path);
        if let Some(parent) = data_path.parent()
            && !parent.as_os_str().is_empty()
        {
            create_owner_dir_all(parent)?;
        }
        let lock = ExclusiveLockGuard::acquire(lock_path)?;

        // M-03: Never silently overwrite an existing USS slot book, WAL, or HWM anchor!
        if data_path.exists() || wal_path.exists() || hwm_path.exists() {
            return Err(UssError::CorruptStorage(format!(
                "USS slot book, WAL, or HWM already exists at {} (refusing to overwrite)",
                data_path.display()
            )));
        }

        let mut salt = [0u8; 32];
        let mut raw_wmk = [0u8; 32];
        let mut ent = discover_best_entropy_source();
        if ent.fill_random(&mut salt).is_err() {
            crate::field::fill_os_random(&mut salt);
        }
        if ent.fill_random(&mut raw_wmk).is_err() {
            crate::field::fill_os_random(&mut raw_wmk);
        }
        let wal_mac_key_guard = crate::ct_hardening::ZeroizeBuf::new(raw_wmk);
        zeroize_slice(&mut raw_wmk);

        if let Some(pw) = passphrase
            && pw.is_empty()
        {
            return Err(UssError::InvalidEncoding(
                "USS keystore passphrase must not be empty".into(),
            ));
        }
        let encrypted = passphrase.is_some();
        if encrypted && kdf_rounds < crate::ots_wal::MIN_KDF_ROUNDS {
            return Err(UssError::InvalidEncoding(format!(
                "USS keystore kdf_rounds {kdf_rounds} below MIN_KDF_ROUNDS ({})",
                crate::ots_wal::MIN_KDF_ROUNDS
            )));
        }
        let flags = if encrypted { USS_FLAG_ENCRYPTED } else { 0 };
        let rounds = if encrypted { kdf_rounds } else { 0 };
        let (raw_enc, raw_hdr_mac) =
            crate::ots_wal::derive_keystore_keys(passphrase, &salt, rounds);
        let enc_key_guard = crate::ct_hardening::ZeroizeBuf::new(raw_enc);
        let hdr_mac_key_guard = crate::ct_hardening::ZeroizeBuf::new(raw_hdr_mac);

        let mut wal_mac_key_box = *wal_mac_key_guard.as_bytes();
        if encrypted {
            xor_uss_stream(
                b"VRNM_USS_WMK_V2",
                enc_key_guard.as_bytes(),
                &salt,
                &[],
                &mut wal_mac_key_box,
            );
        }

        let mut data_file = open_owner_file_create_new(&data_path)?;
        let mut wal_file = open_owner_file_create_new(&wal_path)?;

        let mut hdr = [0u8; USS_DATA_HEADER_LEN as usize];
        hdr[0..8].copy_from_slice(USS_DATA_MAGIC);
        hdr[8..12].copy_from_slice(&USS_DATA_VERSION.to_be_bytes());
        hdr[12..16].copy_from_slice(&(params.num_verifiers as u32).to_be_bytes());
        hdr[16..20].copy_from_slice(&(params.collusion_threshold_k as u32).to_be_bytes());
        hdr[20..24].copy_from_slice(&flags.to_be_bytes());
        hdr[24..28].copy_from_slice(&rounds.to_be_bytes());
        hdr[28..60].copy_from_slice(&salt);
        hdr[60..92].copy_from_slice(&wal_mac_key_box);
        let hdr_mac = {
            let mut h = crate::keccak::Sha3_256::new();
            h.update(b"VRNM_USS_HDR_V2");
            h.update(hdr_mac_key_guard.as_bytes());
            h.update(&hdr[..92]);
            h.finalize()
        };
        drop(hdr_mac_key_guard);
        hdr[92..124].copy_from_slice(&hdr_mac);

        data_file.write_all(&hdr)?;
        data_file.sync_all()?;

        wal_file.write_all(USS_WAL_MAGIC)?;
        wal_file.sync_all()?;
        sync_parent_dir(&data_path)?;

        let enc_key = *enc_key_guard.as_bytes();
        let wal_mac_key = *wal_mac_key_guard.as_bytes();
        drop(enc_key_guard);
        drop(wal_mac_key_guard);

        let mut book = Self {
            data_path,
            wal_path,
            hwm_path,
            _lock: lock,
            data_file,
            wal_file,
            params,
            encrypted,
            salt,
            enc_key,
            wal_mac_key,
            slots: BTreeMap::new(),
            slot_offsets: BTreeMap::new(),
            burned: BTreeSet::new(),
            total_records: 0,
            next_slot_id: 0,
            wal_seq: 0,
            last_wal_mac: [0u8; 32],
        };

        let mut per_verifier: Vec<Vec<UssVerifierShare>> = (0..params.num_verifiers)
            .map(|_| Vec::with_capacity(num_slots))
            .collect();
        let mut initial_slots = Vec::with_capacity(num_slots);
        for i in 0..num_slots {
            let slot = UssSigningSlot::generate(i as u64, params)?;
            for (v, bucket) in per_verifier.iter_mut().enumerate() {
                bucket.push(slot.derive_verifier_share(v)?);
            }
            initial_slots.push(slot);
        }
        book.append_slots(initial_slots)?;
        // M-16 / M-17: Persist initial MAC-authenticated HWM anchor unconditionally (even when num_slots == 0).
        persist_uss_hwm_atomic(
            &book.hwm_path,
            &book.wal_mac_key,
            book.wal_seq,
            &book.last_wal_mac,
            book.next_slot_id,
        )?;
        Ok((book, per_verifier))
    }

    /// Open and crash-recover an unencrypted `UssWalBook` from disk.
    pub fn open(path: impl AsRef<Path>) -> Result<Self, UssError> {
        Self::open_encrypted(path, None)
    }

    /// Open and crash-recover an existing `UssWalBook` (encrypted or unencrypted), authenticating
    /// the header MAC, every slot MAC, and every full-length WAL record MAC (failing closed on
    /// ANY corrupted full-length WAL record, C-18).
    pub fn open_encrypted(
        path: impl AsRef<Path>,
        passphrase: Option<&[u8]>,
    ) -> Result<Self, UssError> {
        #[cfg(feature = "mainnet")]
        if passphrase.is_none() {
            return Err(UssError::InvalidEncoding(
                "H-10: plaintext unencrypted UssWalBook open is forbidden in mainnet builds; supply a non-empty passphrase"
                    .into(),
            ));
        }
        let data_path = path.as_ref().to_path_buf();
        let wal_path = Self::wal_path_for(&data_path);
        let hwm_path = Self::hwm_path_for(&data_path);
        let lock = ExclusiveLockGuard::acquire(Self::lock_path_for(&data_path))?;

        let mut data_file = open_owner_file(&data_path, false)?;
        let data_len = data_file.metadata()?.len();
        if data_len < USS_DATA_HEADER_LEN {
            return Err(UssError::CorruptStorage("USS data file shorter than header".into()));
        }

        let mut hdr = [0u8; USS_DATA_HEADER_LEN as usize];
        data_file.seek(SeekFrom::Start(0))?;
        data_file.read_exact(&mut hdr)?;
        if &hdr[0..8] != USS_DATA_MAGIC {
            return Err(UssError::CorruptStorage("invalid USS data magic".into()));
        }
        let ver = u32::from_be_bytes(hdr[8..12].try_into().unwrap());
        if ver != USS_DATA_VERSION {
            return Err(UssError::CorruptStorage(format!("unsupported USS version {ver}")));
        }
        let num_verifiers = u32::from_be_bytes(hdr[12..16].try_into().unwrap()) as usize;
        let degree_k = u32::from_be_bytes(hdr[16..20].try_into().unwrap()) as usize;
        let flags = u32::from_be_bytes(hdr[20..24].try_into().unwrap());
        let rounds = u32::from_be_bytes(hdr[24..28].try_into().unwrap());
        if rounds > crate::ots_wal::MAX_KDF_ROUNDS {
            return Err(UssError::CorruptStorage(format!(
                "USS keystore kdf_rounds {rounds} exceeds MAX_KDF_ROUNDS"
            )));
        }
        let encrypted = (flags & USS_FLAG_ENCRYPTED) != 0;
        #[cfg(feature = "mainnet")]
        if !encrypted {
            return Err(UssError::CorruptStorage(
                "H-10: unencrypted UssWalBook header is forbidden in mainnet builds".into(),
            ));
        }
        if encrypted && rounds < crate::ots_wal::MIN_KDF_ROUNDS {
            return Err(UssError::CorruptStorage(format!(
                "USS keystore kdf_rounds {rounds} below MIN_KDF_ROUNDS ({})",
                crate::ots_wal::MIN_KDF_ROUNDS
            )));
        }
        if encrypted && passphrase.is_none() {
            return Err(UssError::CorruptStorage(
                "USS slot keystore is passphrase-encrypted".into(),
            ));
        }
        if !encrypted && passphrase.is_some() {
            return Err(UssError::CorruptStorage(
                "passphrase supplied for unencrypted USS slot keystore".into(),
            ));
        }
        let params = UssParams::new(num_verifiers, degree_k)?;

        let mut salt = [0u8; 32];
        let mut raw_wmk = [0u8; 32];
        let mut stored_hdr_mac = [0u8; 32];
        salt.copy_from_slice(&hdr[28..60]);
        raw_wmk.copy_from_slice(&hdr[60..92]);
        stored_hdr_mac.copy_from_slice(&hdr[92..124]);
        let mut wal_mac_key_guard = crate::ct_hardening::ZeroizeBuf::new(raw_wmk);
        zeroize_slice(&mut raw_wmk);

        let (raw_enc, raw_hdr_mac) =
            crate::ots_wal::derive_keystore_keys(passphrase, &salt, rounds);
        let enc_key_guard = crate::ct_hardening::ZeroizeBuf::new(raw_enc);
        let hdr_mac_key_guard = crate::ct_hardening::ZeroizeBuf::new(raw_hdr_mac);
        let expected_hdr_mac = {
            let mut h = crate::keccak::Sha3_256::new();
            h.update(b"VRNM_USS_HDR_V2");
            h.update(hdr_mac_key_guard.as_bytes());
            h.update(&hdr[..92]);
            h.finalize()
        };
        drop(hdr_mac_key_guard);
        if !crate::keccak::ct_eq_32(&expected_hdr_mac, &stored_hdr_mac) {
            return Err(UssError::CorruptStorage(
                "USS keystore header MAC failed (wrong passphrase or corrupted file)".into(),
            ));
        }
        if encrypted {
            xor_uss_stream(
                b"VRNM_USS_WMK_V2",
                enc_key_guard.as_bytes(),
                &salt,
                &[],
                wal_mac_key_guard.as_mut_bytes(),
            );
        }

        let rec_bytes = Self::record_bytes_for(params);
        let body_len = data_len - USS_DATA_HEADER_LEN;
        let total_records = body_len / rec_bytes as u64;
        let valid_len = USS_DATA_HEADER_LEN + total_records * rec_bytes as u64;

        let mut needs_sync = false;
        if valid_len != data_len {
            let tail_len = (data_len - valid_len) as usize;
            let zeros = vec![0u8; tail_len];
            data_file.seek(SeekFrom::Start(valid_len))?;
            data_file.write_all(&zeros)?;
            data_file.sync_all()?;
            data_file.set_len(valid_len)?;
            needs_sync = true;
        }

        // H-04 / H-09: Open companion WAL directly without TOCTOU `exists()` check, then
        // authenticate and replay WAL STRICTLY BEFORE scanning `data_file` slot MACs.
        let mut wal_file = match open_owner_file(&wal_path, false) {
            Ok(f) => f,
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                if total_records > 0 {
                    return Err(UssError::CorruptStorage(
                        "companion USS WAL file missing for non-empty keystore (refusing to risk reuse)"
                            .into(),
                    ));
                }
                let mut f = open_owner_file_create_new(&wal_path)?;
                f.write_all(USS_WAL_MAGIC)?;
                f.sync_all()?;
                sync_parent_dir(&wal_path)?;
                f
            }
            Err(e) => return Err(e.into()),
        };

        // M-16 / M-17 / L-06: Authenticate companion MAC-anchored `.hwm` unconditionally (even when
        // `total_records == 0`) so deleting `.hwm` on an empty fast-forwarded book cannot reset
        // `min_next_slot_id` to `0`!
        let hwm_state = read_and_verify_uss_hwm(&hwm_path, wal_mac_key_guard.as_bytes())?;
        if hwm_state.is_none() {
            return Err(UssError::CorruptStorage(
                "L-06 / M-16: companion USS HWM anchor missing (refusing rollback risk)".into(),
            ));
        }

        let wal_len = wal_file.metadata()?.len();
        let mut wal_burned = BTreeSet::new();
        if wal_len < USS_WAL_HEADER_LEN {
            return Err(UssError::CorruptStorage("USS WAL shorter than header".into()));
        }
        let mut wal_hdr = [0u8; USS_WAL_HEADER_LEN as usize];
        wal_file.seek(SeekFrom::Start(0))?;
        wal_file.read_exact(&mut wal_hdr)?;
        if &wal_hdr != USS_WAL_MAGIC {
            return Err(UssError::CorruptStorage("invalid USS WAL magic".into()));
        }

        let wal_body = wal_len - USS_WAL_HEADER_LEN;
        let num_wal_recs = wal_body / USS_WAL_RECORD_LEN as u64;
        if let Some((hwm_seq, _, _)) = hwm_state
            && num_wal_recs < hwm_seq
        {
            return Err(UssError::CorruptStorage(format!(
                "M-16: USS WAL truncated/rolled back (records={num_wal_recs} < hwm_seq={hwm_seq})"
            )));
        }
        let mut valid_wal_end = USS_WAL_HEADER_LEN;
        let mut wal_rec = [0u8; USS_WAL_RECORD_LEN];
        let mut prev_wal_mac = [0u8; 32];
        let mut mac_at_hwm_seq: Option<[u8; 32]> = match hwm_state {
            Some((0, _, _)) => Some([0u8; 32]),
            _ => None,
        };

        for i in 0..num_wal_recs {
            wal_file.read_exact(&mut wal_rec)?;
            let op = wal_rec[0];
            let seq = u64::from_be_bytes(wal_rec[1..9].try_into().unwrap());
            let sid = u64::from_be_bytes(wal_rec[9..17].try_into().unwrap());
            let sid_inv = u64::from_be_bytes(wal_rec[17..25].try_into().unwrap());
            let body: [u8; USS_WAL_RECORD_BODY_LEN] =
                wal_rec[..USS_WAL_RECORD_BODY_LEN].try_into().unwrap();
            let stored_mac: [u8; 32] =
                wal_rec[USS_WAL_RECORD_BODY_LEN..USS_WAL_RECORD_LEN].try_into().unwrap();
            let expected_mac =
                compute_uss_wal_record_mac(wal_mac_key_guard.as_bytes(), &prev_wal_mac, &body);
            if op == USS_WAL_OP_BURN
                && seq == i
                && sid_inv == !sid
                && crate::keccak::ct_eq_32(&expected_mac, &stored_mac)
            {
                if !wal_burned.insert(sid) {
                    return Err(UssError::CorruptStorage(format!(
                        "duplicate burned slot_id {sid} in USS WAL at seq {i}"
                    )));
                }
                prev_wal_mac = stored_mac;
                if let Some((hwm_seq, _, _)) = hwm_state
                    && i + 1 == hwm_seq
                {
                    mac_at_hwm_seq = Some(stored_mac);
                }
                valid_wal_end = USS_WAL_HEADER_LEN + (i + 1) * USS_WAL_RECORD_LEN as u64;
            } else {
                // C-18 / M-03: NEVER silently truncate a corrupted or out-of-sequence WAL record!
                return Err(UssError::CorruptStorage(format!(
                    "corrupt or unchained USS WAL record at index {i} (refusing to roll back burned slots)"
                )));
            }
        }

        if let Some((_, hwm_mac, _)) = hwm_state {
            match mac_at_hwm_seq {
                Some(observed) if crate::keccak::ct_eq_32(&observed, &hwm_mac) => {}
                _ => {
                    return Err(UssError::CorruptStorage(
                        "M-16: USS WAL MAC chain diverges from authenticated HWM anchor".into(),
                    ));
                }
            }
        }

        // Truncate ONLY strictly partial trailing bytes (`wal_body % USS_WAL_RECORD_LEN != 0`).
        if valid_wal_end != wal_len {
            wal_file.set_len(valid_wal_end)?;
            wal_file.sync_all()?;
        }

        let mut slots = BTreeMap::new();
        let mut slot_offsets = BTreeMap::new();
        let mut burned = BTreeSet::new();
        let mut next_slot_id: u64 = 0;
        let mut wipe_indices: Vec<u64> = Vec::new();
        let mut rec_buf = crate::ct_hardening::ZeroizeBytes::zeroed(rec_bytes);

        data_file.seek(SeekFrom::Start(USS_DATA_HEADER_LEN))?;
        for rec_idx in 0..total_records {
            data_file.read_exact(rec_buf.as_mut_slice())?;
            let buf_ref = rec_buf.as_slice();
            let slot_id = u64::from_be_bytes(buf_ref[0..8].try_into().unwrap());
            let state = buf_ref[8];
            let next = slot_id.saturating_add(1);
            if next > next_slot_id {
                next_slot_id = next;
            }

            // H-04: If `slot_id` is already authenticated as burned in `wal_file`, skip slot
            // state/MAC checks (which could fail due to a torn multi-sector zero-wipe crash)
            // and finish zero-wiping the record on disk.
            if wal_burned.contains(&slot_id) {
                if burned.contains(&slot_id) || slots.contains_key(&slot_id) {
                    return Err(UssError::CorruptStorage(format!("duplicate slot_id {slot_id}")));
                }
                burned.insert(slot_id);
                if buf_ref[8..].iter().any(|&b| b != 0) {
                    wipe_indices.push(rec_idx);
                }
                continue;
            }

            match state {
                USS_SLOT_BURNED => {
                    if burned.contains(&slot_id) || slots.contains_key(&slot_id) {
                        return Err(UssError::CorruptStorage(format!("duplicate slot_id {slot_id}")));
                    }
                    burned.insert(slot_id);
                    if buf_ref[9..].iter().any(|&b| b != 0) {
                        wipe_indices.push(rec_idx);
                    }
                }
                USS_SLOT_ACTIVE => {
                    if burned.contains(&slot_id) || slots.contains_key(&slot_id) {
                        return Err(UssError::CorruptStorage(format!("duplicate slot_id {slot_id}")));
                    }
                    let mac_off = rec_bytes - 32;
                    let expected_mac =
                        compute_uss_slot_mac(wal_mac_key_guard.as_bytes(), &buf_ref[..mac_off]);
                    let mut stored_mac = [0u8; 32];
                    stored_mac.copy_from_slice(&buf_ref[mac_off..]);
                    if !crate::keccak::ct_eq_32(&expected_mac, &stored_mac) {
                        return Err(UssError::CorruptStorage(format!(
                            "USS slot {slot_id} record MAC verification failed"
                        )));
                    }
                    let poly_len_bytes = mac_off - 9;
                    let mut poly_bytes = crate::ct_hardening::ZeroizeBytes::zeroed(poly_len_bytes);
                    poly_bytes.as_mut_slice().copy_from_slice(&buf_ref[9..mac_off]);
                    if encrypted {
                        xor_uss_stream(
                            b"VRNM_USS_SLOT_V2",
                            enc_key_guard.as_bytes(),
                            &salt,
                            &slot_id.to_be_bytes(),
                            poly_bytes.as_mut_slice(),
                        );
                    }
                    let coeff_count = USS_NUM_POLYS * params.poly_len();
                    let mut coeffs = crate::ct_hardening::ZeroizeU128Vec::with_capacity(coeff_count);
                    for i in 0..coeff_count {
                        let off = i * 16;
                        coeffs.push(u128::from_be_bytes(
                            poly_bytes.as_slice()[off..off + 16].try_into().unwrap(),
                        ));
                    }
                    let slot = UssSigningSlot::from_raw(slot_id, params, coeffs.into_inner())?;
                    slots.insert(slot_id, slot);
                    slot_offsets.insert(slot_id, rec_idx);
                }
                other => {
                    return Err(UssError::CorruptStorage(format!(
                        "invalid USS slot state 0x{other:02x}"
                    )));
                }
            }
        }
        drop(rec_buf);

        for sid in wal_burned {
            burned.insert(sid);
            if sid.saturating_add(1) > next_slot_id {
                next_slot_id = sid.saturating_add(1);
            }
            if let Some(slot) = slots.remove(&sid) {
                drop(slot);
            }
            if let Some(rec_idx) = slot_offsets.remove(&sid) {
                wipe_indices.push(rec_idx);
            }
        }

        if !wipe_indices.is_empty() {
            let zeros = vec![0u8; rec_bytes - 8];
            for rec_idx in wipe_indices {
                let off = USS_DATA_HEADER_LEN + rec_idx * rec_bytes as u64 + 8;
                data_file.seek(SeekFrom::Start(off))?;
                data_file.write_all(&zeros)?;
            }
            needs_sync = true;
        }
        if needs_sync {
            data_file.sync_all()?;
        }

        let enc_key = *enc_key_guard.as_bytes();
        let wal_mac_key = *wal_mac_key_guard.as_bytes();
        drop(enc_key_guard);
        drop(wal_mac_key_guard);

        // M-17: Restore durable `next_slot_id` floor from authenticated HWM anchor.
        let mut hwm_needs_refresh = hwm_state.is_none();
        if let Some((hwm_seq, _, hwm_min_next)) = hwm_state {
            if hwm_min_next > next_slot_id {
                next_slot_id = hwm_min_next;
            }
            if num_wal_recs > hwm_seq || next_slot_id > hwm_min_next {
                hwm_needs_refresh = true;
            }
        }
        if hwm_needs_refresh {
            persist_uss_hwm_atomic(
                &hwm_path,
                &wal_mac_key,
                num_wal_recs,
                &prev_wal_mac,
                next_slot_id,
            )?;
        }

        Ok(Self {
            data_path,
            wal_path,
            hwm_path,
            _lock: lock,
            data_file,
            wal_file,
            params,
            encrypted,
            salt,
            enc_key,
            wal_mac_key,
            slots,
            slot_offsets,
            burned,
            total_records,
            next_slot_id,
            wal_seq: num_wal_recs,
            last_wal_mac: prev_wal_mac,
        })
    }

    /// Configured USS parameters.
    #[inline]
    pub fn params(&self) -> UssParams {
        self.params
    }

    /// Path to the binary data file.
    #[inline]
    pub fn data_path(&self) -> &Path {
        &self.data_path
    }

    /// Path to the companion WAL file.
    #[inline]
    pub fn wal_path(&self) -> &Path {
        &self.wal_path
    }

    /// Remaining unused one-time signing slots.
    #[inline]
    pub fn remaining(&self) -> usize {
        self.slots.len()
    }

    /// Returns `true` if `slot_id` has been permanently burned.
    #[inline]
    pub fn is_burned(&self, slot_id: u64) -> bool {
        self.burned.contains(&slot_id)
    }

    /// Next monotonic `slot_id` to allocate when appending new slots.
    #[inline]
    pub fn next_slot_id(&self) -> u64 {
        self.next_slot_id
    }

    /// Lowest unused `slot_id` currently available for signing.
    #[inline]
    pub fn peek_next_slot_id(&self) -> Option<u64> {
        self.slots.keys().next().copied()
    }

    /// Backup-restore guard (H-13): durably burn and zero-wipe every active slot with
    /// `slot_id < min_unused_slot` so restoring an older hybrid cold-wallet backup can NEVER
    /// reuse an already-spent Pure-IT USS polynomial slot.
    ///
    /// Bounded strictly by the existing active slots in the book. Returns the number of slots
    /// skipped and permanently wiped.
    pub fn fast_forward_to(&mut self, min_unused_slot: u64) -> Result<usize, UssError> {
        let to_burn: Vec<u64> = self
            .slots
            .keys()
            .take_while(|&&sid| sid < min_unused_slot)
            .copied()
            .collect();
        let skipped = to_burn.len();
        for sid in to_burn {
            let slot = self.pop_and_burn_slot(sid)?;
            drop(slot);
        }
        if self.next_slot_id < min_unused_slot {
            self.next_slot_id = min_unused_slot;
            // M-17: Durably persist the advanced next_slot_id floor in `.hwm` so reopening
            // before replenishment can never allocate colliding slot IDs.
            persist_uss_hwm_atomic(
                &self.hwm_path,
                &self.wal_mac_key,
                self.wal_seq,
                &self.last_wal_mac,
                self.next_slot_id,
            )?;
        }
        Ok(skipped)
    }

    /// Append newly generated `UssSigningSlot`s atomically (`fsync`ed).
    pub fn append_slots(&mut self, new_slots: Vec<UssSigningSlot>) -> Result<(), UssError> {
        if new_slots.is_empty() {
            return Ok(());
        }
        let mut seen = BTreeSet::new();
        for s in &new_slots {
            if s.params != self.params {
                return Err(UssError::InvalidParams("slot params mismatch".into()));
            }
            // L-06: Enforce monotonic `next_slot_id` floor so callers cannot re-insert slot IDs
            // below an authenticated `fast_forward_to` mark!
            if s.slot_id < self.next_slot_id
                || self.burned.contains(&s.slot_id)
                || self.slots.contains_key(&s.slot_id)
                || !seen.insert(s.slot_id)
            {
                return Err(UssError::DuplicateSlotId(s.slot_id));
            }
        }
        let rec_bytes = Self::record_bytes_for(self.params);
        let mac_off = rec_bytes - 32;
        let total_bytes = rec_bytes
            .checked_mul(new_slots.len())
            .ok_or_else(|| UssError::InvalidEncoding("L-26: append_slots byte size overflow".into()))?;
        let mut buf = crate::ct_hardening::ZeroizeBytes::zeroed(total_bytes);
        for (i, slot) in new_slots.iter().enumerate() {
            let base = i * rec_bytes;
            let rec_slice = &mut buf.as_mut_slice()[base..base + rec_bytes];
            rec_slice[0..8].copy_from_slice(&slot.slot_id.to_be_bytes());
            rec_slice[8] = USS_SLOT_ACTIVE;
            for (j, &c) in slot.raw_coeffs().iter().enumerate() {
                let off = 9 + j * 16;
                rec_slice[off..off + 16].copy_from_slice(&c.to_be_bytes());
            }
            if self.encrypted {
                xor_uss_stream(
                    b"VRNM_USS_SLOT_V2",
                    &self.enc_key,
                    &self.salt,
                    &slot.slot_id.to_be_bytes(),
                    &mut rec_slice[9..mac_off],
                );
            }
            let mac = compute_uss_slot_mac(&self.wal_mac_key, &rec_slice[..mac_off]);
            rec_slice[mac_off..].copy_from_slice(&mac);
        }
        // M-01: Record pre-write file length and truncate back (after zeroing partial secret bytes)
        // on any write/fsync failure so fixed-stride records never misalign on live handles!
        let prev_len = self.data_file.metadata()?.len();
        let res = (|| -> io::Result<()> {
            self.data_file.seek(SeekFrom::End(0))?;
            self.data_file.write_all(buf.as_slice())?;
            self.data_file.sync_all()?;
            Ok(())
        })();
        drop(buf);
        if let Err(e) = res {
            if let Ok(meta) = self.data_file.metadata()
                && meta.len() > prev_len
            {
                let written = (meta.len() - prev_len) as usize;
                let zeros = vec![0u8; written];
                let _ = self.data_file.seek(SeekFrom::Start(prev_len));
                let _ = self.data_file.write_all(&zeros);
                let _ = self.data_file.sync_all();
            }
            let _ = self.data_file.set_len(prev_len);
            let _ = self.data_file.sync_all();
            return Err(e.into());
        }

        for slot in new_slots {
            let rec_idx = self.total_records;
            self.total_records += 1;
            let next = slot.slot_id.saturating_add(1);
            if next > self.next_slot_id {
                self.next_slot_id = next;
            }
            self.slot_offsets.insert(slot.slot_id, rec_idx);
            self.slots.insert(slot.slot_id, slot);
        }
        // M-16 / M-17: Keep authenticated HWM synchronized with updated next_slot_id.
        persist_uss_hwm_atomic(
            &self.hwm_path,
            &self.wal_mac_key,
            self.wal_seq,
            &self.last_wal_mac,
            self.next_slot_id,
        )?;
        Ok(())
    }

    /// Crash-safe burn-before-sign:
    /// 1. Append `[0xC1 | slot_id | !slot_id]` to `.wal` and `fsync`.
    /// 2. Remove slot from RAM and overwrite disk record with zeros + `fsync`.
    /// 3. ONLY THEN compute `UssSignature` and volatile-zeroize the slot on drop.
    pub fn sign_next_crash_safe(&mut self, msg: &UssMessageLimbs) -> Result<UssSignature, UssError> {
        let Some(&slot_id) = self.slots.keys().next() else {
            return Err(UssError::SlotsExhausted);
        };
        let slot = self.pop_and_burn_slot(slot_id)?;
        Ok(slot.sign_and_consume(msg))
    }

    /// Crash-safe burn-before-sign for a specific `slot_id`.
    pub fn sign_slot_crash_safe(
        &mut self,
        slot_id: u64,
        msg: &UssMessageLimbs,
    ) -> Result<UssSignature, UssError> {
        let slot = self.pop_and_burn_slot(slot_id)?;
        Ok(slot.sign_and_consume(msg))
    }

    /// Burn-before-emit: durably commits WAL burn + disk wipe before returning the slot.
    pub fn pop_and_burn_slot(&mut self, slot_id: u64) -> Result<UssSigningSlot, UssError> {
        if self.burned.contains(&slot_id) {
            return Err(UssError::SlotAlreadyBurned(slot_id));
        }
        let Some(&rec_idx) = self.slot_offsets.get(&slot_id) else {
            return Err(UssError::SlotNotFound(slot_id));
        };

        // Step 1: Chained MAC-authenticated WAL burn + fsync FIRST (M-03)!
        let mut wal_rec = [0u8; USS_WAL_RECORD_LEN];
        wal_rec[0] = USS_WAL_OP_BURN;
        wal_rec[1..9].copy_from_slice(&self.wal_seq.to_be_bytes());
        wal_rec[9..17].copy_from_slice(&slot_id.to_be_bytes());
        wal_rec[17..25].copy_from_slice(&(!slot_id).to_be_bytes());
        let body: [u8; USS_WAL_RECORD_BODY_LEN] =
            wal_rec[..USS_WAL_RECORD_BODY_LEN].try_into().unwrap();
        let mac = compute_uss_wal_record_mac(&self.wal_mac_key, &self.last_wal_mac, &body);
        wal_rec[USS_WAL_RECORD_BODY_LEN..USS_WAL_RECORD_LEN].copy_from_slice(&mac);
        // M-01: Restore WAL length on partial write/fsync failure so fixed-stride records never misalign.
        let prev_wal_len = self.wal_file.metadata()?.len();
        let wal_res = (|| -> io::Result<()> {
            self.wal_file.seek(SeekFrom::End(0))?;
            self.wal_file.write_all(&wal_rec)?;
            self.wal_file.sync_all()?;
            Ok(())
        })();
        if let Err(e) = wal_res {
            let _ = self.wal_file.set_len(prev_wal_len);
            let _ = self.wal_file.sync_all();
            return Err(e.into());
        }
        self.wal_seq = self.wal_seq.checked_add(1).ok_or_else(|| {
            UssError::CorruptStorage("USS WAL sequence counter overflow".into())
        })?;
        self.last_wal_mac = mac;

        // Immediately retire from RAM before wiping disk.
        self.slot_offsets.remove(&slot_id);
        self.burned.insert(slot_id);
        let slot = self.slots.remove(&slot_id).expect("slots/offsets in sync");

        // M-16: Persist MAC-authenticated `.hwm` anchor BEFORE returning the slot so truncating
        // `.wal` back to its 8-byte header is detected and rejected on reopen.
        persist_uss_hwm_atomic(
            &self.hwm_path,
            &self.wal_mac_key,
            self.wal_seq,
            &self.last_wal_mac,
            self.next_slot_id,
        )?;

        // Step 2: Overwrite state + all polynomial coefficients on disk with zeros + fsync.
        let rec_bytes = Self::record_bytes_for(self.params);
        let wipe_off = USS_DATA_HEADER_LEN + rec_idx * rec_bytes as u64 + 8;
        let zeros = vec![0u8; rec_bytes - 8];
        self.data_file.seek(SeekFrom::Start(wipe_off))?;
        self.data_file.write_all(&zeros)?;
        self.data_file.sync_all()?;

        Ok(slot)
    }
}

impl fmt::Debug for UssWalBook {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UssWalBook")
            .field("data_path", &self.data_path)
            .field("params", &self.params)
            .field("remaining", &self.slots.len())
            .field("burned", &self.burned.len())
            .finish()
    }
}

fn create_owner_dir_all(dir: &Path) -> io::Result<()> {
    let mut builder = fs::DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    builder.mode(0o700);
    builder.create(dir)
}

fn open_owner_file(path: &Path, create_new_trunc: bool) -> io::Result<File> {
    let mut opts = OpenOptions::new();
    opts.read(true).write(true);
    if create_new_trunc {
        opts.create(true).truncate(true);
    }
    #[cfg(unix)]
    {
        opts.mode(0o600);
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
    }
    let file = opts.open(path)?;
    // H-09: Verify regular file via fstat BEFORE changing permissions or mutating data.
    if !file.metadata()?.file_type().is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("H-09: refusing non-regular file {}", path.display()),
        ));
    }
    #[cfg(unix)]
    file.set_permissions(fs::Permissions::from_mode(0o600))?;
    Ok(file)
}

fn open_owner_file_create_new(path: &Path) -> io::Result<File> {
    let mut opts = OpenOptions::new();
    opts.read(true).write(true).create_new(true);
    #[cfg(unix)]
    {
        opts.mode(0o600);
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
    }
    let file = opts.open(path)?;
    if !file.metadata()?.file_type().is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("H-09: refusing non-regular file {}", path.display()),
        ));
    }
    #[cfg(unix)]
    file.set_permissions(fs::Permissions::from_mode(0o600))?;
    Ok(file)
}

fn sync_parent_dir(path: &Path) -> io::Result<()> {
    #[cfg(unix)]
    {
        if let Some(parent) = path.parent() {
            let dir = if parent.as_os_str().is_empty() {
                Path::new(".")
            } else {
                parent
            };
            let d = File::open(dir)?;
            d.sync_all()?;
        }
    }
    #[cfg(not(unix))]
    let _ = path;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{sub_mod, try_inv_mod};
    use std::sync::atomic::{AtomicU64, Ordering};

    static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_path(label: &str) -> PathBuf {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        std::env::temp_dir().join(format!(
            "vernam_uss_test_{}_{}_{}.bin",
            label,
            std::process::id(),
            seq
        ))
    }

    fn cleanup_book(path: &Path) {
        let _ = fs::remove_file(path);
        let _ = fs::remove_file(UssWalBook::wal_path_for(path));
        let _ = fs::remove_file(UssWalBook::hwm_path_for(path));
        let _ = fs::remove_file(UssWalBook::lock_path_for(path));
    }

    #[test]
    fn test_it_uss_n_minus_1_collusion_unconditional_forgery_resistance() {
        // N = 16 verifiers, k = 15 (93.75% dishonest majority - 15 of 16 colluding verifiers!).
        let n = 16usize;
        let params = UssParams::full_dishonest_majority(n).expect("valid params");
        assert_eq!(params.collusion_threshold_k, 15);

        let slot = UssSigningSlot::generate(42, params).expect("generate slot");
        let all_shares = slot.derive_all_verifier_shares().expect("derive shares");
        assert_eq!(all_shares.len(), n);

        let msg = UssMessageLimbs::pack_bytes_injective(b"transfer:alice->bob:500:nonce=1")
            .expect("pack msg");
        let sig = slot.sign_and_consume(&msg);

        // Every verifier (including the single honest verifier V_15 at x=16) accepts valid sig.
        for share in &all_shares {
            share.verify(&msg, &sig).expect("honest verify");
        }

        // Now suppose 15 corrupt verifiers (V_0..V_14) pool ALL their shares AND observe (sig, msg)
        // and attempt to forge a valid signature for a DIFFERENT message `forged_msg` against the
        // single remaining honest verifier V_15 (x = 16)!
        // Algebraically: even knowing all 15 corrupt evaluations A_l(1..15) AND sigma(1..16),
        // the adversary tries substituting any degree-15 polynomial matching all 15 corrupt verifiers'
        // expected target values on `forged_msg` - its value at x = 16 is information-theoretically
        // independent of V_15's true target (only 1 / (2^127 - 1) chance of matching!).
        let forged_msg = UssMessageLimbs::pack_bytes_injective(b"transfer:alice->mallory:999999:nonce=1")
            .expect("pack forged");
        let honest_share = &all_shares[n - 1];

        // Corrupt coalition interpolates a degree-15 polynomial matching all 15 corrupt points on
        // `forged_msg` plus an arbitrary guessed value at x = 0.
        let mut points: Vec<(u128, u128)> = Vec::with_capacity(n);
        points.push((0u128, 123_456_789u128));
        for corrupt in &all_shares[..n - 1] {
            let mut target = corrupt.evals()[0];
            for (l, &m_l) in forged_msg.as_limbs().iter().enumerate() {
                target = add_mod(target, mul_mod(m_l, corrupt.evals()[l + 1]));
            }
            points.push((corrupt.verifier_x as u128, target));
        }
        // Build exact degree-15 Lagrange polynomial through those 16 points.
        let mut forged_coeffs = vec![0u128; n];
        for i in 0..n {
            let (xi, yi) = points[i];
            let mut basis = vec![1u128];
            let mut denom = 1u128;
            for j in 0..n {
                if i == j {
                    continue;
                }
                let xj = points[j].0;
                denom = mul_mod(denom, sub_mod(xi, xj));
                // multiply basis by (X - xj)
                let mut next = vec![0u128; basis.len() + 1];
                let neg_xj = sub_mod(0, xj);
                for (d, &c) in basis.iter().enumerate() {
                    next[d] = add_mod(next[d], mul_mod(c, neg_xj));
                    next[d + 1] = add_mod(next[d + 1], c);
                }
                basis = next;
            }
            let scale = mul_mod(yi, try_inv_mod(denom).unwrap());
            for (d, &c) in basis.iter().enumerate() {
                forged_coeffs[d] = add_mod(forged_coeffs[d], mul_mod(c, scale));
            }
        }
        let forged_sig = UssSignature {
            slot_id: 42,
            degree_k: (n - 1) as u16,
            coeffs: forged_coeffs,
        };

        // Every single corrupt verifier accepts the forged polynomial...
        for corrupt in &all_shares[..n - 1] {
            corrupt
                .verify(&forged_msg, &forged_sig)
                .expect("corrupt verifier point matches");
        }
        // ...and the ONE remaining honest verifier UNCONDITIONALLY REJECTS it!
        assert!(matches!(
            honest_share.verify(&forged_msg, &forged_sig),
            Err(UssError::VerificationFailed)
        ));
    }

    #[test]
    fn test_it_uss_99_percent_adversary_100_verifiers() {
        // 99 of 100 verifiers corrupt (99% dishonest majority)!
        let params = UssParams::full_dishonest_majority(100).expect("100 verifiers");
        let slot = UssSigningSlot::generate(7, params).expect("generate slot");
        let honest_v99 = slot.derive_verifier_share(99).expect("honest share");
        let msg = UssMessageLimbs::pack_bytes_injective(b"99-percent-test").unwrap();
        let mut sig = slot.sign_and_consume(&msg);

        honest_v99.verify(&msg, &sig).expect("valid sig passes");
        sig.coeffs[0] = add_mod(sig.coeffs[0], 1);
        assert!(matches!(
            honest_v99.verify(&msg, &sig),
            Err(UssError::VerificationFailed)
        ));
    }

    #[test]
    fn test_uss_verifier_store_single_use_and_persistence() {
        let params = UssParams::full_dishonest_majority(4).unwrap();
        let slot = UssSigningSlot::generate(1, params).unwrap();
        let share_v0 = slot.derive_verifier_share(0).unwrap();
        let acct = [0xABu8; 32];

        let mut store = UssVerifierKeyStore::new(1).unwrap();
        store.install_share(acct, share_v0).unwrap();
        assert_eq!(store.remaining_slots(acct), 1);

        let msg = UssMessageLimbs::pack_bytes_injective(b"spend-100").unwrap();
        let sig = slot.sign_and_consume(&msg);

        // First verification succeeds and permanently burns slot 1.
        store.verify_and_burn(acct, &msg, &sig).expect("first verify");
        assert!(store.is_burned(acct, 1));
        assert_eq!(store.remaining_slots(acct), 0);

        // Replay rejected immediately.
        assert!(matches!(
            store.verify_and_burn(acct, &msg, &sig),
            Err(UssError::SlotAlreadyBurned(1))
        ));

        // Serialization roundtrip preserves burned set across node restart!
        let raw = store.to_bytes();
        let mut restored = UssVerifierKeyStore::from_bytes(&raw).expect("restore store");
        assert!(restored.is_burned(acct, 1));
        assert!(matches!(
            restored.verify_and_burn(acct, &msg, &sig),
            Err(UssError::SlotAlreadyBurned(1))
        ));
    }

    #[test]
    fn test_uss_wal_book_crash_recovery_and_lock_guard() {
        let path = temp_path("wal_crash");
        cleanup_book(&path);

        let params = UssParams::full_dishonest_majority(4).unwrap();
        let (shares, wal_mac_key, last_wal_mac, wal_seq) = {
            let (mut book, per_v) = UssWalBook::create_offline(&path, params, 3).expect("create");
            assert_eq!(book.remaining(), 3);

            // Second concurrent open must fail closed due to exclusive kernel lock.
            assert!(matches!(
                UssWalBook::open(&path),
                Err(UssError::LockContention(_))
            ));

            let msg = UssMessageLimbs::pack_bytes_injective(b"wal-tx-0").unwrap();
            let sig0 = book.sign_next_crash_safe(&msg).expect("sign slot 0");
            assert_eq!(sig0.slot_id, 0);
            for v in 0..4 {
                per_v[v][0].verify(&msg, &sig0).expect("verify slot 0");
            }
            assert!(book.is_burned(0));
            assert_eq!(book.remaining(), 2);
            (per_v, book.wal_mac_key, book.last_wal_mac, book.wal_seq)
        };

        // Simulate crash AFTER authenticated WAL burn record for slot 1 was fsynced BEFORE
        // disk slot 1 was wiped, plus torn partial trailing garbage bytes (< 57B) in WAL!
        {
            let wal_path = UssWalBook::wal_path_for(&path);
            let mut wf = OpenOptions::new().append(true).open(&wal_path).unwrap();
            let mut rec = [0u8; USS_WAL_RECORD_LEN];
            rec[0] = USS_WAL_OP_BURN;
            rec[1..9].copy_from_slice(&wal_seq.to_be_bytes());
            rec[9..17].copy_from_slice(&1u64.to_be_bytes());
            rec[17..25].copy_from_slice(&(!1u64).to_be_bytes());
            let body: [u8; USS_WAL_RECORD_BODY_LEN] =
                rec[..USS_WAL_RECORD_BODY_LEN].try_into().unwrap();
            let mac = compute_uss_wal_record_mac(&wal_mac_key, &last_wal_mac, &body);
            rec[USS_WAL_RECORD_BODY_LEN..USS_WAL_RECORD_LEN].copy_from_slice(&mac);
            wf.write_all(&rec).unwrap();
            wf.write_all(&[0xDE, 0xAD, 0xBE]).unwrap(); // strictly partial torn tail
            wf.sync_all().unwrap();
        }

        let mut reopened = UssWalBook::open(&path).expect("crash-recover USS WAL");
        assert!(reopened.is_burned(0));
        assert!(reopened.is_burned(1), "WAL-committed burn for slot 1 MUST stay burned");
        assert_eq!(reopened.remaining(), 1);
        assert_eq!(reopened.peek_next_slot_id(), Some(2));

        let msg2 = UssMessageLimbs::pack_bytes_injective(b"wal-tx-2").unwrap();
        let sig2 = reopened.sign_next_crash_safe(&msg2).expect("sign slot 2");
        assert_eq!(sig2.slot_id, 2);
        shares[3][2].verify(&msg2, &sig2).expect("verify slot 2");
        assert!(matches!(
            reopened.sign_next_crash_safe(&msg2),
            Err(UssError::SlotsExhausted)
        ));

        drop(reopened);

        // C-18 regression: corrupting 1 bit of the LAST full-length WAL record MUST fail closed!
        {
            let wal_path = UssWalBook::wal_path_for(&path);
            let mut wal_raw = fs::read(&wal_path).unwrap();
            let last = wal_raw.len() - 1;
            wal_raw[last] ^= 0x01;
            fs::write(&wal_path, &wal_raw).unwrap();
        }
        assert!(matches!(
            UssWalBook::open(&path),
            Err(UssError::CorruptStorage(_))
        ));

        cleanup_book(&path);

        // C-17 regression: encrypted UssWalBook encrypts polynomials on disk & rejects wrong/missing passphrase!
        let enc_path = temp_path("enc_uss");
        cleanup_book(&enc_path);
        let pw = b"hybrid-passphrase-123";
        let (enc_book, _) =
            UssWalBook::create_offline_encrypted(&enc_path, params, 2, Some(pw), 500)
                .expect("create encrypted UssWalBook");
        drop(enc_book);
        assert!(matches!(
            UssWalBook::open(&enc_path),
            Err(UssError::CorruptStorage(_))
        ));
        assert!(matches!(
            UssWalBook::open_encrypted(&enc_path, Some(b"wrong-pass")),
            Err(UssError::CorruptStorage(_))
        ));
        let reopened_enc =
            UssWalBook::open_encrypted(&enc_path, Some(pw)).expect("open with right passphrase");
        assert_eq!(reopened_enc.remaining(), 2);
        drop(reopened_enc);

        // H-04 regression: simulate torn multi-sector wipe crash where slot 0 is WAL-burned,
        // its trailing record_mac was zeroed on disk, but its state byte is still USS_SLOT_ACTIVE.
        // Reopening MUST replay WAL first, recover cleanly, finish wiping slot 0, and preserve slot 1!
        {
            let wal_path = UssWalBook::wal_path_for(&enc_path);
            let mut df = OpenOptions::new().read(true).write(true).open(&enc_path).unwrap();
            let mut hdr = [0u8; USS_DATA_HEADER_LEN as usize];
            df.read_exact(&mut hdr).unwrap();
            let mut salt = [0u8; 32];
            let mut wmk = [0u8; 32];
            salt.copy_from_slice(&hdr[28..60]);
            wmk.copy_from_slice(&hdr[60..92]);
            let (enc_k, _) = crate::ots_wal::derive_keystore_keys(Some(pw), &salt, 500);
            xor_uss_stream(b"VRNM_USS_WMK_V2", &enc_k, &salt, &[], &mut wmk);

            // Append authenticated chained WAL burn record for slot 0 (seq 0, prev_mac = [0; 32]).
            let mut wf = OpenOptions::new().append(true).open(&wal_path).unwrap();
            let mut rec = [0u8; USS_WAL_RECORD_LEN];
            rec[0] = USS_WAL_OP_BURN;
            rec[1..9].copy_from_slice(&0u64.to_be_bytes());
            rec[9..17].copy_from_slice(&0u64.to_be_bytes());
            rec[17..25].copy_from_slice(&(!0u64).to_be_bytes());
            let body: [u8; USS_WAL_RECORD_BODY_LEN] =
                rec[..USS_WAL_RECORD_BODY_LEN].try_into().unwrap();
            let mac = compute_uss_wal_record_mac(&wmk, &[0u8; 32], &body);
            rec[USS_WAL_RECORD_BODY_LEN..USS_WAL_RECORD_LEN].copy_from_slice(&mac);
            wf.write_all(&rec).unwrap();
            wf.sync_all().unwrap();

            // Simulate torn write on slot 0: zero out trailing 32-byte MAC while leaving state = ACTIVE.
            let rec_bytes = UssWalBook::record_bytes_for(params) as u64;
            df.seek(SeekFrom::Start(USS_DATA_HEADER_LEN + rec_bytes - 32)).unwrap();
            df.write_all(&[0u8; 32]).unwrap();
            df.sync_all().unwrap();
        }
        let recovered_torn = UssWalBook::open_encrypted(&enc_path, Some(pw))
            .expect("H-04 regression: torn wipe on WAL-burned slot must recover cleanly");
        assert!(recovered_torn.is_burned(0));
        assert_eq!(recovered_torn.remaining(), 1);
        assert_eq!(recovered_torn.peek_next_slot_id(), Some(1));
        drop(recovered_torn);
        cleanup_book(&enc_path);
    }

    #[test]
    fn test_uss_signature_and_share_binary_roundtrip() {
        let params = UssParams::full_dishonest_majority(5).unwrap();
        let slot = UssSigningSlot::generate(99, params).unwrap();
        let share = slot.derive_verifier_share(4).unwrap();
        let share_bytes = share.to_bytes();
        let share_dec = UssVerifierShare::from_bytes(&share_bytes).unwrap();
        assert_eq!(share, share_dec);

        let msg = UssMessageLimbs::pack_bytes_injective(b"roundtrip-payload").unwrap();
        let sig = slot.sign_and_consume(&msg);
        let sig_bytes = sig.to_bytes();
        let sig_dec = UssSignature::from_bytes(&sig_bytes).unwrap();
        assert_eq!(sig, sig_dec);
        share_dec.verify(&msg, &sig_dec).unwrap();

        // H-01 regression: is_consensus_transferable must require k + 2f < N (rejecting N=4, f=1, k=2).
        let split_vulnerable = UssParams::new(4, 2).unwrap();
        assert!(!split_vulnerable.is_consensus_transferable(1));
        let safe_transferable = UssParams::new(4, 1).unwrap();
        assert!(safe_transferable.is_consensus_transferable(1));

        // L-04 regression: OtsHash (2) is rejected on USS verifier shares and stores, and only
        // monotonic ItUss (1) -> HybridDual (3) upgrades are permitted.
        let mut s_tier = share.clone();
        assert!(s_tier.set_required_auth_tier_u8(2).is_err());
        s_tier.set_required_auth_tier_u8(1).unwrap();
        s_tier.set_required_auth_tier_u8(3).unwrap();
        assert!(s_tier.set_required_auth_tier_u8(1).is_err());
        let mut store = UssVerifierKeyStore::new(1).unwrap();
        let acct = [0x42u8; 32];
        assert!(store.set_required_auth_tier_u8(acct, 2).is_err());
        store.set_required_auth_tier_u8(acct, 1).unwrap();
        assert!(store.set_required_auth_tier_u8(acct, 2).is_err());
        store.set_required_auth_tier_u8(acct, 3).unwrap();
        assert!(store.set_required_auth_tier_u8(acct, 1).is_err());
    }

    #[test]
    fn test_m03_uss_wal_excision_and_duplicate_record_rejected() {
        let path = temp_path("m03_uss_wal_chain");
        cleanup_book(&path);
        let params = UssParams::new(4, 1).unwrap();
        {
            let (mut book, _) = UssWalBook::create_offline(&path, params, 3).unwrap();
            let m0 = UssMessageLimbs::pack_bytes_injective(b"m0").unwrap();
            let m1 = UssMessageLimbs::pack_bytes_injective(b"m1").unwrap();
            book.sign_next_crash_safe(&m0).unwrap();
            book.sign_next_crash_safe(&m1).unwrap();
        }
        let wal_path = UssWalBook::wal_path_for(&path);
        let orig_wal = fs::read(&wal_path).unwrap();
        assert_eq!(orig_wal.len(), USS_WAL_HEADER_LEN as usize + 2 * USS_WAL_RECORD_LEN);

        // Overwrite record 1 with a copy of record 0 (duplicate slot_id + broken seq/MAC chain).
        let mut dup_wal = orig_wal.clone();
        let rec0 = orig_wal[8..8 + USS_WAL_RECORD_LEN].to_vec();
        dup_wal[8 + USS_WAL_RECORD_LEN..8 + 2 * USS_WAL_RECORD_LEN].copy_from_slice(&rec0);
        fs::write(&wal_path, &dup_wal).unwrap();
        assert!(matches!(
            UssWalBook::open(&path),
            Err(UssError::CorruptStorage(_))
        ));

        // Delete record 0 leaving only record 1 (seq=1 at index 0 + broken prev_mac).
        let mut excised = Vec::new();
        excised.extend_from_slice(&orig_wal[..8]);
        excised.extend_from_slice(&orig_wal[8 + USS_WAL_RECORD_LEN..]);
        fs::write(&wal_path, &excised).unwrap();
        assert!(matches!(
            UssWalBook::open(&path),
            Err(UssError::CorruptStorage(_))
        ));

        cleanup_book(&path);
    }

    #[test]
    fn test_r11_h09_m16_m17_l10_uss_it_regressions() {
        let params = UssParams::new(4, 1).unwrap();

        // L-10: Non-canonical limbs (>= PRIME_P) MUST be rejected by from_canonical.
        let mut bad_limbs = [0u128; USS_MSG_LIMBS];
        bad_limbs[0] = PRIME_P;
        assert!(matches!(
            UssMessageLimbs::from_canonical(bad_limbs),
            Err(UssError::NonCanonicalFieldElement)
        ));

        // M-16: Truncating `.wal` back to its 8-byte header MUST fail closed via `.hwm` anchor!
        let path_m16 = temp_path("r11_m16_hwm");
        cleanup_book(&path_m16);
        {
            let (mut book, _) = UssWalBook::create_offline(&path_m16, params, 3).unwrap();
            let msg = UssMessageLimbs::pack_bytes_injective(b"m16-burn").unwrap();
            let _ = book.sign_next_crash_safe(&msg).unwrap();
        }
        // Truncate `.wal` back to 8-byte magic header (simulating rollback attack).
        {
            let wal_path = UssWalBook::wal_path_for(&path_m16);
            let wf = OpenOptions::new().write(true).open(&wal_path).unwrap();
            wf.set_len(USS_WAL_HEADER_LEN).unwrap();
            wf.sync_all().unwrap();
        }
        assert!(
            matches!(UssWalBook::open(&path_m16), Err(UssError::CorruptStorage(_))),
            "M-16: truncated WAL must be detected and rejected by authenticated HWM anchor"
        );
        cleanup_book(&path_m16);

        // M-17: fast_forward_to beyond existing slots MUST durably persist next_slot_id across reopen!
        let path_m17 = temp_path("r11_m17_ff");
        cleanup_book(&path_m17);
        {
            let (mut book, _) = UssWalBook::create_offline(&path_m17, params, 2).unwrap();
            let skipped = book.fast_forward_to(10).unwrap();
            assert_eq!(skipped, 2);
            assert_eq!(book.next_slot_id(), 10);
        }
        {
            let reopened = UssWalBook::open(&path_m17).unwrap();
            assert_eq!(
                reopened.next_slot_id(),
                10,
                "M-17: fast_forward_to next_slot_id floor must persist across reopen"
            );
        }
        cleanup_book(&path_m17);

        // H-09: Symlink at data/wal/lock paths MUST fail closed without modifying victim permissions/contents!
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            let path_h09 = temp_path("r11_h09_symlink");
            cleanup_book(&path_h09);
            let victim = temp_path("r11_h09_victim");
            fs::write(&victim, b"SACRED_VICTIM_CONTENT").unwrap();
            fs::set_permissions(&victim, fs::Permissions::from_mode(0o644)).unwrap();

            // Symlink at data path:
            symlink(&victim, &path_h09).unwrap();
            assert!(UssWalBook::open(&path_h09).is_err(), "H-09: symlink data path must fail");
            assert_eq!(
                fs::metadata(&victim).unwrap().permissions().mode() & 0o777,
                0o644,
                "H-09: symlink target permissions must not be hijacked"
            );
            assert_eq!(fs::read(&victim).unwrap(), b"SACRED_VICTIM_CONTENT");
            let _ = fs::remove_file(&path_h09);

            // Symlink at lock path:
            let lock_p = UssWalBook::lock_path_for(&path_h09);
            let _ = fs::remove_file(&lock_p);
            symlink(&victim, &lock_p).unwrap();
            assert!(
                UssWalBook::create_offline(&path_h09, params, 1).is_err(),
                "H-09: symlink lock path must fail"
            );
            assert_eq!(
                fs::metadata(&victim).unwrap().permissions().mode() & 0o777,
                0o644,
                "H-09: symlink lock target permissions must remain unchanged"
            );
            let _ = fs::remove_file(&victim);
            cleanup_book(&path_h09);
        }
    }

    #[test]
    fn test_r12_m12_l06_uss_it_regressions() {
        let params = UssParams::new(4, 1).unwrap();

        // M-12: O(log N) range queries in `has_enrolled_account` and `remaining_slots` return
        // exact results across multiple accounts and burned/active states.
        let mut store = UssVerifierKeyStore::new(1).unwrap();
        let acct_a = [0x10u8; 32];
        let acct_b = [0x20u8; 32];
        let acct_missing = [0x15u8; 32];
        let slot_a0 = UssSigningSlot::generate(0, params).unwrap();
        let slot_a1 = UssSigningSlot::generate(1, params).unwrap();
        let slot_b0 = UssSigningSlot::generate(0, params).unwrap();
        store.install_share(acct_a, slot_a0.derive_verifier_share(0).unwrap()).unwrap();
        store.install_share(acct_a, slot_a1.derive_verifier_share(0).unwrap()).unwrap();
        store.install_share(acct_b, slot_b0.derive_verifier_share(0).unwrap()).unwrap();
        store.set_required_auth_tier_u8(acct_a, 3).unwrap();

        assert_eq!(store.remaining_slots(acct_a), 2);
        assert_eq!(store.remaining_slots(acct_b), 1);
        assert_eq!(store.remaining_slots(acct_missing), 0);
        assert!(store.has_enrolled_account(acct_a));
        assert!(store.has_enrolled_account(acct_b));
        assert!(!store.has_enrolled_account(acct_missing));

        // Burn acct_b's sole slot -> remaining_slots == 0, has_enrolled_account STILL true!
        let msg = UssMessageLimbs::pack_bytes_injective(b"m12-test").unwrap();
        let sig_b0 = slot_b0.sign_and_consume(&msg);
        store.verify_and_burn(acct_b, &msg, &sig_b0).unwrap();
        assert_eq!(store.remaining_slots(acct_b), 0);
        assert!(store.has_enrolled_account(acct_b));

        // L-06 Part 1: Stripping `required_tiers` by downgrading magic from VRNMUV02 -> VRNMUV01
        // and truncating the trailing tier section MUST fail closed!
        let v2_bytes = store.to_bytes();
        assert_eq!(&v2_bytes[0..8], USS_STORE_MAGIC_V2);
        // Trailing required_tiers section has 4B count + 1 * 33B entry = 37 bytes.
        let mut forged_v1 = v2_bytes[..v2_bytes.len() - 37].to_vec();
        forged_v1[7] = b'1'; // flip VRNMUV02 -> VRNMUV01
        assert!(
            UssVerifierKeyStore::from_bytes(&forged_v1).is_err(),
            "L-06: legacy VRNMUV01 tier-stripped blob must fail closed"
        );
        let reloaded = UssVerifierKeyStore::from_bytes(&v2_bytes).unwrap();
        assert_eq!(reloaded.required_auth_tier_u8(acct_a), Some(3));

        // L-06 Part 2 & Part 3: Empty fast-forwarded book MUST require `.hwm` unconditionally
        // AND `append_slots` MUST reject `slot_id < next_slot_id`!
        let path = temp_path("r12_l06_empty_ff");
        cleanup_book(&path);
        let pw = Some(b"r12-uss-pw".as_slice());
        {
            let (mut book, _) = UssWalBook::create_offline_encrypted(
                &path,
                params,
                0,
                pw,
                crate::ots_wal::MIN_KDF_ROUNDS,
            )
            .unwrap();
            book.fast_forward_to(25).unwrap();
            assert_eq!(book.next_slot_id(), 25);

            // L-06 Part 3: Appending slot_id < 25 MUST be rejected!
            let low_slot = UssSigningSlot::generate(10, params).unwrap();
            assert!(
                matches!(book.append_slots(vec![low_slot]), Err(UssError::DuplicateSlotId(10))),
                "L-06: append_slots must reject slot_id < fast-forwarded next_slot_id"
            );
            // Appending slot_id >= 25 succeeds.
            let ok_slot = UssSigningSlot::generate(25, params).unwrap();
            book.append_slots(vec![ok_slot]).unwrap();
            assert_eq!(book.next_slot_id(), 26);
        }

        // Now test empty fast-forwarded book (0 records on disk) with `.hwm` deleted!
        let path_empty = temp_path("r12_l06_empty_hwm_del");
        cleanup_book(&path_empty);
        {
            let (mut book, _) = UssWalBook::create_offline_encrypted(
                &path_empty,
                params,
                0,
                pw,
                crate::ots_wal::MIN_KDF_ROUNDS,
            )
            .unwrap();
            book.fast_forward_to(50).unwrap();
        }
        let hwm_p = UssWalBook::hwm_path_for(&path_empty);
        let saved_hwm = fs::read(&hwm_p).unwrap();
        fs::remove_file(&hwm_p).unwrap();
        assert!(
            UssWalBook::open_encrypted(&path_empty, pw).is_err(),
            "L-06: deleting .hwm on an empty fast-forwarded book must fail closed"
        );
        fs::write(&hwm_p, &saved_hwm).unwrap();
        #[cfg(unix)]
        fs::set_permissions(&hwm_p, fs::Permissions::from_mode(0o600)).unwrap();
        let reopened = UssWalBook::open_encrypted(&path_empty, pw).unwrap();
        assert_eq!(reopened.next_slot_id(), 50);
        drop(reopened);

        cleanup_book(&path);
        cleanup_book(&path_empty);
    }

    #[test]
    fn test_r14_l25_verifier_x_u64_bounds_no_truncation() {
        let params = UssParams::full_dishonest_majority(4).unwrap();
        // Value with low 32 bits == 1 and upper 32 bits != 0 would truncate to 1 on 32-bit `as usize`.
        let high_x = (1u64 << 32) | 1u64;
        assert!(matches!(
            UssVerifierShare::from_raw_with_tier(0, high_x, params, [0u128; USS_NUM_POLYS], 1),
            Err(UssError::InvalidVerifierPoint { .. })
        ));
        assert!(matches!(
            UssVerifierKeyStore::new(high_x),
            Err(UssError::InvalidVerifierPoint { .. })
        ));
    }
}
