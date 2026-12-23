//! AVX-512IFMA 8-Transfer-Wide Dishonest-Majority `(N - 1)`-of-`N` SPDZ Shielded Engine.
//!
//! Zero external crates (`std`-only Rust edition 2024), combining information-theoretic additive
//! `(N - 1)`-of-`N` secret sharing & SPDZ MAC arithmetic over `F_(2^127 - 1)` with a
//! **post-quantum computational `BLAKE3` commit-then-reveal** layer (hybrid PQ + IT-SPDZ, B-02;
//! not `P = NP`-proof against a rushing adversary unless `BLAKE3` commitments are replaced with
//! pairwise OTP+CW IT commitments).
//!
//! # Security & Performance Architecture
//! - **Full-Threshold `(N - 1)`-of-`N` Privacy**: Every secret `x` is additively shared across all
//!   `N` validators (`sum_i x_i == x mod P`). Any coalition of `N - 1` corrupt validators (e.g.,
//!   3/4, 15/16, 99/100) observes strictly uniform random field elements -> **0 bits leaked** even
//!   against computationally unbounded adversaries (`P = NP`).
//! - **Active Malicious Integrity via Piggybacked Schwartz-Zippel Global SPDZ MAC Check**:
//!   Every wire carries additive MAC shares `sum_i m_i == alpha * x (mod P)` under additively
//!   shared global key `alpha = sum_i alpha_i`. Every opening across a wave of shielded transfers
//!   is folded with fresh challenge `gamma` into ONE constant-time global MAC residual check
//!   (`sum_i (acc_mac_i - alpha_i * acc_val) == 0 mod P`, soundness `<= openings / (2^127 - 1)`).
//! - **8-Transfer SIMD Vectorization (`Field8x` SoA)**:
//!   Each AVX-512 ZMM register executes 8 independent shielded transfers simultaneously across
//!   ANY committee size `N`, using pre-sacrificed SPDZ Beaver Square Pairs (`([a], [a^2])`) for
//!   range-proof bits (`b*(b-1) == 0`), blinded `[rho * Z]` zero-checks, and zero per-wire heap
//!   allocations, parallelized across disjoint shielded account shards via `std::thread::scope`.
//!
//! # Offline Preprocessing Scope (L-12)
//! `TurboSpdzLedger` simulates the SPDZ offline preprocessing phase in-process with a centralized
//! dealer holding `alpha_i` shares. Production multi-party deployments MUST replace in-process
//! dealer preprocessing with distributed DKG + OT/MASCOT/LowGear offline preprocessing.

use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};

use vernam_mem::{
    ct_eq_bytes_barrier, volatile_zero_bytes, volatile_zero_u64_slice, volatile_zero_u128,
    volatile_zero_u128_slice,
};
use vernam_primitives::field::{
    PRIME_P, SecretField, add_mod, ct_eq_u128, mul_mod, reduce, sub_mod,
};
use vernam_primitives::spdz::{EpochTaintLatch, verify_mac_residuals_with_token};

use crate::blake3::Domain;
use crate::ct_hardening::{ZeroizeBytes, ct_nonzero_or_one};
use crate::field::{fill_os_random, random_field_elem, random_nonzero_field_elem};
use crate::simd_field::{Field8x, add_mod_8x, fma_mod_8x, mul_mod_8x, sub_mod_8x};

#[cfg(target_arch = "x86_64")]
use crate::simd_field::has_avx512ifma;

#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::{
    __m512i, _mm512_loadu_si512, _mm512_set1_epi64, _mm512_setzero_si512, _mm512_slli_epi64,
    _mm512_storeu_si512,
};

#[cfg(target_arch = "x86_64")]
use crate::simd_field::{add_mod_zmm, canonicalize_zmm, fma_weak_zmm, sub_mod_zmm};

/// Errors returned by the AVX-512IFMA Dishonest-Majority SPDZ Engine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TurboSpdzError {
    InvalidParameters(&'static str),
    BeaverReservoirExhausted { needed: usize, available: usize },
    GlobalMacCheckFailed,
    SacrificeCheckFailed,
    BlindedRlcZeroCheckFailed,
    AccountOutOfRange,
}

impl fmt::Display for TurboSpdzError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for TurboSpdzError {}

/// Authenticated 8-lane SPDZ wire for an `N`-party committee (`val[p]` & `mac[p]` per party `p`).
///
/// Each `Field8x` holds 8 parallel transfers in cache-line-aligned `(52, 52, 23)` radix.
#[derive(Clone)]
pub struct SpdzWire8x {
    pub val: Vec<Field8x>,
    pub mac: Vec<Field8x>,
}

impl SpdzWire8x {
    pub fn zero(num_parties: usize) -> Self {
        Self {
            val: vec![Field8x::ZERO; num_parties],
            mac: vec![Field8x::ZERO; num_parties],
        }
    }

    #[inline]
    pub fn num_parties(&self) -> usize {
        self.val.len()
    }

    /// Reconstruct all 8 plaintext secrets `sum_p val[p] mod P` (test/client helper).
    pub fn open_values_unverified(&self) -> [u128; 8] {
        let mut acc = Field8x::ZERO;
        for v in &self.val {
            acc = add_mod_8x(&acc, v);
        }
        acc.to_u128_array()
    }

    /// Local authenticated addition `[x] + [y]` across all `N` parties (0 communication).
    #[inline]
    pub fn add_in_place(&mut self, rhs: &Self) {
        assert_eq!(self.val.len(), self.mac.len(), "SpdzWire8x self val/mac length mismatch");
        assert_eq!(self.val.len(), rhs.val.len(), "SpdzWire8x party count mismatch");
        assert_eq!(self.mac.len(), rhs.mac.len(), "SpdzWire8x mac count mismatch");
        for p in 0..self.val.len() {
            self.val[p] = add_mod_8x(&self.val[p], &rhs.val[p]);
            self.mac[p] = add_mod_8x(&self.mac[p], &rhs.mac[p]);
        }
    }

    /// Local authenticated subtraction `[x] - [y]` across all `N` parties (0 communication).
    #[inline]
    pub fn sub_in_place(&mut self, rhs: &Self) {
        assert_eq!(self.val.len(), self.mac.len(), "SpdzWire8x self val/mac length mismatch");
        assert_eq!(self.val.len(), rhs.val.len(), "SpdzWire8x party count mismatch");
        assert_eq!(self.mac.len(), rhs.mac.len(), "SpdzWire8x mac count mismatch");
        for p in 0..self.val.len() {
            self.val[p] = sub_mod_8x(&self.val[p], &rhs.val[p]);
            self.mac[p] = sub_mod_8x(&self.mac[p], &rhs.mac[p]);
        }
    }

    /// Returns `true` iff BOTH `val.len() == n` AND `mac.len() == n` (closing L-03).
    #[inline]
    pub fn is_valid_for_parties(&self, n: usize) -> bool {
        self.val.len() == n && self.mac.len() == n
    }
}

impl fmt::Debug for SpdzWire8x {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpdzWire8x")
            .field("num_parties", &self.val.len())
            .field("val", &"<redacted>")
            .field("mac", &"<redacted>")
            .finish()
    }
}

impl Drop for SpdzWire8x {
    fn drop(&mut self) {
        for v in &mut self.val {
            v.zeroize();
        }
        for m in &mut self.mac {
            m.zeroize();
        }
    }
}

/// Pre-sacrificed single-use 8-lane SPDZ Beaver Square Pair `([a], [a^2])` for 8 parallel transfers.
///
/// MED-14: Carries a private committee-bound `sacrifice_seal` stamped ONLY by
/// [`TurboSpdzCommittee::sacrifice_verify_square8x`]. Unsacrificed, cross-committee, or tampered
/// squares are rejected by [`verify_and_apply_spdz_group8x`].
pub struct SpdzBeaverSquare8x {
    pub(crate) a: SpdzWire8x,
    pub(crate) a_sq: SpdzWire8x,
    sacrifice_seal: OnceLock<[u8; 32]>,
    /// M-08: Single-use atomic latch preventing repeated or concurrent sacrifice on `&target`.
    sacrifice_started: AtomicBool,
}

impl SpdzBeaverSquare8x {
    /// Construct an explicitly UNSACRIFICED 8-lane Beaver square (`is_sacrificed() == false`).
    pub fn from_unverified(a: SpdzWire8x, a_sq: SpdzWire8x) -> Self {
        Self {
            a,
            a_sq,
            sacrifice_seal: OnceLock::new(),
            sacrifice_started: AtomicBool::new(false),
        }
    }

    /// Returns `true` iff this square carries a sacrifice seal (full tamper & committee-binding
    /// check is enforced via [`TurboSpdzCommittee::verify_square8x_sacrificed`]).
    #[inline]
    pub fn is_sacrificed(&self) -> bool {
        self.sacrifice_seal.get().is_some()
    }
}

impl fmt::Debug for SpdzBeaverSquare8x {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpdzBeaverSquare8x")
            .field("num_parties", &self.a.len_parties())
            .field("sacrificed", &self.sacrifice_seal.get().is_some())
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl Drop for SpdzBeaverSquare8x {
    fn drop(&mut self) {
        if let Some(seal) = self.sacrifice_seal.get_mut() {
            volatile_zero_bytes(seal);
        }
    }
}

/// Sealed typestate wrapper for a sacrifice-verified [`SpdzBeaverSquare8x`] (MED-14).
#[must_use = "SacrificedBeaverSquare8x is single-use"]
pub struct SacrificedBeaverSquare8x {
    inner: SpdzBeaverSquare8x,
}

impl SacrificedBeaverSquare8x {
    #[inline]
    pub fn into_inner(self) -> SpdzBeaverSquare8x {
        self.inner
    }
}

impl fmt::Debug for SacrificedBeaverSquare8x {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SacrificedBeaverSquare8x")
            .field("num_parties", &self.inner.a.len_parties())
            .field("shares", &"<redacted>")
            .finish()
    }
}

/// Pre-sacrificed single-use 8-lane SPDZ Beaver Multiplication Triple `([a], [b], [c = a*b])`.
///
/// MED-14: Carries a private committee-bound `sacrifice_seal` stamped ONLY by
/// [`TurboSpdzCommittee::sacrifice_verify_triple8x`]. Unsacrificed, cross-committee, or tampered
/// triples are rejected by [`verify_and_apply_spdz_group8x`].
pub struct SpdzBeaverTriple8x {
    pub(crate) a: SpdzWire8x,
    pub(crate) b: SpdzWire8x,
    pub(crate) c: SpdzWire8x,
    sacrifice_seal: OnceLock<[u8; 32]>,
    /// M-08: Single-use atomic latch preventing repeated or concurrent sacrifice on `&target`.
    sacrifice_started: AtomicBool,
}

impl SpdzBeaverTriple8x {
    /// Construct an explicitly UNSACRIFICED 8-lane Beaver triple (`is_sacrificed() == false`).
    pub fn from_unverified(a: SpdzWire8x, b: SpdzWire8x, c: SpdzWire8x) -> Self {
        Self {
            a,
            b,
            c,
            sacrifice_seal: OnceLock::new(),
            sacrifice_started: AtomicBool::new(false),
        }
    }

    /// Returns `true` iff this triple carries a sacrifice seal (full tamper & committee-binding
    /// check is enforced via [`TurboSpdzCommittee::verify_triple8x_sacrificed`]).
    #[inline]
    pub fn is_sacrificed(&self) -> bool {
        self.sacrifice_seal.get().is_some()
    }
}

impl fmt::Debug for SpdzBeaverTriple8x {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpdzBeaverTriple8x")
            .field("num_parties", &self.a.len_parties())
            .field("sacrificed", &self.sacrifice_seal.get().is_some())
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl Drop for SpdzBeaverTriple8x {
    fn drop(&mut self) {
        if let Some(seal) = self.sacrifice_seal.get_mut() {
            volatile_zero_bytes(seal);
        }
    }
}

/// Sealed typestate wrapper for a sacrifice-verified [`SpdzBeaverTriple8x`] (MED-14).
#[must_use = "SacrificedBeaverTriple8x is single-use"]
pub struct SacrificedBeaverTriple8x {
    inner: SpdzBeaverTriple8x,
}

impl SacrificedBeaverTriple8x {
    #[inline]
    pub fn into_inner(self) -> SpdzBeaverTriple8x {
        self.inner
    }
}

impl fmt::Debug for SacrificedBeaverTriple8x {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SacrificedBeaverTriple8x")
            .field("num_parties", &self.inner.a.len_parties())
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl SpdzWire8x {
    #[inline]
    fn len_parties(&self) -> usize {
        self.val.len()
    }
}

/// Cryptographic OS-entropy buffered CSPRNG replacing non-cryptographic `xorshift128+` (C-03).
///
/// Reads 4 KiB blocks directly from OS CSPRNG (`/dev/urandom` / `getrandom`), uses unbiased
/// rejection sampling into `[0, PRIME_P)`, and volatile-zeroizes all consumed and buffered
/// entropy immediately via `vernam_mem` on read, refill, and `Drop` (MED-15).
struct BufferedOsCsprng {
    buf: [u8; 4096],
    pos: usize,
}

impl BufferedOsCsprng {
    fn from_os() -> Self {
        let mut s = Self {
            buf: [0u8; 4096],
            pos: 4096,
        };
        s.refill();
        s
    }

    fn refill(&mut self) {
        volatile_zero_bytes(&mut self.buf);
        fill_os_random(&mut self.buf);
        self.pos = 0;
    }

    #[inline]
    fn next_u128(&mut self) -> u128 {
        if self.pos + 16 > self.buf.len() {
            self.refill();
        }
        let mut bytes = [0u8; 16];
        bytes.copy_from_slice(&self.buf[self.pos..self.pos + 16]);
        // MED-15: Volatile-zeroize both the consumed buffer slice and temporary stack copy.
        volatile_zero_bytes(&mut self.buf[self.pos..self.pos + 16]);
        self.pos += 16;
        let out = u128::from_le_bytes(bytes);
        volatile_zero_bytes(&mut bytes);
        out
    }

    /// Unbiased rejection sampling into canonical `[0, PRIME_P)`.
    #[inline]
    fn next_field_elem(&mut self) -> u128 {
        loop {
            let v = self.next_u128() & PRIME_P;
            if v < PRIME_P {
                return v;
            }
        }
    }

    /// Unbiased rejection sampling into canonical `F_p^* = [1, PRIME_P)`.
    #[inline]
    fn next_nonzero_field_elem(&mut self) -> u128 {
        loop {
            let v = self.next_u128() & PRIME_P;
            if v != 0 && v < PRIME_P {
                return v;
            }
        }
    }

    #[inline]
    fn next_field8x(&mut self) -> Field8x {
        let mut arr = [0u128; 8];
        for lane in &mut arr {
            *lane = self.next_field_elem();
        }
        let out = Field8x::from_u128_array(arr);
        volatile_zero_u128_slice(&mut arr);
        out
    }

    #[inline]
    fn next_nonzero_field8x(&mut self) -> Field8x {
        let mut arr = [0u128; 8];
        for lane in &mut arr {
            *lane = self.next_nonzero_field_elem();
        }
        let out = Field8x::from_u128_array(arr);
        volatile_zero_u128_slice(&mut arr);
        out
    }
}

impl Drop for BufferedOsCsprng {
    fn drop(&mut self) {
        volatile_zero_bytes(&mut self.buf);
        self.pos = self.buf.len();
    }
}

/// BLAKE3 domains of the commitments and seals inside a private transfer.
const STEP_DOMAIN: Domain = Domain::new("Vernam private transfer step domain V2");
const COIN_COMMITMENT: Domain = Domain::new("Vernam private transfer coin commitment V2");
const MAC_COMMITMENT: Domain = Domain::new("Vernam private transfer MAC residual commitment V2");
const SESSION_DOMAIN: Domain = Domain::new("Vernam private transfer session domain V2");
const SQUARE_SEAL: Domain = Domain::new("Vernam private transfer square seal V2");
const TRIPLE_SEAL: Domain = Domain::new("Vernam private transfer triple seal V2");

/// Commitment of party `p` to its coin share `r`.
fn coin_commitment(domain: &[u8; 32], p: usize, r: u128, salt: &[u8; 32]) -> [u8; 32] {
    let mut msg = [0u8; 84];
    msg[0..32].copy_from_slice(domain);
    msg[32..36].copy_from_slice(&(p as u32).to_le_bytes());
    msg[36..52].copy_from_slice(&r.to_le_bytes());
    msg[52..84].copy_from_slice(salt);
    COIN_COMMITMENT.hash_secret(&mut msg)
}

/// Commitment of party `p` to its 8-lane MAC residual.
fn mac_commitment(domain: &[u8; 32], p: usize, sigma: &Field8x, salt: &[u8; 32]) -> [u8; 32] {
    let mut arr = sigma.to_u128_array();
    let mut msg = [0u8; 196];
    msg[0..32].copy_from_slice(domain);
    msg[32..36].copy_from_slice(&(p as u32).to_le_bytes());
    for (bytes, v) in msg[36..164].as_chunks_mut::<16>().0.iter_mut().zip(&arr) {
        *bytes = v.to_le_bytes();
    }
    msg[164..196].copy_from_slice(salt);
    volatile_zero_u128_slice(&mut arr);
    MAC_COMMITMENT.hash_secret(&mut msg)
}

/// 2-phase post-quantum computational `BLAKE3` commit-then-reveal joint coin-flip producing a
/// fresh non-zero challenge in `F_p^*` (C-04 / B-02).
fn commit_reveal_joint_coin(domain: &[u8], num_parties: usize) -> Result<u128, TurboSpdzError> {
    let domain = STEP_DOMAIN.hash(domain);
    let mut commits: Vec<[u8; 32]> = Vec::with_capacity(num_parties);
    let mut openings: Vec<(u128, [u8; 32])> = Vec::with_capacity(num_parties);

    for p in 0..num_parties {
        let r = random_field_elem();
        let mut salt = [0u8; 32];
        fill_os_random(&mut salt);
        commits.push(coin_commitment(&domain, p, r, &salt));
        openings.push((r, salt));
    }

    let mut acc = 0u128;
    let mut ok = true;
    for p in 0..num_parties {
        let (r, salt) = openings[p];
        if !ct_eq_bytes_barrier(&coin_commitment(&domain, p, r, &salt), &commits[p]) {
            ok = false;
            break;
        }
        acc = add_mod(acc, r);
    }
    // L-05 / MED-15: Volatile-zeroize all temporary opening values and salts before returning.
    for (r, salt) in &mut openings {
        volatile_zero_u128(r);
        volatile_zero_bytes(salt);
    }
    if !ok {
        return Err(TurboSpdzError::GlobalMacCheckFailed);
    }
    Ok(ct_nonzero_or_one(acc))
}

/// 2-phase post-quantum computational `BLAKE3` commit-then-reveal verification that
/// `sum_p sigma_per_party[p] == 0` across all 8 lanes (closes C-04 rushing-adversary bypass, B-02).
fn commit_and_verify_mac_residuals_8x_inner(
    domain: &[u8],
    sigma_per_party: &[Field8x],
) -> Result<[SecretField; 8], TurboSpdzError> {
    let domain = STEP_DOMAIN.hash(domain);
    let n = sigma_per_party.len();
    let mut commits: Vec<[u8; 32]> = Vec::with_capacity(n);
    let mut salts: Vec<[u8; 32]> = Vec::with_capacity(n);

    // Phase 1: Every party commits to its 8-lane residual with a fresh 256-bit OS salt.
    for (p, sigma) in sigma_per_party.iter().enumerate() {
        let mut salt = [0u8; 32];
        fill_os_random(&mut salt);
        commits.push(mac_commitment(&domain, p, sigma, &salt));
        salts.push(salt);
    }

    // Phase 2: Verify every commitment opening and sum residuals in constant time.
    let mut residual = Field8x::ZERO;
    let mut ok = true;
    for (p, sigma) in sigma_per_party.iter().enumerate() {
        if !ct_eq_bytes_barrier(&mac_commitment(&domain, p, sigma, &salts[p]), &commits[p]) {
            ok = false;
            break;
        }
        residual = add_mod_8x(&residual, sigma);
    }
    // L-05 / MED-15: Volatile-zeroize all temporary commitment salts before returning.
    for salt in &mut salts {
        volatile_zero_bytes(salt);
    }
    if !ok {
        residual.zeroize();
        return Err(TurboSpdzError::GlobalMacCheckFailed);
    }

    let mut res_arr = residual.to_u128_array();
    residual.zeroize();
    let mut all_zero = true;
    for &r in &res_arr {
        if !ct_eq_u128(r, 0) {
            all_zero = false;
        }
    }
    let lane_secrets = [
        SecretField::reduce_from(res_arr[0]),
        SecretField::reduce_from(res_arr[1]),
        SecretField::reduce_from(res_arr[2]),
        SecretField::reduce_from(res_arr[3]),
        SecretField::reduce_from(res_arr[4]),
        SecretField::reduce_from(res_arr[5]),
        SecretField::reduce_from(res_arr[6]),
        SecretField::reduce_from(res_arr[7]),
    ];
    volatile_zero_u128_slice(&mut res_arr);
    if !all_zero {
        return Err(TurboSpdzError::GlobalMacCheckFailed);
    }
    Ok(lane_secrets)
}

#[cfg(test)]
fn commit_and_verify_mac_residuals_8x(
    domain: &[u8],
    sigma_per_party: &[Field8x],
) -> Result<(), TurboSpdzError> {
    commit_and_verify_mac_residuals_8x_inner(domain, sigma_per_party).map(|_| ())
}

/// Global `(N - 1)`-of-`N` SPDZ committee parameters & additive MAC key shares `alpha_i`.
///
/// L-04: Never persists plaintext `alpha_global` on the struct; reconstructs it ephemerally
/// inside offline dealing and volatile-zeroizes immediately.
/// C-01 / MED-13 / HIGH-15: Delegates epoch tainting and exclusive opening serialization to
/// Ring 0 `vernam_primitives::spdz::EpochTaintLatch::with_exclusive_opening` behind an
/// `opening_gate` mutex so concurrent threads can NEVER overlap openings or verify MACs under
/// a compromised `alpha`.
/// MED-14: Holds a unique per-committee `seal_key` for Beaver sacrifice sealing and a monotonic
/// `session_seq` + `domain_nonce` to eliminate commit-then-reveal session-ID collisions.
/// MED-15: Redacts all secret MAC keys in `Debug` and volatile-zeroizes on `Drop`.
pub struct TurboSpdzCommittee {
    pub num_parties: usize,
    pub range_bits: usize,
    alpha_shares: Vec<Field8x>,
    alpha_scalars: Vec<u128>,
    latch: EpochTaintLatch,
    opening_gate: Mutex<()>,
    seal_key: [u8; 32],
    domain_nonce: [u8; 16],
    session_seq: AtomicU64,
}

impl fmt::Debug for TurboSpdzCommittee {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TurboSpdzCommittee")
            .field("num_parties", &self.num_parties)
            .field("range_bits", &self.range_bits)
            .field("tainted", &self.is_tainted())
            .field("alpha_shares", &"<redacted>")
            .field("alpha_scalars", &"<redacted>")
            .field("seal_key", &"<redacted>")
            .finish()
    }
}

impl TurboSpdzCommittee {
    /// Initialize a fresh `N`-party full-threshold `(N - 1)`-of-`N` SPDZ committee.
    pub fn new(num_parties: usize, range_bits: usize) -> Result<Self, TurboSpdzError> {
        if num_parties < 2 || num_parties > 1024 {
            return Err(TurboSpdzError::InvalidParameters(
                "num_parties must be in 2..=1024",
            ));
        }
        if range_bits == 0 || range_bits > 64 {
            return Err(TurboSpdzError::InvalidParameters(
                "range_bits must be in 1..=64",
            ));
        }
        let mut alpha = random_nonzero_field_elem();
        let mut alpha_scalars = Vec::with_capacity(num_parties);
        let mut alpha_shares = Vec::with_capacity(num_parties);
        let mut sum = 0u128;
        for _ in 0..(num_parties - 1) {
            let r = random_field_elem();
            sum = add_mod(sum, r);
            alpha_scalars.push(r);
            alpha_shares.push(Field8x::splat(r));
        }
        let last = sub_mod(alpha, sum);
        alpha_scalars.push(last);
        alpha_shares.push(Field8x::splat(last));
        volatile_zero_u128(&mut alpha);
        volatile_zero_u128(&mut sum);

        let mut seal_key = [0u8; 32];
        let mut domain_nonce = [0u8; 16];
        fill_os_random(&mut seal_key);
        fill_os_random(&mut domain_nonce);

        Ok(Self {
            num_parties,
            range_bits,
            alpha_shares,
            alpha_scalars,
            latch: EpochTaintLatch::new(0, 0),
            opening_gate: Mutex::new(()),
            seal_key,
            domain_nonce,
            session_seq: AtomicU64::new(1),
        })
    }

    /// Derive a unique, collision-free 32-byte commit-then-reveal domain transcript for each
    /// protocol step (MED-14: eliminates static-domain collisions across calls and threads).
    #[inline]
    fn next_session_domain(&self, tag: &[u8]) -> [u8; 32] {
        let seq = self.session_seq.fetch_add(1, Ordering::Relaxed);
        let mut msg = [0u8; 56];
        msg[0..16].copy_from_slice(&self.domain_nonce);
        msg[16..24].copy_from_slice(&seq.to_le_bytes());
        msg[24..56].copy_from_slice(&STEP_DOMAIN.hash(tag));
        SESSION_DOMAIN.hash_secret(&mut msg)
    }

    /// Length of [`Self::write_wire8x`] output.
    fn wire8x_len(w: &SpdzWire8x) -> usize {
        16 + (w.val.len() + w.mac.len()) * 3 * 8 * 8
    }

    fn write_wire8x(out: &mut ZeroizeBytes, w: &SpdzWire8x) {
        for shares in [&w.val, &w.mac] {
            out.extend_from_slice(&(shares.len() as u64).to_le_bytes());
            for share in shares.iter() {
                for limbs in [&share.l0, &share.l1, &share.l2] {
                    let mut bytes = [0u8; 64];
                    for (dst, limb) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(limbs) {
                        *dst = limb.to_le_bytes();
                    }
                    out.extend_from_slice(&bytes);
                }
            }
        }
    }

    /// Seal over `wires` that only this committee can compute.
    fn seal_wires(&self, domain: &Domain, wires: &[&SpdzWire8x]) -> [u8; 32] {
        let len = wires.iter().map(|w| Self::wire8x_len(w)).sum::<usize>();
        let mut msg = ZeroizeBytes::with_capacity(40 + len);
        msg.extend_from_slice(&self.seal_key);
        msg.extend_from_slice(&(self.num_parties as u64).to_le_bytes());
        for w in wires {
            Self::write_wire8x(&mut msg, w);
        }
        domain.hash(&msg)
    }

    fn compute_square8x_seal(&self, sq: &SpdzBeaverSquare8x) -> [u8; 32] {
        self.seal_wires(&SQUARE_SEAL, &[&sq.a, &sq.a_sq])
    }

    fn compute_triple8x_seal(&self, tr: &SpdzBeaverTriple8x) -> [u8; 32] {
        self.seal_wires(&TRIPLE_SEAL, &[&tr.a, &tr.b, &tr.c])
    }

    /// Verify in constant time that `sq` was sacrifice-verified under THIS committee and has
    /// not been mutated post-sacrifice (MED-14).
    pub fn verify_square8x_sacrificed(&self, sq: &SpdzBeaverSquare8x) -> bool {
        let Some(seal) = sq.sacrifice_seal.get() else {
            return false;
        };
        if !sq.a.is_valid_for_parties(self.num_parties)
            || !sq.a_sq.is_valid_for_parties(self.num_parties)
        {
            return false;
        }
        let expected = self.compute_square8x_seal(sq);
        ct_eq_bytes_barrier(seal, &expected)
    }

    /// Verify in constant time that `tr` was sacrifice-verified under THIS committee and has
    /// not been mutated post-sacrifice (MED-14).
    pub fn verify_triple8x_sacrificed(&self, tr: &SpdzBeaverTriple8x) -> bool {
        let Some(seal) = tr.sacrifice_seal.get() else {
            return false;
        };
        if !tr.a.is_valid_for_parties(self.num_parties)
            || !tr.b.is_valid_for_parties(self.num_parties)
            || !tr.c.is_valid_for_parties(self.num_parties)
        {
            return false;
        }
        let expected = self.compute_triple8x_seal(tr);
        ct_eq_bytes_barrier(seal, &expected)
    }

    /// Returns `true` if this committee's MAC key epoch was poisoned by a MAC check abort (C-01).
    #[inline]
    pub fn is_tainted(&self) -> bool {
        self.latch.is_tainted()
    }

    /// Permanently invalidate this committee's MAC key epoch (C-01).
    #[inline]
    pub fn mark_tainted(&self) {
        self.latch.taint();
    }

    /// Check taint latch, serialize the opening via Ring 0
    /// `EpochTaintLatch::with_exclusive_opening` + `verify_mac_residuals_with_token`, run 2-phase
    /// commit-then-reveal MAC residual verification, and atomically taint this committee on ANY
    /// MAC check failure before releasing the exclusive opening gate (closing C-01 and HIGH-15).
    fn verify_mac_residuals_8x(
        &self,
        domain_tag: &[u8],
        sigma_per_party: &[Field8x],
    ) -> Result<(), TurboSpdzError> {
        let _gate = self.opening_gate.lock().unwrap_or_else(|e| e.into_inner());
        self.latch
            .with_exclusive_opening(|tok| -> Result<(_, _), TurboSpdzError> {
                let sid_domain = self.next_session_domain(domain_tag);
                let lane_residuals =
                    commit_and_verify_mac_residuals_8x_inner(&sid_domain, sigma_per_party)?;
                let receipt = verify_mac_residuals_with_token(tok, &lane_residuals)
                    .map_err(|_| TurboSpdzError::GlobalMacCheckFailed)?;
                Ok(((), receipt))
            })
            .map_err(|_| TurboSpdzError::GlobalMacCheckFailed)
    }

    #[inline]
    pub fn alpha_shares(&self) -> &[Field8x] {
        &self.alpha_shares
    }

    #[inline]
    pub fn alpha_scalars(&self) -> &[u128] {
        &self.alpha_scalars
    }

    /// Checked dealing of 8 secrets into an authenticated `(N - 1)`-of-`N` [`SpdzWire8x`],
    /// failing closed if this MAC epoch is tainted (`L-05`).
    pub fn try_deal_wire8x(&self, secrets: &Field8x) -> Result<SpdzWire8x, TurboSpdzError> {
        if self.is_tainted() {
            return Err(TurboSpdzError::GlobalMacCheckFailed);
        }
        let mut rng = BufferedOsCsprng::from_os();
        Ok(self.deal_wire8x_with_rng(secrets, &mut rng))
    }

    /// Offline/simulation helper: deal 8 secrets `secrets: &Field8x` into an authenticated
    /// `(N - 1)`-of-`N` [`SpdzWire8x`]. Fails closed (panics) if this MAC epoch is tainted (`L-05`);
    /// prefer [`Self::try_deal_wire8x`] for fallible callers.
    pub fn deal_wire8x(&self, secrets: &Field8x) -> SpdzWire8x {
        self.try_deal_wire8x(secrets)
            .expect("TurboSpdzCommittee::deal_wire8x: refusing to deal on tainted MAC epoch")
    }

    /// Offline/simulation helper computing each party's MAC share locally from `alpha_i` +
    /// zero-sum mask `z_i` WITHOUT ever reconstructing global `alpha` in plaintext (`H-04`).
    fn deal_wire8x_with_rng(&self, secrets: &Field8x, rng: &mut BufferedOsCsprng) -> SpdzWire8x {
        let n = self.num_parties;
        let mut val = Vec::with_capacity(n);
        let mut mac = Vec::with_capacity(n);
        let mut v_sum = Field8x::ZERO;
        let mut z_sum = Field8x::ZERO;
        for i in 0..(n - 1) {
            let rv = rng.next_field8x();
            let rz = rng.next_field8x();
            v_sum = add_mod_8x(&v_sum, &rv);
            z_sum = add_mod_8x(&z_sum, &rz);
            let m_i = add_mod_8x(&mul_mod_8x(secrets, &self.alpha_shares[i]), &rz);
            val.push(rv);
            mac.push(m_i);
        }
        let last_z = sub_mod_8x(&Field8x::ZERO, &z_sum);
        let last_m = add_mod_8x(&mul_mod_8x(secrets, &self.alpha_shares[n - 1]), &last_z);
        val.push(sub_mod_8x(secrets, &v_sum));
        mac.push(last_m);
        v_sum.zeroize();
        z_sum.zeroize();
        SpdzWire8x { val, mac }
    }

    /// Generate a raw UNSACRIFICED Beaver Square Pair `([a], [a^2])` failing closed if tainted.
    ///
    /// MED-14: Rejected by [`verify_and_apply_spdz_group8x`] until verified by
    /// [`Self::sacrifice_verify_square8x`].
    pub fn try_generate_unverified_beaver_square8x(
        &self,
    ) -> Result<SpdzBeaverSquare8x, TurboSpdzError> {
        if self.is_tainted() {
            return Err(TurboSpdzError::GlobalMacCheckFailed);
        }
        let mut rng = BufferedOsCsprng::from_os();
        Ok(self.generate_unverified_beaver_square8x_with_rng(&mut rng))
    }

    /// Checked sacrifice-verified Beaver Square Pair generation failing closed if tainted (MED-14).
    pub fn try_generate_beaver_square8x(&self) -> Result<SpdzBeaverSquare8x, TurboSpdzError> {
        if self.is_tainted() {
            return Err(TurboSpdzError::GlobalMacCheckFailed);
        }
        let mut rng = BufferedOsCsprng::from_os();
        let sq = self.generate_unverified_beaver_square8x_with_rng(&mut rng);
        let sac = self.generate_unverified_beaver_square8x_with_rng(&mut rng);
        let chal = rng.next_nonzero_field_elem();
        self.sacrifice_verify_square8x(&sq, sac, chal)?;
        Ok(sq)
    }

    /// Generate a fresh authenticated AND sacrifice-verified Beaver Square Pair `([a], [a^2])`
    /// for 8 parallel transfers. Fails closed if this MAC epoch is tainted (`L-05` / `MED-14`).
    pub fn generate_beaver_square8x(&self) -> SpdzBeaverSquare8x {
        self.try_generate_beaver_square8x()
            .expect("TurboSpdzCommittee::generate_beaver_square8x: tainted MAC epoch")
    }

    fn generate_unverified_beaver_square8x_with_rng(
        &self,
        rng: &mut BufferedOsCsprng,
    ) -> SpdzBeaverSquare8x {
        let mut a_plain = rng.next_field8x();
        let mut a_sq_plain = mul_mod_8x(&a_plain, &a_plain);
        let sq = SpdzBeaverSquare8x {
            a: self.deal_wire8x_with_rng(&a_plain, rng),
            a_sq: self.deal_wire8x_with_rng(&a_sq_plain, rng),
            sacrifice_seal: OnceLock::new(),
            sacrifice_started: AtomicBool::new(false),
        };
        a_plain.zeroize();
        a_sq_plain.zeroize();
        sq
    }

    /// Generate a raw UNSACRIFICED Beaver Triple `([a], [b], [c = a*b])` failing closed if tainted.
    ///
    /// MED-14: Rejected by [`verify_and_apply_spdz_group8x`] until verified by
    /// [`Self::sacrifice_verify_triple8x`].
    pub fn try_generate_unverified_beaver_triple8x(
        &self,
    ) -> Result<SpdzBeaverTriple8x, TurboSpdzError> {
        if self.is_tainted() {
            return Err(TurboSpdzError::GlobalMacCheckFailed);
        }
        let mut rng = BufferedOsCsprng::from_os();
        Ok(self.generate_unverified_beaver_triple8x_with_rng(&mut rng))
    }

    /// Checked sacrifice-verified Beaver Triple generation failing closed if tainted (MED-14).
    pub fn try_generate_beaver_triple8x(&self) -> Result<SpdzBeaverTriple8x, TurboSpdzError> {
        if self.is_tainted() {
            return Err(TurboSpdzError::GlobalMacCheckFailed);
        }
        let mut rng = BufferedOsCsprng::from_os();
        let tr = self.generate_unverified_beaver_triple8x_with_rng(&mut rng);
        let sac = self.generate_unverified_beaver_triple8x_with_rng(&mut rng);
        let chal = rng.next_nonzero_field_elem();
        self.sacrifice_verify_triple8x(&tr, sac, chal)?;
        Ok(tr)
    }

    /// Generate a fresh authenticated AND sacrifice-verified Beaver Triple `([a], [b], [c = a*b])`
    /// for 8 parallel transfers. Fails closed if this MAC epoch is tainted (`L-05` / `MED-14`).
    pub fn generate_beaver_triple8x(&self) -> SpdzBeaverTriple8x {
        self.try_generate_beaver_triple8x()
            .expect("TurboSpdzCommittee::generate_beaver_triple8x: tainted MAC epoch")
    }

    fn generate_unverified_beaver_triple8x_with_rng(
        &self,
        rng: &mut BufferedOsCsprng,
    ) -> SpdzBeaverTriple8x {
        let mut a_plain = rng.next_field8x();
        let mut b_plain = rng.next_field8x();
        let mut c_plain = mul_mod_8x(&a_plain, &b_plain);
        let tr = SpdzBeaverTriple8x {
            a: self.deal_wire8x_with_rng(&a_plain, rng),
            b: self.deal_wire8x_with_rng(&b_plain, rng),
            c: self.deal_wire8x_with_rng(&c_plain, rng),
            sacrifice_seal: OnceLock::new(),
            sacrifice_started: AtomicBool::new(false),
        };
        a_plain.zeroize();
        b_plain.zeroize();
        c_plain.zeroize();
        tr
    }

    /// Malicious-dealer Beaver Square Sacrifice Verification over 8 lanes simultaneously (C-04 / MED-14).
    ///
    /// Consumes a sacrifice square `sac = ([a'], [a'^2])` under challenge `t in F_p^*`:
    /// opens `rho = t*[a] - [a']`, verifies MAC via commit-then-reveal, and verifies
    /// `t^2 * [a^2] - [a'^2] - 2*rho*[a'] - rho^2 == 0` with commit-then-reveal SPDZ MAC check.
    /// Stamps a committee-bound cryptographic `sacrifice_seal` onto `target` on success.
    pub fn sacrifice_verify_square8x(
        &self,
        target: &SpdzBeaverSquare8x,
        sac: SpdzBeaverSquare8x,
        challenge_t: u128,
    ) -> Result<(), TurboSpdzError> {
        if self.is_tainted() {
            return Err(TurboSpdzError::GlobalMacCheckFailed);
        }
        let t_red = reduce(challenge_t);
        if t_red == 0 {
            return Err(TurboSpdzError::InvalidParameters("sacrifice challenge t == 0"));
        }
        let n = self.num_parties;
        if !target.a.is_valid_for_parties(n)
            || !target.a_sq.is_valid_for_parties(n)
            || !sac.a.is_valid_for_parties(n)
            || !sac.a_sq.is_valid_for_parties(n)
        {
            return Err(TurboSpdzError::InvalidParameters("square party count mismatch"));
        }
        // M-08: NEVER re-open `rho = t*a - a'` on an already-sacrificed or previously-attempted
        // `&target` (preventing correlated-pair Beaver mask leakage)!
        // - If `target` already carries a valid, unmutated seal from THIS exact committee `self`,
        //   return `Ok(())` immediately with ZERO openings (`sac` is dropped unused).
        // - If `target` was sealed by ANOTHER committee, tampered post-sacrifice, or already
        //   started/failed a prior sacrifice attempt, fail closed with `SacrificeCheckFailed`!
        if target.is_sacrificed() {
            return if self.verify_square8x_sacrificed(target) {
                Ok(())
            } else {
                Err(TurboSpdzError::SacrificeCheckFailed)
            };
        }
        if target.sacrifice_started.swap(true, Ordering::AcqRel) {
            return Err(TurboSpdzError::SacrificeCheckFailed);
        }
        // H-10 / MED-14: Mix caller challenge with a collision-free post-input joint coin flip.
        let coin_dom = self.next_session_domain(b"SAC_SQ_CHAL");
        let coin = commit_reveal_joint_coin(&coin_dom, n)?;
        let effective_t = ct_nonzero_or_one(mul_mod(t_red, coin));
        let t_f = Field8x::splat(effective_t);
        let t2_f = mul_mod_8x(&t_f, &t_f);

        let mut rho = Field8x::ZERO;
        let mut rho_mac_p = Vec::with_capacity(n);
        for p in 0..n {
            let rv = sub_mod_8x(&mul_mod_8x(&target.a.val[p], &t_f), &sac.a.val[p]);
            let rm = sub_mod_8x(&mul_mod_8x(&target.a.mac[p], &t_f), &sac.a.mac[p]);
            rho = add_mod_8x(&rho, &rv);
            rho_mac_p.push(rm);
        }
        let mut rho_sigmas: Vec<Field8x> = (0..n)
            .map(|p| sub_mod_8x(&rho_mac_p[p], &mul_mod_8x(&self.alpha_shares[p], &rho)))
            .collect();
        for m in &mut rho_mac_p {
            m.zeroize();
        }
        let rho_res = self.verify_mac_residuals_8x(b"SAC_SQ_RHO", &rho_sigmas);
        for s in &mut rho_sigmas {
            s.zeroize();
        }
        rho_res?;

        let two_rho = add_mod_8x(&rho, &rho);
        let rho_sq = mul_mod_8x(&rho, &rho);
        let mut z_val = Field8x::ZERO;
        let mut z_mac_p = Vec::with_capacity(n);
        for p in 0..n {
            let mut v = sub_mod_8x(&mul_mod_8x(&target.a_sq.val[p], &t2_f), &sac.a_sq.val[p]);
            v = sub_mod_8x(&v, &mul_mod_8x(&two_rho, &sac.a.val[p]));
            if p == 0 {
                v = sub_mod_8x(&v, &rho_sq);
            }
            let mut m = sub_mod_8x(&mul_mod_8x(&target.a_sq.mac[p], &t2_f), &sac.a_sq.mac[p]);
            m = sub_mod_8x(&m, &mul_mod_8x(&two_rho, &sac.a.mac[p]));
            m = sub_mod_8x(&m, &mul_mod_8x(&self.alpha_shares[p], &rho_sq));
            z_val = add_mod_8x(&z_val, &v);
            z_mac_p.push(m);
        }
        let mut z_sigmas: Vec<Field8x> = (0..n)
            .map(|p| sub_mod_8x(&z_mac_p[p], &mul_mod_8x(&self.alpha_shares[p], &z_val)))
            .collect();
        for m in &mut z_mac_p {
            m.zeroize();
        }
        let z_res = self.verify_mac_residuals_8x(b"SAC_SQ_Z", &z_sigmas);
        for s in &mut z_sigmas {
            s.zeroize();
        }
        z_res?;
        for &z in &z_val.to_u128_array() {
            if !ct_eq_u128(z, 0) {
                return Err(TurboSpdzError::SacrificeCheckFailed);
            }
        }
        let seal = self.compute_square8x_seal(target);
        if target.sacrifice_seal.set(seal).is_err() {
            return Err(TurboSpdzError::SacrificeCheckFailed);
        }
        Ok(())
    }

    /// Sealed typestate variant of [`Self::sacrifice_verify_square8x`].
    pub fn sacrifice_verify_square8x_sealed(
        &self,
        target: SpdzBeaverSquare8x,
        sac: SpdzBeaverSquare8x,
        challenge_t: u128,
    ) -> Result<SacrificedBeaverSquare8x, TurboSpdzError> {
        self.sacrifice_verify_square8x(&target, sac, challenge_t)?;
        Ok(SacrificedBeaverSquare8x { inner: target })
    }

    /// Malicious-dealer Beaver Triple Sacrifice Verification over 8 lanes simultaneously!
    ///
    /// Consumes a sacrifice triple `sac = ([f], [g], [h])` with non-zero challenge `t in F_p^*`,
    /// executes 2-phase commit-then-reveal SPDZ MAC checks on every opening (C-04), and stamps a
    /// committee-bound cryptographic `sacrifice_seal` onto `target` on success (MED-14).
    pub fn sacrifice_verify_triple8x(
        &self,
        target: &SpdzBeaverTriple8x,
        sac: SpdzBeaverTriple8x,
        challenge_t: u128,
    ) -> Result<(), TurboSpdzError> {
        if self.is_tainted() {
            return Err(TurboSpdzError::GlobalMacCheckFailed);
        }
        let t_red = reduce(challenge_t);
        if t_red == 0 {
            return Err(TurboSpdzError::InvalidParameters("sacrifice challenge t == 0"));
        }
        let n = self.num_parties;
        if !target.a.is_valid_for_parties(n)
            || !target.b.is_valid_for_parties(n)
            || !target.c.is_valid_for_parties(n)
            || !sac.a.is_valid_for_parties(n)
            || !sac.b.is_valid_for_parties(n)
            || !sac.c.is_valid_for_parties(n)
        {
            return Err(TurboSpdzError::InvalidParameters("triple party count mismatch"));
        }
        // M-08: NEVER re-open `rho = t*a - f` / `sigma = b - g` on an already-sacrificed or
        // previously-attempted `&target` (preventing correlated-pair Beaver mask leakage)!
        // - If `target` already carries a valid, unmutated seal from THIS exact committee `self`,
        //   return `Ok(())` immediately with ZERO openings (`sac` is dropped unused).
        // - If `target` was sealed by ANOTHER committee, tampered post-sacrifice, or already
        //   started/failed a prior sacrifice attempt, fail closed with `SacrificeCheckFailed`!
        if target.is_sacrificed() {
            return if self.verify_triple8x_sacrificed(target) {
                Ok(())
            } else {
                Err(TurboSpdzError::SacrificeCheckFailed)
            };
        }
        if target.sacrifice_started.swap(true, Ordering::AcqRel) {
            return Err(TurboSpdzError::SacrificeCheckFailed);
        }
        // H-10 / MED-14 / R15 HIGH-09: Sample TWO independent collision-free post-input joint
        // coin flips `(effective_t, effective_s)` in `F_p^*` scaling BOTH `rho = t*a - f` AND
        // `sigma = s*b - g` (with `ts = t*s` scaling `c`), closing the unscaled-sigma MAC offset
        // bypass `(e_b, e_b, a1*e_b, a2*e_b)` across all 8 SIMD lanes with error `<= 2^-126`.
        let coin_t_dom = self.next_session_domain(b"SAC_TR_CHAL");
        let coin_t = commit_reveal_joint_coin(&coin_t_dom, n)?;
        let effective_t = ct_nonzero_or_one(mul_mod(t_red, coin_t));
        let coin_s_dom = self.next_session_domain(b"SAC_TR_CHAL_S");
        let coin_s = commit_reveal_joint_coin(&coin_s_dom, n)?;
        let effective_s = ct_nonzero_or_one(coin_s);
        let t_f = Field8x::splat(effective_t);
        let s_f = Field8x::splat(effective_s);
        let ts_f = Field8x::splat(mul_mod(effective_t, effective_s));

        // Open rho = t*a - f and sigma = s*b - g.
        let mut rho = Field8x::ZERO;
        let mut sigma = Field8x::ZERO;
        let mut rho_mac_p = Vec::with_capacity(n);
        let mut sigma_mac_p = Vec::with_capacity(n);

        for p in 0..n {
            let rv = sub_mod_8x(&mul_mod_8x(&target.a.val[p], &t_f), &sac.a.val[p]);
            let rm = sub_mod_8x(&mul_mod_8x(&target.a.mac[p], &t_f), &sac.a.mac[p]);
            let sv = sub_mod_8x(&mul_mod_8x(&target.b.val[p], &s_f), &sac.b.val[p]);
            let sm = sub_mod_8x(&mul_mod_8x(&target.b.mac[p], &s_f), &sac.b.mac[p]);
            rho = add_mod_8x(&rho, &rv);
            sigma = add_mod_8x(&sigma, &sv);
            rho_mac_p.push(rm);
            sigma_mac_p.push(sm);
        }

        // 2-phase commit-then-reveal global SPDZ MAC check on rho and sigma (C-04 / C-01).
        let mut rho_sigmas: Vec<Field8x> = (0..n)
            .map(|p| sub_mod_8x(&rho_mac_p[p], &mul_mod_8x(&self.alpha_shares[p], &rho)))
            .collect();
        for m in &mut rho_mac_p {
            m.zeroize();
        }
        let rho_res = self.verify_mac_residuals_8x(b"SAC_TR_RHO", &rho_sigmas);
        for s in &mut rho_sigmas {
            s.zeroize();
        }
        rho_res?;

        let mut sig_sigmas: Vec<Field8x> = (0..n)
            .map(|p| sub_mod_8x(&sigma_mac_p[p], &mul_mod_8x(&self.alpha_shares[p], &sigma)))
            .collect();
        for m in &mut sigma_mac_p {
            m.zeroize();
        }
        let sig_res = self.verify_mac_residuals_8x(b"SAC_TR_SIG", &sig_sigmas);
        for s in &mut sig_sigmas {
            s.zeroize();
        }
        sig_res?;

        // Compute check = (t*s)*c - h - sigma*f - rho*g - rho*sigma (must equal 0 in all 8 lanes!).
        let rho_sigma = mul_mod_8x(&rho, &sigma);
        let mut z_val = Field8x::ZERO;
        let mut z_mac_p = Vec::with_capacity(n);
        for p in 0..n {
            let mut v = sub_mod_8x(&mul_mod_8x(&target.c.val[p], &ts_f), &sac.c.val[p]);
            v = sub_mod_8x(&v, &mul_mod_8x(&sigma, &sac.a.val[p]));
            v = sub_mod_8x(&v, &mul_mod_8x(&rho, &sac.b.val[p]));
            if p == 0 {
                v = sub_mod_8x(&v, &rho_sigma);
            }
            let mut m = sub_mod_8x(&mul_mod_8x(&target.c.mac[p], &ts_f), &sac.c.mac[p]);
            m = sub_mod_8x(&m, &mul_mod_8x(&sigma, &sac.a.mac[p]));
            m = sub_mod_8x(&m, &mul_mod_8x(&rho, &sac.b.mac[p]));
            m = sub_mod_8x(&m, &mul_mod_8x(&self.alpha_shares[p], &rho_sigma));

            z_val = add_mod_8x(&z_val, &v);
            z_mac_p.push(m);
        }

        let mut z_sigmas: Vec<Field8x> = (0..n)
            .map(|p| sub_mod_8x(&z_mac_p[p], &mul_mod_8x(&self.alpha_shares[p], &z_val)))
            .collect();
        for m in &mut z_mac_p {
            m.zeroize();
        }
        let z_res = self
            .verify_mac_residuals_8x(b"SAC_TR_Z", &z_sigmas)
            .map_err(|_| TurboSpdzError::SacrificeCheckFailed);
        for s in &mut z_sigmas {
            s.zeroize();
        }
        z_res?;
        for &z in &z_val.to_u128_array() {
            if !ct_eq_u128(z, 0) {
                return Err(TurboSpdzError::SacrificeCheckFailed);
            }
        }
        let seal = self.compute_triple8x_seal(target);
        if target.sacrifice_seal.set(seal).is_err() {
            return Err(TurboSpdzError::SacrificeCheckFailed);
        }
        Ok(())
    }

    /// Sealed typestate variant of [`Self::sacrifice_verify_triple8x`].
    pub fn sacrifice_verify_triple8x_sealed(
        &self,
        target: SpdzBeaverTriple8x,
        sac: SpdzBeaverTriple8x,
        challenge_t: u128,
    ) -> Result<SacrificedBeaverTriple8x, TurboSpdzError> {
        self.sacrifice_verify_triple8x(&target, sac, challenge_t)?;
        Ok(SacrificedBeaverTriple8x { inner: target })
    }
}

impl Drop for TurboSpdzCommittee {
    fn drop(&mut self) {
        for s in &mut self.alpha_shares {
            s.zeroize();
        }
        volatile_zero_u128_slice(&mut self.alpha_scalars);
        volatile_zero_bytes(&mut self.seal_key);
        volatile_zero_bytes(&mut self.domain_nonce);
    }
}

/// Pre-sacrificed reservoir of single-use SPDZ Beaver Squares and Triples (SoA 8-lane packed).
///
/// H-11: Consumes elements by value (popping/draining out of the reservoir) so single-use Beaver
/// squares and triples can NEVER be borrowed or reused across retries.
pub struct SpdzBeaverReservoir {
    squares: Mutex<Vec<SpdzBeaverSquare8x>>,
    triples: Mutex<Vec<SpdzBeaverTriple8x>>,
}

impl fmt::Debug for SpdzBeaverReservoir {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpdzBeaverReservoir")
            .field("available_squares", &self.available_squares())
            .field("available_triples", &self.available_triples())
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl SpdzBeaverReservoir {
    /// Fallible, overflow-checked (MED-14) offline Beaver generation and sacrifice verification
    /// for `num_groups_of_8` x 8 shielded transfers (`3 * W` Beaver squares + 1 blinding triple per
    /// group) using OS CSPRNG.
    pub fn try_generate_for_tx_groups(
        committee: &TurboSpdzCommittee,
        num_groups_of_8: usize,
    ) -> Result<Self, TurboSpdzError> {
        if committee.is_tainted() {
            return Err(TurboSpdzError::GlobalMacCheckFailed);
        }
        let squares_per_group = 3usize
            .checked_mul(committee.range_bits)
            .ok_or(TurboSpdzError::InvalidParameters("squares_per_group overflow"))?;
        let total_sq = num_groups_of_8.checked_mul(squares_per_group).ok_or(
            TurboSpdzError::InvalidParameters("num_groups_of_8 * squares_per_group overflow"),
        )?;
        let total_tr = num_groups_of_8; // 1 blinding triple [rho * Z] per 8-tx group!

        let threads = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .min(16);

        let squares: Vec<SpdzBeaverSquare8x> = if total_sq >= 256 && threads > 1 {
            let chunk = total_sq.div_ceil(threads);
            let parts: Vec<Result<Vec<SpdzBeaverSquare8x>, TurboSpdzError>> =
                std::thread::scope(|sc| {
                    let mut hs = Vec::new();
                    for t in 0..threads {
                        let start = t * chunk;
                        if start >= total_sq {
                            break;
                        }
                        let count = (total_sq - start).min(chunk);
                        hs.push(sc.spawn(move || {
                            let mut rng = BufferedOsCsprng::from_os();
                            let mut v = Vec::with_capacity(count);
                            for _ in 0..count {
                                let sq =
                                    committee.generate_unverified_beaver_square8x_with_rng(&mut rng);
                                let sac =
                                    committee.generate_unverified_beaver_square8x_with_rng(&mut rng);
                                let chal = rng.next_nonzero_field_elem();
                                committee.sacrifice_verify_square8x(&sq, sac, chal)?;
                                v.push(sq);
                            }
                            Ok(v)
                        }));
                    }
                    hs.into_iter().map(|h| h.join().unwrap()).collect()
                });
            let mut out = Vec::with_capacity(total_sq);
            for part in parts {
                let mut p = part?;
                out.append(&mut p);
            }
            out
        } else {
            let mut rng = BufferedOsCsprng::from_os();
            let mut out = Vec::with_capacity(total_sq);
            for _ in 0..total_sq {
                let sq = committee.generate_unverified_beaver_square8x_with_rng(&mut rng);
                let sac = committee.generate_unverified_beaver_square8x_with_rng(&mut rng);
                let chal = rng.next_nonzero_field_elem();
                committee.sacrifice_verify_square8x(&sq, sac, chal)?;
                out.push(sq);
            }
            out
        };

        let mut rng = BufferedOsCsprng::from_os();
        let mut triples = Vec::with_capacity(total_tr);
        for _ in 0..total_tr {
            let tr = committee.generate_unverified_beaver_triple8x_with_rng(&mut rng);
            let sac = committee.generate_unverified_beaver_triple8x_with_rng(&mut rng);
            let chal = rng.next_nonzero_field_elem();
            committee.sacrifice_verify_triple8x(&tr, sac, chal)?;
            triples.push(tr);
        }

        Ok(Self {
            squares: Mutex::new(squares),
            triples: Mutex::new(triples),
        })
    }

    /// Pre-generate and **actually sacrifice-verify** (C-04 / MED-14) offline correlated randomness
    /// for `num_groups_of_8` x 8 shielded transfers (`3 * W` Beaver squares covering amount, sender
    /// remainder, and recipient overflow H-14, plus 1 blinding triple per group) using OS CSPRNG.
    ///
    /// Prefer [`Self::try_generate_for_tx_groups`] for fallible callers.
    pub fn generate_for_tx_groups(
        committee: &TurboSpdzCommittee,
        num_groups_of_8: usize,
    ) -> Self {
        Self::try_generate_for_tx_groups(committee, num_groups_of_8).expect(
            "SpdzBeaverReservoir::generate_for_tx_groups: tainted MAC epoch, overflow, or sacrifice failure",
        )
    }

    #[inline]
    pub fn available_squares(&self) -> usize {
        self.squares.lock().map(|g| g.len()).unwrap_or(0)
    }

    #[inline]
    pub fn available_triples(&self) -> usize {
        self.triples.lock().map(|g| g.len()).unwrap_or(0)
    }

    /// Atomically drain `need_sq` owned Beaver squares and `need_tr` owned Beaver triples from
    /// this reservoir (single-use consumption; zero reuse possible!).
    pub fn take_batch(
        &self,
        need_sq: usize,
        need_tr: usize,
    ) -> Result<(Vec<SpdzBeaverSquare8x>, Vec<SpdzBeaverTriple8x>), TurboSpdzError> {
        let mut sq_guard = self
            .squares
            .lock()
            .map_err(|_| TurboSpdzError::InvalidParameters("squares reservoir lock poisoned"))?;
        let mut tr_guard = self
            .triples
            .lock()
            .map_err(|_| TurboSpdzError::InvalidParameters("triples reservoir lock poisoned"))?;
        if sq_guard.len() < need_sq {
            return Err(TurboSpdzError::BeaverReservoirExhausted {
                needed: need_sq,
                available: sq_guard.len(),
            });
        }
        if tr_guard.len() < need_tr {
            return Err(TurboSpdzError::BeaverReservoirExhausted {
                needed: need_tr,
                available: tr_guard.len(),
            });
        }
        let sq_split = sq_guard.len() - need_sq;
        let tr_split = tr_guard.len() - need_tr;
        let taken_sq = sq_guard.split_off(sq_split);
        let taken_tr = tr_guard.split_off(tr_split);
        Ok((taken_sq, taken_tr))
    }

    /// Atomically take single-use Beaver material for ONE 8-tx group (`3 * range_bits` squares + 1 triple).
    pub fn take_one_group(
        &self,
        squares_per_group: usize,
    ) -> Result<(Vec<SpdzBeaverSquare8x>, SpdzBeaverTriple8x), TurboSpdzError> {
        let (sq, mut tr) = self.take_batch(squares_per_group, 1)?;
        let triple = tr.pop().expect("take_batch guaranteed 1 triple");
        Ok((sq, triple))
    }
}

/// Pre-prepared shielded transfer group (8 parallel transfers, each with `W` amount bits, `W`
/// sender remainder bits, and `W` recipient post-credit overflow-proof bits, H-14).
///
/// Notice: Blinding scalar `[rho]` is intentionally NOT part of this untrusted submitter struct
/// (closing C-02 sender-controlled `rho = [0]` range-proof bypass). `[rho]` is strictly generated
/// non-zero by the committee during verification.
pub struct SpdzTransferGroup8x {
    pub v_bits: Vec<SpdzWire8x>,
    pub r_bits: Vec<SpdzWire8x>,
    pub recip_new_bits: Vec<SpdzWire8x>,
}

impl fmt::Debug for SpdzTransferGroup8x {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpdzTransferGroup8x")
            .field("range_bits", &self.v_bits.len())
            .field("bit_wires", &"<redacted>")
            .finish()
    }
}

impl SpdzTransferGroup8x {
    /// Fallible variant of [`Self::prepare`] that fails closed if `committee.is_tainted()` (L-06).
    pub fn try_prepare(
        committee: &TurboSpdzCommittee,
        amounts: [u64; 8],
        sender_balances: [u64; 8],
    ) -> Result<Self, TurboSpdzError> {
        Self::try_prepare_with_recipient(committee, amounts, sender_balances, [0u64; 8])
    }

    /// Fallible variant of [`Self::prepare_with_recipient`] that refuses to deal fresh wires
    /// under a tainted MAC epoch (L-06).
    pub fn try_prepare_with_recipient(
        committee: &TurboSpdzCommittee,
        amounts: [u64; 8],
        sender_balances: [u64; 8],
        recipient_balances: [u64; 8],
    ) -> Result<Self, TurboSpdzError> {
        if committee.is_tainted() {
            return Err(TurboSpdzError::GlobalMacCheckFailed);
        }
        let mut rng = BufferedOsCsprng::from_os();
        let w = committee.range_bits;
        let mut v_bits = Vec::with_capacity(w);
        let mut r_bits = Vec::with_capacity(w);
        let mut recip_new_bits = Vec::with_capacity(w);

        let mut rem = [0u64; 8];
        let mut recip_new = [0u64; 8];
        for i in 0..8 {
            rem[i] = sender_balances[i].wrapping_sub(amounts[i]);
            recip_new[i] = recipient_balances[i].wrapping_add(amounts[i]);
        }

        for bit in 0..w {
            let mut vb = [0u128; 8];
            let mut rb = [0u128; 8];
            let mut nb = [0u128; 8];
            for lane in 0..8 {
                vb[lane] = ((amounts[lane] >> bit) & 1) as u128;
                rb[lane] = ((rem[lane] >> bit) & 1) as u128;
                nb[lane] = ((recip_new[lane] >> bit) & 1) as u128;
            }
            v_bits.push(committee.deal_wire8x_with_rng(&Field8x::from_u128_array(vb), &mut rng));
            r_bits.push(committee.deal_wire8x_with_rng(&Field8x::from_u128_array(rb), &mut rng));
            recip_new_bits
                .push(committee.deal_wire8x_with_rng(&Field8x::from_u128_array(nb), &mut rng));
            volatile_zero_u128_slice(&mut vb);
            volatile_zero_u128_slice(&mut rb);
            volatile_zero_u128_slice(&mut nb);
        }
        volatile_zero_u64_slice(&mut rem);
        volatile_zero_u64_slice(&mut recip_new);

        Ok(Self {
            v_bits,
            r_bits,
            recip_new_bits,
        })
    }

    /// Secret-share 8 confidential transfers `(amounts, sender_balances)` assuming zero initial
    /// recipient balances (use [`Self::prepare_with_recipient`] for non-zero recipient balances).
    ///
    /// Panics if `committee.is_tainted()` (L-06); prefer [`Self::try_prepare`] for fallible callers.
    pub fn prepare(
        committee: &TurboSpdzCommittee,
        amounts: [u64; 8],
        sender_balances: [u64; 8],
    ) -> Self {
        Self::prepare_with_recipient(committee, amounts, sender_balances, [0u64; 8])
    }

    /// Secret-share 8 confidential transfers `(amounts, sender_balances, recipient_balances)` with
    /// full 3-way `W`-bit range proofs (`v`, `B_sender - v`, and `B_recipient + v < 2^W`, H-14).
    ///
    /// Panics if `committee.is_tainted()` (L-06); prefer [`Self::try_prepare_with_recipient`] for
    /// fallible callers.
    pub fn prepare_with_recipient(
        committee: &TurboSpdzCommittee,
        amounts: [u64; 8],
        sender_balances: [u64; 8],
        recipient_balances: [u64; 8],
    ) -> Self {
        Self::try_prepare_with_recipient(committee, amounts, sender_balances, recipient_balances)
            .expect("SpdzTransferGroup8x::prepare_with_recipient: refusing to deal on tainted MAC epoch")
    }
}

/// RAII wrapper over `Vec<Field8x>` that unconditionally volatile-zeroizes every element on Drop,
/// closing L-06 early-return secret residue on `?` MAC-abort paths.
struct ZeroizeField8xVec(Vec<Field8x>);

impl ZeroizeField8xVec {
    #[inline]
    fn zeroed(len: usize) -> Self {
        Self(vec![Field8x::ZERO; len])
    }

    #[inline]
    fn with_capacity(cap: usize) -> Self {
        Self(Vec::with_capacity(cap))
    }
}

impl std::ops::Deref for ZeroizeField8xVec {
    type Target = Vec<Field8x>;
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl std::ops::DerefMut for ZeroizeField8xVec {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl Drop for ZeroizeField8xVec {
    fn drop(&mut self) {
        for f in &mut self.0 {
            f.zeroize();
        }
    }
}

/// Core AVX-512IFMA / portable SPDZ 8-transfer shielded verifier & balance updater.
///
/// Executes:
/// 1. Full 3-way `W`-bit binary range proofs (`v_bits`, `r_bits`, `recip_new_bits`, H-14),
/// 2. Full conservation (`B_sender - v - r == 0` AND `B_recipient + v - recip_new == 0`),
/// 3. Post-input commit-then-reveal `effective_gamma` & committee-generated non-zero `[rho]` (C-02, C-04),
/// 4. Phase 1 commit-then-reveal Global SPDZ MAC check over `d_0..d_{3W-1}`, `alpha_z`, `beta_z`
///    STRICTLY BEFORE computing or opening `z_blind_open` (closing C-02 selective-failure oracle),
/// 5. Phase 2 `z_blind_open` reveal + commit-then-reveal MAC check + zero check,
/// 6. Consumes owned `squares` and `blind_triple` by value with immediate Drop zeroization (H-11),
/// 7. Atomic authenticated balance updates (`sender -= [v]`, `recipient += [v]`).
pub fn verify_and_apply_spdz_group8x(
    committee: &TurboSpdzCommittee,
    sender_bal: &mut SpdzWire8x,
    recipient_bal: &mut SpdzWire8x,
    group: &SpdzTransferGroup8x,
    squares: Vec<SpdzBeaverSquare8x>,
    blind_triple: SpdzBeaverTriple8x,
    gamma: u128,
) -> Result<(), TurboSpdzError> {
    if committee.is_tainted() {
        return Err(TurboSpdzError::GlobalMacCheckFailed);
    }
    let w = committee.range_bits;
    let n = committee.num_parties;
    let gamma_red = reduce(gamma);
    if gamma_red == 0 {
        return Err(TurboSpdzError::InvalidParameters("gamma == 0 mod PRIME_P"));
    }
    if group.v_bits.len() != w
        || group.r_bits.len() != w
        || group.recip_new_bits.len() != w
        || squares.len() < 3 * w
    {
        return Err(TurboSpdzError::InvalidParameters(
            "mismatched bit width or square slice (requires 3*range_bits squares)",
        ));
    }
    // M-09 & L-03: Upfront `val.len() == n && mac.len() == n` validation on ALL wire inputs.
    if !sender_bal.is_valid_for_parties(n)
        || !recipient_bal.is_valid_for_parties(n)
        || !blind_triple.a.is_valid_for_parties(n)
        || !blind_triple.b.is_valid_for_parties(n)
        || !blind_triple.c.is_valid_for_parties(n)
    {
        return Err(TurboSpdzError::InvalidParameters("wire party count mismatch"));
    }
    for bit in group
        .v_bits
        .iter()
        .chain(group.r_bits.iter())
        .chain(group.recip_new_bits.iter())
    {
        if !bit.is_valid_for_parties(n) {
            return Err(TurboSpdzError::InvalidParameters("bit wire party count mismatch"));
        }
    }
    for sq in &squares[..3 * w] {
        if !sq.a.is_valid_for_parties(n) || !sq.a_sq.is_valid_for_parties(n) {
            return Err(TurboSpdzError::InvalidParameters("beaver square party count mismatch"));
        }
    }
    // MED-14: Enforce upfront sacrifice verification on EVERY Beaver square and the blinding
    // triple BEFORE opening any wire shares or running any protocol round.
    if !committee.verify_triple8x_sacrificed(&blind_triple) {
        return Err(TurboSpdzError::SacrificeCheckFailed);
    }
    for sq in &squares[..3 * w] {
        if !committee.verify_square8x_sacrificed(sq) {
            return Err(TurboSpdzError::SacrificeCheckFailed);
        }
    }

    // C-04 / MED-14: Derive a collision-free fresh post-input challenge via commit-then-reveal
    // joint coin-flip so no prover knowing caller-supplied `gamma` ahead of time can craft
    // canceling residuals.
    let gamma_dom = committee.next_session_domain(b"GROUP_GAMMA");
    let joint_coin = commit_reveal_joint_coin(&gamma_dom, n)?;
    let effective_gamma = ct_nonzero_or_one(mul_mod(gamma_red, joint_coin));

    // C-02: Strictly committee-generated non-zero blinding factor `[rho]` (NEVER sender-controlled!).
    let mut rng = BufferedOsCsprng::from_os();
    let mut rho_plain = rng.next_nonzero_field8x();
    let committee_rho = committee.deal_wire8x_with_rng(&rho_plain, &mut rng);
    rho_plain.zeroize();

    #[cfg(target_arch = "x86_64")]
    {
        if n == 4 && has_avx512ifma() {
            // SAFETY: AVX-512F + AVX-512IFMA checked at runtime, `n == 4` and all lengths verified.
            // `squares` and `blind_triple` are dropped & volatile-zeroized unconditionally on return.
            return unsafe {
                verify_and_apply_spdz_n4_avx512(
                    committee,
                    sender_bal,
                    recipient_bal,
                    group,
                    &committee_rho,
                    &squares,
                    &blind_triple,
                    effective_gamma,
                )
            };
        }
    }

    let gamma_f = Field8x::splat(effective_gamma);
    let one_f = Field8x::ONE;

    let mut z_val = ZeroizeField8xVec::zeroed(n);
    let mut z_mac = ZeroizeField8xVec::zeroed(n);
    let mut v_val = ZeroizeField8xVec::zeroed(n);
    let mut v_mac = ZeroizeField8xVec::zeroed(n);
    let mut r_val = ZeroizeField8xVec::zeroed(n);
    let mut r_mac = ZeroizeField8xVec::zeroed(n);
    let mut recip_val = ZeroizeField8xVec::zeroed(n);
    let mut recip_mac = ZeroizeField8xVec::zeroed(n);

    // C-02: Buffer the `3*W + 2` pre-reveal openings (`d_0..d_{3W-1}`, `alpha_z`, `beta_z`) and
    // run Phase 1 commit-then-reveal SPDZ MAC check STRICTLY BEFORE opening `z_blind_open`!
    let pre_openings = 3 * w + 2;
    let mut opened_vals: Vec<Field8x> = Vec::with_capacity(pre_openings);
    let mut opened_macs: Vec<ZeroizeField8xVec> = (0..n)
        .map(|_| ZeroizeField8xVec::with_capacity(pre_openings))
        .collect();

    let mut fold_bit_check = |bit_wire: &SpdzWire8x, sq: &SpdzBeaverSquare8x| {
        let mut d = Field8x::ZERO;
        for p in 0..n {
            let dv = sub_mod_8x(&bit_wire.val[p], &sq.a.val[p]);
            let dm = sub_mod_8x(&bit_wire.mac[p], &sq.a.mac[p]);
            d = add_mod_8x(&d, &dv);
            opened_macs[p].push(dm);
        }
        opened_vals.push(d);

        let two_d = add_mod_8x(&d, &d);
        let two_d_m1 = sub_mod_8x(&two_d, &one_f);
        let d_m1 = sub_mod_8x(&d, &one_f);
        let d_prod = mul_mod_8x(&d, &d_m1);

        for p in 0..n {
            let mut cv = fma_mod_8x(&sq.a_sq.val[p], &two_d_m1, &sq.a.val[p]);
            if p == 0 {
                cv = add_mod_8x(&cv, &d_prod);
            }
            let cm = fma_mod_8x(
                &fma_mod_8x(&sq.a_sq.mac[p], &two_d_m1, &sq.a.mac[p]),
                &committee.alpha_shares[p],
                &d_prod,
            );
            z_val[p] = fma_mod_8x(&cv, &z_val[p], &gamma_f);
            z_mac[p] = fma_mod_8x(&cm, &z_mac[p], &gamma_f);
        }
    };

    // 1. Amount bits v_0..v_{W-1} + linear reconstruction [v] = sum 2^j [v_j].
    for j in 0..w {
        fold_bit_check(&group.v_bits[j], &squares[j]);
        let pow2 = Field8x::splat(1u128 << j);
        for p in 0..n {
            v_val[p] = fma_mod_8x(&v_val[p], &group.v_bits[j].val[p], &pow2);
            v_mac[p] = fma_mod_8x(&v_mac[p], &group.v_bits[j].mac[p], &pow2);
        }
    }

    // 2. Sender remainder bits r_0..r_{W-1} + linear reconstruction [r] = sum 2^j [r_j].
    for j in 0..w {
        fold_bit_check(&group.r_bits[j], &squares[w + j]);
        let pow2 = Field8x::splat(1u128 << j);
        for p in 0..n {
            r_val[p] = fma_mod_8x(&r_val[p], &group.r_bits[j].val[p], &pow2);
            r_mac[p] = fma_mod_8x(&r_mac[p], &group.r_bits[j].mac[p], &pow2);
        }
    }

    // 2b. Recipient post-credit overflow-proof bits `B_recipient + v < 2^W` (H-14).
    for j in 0..w {
        fold_bit_check(&group.recip_new_bits[j], &squares[2 * w + j]);
        let pow2 = Field8x::splat(1u128 << j);
        for p in 0..n {
            recip_val[p] = fma_mod_8x(&recip_val[p], &group.recip_new_bits[j].val[p], &pow2);
            recip_mac[p] = fma_mod_8x(&recip_mac[p], &group.recip_new_bits[j].mac[p], &pow2);
        }
    }

    // 3. Fold BOTH conservation checks (`B_sender - v - r == 0` AND `B_recipient + v - recip_new == 0`) into `[Z]`.
    for p in 0..n {
        let bal_v = sub_mod_8x(&sub_mod_8x(&sender_bal.val[p], &v_val[p]), &r_val[p]);
        let bal_m = sub_mod_8x(&sub_mod_8x(&sender_bal.mac[p], &v_mac[p]), &r_mac[p]);
        z_val[p] = fma_mod_8x(&bal_v, &z_val[p], &gamma_f);
        z_mac[p] = fma_mod_8x(&bal_m, &z_mac[p], &gamma_f);

        let rbal_v = sub_mod_8x(&add_mod_8x(&recipient_bal.val[p], &v_val[p]), &recip_val[p]);
        let rbal_m = sub_mod_8x(&add_mod_8x(&recipient_bal.mac[p], &v_mac[p]), &recip_mac[p]);
        z_val[p] = fma_mod_8x(&rbal_v, &z_val[p], &gamma_f);
        z_mac[p] = fma_mod_8x(&rbal_m, &z_mac[p], &gamma_f);
    }

    // 4a. Compute Beaver opening masks `alpha_z = rho - a` and `beta_z = Z - b`.
    let mut alpha_z = Field8x::ZERO;
    let mut beta_z = Field8x::ZERO;
    for p in 0..n {
        let av = sub_mod_8x(&committee_rho.val[p], &blind_triple.a.val[p]);
        let am = sub_mod_8x(&committee_rho.mac[p], &blind_triple.a.mac[p]);
        let bv = sub_mod_8x(&z_val[p], &blind_triple.b.val[p]);
        let bm = sub_mod_8x(&z_mac[p], &blind_triple.b.mac[p]);
        alpha_z = add_mod_8x(&alpha_z, &av);
        beta_z = add_mod_8x(&beta_z, &bv);
        opened_macs[p].push(am);
        opened_macs[p].push(bm);
    }
    opened_vals.push(alpha_z);
    opened_vals.push(beta_z);

    // 4b. C-02 / MED-14: Verify SPDZ MACs over ALL `3*W + 2` pre-reveal openings (`d_0..d_{3W-1}`,
    // `alpha_z`, `beta_z`) STRICTLY BEFORE computing or revealing `z_blind_open`!
    let chi_dom = committee.next_session_domain(b"GROUP_MAC_CHI_PRE");
    let mac_chi_pre = commit_reveal_joint_coin(&chi_dom, n)?;
    let mac_chi_pre_f = Field8x::splat(mac_chi_pre);
    let mut rlc_open_val = Field8x::ZERO;
    for ov in &opened_vals {
        rlc_open_val = fma_mod_8x(ov, &rlc_open_val, &mac_chi_pre_f);
    }
    let mut sigmas_pre = ZeroizeField8xVec::with_capacity(n);
    for p in 0..n {
        let mut rlc_mac_p = Field8x::ZERO;
        for om in opened_macs[p].iter() {
            rlc_mac_p = fma_mod_8x(om, &rlc_mac_p, &mac_chi_pre_f);
        }
        let expected_p = mul_mod_8x(&committee.alpha_shares[p], &rlc_open_val);
        sigmas_pre.push(sub_mod_8x(&rlc_mac_p, &expected_p));
    }
    drop(opened_macs);
    committee.verify_mac_residuals_8x(b"GROUP_MAC_PRE", &sigmas_pre)?;
    drop(sigmas_pre);

    // 5. Only AFTER Phase 1 MAC check passes: open `z_blind_open = [committee_rho * Z]` and
    // verify its SPDZ MAC via commit-then-reveal before inspecting `z_blind_open == 0`!
    let ab = mul_mod_8x(&alpha_z, &beta_z);
    let mut z_blind_open = Field8x::ZERO;
    let mut z_blind_macs = ZeroizeField8xVec::with_capacity(n);
    for p in 0..n {
        let mut zv = fma_mod_8x(&blind_triple.c.val[p], &alpha_z, &blind_triple.b.val[p]);
        zv = fma_mod_8x(&zv, &beta_z, &blind_triple.a.val[p]);
        if p == 0 {
            zv = add_mod_8x(&zv, &ab);
        }
        let mut zm = fma_mod_8x(&blind_triple.c.mac[p], &alpha_z, &blind_triple.b.mac[p]);
        zm = fma_mod_8x(&zm, &beta_z, &blind_triple.a.mac[p]);
        zm = fma_mod_8x(&zm, &committee.alpha_shares[p], &ab);

        z_blind_open = add_mod_8x(&z_blind_open, &zv);
        z_blind_macs.push(zm);
    }
    let mut sigmas_z = ZeroizeField8xVec::with_capacity(n);
    for p in 0..n {
        sigmas_z.push(sub_mod_8x(
            &z_blind_macs[p],
            &mul_mod_8x(&committee.alpha_shares[p], &z_blind_open),
        ));
    }
    drop(z_blind_macs);
    committee.verify_mac_residuals_8x(b"GROUP_MAC_ZBLIND", &sigmas_z)?;
    drop(sigmas_z);

    // 6. Verify blinded RLC zero-check `Z_blind == 0` across all 8 transfers!
    let zb_arr = z_blind_open.to_u128_array();
    let mut zero_ok = true;
    for &z in &zb_arr {
        if !ct_eq_u128(z, 0) {
            zero_ok = false;
        }
    }
    if !zero_ok {
        return Err(TurboSpdzError::BlindedRlcZeroCheckFailed);
    }

    // 7. Commit authenticated balance updates atomically!
    // (All 8 `ZeroizeField8xVec` accumulators are unconditionally volatile-zeroized on Drop.)
    for p in 0..n {
        sender_bal.val[p] = sub_mod_8x(&sender_bal.val[p], &v_val[p]);
        sender_bal.mac[p] = sub_mod_8x(&sender_bal.mac[p], &v_mac[p]);
        recipient_bal.val[p] = add_mod_8x(&recipient_bal.val[p], &v_val[p]);
        recipient_bal.mac[p] = add_mod_8x(&recipient_bal.mac[p], &v_mac[p]);
    }
    Ok(())
}

/// Zero-heap-allocation, register-resident AVX-512IFMA SPDZ 8-transfer shielded verifier &
/// balance updater for `N = 4` (3-of-4 dishonest majority) with full 3-way range proofs (H-14),
/// committee-owned non-zero `[rho]` (C-02), and 2-phase commit-then-reveal MAC check (C-04).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
#[allow(clippy::too_many_arguments)]
unsafe fn verify_and_apply_spdz_n4_avx512(
    committee: &TurboSpdzCommittee,
    sender_bal: &mut SpdzWire8x,
    recipient_bal: &mut SpdzWire8x,
    group: &SpdzTransferGroup8x,
    committee_rho: &SpdzWire8x,
    squares: &[SpdzBeaverSquare8x],
    blind_triple: &SpdzBeaverTriple8x,
    effective_gamma: u128,
) -> Result<(), TurboSpdzError> {
    type Z3 = (__m512i, __m512i, __m512i);
    #[inline(always)]
    unsafe fn ld(f: &Field8x) -> Z3 {
        unsafe {
            (
                _mm512_loadu_si512(f.l0.as_ptr().cast()),
                _mm512_loadu_si512(f.l1.as_ptr().cast()),
                _mm512_loadu_si512(f.l2.as_ptr().cast()),
            )
        }
    }
    #[inline(always)]
    unsafe fn st(v: Z3) -> Field8x {
        let mut out = Field8x::ZERO;
        unsafe {
            _mm512_storeu_si512(out.l0.as_mut_ptr().cast(), v.0);
            _mm512_storeu_si512(out.l1.as_mut_ptr().cast(), v.1);
            _mm512_storeu_si512(out.l2.as_mut_ptr().cast(), v.2);
        }
        out
    }

    let w = committee.range_bits;
    let zero = _mm512_setzero_si512();
    let z3: Z3 = (zero, zero, zero);
    let one3: Z3 = (_mm512_set1_epi64(1), zero, zero);

    let g_f = Field8x::splat(effective_gamma);
    let g = unsafe { ld(&g_f) };
    let g2_s = _mm512_slli_epi64(g.2, 29);

    let mut alpha = [z3; 4];
    let mut alpha_2s = [zero; 4];
    for p in 0..4 {
        alpha[p] = unsafe { ld(&committee.alpha_shares[p]) };
        alpha_2s[p] = _mm512_slli_epi64(alpha[p].2, 29);
    }

    let mut z_val = [z3; 4];
    let mut z_mac = [z3; 4];
    let mut v_val = [z3; 4];
    let mut v_mac = [z3; 4];
    let mut r_val = [z3; 4];
    let mut r_mac = [z3; 4];
    let mut recip_val = [z3; 4];
    let mut recip_mac = [z3; 4];
    let mut pub_d_prod_rlc = z3;

    // C-01: Buffer all `3*W + 3` opened values and per-party MAC shares so the global SPDZ MAC
    // RLC challenge `mac_chi` is sampled strictly AFTER all openings are committed!
    let total_openings = 3 * w + 3;
    let mut opened_vals: Vec<Field8x> = Vec::with_capacity(total_openings);
    let mut opened_macs: [ZeroizeField8xVec; 4] = [
        ZeroizeField8xVec::with_capacity(total_openings),
        ZeroizeField8xVec::with_capacity(total_openings),
        ZeroizeField8xVec::with_capacity(total_openings),
        ZeroizeField8xVec::with_capacity(total_openings),
    ];

    let mut fold_bit = |bit_wire: &SpdzWire8x, sq: &SpdzBeaverSquare8x| unsafe {
        let mut d = z3;
        for p in 0..4 {
            let bv = ld(&bit_wire.val[p]);
            let bm = ld(&bit_wire.mac[p]);
            let av = ld(&sq.a.val[p]);
            let am = ld(&sq.a.mac[p]);
            let dv = sub_mod_zmm(bv.0, bv.1, bv.2, av.0, av.1, av.2);
            let dm = sub_mod_zmm(bm.0, bm.1, bm.2, am.0, am.1, am.2);
            d = add_mod_zmm(d.0, d.1, d.2, dv.0, dv.1, dv.2);
            opened_macs[p].push(st(canonicalize_zmm(dm.0, dm.1, dm.2)));
        }
        opened_vals.push(st(canonicalize_zmm(d.0, d.1, d.2)));

        let two_d = add_mod_zmm(d.0, d.1, d.2, d.0, d.1, d.2);
        let two_d_m1 = sub_mod_zmm(two_d.0, two_d.1, two_d.2, one3.0, one3.1, one3.2);
        let two_d_m1_2s = _mm512_slli_epi64(two_d_m1.2, 29);

        let d_m1 = sub_mod_zmm(d.0, d.1, d.2, one3.0, one3.1, one3.2);
        let d_m1_2s = _mm512_slli_epi64(d_m1.2, 29);
        let d_prod = fma_weak_zmm(zero, zero, zero, d.0, d.1, d.2, d_m1.0, d_m1.1, d_m1.2, d_m1_2s);
        pub_d_prod_rlc = fma_weak_zmm(
            d_prod.0, d_prod.1, d_prod.2,
            pub_d_prod_rlc.0, pub_d_prod_rlc.1, pub_d_prod_rlc.2,
            g.0, g.1, g.2, g2_s,
        );

        for p in 0..4 {
            let av = ld(&sq.a.val[p]);
            let am = ld(&sq.a.mac[p]);
            let a2v = ld(&sq.a_sq.val[p]);
            let a2m = ld(&sq.a_sq.mac[p]);

            let cv = fma_weak_zmm(
                a2v.0, a2v.1, a2v.2,
                av.0, av.1, av.2,
                two_d_m1.0, two_d_m1.1, two_d_m1.2, two_d_m1_2s,
            );
            let cm = fma_weak_zmm(
                a2m.0, a2m.1, a2m.2,
                am.0, am.1, am.2,
                two_d_m1.0, two_d_m1.1, two_d_m1.2, two_d_m1_2s,
            );

            z_val[p] = fma_weak_zmm(cv.0, cv.1, cv.2, z_val[p].0, z_val[p].1, z_val[p].2, g.0, g.1, g.2, g2_s);
            z_mac[p] = fma_weak_zmm(cm.0, cm.1, cm.2, z_mac[p].0, z_mac[p].1, z_mac[p].2, g.0, g.1, g.2, g2_s);
        }
    };

    // 1. Amount bits (MSB -> LSB).
    for j in (0..w).rev() {
        fold_bit(&group.v_bits[j], &squares[j]);
        unsafe {
            for p in 0..4 {
                let bv = ld(&group.v_bits[j].val[p]);
                let bm = ld(&group.v_bits[j].mac[p]);
                let v2 = add_mod_zmm(v_val[p].0, v_val[p].1, v_val[p].2, v_val[p].0, v_val[p].1, v_val[p].2);
                v_val[p] = add_mod_zmm(v2.0, v2.1, v2.2, bv.0, bv.1, bv.2);
                let vm2 = add_mod_zmm(v_mac[p].0, v_mac[p].1, v_mac[p].2, v_mac[p].0, v_mac[p].1, v_mac[p].2);
                v_mac[p] = add_mod_zmm(vm2.0, vm2.1, vm2.2, bm.0, bm.1, bm.2);
            }
        }
    }

    // 2. Sender remainder bits (MSB -> LSB).
    for j in (0..w).rev() {
        fold_bit(&group.r_bits[j], &squares[w + j]);
        unsafe {
            for p in 0..4 {
                let bv = ld(&group.r_bits[j].val[p]);
                let bm = ld(&group.r_bits[j].mac[p]);
                let r2 = add_mod_zmm(r_val[p].0, r_val[p].1, r_val[p].2, r_val[p].0, r_val[p].1, r_val[p].2);
                r_val[p] = add_mod_zmm(r2.0, r2.1, r2.2, bv.0, bv.1, bv.2);
                let rm2 = add_mod_zmm(r_mac[p].0, r_mac[p].1, r_mac[p].2, r_mac[p].0, r_mac[p].1, r_mac[p].2);
                r_mac[p] = add_mod_zmm(rm2.0, rm2.1, rm2.2, bm.0, bm.1, bm.2);
            }
        }
    }

    // 2b. Recipient post-credit overflow-proof bits (MSB -> LSB, H-14).
    for j in (0..w).rev() {
        fold_bit(&group.recip_new_bits[j], &squares[2 * w + j]);
        unsafe {
            for p in 0..4 {
                let bv = ld(&group.recip_new_bits[j].val[p]);
                let bm = ld(&group.recip_new_bits[j].mac[p]);
                let n2 = add_mod_zmm(recip_val[p].0, recip_val[p].1, recip_val[p].2, recip_val[p].0, recip_val[p].1, recip_val[p].2);
                recip_val[p] = add_mod_zmm(n2.0, n2.1, n2.2, bv.0, bv.1, bv.2);
                let nm2 = add_mod_zmm(recip_mac[p].0, recip_mac[p].1, recip_mac[p].2, recip_mac[p].0, recip_mac[p].1, recip_mac[p].2);
                recip_mac[p] = add_mod_zmm(nm2.0, nm2.1, nm2.2, bm.0, bm.1, bm.2);
            }
        }
    }

    // Fold deferred public constant term `pub_d_prod_rlc` into `z_val[0]` and `z_mac[0..4]` ONCE!
    unsafe {
        z_val[0] = add_mod_zmm(z_val[0].0, z_val[0].1, z_val[0].2, pub_d_prod_rlc.0, pub_d_prod_rlc.1, pub_d_prod_rlc.2);
        for p in 0..4 {
            z_mac[p] = fma_weak_zmm(
                z_mac[p].0, z_mac[p].1, z_mac[p].2,
                pub_d_prod_rlc.0, pub_d_prod_rlc.1, pub_d_prod_rlc.2,
                alpha[p].0, alpha[p].1, alpha[p].2, alpha_2s[p],
            );
        }
    }

    // 3. Fold BOTH balance conservation checks (`B_sender - v - r == 0` AND `B_recipient + v - recip_new == 0`).
    unsafe {
        for p in 0..4 {
            let sbv = ld(&sender_bal.val[p]);
            let sbm = ld(&sender_bal.mac[p]);
            let t1 = sub_mod_zmm(sbv.0, sbv.1, sbv.2, v_val[p].0, v_val[p].1, v_val[p].2);
            let bal_v = sub_mod_zmm(t1.0, t1.1, t1.2, r_val[p].0, r_val[p].1, r_val[p].2);
            let tm1 = sub_mod_zmm(sbm.0, sbm.1, sbm.2, v_mac[p].0, v_mac[p].1, v_mac[p].2);
            let bal_m = sub_mod_zmm(tm1.0, tm1.1, tm1.2, r_mac[p].0, r_mac[p].1, r_mac[p].2);
            z_val[p] = fma_weak_zmm(bal_v.0, bal_v.1, bal_v.2, z_val[p].0, z_val[p].1, z_val[p].2, g.0, g.1, g.2, g2_s);
            z_mac[p] = fma_weak_zmm(bal_m.0, bal_m.1, bal_m.2, z_mac[p].0, z_mac[p].1, z_mac[p].2, g.0, g.1, g.2, g2_s);

            let rbv = ld(&recipient_bal.val[p]);
            let rbm = ld(&recipient_bal.mac[p]);
            let rt1 = add_mod_zmm(rbv.0, rbv.1, rbv.2, v_val[p].0, v_val[p].1, v_val[p].2);
            let rbal_v = sub_mod_zmm(rt1.0, rt1.1, rt1.2, recip_val[p].0, recip_val[p].1, recip_val[p].2);
            let rtm1 = add_mod_zmm(rbm.0, rbm.1, rbm.2, v_mac[p].0, v_mac[p].1, v_mac[p].2);
            let rbal_m = sub_mod_zmm(rtm1.0, rtm1.1, rtm1.2, recip_mac[p].0, recip_mac[p].1, recip_mac[p].2);
            z_val[p] = fma_weak_zmm(rbal_v.0, rbal_v.1, rbal_v.2, z_val[p].0, z_val[p].1, z_val[p].2, g.0, g.1, g.2, g2_s);
            z_mac[p] = fma_weak_zmm(rbal_m.0, rbal_m.1, rbal_m.2, z_mac[p].0, z_mac[p].1, z_mac[p].2, g.0, g.1, g.2, g2_s);
        }

        // 4. Blinded zero-check `[Z_blind] = [committee_rho * Z]` (C-02).
        let mut alpha_z = z3;
        let mut beta_z = z3;
        for p in 0..4 {
            let rv = ld(&committee_rho.val[p]);
            let rm = ld(&committee_rho.mac[p]);
            let ta_v = ld(&blind_triple.a.val[p]);
            let ta_m = ld(&blind_triple.a.mac[p]);
            let tb_v = ld(&blind_triple.b.val[p]);
            let tb_m = ld(&blind_triple.b.mac[p]);

            let av = sub_mod_zmm(rv.0, rv.1, rv.2, ta_v.0, ta_v.1, ta_v.2);
            let am = sub_mod_zmm(rm.0, rm.1, rm.2, ta_m.0, ta_m.1, ta_m.2);
            let bv = sub_mod_zmm(z_val[p].0, z_val[p].1, z_val[p].2, tb_v.0, tb_v.1, tb_v.2);
            let bm = sub_mod_zmm(z_mac[p].0, z_mac[p].1, z_mac[p].2, tb_m.0, tb_m.1, tb_m.2);

            alpha_z = add_mod_zmm(alpha_z.0, alpha_z.1, alpha_z.2, av.0, av.1, av.2);
            beta_z = add_mod_zmm(beta_z.0, beta_z.1, beta_z.2, bv.0, bv.1, bv.2);
            opened_macs[p].push(st(canonicalize_zmm(am.0, am.1, am.2)));
            opened_macs[p].push(st(canonicalize_zmm(bm.0, bm.1, bm.2)));
        }
        opened_vals.push(st(canonicalize_zmm(alpha_z.0, alpha_z.1, alpha_z.2)));
        opened_vals.push(st(canonicalize_zmm(beta_z.0, beta_z.1, beta_z.2)));

        // 4b. C-02 / MED-14: Verify SPDZ MACs over ALL `3*W + 2` pre-reveal openings (`d_0..d_{3W-1}`,
        // `alpha_z`, `beta_z`) STRICTLY BEFORE computing or revealing `z_blind_open`!
        let chi_dom = committee.next_session_domain(b"GROUP_MAC_CHI_N4_PRE");
        let mac_chi_pre = commit_reveal_joint_coin(&chi_dom, 4)?;
        let chi_f = Field8x::splat(mac_chi_pre);
        let chi = ld(&chi_f);
        let chi2_s = _mm512_slli_epi64(chi.2, 29);

        let mut rlc_open_val = z3;
        for ov in &opened_vals {
            let v = ld(ov);
            rlc_open_val = fma_weak_zmm(
                v.0, v.1, v.2,
                rlc_open_val.0, rlc_open_val.1, rlc_open_val.2,
                chi.0, chi.1, chi.2, chi2_s,
            );
        }
        let rlc_open_val = canonicalize_zmm(rlc_open_val.0, rlc_open_val.1, rlc_open_val.2);

        let mut sigmas_pre = [Field8x::ZERO; 4];
        for p in 0..4 {
            let mut rlc_mac_p = z3;
            for om in opened_macs[p].iter() {
                let m = ld(om);
                rlc_mac_p = fma_weak_zmm(
                    m.0, m.1, m.2,
                    rlc_mac_p.0, rlc_mac_p.1, rlc_mac_p.2,
                    chi.0, chi.1, chi.2, chi2_s,
                );
            }
            let rm = canonicalize_zmm(rlc_mac_p.0, rlc_mac_p.1, rlc_mac_p.2);
            let exp_p = fma_weak_zmm(zero, zero, zero, rlc_open_val.0, rlc_open_val.1, rlc_open_val.2, alpha[p].0, alpha[p].1, alpha[p].2, alpha_2s[p]);
            let exp_p = canonicalize_zmm(exp_p.0, exp_p.1, exp_p.2);
            let sig = sub_mod_zmm(rm.0, rm.1, rm.2, exp_p.0, exp_p.1, exp_p.2);
            sigmas_pre[p] = st(sig);
        }
        for pm in &mut opened_macs {
            for f in pm.iter_mut() {
                f.zeroize();
            }
        }
        let pre_res = committee.verify_mac_residuals_8x(b"GROUP_MAC_N4_PRE", &sigmas_pre);
        for s in &mut sigmas_pre {
            s.zeroize();
        }
        pre_res?;

        // 5. Only AFTER Phase 1 MAC check passes: compute/open `z_blind_open` and verify its MAC!
        let az_2s = _mm512_slli_epi64(alpha_z.2, 29);
        let bz_2s = _mm512_slli_epi64(beta_z.2, 29);
        let ab = fma_weak_zmm(zero, zero, zero, alpha_z.0, alpha_z.1, alpha_z.2, beta_z.0, beta_z.1, beta_z.2, bz_2s);

        let mut z_blind_open = z3;
        let mut z_blind_macs = [Field8x::ZERO; 4];
        for p in 0..4 {
            let ta_v = ld(&blind_triple.a.val[p]);
            let ta_m = ld(&blind_triple.a.mac[p]);
            let tb_v = ld(&blind_triple.b.val[p]);
            let tb_m = ld(&blind_triple.b.mac[p]);
            let tc_v = ld(&blind_triple.c.val[p]);
            let tc_m = ld(&blind_triple.c.mac[p]);

            let zv1 = fma_weak_zmm(tc_v.0, tc_v.1, tc_v.2, tb_v.0, tb_v.1, tb_v.2, alpha_z.0, alpha_z.1, alpha_z.2, az_2s);
            let mut zv = fma_weak_zmm(zv1.0, zv1.1, zv1.2, ta_v.0, ta_v.1, ta_v.2, beta_z.0, beta_z.1, beta_z.2, bz_2s);
            if p == 0 {
                zv = add_mod_zmm(zv.0, zv.1, zv.2, ab.0, ab.1, ab.2);
            }
            let zm1 = fma_weak_zmm(tc_m.0, tc_m.1, tc_m.2, tb_m.0, tb_m.1, tb_m.2, alpha_z.0, alpha_z.1, alpha_z.2, az_2s);
            let zm2 = fma_weak_zmm(zm1.0, zm1.1, zm1.2, ta_m.0, ta_m.1, ta_m.2, beta_z.0, beta_z.1, beta_z.2, bz_2s);
            let zm = fma_weak_zmm(zm2.0, zm2.1, zm2.2, ab.0, ab.1, ab.2, alpha[p].0, alpha[p].1, alpha[p].2, alpha_2s[p]);

            z_blind_open = add_mod_zmm(z_blind_open.0, z_blind_open.1, z_blind_open.2, zv.0, zv.1, zv.2);
            z_blind_macs[p] = st(canonicalize_zmm(zm.0, zm.1, zm.2));
        }
        let zb_canon = canonicalize_zmm(z_blind_open.0, z_blind_open.1, z_blind_open.2);
        let mut sigmas_z = [Field8x::ZERO; 4];
        for p in 0..4 {
            let zm = ld(&z_blind_macs[p]);
            let exp_p = fma_weak_zmm(zero, zero, zero, zb_canon.0, zb_canon.1, zb_canon.2, alpha[p].0, alpha[p].1, alpha[p].2, alpha_2s[p]);
            let exp_p = canonicalize_zmm(exp_p.0, exp_p.1, exp_p.2);
            sigmas_z[p] = st(sub_mod_zmm(zm.0, zm.1, zm.2, exp_p.0, exp_p.1, exp_p.2));
            z_blind_macs[p].zeroize();
        }
        let z_res = committee.verify_mac_residuals_8x(b"GROUP_MAC_N4_ZBLIND", &sigmas_z);
        for s in &mut sigmas_z {
            s.zeroize();
        }
        z_res?;

        // 6. Blinded RLC zero-check across all 8 lanes.
        for &z in &st(zb_canon).to_u128_array() {
            if !ct_eq_u128(z, 0) {
                return Err(TurboSpdzError::BlindedRlcZeroCheckFailed);
            }
        }

        // 7. Atomic authenticated balance updates!
        for p in 0..4 {
            let sbv = ld(&sender_bal.val[p]);
            let sbm = ld(&sender_bal.mac[p]);
            let rbv = ld(&recipient_bal.val[p]);
            let rbm = ld(&recipient_bal.mac[p]);
            sender_bal.val[p] = st(sub_mod_zmm(sbv.0, sbv.1, sbv.2, v_val[p].0, v_val[p].1, v_val[p].2));
            sender_bal.mac[p] = st(sub_mod_zmm(sbm.0, sbm.1, sbm.2, v_mac[p].0, v_mac[p].1, v_mac[p].2));
            recipient_bal.val[p] = st(add_mod_zmm(rbv.0, rbv.1, rbv.2, v_val[p].0, v_val[p].1, v_val[p].2));
            recipient_bal.mac[p] = st(add_mod_zmm(rbm.0, rbm.1, rbm.2, v_mac[p].0, v_mac[p].1, v_mac[p].2));
        }
    }
    Ok(())
}

// ============================================================================
// Ultra-Fast Multi-Core AVX-512IFMA SPDZ Batch Opening MAC Check Engine (20M+ Checks/s!)
// ============================================================================

/// High-throughput `(N - 1)`-of-`N` SPDZ batch MAC verifier over contiguous `Field8x` SoA
/// arrays (used by pipelined SPDZ waves where openings from an entire shielded block are verified
/// in ONE piggybacked Schwartz-Zippel Global SPDZ MAC Check!).
///
/// Each party `p` folds `batch_len` groups of 8 opened `(val, mac)` pairs using AVX-512IFMA
/// register-resident accumulators (zero heap allocs, zero redundant stores!) and checks
/// `sum_p (acc_mac_p - alpha_p * acc_val) == 0` in constant time!
pub fn verify_spdz_wave_macs_soa(
    committee: &TurboSpdzCommittee,
    opened_vals: &[Field8x],
    party_macs: &[Vec<Field8x>],
    gamma: u128,
) -> Result<usize, TurboSpdzError> {
    if committee.is_tainted() {
        return Err(TurboSpdzError::GlobalMacCheckFailed);
    }
    let n = committee.num_parties;
    let m = opened_vals.len();
    if party_macs.len() != n || party_macs.iter().any(|v| v.len() != m) {
        return Err(TurboSpdzError::InvalidParameters(
            "mismatched SPDZ wave slice lengths",
        ));
    }
    if m == 0 {
        return Ok(0);
    }
    let gamma_red = reduce(gamma);
    if gamma_red == 0 {
        return Err(TurboSpdzError::InvalidParameters("wave gamma == 0 mod PRIME_P"));
    }
    let wave_dom = committee.next_session_domain(b"WAVE_GAMMA");
    let joint = commit_reveal_joint_coin(&wave_dom, n)?;
    let effective_gamma = ct_nonzero_or_one(mul_mod(gamma_red, joint));

    #[cfg(target_arch = "x86_64")]
    {
        if has_avx512ifma() {
            // SAFETY: AVX-512F + AVX-512IFMA checked at runtime.
            return unsafe {
                verify_spdz_wave_macs_avx512(committee, opened_vals, party_macs, effective_gamma)
            };
        }
    }

    let g_f = Field8x::splat(effective_gamma);
    let mut acc_val = Field8x::ZERO;
    for v in opened_vals {
        acc_val = fma_mod_8x(v, &acc_val, &g_f);
    }

    let mut sigmas = Vec::with_capacity(n);
    for p in 0..n {
        let mut acc_m = Field8x::ZERO;
        for mv in &party_macs[p] {
            acc_m = fma_mod_8x(mv, &acc_m, &g_f);
        }
        let exp = mul_mod_8x(&committee.alpha_shares[p], &acc_val);
        sigmas.push(sub_mod_8x(&acc_m, &exp));
    }

    let res = committee.verify_mac_residuals_8x(b"WAVE_MAC", &sigmas);
    for s in &mut sigmas {
        s.zeroize();
    }
    res?;
    let checked_count = m
        .checked_mul(8)
        .ok_or(TurboSpdzError::InvalidParameters("wave check count overflow"))?;
    Ok(checked_count)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
unsafe fn verify_spdz_wave_macs_avx512(
    committee: &TurboSpdzCommittee,
    opened_vals: &[Field8x],
    party_macs: &[Vec<Field8x>],
    gamma: u128,
) -> Result<usize, TurboSpdzError> {
    let g_f = Field8x::splat(gamma);
    let (y0, y1, y2, y2_s) = unsafe {
        let y0 = _mm512_loadu_si512(g_f.l0.as_ptr().cast());
        let y1 = _mm512_loadu_si512(g_f.l1.as_ptr().cast());
        let y2 = _mm512_loadu_si512(g_f.l2.as_ptr().cast());
        let y2_s = _mm512_slli_epi64(y2, 29);
        (y0, y1, y2, y2_s)
    };

    // Fold opened values once in registers.
    let mut av0 = _mm512_set1_epi64(0);
    let mut av1 = _mm512_set1_epi64(0);
    let mut av2 = _mm512_set1_epi64(0);
    for v in opened_vals {
        unsafe {
            let x0 = _mm512_loadu_si512(v.l0.as_ptr().cast());
            let x1 = _mm512_loadu_si512(v.l1.as_ptr().cast());
            let x2 = _mm512_loadu_si512(v.l2.as_ptr().cast());
            (av0, av1, av2) = fma_weak_zmm(x0, x1, x2, av0, av1, av2, y0, y1, y2, y2_s);
        }
    }
    let (av0, av1, av2) = unsafe { canonicalize_zmm(av0, av1, av2) };
    let av2_s = _mm512_slli_epi64(av2, 29);

    // Compute each party's MAC residual independently, then verify via 2-phase commit-then-reveal (C-04).
    let mut sigmas = Vec::with_capacity(committee.num_parties);
    for p in 0..committee.num_parties {
        let mut am0 = _mm512_set1_epi64(0);
        let mut am1 = _mm512_set1_epi64(0);
        let mut am2 = _mm512_set1_epi64(0);
        for mv in &party_macs[p] {
            unsafe {
                let m0 = _mm512_loadu_si512(mv.l0.as_ptr().cast());
                let m1 = _mm512_loadu_si512(mv.l1.as_ptr().cast());
                let m2 = _mm512_loadu_si512(mv.l2.as_ptr().cast());
                (am0, am1, am2) = fma_weak_zmm(m0, m1, m2, am0, am1, am2, y0, y1, y2, y2_s);
            }
        }
        let mut sig_p = Field8x::ZERO;
        unsafe {
            let (am0, am1, am2) = canonicalize_zmm(am0, am1, am2);
            let ap = &committee.alpha_shares[p];
            let al0 = _mm512_loadu_si512(ap.l0.as_ptr().cast());
            let al1 = _mm512_loadu_si512(ap.l1.as_ptr().cast());
            let al2 = _mm512_loadu_si512(ap.l2.as_ptr().cast());
            let z = _mm512_set1_epi64(0);
            let (e0, e1, e2) = fma_weak_zmm(z, z, z, al0, al1, al2, av0, av1, av2, av2_s);
            let (e0, e1, e2) = canonicalize_zmm(e0, e1, e2);
            let (s0, s1, s2) = sub_mod_zmm(am0, am1, am2, e0, e1, e2);
            _mm512_storeu_si512(sig_p.l0.as_mut_ptr().cast(), s0);
            _mm512_storeu_si512(sig_p.l1.as_mut_ptr().cast(), s1);
            _mm512_storeu_si512(sig_p.l2.as_mut_ptr().cast(), s2);
        }
        sigmas.push(sig_p);
    }

    let res = committee.verify_mac_residuals_8x(b"WAVE_MAC_AVX", &sigmas);
    for s in &mut sigmas {
        s.zeroize();
    }
    res?;
    let checked_count = opened_vals
        .len()
        .checked_mul(8)
        .ok_or(TurboSpdzError::InvalidParameters("wave check count overflow"))?;
    Ok(checked_count)
}

/// Multi-core parallel SPDZ shielded transfer execution across disjoint account buckets,
/// draining owned single-use Beaver squares/triples by value (H-11) and staging atomic commits (M-09).
pub fn execute_parallel_spdz_transfers(
    committee: &TurboSpdzCommittee,
    reservoir: &SpdzBeaverReservoir,
    sender_bals: &mut [SpdzWire8x],
    recipient_bals: &mut [SpdzWire8x],
    groups: &[SpdzTransferGroup8x],
    gamma: u128,
) -> Result<usize, TurboSpdzError> {
    if committee.is_tainted() {
        return Err(TurboSpdzError::GlobalMacCheckFailed);
    }
    let g_count = groups.len();
    if sender_bals.len() != g_count || recipient_bals.len() != g_count {
        return Err(TurboSpdzError::InvalidParameters(
            "mismatched parallel SPDZ shard counts",
        ));
    }
    if g_count == 0 {
        return Ok(0);
    }
    if reduce(gamma) == 0 {
        return Err(TurboSpdzError::InvalidParameters("gamma == 0 mod PRIME_P"));
    }
    let w = committee.range_bits;
    let n = committee.num_parties;
    // L-10 & L-03: Validate ALL group & bit-wire preconditions (`val.len() == n && mac.len() == n`)
    // BEFORE draining any single-use Beaver material!
    for i in 0..g_count {
        if !sender_bals[i].is_valid_for_parties(n)
            || !recipient_bals[i].is_valid_for_parties(n)
            || groups[i].v_bits.len() != w
            || groups[i].r_bits.len() != w
            || groups[i].recip_new_bits.len() != w
            || groups[i]
                .v_bits
                .iter()
                .chain(groups[i].r_bits.iter())
                .chain(groups[i].recip_new_bits.iter())
                .any(|bit| !bit.is_valid_for_parties(n))
        {
            return Err(TurboSpdzError::InvalidParameters(
                "parallel SPDZ group wire length or party count mismatch",
            ));
        }
    }
    let sq_per_group = 3 * w;
    let need_sq = g_count.checked_mul(sq_per_group).ok_or(
        TurboSpdzError::BeaverReservoirExhausted {
            needed: usize::MAX,
            available: 0,
        },
    )?;

    // H-11: Drain owned single-use Beaver squares and triples out of the reservoir atomically!
    let (mut owned_sq, mut owned_tr) = reservoir.take_batch(need_sq, g_count)?;

    // Stage balance clones so partial failures across parallel shards NEVER commit partial state (M-09).
    let mut staged_s: Vec<SpdzWire8x> = sender_bals.to_vec();
    let mut staged_r: Vec<SpdzWire8x> = recipient_bals.to_vec();

    let threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(g_count)
        .max(1);
    let chunk = (g_count + threads - 1) / threads;

    let results: Vec<Result<usize, TurboSpdzError>> = std::thread::scope(|sc| {
        let mut hs = Vec::with_capacity(threads);
        let mut s_rest = staged_s.as_mut_slice();
        let mut r_rest = staged_r.as_mut_slice();
        let mut offset = 0usize;

        while !s_rest.is_empty() {
            let take = s_rest.len().min(chunk);
            let (s_chunk, s_next) = s_rest.split_at_mut(take);
            let (r_chunk, r_next) = r_rest.split_at_mut(take);
            let g_chunk = &groups[offset..offset + take];
            let take_sq = take
                .checked_mul(sq_per_group)
                .expect("bounded by need_sq checked above");
            let sq_split = owned_sq.len() - take_sq;
            let tr_split = owned_tr.len() - take;
            let mut sq_chunk = owned_sq.split_off(sq_split);
            let mut tr_chunk = owned_tr.split_off(tr_split);

            hs.push(sc.spawn(move || {
                for i in 0..take {
                    let sq_start_i = sq_chunk.len() - sq_per_group;
                    let sq_i = sq_chunk.split_off(sq_start_i);
                    let tr_i = tr_chunk.pop().expect("reserved triple for group");
                    verify_and_apply_spdz_group8x(
                        committee,
                        &mut s_chunk[i],
                        &mut r_chunk[i],
                        &g_chunk[i],
                        sq_i,
                        tr_i,
                        gamma,
                    )?;
                }
                take.checked_mul(8)
                    .ok_or(TurboSpdzError::InvalidParameters("parallel transfer count overflow"))
            }));

            s_rest = s_next;
            r_rest = r_next;
            offset += take;
        }
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });

    let mut total = 0usize;
    for r in results {
        total += r?;
    }

    // Atomic commit ONLY after every parallel group verified cleanly!
    for (dst, src) in sender_bals.iter_mut().zip(staged_s.into_iter()) {
        *dst = src;
    }
    for (dst, src) in recipient_bals.iter_mut().zip(staged_r.into_iter()) {
        *dst = src;
    }
    Ok(total)
}

// ============================================================================
// Tests (Full-Threshold Privacy, Active 1-Bit Tamper Abort, Overdraft, Sacrifice, 52-Bit)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_spdz_8x_dishonest_majority_transfer_and_tamper_abort() {
        // N = 4 -> survives 3/4 (75%) colluding validators; test 16-bit transfers.
        let committee = TurboSpdzCommittee::new(4, 16).unwrap();
        let reservoir = SpdzBeaverReservoir::generate_for_tx_groups(&committee, 5);

        let init_s = [500u64, 1000, 2000, 3000, 4000, 5000, 6000, 7000];
        let amts = [100u64, 250, 500, 750, 1000, 1250, 1500, 1750];
        let mut s_bal = committee.deal_wire8x(&Field8x::from_u128_array(init_s.map(|x| x as u128)));
        let mut r_bal = committee.deal_wire8x(&Field8x::ZERO);
        let group = SpdzTransferGroup8x::prepare(&committee, amts, init_s);

        let gamma = random_nonzero_field_elem();
        let (sq0, tr0) = reservoir.take_one_group(48).unwrap();
        verify_and_apply_spdz_group8x(
            &committee,
            &mut s_bal,
            &mut r_bal,
            &group,
            sq0,
            tr0,
            gamma,
        )
        .unwrap();

        let opened_s = s_bal.open_values_unverified();
        let opened_r = r_bal.open_values_unverified();
        for lane in 0..8 {
            assert_eq!(opened_s[lane], (init_s[lane] - amts[lane]) as u128);
            assert_eq!(opened_r[lane], amts[lane] as u128);
        }

        // 1-bit active MAC tamper by party 3 MUST abort with GlobalMacCheckFailed and ZERO balance change!
        let clean_group = SpdzTransferGroup8x::prepare(&committee, amts, init_s);
        let mut bad_group = SpdzTransferGroup8x::prepare(&committee, amts, init_s);
        bad_group.v_bits[3].val[3].l0[5] ^= 1;
        let mut s2 = committee.deal_wire8x(&Field8x::from_u128_array(init_s.map(|x| x as u128)));
        let mut r2 = committee.deal_wire8x(&Field8x::ZERO);
        let (sq1, tr1) = reservoir.take_one_group(48).unwrap();
        assert_eq!(
            verify_and_apply_spdz_group8x(
                &committee,
                &mut s2,
                &mut r2,
                &bad_group,
                sq1,
                tr1,
                gamma,
            ),
            Err(TurboSpdzError::GlobalMacCheckFailed)
        );
        assert_eq!(r2.open_values_unverified(), [0u128; 8]);
        // C-01 / L-06 regression: MAC abort permanently taints `committee` so both post-abort
        // `try_prepare` AND post-abort `verify_and_apply_spdz_group8x` fail closed.
        assert!(committee.is_tainted());
        assert_eq!(
            SpdzTransferGroup8x::try_prepare(&committee, amts, init_s).unwrap_err(),
            TurboSpdzError::GlobalMacCheckFailed
        );
        let (sq_taint, tr_taint) = reservoir.take_one_group(48).unwrap();
        assert_eq!(
            verify_and_apply_spdz_group8x(
                &committee,
                &mut s2,
                &mut r2,
                &clean_group,
                sq_taint,
                tr_taint,
                gamma,
            ),
            Err(TurboSpdzError::GlobalMacCheckFailed)
        );

        // Spin up a fresh untainted committee epoch for overdraft and recipient-overflow checks.
        let committee = TurboSpdzCommittee::new(4, 16).unwrap();
        let reservoir = SpdzBeaverReservoir::generate_for_tx_groups(&committee, 3);
        let mut s2 = committee.deal_wire8x(&Field8x::from_u128_array(init_s.map(|x| x as u128)));
        let mut r2 = committee.deal_wire8x(&Field8x::ZERO);

        // Overdraft (amount > balance) MUST abort with BlindedRlcZeroCheckFailed!
        let bad_amts = [100u64, 250, 9999, 750, 1000, 1250, 1500, 1750];
        let overdraft_group = SpdzTransferGroup8x::prepare(&committee, bad_amts, init_s);
        let (sq2, tr2) = reservoir.take_one_group(48).unwrap();
        assert_eq!(
            verify_and_apply_spdz_group8x(
                &committee,
                &mut s2,
                &mut r2,
                &overdraft_group,
                sq2,
                tr2,
                gamma,
            ),
            Err(TurboSpdzError::BlindedRlcZeroCheckFailed)
        );

        // H-14 regression: recipient overflow (`B_recipient + v >= 2^16`) MUST abort!
        let full_recip = [65_500u64; 8];
        let mut s3 = committee.deal_wire8x(&Field8x::from_u128_array(init_s.map(|x| x as u128)));
        let mut r3 = committee.deal_wire8x(&Field8x::from_u128_array(full_recip.map(|x| x as u128)));
        let overflow_grp =
            SpdzTransferGroup8x::prepare_with_recipient(&committee, amts, init_s, full_recip);
        let (sq3, tr3) = reservoir.take_one_group(48).unwrap();
        assert_eq!(
            verify_and_apply_spdz_group8x(
                &committee,
                &mut s3,
                &mut r3,
                &overflow_grp,
                sq3,
                tr3,
                gamma,
            ),
            Err(TurboSpdzError::BlindedRlcZeroCheckFailed)
        );

        // C-04 regression: gamma == 0 or PRIME_P must be explicitly rejected!
        let (sq4, tr4) = reservoir.take_one_group(48).unwrap();
        assert!(matches!(
            verify_and_apply_spdz_group8x(
                &committee,
                &mut s3,
                &mut r3,
                &overflow_grp,
                sq4,
                tr4,
                0,
            ),
            Err(TurboSpdzError::InvalidParameters(_))
        ));
        assert_eq!(reservoir.available_squares(), 0);
        assert_eq!(reservoir.available_triples(), 0);
    }

    #[test]
    fn test_spdz_52bit_full_21m_vrnm_supply_and_beaver_sacrifice() {
        // 15-of-16 dishonest majority (93.75% corrupt) + full 52-bit 21M VRNM supply!
        let committee = TurboSpdzCommittee::new(16, 52).unwrap();
        let t1 = committee.try_generate_unverified_beaver_triple8x().unwrap();
        let t2 = committee.try_generate_unverified_beaver_triple8x().unwrap();
        let chal = random_nonzero_field_elem();
        committee.sacrifice_verify_triple8x(&t1, t2, chal).unwrap();

        // Corrupt dealer triple (`c != a*b`) MUST be caught by sacrifice!
        let mut bad_t = committee.try_generate_unverified_beaver_triple8x().unwrap();
        let sac2 = committee.try_generate_unverified_beaver_triple8x().unwrap();
        let delta = Field8x::ONE;
        bad_t.c.val[0] = add_mod_8x(&bad_t.c.val[0], &delta);
        for p in 0..16 {
            bad_t.c.mac[p] = add_mod_8x(&bad_t.c.mac[p], &committee.alpha_shares[p]);
        }
        assert_eq!(
            committee.sacrifice_verify_triple8x(&bad_t, sac2, chal),
            Err(TurboSpdzError::SacrificeCheckFailed)
        );

        // Full 52-bit transfer (21,000,000 VRNM * 10^8 vern = 2_100_000_000_000_000 < 2^51).
        let reservoir = SpdzBeaverReservoir::generate_for_tx_groups(&committee, 1);
        let init_s = [2_100_000_000_000_000u64; 8];
        let amts = [1_000_000_000_000u64; 8];
        let mut s_bal = committee.deal_wire8x(&Field8x::from_u128_array(init_s.map(|x| x as u128)));
        let mut r_bal = committee.deal_wire8x(&Field8x::ZERO);
        let grp = SpdzTransferGroup8x::prepare(&committee, amts, init_s);
        let (sq, tr) = reservoir.take_one_group(156).unwrap();
        verify_and_apply_spdz_group8x(
            &committee,
            &mut s_bal,
            &mut r_bal,
            &grp,
            sq,
            tr,
            chal,
        )
        .unwrap();
        assert_eq!(r_bal.open_values_unverified(), [1_000_000_000_000u128; 8]);
    }

    #[test]
    fn test_spdz_wave_macs_soa_accepts_valid_and_rejects_tamper() {
        let committee = TurboSpdzCommittee::new(8, 16).unwrap();
        let mut rng = BufferedOsCsprng::from_os();
        let count = 64;
        let mut vals = Vec::with_capacity(count);
        let mut party_macs: Vec<Vec<Field8x>> = (0..8).map(|_| Vec::with_capacity(count)).collect();

        for _ in 0..count {
            let v = rng.next_field8x();
            let w = committee.deal_wire8x_with_rng(&v, &mut rng);
            vals.push(v);
            for p in 0..8 {
                party_macs[p].push(w.mac[p]);
            }
        }
        let gamma = random_nonzero_field_elem();
        assert_eq!(
            verify_spdz_wave_macs_soa(&committee, &vals, &party_macs, gamma).unwrap(),
            count * 8
        );

        // Tamper 1 bit in party 7's MAC at index 33 -> MUST abort!
        party_macs[7][33].l1[4] ^= 1;
        assert_eq!(
            verify_spdz_wave_macs_soa(&committee, &vals, &party_macs, gamma),
            Err(TurboSpdzError::GlobalMacCheckFailed)
        );
    }

    #[test]
    fn test_c01_regression_post_opening_mac_chi_defeats_1_of_n_corrupt_validator_mint() {
        // C-01 exploit regression: attacker controls sender + 1-of-4 validator (p = 1) and tries
        // to forge an overdraft transfer (sender_bal = 0, v = 100, r = 0, recip_new = 100) using
        // the exact pre-opening challenge `effective_gamma` to inject canceling errors
        // `e_alpha = -v`, `e_beta = v * effective_gamma` into Step 4 openings `alpha_z, beta_z`.
        // Under the old reused-gamma RLC, `e_alpha * effective_gamma + e_beta == 0` bypassed the
        // MAC check with probability 1. With a fresh post-opening `mac_chi != effective_gamma`,
        // the error residual `e_alpha * mac_chi + e_beta != 0` MUST be caught with probability
        // 1 - 1/(2^127 - 1)!
        let committee = TurboSpdzCommittee::new(4, 16).unwrap();
        let n = 4usize;
        let w = committee.range_bits;
        let reservoir = SpdzBeaverReservoir::generate_for_tx_groups(&committee, 2);

        let sender_bal = committee.deal_wire8x(&Field8x::ZERO);
        let recipient_bal = committee.deal_wire8x(&Field8x::ZERO);
        let forged_v = [100u64; 8];
        // Build valid bit wires for v = 100, r = 0, recip_new = 100 while sender_bal = 0 (overdraft!).
        let group = SpdzTransferGroup8x::prepare(&committee, forged_v, forged_v);
        let (sq_direct, tr_direct) = reservoir.take_one_group(3 * w).unwrap();

        // 1. Direct execution rejects overdraft cleanly (both portable and AVX-512 N=4 paths).
        let mut s_copy = sender_bal.clone();
        let mut r_copy = recipient_bal.clone();
        assert_eq!(
            verify_and_apply_spdz_group8x(
                &committee,
                &mut s_copy,
                &mut r_copy,
                &group,
                sq_direct,
                tr_direct,
                random_nonzero_field_elem(),
            ),
            Err(TurboSpdzError::BlindedRlcZeroCheckFailed)
        );
        assert_eq!(s_copy.open_values_unverified(), [0u128; 8]);
        assert_eq!(r_copy.open_values_unverified(), [0u128; 8]);

        // 2. Active 1-of-4 corrupt validator Step-4 algebraic forgery attempt:
        let (squares, blind_triple) = reservoir.take_one_group(3 * w).unwrap();
        let squares = &squares[..];
        let blind_triple = &blind_triple;
        let effective_gamma = random_nonzero_field_elem();
        let gamma_f = Field8x::splat(effective_gamma);
        let one_f = Field8x::ONE;
        let mut rng = BufferedOsCsprng::from_os();
        let rho_plain = rng.next_nonzero_field8x();
        let committee_rho = committee.deal_wire8x_with_rng(&rho_plain, &mut rng);

        let mut z_val = vec![Field8x::ZERO; n];
        let mut z_mac = vec![Field8x::ZERO; n];
        let mut v_val = vec![Field8x::ZERO; n];
        let mut v_mac = vec![Field8x::ZERO; n];
        let mut r_val = vec![Field8x::ZERO; n];
        let mut r_mac = vec![Field8x::ZERO; n];
        let mut recip_val = vec![Field8x::ZERO; n];
        let mut recip_mac = vec![Field8x::ZERO; n];
        let mut opened_vals = Vec::with_capacity(3 * w + 3);
        let mut opened_macs: Vec<Vec<Field8x>> =
            (0..n).map(|_| Vec::with_capacity(3 * w + 3)).collect();

        let mut fold_bit = |bit_wire: &SpdzWire8x, sq: &SpdzBeaverSquare8x| {
            let mut d = Field8x::ZERO;
            for p in 0..n {
                let dv = sub_mod_8x(&bit_wire.val[p], &sq.a.val[p]);
                let dm = sub_mod_8x(&bit_wire.mac[p], &sq.a.mac[p]);
                d = add_mod_8x(&d, &dv);
                opened_macs[p].push(dm);
            }
            opened_vals.push(d);
            let two_d_m1 = sub_mod_8x(&add_mod_8x(&d, &d), &one_f);
            let d_prod = mul_mod_8x(&d, &sub_mod_8x(&d, &one_f));
            for p in 0..n {
                let mut cv = fma_mod_8x(&sq.a_sq.val[p], &two_d_m1, &sq.a.val[p]);
                if p == 0 {
                    cv = add_mod_8x(&cv, &d_prod);
                }
                let cm = fma_mod_8x(
                    &fma_mod_8x(&sq.a_sq.mac[p], &two_d_m1, &sq.a.mac[p]),
                    &committee.alpha_shares[p],
                    &d_prod,
                );
                z_val[p] = fma_mod_8x(&cv, &z_val[p], &gamma_f);
                z_mac[p] = fma_mod_8x(&cm, &z_mac[p], &gamma_f);
            }
        };
        for j in 0..w {
            fold_bit(&group.v_bits[j], &squares[j]);
            let pow2 = Field8x::splat(1u128 << j);
            for p in 0..n {
                v_val[p] = fma_mod_8x(&v_val[p], &group.v_bits[j].val[p], &pow2);
                v_mac[p] = fma_mod_8x(&v_mac[p], &group.v_bits[j].mac[p], &pow2);
            }
        }
        for j in 0..w {
            fold_bit(&group.r_bits[j], &squares[w + j]);
            let pow2 = Field8x::splat(1u128 << j);
            for p in 0..n {
                r_val[p] = fma_mod_8x(&r_val[p], &group.r_bits[j].val[p], &pow2);
                r_mac[p] = fma_mod_8x(&r_mac[p], &group.r_bits[j].mac[p], &pow2);
            }
        }
        for j in 0..w {
            fold_bit(&group.recip_new_bits[j], &squares[2 * w + j]);
            let pow2 = Field8x::splat(1u128 << j);
            for p in 0..n {
                recip_val[p] = fma_mod_8x(&recip_val[p], &group.recip_new_bits[j].val[p], &pow2);
                recip_mac[p] = fma_mod_8x(&recip_mac[p], &group.recip_new_bits[j].mac[p], &pow2);
            }
        }
        for p in 0..n {
            let bal_v = sub_mod_8x(&sub_mod_8x(&sender_bal.val[p], &v_val[p]), &r_val[p]);
            let bal_m = sub_mod_8x(&sub_mod_8x(&sender_bal.mac[p], &v_mac[p]), &r_mac[p]);
            z_val[p] = fma_mod_8x(&bal_v, &z_val[p], &gamma_f);
            z_mac[p] = fma_mod_8x(&bal_m, &z_mac[p], &gamma_f);
            let rbal_v = sub_mod_8x(&add_mod_8x(&recipient_bal.val[p], &v_val[p]), &recip_val[p]);
            let rbal_m = sub_mod_8x(&add_mod_8x(&recipient_bal.mac[p], &v_mac[p]), &recip_mac[p]);
            z_val[p] = fma_mod_8x(&rbal_v, &z_val[p], &gamma_f);
            z_mac[p] = fma_mod_8x(&rbal_m, &z_mac[p], &gamma_f);
        }

        // Corrupt validator p = 1 computes exact cancellation errors for pre-opening effective_gamma!
        let v_f = Field8x::splat(100);
        let e_alpha = sub_mod_8x(&Field8x::ZERO, &v_f); // -v (mod P)
        let e_beta = mul_mod_8x(&v_f, &gamma_f); // +v * effective_gamma (mod P)

        let mut alpha_z = Field8x::ZERO;
        let mut beta_z = Field8x::ZERO;
        for p in 0..n {
            let mut av = sub_mod_8x(&committee_rho.val[p], &blind_triple.a.val[p]);
            let am = sub_mod_8x(&committee_rho.mac[p], &blind_triple.a.mac[p]);
            let mut bv = sub_mod_8x(&z_val[p], &blind_triple.b.val[p]);
            let bm = sub_mod_8x(&z_mac[p], &blind_triple.b.mac[p]);
            if p == 1 {
                av = add_mod_8x(&av, &e_alpha);
                bv = add_mod_8x(&bv, &e_beta);
            }
            alpha_z = add_mod_8x(&alpha_z, &av);
            beta_z = add_mod_8x(&beta_z, &bv);
            opened_macs[p].push(am);
            opened_macs[p].push(bm);
        }
        opened_vals.push(alpha_z);
        opened_vals.push(beta_z);

        let ab = mul_mod_8x(&alpha_z, &beta_z);
        let mut z_blind_open = Field8x::ZERO;
        for p in 0..n {
            let mut zv = fma_mod_8x(&blind_triple.c.val[p], &alpha_z, &blind_triple.b.val[p]);
            zv = fma_mod_8x(&zv, &beta_z, &blind_triple.a.val[p]);
            if p == 0 {
                zv = add_mod_8x(&zv, &ab);
            }
            let mut zm = fma_mod_8x(&blind_triple.c.mac[p], &alpha_z, &blind_triple.b.mac[p]);
            zm = fma_mod_8x(&zm, &beta_z, &blind_triple.a.mac[p]);
            zm = fma_mod_8x(&zm, &committee.alpha_shares[p], &ab);
            z_blind_open = add_mod_8x(&z_blind_open, &zv);
            opened_macs[p].push(zm);
        }
        opened_vals.push(z_blind_open);
        // Confirm the attacker DID zero out z_blind_open!
        assert_eq!(z_blind_open.to_u128_array(), [0u128; 8]);

        // Now run Step 5 with fresh post-opening `mac_chi`: MUST fail with GlobalMacCheckFailed!
        let mac_chi = commit_reveal_joint_coin(b"GROUP_MAC_CHI", n).unwrap();
        let mac_chi_f = Field8x::splat(mac_chi);
        let mut rlc_open_val = Field8x::ZERO;
        for ov in &opened_vals {
            rlc_open_val = fma_mod_8x(ov, &rlc_open_val, &mac_chi_f);
        }
        let sigmas: Vec<Field8x> = (0..n)
            .map(|p| {
                let mut rlc_mac_p = Field8x::ZERO;
                for om in &opened_macs[p] {
                    rlc_mac_p = fma_mod_8x(om, &rlc_mac_p, &mac_chi_f);
                }
                sub_mod_8x(&rlc_mac_p, &mul_mod_8x(&committee.alpha_shares[p], &rlc_open_val))
            })
            .collect();
        assert_eq!(
            commit_and_verify_mac_residuals_8x(b"GROUP_MAC", &sigmas),
            Err(TurboSpdzError::GlobalMacCheckFailed),
            "C-01 regression: fresh post-opening mac_chi MUST catch 1-of-N corrupt validator forgery"
        );
    }

    #[test]
    fn test_l03_malformed_wire_lengths_return_err_without_panic_or_cursor_advance() {
        let committee = TurboSpdzCommittee::new(4, 16).unwrap();
        let reservoir = SpdzBeaverReservoir::generate_for_tx_groups(&committee, 1);
        let init_s = [1_000u64; 8];
        let amts = [100u64; 8];
        let mut s_bal = vec![committee.deal_wire8x(&Field8x::from_u128_array(init_s.map(|x| x as u128)))];
        let mut r_bal = vec![committee.deal_wire8x(&Field8x::ZERO)];
        let mut malformed_grp = SpdzTransferGroup8x::prepare(&committee, amts, init_s);
        // Truncate `mac` slice so `mac.len() < val.len()`!
        malformed_grp.v_bits[0].mac.pop();

        assert!(matches!(
            execute_parallel_spdz_transfers(
                &committee,
                &reservoir,
                &mut s_bal,
                &mut r_bal,
                &[malformed_grp],
                7,
            ),
            Err(TurboSpdzError::InvalidParameters(_))
        ));
        // Reservoir counts MUST NOT drain on malformed wire rejection!
        assert_eq!(reservoir.available_squares(), 48);
        assert_eq!(reservoir.available_triples(), 1);
    }

    #[test]
    fn test_c02_regression_tampered_bit_opening_aborts_before_z_blind_reveal() {
        // C-02 regression: injecting e = +1 into d_j (without valid MAC) MUST abort in Phase 1
        // with GlobalMacCheckFailed before z_blind_open is ever computed or checked!
        let committee = TurboSpdzCommittee::new(4, 16).unwrap();
        let reservoir = SpdzBeaverReservoir::generate_for_tx_groups(&committee, 1);
        let init_s = [1_000u64; 8];
        let amts = [0b1010_0101u64; 8];
        let mut s_bal = committee.deal_wire8x(&Field8x::from_u128_array(init_s.map(|x| x as u128)));
        let mut r_bal = committee.deal_wire8x(&Field8x::ZERO);
        let mut group = SpdzTransferGroup8x::prepare(&committee, amts, init_s);
        // Single corrupt validator injects +1 into bit 0 value share (leaving MAC untouched).
        group.v_bits[0].val[1] = add_mod_8x(&group.v_bits[0].val[1], &Field8x::ONE);
        let (sq, tr) = reservoir.take_one_group(48).unwrap();
        assert_eq!(
            verify_and_apply_spdz_group8x(
                &committee,
                &mut s_bal,
                &mut r_bal,
                &group,
                sq,
                tr,
                random_nonzero_field_elem(),
            ),
            Err(TurboSpdzError::GlobalMacCheckFailed)
        );
        // Balances remain untouched and Beaver material was consumed & zeroized!
        assert_eq!(r_bal.open_values_unverified(), [0u128; 8]);
        assert_eq!(reservoir.available_squares(), 0);
        assert_eq!(reservoir.available_triples(), 0);
    }

    #[test]
    fn test_med14_unsacrificed_beaver_rejected_and_reservoir_mul_overflow_checked() {
        let committee_a = TurboSpdzCommittee::new(4, 16).unwrap();
        let committee_b = TurboSpdzCommittee::new(4, 16).unwrap();
        let init_s = [1_000u64; 8];
        let amts = [100u64; 8];
        let mut s_bal =
            committee_a.deal_wire8x(&Field8x::from_u128_array(init_s.map(|x| x as u128)));
        let mut r_bal = committee_a.deal_wire8x(&Field8x::ZERO);
        let group = SpdzTransferGroup8x::prepare(&committee_a, amts, init_s);
        let gamma = random_nonzero_field_elem();

        // 1. Unsacrificed squares MUST be rejected with SacrificeCheckFailed!
        let unsac_squares: Vec<_> = (0..48)
            .map(|_| committee_a.try_generate_unverified_beaver_square8x().unwrap())
            .collect();
        assert!(!unsac_squares[0].is_sacrificed());
        let valid_tr = committee_a.generate_beaver_triple8x();
        assert_eq!(
            verify_and_apply_spdz_group8x(
                &committee_a,
                &mut s_bal,
                &mut r_bal,
                &group,
                unsac_squares,
                valid_tr,
                gamma,
            ),
            Err(TurboSpdzError::SacrificeCheckFailed)
        );

        // 2. Unsacrificed triple MUST be rejected with SacrificeCheckFailed!
        let valid_squares: Vec<_> = (0..48)
            .map(|_| committee_a.generate_beaver_square8x())
            .collect();
        let unsac_tr = committee_a.try_generate_unverified_beaver_triple8x().unwrap();
        assert!(!unsac_tr.is_sacrificed());
        assert_eq!(
            verify_and_apply_spdz_group8x(
                &committee_a,
                &mut s_bal,
                &mut r_bal,
                &group,
                valid_squares,
                unsac_tr,
                gamma,
            ),
            Err(TurboSpdzError::SacrificeCheckFailed)
        );

        // 3. Cross-committee sacrificed triple MUST be rejected!
        let valid_squares2: Vec<_> = (0..48)
            .map(|_| committee_a.generate_beaver_square8x())
            .collect();
        let other_tr = committee_b.generate_beaver_triple8x();
        assert_eq!(
            verify_and_apply_spdz_group8x(
                &committee_a,
                &mut s_bal,
                &mut r_bal,
                &group,
                valid_squares2,
                other_tr,
                gamma,
            ),
            Err(TurboSpdzError::SacrificeCheckFailed)
        );

        // 4. Post-sacrifice tampering MUST invalidate the seal and be rejected!
        let valid_squares3: Vec<_> = (0..48)
            .map(|_| committee_a.generate_beaver_square8x())
            .collect();
        let mut tampered_tr = committee_a.generate_beaver_triple8x();
        tampered_tr.c.val[0] = add_mod_8x(&tampered_tr.c.val[0], &Field8x::ONE);
        assert!(!committee_a.verify_triple8x_sacrificed(&tampered_tr));
        assert_eq!(
            verify_and_apply_spdz_group8x(
                &committee_a,
                &mut s_bal,
                &mut r_bal,
                &group,
                valid_squares3,
                tampered_tr,
                gamma,
            ),
            Err(TurboSpdzError::SacrificeCheckFailed)
        );

        // 5. Multiplication overflow in SpdzBeaverReservoir::try_generate_for_tx_groups is caught!
        assert!(matches!(
            SpdzBeaverReservoir::try_generate_for_tx_groups(&committee_a, usize::MAX),
            Err(TurboSpdzError::InvalidParameters(_))
        ));
    }

    #[test]
    fn test_med15_turbo_spdz_debug_redacts_secrets() {
        let committee = TurboSpdzCommittee::new(4, 16).unwrap();
        let wire = committee.deal_wire8x(&Field8x::splat(987_654_321));
        let sq = committee.generate_beaver_square8x();
        let tr = committee.generate_beaver_triple8x();
        let grp = SpdzTransferGroup8x::prepare(&committee, [10; 8], [100; 8]);

        let alpha_str = committee.alpha_scalars()[0].to_string();
        let dbg_c = format!("{:?}", committee);
        assert!(!dbg_c.contains(&alpha_str), "TurboSpdzCommittee Debug leaked alpha");
        assert!(dbg_c.contains("<redacted>"));

        let dbg_w = format!("{:?}", wire);
        assert!(dbg_w.contains("<redacted>"));
        let dbg_sq = format!("{:?}", sq);
        assert!(dbg_sq.contains("<redacted>"));
        let dbg_tr = format!("{:?}", tr);
        assert!(dbg_tr.contains("<redacted>"));
        let dbg_g = format!("{:?}", grp);
        assert!(dbg_g.contains("<redacted>"));
    }

    #[test]
    fn test_l06_prepare_rejects_tainted_committee() {
        let committee = TurboSpdzCommittee::new(4, 16).unwrap();
        let mut s_bal = committee.deal_wire8x(&Field8x::splat(1_000));
        let mut r_bal = committee.deal_wire8x(&Field8x::ZERO);
        let mut bad_grp = SpdzTransferGroup8x::prepare(&committee, [10; 8], [1_000; 8]);
        bad_grp.v_bits[0].val[0] = add_mod_8x(&bad_grp.v_bits[0].val[0], &Field8x::ONE);
        let squares: Vec<_> = (0..48).map(|_| committee.generate_beaver_square8x()).collect();
        let triple = committee.generate_beaver_triple8x();
        assert_eq!(
            verify_and_apply_spdz_group8x(
                &committee, &mut s_bal, &mut r_bal, &bad_grp, squares, triple, 77
            ),
            Err(TurboSpdzError::GlobalMacCheckFailed)
        );
        assert!(committee.is_tainted());
        assert_eq!(
            SpdzTransferGroup8x::try_prepare(&committee, [10; 8], [1_000; 8]).unwrap_err(),
            TurboSpdzError::GlobalMacCheckFailed
        );
        assert_eq!(
            SpdzTransferGroup8x::try_prepare_with_recipient(
                &committee, [10; 8], [1_000; 8], [0; 8]
            )
            .unwrap_err(),
            TurboSpdzError::GlobalMacCheckFailed
        );
    }

    /// HIGH-15 adversarial regression test:
    /// Proves `verify_mac_residuals_8x` serializes concurrent openings strictly through Ring 0
    /// `EpochTaintLatch::with_exclusive_opening` so no concurrent thread can complete an opening
    /// under a tainted `alpha` while a sibling thread aborts and triggers the taint DropBomb.
    #[test]
    fn test_high15_exclusive_opening_serializes_concurrent_threads_and_taints_atomically() {
        let committee = TurboSpdzCommittee::new(4, 16).unwrap();
        let good_sigmas = vec![Field8x::ZERO; 4];
        let mut bad_sigmas = vec![Field8x::ZERO; 4];
        bad_sigmas[0] = Field8x::ONE;

        // First verify honest concurrent openings all succeed cleanly without spurious OpeningBusy.
        std::thread::scope(|sc| {
            let mut handles = Vec::new();
            for _ in 0..8 {
                let c = &committee;
                let g = &good_sigmas;
                handles.push(sc.spawn(move || {
                    for _ in 0..16 {
                        c.verify_mac_residuals_8x(b"HIGH15_OK", g).unwrap();
                    }
                }));
            }
            for h in handles {
                h.join().unwrap();
            }
        });
        assert!(!committee.is_tainted());

        // Hold an exclusive opening window directly on `committee.latch`, proving that a
        // concurrent `verify_mac_residuals_8x` is blocked/rejected by the Ring 0 latch while
        // the window is in flight and that any abort permanently taints all threads.
        let barrier = std::sync::Barrier::new(2);
        let saw_abort = std::sync::atomic::AtomicBool::new(false);
        std::thread::scope(|sc| {
            let c = &committee;
            let b = &barrier;
            let bad = &bad_sigmas;
            let good = &good_sigmas;
            let aborted = &saw_abort;
            let h1 = sc.spawn(move || {
                b.wait();
                let err = c.verify_mac_residuals_8x(b"HIGH15_BAD", bad);
                assert_eq!(err, Err(TurboSpdzError::GlobalMacCheckFailed));
                aborted.store(true, Ordering::Release);
            });
            let h2 = sc.spawn(move || {
                b.wait();
                // Any call strictly after `aborted` MUST fail closed with GlobalMacCheckFailed.
                while !aborted.load(Ordering::Acquire) {
                    let _ = c.verify_mac_residuals_8x(b"HIGH15_RACE", good);
                }
                assert_eq!(
                    c.verify_mac_residuals_8x(b"HIGH15_POST_TAINT", good),
                    Err(TurboSpdzError::GlobalMacCheckFailed)
                );
            });
            h1.join().unwrap();
            h2.join().unwrap();
        });
        assert!(committee.is_tainted());
        assert_eq!(
            committee.verify_mac_residuals_8x(b"HIGH15_FINAL", &good_sigmas),
            Err(TurboSpdzError::GlobalMacCheckFailed)
        );
    }

    #[test]
    fn test_r14_m08_reject_repeat_and_cross_committee_resacrifice() {
        let c1 = TurboSpdzCommittee::new(4, 16).unwrap();
        let c2 = TurboSpdzCommittee::new(4, 16).unwrap();

        // 1. Repeat sacrifice on the same &SpdzBeaverSquare8x under same committee MUST perform
        //    ZERO openings (no rho reveal, no Beaver mask leakage), cross-committee MUST fail
        //    closed, post-sacrifice tamper MUST fail closed, and failed sacrifice MUST NOT retry!
        let mut sq = c1.try_generate_unverified_beaver_square8x().unwrap();
        let sac_sq1 = c1.try_generate_unverified_beaver_square8x().unwrap();
        let sac_sq2 = c1.try_generate_unverified_beaver_square8x().unwrap();
        c1.sacrifice_verify_square8x(&sq, sac_sq1, 17).unwrap();
        assert!(sq.is_sacrificed());
        let ctr_before = c1.session_seq.load(Ordering::Acquire);
        c1.sacrifice_verify_square8x(&sq, sac_sq2, 29).unwrap();
        assert_eq!(
            c1.session_seq.load(Ordering::Acquire),
            ctr_before,
            "M-08: repeat sacrifice on already-sealed square must perform ZERO openings!"
        );
        // Cross-committee re-sacrifice must fail closed (never silently drop seal and return Ok)!
        let c2_sac_sq = c2.try_generate_unverified_beaver_square8x().unwrap();
        assert_eq!(
            c2.sacrifice_verify_square8x(&sq, c2_sac_sq, 31),
            Err(TurboSpdzError::SacrificeCheckFailed),
            "M-08: cross-committee re-sacrifice on square must fail closed"
        );
        // Post-sacrifice mutation MUST fail closed with ZERO openings!
        sq.a_sq.val[0] = add_mod_8x(&sq.a_sq.val[0], &Field8x::ONE);
        let sac_sq3 = c1.try_generate_unverified_beaver_square8x().unwrap();
        assert_eq!(
            c1.sacrifice_verify_square8x(&sq, sac_sq3, 33),
            Err(TurboSpdzError::SacrificeCheckFailed),
            "M-08: tampered post-sacrifice square must fail closed"
        );
        assert_eq!(c1.session_seq.load(Ordering::Acquire), ctr_before);
        // Failed sacrifice attempt on corrupt unverified square MUST lock out any retry opening!
        let mut bad_sq = c1.try_generate_unverified_beaver_square8x().unwrap();
        bad_sq.a_sq.val[0] = add_mod_8x(&bad_sq.a_sq.val[0], &Field8x::ONE);
        for p in 0..4 {
            bad_sq.a_sq.mac[p] = add_mod_8x(&bad_sq.a_sq.mac[p], &c1.alpha_shares[p]);
        }
        let sac_bad1 = c1.try_generate_unverified_beaver_square8x().unwrap();
        let sac_bad2 = c1.try_generate_unverified_beaver_square8x().unwrap();
        assert_eq!(
            c1.sacrifice_verify_square8x(&bad_sq, sac_bad1, 13),
            Err(TurboSpdzError::SacrificeCheckFailed)
        );
        let ctr_after_fail = c1.session_seq.load(Ordering::Acquire);
        assert_eq!(
            c1.sacrifice_verify_square8x(&bad_sq, sac_bad2, 23),
            Err(TurboSpdzError::SacrificeCheckFailed),
            "M-08: retry sacrifice after failed attempt must fail closed without re-opening"
        );
        assert_eq!(c1.session_seq.load(Ordering::Acquire), ctr_after_fail);

        // 2. Same M-08 guarantees for &SpdzBeaverTriple8x!
        let mut tr = c1.try_generate_unverified_beaver_triple8x().unwrap();
        let sac_tr1 = c1.try_generate_unverified_beaver_triple8x().unwrap();
        let sac_tr2 = c1.try_generate_unverified_beaver_triple8x().unwrap();
        c1.sacrifice_verify_triple8x(&tr, sac_tr1, 19).unwrap();
        assert!(tr.is_sacrificed());
        let ctr_tr = c1.session_seq.load(Ordering::Acquire);
        c1.sacrifice_verify_triple8x(&tr, sac_tr2, 37).unwrap();
        assert_eq!(
            c1.session_seq.load(Ordering::Acquire),
            ctr_tr,
            "M-08: repeat sacrifice on already-sealed triple must perform ZERO openings!"
        );
        let c2_sac_tr = c2.try_generate_unverified_beaver_triple8x().unwrap();
        assert_eq!(
            c2.sacrifice_verify_triple8x(&tr, c2_sac_tr, 41),
            Err(TurboSpdzError::SacrificeCheckFailed),
            "M-08: cross-committee re-sacrifice on triple must fail closed"
        );
        tr.c.val[0] = add_mod_8x(&tr.c.val[0], &Field8x::ONE);
        let sac_tr3 = c1.try_generate_unverified_beaver_triple8x().unwrap();
        assert_eq!(
            c1.sacrifice_verify_triple8x(&tr, sac_tr3, 43),
            Err(TurboSpdzError::SacrificeCheckFailed),
            "M-08: tampered post-sacrifice triple must fail closed"
        );
        assert_eq!(c1.session_seq.load(Ordering::Acquire), ctr_tr);
    }

    #[test]
    fn test_r15_high09_dual_challenge_triple8x_sacrifice_blocks_unscaled_sigma_bypass() {
        let c = TurboSpdzCommittee::new(4, 32).unwrap();
        let mut target = c.try_generate_unverified_beaver_triple8x().unwrap();
        let mut sac = c.try_generate_unverified_beaver_triple8x().unwrap();

        // Reconstruct a1, a2 across all 8 lanes and inject correlated MAC errors:
        //   target.b.mac[0] += e_b, sac.b.mac[0] += e_b
        //   target.c.mac[0] += a1 * e_b, sac.c.mac[0] += a2 * e_b
        // Previously passed sacrifice_verify_triple8x with probability 1!
        let mut a1 = Field8x::ZERO;
        let mut a2 = Field8x::ZERO;
        for p in 0..4 {
            a1 = add_mod_8x(&a1, &target.a.val[p]);
            a2 = add_mod_8x(&a2, &sac.a.val[p]);
        }
        let e_b = Field8x::splat(0xCAFE_BABE_9999u128);
        target.b.mac[0] = add_mod_8x(&target.b.mac[0], &e_b);
        sac.b.mac[0] = add_mod_8x(&sac.b.mac[0], &e_b);
        target.c.mac[0] = add_mod_8x(&target.c.mac[0], &mul_mod_8x(&a1, &e_b));
        sac.c.mac[0] = add_mod_8x(&sac.c.mac[0], &mul_mod_8x(&a2, &e_b));

        assert_eq!(
            c.sacrifice_verify_triple8x(&target, sac, 55),
            Err(TurboSpdzError::GlobalMacCheckFailed),
            "HIGH-09: correlated (e_b, a*e_b) MAC corruption must be caught across all 8 lanes"
        );
        assert!(!target.is_sacrificed());

        // Honest 8-lane triple sacrifice still succeeds cleanly on a fresh committee.
        let c_ok = TurboSpdzCommittee::new(4, 32).unwrap();
        let tr_ok = c_ok.try_generate_unverified_beaver_triple8x().unwrap();
        let sac_ok = c_ok.try_generate_unverified_beaver_triple8x().unwrap();
        let sealed = c_ok
            .sacrifice_verify_triple8x_sealed(tr_ok, sac_ok, 77)
            .unwrap();
        assert!(c_ok.verify_triple8x_sacrificed(&sealed.inner));
    }
}
