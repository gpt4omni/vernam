//! Ultra-Fast Shielded IT-MPC & Algebraic Batching Engine for Vernam (VRNM).
//!
//! Pushes **information-theoretically private `(2, 4)` Shamir Shielded IT-MPC transfers**
//! (honest-majority `t = 2`, `f = 1` corrupt validator out of `N = 4`; hidden balances, hidden
//! 52-bit amounts, hidden recipients across `K = 16` anonymity buckets over the Mersenne prime
//! field `F_(2^127 - 1)` with zero zk-SNARKs and zero external crates; sender ownership tags and
//! replay nullifiers use Minicrypt `SHA3-256`) using three textbook IT-MPC algebraic breakthroughs
//! plus a zero-allocation persistent multi-core sharded bucket pool:
//!
//! 1. **Beaver Square Pairs ([`BeaverSquare`]: `([a], [a^2])`) for ALL Boolean Checks**:
//!    - Every bit check (`52` amount bits `v_j`, `52` remainder bits `r_j`, `52` recipient
//!      post-credit bits, `16` selector bits `s_k`) proves `x * (x - 1) = x^2 - x == 0`.
//!    - Using a single-use sacrificed Beaver Square Pair `([a], [a^2])` requires only **1 opening**
//!      `d = x - a` (dual degree-1 parity verified with zero `inv_mod` and zero `mul_mod` via
//!      `2*y2 - y1 == y3` and `2*y3 - y2 == y4`):
//!      `[x^2] = [a^2] + 2*d*[a] + d^2 (mod P)` and `[x*(x - 1)] = [a^2] + (2*d - 1)*[a] + d*(d - 1)`.
//!    - Cuts bit-proof openings, multiplications, and correlated-randomness RAM traffic in HALF.
//!
//! 2. **Blinded Schwartz-Zippel Random Linear Combination (RLC) Batch Zero-Check**:
//!    - Combines ALL 175 per-transfer invariant checks (`172` bit checks + `1` sender balance
//!      conservation + `1` recipient post-credit conservation + `1` selector sum) into a single
//!      secret-shared polynomial evaluated via Horner's rule at a fresh non-zero OS-random challenge
//!      `gamma in F_(2^127 - 1)`: `[Z] = sum_i gamma^i * [check_i] (mod P)`.
//!    - Proves `[rho] != 0` via `[rho * rho_inv] == 1` (`HIGH-10`), then multiplies `[Z]` by `[rho]`
//!      via a single-use [`BeaverTriple4`] (`[Z_blind] = [rho * Z]`) and opens ONLY `[Z_blind]` ->
//!      **MUST equal `0`**. If any check fails (`Z != 0`), `rho * Z` is uniformly distributed in
//!      `F_p^*`, leaking ZERO bits about `B_sender` or concurrent incoming credits!
//!    - Information-theoretic soundness: by Schwartz-Zippel, if ANY single check is non-zero,
//!      `Pr[Z == 0] <= 174 / (2^127 - 2) < 2^-119`, unconditionally secure against unbounded compute.
//!
//! 3. **16-Slot Blinded Recipient Update with Shared `[v]` Opening ([`BeaverStar16`])**:
//!    - All 16 blinded credits `[s_k * v]` (`k = 0..15`) multiply against the **same** secret `[v]`.
//!    - Using a single-use sacrificed Shared-Factor Beaver Star `([b_v], [a_0..a_15], [c_0..c_15])`
//!      where `c_k = a_k * b_v (mod P)`, `beta = v - b_v` is opened **ONCE** (saving 15 openings),
//!      followed by the 16 openings `alpha_k = s_k - a_k`.
//!
//! # Offline Preprocessing Scope (L-12)
//! In-process Beaver square, star, and triple reservoirs are populated by a simulated trusted
//! dealer and verified by mandatory Beaver sacrifice checks (`HIGH-10`). Multi-party production
//! deployments MUST provision correlated randomness via distributed offline preprocessing.
//!
//! 4. **Persistent Multi-Core Sharded Bucket Pool ([`TurboShieldedCluster`])**:
//!    - Spawns persistent OS worker threads ONCE (sized to `available_parallelism()`), statically
//!      partitioned across disjoint anonymity buckets with cache-line-aligned slots, zero lock
//!      contention, zero per-batch thread spawn overhead, zero heap allocations inside
//!      [`execute_transfer_in_bucket`], atomic all-or-nothing batch rollback, mandatory sender
//!      ownership authorization + persistent replay nullifiers, and panic-safe `Drop` shutdown.

use std::cell::{RefCell, UnsafeCell};
use std::collections::HashSet;
use std::fmt;
use std::fs::File;
use std::io::Read;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering, compiler_fence};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::JoinHandle;
use std::time::Instant;

use crate::ct_hardening::ct_eq_bytes;
use crate::field::{PRIME_P, add_mod, sub_mod, try_inv_mod, zeroize_slice, zeroize_u128};
#[cfg(test)]
use crate::field::mul_mod;
use crate::keccak::sha3_256;

// ============================================================================
// Constants & Core Types
// ============================================================================

/// Fixed validator count for active-secure `(2, 4)` Shamir IT-MPC.
pub const TURBO_NUM_VALIDATORS: usize = 4;

/// Active-secure honest-majority threshold `t = 2` (`f = 1` corrupt validator out of `N = 4`).
///
/// Security boundary (`C-02`):
/// - With `N = 4` and `t = 2` (degree-1 polynomials), there are `N - t = 2` independent parity
///   checks (`2*y2 - y1 == y3` and `2*y3 - y2 == y4`), making any 2-of-4 `L_0(x)` parity bypass
///   mathematically impossible. Privacy holds against any single corrupt validator (`f = 1`);
///   for dishonest-majority `(N - 1)` privacy + integrity, use full-threshold SPDZ (`spdz_mpc.rs`
///   / `turbo_spdz.rs`).
pub const TURBO_THRESHOLD: usize = 2;

/// Fixed 52-bit confidential range proof width (`0 <= v < 2^52`, covering > 21M VRNM supply).
pub const TURBO_RANGE_BITS: usize = 52;

/// Fixed anonymity bucket size (`K = 16` accounts updated blindly per transfer).
pub const TURBO_BUCKET_SIZE: usize = 16;

/// Exact number of Beaver Square Pairs consumed per confidential transfer:
/// `52` amount bits + `52` remainder bits + `52` recipient post-credit bits + `16` selector bits = `172`.
pub const SQUARES_PER_TURBO_TX: usize = 3 * TURBO_RANGE_BITS + TURBO_BUCKET_SIZE;

/// Exact number of invariant checks batched into a single Schwartz-Zippel RLC opening:
/// `172` bit checks + `1` sender balance conservation + `1` recipient post-credit conservation +
/// `1` selector sum check = `175`.
pub const CHECKS_PER_TURBO_TX: usize = SQUARES_PER_TURBO_TX + 3;

/// Exact number of Beaver Stars consumed per confidential transfer (`1` per 16-slot credit).
pub const STARS_PER_TURBO_TX: usize = 1;

/// Exact number of Beaver Triples consumed per confidential transfer:
/// `16` recipient-balance inner-product triples (`[s_k * B'_k]`) + `1` blinding triple
/// (`[rho * Z]`) + `1` non-zero proof triple (`[rho * rho_inv] == 1`) = `18`.
pub const TRIPLES_PER_TURBO_TX: usize = TURBO_BUCKET_SIZE + 2;

/// Exact number of `(2, 4)` openings per full 52-bit + 16-slot confidential transfer:
/// `172` square openings + `36` triple openings (`32` recipient balance + `2` blinding +
/// `2` `[rho * rho_inv]`) + `2` RLC/non-zero openings + `1` shared `beta` + `16` `alpha_k` = `227`.
pub const OPENINGS_PER_TURBO_TX: usize =
    SQUARES_PER_TURBO_TX + 2 * TRIPLES_PER_TURBO_TX + 2 + 1 + TURBO_BUCKET_SIZE;

/// Baseline openings per transfer in unbatched 52-bit Beaver-triple IT-MPC (`3*52*2 + 16*2 + 16*2 + 16*2 + 1 = 409`).
pub const BASELINE_OPENINGS_PER_TX: usize = 409;

/// Total fanout width of [`BeaverStar32`] (`16` blinded sender debits + `16` blinded recipient
/// credits = `32` products sharing a single `beta = v - b_v` opening).
pub const TURBO_SYMMETRIC_STAR_SLOTS: usize = 2 * TURBO_BUCKET_SIZE;

/// Exact number of Beaver Square Pairs consumed per symmetric blinded transfer:
/// `52` amount bits + `52` remainder bits + `52` recipient post-credit bits + `16` sender selector
/// bits + `16` recipient selector bits = `188`.
pub const SQUARES_PER_SYMMETRIC_TX: usize = 3 * TURBO_RANGE_BITS + 2 * TURBO_BUCKET_SIZE;

/// Exact number of invariant checks batched into a single blinded Schwartz-Zippel RLC opening
/// per symmetric blinded transfer:
/// `188` bit checks + `1` sender balance (`B_sender - v - r == 0`) + `1` recipient post-credit
/// balance (`B_recip_post - recip_new == 0`) + `1` sender selector sum + `1` recipient selector
/// sum + `1` `amount_share - v == 0` = `193`.
pub const CHECKS_PER_SYMMETRIC_TX: usize = SQUARES_PER_SYMMETRIC_TX + 5;

/// Exact number of [`BeaverStar32`] stars consumed per symmetric blinded transfer (`1`).
pub const STARS32_PER_SYMMETRIC_TX: usize = 1;

/// Exact number of [`BeaverTriple4`] triples consumed per symmetric blinded transfer:
/// `16` sender-balance triples (`[e_k * B_k]`) + `16` recipient-balance triples (`[s_k * B'_k]`) +
/// `1` RLC blinding triple (`[rho * Z]`) + `1` non-zero proof triple (`[rho * rho_inv] == 1`) = `34`.
pub const TRIPLES_PER_SYMMETRIC_TX: usize = 2 * TURBO_BUCKET_SIZE + 2;

/// Exact number of `(2, 4)` openings per full symmetric blinded sender + recipient transfer:
/// `188` square openings + `64` sender/recipient balance inner-product openings + `33`
/// [`BeaverStar32`] openings + `4` blinding/non-zero triple openings + `2` RLC/non-zero openings = `291`.
pub const OPENINGS_PER_SYMMETRIC_TX: usize =
    SQUARES_PER_SYMMETRIC_TX + 2 * (2 * TURBO_BUCKET_SIZE) + (1 + TURBO_SYMMETRIC_STAR_SLOTS) + 4 + 2;

const _: () = assert!(CHECKS_PER_TURBO_TX == 175);
const _: () = assert!(OPENINGS_PER_TURBO_TX == 227);
const _: () = assert!(CHECKS_PER_SYMMETRIC_TX == 193);
const _: () = assert!(OPENINGS_PER_SYMMETRIC_TX == 291);

/// Stack-allocated `(2, 4)` Shamir share tuple `[P(1), P(2), P(3), P(4)]` (64 bytes = 1 cache line).
pub type Share4 = [u128; TURBO_NUM_VALIDATORS];

// ============================================================================
// Errors
// ============================================================================

/// Errors returned by the Vernam Turbo Shielded IT-MPC engine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TurboShieldedError {
    /// Invalid configuration or protocol parameter.
    InvalidParameters(&'static str),
    /// Field element is outside canonical range `[0, PRIME_P)`.
    FieldElementOutOfRange,
    /// `(2, 4)` Shamir shares failed dual degree-1 Lagrange parity verification (tampered or corrupted).
    InconsistentShares,
    /// Offline [`TurboBeaverBank`] lacks enough single-use Beaver Square Pairs.
    BeaverSquaresExhausted { needed: usize, available: usize },
    /// Offline [`TurboBeaverBank`] lacks enough single-use Shared-Factor Beaver Stars.
    BeaverStarsExhausted { needed: usize, available: usize },
    /// Offline [`TurboBeaverBank`] lacks enough single-use Beaver Triples.
    BeaverTriplesExhausted { needed: usize, available: usize },
    /// Beaver sacrifice check failed on offline correlated randomness (`HIGH-10`).
    BeaverSacrificeFailed,
    /// Anonymity bucket ID out of range.
    InvalidBucket { bucket_id: usize },
    /// Slot index inside an anonymity bucket is out of range.
    InvalidSlot { slot: usize },
    /// Sender ownership authorization tag is missing, unregistered, or invalid (`HIGH-10`).
    UnauthorizedSender,
    /// Transfer request nullifier was already spent (replay attack blocked, `HIGH-10`).
    ReplayNullifierDetected,
    /// Schwartz-Zippel batched RLC zero-check (or `[rho * rho_inv] == 1` non-zero proof) failed.
    RlcCheckFailed,
}

impl fmt::Display for TurboShieldedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for TurboShieldedError {}

// ============================================================================
// Internal Zeroization & Pure OS Entropy Helpers
// ============================================================================

struct BufferedUrandom {
    file: File,
    buf: [u8; 4096],
    pos: usize,
}

impl BufferedUrandom {
    fn new() -> Self {
        Self {
            file: File::open("/dev/urandom").expect("failed to open /dev/urandom"),
            buf: [0u8; 4096],
            pos: 4096,
        }
    }

    #[inline]
    fn fill_bytes(&mut self, out: &mut [u8]) {
        if out.len() >= self.buf.len() {
            self.file
                .read_exact(out)
                .expect("failed to read from /dev/urandom");
            return;
        }
        let avail = self.buf.len() - self.pos;
        if out.len() <= avail {
            out.copy_from_slice(&self.buf[self.pos..self.pos + out.len()]);
            zeroize_slice(&mut self.buf[self.pos..self.pos + out.len()]);
            self.pos += out.len();
        } else {
            self.file
                .read_exact(&mut self.buf)
                .expect("failed to read from /dev/urandom");
            self.pos = 0;
            out.copy_from_slice(&self.buf[..out.len()]);
            zeroize_slice(&mut self.buf[..out.len()]);
            self.pos = out.len();
        }
    }
}

impl Drop for BufferedUrandom {
    fn drop(&mut self) {
        zeroize_slice(&mut self.buf);
    }
}

thread_local! {
    static URANDOM_BUF: RefCell<BufferedUrandom> = RefCell::new(BufferedUrandom::new());
}

/// Fill `buf` directly from OS cryptographic randomness (`/dev/urandom`) using a
/// thread-local zeroized buffer (zero PRNG, minimal syscall overhead).
#[inline]
fn fill_os_random_fast(buf: &mut [u8]) {
    URANDOM_BUF.with(|cell| {
        cell.borrow_mut().fill_bytes(buf);
    });
}

/// Sample a fresh uniform non-zero secret-shared blinding scalar pair `([rho], [rho_inv])`
/// (`rho in [1, PRIME_P)`, `rho * rho_inv == 1 mod PRIME_P`) using pure OS entropy (`HIGH-10`).
#[inline]
fn random_nonzero_pair_share4_fast() -> (Share4, Share4) {
    let mut raw = [0u8; 48];
    fill_os_random_fast(&mut raw);
    let mut b0 = [0u8; 16];
    let mut b1 = [0u8; 16];
    let mut b2 = [0u8; 16];
    b0.copy_from_slice(&raw[0..16]);
    b1.copy_from_slice(&raw[16..32]);
    b2.copy_from_slice(&raw[32..48]);
    zeroize_slice(&mut raw);

    let c0_cand = u128::from_le_bytes(b0) & PRIME_P;
    let c1_cand = u128::from_le_bytes(b1) & PRIME_P;
    let d1_cand = u128::from_le_bytes(b2) & PRIME_P;
    zeroize_slice(&mut b0);
    zeroize_slice(&mut b1);
    zeroize_slice(&mut b2);

    let mut c0 = if c0_cand > 0 && c0_cand < PRIME_P {
        c0_cand
    } else {
        random_nonzero_challenge()
    };
    let mut c1 = if c1_cand < PRIME_P {
        c1_cand
    } else {
        random_field_elem_fast()
    };
    let mut d0 = try_inv_mod(c0).expect("c0 in [1, PRIME_P) is always invertible");
    let mut d1 = if d1_cand < PRIME_P {
        d1_cand
    } else {
        random_field_elem_fast()
    };

    let rho = TurboLagrange2Of4::eval_poly_deg1(c0, c1);
    let rho_inv = TurboLagrange2Of4::eval_poly_deg1(d0, d1);
    zeroize_u128(&mut c0);
    zeroize_u128(&mut c1);
    zeroize_u128(&mut d0);
    zeroize_u128(&mut d1);
    (rho, rho_inv)
}

/// Sample one uniform canonical element in `[0, PRIME_P)` via unbiased rejection sampling.
#[inline]
fn random_field_elem_fast() -> u128 {
    let mut bytes = [0u8; 16];
    loop {
        fill_os_random_fast(&mut bytes);
        let cand = u128::from_le_bytes(bytes) & PRIME_P;
        if cand < PRIME_P {
            zeroize_slice(&mut bytes);
            return cand;
        }
    }
}

/// Sample one uniform non-zero challenge scalar in `[1, PRIME_P)` from OS entropy.
#[inline]
pub fn random_nonzero_challenge() -> u128 {
    loop {
        let g = random_field_elem_fast();
        if g != 0 {
            return g;
        }
    }
}

/// Fill `out` with uniform unbiased elements in `[0, PRIME_P)` via batched `/dev/urandom` reads.
fn fill_random_field_elems(out: &mut [u128]) {
    const CHUNK_ELEMS: usize = 2048;
    let mut raw = [0u8; CHUNK_ELEMS * 16];
    let mut b = [0u8; 16];
    for chunk in out.chunks_mut(CHUNK_ELEMS) {
        let byte_len = chunk.len() * 16;
        fill_os_random_fast(&mut raw[..byte_len]);
        for (dst, bytes_slice) in chunk.iter_mut().zip(raw[..byte_len].chunks_exact(16)) {
            b.copy_from_slice(bytes_slice);
            let cand = u128::from_le_bytes(b) & PRIME_P;
            *dst = if cand < PRIME_P {
                cand
            } else {
                random_field_elem_fast()
            };
        }
    }
    zeroize_slice(&mut b);
    zeroize_slice(&mut raw);
}

/// Volatile wipe for a single [`Share4`] without issuing a fence (caller fences once per batch).
#[inline(always)]
fn zeroize_share4_nofence(shares: &mut Share4) {
    for elem in shares.iter_mut() {
        // SAFETY: `elem` is a valid mutable reference to an initialized `u128`.
        unsafe { std::ptr::write_volatile(elem, 0u128) };
    }
}

/// Volatile wipe for a single [`Share4`] with a trailing `SeqCst` compiler fence.
#[inline(always)]
fn zeroize_share4(shares: &mut Share4) {
    zeroize_share4_nofence(shares);
    compiler_fence(Ordering::SeqCst);
}

/// Volatile wipe for a slice of [`Share4`] tuples with a single trailing `SeqCst` fence.
#[inline]
fn zeroize_share4_slice(slice: &mut [Share4]) {
    for shares in slice.iter_mut() {
        zeroize_share4_nofence(shares);
    }
    compiler_fence(Ordering::SeqCst);
}

/// Volatile wipe for a slice of `u128` values with a single trailing `SeqCst` fence.
#[inline]
fn zeroize_u128_slice(slice: &mut [u128]) {
    for elem in slice.iter_mut() {
        // SAFETY: `elem` is a valid mutable reference to an initialized `u128`.
        unsafe { std::ptr::write_volatile(elem, 0u128) };
    }
    compiler_fence(Ordering::SeqCst);
}

// ============================================================================
// Branchless Mersenne F_(2^127 - 1) Arithmetic (Lazy Reduction in [0, PRIME_P])
// ============================================================================

/// Branchless Mersenne multiplication for `a, b <= PRIME_P` returning `r <= PRIME_P` with
/// `r === a * b (mod PRIME_P)`.
///
/// Proof of bound `r <= PRIME_P` without any conditional branch:
/// - `a0, b0 <= 2^64 - 1`, `a1, b1 <= 2^63 - 1`.
/// - `lo = a0 * b0 <= 2^128 - 2^65 + 1`.
/// - `hi = a1 * b1 <= 2^126 - 2^64 + 1`, so `hi << 1 <= 2^127 - 2^65 + 2`.
/// - `mid = a1*b0 + a0*b1 <= 2^128 - 3*2^64 + 2` (fits in `u128`).
/// - `s1 = (lo & P) + (hi << 1) <= 2^128 - 2^65 + 1 < 2^128`.
/// - `s2 = ((mid & ((1<<63)-1)) << 64) + (mid >> 63) + (lo >> 127) <= 2^127 + 2^64 < 2^128`.
/// - `u = (s1 & P) + (s2 & P) + (s1 >> 127) + (s2 >> 127)`:
///   - If `s2 >= 2^127`: `s2 & P <= 2^64`, so `u <= 2^127 + 2^64 + 1 < 2^128 - 1`.
///   - If `s2 < 2^127` and `s1 >= 2^127`: `s1 & P <= 2^127 - 2^65 + 1`, so `u <= 2^128 - 2^65 + 1`.
///   - If `s2 < 2^127` and `s1 < 2^127`: `u <= 2^128 - 2`.
/// - Hence `u <= 2^128 - 2` in ALL cases, so `(u & P) + (u >> 127) <= 2^127 - 1 = PRIME_P`.
#[inline(always)]
const fn mul_unreduced(a: u128, b: u128) -> u128 {
    let a0 = a & 0xFFFF_FFFF_FFFF_FFFF;
    let a1 = a >> 64;
    let b0 = b & 0xFFFF_FFFF_FFFF_FFFF;
    let b1 = b >> 64;

    let lo = a0 * b0;
    let hi = a1 * b1;
    let mid = (a1 * b0) + (a0 * b1);

    let s1 = (lo & PRIME_P) + (hi << 1);
    let s2 = ((mid & ((1u128 << 63) - 1)) << 64) + (mid >> 63) + (lo >> 127);

    let u = (s1 & PRIME_P) + (s2 & PRIME_P) + (s1 >> 127) + (s2 >> 127);
    (u & PRIME_P) + (u >> 127)
}

/// Branchless Mersenne addition for `a, b <= PRIME_P` returning `r <= PRIME_P` with
/// `r === a + b (mod PRIME_P)`.
///
/// Since `a + b <= 2 * PRIME_P = 2^128 - 2`, `(s & P) + (s >> 127) <= 2^127 - 1 = PRIME_P`.
#[inline(always)]
const fn add_unreduced(a: u128, b: u128) -> u128 {
    let s = a + b;
    (s & PRIME_P) + (s >> 127)
}

/// Branchlessly canonicalize an unreduced element `x <= PRIME_P` into `[0, PRIME_P)`.
#[inline(always)]
const fn canon_le_p(x: u128) -> u128 {
    let carry = (x + 1) >> 127;
    (x + carry) & PRIME_P
}

/// Exact branchless canonical `(a * b) mod PRIME_P` for `a, b <= PRIME_P`.
#[inline(always)]
const fn mul_mod_fast(a: u128, b: u128) -> u128 {
    canon_le_p(mul_unreduced(a, b))
}

// ============================================================================
// 1. Compile-Time Active-Secure `(2, 4)` Shamir Lagrange & Zero-Mul Verification
// ============================================================================

/// Compile-time active-secure `(2, 4)` honest-majority Shamir interpolator & degree-1 dual-parity
/// verifier over `F_(2^127 - 1)` for evaluation points `x = 1, 2, 3, 4` (HIGH-09: unambiguously
/// `(2, 4)` degree-1 with `f = 1` single-validator privacy; for `(N - 1)` dishonest-majority
/// privacy use `spdz_mpc.rs` / `turbo_spdz.rs`).
///
/// C-02: Enforces degree-1 polynomials (`t = 2`, `N = 4`, `f = 1` honest majority) with TWO
/// independent parity equations (`2*y2 - y1 == y3` AND `2*y3 - y2 == y4`), making any 2-of-4
/// `L_0(x) = (x-1)(x-2)/2` parity bypass mathematically impossible.
///
/// Zero `inv_mod`, zero `mul_mod`, and zero heap allocation on every split, parity check,
/// and secret reconstruction.
pub struct TurboLagrange2Of4;

impl TurboLagrange2Of4 {
    /// Compile-time Lagrange basis coefficients at `x = 0` for `x = 1, 2`: `[2, P - 1]`.
    pub const ORIGIN_COEFFS: [u128; 2] = [2, PRIME_P - 1];

    /// First degree-1 parity check vector `[1, P - 2, 1, 0]` (`y1 - 2*y2 + y3 == 0 mod P`).
    pub const PARITY_COEFFS: [u128; 4] = [1, PRIME_P - 2, 1, 0];

    /// Second independent degree-1 parity check vector `[0, 1, P - 2, 1]` (`y2 - 2*y3 + y4 == 0 mod P`).
    pub const PARITY_COEFFS_2: [u128; 4] = [0, 1, PRIME_P - 2, 1];

    /// Evaluate active-secure degree-1 Shamir polynomial `c0 + c1*x (mod P)` at `x = 1, 2, 3, 4`
    /// using pure additions (HIGH-09: no silently discarded `c2` coefficient!).
    #[inline(always)]
    pub const fn eval_poly_deg1(c0: u128, c1: u128) -> Share4 {
        let y1 = add_mod(c0, c1);
        let y2 = add_mod(y1, c1);
        let y3 = add_mod(y2, c1);
        let y4 = add_mod(y3, c1);
        [y1, y2, y3, y4]
    }

    /// Split a canonical field secret in `[0, PRIME_P)` into a stack-allocated `(2, 4)` [`Share4`].
    #[inline]
    pub fn split_secret(secret: u128) -> Result<Share4, TurboShieldedError> {
        if secret >= PRIME_P {
            return Err(TurboShieldedError::FieldElementOutOfRange);
        }
        let mut r = [0u128; 1];
        fill_random_field_elems(&mut r);
        let shares = Self::eval_poly_deg1(secret, r[0]);
        zeroize_u128_slice(&mut r);
        Ok(shares)
    }

    /// Verify all 4 shares are `< PRIME_P` and satisfy BOTH degree-1 parity identities:
    /// `2*y2 - y1 == y3 (mod P)` AND `2*y3 - y2 == y4 (mod P)` with zero `inv_mod` and zero `mul_mod`.
    #[inline(always)]
    pub const fn verify_degree1(shares: &Share4) -> Result<(), TurboShieldedError> {
        if shares[0] >= PRIME_P
            || shares[1] >= PRIME_P
            || shares[2] >= PRIME_P
            || shares[3] >= PRIME_P
        {
            return Err(TurboShieldedError::FieldElementOutOfRange);
        }
        let expected_y3 = sub_mod(add_mod(shares[1], shares[1]), shares[0]);
        let expected_y4 = sub_mod(add_mod(shares[2], shares[2]), shares[1]);
        if expected_y3 != shares[2] || expected_y4 != shares[3] {
            return Err(TurboShieldedError::InconsistentShares);
        }
        Ok(())
    }

    /// Reconstruct `P(0) = 2*y1 - y2 (mod P)` with zero `inv_mod` and zero `mul_mod`.
    #[inline(always)]
    pub const fn reconstruct_unchecked(shares: &Share4) -> u128 {
        sub_mod(add_mod(shares[0], shares[0]), shares[1])
    }

    /// Dual-parity verify and reconstruct `P(0)` in one stack-only zero-`mul_mod` call.
    #[inline(always)]
    pub const fn reconstruct_and_verify(shares: &Share4) -> Result<u128, TurboShieldedError> {
        if let Err(e) = Self::verify_degree1(shares) {
            return Err(e);
        }
        Ok(Self::reconstruct_unchecked(shares))
    }

    /// Dual-parity verify and reconstruct `[x] - [a]` directly, checking canonical `< PRIME_P`
    /// bounds on `x` (where `a` is already canonical from the offline bank).
    #[inline(always)]
    const fn open_diff(x: &Share4, a: &Share4) -> Result<u128, TurboShieldedError> {
        if x[0] >= PRIME_P || x[1] >= PRIME_P || x[2] >= PRIME_P || x[3] >= PRIME_P {
            return Err(TurboShieldedError::FieldElementOutOfRange);
        }
        let d0 = sub_mod(x[0], a[0]);
        let d1 = sub_mod(x[1], a[1]);
        let d2 = sub_mod(x[2], a[2]);
        let d3 = sub_mod(x[3], a[3]);
        // Dual degree-1 parity checks: 2*d1 - d0 == d2 AND 2*d2 - d1 == d3 (mod P).
        let expected_d2 = sub_mod(add_mod(d1, d1), d0);
        let expected_d3 = sub_mod(add_mod(d2, d2), d1);
        if expected_d2 != d2 || expected_d3 != d3 {
            return Err(TurboShieldedError::InconsistentShares);
        }
        // Reconstruct P(0) = 2*d0 - d1 (mod P).
        Ok(sub_mod(add_mod(d0, d0), d1))
    }
}

/// Stack-only local share addition `[x] + [y]`.
#[inline(always)]
pub const fn share4_add(x: &Share4, y: &Share4) -> Share4 {
    [
        add_mod(x[0], y[0]),
        add_mod(x[1], y[1]),
        add_mod(x[2], y[2]),
        add_mod(x[3], y[3]),
    ]
}

/// Stack-only local share subtraction `[x] - [y]`.
#[inline(always)]
pub const fn share4_sub(x: &Share4, y: &Share4) -> Share4 {
    [
        sub_mod(x[0], y[0]),
        sub_mod(x[1], y[1]),
        sub_mod(x[2], y[2]),
        sub_mod(x[3], y[3]),
    ]
}

/// Zero-`mul_mod` Horner recomposition `[v] = sum_{j=0}^{15} 2^j * [bit_j]`.
#[inline(always)]
fn compose_bits_16(bits: &[Share4; TURBO_RANGE_BITS]) -> Share4 {
    let mut acc = [0u128; 4];
    let mut j = TURBO_RANGE_BITS;
    while j > 0 {
        j -= 1;
        let b = &bits[j];
        acc[0] = add_mod(add_mod(acc[0], acc[0]), b[0]);
        acc[1] = add_mod(add_mod(acc[1], acc[1]), b[1]);
        acc[2] = add_mod(add_mod(acc[2], acc[2]), b[2]);
        acc[3] = add_mod(add_mod(acc[3], acc[3]), b[3]);
    }
    acc
}

// ============================================================================
// 2. Correlated Randomness Primitives & `TurboBeaverBank`
// ============================================================================

/// Strictly single-use stack-allocated `(3, 4)` **Beaver Square Pair** `([a], [a^2])`.
///
/// Enables computing `[x^2]` (and `[x*(x - 1)]`) with only **1 opening** `d = x - a`
/// instead of 2 openings, cutting bit-proof openings, multiplications, and RAM traffic in HALF.
/// Move-only (no `Copy`/`Clone`) and volatile-zeroized on `Drop`.
#[repr(C, align(64))]
pub struct BeaverSquare {
    a: Share4,
    a_sq: Share4,
}

impl fmt::Debug for BeaverSquare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BeaverSquare")
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl BeaverSquare {
    /// Shares of uniform mask `a`.
    #[inline(always)]
    pub fn a(&self) -> &Share4 {
        &self.a
    }

    /// Shares of `a^2 mod PRIME_P`.
    #[inline(always)]
    pub fn a_sq(&self) -> &Share4 {
        &self.a_sq
    }

    /// Wipe this square pair in place using volatile writes (caller fences once per batch).
    #[inline(always)]
    fn wipe_in_place_nofence(&mut self) {
        zeroize_share4_nofence(&mut self.a);
        zeroize_share4_nofence(&mut self.a_sq);
    }
}

impl Drop for BeaverSquare {
    fn drop(&mut self) {
        self.wipe_in_place_nofence();
        compiler_fence(Ordering::SeqCst);
    }
}

/// Strictly single-use stack-allocated `(3, 4)` **Beaver Triple** `([a], [b], [c])` with `c = a * b`.
///
/// Move-only (no `Copy`/`Clone`) and volatile-zeroized on `Drop`.
#[repr(C, align(64))]
pub struct BeaverTriple4 {
    a: Share4,
    b: Share4,
    c: Share4,
}

impl fmt::Debug for BeaverTriple4 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BeaverTriple4")
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl BeaverTriple4 {
    /// Shares of `a`.
    #[inline(always)]
    pub fn a(&self) -> &Share4 {
        &self.a
    }

    /// Shares of `b`.
    #[inline(always)]
    pub fn b(&self) -> &Share4 {
        &self.b
    }

    /// Shares of `c = a * b mod PRIME_P`.
    #[inline(always)]
    pub fn c(&self) -> &Share4 {
        &self.c
    }

    #[inline(always)]
    fn wipe_in_place_nofence(&mut self) {
        zeroize_share4_nofence(&mut self.a);
        zeroize_share4_nofence(&mut self.b);
        zeroize_share4_nofence(&mut self.c);
    }
}

impl Drop for BeaverTriple4 {
    fn drop(&mut self) {
        self.wipe_in_place_nofence();
        compiler_fence(Ordering::SeqCst);
    }
}

/// Strictly single-use stack-allocated `(3, 4)` **Shared-Factor Beaver Star**
/// `([b_v], [a_0..a_15], [c_0..c_15])` where `c_k = a_k * b_v (mod PRIME_P)`.
///
/// Computes all 16 blinded recipient credits `[s_k * v]` while opening `beta = v - b_v`
/// **ONCE** instead of 16 times, saving 15 openings per confidential transfer while preserving
/// exact information-theoretic secrecy (`< 3` validators learn 0 bits).
/// Move-only (no `Copy`/`Clone`) and volatile-zeroized on `Drop`.
#[repr(C, align(64))]
pub struct BeaverStar16 {
    b_v: Share4,
    a: [Share4; TURBO_BUCKET_SIZE],
    c: [Share4; TURBO_BUCKET_SIZE],
}

impl fmt::Debug for BeaverStar16 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BeaverStar16")
            .field("slots", &TURBO_BUCKET_SIZE)
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl BeaverStar16 {
    /// Shares of the single shared amount mask `b_v`.
    #[inline(always)]
    pub fn b_v(&self) -> &Share4 {
        &self.b_v
    }

    /// Shares of the 16 independent selector masks `a_0..a_15`.
    #[inline(always)]
    pub fn a(&self) -> &[Share4; TURBO_BUCKET_SIZE] {
        &self.a
    }

    /// Shares of the 16 correlated products `c_k = a_k * b_v (mod PRIME_P)`.
    #[inline(always)]
    pub fn c(&self) -> &[Share4; TURBO_BUCKET_SIZE] {
        &self.c
    }

    #[inline(always)]
    fn wipe_in_place_nofence(&mut self) {
        zeroize_share4_nofence(&mut self.b_v);
        for s in self.a.iter_mut() {
            zeroize_share4_nofence(s);
        }
        for s in self.c.iter_mut() {
            zeroize_share4_nofence(s);
        }
    }
}

impl Drop for BeaverStar16 {
    fn drop(&mut self) {
        self.wipe_in_place_nofence();
        compiler_fence(Ordering::SeqCst);
    }
}

/// Strictly single-use stack-allocated `(3, 4)` **32-Element Shared-Factor Beaver Star**
/// `([b_v], [a_0..a_31], [c_0..c_31])` where `c_k = a_k * b_v (mod PRIME_P)`.
///
/// Reuses a **single** `beta = v - b_v` opening across BOTH all `16` blinded sender debits
/// `[e_k * v]` (`a[0..16]`) AND all `16` blinded recipient credits `[s_k * v]` (`a[16..32]`),
/// saving `31` openings compared to `32` independent Beaver triples while preserving exact
/// information-theoretic secrecy (`< 3` validators learn 0 bits).
/// Move-only (no `Copy`/`Clone`) and volatile-zeroized on `Drop`.
#[repr(C, align(64))]
pub struct BeaverStar32 {
    b_v: Share4,
    a: [Share4; TURBO_SYMMETRIC_STAR_SLOTS],
    c: [Share4; TURBO_SYMMETRIC_STAR_SLOTS],
}

impl fmt::Debug for BeaverStar32 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BeaverStar32")
            .field("slots", &TURBO_SYMMETRIC_STAR_SLOTS)
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl BeaverStar32 {
    /// Shares of the single shared amount mask `b_v`.
    #[inline(always)]
    pub fn b_v(&self) -> &Share4 {
        &self.b_v
    }

    /// Shares of the 32 independent selector masks (`a[0..16]` sender, `a[16..32]` recipient).
    #[inline(always)]
    pub fn a(&self) -> &[Share4; TURBO_SYMMETRIC_STAR_SLOTS] {
        &self.a
    }

    /// Shares of the 32 correlated products `c_k = a_k * b_v (mod PRIME_P)`.
    #[inline(always)]
    pub fn c(&self) -> &[Share4; TURBO_SYMMETRIC_STAR_SLOTS] {
        &self.c
    }

    #[inline(always)]
    fn wipe_in_place_nofence(&mut self) {
        zeroize_share4_nofence(&mut self.b_v);
        for s in self.a.iter_mut() {
            zeroize_share4_nofence(s);
        }
        for s in self.c.iter_mut() {
            zeroize_share4_nofence(s);
        }
    }
}

impl Drop for BeaverStar32 {
    fn drop(&mut self) {
        self.wipe_in_place_nofence();
        compiler_fence(Ordering::SeqCst);
    }
}

/// Standalone single-opening Beaver squaring `[x^2] = [a^2] + 2*d*[a] + d^2 (mod PRIME_P)`.
///
/// Opens ONLY `d = x - a`, enforces dual degree-1 consistency across all 4 validators, and
/// immediately consumes and volatile-zeroizes `sq`.
#[inline]
pub fn mpc_square_3_of_4(x: &Share4, mut sq: BeaverSquare) -> Result<Share4, TurboShieldedError> {
    let d = match TurboLagrange2Of4::open_diff(x, &sq.a) {
        Ok(d) => d,
        Err(e) => {
            sq.wipe_in_place_nofence();
            compiler_fence(Ordering::SeqCst);
            return Err(e);
        }
    };
    let two_d = add_mod(d, d);
    let d_sq = mul_mod_fast(d, d);
    let out = [
        canon_le_p(add_unreduced(
            add_unreduced(sq.a_sq[0], mul_unreduced(two_d, sq.a[0])),
            d_sq,
        )),
        canon_le_p(add_unreduced(
            add_unreduced(sq.a_sq[1], mul_unreduced(two_d, sq.a[1])),
            d_sq,
        )),
        canon_le_p(add_unreduced(
            add_unreduced(sq.a_sq[2], mul_unreduced(two_d, sq.a[2])),
            d_sq,
        )),
        canon_le_p(add_unreduced(
            add_unreduced(sq.a_sq[3], mul_unreduced(two_d, sq.a[3])),
            d_sq,
        )),
    ];
    drop(sq);
    Ok(out)
}

/// Standalone general Beaver multiplication `[x * y]` consuming a [`BeaverTriple4`].
#[inline]
pub fn mpc_mul_triple_3_of_4(
    x: &Share4,
    y: &Share4,
    mut triple: BeaverTriple4,
) -> Result<Share4, TurboShieldedError> {
    let d = match TurboLagrange2Of4::open_diff(x, &triple.a) {
        Ok(v) => v,
        Err(e) => {
            triple.wipe_in_place_nofence();
            compiler_fence(Ordering::SeqCst);
            return Err(e);
        }
    };
    let e = match TurboLagrange2Of4::open_diff(y, &triple.b) {
        Ok(v) => v,
        Err(e) => {
            triple.wipe_in_place_nofence();
            compiler_fence(Ordering::SeqCst);
            return Err(e);
        }
    };
    let de = mul_mod_fast(d, e);
    let out = [
        canon_le_p(add_unreduced(
            add_unreduced(triple.c[0], mul_unreduced(d, triple.b[0])),
            add_unreduced(mul_unreduced(e, triple.a[0]), de),
        )),
        canon_le_p(add_unreduced(
            add_unreduced(triple.c[1], mul_unreduced(d, triple.b[1])),
            add_unreduced(mul_unreduced(e, triple.a[1]), de),
        )),
        canon_le_p(add_unreduced(
            add_unreduced(triple.c[2], mul_unreduced(d, triple.b[2])),
            add_unreduced(mul_unreduced(e, triple.a[2]), de),
        )),
        canon_le_p(add_unreduced(
            add_unreduced(triple.c[3], mul_unreduced(d, triple.b[3])),
            add_unreduced(mul_unreduced(e, triple.a[3]), de),
        )),
    ];
    drop(triple);
    Ok(out)
}

/// Beaver sacrifice verification for a `(2, 4)` [`BeaverSquare`] (`HIGH-10`).
///
/// Consumes and volatile-zeroizes `sac`, opening `d = alpha * main.a - sac.a` and checking
/// `alpha^2 * main.a_sq - sac.a_sq - 2*d*sac.a - d^2 == 0 (mod PRIME_P)`.
#[inline]
pub fn verify_beaver_square_sacrifice(
    main: &BeaverSquare,
    mut sac: BeaverSquare,
    alpha: u128,
) -> Result<(), TurboShieldedError> {
    if alpha == 0 || alpha >= PRIME_P {
        sac.wipe_in_place_nofence();
        compiler_fence(Ordering::SeqCst);
        return Err(TurboShieldedError::InvalidParameters(
            "sacrifice challenge alpha must be in [1, PRIME_P)",
        ));
    }
    let scaled_a = [
        mul_mod_fast(alpha, main.a[0]),
        mul_mod_fast(alpha, main.a[1]),
        mul_mod_fast(alpha, main.a[2]),
        mul_mod_fast(alpha, main.a[3]),
    ];
    let d = match TurboLagrange2Of4::open_diff(&scaled_a, &sac.a) {
        Ok(v) => v,
        Err(e) => {
            sac.wipe_in_place_nofence();
            compiler_fence(Ordering::SeqCst);
            return Err(e);
        }
    };
    let alpha_sq = mul_mod_fast(alpha, alpha);
    let two_d = add_mod(d, d);
    let d_sq = mul_mod_fast(d, d);
    let mut delta = [0u128; 4];
    for i in 0..TURBO_NUM_VALIDATORS {
        let lhs = mul_mod_fast(alpha_sq, main.a_sq[i]);
        let rhs = canon_le_p(add_unreduced(
            add_unreduced(sac.a_sq[i], mul_unreduced(two_d, sac.a[i])),
            d_sq,
        ));
        delta[i] = sub_mod(lhs, rhs);
    }
    sac.wipe_in_place_nofence();
    compiler_fence(Ordering::SeqCst);
    let opened = TurboLagrange2Of4::reconstruct_and_verify(&delta)?;
    zeroize_share4(&mut delta);
    if opened != 0 {
        return Err(TurboShieldedError::BeaverSacrificeFailed);
    }
    Ok(())
}

/// Beaver sacrifice verification for a `(2, 4)` [`BeaverTriple4`] (`HIGH-10`).
///
/// Consumes and volatile-zeroizes `sac`, opening `rho = alpha * main.a - sac.a` and
/// `sigma = main.b - sac.b`, then checking
/// `alpha * main.c - sac.c - rho * sac.b - sigma * sac.a - rho * sigma == 0 (mod PRIME_P)`.
#[inline]
pub fn verify_beaver_triple_sacrifice(
    main: &BeaverTriple4,
    mut sac: BeaverTriple4,
    alpha: u128,
) -> Result<(), TurboShieldedError> {
    if alpha == 0 || alpha >= PRIME_P {
        sac.wipe_in_place_nofence();
        compiler_fence(Ordering::SeqCst);
        return Err(TurboShieldedError::InvalidParameters(
            "sacrifice challenge alpha must be in [1, PRIME_P)",
        ));
    }
    let scaled_a = [
        mul_mod_fast(alpha, main.a[0]),
        mul_mod_fast(alpha, main.a[1]),
        mul_mod_fast(alpha, main.a[2]),
        mul_mod_fast(alpha, main.a[3]),
    ];
    let rho = match TurboLagrange2Of4::open_diff(&scaled_a, &sac.a) {
        Ok(v) => v,
        Err(e) => {
            sac.wipe_in_place_nofence();
            compiler_fence(Ordering::SeqCst);
            return Err(e);
        }
    };
    let sigma = match TurboLagrange2Of4::open_diff(&main.b, &sac.b) {
        Ok(v) => v,
        Err(e) => {
            sac.wipe_in_place_nofence();
            compiler_fence(Ordering::SeqCst);
            return Err(e);
        }
    };
    let rho_sigma = mul_mod_fast(rho, sigma);
    let mut delta = [0u128; 4];
    for i in 0..TURBO_NUM_VALIDATORS {
        let lhs = mul_mod_fast(alpha, main.c[i]);
        let rhs = canon_le_p(add_unreduced(
            add_unreduced(sac.c[i], mul_unreduced(rho, sac.b[i])),
            add_unreduced(mul_unreduced(sigma, sac.a[i]), rho_sigma),
        ));
        delta[i] = sub_mod(lhs, rhs);
    }
    sac.wipe_in_place_nofence();
    compiler_fence(Ordering::SeqCst);
    let opened = TurboLagrange2Of4::reconstruct_and_verify(&delta)?;
    zeroize_share4(&mut delta);
    if opened != 0 {
        return Err(TurboShieldedError::BeaverSacrificeFailed);
    }
    Ok(())
}

/// Beaver sacrifice verification for a `(2, 4)` [`BeaverStar16`] (`HIGH-10`).
#[inline]
pub fn verify_beaver_star16_sacrifice(
    main: &BeaverStar16,
    mut sac: BeaverStar16,
    alpha: u128,
    gamma: u128,
) -> Result<(), TurboShieldedError> {
    if alpha == 0 || alpha >= PRIME_P || gamma == 0 || gamma >= PRIME_P {
        sac.wipe_in_place_nofence();
        compiler_fence(Ordering::SeqCst);
        return Err(TurboShieldedError::InvalidParameters(
            "sacrifice challenges alpha and gamma must be in [1, PRIME_P)",
        ));
    }
    let sigma = match TurboLagrange2Of4::open_diff(&main.b_v, &sac.b_v) {
        Ok(v) => v,
        Err(e) => {
            sac.wipe_in_place_nofence();
            compiler_fence(Ordering::SeqCst);
            return Err(e);
        }
    };
    let mut acc = [0u128; 4];
    for k in 0..TURBO_BUCKET_SIZE {
        let scaled_ak = [
            mul_mod_fast(alpha, main.a[k][0]),
            mul_mod_fast(alpha, main.a[k][1]),
            mul_mod_fast(alpha, main.a[k][2]),
            mul_mod_fast(alpha, main.a[k][3]),
        ];
        let rho_k = match TurboLagrange2Of4::open_diff(&scaled_ak, &sac.a[k]) {
            Ok(v) => v,
            Err(e) => {
                sac.wipe_in_place_nofence();
                compiler_fence(Ordering::SeqCst);
                zeroize_share4(&mut acc);
                return Err(e);
            }
        };
        let rs = mul_mod_fast(rho_k, sigma);
        for i in 0..TURBO_NUM_VALIDATORS {
            let lhs = mul_mod_fast(alpha, main.c[k][i]);
            let rhs = canon_le_p(add_unreduced(
                add_unreduced(sac.c[k][i], mul_unreduced(rho_k, sac.b_v[i])),
                add_unreduced(mul_unreduced(sigma, sac.a[k][i]), rs),
            ));
            let d_i = sub_mod(lhs, rhs);
            acc[i] = canon_le_p(add_unreduced(mul_unreduced(acc[i], gamma), d_i));
        }
    }
    sac.wipe_in_place_nofence();
    compiler_fence(Ordering::SeqCst);
    let opened = TurboLagrange2Of4::reconstruct_and_verify(&acc)?;
    zeroize_share4(&mut acc);
    if opened != 0 {
        return Err(TurboShieldedError::BeaverSacrificeFailed);
    }
    Ok(())
}

/// Beaver sacrifice verification for a `(2, 4)` [`BeaverStar32`] (`HIGH-10`).
#[inline]
pub fn verify_beaver_star32_sacrifice(
    main: &BeaverStar32,
    mut sac: BeaverStar32,
    alpha: u128,
    gamma: u128,
) -> Result<(), TurboShieldedError> {
    if alpha == 0 || alpha >= PRIME_P || gamma == 0 || gamma >= PRIME_P {
        sac.wipe_in_place_nofence();
        compiler_fence(Ordering::SeqCst);
        return Err(TurboShieldedError::InvalidParameters(
            "sacrifice challenges alpha and gamma must be in [1, PRIME_P)",
        ));
    }
    let sigma = match TurboLagrange2Of4::open_diff(&main.b_v, &sac.b_v) {
        Ok(v) => v,
        Err(e) => {
            sac.wipe_in_place_nofence();
            compiler_fence(Ordering::SeqCst);
            return Err(e);
        }
    };
    let mut acc = [0u128; 4];
    for k in 0..TURBO_SYMMETRIC_STAR_SLOTS {
        let scaled_ak = [
            mul_mod_fast(alpha, main.a[k][0]),
            mul_mod_fast(alpha, main.a[k][1]),
            mul_mod_fast(alpha, main.a[k][2]),
            mul_mod_fast(alpha, main.a[k][3]),
        ];
        let rho_k = match TurboLagrange2Of4::open_diff(&scaled_ak, &sac.a[k]) {
            Ok(v) => v,
            Err(e) => {
                sac.wipe_in_place_nofence();
                compiler_fence(Ordering::SeqCst);
                zeroize_share4(&mut acc);
                return Err(e);
            }
        };
        let rs = mul_mod_fast(rho_k, sigma);
        for i in 0..TURBO_NUM_VALIDATORS {
            let lhs = mul_mod_fast(alpha, main.c[k][i]);
            let rhs = canon_le_p(add_unreduced(
                add_unreduced(sac.c[k][i], mul_unreduced(rho_k, sac.b_v[i])),
                add_unreduced(mul_unreduced(sigma, sac.a[k][i]), rs),
            ));
            let d_i = sub_mod(lhs, rhs);
            acc[i] = canon_le_p(add_unreduced(mul_unreduced(acc[i], gamma), d_i));
        }
    }
    sac.wipe_in_place_nofence();
    compiler_fence(Ordering::SeqCst);
    let opened = TurboLagrange2Of4::reconstruct_and_verify(&acc)?;
    zeroize_share4(&mut acc);
    if opened != 0 {
        return Err(TurboShieldedError::BeaverSacrificeFailed);
    }
    Ok(())
}

/// Offline correlated-randomness factory storing contiguous, stack-allocated, single-use
/// [`BeaverSquare`] pairs, [`BeaverStar16`] stars, and [`BeaverTriple4`] triples.
///
/// Uses forward consumption cursors (`sq_pos`, `star_pos`, `triple_pos`) with automatic prefix
/// compaction so parallel workers consume and volatile-zeroize disjoint slices in place in L1
/// cache while sustained throughput maintains O(1) bounded memory.
pub struct TurboBeaverBank {
    squares: Vec<BeaverSquare>,
    sq_pos: usize,
    stars: Vec<BeaverStar16>,
    star_pos: usize,
    stars32: Vec<BeaverStar32>,
    star32_pos: usize,
    triples: Vec<BeaverTriple4>,
    triple_pos: usize,
}

impl fmt::Debug for TurboBeaverBank {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TurboBeaverBank")
            .field("available_squares", &self.available_squares())
            .field("available_stars", &self.available_stars())
            .field("available_stars32", &self.available_stars32())
            .field("available_triples", &self.available_triples())
            .field("material", &"<redacted>")
            .finish()
    }
}

impl TurboBeaverBank {
    /// Create an empty bank.
    pub fn empty() -> Self {
        Self {
            squares: Vec::new(),
            sq_pos: 0,
            stars: Vec::new(),
            star_pos: 0,
            stars32: Vec::new(),
            star32_pos: 0,
            triples: Vec::new(),
            triple_pos: 0,
        }
    }

    /// Pre-generate offline correlated randomness for `tx_count` full 16-bit + 16-slot
    /// confidential transfers (`tx_count * 48` Beaver squares, `tx_count` Beaver stars, and
    /// `tx_count` blinding Beaver triples), parallelized across available hardware threads using
    /// pure OS `/dev/urandom` entropy.
    pub fn new_for_txs(tx_count: usize) -> Self {
        let mut bank = Self::empty();
        bank.refill_for_txs(tx_count);
        bank
    }

    /// Pre-generate offline correlated randomness for `tx_count` full symmetric blinded sender +
    /// recipient transfers (`tx_count * 64` [`BeaverSquare`]s, `tx_count` [`BeaverStar32`]s, and
    /// `tx_count * 17` [`BeaverTriple4`]s), parallelized across available hardware threads using
    /// pure OS `/dev/urandom` entropy.
    pub fn new_for_symmetric_txs(tx_count: usize) -> Self {
        let mut bank = Self::empty();
        bank.refill_for_symmetric_txs(tx_count);
        bank
    }

    /// Pre-generate explicit counts of squares, stars, and general triples.
    pub fn new(num_squares: usize, num_stars: usize, num_triples: usize) -> Self {
        let mut bank = Self::empty();
        bank.refill_squares(num_squares);
        bank.refill_stars(num_stars);
        bank.refill_triples(num_triples);
        bank
    }

    /// Compact consumed prefix `0..sq_pos` to keep memory bounded O(1) under sustained load.
    #[inline]
    fn compact_squares(&mut self) {
        if self.sq_pos > 0 {
            self.squares.drain(..self.sq_pos);
            self.sq_pos = 0;
        }
    }

    /// Compact consumed prefix `0..star_pos`.
    #[inline]
    fn compact_stars(&mut self) {
        if self.star_pos > 0 {
            self.stars.drain(..self.star_pos);
            self.star_pos = 0;
        }
    }

    /// Compact consumed prefix `0..star32_pos`.
    #[inline]
    fn compact_stars32(&mut self) {
        if self.star32_pos > 0 {
            self.stars32.drain(..self.star32_pos);
            self.star32_pos = 0;
        }
    }

    /// Compact consumed prefix `0..triple_pos`.
    #[inline]
    fn compact_triples(&mut self) {
        if self.triple_pos > 0 {
            self.triples.drain(..self.triple_pos);
            self.triple_pos = 0;
        }
    }

    /// Compact any vector whose consumed prefix has reached at least half its capacity.
    #[inline]
    fn compact_if_half_consumed(&mut self) {
        if self.sq_pos > 0 && self.sq_pos.saturating_mul(2) >= self.squares.capacity() {
            self.compact_squares();
        }
        if self.star_pos > 0 && self.star_pos.saturating_mul(2) >= self.stars.capacity() {
            self.compact_stars();
        }
        if self.star32_pos > 0 && self.star32_pos.saturating_mul(2) >= self.stars32.capacity() {
            self.compact_stars32();
        }
        if self.triple_pos > 0 && self.triple_pos.saturating_mul(2) >= self.triples.capacity() {
            self.compact_triples();
        }
    }

    /// Refill correlated randomness for `tx_count` additional confidential transfers.
    pub fn refill_for_txs(&mut self, tx_count: usize) {
        let need_sq = tx_count
            .checked_mul(SQUARES_PER_TURBO_TX)
            .expect("tx_count overflow for Beaver squares");
        let need_stars = tx_count
            .checked_mul(STARS_PER_TURBO_TX)
            .expect("tx_count overflow for Beaver stars");
        let need_triples = tx_count
            .checked_mul(TRIPLES_PER_TURBO_TX)
            .expect("tx_count overflow for Beaver triples");
        self.refill_squares(need_sq);
        self.refill_stars(need_stars);
        self.refill_triples(need_triples);
    }

    /// Refill correlated randomness for `tx_count` additional symmetric blinded transfers.
    pub fn refill_for_symmetric_txs(&mut self, tx_count: usize) {
        let need_sq = tx_count
            .checked_mul(SQUARES_PER_SYMMETRIC_TX)
            .expect("tx_count overflow for symmetric Beaver squares");
        let need_stars32 = tx_count
            .checked_mul(STARS32_PER_SYMMETRIC_TX)
            .expect("tx_count overflow for BeaverStar32");
        let need_triples = tx_count
            .checked_mul(TRIPLES_PER_SYMMETRIC_TX)
            .expect("tx_count overflow for symmetric Beaver triples");
        self.refill_squares(need_sq);
        self.refill_stars32(need_stars32);
        self.refill_triples(need_triples);
    }

    /// Pre-generate `count` fresh single-use [`BeaverSquare`] pairs in parallel.
    pub fn refill_squares(&mut self, count: usize) {
        self.compact_squares();
        if count == 0 {
            return;
        }
        let cores = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1);
        if count < 4096 || cores <= 1 {
            self.squares.reserve(count);
            generate_squares_into(&mut self.squares, count);
            return;
        }

        let threads = cores.min(count / 2048).max(1);
        let base = count / threads;
        let rem = count % threads;

        let chunks: Vec<Vec<BeaverSquare>> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(threads);
            for t in 0..threads {
                let n = base + usize::from(t < rem);
                handles.push(scope.spawn(move || {
                    let mut v = Vec::with_capacity(n);
                    generate_squares_into(&mut v, n);
                    v
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().expect("beaver square generator thread panicked"))
                .collect()
        });

        self.squares.reserve(count);
        for mut c in chunks {
            self.squares.append(&mut c);
        }
    }

    /// Pre-generate `count` fresh single-use [`BeaverStar16`] stars in parallel.
    pub fn refill_stars(&mut self, count: usize) {
        self.compact_stars();
        if count == 0 {
            return;
        }
        let cores = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1);
        if count < 256 || cores <= 1 {
            self.stars.reserve(count);
            generate_stars_into(&mut self.stars, count);
            return;
        }

        let threads = cores.min(count / 128).max(1);
        let base = count / threads;
        let rem = count % threads;

        let chunks: Vec<Vec<BeaverStar16>> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(threads);
            for t in 0..threads {
                let n = base + usize::from(t < rem);
                handles.push(scope.spawn(move || {
                    let mut v = Vec::with_capacity(n);
                    generate_stars_into(&mut v, n);
                    v
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().expect("beaver star generator thread panicked"))
                .collect()
        });

        self.stars.reserve(count);
        for mut c in chunks {
            self.stars.append(&mut c);
        }
    }

    /// Pre-generate `count` fresh single-use [`BeaverStar32`] stars in parallel.
    pub fn refill_stars32(&mut self, count: usize) {
        self.compact_stars32();
        if count == 0 {
            return;
        }
        let cores = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1);
        if count < 128 || cores <= 1 {
            self.stars32.reserve(count);
            generate_stars32_into(&mut self.stars32, count);
            return;
        }

        let threads = cores.min(count / 64).max(1);
        let base = count / threads;
        let rem = count % threads;

        let chunks: Vec<Vec<BeaverStar32>> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(threads);
            for t in 0..threads {
                let n = base + usize::from(t < rem);
                handles.push(scope.spawn(move || {
                    let mut v = Vec::with_capacity(n);
                    generate_stars32_into(&mut v, n);
                    v
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().expect("beaver star32 generator thread panicked"))
                .collect()
        });

        self.stars32.reserve(count);
        for mut c in chunks {
            self.stars32.append(&mut c);
        }
    }

    /// Pre-generate `count` fresh single-use general [`BeaverTriple4`] triples in parallel.
    pub fn refill_triples(&mut self, count: usize) {
        self.compact_triples();
        if count == 0 {
            return;
        }
        let cores = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1);
        if count < 2048 || cores <= 1 {
            self.triples.reserve(count);
            generate_triples_into(&mut self.triples, count);
            return;
        }

        let threads = cores.min(count / 1024).max(1);
        let base = count / threads;
        let rem = count % threads;

        let chunks: Vec<Vec<BeaverTriple4>> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(threads);
            for t in 0..threads {
                let n = base + usize::from(t < rem);
                handles.push(scope.spawn(move || {
                    let mut v = Vec::with_capacity(n);
                    generate_triples_into(&mut v, n);
                    v
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().expect("beaver triple generator thread panicked"))
                .collect()
        });

        self.triples.reserve(count);
        for mut c in chunks {
            self.triples.append(&mut c);
        }
    }

    /// Number of unused [`BeaverSquare`] pairs remaining.
    #[inline]
    pub fn available_squares(&self) -> usize {
        self.squares.len() - self.sq_pos
    }

    /// Number of unused [`BeaverStar16`] stars remaining.
    #[inline]
    pub fn available_stars(&self) -> usize {
        self.stars.len() - self.star_pos
    }

    /// Number of unused [`BeaverStar32`] stars remaining.
    #[inline]
    pub fn available_stars32(&self) -> usize {
        self.stars32.len() - self.star32_pos
    }

    /// Number of unused [`BeaverTriple4`] triples remaining.
    #[inline]
    pub fn available_triples(&self) -> usize {
        self.triples.len() - self.triple_pos
    }

    /// Maximum number of full confidential transfers currently supported by this bank.
    #[inline]
    pub fn available_txs(&self) -> usize {
        (self.available_squares() / SQUARES_PER_TURBO_TX)
            .min(self.available_stars() / STARS_PER_TURBO_TX)
            .min(self.available_triples() / TRIPLES_PER_TURBO_TX)
    }

    /// Maximum number of full symmetric blinded transfers currently supported by this bank.
    #[inline]
    pub fn available_symmetric_txs(&self) -> usize {
        (self.available_squares() / SQUARES_PER_SYMMETRIC_TX)
            .min(self.available_stars32() / STARS32_PER_SYMMETRIC_TX)
            .min(self.available_triples() / TRIPLES_PER_SYMMETRIC_TX)
    }

    /// Pop one single-use [`BeaverSquare`] from the back of the bank.
    pub fn pop_square(&mut self) -> Result<BeaverSquare, TurboShieldedError> {
        self.compact_if_half_consumed();
        if self.available_squares() == 0 {
            return Err(TurboShieldedError::BeaverSquaresExhausted {
                needed: 1,
                available: 0,
            });
        }
        Ok(self.squares.pop().expect("available_squares > 0"))
    }

    /// Pop one single-use [`BeaverStar16`] from the back of the bank.
    pub fn pop_star(&mut self) -> Result<BeaverStar16, TurboShieldedError> {
        self.compact_if_half_consumed();
        if self.available_stars() == 0 {
            return Err(TurboShieldedError::BeaverStarsExhausted {
                needed: 1,
                available: 0,
            });
        }
        Ok(self.stars.pop().expect("available_stars > 0"))
    }

    /// Pop one single-use [`BeaverStar32`] from the back of the bank.
    pub fn pop_star32(&mut self) -> Result<BeaverStar32, TurboShieldedError> {
        self.compact_if_half_consumed();
        if self.available_stars32() == 0 {
            return Err(TurboShieldedError::BeaverStarsExhausted {
                needed: 1,
                available: 0,
            });
        }
        Ok(self.stars32.pop().expect("available_stars32 > 0"))
    }

    /// Pop one single-use [`BeaverTriple4`] from the back of the bank.
    pub fn pop_triple(&mut self) -> Result<BeaverTriple4, TurboShieldedError> {
        self.compact_if_half_consumed();
        if self.available_triples() == 0 {
            return Err(TurboShieldedError::BeaverTriplesExhausted {
                needed: 1,
                available: 0,
            });
        }
        Ok(self.triples.pop().expect("available_triples > 0"))
    }

    /// Reserve and return contiguous mutable slices for `tx_count` transfers, immediately
    /// advancing the single-use cursors so the returned material can NEVER be reused.
    fn reserve_for_txs(
        &mut self,
        tx_count: usize,
    ) -> Result<(&mut [BeaverSquare], &mut [BeaverStar16], &mut [BeaverTriple4]), TurboShieldedError>
    {
        self.compact_if_half_consumed();
        let need_sq = tx_count
            .checked_mul(SQUARES_PER_TURBO_TX)
            .ok_or(TurboShieldedError::InvalidParameters("tx_count overflow"))?;
        let avail_sq = self.available_squares();
        if avail_sq < need_sq {
            return Err(TurboShieldedError::BeaverSquaresExhausted {
                needed: need_sq,
                available: avail_sq,
            });
        }
        let need_stars = tx_count
            .checked_mul(STARS_PER_TURBO_TX)
            .ok_or(TurboShieldedError::InvalidParameters("tx_count overflow"))?;
        let avail_stars = self.available_stars();
        if avail_stars < need_stars {
            return Err(TurboShieldedError::BeaverStarsExhausted {
                needed: need_stars,
                available: avail_stars,
            });
        }
        let need_triples = tx_count
            .checked_mul(TRIPLES_PER_TURBO_TX)
            .ok_or(TurboShieldedError::InvalidParameters("tx_count overflow"))?;
        let avail_triples = self.available_triples();
        if avail_triples < need_triples {
            return Err(TurboShieldedError::BeaverTriplesExhausted {
                needed: need_triples,
                available: avail_triples,
            });
        }
        let sq_start = self.sq_pos;
        self.sq_pos += need_sq;
        let star_start = self.star_pos;
        self.star_pos += need_stars;
        let triple_start = self.triple_pos;
        self.triple_pos += need_triples;
        Ok((
            &mut self.squares[sq_start..sq_start + need_sq],
            &mut self.stars[star_start..star_start + need_stars],
            &mut self.triples[triple_start..triple_start + need_triples],
        ))
    }

    /// Reserve and return contiguous mutable slices for `tx_count` symmetric blinded transfers,
    /// immediately advancing the single-use cursors so the returned material can NEVER be reused.
    fn reserve_for_symmetric_txs(
        &mut self,
        tx_count: usize,
    ) -> Result<
        (&mut [BeaverSquare], &mut [BeaverStar32], &mut [BeaverTriple4]),
        TurboShieldedError,
    > {
        self.compact_if_half_consumed();
        let need_sq = tx_count
            .checked_mul(SQUARES_PER_SYMMETRIC_TX)
            .ok_or(TurboShieldedError::InvalidParameters("tx_count overflow"))?;
        let avail_sq = self.available_squares();
        if avail_sq < need_sq {
            return Err(TurboShieldedError::BeaverSquaresExhausted {
                needed: need_sq,
                available: avail_sq,
            });
        }
        let need_stars = tx_count
            .checked_mul(STARS32_PER_SYMMETRIC_TX)
            .ok_or(TurboShieldedError::InvalidParameters("tx_count overflow"))?;
        let avail_stars = self.available_stars32();
        if avail_stars < need_stars {
            return Err(TurboShieldedError::BeaverStarsExhausted {
                needed: need_stars,
                available: avail_stars,
            });
        }
        let need_triples = tx_count
            .checked_mul(TRIPLES_PER_SYMMETRIC_TX)
            .ok_or(TurboShieldedError::InvalidParameters("tx_count overflow"))?;
        let avail_triples = self.available_triples();
        if avail_triples < need_triples {
            return Err(TurboShieldedError::BeaverTriplesExhausted {
                needed: need_triples,
                available: avail_triples,
            });
        }
        let sq_start = self.sq_pos;
        self.sq_pos += need_sq;
        let star_start = self.star32_pos;
        self.star32_pos += need_stars;
        let triple_start = self.triple_pos;
        self.triple_pos += need_triples;
        Ok((
            &mut self.squares[sq_start..sq_start + need_sq],
            &mut self.stars32[star_start..star_start + need_stars],
            &mut self.triples[triple_start..triple_start + need_triples],
        ))
    }
}

/// Generate `count` fresh Beaver-sacrificed [`BeaverTriple4`] triples into `out` using batched
/// OS entropy (`HIGH-09` degree-1 + `HIGH-10` mandatory Beaver sacrifice).
fn generate_triples_into(out: &mut Vec<BeaverTriple4>, count: usize) {
    // 10 field elements per main+sac pair: (a0, b0, a1, b1, c1) * 2.
    const BATCH: usize = 256;
    let mut entropy = [0u128; BATCH * 10];
    let mut remaining = count;
    while remaining > 0 {
        let take = remaining.min(BATCH);
        let slice = &mut entropy[..take * 10];
        fill_random_field_elems(slice);
        let alpha = random_nonzero_challenge();
        for chunk in slice.chunks_exact(10) {
            let mut a0 = chunk[0];
            let mut b0 = chunk[1];
            let mut c0 = mul_mod_fast(a0, b0);
            let main = BeaverTriple4 {
                a: TurboLagrange2Of4::eval_poly_deg1(a0, chunk[2]),
                b: TurboLagrange2Of4::eval_poly_deg1(b0, chunk[3]),
                c: TurboLagrange2Of4::eval_poly_deg1(c0, chunk[4]),
            };
            zeroize_u128(&mut a0);
            zeroize_u128(&mut b0);
            zeroize_u128(&mut c0);

            let mut sa0 = chunk[5];
            let mut sb0 = chunk[6];
            let mut sc0 = mul_mod_fast(sa0, sb0);
            let sac = BeaverTriple4 {
                a: TurboLagrange2Of4::eval_poly_deg1(sa0, chunk[7]),
                b: TurboLagrange2Of4::eval_poly_deg1(sb0, chunk[8]),
                c: TurboLagrange2Of4::eval_poly_deg1(sc0, chunk[9]),
            };
            zeroize_u128(&mut sa0);
            zeroize_u128(&mut sb0);
            zeroize_u128(&mut sc0);

            verify_beaver_triple_sacrifice(&main, sac, alpha)
                .expect("locally generated Beaver triple must pass sacrifice");
            out.push(main);
        }
        remaining -= take;
    }
    zeroize_u128_slice(&mut entropy);
}

impl Drop for TurboBeaverBank {
    fn drop(&mut self) {
        // Explicit volatile wipe of every remaining unconsumed element; Vec::drop also runs
        // Drop on each element, ensuring complete memory zeroization.
        for sq in &mut self.squares[self.sq_pos..] {
            sq.wipe_in_place_nofence();
        }
        for st in &mut self.stars[self.star_pos..] {
            st.wipe_in_place_nofence();
        }
        for st32 in &mut self.stars32[self.star32_pos..] {
            st32.wipe_in_place_nofence();
        }
        for tr in &mut self.triples[self.triple_pos..] {
            tr.wipe_in_place_nofence();
        }
        compiler_fence(Ordering::SeqCst);
    }
}

/// Generate `count` fresh Beaver-sacrificed [`BeaverSquare`] pairs into `out` using batched OS
/// entropy (`HIGH-09` degree-1 + `HIGH-10` mandatory Beaver sacrifice).
fn generate_squares_into(out: &mut Vec<BeaverSquare>, count: usize) {
    // 6 field elements per main+sac pair: (a0, a1, sq1) * 2.
    const BATCH: usize = 512;
    let mut entropy = [0u128; BATCH * 6];
    let mut remaining = count;
    while remaining > 0 {
        let take = remaining.min(BATCH);
        let slice = &mut entropy[..take * 6];
        fill_random_field_elems(slice);
        let alpha = random_nonzero_challenge();
        for chunk in slice.chunks_exact(6) {
            let mut a0 = chunk[0];
            let mut sq0 = mul_mod_fast(a0, a0);
            let main = BeaverSquare {
                a: TurboLagrange2Of4::eval_poly_deg1(a0, chunk[1]),
                a_sq: TurboLagrange2Of4::eval_poly_deg1(sq0, chunk[2]),
            };
            zeroize_u128(&mut a0);
            zeroize_u128(&mut sq0);

            let mut sa0 = chunk[3];
            let mut ssq0 = mul_mod_fast(sa0, sa0);
            let sac = BeaverSquare {
                a: TurboLagrange2Of4::eval_poly_deg1(sa0, chunk[4]),
                a_sq: TurboLagrange2Of4::eval_poly_deg1(ssq0, chunk[5]),
            };
            zeroize_u128(&mut sa0);
            zeroize_u128(&mut ssq0);

            verify_beaver_square_sacrifice(&main, sac, alpha)
                .expect("locally generated Beaver square must pass sacrifice");
            out.push(main);
        }
        remaining -= take;
    }
    zeroize_u128_slice(&mut entropy);
}

/// Generate `count` fresh Beaver-sacrificed [`BeaverStar16`] stars into `out` using batched OS
/// entropy (`HIGH-09` degree-1 + `HIGH-10` mandatory Beaver sacrifice).
fn generate_stars_into(out: &mut Vec<BeaverStar16>, count: usize) {
    // Per star: 2 elems for b_v (bv0, bv1) + 16 * 3 elems (ak0, a1, c1) = 50 elems.
    const ELEMS_PER_STAR: usize = 2 + TURBO_BUCKET_SIZE * 3;
    const PAIR_ELEMS: usize = ELEMS_PER_STAR * 2;
    const BATCH: usize = 16;
    let mut entropy = [0u128; BATCH * PAIR_ELEMS];
    let mut remaining = count;
    while remaining > 0 {
        let take = remaining.min(BATCH);
        let slice = &mut entropy[..take * PAIR_ELEMS];
        fill_random_field_elems(slice);
        let alpha = random_nonzero_challenge();
        let gamma = random_nonzero_challenge();
        for pair in slice.chunks_exact(PAIR_ELEMS) {
            let build_star = |chunk: &[u128]| -> BeaverStar16 {
                let mut bv0 = chunk[0];
                let b_v = TurboLagrange2Of4::eval_poly_deg1(bv0, chunk[1]);
                let mut a = [[0u128; 4]; TURBO_BUCKET_SIZE];
                let mut c = [[0u128; 4]; TURBO_BUCKET_SIZE];
                let mut off = 2usize;
                for k in 0..TURBO_BUCKET_SIZE {
                    let mut ak0 = chunk[off];
                    let mut ck0 = mul_mod_fast(ak0, bv0);
                    a[k] = TurboLagrange2Of4::eval_poly_deg1(ak0, chunk[off + 1]);
                    c[k] = TurboLagrange2Of4::eval_poly_deg1(ck0, chunk[off + 2]);
                    zeroize_u128(&mut ak0);
                    zeroize_u128(&mut ck0);
                    off += 3;
                }
                zeroize_u128(&mut bv0);
                BeaverStar16 { b_v, a, c }
            };
            let main = build_star(&pair[..ELEMS_PER_STAR]);
            let sac = build_star(&pair[ELEMS_PER_STAR..]);
            verify_beaver_star16_sacrifice(&main, sac, alpha, gamma)
                .expect("locally generated BeaverStar16 must pass sacrifice");
            out.push(main);
        }
        remaining -= take;
    }
    zeroize_u128_slice(&mut entropy);
}

/// Generate `count` fresh Beaver-sacrificed [`BeaverStar32`] stars into `out` using batched OS
/// entropy (`HIGH-09` degree-1 + `HIGH-10` mandatory Beaver sacrifice).
fn generate_stars32_into(out: &mut Vec<BeaverStar32>, count: usize) {
    // Per star32: 2 elems for b_v (bv0, bv1) + 32 * 3 elems (ak0, a1, c1) = 98 elems.
    const ELEMS_PER_STAR32: usize = 2 + TURBO_SYMMETRIC_STAR_SLOTS * 3;
    const PAIR_ELEMS: usize = ELEMS_PER_STAR32 * 2;
    const BATCH: usize = 8;
    let mut entropy = [0u128; BATCH * PAIR_ELEMS];
    let mut remaining = count;
    while remaining > 0 {
        let take = remaining.min(BATCH);
        let slice = &mut entropy[..take * PAIR_ELEMS];
        fill_random_field_elems(slice);
        let alpha = random_nonzero_challenge();
        let gamma = random_nonzero_challenge();
        for pair in slice.chunks_exact(PAIR_ELEMS) {
            let build_star32 = |chunk: &[u128]| -> BeaverStar32 {
                let mut bv0 = chunk[0];
                let b_v = TurboLagrange2Of4::eval_poly_deg1(bv0, chunk[1]);
                let mut a = [[0u128; 4]; TURBO_SYMMETRIC_STAR_SLOTS];
                let mut c = [[0u128; 4]; TURBO_SYMMETRIC_STAR_SLOTS];
                let mut off = 2usize;
                for k in 0..TURBO_SYMMETRIC_STAR_SLOTS {
                    let mut ak0 = chunk[off];
                    let mut ck0 = mul_mod_fast(ak0, bv0);
                    a[k] = TurboLagrange2Of4::eval_poly_deg1(ak0, chunk[off + 1]);
                    c[k] = TurboLagrange2Of4::eval_poly_deg1(ck0, chunk[off + 2]);
                    zeroize_u128(&mut ak0);
                    zeroize_u128(&mut ck0);
                    off += 3;
                }
                zeroize_u128(&mut bv0);
                BeaverStar32 { b_v, a, c }
            };
            let main = build_star32(&pair[..ELEMS_PER_STAR32]);
            let sac = build_star32(&pair[ELEMS_PER_STAR32..]);
            verify_beaver_star32_sacrifice(&main, sac, alpha, gamma)
                .expect("locally generated BeaverStar32 must pass sacrifice");
            out.push(main);
        }
        remaining -= take;
    }
    zeroize_u128_slice(&mut entropy);
}

// ============================================================================
// 3. Confidential Transfer Request & Core Zero-Alloc Bucket Execution
// ============================================================================

/// Zero-heap-allocation confidential transfer request for [`TurboShieldedCluster`].
///
/// Carries stack-allocated `(2, 4)` Shamir shares of:
/// - `52` amount bits `v_j in {0, 1}`,
/// - `52` remainder bits `r_j in {0, 1}` (`r = B_sender - v`),
/// - `52` recipient post-credit balance bits `recip_new_j in {0, 1}` (`recip_new = B_recip_post`),
/// - `16` blinded one-hot recipient selector bits `s_k in {0, 1}` with `sum(s_k) == 1`.
pub struct TurboTransferRequest {
    pub bucket_id: usize,
    pub sender_slot: usize,
    /// Per-request replay-protection nonce bound into `sender_auth_tag` and `request_nullifier`.
    pub tx_nonce: u64,
    /// Keyed `SHA3-256` (Minicrypt) sender ownership authorization tag (`HIGH-10`).
    pub sender_auth_tag: [u8; 32],
    pub v_bits: [Share4; TURBO_RANGE_BITS],
    pub r_bits: [Share4; TURBO_RANGE_BITS],
    pub recip_new_bits: [Share4; TURBO_RANGE_BITS],
    pub selector_shares: [Share4; TURBO_BUCKET_SIZE],
}

impl fmt::Debug for TurboTransferRequest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TurboTransferRequest")
            .field("bucket_id", &self.bucket_id)
            .field("sender_slot", &self.sender_slot)
            .field("tx_nonce", &self.tx_nonce)
            .field("sender_auth_tag", &"<redacted>")
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl TurboTransferRequest {
    /// Construct a valid confidential transfer in `bucket_id` from `sender_slot` (with known
    /// `sender_balance`) sending `amount` to `recipient_slot` (with known `recipient_balance`)
    /// using one batched OS entropy read. Enforces 52-bit bounds on `amount`, sender remainder,
    /// and recipient post-credit balance (`M-05`).
    pub fn new(
        bucket_id: usize,
        sender_slot: usize,
        sender_balance: u128,
        recipient_slot: usize,
        recipient_balance: u128,
        amount: u128,
    ) -> Result<Self, TurboShieldedError> {
        if sender_slot >= TURBO_BUCKET_SIZE {
            return Err(TurboShieldedError::InvalidSlot { slot: sender_slot });
        }
        if recipient_slot >= TURBO_BUCKET_SIZE {
            return Err(TurboShieldedError::InvalidSlot {
                slot: recipient_slot,
            });
        }
        let max_val = (1u128 << TURBO_RANGE_BITS) - 1;
        if amount > max_val || sender_balance < amount || (sender_balance - amount) > max_val {
            return Err(TurboShieldedError::InvalidParameters(
                "amount or remainder outside [0, 2^52)",
            ));
        }
        let mut recip_post = if recipient_slot == sender_slot {
            sender_balance
        } else {
            recipient_balance
                .checked_add(amount)
                .ok_or(TurboShieldedError::InvalidParameters(
                    "recipient post-credit balance overflow",
                ))?
        };
        if recip_post > max_val {
            return Err(TurboShieldedError::InvalidParameters(
                "recipient post-credit balance exceeds 2^52 - 1",
            ));
        }

        let mut remainder = sender_balance - amount;
        const TOTAL_POLYS: usize = SQUARES_PER_TURBO_TX;
        let mut rands = [0u128; TOTAL_POLYS];
        fill_random_field_elems(&mut rands);

        let mut v_bits = [[0u128; 4]; TURBO_RANGE_BITS];
        let mut r_bits = [[0u128; 4]; TURBO_RANGE_BITS];
        let mut recip_new_bits = [[0u128; 4]; TURBO_RANGE_BITS];
        let mut selector_shares = [[0u128; 4]; TURBO_BUCKET_SIZE];

        let mut idx = 0usize;
        for j in 0..TURBO_RANGE_BITS {
            let vb = (amount >> j) & 1;
            v_bits[j] = TurboLagrange2Of4::eval_poly_deg1(vb, rands[idx]);
            idx += 1;
        }
        for j in 0..TURBO_RANGE_BITS {
            let rb = (remainder >> j) & 1;
            r_bits[j] = TurboLagrange2Of4::eval_poly_deg1(rb, rands[idx]);
            idx += 1;
        }
        for j in 0..TURBO_RANGE_BITS {
            let nb = (recip_post >> j) & 1;
            recip_new_bits[j] = TurboLagrange2Of4::eval_poly_deg1(nb, rands[idx]);
            idx += 1;
        }
        for k in 0..TURBO_BUCKET_SIZE {
            let sk = if k == recipient_slot { 1u128 } else { 0u128 };
            selector_shares[k] = TurboLagrange2Of4::eval_poly_deg1(sk, rands[idx]);
            idx += 1;
        }

        zeroize_u128(&mut remainder);
        zeroize_u128(&mut recip_post);
        zeroize_u128_slice(&mut rands);
        Ok(Self {
            bucket_id,
            sender_slot,
            tx_nonce: 0,
            sender_auth_tag: [0u8; 32],
            v_bits,
            r_bits,
            recip_new_bits,
            selector_shares,
        })
    }

    /// Construct a request from raw share arrays (for distributed clients & adversarial tests).
    pub fn new_raw(
        bucket_id: usize,
        sender_slot: usize,
        v_bits: [Share4; TURBO_RANGE_BITS],
        r_bits: [Share4; TURBO_RANGE_BITS],
        recip_new_bits: [Share4; TURBO_RANGE_BITS],
        selector_shares: [Share4; TURBO_BUCKET_SIZE],
    ) -> Self {
        Self {
            bucket_id,
            sender_slot,
            tx_nonce: 0,
            sender_auth_tag: [0u8; 32],
            v_bits,
            r_bits,
            recip_new_bits,
            selector_shares,
        }
    }

    /// Compute the canonical domain-separated payload commitment digest over this request's shares.
    fn share_payload_digest(&self) -> [u8; 32] {
        let mut buf = Vec::with_capacity(
            32 + 24 + (3 * TURBO_RANGE_BITS + TURBO_BUCKET_SIZE) * TURBO_NUM_VALIDATORS * 16,
        );
        buf.extend_from_slice(b"VRNM_TURBO_TX_PAYLOAD_V1");
        buf.extend_from_slice(&(self.bucket_id as u64).to_le_bytes());
        buf.extend_from_slice(&(self.sender_slot as u64).to_le_bytes());
        buf.extend_from_slice(&self.tx_nonce.to_le_bytes());
        for arr in [&self.v_bits[..], &self.r_bits[..], &self.recip_new_bits[..], &self.selector_shares[..]] {
            for s in arr {
                for &limb in s {
                    buf.extend_from_slice(&limb.to_le_bytes());
                }
            }
        }
        let digest = sha3_256(&buf);
        zeroize_slice(&mut buf);
        digest
    }

    /// Compute the keyed `SHA3-256` (Minicrypt) sender ownership authorization tag (`HIGH-10`).
    pub fn compute_sender_auth_tag(
        &self,
        domain_id: &[u8; 32],
        sender_auth_key: &[u8; 32],
    ) -> [u8; 32] {
        let payload = self.share_payload_digest();
        let mut msg = [0u8; 20 + 32 + 32 + 32];
        msg[..20].copy_from_slice(b"VRNM_TURBO_TX_AUTH_1");
        msg[20..52].copy_from_slice(domain_id);
        msg[52..84].copy_from_slice(sender_auth_key);
        msg[84..116].copy_from_slice(&payload);
        let tag = sha3_256(&msg);
        zeroize_slice(&mut msg);
        tag
    }

    /// Attach `tx_nonce` and authenticate this request under the sender slot's registered key.
    pub fn authenticate(
        &mut self,
        domain_id: &[u8; 32],
        tx_nonce: u64,
        sender_auth_key: &[u8; 32],
    ) {
        self.tx_nonce = tx_nonce;
        self.sender_auth_tag = self.compute_sender_auth_tag(domain_id, sender_auth_key);
    }

    /// Domain-separated replay-protection nullifier binding `(domain_id, bucket_id, sender_slot, tx_nonce)`.
    pub fn request_nullifier(&self, domain_id: &[u8; 32]) -> [u8; 32] {
        let mut msg = [0u8; 24 + 32 + 8 + 8 + 8];
        msg[..24].copy_from_slice(b"VRNM_TURBO_TX_NULLIF_V01");
        msg[24..56].copy_from_slice(domain_id);
        msg[56..64].copy_from_slice(&(self.bucket_id as u64).to_le_bytes());
        msg[64..72].copy_from_slice(&(self.sender_slot as u64).to_le_bytes());
        msg[72..80].copy_from_slice(&self.tx_nonce.to_le_bytes());
        sha3_256(&msg)
    }
}

impl Drop for TurboTransferRequest {
    fn drop(&mut self) {
        zeroize_slice(&mut self.sender_auth_tag);
        zeroize_share4_slice(&mut self.v_bits);
        zeroize_share4_slice(&mut self.r_bits);
        zeroize_share4_slice(&mut self.recip_new_bits);
        zeroize_share4_slice(&mut self.selector_shares);
    }
}

/// Accumulate one Boolean check `x * (x - 1) == 0` into the unreduced Horner RLC accumulator
/// `z[0..4]` (plus scalar constant accumulator `z_const`) using ONE single-use [`BeaverSquare`].
///
/// Exact identity:
/// - Open `d = x - a` (1 opening, dual degree-1 parity verified with 0 `mul_mod`, 0 `inv_mod`).
/// - Since `x = a + d`, `x * (x - 1) = a^2 + (2*d - 1)*a + d*(d - 1) (mod PRIME_P)`.
/// - Both `[a^2]` and `(2*d - 1)*[a]` are valid degree-1 sharings with fresh independent
///   randomness in `[a^2]`, and `d*(d - 1)` is a public scalar folded into `z_const`.
#[inline(always)]
fn accumulate_bool_square_rlc(
    x: &Share4,
    sq: &mut BeaverSquare,
    gamma: u128,
    z: &mut Share4,
    z_const: &mut u128,
) -> Result<(), TurboShieldedError> {
    let d = TurboLagrange2Of4::open_diff(x, &sq.a)?;
    let two_d_minus_1 = sub_mod(add_mod(d, d), 1);
    let d_dm1 = mul_unreduced(d, sub_mod(d, 1));

    // Branchless Horner step across all 4 independent validator lanes:
    // z[i] = z[i] * gamma + (2*d - 1) * a[i] + a_sq[i]  (all values stay <= PRIME_P).
    // Borrow `sq.a` and `sq.a_sq` directly to avoid creating unzeroized stack copies.
    {
        let a = &sq.a;
        let a_sq = &sq.a_sq;
        z[0] = add_unreduced(
            add_unreduced(mul_unreduced(z[0], gamma), mul_unreduced(two_d_minus_1, a[0])),
            a_sq[0],
        );
        z[1] = add_unreduced(
            add_unreduced(mul_unreduced(z[1], gamma), mul_unreduced(two_d_minus_1, a[1])),
            a_sq[1],
        );
        z[2] = add_unreduced(
            add_unreduced(mul_unreduced(z[2], gamma), mul_unreduced(two_d_minus_1, a[2])),
            a_sq[2],
        );
        z[3] = add_unreduced(
            add_unreduced(mul_unreduced(z[3], gamma), mul_unreduced(two_d_minus_1, a[3])),
            a_sq[3],
        );
    }
    *z_const = add_unreduced(mul_unreduced(*z_const, gamma), d_dm1);

    // Immediately wipe consumed square pair while still hot in L1 cache.
    sq.wipe_in_place_nofence();
    Ok(())
}

/// Execute and verify a single full 52-bit + 16-slot confidential transfer against a mutable
/// bucket state `[Share4; 16]` with **ZERO heap allocations** and **224 total openings**.
///
/// Consumes and volatile-zeroizes `squares[0..172]`, `star`, and `triples[0..17]` unconditionally
/// (even on early parameter errors).
///
/// Algebraic proof & update pipeline:
/// 1. `172` single-opening [`BeaverSquare`] Boolean checks (`52 v_bits + 52 r_bits + 52 recip_new_bits
///    + 16 s_bits`) folded via Horner's rule into `[Z]` at fresh non-zero challenge `gamma`.
/// 2. Blinded recipient post-debit balance `[B_recip_after_debit] = sum_{k=0}^{15} [s_k * B'_k]`
///    (where `B'_{sender} = B_{sender} - v`) via `triples[0..16]`.
/// 3. Fold checks: `B_sender - v - r == 0`, `(B_recip_after_debit + v) - recip_new == 0` (`M-05`),
///    and `sum(s_k) - 1 == 0` into `[Z]`.
/// 4. Multiplicative blinding `[Z_blind] = [rho] * [Z]` via `triples[16]` followed by dual-parity
///    verified opening of `[Z_blind]` -> MUST equal `0`.
/// 5. `1` shared opening `beta = v - b_v` + `16` openings `alpha_k = s_k - a_k` via [`BeaverStar16`]
///    to credit `+[s_k * v]` blindly across ALL 16 bucket slots and debit `-[v]` from `sender_slot`.
#[inline]
pub fn execute_transfer_in_bucket(
    balances: &mut [Share4; TURBO_BUCKET_SIZE],
    req: &TurboTransferRequest,
    squares: &mut [BeaverSquare],
    star: &mut BeaverStar16,
    triples: &mut [BeaverTriple4],
    gamma: u128,
) -> Result<(), TurboShieldedError> {
    if req.sender_slot >= TURBO_BUCKET_SIZE {
        wipe_remaining_tx_beaver(squares, 0, star, triples, 0);
        return Err(TurboShieldedError::InvalidSlot {
            slot: req.sender_slot,
        });
    }
    if gamma == 0 || gamma >= PRIME_P {
        wipe_remaining_tx_beaver(squares, 0, star, triples, 0);
        return Err(TurboShieldedError::InvalidParameters(
            "RLC challenge gamma must be in [1, PRIME_P)",
        ));
    }
    // M-07: Mix fresh post-input OS entropy into RLC challenge so caller-known gamma cannot
    // enable canceling-residual range/conservation bypasses.
    let gamma = mul_mod_fast(gamma, random_nonzero_challenge());
    if squares.len() < SQUARES_PER_TURBO_TX {
        wipe_remaining_tx_beaver(squares, 0, star, triples, 0);
        return Err(TurboShieldedError::BeaverSquaresExhausted {
            needed: SQUARES_PER_TURBO_TX,
            available: squares.len(),
        });
    }
    if triples.len() < TRIPLES_PER_TURBO_TX {
        wipe_remaining_tx_beaver(squares, 0, star, triples, 0);
        return Err(TurboShieldedError::BeaverTriplesExhausted {
            needed: TRIPLES_PER_TURBO_TX,
            available: triples.len(),
        });
    }
    // Validate ALL 16 bucket balance slots are canonical `< PRIME_P` upfront so no subsequent
    // `add_unreduced(bal[i], t_i)` can ever overflow on corrupted non-sender slots.
    for slot in balances.iter() {
        if slot[0] >= PRIME_P || slot[1] >= PRIME_P || slot[2] >= PRIME_P || slot[3] >= PRIME_P {
            wipe_remaining_tx_beaver(squares, 0, star, triples, 0);
            return Err(TurboShieldedError::FieldElementOutOfRange);
        }
    }

    let mut z: Share4 = [0u128; 4];
    let mut z_const: u128 = 0u128;
    let mut sq_idx = 0usize;

    // 1. 52 amount bits: v_j * (v_j - 1) == 0.
    for j in 0..TURBO_RANGE_BITS {
        if let Err(e) = accumulate_bool_square_rlc(
            &req.v_bits[j],
            &mut squares[sq_idx],
            gamma,
            &mut z,
            &mut z_const,
        ) {
            wipe_remaining_tx_beaver(squares, sq_idx, star, triples, 0);
            zeroize_u128(&mut z_const);
            zeroize_share4(&mut z);
            return Err(e);
        }
        sq_idx += 1;
    }

    // 2. 52 remainder bits: r_j * (r_j - 1) == 0.
    for j in 0..TURBO_RANGE_BITS {
        if let Err(e) = accumulate_bool_square_rlc(
            &req.r_bits[j],
            &mut squares[sq_idx],
            gamma,
            &mut z,
            &mut z_const,
        ) {
            wipe_remaining_tx_beaver(squares, sq_idx, star, triples, 0);
            zeroize_u128(&mut z_const);
            zeroize_share4(&mut z);
            return Err(e);
        }
        sq_idx += 1;
    }

    // 3. 52 recipient post-credit balance bits (M-05): recip_new_j * (recip_new_j - 1) == 0.
    for j in 0..TURBO_RANGE_BITS {
        if let Err(e) = accumulate_bool_square_rlc(
            &req.recip_new_bits[j],
            &mut squares[sq_idx],
            gamma,
            &mut z,
            &mut z_const,
        ) {
            wipe_remaining_tx_beaver(squares, sq_idx, star, triples, 0);
            zeroize_u128(&mut z_const);
            zeroize_share4(&mut z);
            return Err(e);
        }
        sq_idx += 1;
    }

    // 4. 16 one-hot selector bits: s_k * (s_k - 1) == 0, plus sum(s_k).
    let mut sum_s: Share4 = [0u128; 4];
    for k in 0..TURBO_BUCKET_SIZE {
        let s_k = &req.selector_shares[k];
        if let Err(e) =
            accumulate_bool_square_rlc(s_k, &mut squares[sq_idx], gamma, &mut z, &mut z_const)
        {
            wipe_remaining_tx_beaver(squares, sq_idx, star, triples, 0);
            zeroize_u128(&mut z_const);
            zeroize_share4(&mut z);
            zeroize_share4(&mut sum_s);
            return Err(e);
        }
        sq_idx += 1;
        sum_s[0] = add_unreduced(sum_s[0], s_k[0]);
        sum_s[1] = add_unreduced(sum_s[1], s_k[1]);
        sum_s[2] = add_unreduced(sum_s[2], s_k[2]);
        sum_s[3] = add_unreduced(sum_s[3], s_k[3]);
    }

    // 5. Recompose [v], [r], and [recip_new] with zero `mul_mod`.
    let mut v_shares = compose_bits_16(&req.v_bits);
    let mut r_shares = compose_bits_16(&req.r_bits);
    let mut recip_new_shares = compose_bits_16(&req.recip_new_bits);

    // 6. Compute blinded recipient post-debit balance [B_recip_after_debit] = sum s_k * B'_k
    //    (where B'_{sender_slot} = B_{sender_slot} - v) using triples[0..16] (M-05).
    let mut b_recip_after_debit: Share4 = [0u128; 4];
    for k in 0..TURBO_BUCKET_SIZE {
        let tr = &mut triples[k];
        let mut bal_after_debit = if k == req.sender_slot {
            share4_sub(&balances[k], &v_shares)
        } else {
            balances[k]
        };
        let d_k = match TurboLagrange2Of4::open_diff(&req.selector_shares[k], &tr.a) {
            Ok(v) => v,
            Err(e) => {
                wipe_remaining_tx_beaver(squares, sq_idx, star, triples, k);
                zeroize_u128(&mut z_const);
                zeroize_share4_nofence(&mut z);
                zeroize_share4_nofence(&mut sum_s);
                zeroize_share4_nofence(&mut v_shares);
                zeroize_share4_nofence(&mut r_shares);
                zeroize_share4_nofence(&mut recip_new_shares);
                zeroize_share4_nofence(&mut bal_after_debit);
                zeroize_share4(&mut b_recip_after_debit);
                return Err(e);
            }
        };
        let f_k = match TurboLagrange2Of4::open_diff(&bal_after_debit, &tr.b) {
            Ok(v) => v,
            Err(e) => {
                wipe_remaining_tx_beaver(squares, sq_idx, star, triples, k);
                zeroize_u128(&mut z_const);
                zeroize_share4_nofence(&mut z);
                zeroize_share4_nofence(&mut sum_s);
                zeroize_share4_nofence(&mut v_shares);
                zeroize_share4_nofence(&mut r_shares);
                zeroize_share4_nofence(&mut recip_new_shares);
                zeroize_share4_nofence(&mut bal_after_debit);
                zeroize_share4(&mut b_recip_after_debit);
                return Err(e);
            }
        };
        zeroize_share4_nofence(&mut bal_after_debit);
        let df = mul_mod_fast(d_k, f_k);
        let p0 = add_unreduced(
            add_unreduced(tr.c[0], mul_unreduced(d_k, tr.b[0])),
            add_unreduced(mul_unreduced(f_k, tr.a[0]), df),
        );
        let p1 = add_unreduced(
            add_unreduced(tr.c[1], mul_unreduced(d_k, tr.b[1])),
            add_unreduced(mul_unreduced(f_k, tr.a[1]), df),
        );
        let p2 = add_unreduced(
            add_unreduced(tr.c[2], mul_unreduced(d_k, tr.b[2])),
            add_unreduced(mul_unreduced(f_k, tr.a[2]), df),
        );
        let p3 = add_unreduced(
            add_unreduced(tr.c[3], mul_unreduced(d_k, tr.b[3])),
            add_unreduced(mul_unreduced(f_k, tr.a[3]), df),
        );
        b_recip_after_debit[0] = add_unreduced(b_recip_after_debit[0], p0);
        b_recip_after_debit[1] = add_unreduced(b_recip_after_debit[1], p1);
        b_recip_after_debit[2] = add_unreduced(b_recip_after_debit[2], p2);
        b_recip_after_debit[3] = add_unreduced(b_recip_after_debit[3], p3);
        tr.wipe_in_place_nofence();
    }
    b_recip_after_debit[0] = canon_le_p(b_recip_after_debit[0]);
    b_recip_after_debit[1] = canon_le_p(b_recip_after_debit[1]);
    b_recip_after_debit[2] = canon_le_p(b_recip_after_debit[2]);
    b_recip_after_debit[3] = canon_le_p(b_recip_after_debit[3]);

    // 7. Fold sender balance (B_sender - v - r == 0), recipient post-credit balance
    //    ((B_recip_after_debit + v) - recip_new == 0), and selector sum (sum(s_k) - 1 == 0).
    let sender_bal = &balances[req.sender_slot];
    z[0] = add_unreduced(
        mul_unreduced(z[0], gamma),
        sub_mod(sub_mod(sender_bal[0], v_shares[0]), r_shares[0]),
    );
    z[1] = add_unreduced(
        mul_unreduced(z[1], gamma),
        sub_mod(sub_mod(sender_bal[1], v_shares[1]), r_shares[1]),
    );
    z[2] = add_unreduced(
        mul_unreduced(z[2], gamma),
        sub_mod(sub_mod(sender_bal[2], v_shares[2]), r_shares[2]),
    );
    z[3] = add_unreduced(
        mul_unreduced(z[3], gamma),
        sub_mod(sub_mod(sender_bal[3], v_shares[3]), r_shares[3]),
    );
    zeroize_share4_nofence(&mut r_shares);
    z_const = mul_unreduced(z_const, gamma);

    // Recipient post-credit balance check (M-05): B_recip_after_debit + v - recip_new == 0.
    z[0] = add_unreduced(
        mul_unreduced(z[0], gamma),
        sub_mod(
            add_mod(b_recip_after_debit[0], v_shares[0]),
            recip_new_shares[0],
        ),
    );
    z[1] = add_unreduced(
        mul_unreduced(z[1], gamma),
        sub_mod(
            add_mod(b_recip_after_debit[1], v_shares[1]),
            recip_new_shares[1],
        ),
    );
    z[2] = add_unreduced(
        mul_unreduced(z[2], gamma),
        sub_mod(
            add_mod(b_recip_after_debit[2], v_shares[2]),
            recip_new_shares[2],
        ),
    );
    z[3] = add_unreduced(
        mul_unreduced(z[3], gamma),
        sub_mod(
            add_mod(b_recip_after_debit[3], v_shares[3]),
            recip_new_shares[3],
        ),
    );
    zeroize_share4_nofence(&mut b_recip_after_debit);
    zeroize_share4_nofence(&mut recip_new_shares);
    z_const = mul_unreduced(z_const, gamma);

    // Selector sum check: sum(s_k) - 1 == 0.
    z[0] = add_unreduced(mul_unreduced(z[0], gamma), sum_s[0]);
    z[1] = add_unreduced(mul_unreduced(z[1], gamma), sum_s[1]);
    z[2] = add_unreduced(mul_unreduced(z[2], gamma), sum_s[2]);
    z[3] = add_unreduced(mul_unreduced(z[3], gamma), sum_s[3]);
    z_const = add_unreduced(mul_unreduced(z_const, gamma), PRIME_P - 1);
    zeroize_share4_nofence(&mut sum_s);

    // Finalize canonical [Z] = z + z_const and blind with uniform non-zero [rho] via triples[16]
    // ([Z_blind] = [rho] * [Z]) so a non-zero opening leaks ZERO bits!
    let mut z_final: Share4 = [
        canon_le_p(add_unreduced(z[0], z_const)),
        canon_le_p(add_unreduced(z[1], z_const)),
        canon_le_p(add_unreduced(z[2], z_const)),
        canon_le_p(add_unreduced(z[3], z_const)),
    ];
    zeroize_u128(&mut z_const);
    zeroize_share4_nofence(&mut z);

    // HIGH-10: Prove `[rho] != 0` by checking `[rho * rho_inv] == 1` using `triples[17]`
    // BEFORE multiplying `[Z]` by `[rho]`, preventing any `[rho] = [0]` RLC bypass!
    let (mut rho, mut rho_inv) = random_nonzero_pair_share4_fast();
    let (blind_slice, nonzero_slice) = triples[TURBO_BUCKET_SIZE..].split_at_mut(1);
    let blind_triple = &mut blind_slice[0];
    let nonzero_triple = &mut nonzero_slice[0];

    let mut d_nz = match TurboLagrange2Of4::open_diff(&rho, &nonzero_triple.a) {
        Ok(v) => v,
        Err(e) => {
            star.wipe_in_place_nofence();
            blind_triple.wipe_in_place_nofence();
            nonzero_triple.wipe_in_place_nofence();
            zeroize_share4_nofence(&mut rho);
            zeroize_share4_nofence(&mut rho_inv);
            zeroize_share4_nofence(&mut z_final);
            zeroize_share4(&mut v_shares);
            return Err(e);
        }
    };
    let mut e_nz = match TurboLagrange2Of4::open_diff(&rho_inv, &nonzero_triple.b) {
        Ok(v) => v,
        Err(e) => {
            star.wipe_in_place_nofence();
            blind_triple.wipe_in_place_nofence();
            nonzero_triple.wipe_in_place_nofence();
            zeroize_u128(&mut d_nz);
            zeroize_share4_nofence(&mut rho);
            zeroize_share4_nofence(&mut rho_inv);
            zeroize_share4_nofence(&mut z_final);
            zeroize_share4(&mut v_shares);
            return Err(e);
        }
    };
    let mut de_nz = mul_mod_fast(d_nz, e_nz);
    let mut rho_prod: Share4 = [
        canon_le_p(add_unreduced(
            add_unreduced(nonzero_triple.c[0], mul_unreduced(d_nz, nonzero_triple.b[0])),
            add_unreduced(mul_unreduced(e_nz, nonzero_triple.a[0]), de_nz),
        )),
        canon_le_p(add_unreduced(
            add_unreduced(nonzero_triple.c[1], mul_unreduced(d_nz, nonzero_triple.b[1])),
            add_unreduced(mul_unreduced(e_nz, nonzero_triple.a[1]), de_nz),
        )),
        canon_le_p(add_unreduced(
            add_unreduced(nonzero_triple.c[2], mul_unreduced(d_nz, nonzero_triple.b[2])),
            add_unreduced(mul_unreduced(e_nz, nonzero_triple.a[2]), de_nz),
        )),
        canon_le_p(add_unreduced(
            add_unreduced(nonzero_triple.c[3], mul_unreduced(d_nz, nonzero_triple.b[3])),
            add_unreduced(mul_unreduced(e_nz, nonzero_triple.a[3]), de_nz),
        )),
    ];
    nonzero_triple.wipe_in_place_nofence();
    zeroize_u128(&mut d_nz);
    zeroize_u128(&mut e_nz);
    zeroize_u128(&mut de_nz);
    zeroize_share4_nofence(&mut rho_inv);
    let opened_rho_prod = TurboLagrange2Of4::reconstruct_and_verify(&rho_prod);
    zeroize_share4_nofence(&mut rho_prod);
    match opened_rho_prod {
        Ok(1) => {}
        Ok(_) => {
            star.wipe_in_place_nofence();
            blind_triple.wipe_in_place_nofence();
            zeroize_share4_nofence(&mut rho);
            zeroize_share4_nofence(&mut z_final);
            zeroize_share4(&mut v_shares);
            return Err(TurboShieldedError::RlcCheckFailed);
        }
        Err(e) => {
            star.wipe_in_place_nofence();
            blind_triple.wipe_in_place_nofence();
            zeroize_share4_nofence(&mut rho);
            zeroize_share4_nofence(&mut z_final);
            zeroize_share4(&mut v_shares);
            return Err(e);
        }
    }

    let mut d_r = match TurboLagrange2Of4::open_diff(&rho, &blind_triple.a) {
        Ok(v) => v,
        Err(e) => {
            star.wipe_in_place_nofence();
            blind_triple.wipe_in_place_nofence();
            zeroize_share4_nofence(&mut rho);
            zeroize_share4_nofence(&mut z_final);
            zeroize_share4(&mut v_shares);
            return Err(e);
        }
    };
    let mut e_z = match TurboLagrange2Of4::open_diff(&z_final, &blind_triple.b) {
        Ok(v) => v,
        Err(e) => {
            star.wipe_in_place_nofence();
            blind_triple.wipe_in_place_nofence();
            zeroize_u128(&mut d_r);
            zeroize_share4_nofence(&mut rho);
            zeroize_share4_nofence(&mut z_final);
            zeroize_share4(&mut v_shares);
            return Err(e);
        }
    };
    let mut de = mul_mod_fast(d_r, e_z);
    let mut z_blind: Share4 = [
        canon_le_p(add_unreduced(
            add_unreduced(blind_triple.c[0], mul_unreduced(d_r, blind_triple.b[0])),
            add_unreduced(mul_unreduced(e_z, blind_triple.a[0]), de),
        )),
        canon_le_p(add_unreduced(
            add_unreduced(blind_triple.c[1], mul_unreduced(d_r, blind_triple.b[1])),
            add_unreduced(mul_unreduced(e_z, blind_triple.a[1]), de),
        )),
        canon_le_p(add_unreduced(
            add_unreduced(blind_triple.c[2], mul_unreduced(d_r, blind_triple.b[2])),
            add_unreduced(mul_unreduced(e_z, blind_triple.a[2]), de),
        )),
        canon_le_p(add_unreduced(
            add_unreduced(blind_triple.c[3], mul_unreduced(d_r, blind_triple.b[3])),
            add_unreduced(mul_unreduced(e_z, blind_triple.a[3]), de),
        )),
    ];
    blind_triple.wipe_in_place_nofence();
    zeroize_u128(&mut d_r);
    zeroize_u128(&mut e_z);
    zeroize_u128(&mut de);
    zeroize_share4_nofence(&mut rho);
    zeroize_share4_nofence(&mut z_final);

    let opened_z = TurboLagrange2Of4::reconstruct_and_verify(&z_blind);
    zeroize_share4_nofence(&mut z_blind);

    match opened_z {
        Ok(0) => {}
        Ok(_) => {
            star.wipe_in_place_nofence();
            zeroize_share4(&mut v_shares);
            return Err(TurboShieldedError::RlcCheckFailed);
        }
        Err(e) => {
            star.wipe_in_place_nofence();
            zeroize_share4(&mut v_shares);
            return Err(e);
        }
    }

    // 8. Shared-Factor Beaver Star 16-slot blinded recipient update (1 + 16 = 17 openings):
    //    Open beta = v - b_v ONCE, then open alpha_k = s_k - a_k for k = 0..16, and apply
    //    credit_k = c_k + alpha_k * b_v + beta * a_k + alpha_k * beta directly into balances[k].
    let mut beta = match TurboLagrange2Of4::open_diff(&v_shares, &star.b_v) {
        Ok(b) => b,
        Err(e) => {
            star.wipe_in_place_nofence();
            zeroize_share4(&mut v_shares);
            return Err(e);
        }
    };

    let mut alpha_buf = [0u128; TURBO_BUCKET_SIZE];
    for k in 0..TURBO_BUCKET_SIZE {
        match TurboLagrange2Of4::open_diff(&req.selector_shares[k], &star.a[k]) {
            Ok(ak) => alpha_buf[k] = ak,
            Err(e) => {
                star.wipe_in_place_nofence();
                zeroize_u128(&mut beta);
                zeroize_share4_nofence(&mut v_shares);
                zeroize_u128_slice(&mut alpha_buf);
                return Err(e);
            }
        }
    }

    // Debit sender before crediting all 16 slots (all checks have already passed).
    let sender = &mut balances[req.sender_slot];
    sender[0] = sub_mod(sender[0], v_shares[0]);
    sender[1] = sub_mod(sender[1], v_shares[1]);
    sender[2] = sub_mod(sender[2], v_shares[2]);
    sender[3] = sub_mod(sender[3], v_shares[3]);

    // Apply all 16 blinded credits in place (every slot's share re-randomizes via fresh [c_k]).
    // Borrow `star.b_v`, `star.a[k]`, `star.c[k]` by reference to avoid unzeroized stack copies.
    {
        let bv = &star.b_v;
        for k in 0..TURBO_BUCKET_SIZE {
            let alpha_k = alpha_buf[k];
            let ab = mul_unreduced(alpha_k, beta);
            let ak = &star.a[k];
            let ck = &star.c[k];
            let bal = &mut balances[k];

            let t0 = add_unreduced(
                add_unreduced(mul_unreduced(alpha_k, bv[0]), mul_unreduced(beta, ak[0])),
                add_unreduced(ck[0], ab),
            );
            let t1 = add_unreduced(
                add_unreduced(mul_unreduced(alpha_k, bv[1]), mul_unreduced(beta, ak[1])),
                add_unreduced(ck[1], ab),
            );
            let t2 = add_unreduced(
                add_unreduced(mul_unreduced(alpha_k, bv[2]), mul_unreduced(beta, ak[2])),
                add_unreduced(ck[2], ab),
            );
            let t3 = add_unreduced(
                add_unreduced(mul_unreduced(alpha_k, bv[3]), mul_unreduced(beta, ak[3])),
                add_unreduced(ck[3], ab),
            );

            bal[0] = canon_le_p(add_unreduced(bal[0], t0));
            bal[1] = canon_le_p(add_unreduced(bal[1], t1));
            bal[2] = canon_le_p(add_unreduced(bal[2], t2));
            bal[3] = canon_le_p(add_unreduced(bal[3], t3));
        }
    }

    // Immediately wipe consumed star & stack secrets in L1 cache (single trailing fence).
    star.wipe_in_place_nofence();
    zeroize_u128(&mut beta);
    zeroize_share4_nofence(&mut v_shares);
    zeroize_u128_slice(&mut alpha_buf);
    Ok(())
}

/// Wipe any unconsumed squares, the star, and triples on an early error exit.
#[inline]
fn wipe_remaining_tx_beaver(
    squares: &mut [BeaverSquare],
    from_idx: usize,
    star: &mut BeaverStar16,
    triples: &mut [BeaverTriple4],
    from_tr: usize,
) {
    let end = squares.len().min(SQUARES_PER_TURBO_TX);
    if from_idx < end {
        for sq in &mut squares[from_idx..end] {
            sq.wipe_in_place_nofence();
        }
    }
    let tr_end = triples.len().min(TRIPLES_PER_TURBO_TX);
    if from_tr < tr_end {
        for tr in &mut triples[from_tr..tr_end] {
            tr.wipe_in_place_nofence();
        }
    }
    star.wipe_in_place_nofence();
    compiler_fence(Ordering::SeqCst);
}

// ============================================================================
// 3b. Symmetric Blinded Sender + Recipient Transfer (`SymmetricShieldedTxRequest`)
// ============================================================================

/// Zero-heap-allocation **Symmetric Blinded** confidential transfer request hiding **BOTH** the
/// sender slot inside `sender_bucket` AND the recipient slot inside `recipient_bucket`.
///
/// Carries stack-allocated `(2, 4)` Shamir shares of:
/// - `16` blinded one-hot sender selector bits `e_k in {0, 1}` with `sum(e_k) == 1`,
/// - `16` blinded one-hot recipient selector bits `s_k in {0, 1}` with `sum(s_k) == 1`,
/// - secret-shared amount `[v]` (consistent with `sum_{j=0}^{51} 2^j * [v_j]`),
/// - `52` amount range bits `v_j in {0, 1}`,
/// - `52` remainder range bits `r_j in {0, 1}` (`r = B_sender - v`),
/// - `52` recipient post-credit balance bits `recip_new_j in {0, 1}` (`recip_new = B_recip_post`).
pub struct SymmetricShieldedTxRequest {
    pub sender_bucket: usize,
    pub recipient_bucket: usize,
    /// Per-request replay-protection nonce bound into `sender_auth_tag` and `request_nullifier`.
    pub tx_nonce: u64,
    /// Keyed `SHA3-256` (Minicrypt) sender bucket authorization tag (`HIGH-10`).
    pub sender_auth_tag: [u8; 32],
    pub sender_selector: [Share4; TURBO_BUCKET_SIZE],
    pub recipient_selector: [Share4; TURBO_BUCKET_SIZE],
    pub amount_share: Share4,
    pub v_bits: [Share4; TURBO_RANGE_BITS],
    pub r_bits: [Share4; TURBO_RANGE_BITS],
    pub recip_new_bits: [Share4; TURBO_RANGE_BITS],
}

impl fmt::Debug for SymmetricShieldedTxRequest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SymmetricShieldedTxRequest")
            .field("sender_bucket", &self.sender_bucket)
            .field("recipient_bucket", &self.recipient_bucket)
            .field("tx_nonce", &self.tx_nonce)
            .field("sender_auth_tag", &"<redacted>")
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl SymmetricShieldedTxRequest {
    /// Construct a valid symmetric blinded transfer from `(sender_bucket, sender_slot)` (with known
    /// `sender_balance`) sending `amount` to `(recipient_bucket, recipient_slot)` (with known
    /// `recipient_balance`) in one batched OS entropy read. Supports BOTH cross-bucket and
    /// intra-bucket (`sender_bucket == recipient_bucket`) transfers, enforcing 52-bit range bounds
    /// on amount, sender remainder, and recipient post-credit balance (`M-05`).
    pub fn new(
        sender_bucket: usize,
        recipient_bucket: usize,
        sender_slot: usize,
        sender_balance: u128,
        recipient_slot: usize,
        recipient_balance: u128,
        amount: u128,
    ) -> Result<Self, TurboShieldedError> {
        if sender_slot >= TURBO_BUCKET_SIZE {
            return Err(TurboShieldedError::InvalidSlot { slot: sender_slot });
        }
        if recipient_slot >= TURBO_BUCKET_SIZE {
            return Err(TurboShieldedError::InvalidSlot {
                slot: recipient_slot,
            });
        }
        let max_val = (1u128 << TURBO_RANGE_BITS) - 1;
        if amount > max_val || sender_balance < amount || (sender_balance - amount) > max_val {
            return Err(TurboShieldedError::InvalidParameters(
                "amount or remainder outside [0, 2^52)",
            ));
        }
        let mut recip_post =
            if sender_bucket == recipient_bucket && sender_slot == recipient_slot {
                sender_balance
            } else {
                recipient_balance
                    .checked_add(amount)
                    .ok_or(TurboShieldedError::InvalidParameters(
                        "recipient post-credit balance overflow",
                    ))?
            };
        if recip_post > max_val {
            return Err(TurboShieldedError::InvalidParameters(
                "recipient post-credit balance exceeds 2^52 - 1",
            ));
        }

        let mut remainder = sender_balance - amount;
        const TOTAL_POLYS: usize = SQUARES_PER_SYMMETRIC_TX;
        let mut rands = [0u128; TOTAL_POLYS];
        fill_random_field_elems(&mut rands);

        let mut v_bits = [[0u128; 4]; TURBO_RANGE_BITS];
        let mut r_bits = [[0u128; 4]; TURBO_RANGE_BITS];
        let mut recip_new_bits = [[0u128; 4]; TURBO_RANGE_BITS];
        let mut sender_selector = [[0u128; 4]; TURBO_BUCKET_SIZE];
        let mut recipient_selector = [[0u128; 4]; TURBO_BUCKET_SIZE];

        let mut idx = 0usize;
        for j in 0..TURBO_RANGE_BITS {
            let vb = (amount >> j) & 1;
            v_bits[j] = TurboLagrange2Of4::eval_poly_deg1(vb, rands[idx]);
            idx += 1;
        }
        for j in 0..TURBO_RANGE_BITS {
            let rb = (remainder >> j) & 1;
            r_bits[j] = TurboLagrange2Of4::eval_poly_deg1(rb, rands[idx]);
            idx += 1;
        }
        for j in 0..TURBO_RANGE_BITS {
            let nb = (recip_post >> j) & 1;
            recip_new_bits[j] = TurboLagrange2Of4::eval_poly_deg1(nb, rands[idx]);
            idx += 1;
        }
        for k in 0..TURBO_BUCKET_SIZE {
            let ek = if k == sender_slot { 1u128 } else { 0u128 };
            sender_selector[k] = TurboLagrange2Of4::eval_poly_deg1(ek, rands[idx]);
            idx += 1;
        }
        for k in 0..TURBO_BUCKET_SIZE {
            let sk = if k == recipient_slot { 1u128 } else { 0u128 };
            recipient_selector[k] = TurboLagrange2Of4::eval_poly_deg1(sk, rands[idx]);
            idx += 1;
        }

        let amount_share = compose_bits_16(&v_bits);
        zeroize_u128(&mut remainder);
        zeroize_u128(&mut recip_post);
        zeroize_u128_slice(&mut rands);
        Ok(Self {
            sender_bucket,
            recipient_bucket,
            tx_nonce: 0,
            sender_auth_tag: [0u8; 32],
            sender_selector,
            recipient_selector,
            amount_share,
            v_bits,
            r_bits,
            recip_new_bits,
        })
    }

    /// Construct a symmetric blinded request from raw share arrays (for distributed clients and
    /// adversarial security tests); derives `amount_share = compose_bits_16(&v_bits)`.
    pub fn new_raw(
        sender_bucket: usize,
        recipient_bucket: usize,
        sender_selector: [Share4; TURBO_BUCKET_SIZE],
        recipient_selector: [Share4; TURBO_BUCKET_SIZE],
        v_bits: [Share4; TURBO_RANGE_BITS],
        r_bits: [Share4; TURBO_RANGE_BITS],
        recip_new_bits: [Share4; TURBO_RANGE_BITS],
    ) -> Self {
        let amount_share = compose_bits_16(&v_bits);
        Self {
            sender_bucket,
            recipient_bucket,
            tx_nonce: 0,
            sender_auth_tag: [0u8; 32],
            sender_selector,
            recipient_selector,
            amount_share,
            v_bits,
            r_bits,
            recip_new_bits,
        }
    }

    /// Construct from raw share arrays including an explicit `amount_share` (for adversarial tests).
    #[allow(clippy::too_many_arguments)]
    pub fn new_raw_with_amount(
        sender_bucket: usize,
        recipient_bucket: usize,
        sender_selector: [Share4; TURBO_BUCKET_SIZE],
        recipient_selector: [Share4; TURBO_BUCKET_SIZE],
        amount_share: Share4,
        v_bits: [Share4; TURBO_RANGE_BITS],
        r_bits: [Share4; TURBO_RANGE_BITS],
        recip_new_bits: [Share4; TURBO_RANGE_BITS],
    ) -> Self {
        Self {
            sender_bucket,
            recipient_bucket,
            tx_nonce: 0,
            sender_auth_tag: [0u8; 32],
            sender_selector,
            recipient_selector,
            amount_share,
            v_bits,
            r_bits,
            recip_new_bits,
        }
    }

    fn share_payload_digest(&self) -> [u8; 32] {
        let mut buf = Vec::with_capacity(
            32 + 24 + (3 * TURBO_RANGE_BITS + 2 * TURBO_BUCKET_SIZE + 1) * TURBO_NUM_VALIDATORS * 16,
        );
        buf.extend_from_slice(b"VRNM_SYM_TX_PAYLOAD_V001");
        buf.extend_from_slice(&(self.sender_bucket as u64).to_le_bytes());
        buf.extend_from_slice(&(self.recipient_bucket as u64).to_le_bytes());
        buf.extend_from_slice(&self.tx_nonce.to_le_bytes());
        for &limb in &self.amount_share {
            buf.extend_from_slice(&limb.to_le_bytes());
        }
        for arr in [
            &self.sender_selector[..],
            &self.recipient_selector[..],
            &self.v_bits[..],
            &self.r_bits[..],
            &self.recip_new_bits[..],
        ] {
            for s in arr {
                for &limb in s {
                    buf.extend_from_slice(&limb.to_le_bytes());
                }
            }
        }
        let digest = sha3_256(&buf);
        zeroize_slice(&mut buf);
        digest
    }

    /// Compute the keyed `SHA3-256` (Minicrypt) sender bucket authorization tag (`HIGH-10`).
    pub fn compute_sender_auth_tag(
        &self,
        domain_id: &[u8; 32],
        sender_bucket_key: &[u8; 32],
    ) -> [u8; 32] {
        let payload = self.share_payload_digest();
        let mut msg = [0u8; 20 + 32 + 32 + 32];
        msg[..20].copy_from_slice(b"VRNM_SYM_TX_AUTH_V01");
        msg[20..52].copy_from_slice(domain_id);
        msg[52..84].copy_from_slice(sender_bucket_key);
        msg[84..116].copy_from_slice(&payload);
        let tag = sha3_256(&msg);
        zeroize_slice(&mut msg);
        tag
    }

    /// Attach `tx_nonce` and authenticate this symmetric request under `sender_bucket`'s key.
    pub fn authenticate(
        &mut self,
        domain_id: &[u8; 32],
        tx_nonce: u64,
        sender_bucket_key: &[u8; 32],
    ) {
        self.tx_nonce = tx_nonce;
        self.sender_auth_tag = self.compute_sender_auth_tag(domain_id, sender_bucket_key);
    }

    /// Domain-separated replay-protection nullifier binding `(domain_id, sender_bucket, tx_nonce)`.
    pub fn request_nullifier(&self, domain_id: &[u8; 32]) -> [u8; 32] {
        let mut msg = [0u8; 24 + 32 + 8 + 8];
        msg[..24].copy_from_slice(b"VRNM_SYM_TX_NULLIF_V0001");
        msg[24..56].copy_from_slice(domain_id);
        msg[56..64].copy_from_slice(&(self.sender_bucket as u64).to_le_bytes());
        msg[64..72].copy_from_slice(&self.tx_nonce.to_le_bytes());
        sha3_256(&msg)
    }
}

impl Drop for SymmetricShieldedTxRequest {
    fn drop(&mut self) {
        zeroize_slice(&mut self.sender_auth_tag);
        zeroize_share4_slice(&mut self.sender_selector);
        zeroize_share4_slice(&mut self.recipient_selector);
        zeroize_share4(&mut self.amount_share);
        zeroize_share4_slice(&mut self.v_bits);
        zeroize_share4_slice(&mut self.r_bits);
        zeroize_share4_slice(&mut self.recip_new_bits);
    }
}

/// Wipe any unconsumed squares, `BeaverStar32`, and triples on an early error exit.
#[inline]
fn wipe_remaining_symmetric_beaver(
    squares: &mut [BeaverSquare],
    from_sq: usize,
    star32: &mut BeaverStar32,
    triples: &mut [BeaverTriple4],
    from_tr: usize,
) {
    let sq_end = squares.len().min(SQUARES_PER_SYMMETRIC_TX);
    if from_sq < sq_end {
        for sq in &mut squares[from_sq..sq_end] {
            sq.wipe_in_place_nofence();
        }
    }
    let tr_end = triples.len().min(TRIPLES_PER_SYMMETRIC_TX);
    if from_tr < tr_end {
        for tr in &mut triples[from_tr..tr_end] {
            tr.wipe_in_place_nofence();
        }
    }
    star32.wipe_in_place_nofence();
    compiler_fence(Ordering::SeqCst);
}

/// Execute and verify a single **Symmetric Blinded** confidential transfer (**132 openings**,
/// **67-check single blinded Schwartz–Zippel RLC**, **strictly 2 RTTs**, zero heap allocations),
/// hiding BOTH the sender slot inside `sender_balances` AND the recipient slot inside
/// `recipient_balances` (`None` means intra-bucket `sender_bucket == recipient_bucket`).
///
/// Protocol breakdown:
/// - **RTT 1 (`129` parallel openings)**:
///   1. `64` [`BeaverSquare`] Boolean checks (`16 v_bits + 16 r_bits + 16 e_bits + 16 s_bits`).
///   2. `32` [`BeaverTriple4`] openings across `triples[0..16]` computing blinded sender balance
///      `[B_sender] = sum_{k=0}^{15} [e_k * B_k]`.
///   3. `33` [`BeaverStar32`] openings (`1` shared `beta = v - b_v` + `16` sender `alpha_e` + `16`
///      recipient `alpha_s`) preparing all 16 blinded debits `[e_k * v]` and 16 blinded credits
///      `[s_k * v]`.
///   4. Local Horner folding of all `67` checks (`64` Boolean + `B_sender - v - r` + `sum(e_k) - 1`
///      + `sum(s_k) - 1`) into `[Z]`.
/// - **RTT 2 (`3` openings)**:
///   5. Multiplicative blinding `[Z_blind] = [rho] * [Z]` via `triples[16]` (`2` openings) +
///      degree-2 verified opening of `[Z_blind]` (`1` opening) -> MUST equal `0` (soundness
///      `<= 66 / (2^127 - 2) < 2^-120`, 0 bits leaked on failure).
/// - **Atomic Update**:
///   6. Only after all checks succeed, apply `-[e_k * v]` to all 16 sender slots and `+[s_k * v]`
///      to all 16 recipient slots in place (re-randomizing EVERY slot in both buckets).
#[inline]
pub fn execute_symmetric_blinded_transfer_in_buckets(
    sender_balances: &mut [Share4; TURBO_BUCKET_SIZE],
    mut recipient_balances: Option<&mut [Share4; TURBO_BUCKET_SIZE]>,
    req: &SymmetricShieldedTxRequest,
    squares: &mut [BeaverSquare],
    star32: &mut BeaverStar32,
    triples: &mut [BeaverTriple4],
    gamma: u128,
) -> Result<(), TurboShieldedError> {
    if gamma == 0 || gamma >= PRIME_P {
        wipe_remaining_symmetric_beaver(squares, 0, star32, triples, 0);
        return Err(TurboShieldedError::InvalidParameters(
            "RLC challenge gamma must be in [1, PRIME_P)",
        ));
    }
    // M-07: Mix fresh post-input OS entropy into RLC challenge so caller-known gamma cannot
    // enable canceling-residual range/conservation bypasses.
    let gamma = mul_mod_fast(gamma, random_nonzero_challenge());
    if squares.len() < SQUARES_PER_SYMMETRIC_TX {
        wipe_remaining_symmetric_beaver(squares, 0, star32, triples, 0);
        return Err(TurboShieldedError::BeaverSquaresExhausted {
            needed: SQUARES_PER_SYMMETRIC_TX,
            available: squares.len(),
        });
    }
    if triples.len() < TRIPLES_PER_SYMMETRIC_TX {
        wipe_remaining_symmetric_beaver(squares, 0, star32, triples, 0);
        return Err(TurboShieldedError::BeaverTriplesExhausted {
            needed: TRIPLES_PER_SYMMETRIC_TX,
            available: triples.len(),
        });
    }

    // Validate canonical `< PRIME_P` on all sender & recipient bucket slots upfront.
    for slot in sender_balances.iter() {
        if slot[0] >= PRIME_P || slot[1] >= PRIME_P || slot[2] >= PRIME_P || slot[3] >= PRIME_P {
            wipe_remaining_symmetric_beaver(squares, 0, star32, triples, 0);
            return Err(TurboShieldedError::FieldElementOutOfRange);
        }
    }
    if let Some(ref dst) = recipient_balances {
        for slot in dst.iter() {
            if slot[0] >= PRIME_P || slot[1] >= PRIME_P || slot[2] >= PRIME_P || slot[3] >= PRIME_P
            {
                wipe_remaining_symmetric_beaver(squares, 0, star32, triples, 0);
                return Err(TurboShieldedError::FieldElementOutOfRange);
            }
        }
    }
    // M-09: Verify `req.amount_share` degree-1 upfront BEFORE opening `[Z_blind]` so no balance-
    // probing oracle exists between `RlcCheckFailed` and `InconsistentShares`.
    if let Err(e) = TurboLagrange2Of4::verify_degree1(&req.amount_share) {
        wipe_remaining_symmetric_beaver(squares, 0, star32, triples, 0);
        return Err(e);
    }

    let mut z: Share4 = [0u128; 4];
    let mut z_const: u128 = 0u128;
    let mut sq_idx = 0usize;

    // 1. 16 amount bits: v_j * (v_j - 1) == 0 (16 openings).
    for j in 0..TURBO_RANGE_BITS {
        if let Err(e) = accumulate_bool_square_rlc(
            &req.v_bits[j],
            &mut squares[sq_idx],
            gamma,
            &mut z,
            &mut z_const,
        ) {
            wipe_remaining_symmetric_beaver(squares, sq_idx, star32, triples, 0);
            zeroize_u128(&mut z_const);
            zeroize_share4(&mut z);
            return Err(e);
        }
        sq_idx += 1;
    }

    // 2. 52 remainder bits: r_j * (r_j - 1) == 0.
    for j in 0..TURBO_RANGE_BITS {
        if let Err(e) = accumulate_bool_square_rlc(
            &req.r_bits[j],
            &mut squares[sq_idx],
            gamma,
            &mut z,
            &mut z_const,
        ) {
            wipe_remaining_symmetric_beaver(squares, sq_idx, star32, triples, 0);
            zeroize_u128(&mut z_const);
            zeroize_share4(&mut z);
            return Err(e);
        }
        sq_idx += 1;
    }

    // 2b. 52 recipient post-credit balance bits (M-05): recip_new_j * (recip_new_j - 1) == 0.
    for j in 0..TURBO_RANGE_BITS {
        if let Err(e) = accumulate_bool_square_rlc(
            &req.recip_new_bits[j],
            &mut squares[sq_idx],
            gamma,
            &mut z,
            &mut z_const,
        ) {
            wipe_remaining_symmetric_beaver(squares, sq_idx, star32, triples, 0);
            zeroize_u128(&mut z_const);
            zeroize_share4(&mut z);
            return Err(e);
        }
        sq_idx += 1;
    }

    // 3. 16 sender one-hot selector bits: e_k * (e_k - 1) == 0 + sum(e_k).
    let mut sum_e: Share4 = [0u128; 4];
    for k in 0..TURBO_BUCKET_SIZE {
        let e_k = &req.sender_selector[k];
        if let Err(e) =
            accumulate_bool_square_rlc(e_k, &mut squares[sq_idx], gamma, &mut z, &mut z_const)
        {
            wipe_remaining_symmetric_beaver(squares, sq_idx, star32, triples, 0);
            zeroize_u128(&mut z_const);
            zeroize_share4(&mut z);
            zeroize_share4(&mut sum_e);
            return Err(e);
        }
        sq_idx += 1;
        sum_e[0] = add_unreduced(sum_e[0], e_k[0]);
        sum_e[1] = add_unreduced(sum_e[1], e_k[1]);
        sum_e[2] = add_unreduced(sum_e[2], e_k[2]);
        sum_e[3] = add_unreduced(sum_e[3], e_k[3]);
    }

    // 4. 16 recipient one-hot selector bits: s_k * (s_k - 1) == 0 + sum(s_k).
    let mut sum_s: Share4 = [0u128; 4];
    for k in 0..TURBO_BUCKET_SIZE {
        let s_k = &req.recipient_selector[k];
        if let Err(e) =
            accumulate_bool_square_rlc(s_k, &mut squares[sq_idx], gamma, &mut z, &mut z_const)
        {
            wipe_remaining_symmetric_beaver(squares, sq_idx, star32, triples, 0);
            zeroize_u128(&mut z_const);
            zeroize_share4(&mut z);
            zeroize_share4(&mut sum_e);
            zeroize_share4(&mut sum_s);
            return Err(e);
        }
        sq_idx += 1;
        sum_s[0] = add_unreduced(sum_s[0], s_k[0]);
        sum_s[1] = add_unreduced(sum_s[1], s_k[1]);
        sum_s[2] = add_unreduced(sum_s[2], s_k[2]);
        sum_s[3] = add_unreduced(sum_s[3], s_k[3]);
    }

    // Recompose [v], [r], and [recip_new] with zero `mul_mod`.
    let mut v_shares = compose_bits_16(&req.v_bits);
    let mut r_shares = compose_bits_16(&req.r_bits);
    let mut recip_new_shares = compose_bits_16(&req.recip_new_bits);

    // 5a. Compute 32-Slot Shared-Factor BeaverStar32 debits and credits on stack BEFORE state
    //     mutation so intra-bucket post-debit balances are exact even for self-transfers.
    //     All opened masks (`beta`, `alpha_e`, `alpha_s`) are blinded by fresh uniform bank masks.
    let mut beta = match TurboLagrange2Of4::open_diff(&v_shares, &star32.b_v) {
        Ok(b) => b,
        Err(e) => {
            wipe_remaining_symmetric_beaver(squares, sq_idx, star32, triples, 0);
            zeroize_u128(&mut z_const);
            zeroize_share4_nofence(&mut z);
            zeroize_share4_nofence(&mut sum_e);
            zeroize_share4_nofence(&mut sum_s);
            zeroize_share4_nofence(&mut v_shares);
            zeroize_share4_nofence(&mut r_shares);
            zeroize_share4(&mut recip_new_shares);
            return Err(e);
        }
    };
    let mut alpha_e = [0u128; TURBO_BUCKET_SIZE];
    for k in 0..TURBO_BUCKET_SIZE {
        match TurboLagrange2Of4::open_diff(&req.sender_selector[k], &star32.a[k]) {
            Ok(ak) => alpha_e[k] = ak,
            Err(e) => {
                wipe_remaining_symmetric_beaver(squares, sq_idx, star32, triples, 0);
                zeroize_u128(&mut z_const);
                zeroize_u128(&mut beta);
                zeroize_share4_nofence(&mut z);
                zeroize_share4_nofence(&mut sum_e);
                zeroize_share4_nofence(&mut sum_s);
                zeroize_share4_nofence(&mut v_shares);
                zeroize_share4_nofence(&mut r_shares);
                zeroize_share4_nofence(&mut recip_new_shares);
                zeroize_u128_slice(&mut alpha_e);
                return Err(e);
            }
        }
    }
    let mut alpha_s = [0u128; TURBO_BUCKET_SIZE];
    for k in 0..TURBO_BUCKET_SIZE {
        match TurboLagrange2Of4::open_diff(
            &req.recipient_selector[k],
            &star32.a[TURBO_BUCKET_SIZE + k],
        ) {
            Ok(ak) => alpha_s[k] = ak,
            Err(e) => {
                wipe_remaining_symmetric_beaver(squares, sq_idx, star32, triples, 0);
                zeroize_u128(&mut z_const);
                zeroize_u128(&mut beta);
                zeroize_share4_nofence(&mut z);
                zeroize_share4_nofence(&mut sum_e);
                zeroize_share4_nofence(&mut sum_s);
                zeroize_share4_nofence(&mut v_shares);
                zeroize_share4_nofence(&mut r_shares);
                zeroize_share4_nofence(&mut recip_new_shares);
                zeroize_u128_slice(&mut alpha_e);
                zeroize_u128_slice(&mut alpha_s);
                return Err(e);
            }
        }
    }

    let mut debits = [[0u128; 4]; TURBO_BUCKET_SIZE];
    let mut credits = [[0u128; 4]; TURBO_BUCKET_SIZE];
    {
        let bv = &star32.b_v;
        for k in 0..TURBO_BUCKET_SIZE {
            let ae = alpha_e[k];
            let ab = mul_unreduced(ae, beta);
            let ak = &star32.a[k];
            let ck = &star32.c[k];
            debits[k] = [
                canon_le_p(add_unreduced(
                    add_unreduced(mul_unreduced(ae, bv[0]), mul_unreduced(beta, ak[0])),
                    add_unreduced(ck[0], ab),
                )),
                canon_le_p(add_unreduced(
                    add_unreduced(mul_unreduced(ae, bv[1]), mul_unreduced(beta, ak[1])),
                    add_unreduced(ck[1], ab),
                )),
                canon_le_p(add_unreduced(
                    add_unreduced(mul_unreduced(ae, bv[2]), mul_unreduced(beta, ak[2])),
                    add_unreduced(ck[2], ab),
                )),
                canon_le_p(add_unreduced(
                    add_unreduced(mul_unreduced(ae, bv[3]), mul_unreduced(beta, ak[3])),
                    add_unreduced(ck[3], ab),
                )),
            ];
        }
        for k in 0..TURBO_BUCKET_SIZE {
            let a_s = alpha_s[k];
            let ab = mul_unreduced(a_s, beta);
            let ak = &star32.a[TURBO_BUCKET_SIZE + k];
            let ck = &star32.c[TURBO_BUCKET_SIZE + k];
            credits[k] = [
                canon_le_p(add_unreduced(
                    add_unreduced(mul_unreduced(a_s, bv[0]), mul_unreduced(beta, ak[0])),
                    add_unreduced(ck[0], ab),
                )),
                canon_le_p(add_unreduced(
                    add_unreduced(mul_unreduced(a_s, bv[1]), mul_unreduced(beta, ak[1])),
                    add_unreduced(ck[1], ab),
                )),
                canon_le_p(add_unreduced(
                    add_unreduced(mul_unreduced(a_s, bv[2]), mul_unreduced(beta, ak[2])),
                    add_unreduced(ck[2], ab),
                )),
                canon_le_p(add_unreduced(
                    add_unreduced(mul_unreduced(a_s, bv[3]), mul_unreduced(beta, ak[3])),
                    add_unreduced(ck[3], ab),
                )),
            ];
        }
    }
    star32.wipe_in_place_nofence();
    zeroize_u128(&mut beta);
    zeroize_u128_slice(&mut alpha_e);
    zeroize_u128_slice(&mut alpha_s);

    // 5b. Blinded sender balance inner product `[B_sender] = sum_{k=0}^{15} [e_k * B_k]`
    //     using `triples[0..16]`.
    let mut b_sender: Share4 = [0u128; 4];
    for k in 0..TURBO_BUCKET_SIZE {
        let tr = &mut triples[k];
        let d_k = match TurboLagrange2Of4::open_diff(&req.sender_selector[k], &tr.a) {
            Ok(v) => v,
            Err(e) => {
                wipe_remaining_symmetric_beaver(squares, sq_idx, star32, triples, k);
                zeroize_u128(&mut z_const);
                zeroize_share4_nofence(&mut z);
                zeroize_share4_nofence(&mut sum_e);
                zeroize_share4_nofence(&mut sum_s);
                zeroize_share4_nofence(&mut v_shares);
                zeroize_share4_nofence(&mut r_shares);
                zeroize_share4_nofence(&mut recip_new_shares);
                zeroize_share4_slice(&mut debits);
                zeroize_share4_slice(&mut credits);
                zeroize_share4(&mut b_sender);
                return Err(e);
            }
        };
        let f_k = match TurboLagrange2Of4::open_diff(&sender_balances[k], &tr.b) {
            Ok(v) => v,
            Err(e) => {
                wipe_remaining_symmetric_beaver(squares, sq_idx, star32, triples, k);
                zeroize_u128(&mut z_const);
                zeroize_share4_nofence(&mut z);
                zeroize_share4_nofence(&mut sum_e);
                zeroize_share4_nofence(&mut sum_s);
                zeroize_share4_nofence(&mut v_shares);
                zeroize_share4_nofence(&mut r_shares);
                zeroize_share4_nofence(&mut recip_new_shares);
                zeroize_share4_slice(&mut debits);
                zeroize_share4_slice(&mut credits);
                zeroize_share4(&mut b_sender);
                return Err(e);
            }
        };
        let df = mul_mod_fast(d_k, f_k);
        let p0 = add_unreduced(
            add_unreduced(tr.c[0], mul_unreduced(d_k, tr.b[0])),
            add_unreduced(mul_unreduced(f_k, tr.a[0]), df),
        );
        let p1 = add_unreduced(
            add_unreduced(tr.c[1], mul_unreduced(d_k, tr.b[1])),
            add_unreduced(mul_unreduced(f_k, tr.a[1]), df),
        );
        let p2 = add_unreduced(
            add_unreduced(tr.c[2], mul_unreduced(d_k, tr.b[2])),
            add_unreduced(mul_unreduced(f_k, tr.a[2]), df),
        );
        let p3 = add_unreduced(
            add_unreduced(tr.c[3], mul_unreduced(d_k, tr.b[3])),
            add_unreduced(mul_unreduced(f_k, tr.a[3]), df),
        );
        b_sender[0] = add_unreduced(b_sender[0], p0);
        b_sender[1] = add_unreduced(b_sender[1], p1);
        b_sender[2] = add_unreduced(b_sender[2], p2);
        b_sender[3] = add_unreduced(b_sender[3], p3);
        tr.wipe_in_place_nofence();
    }
    b_sender[0] = canon_le_p(b_sender[0]);
    b_sender[1] = canon_le_p(b_sender[1]);
    b_sender[2] = canon_le_p(b_sender[2]);
    b_sender[3] = canon_le_p(b_sender[3]);

    // 5c. Blinded recipient post-debit balance inner product (M-05):
    //     `[B_recip_after_debit] = sum_{k=0}^{15} [s_k * B'_k]` using `triples[16..32]`.
    let mut b_recip_after_debit: Share4 = [0u128; 4];
    for k in 0..TURBO_BUCKET_SIZE {
        let tr_idx = TURBO_BUCKET_SIZE + k;
        let tr = &mut triples[tr_idx];
        let mut dst_bal_after_debit = match recipient_balances.as_deref() {
            Some(dst) => dst[k],
            None => share4_sub(&sender_balances[k], &debits[k]),
        };
        let d_k = match TurboLagrange2Of4::open_diff(&req.recipient_selector[k], &tr.a) {
            Ok(v) => v,
            Err(e) => {
                wipe_remaining_symmetric_beaver(squares, sq_idx, star32, triples, tr_idx);
                zeroize_u128(&mut z_const);
                zeroize_share4_nofence(&mut z);
                zeroize_share4_nofence(&mut sum_e);
                zeroize_share4_nofence(&mut sum_s);
                zeroize_share4_nofence(&mut v_shares);
                zeroize_share4_nofence(&mut r_shares);
                zeroize_share4_nofence(&mut recip_new_shares);
                zeroize_share4_nofence(&mut b_sender);
                zeroize_share4_nofence(&mut dst_bal_after_debit);
                zeroize_share4_slice(&mut debits);
                zeroize_share4_slice(&mut credits);
                zeroize_share4(&mut b_recip_after_debit);
                return Err(e);
            }
        };
        let f_k = match TurboLagrange2Of4::open_diff(&dst_bal_after_debit, &tr.b) {
            Ok(v) => v,
            Err(e) => {
                wipe_remaining_symmetric_beaver(squares, sq_idx, star32, triples, tr_idx);
                zeroize_u128(&mut z_const);
                zeroize_share4_nofence(&mut z);
                zeroize_share4_nofence(&mut sum_e);
                zeroize_share4_nofence(&mut sum_s);
                zeroize_share4_nofence(&mut v_shares);
                zeroize_share4_nofence(&mut r_shares);
                zeroize_share4_nofence(&mut recip_new_shares);
                zeroize_share4_nofence(&mut b_sender);
                zeroize_share4_nofence(&mut dst_bal_after_debit);
                zeroize_share4_slice(&mut debits);
                zeroize_share4_slice(&mut credits);
                zeroize_share4(&mut b_recip_after_debit);
                return Err(e);
            }
        };
        zeroize_share4_nofence(&mut dst_bal_after_debit);
        let df = mul_mod_fast(d_k, f_k);
        let p0 = add_unreduced(
            add_unreduced(tr.c[0], mul_unreduced(d_k, tr.b[0])),
            add_unreduced(mul_unreduced(f_k, tr.a[0]), df),
        );
        let p1 = add_unreduced(
            add_unreduced(tr.c[1], mul_unreduced(d_k, tr.b[1])),
            add_unreduced(mul_unreduced(f_k, tr.a[1]), df),
        );
        let p2 = add_unreduced(
            add_unreduced(tr.c[2], mul_unreduced(d_k, tr.b[2])),
            add_unreduced(mul_unreduced(f_k, tr.a[2]), df),
        );
        let p3 = add_unreduced(
            add_unreduced(tr.c[3], mul_unreduced(d_k, tr.b[3])),
            add_unreduced(mul_unreduced(f_k, tr.a[3]), df),
        );
        b_recip_after_debit[0] = add_unreduced(b_recip_after_debit[0], p0);
        b_recip_after_debit[1] = add_unreduced(b_recip_after_debit[1], p1);
        b_recip_after_debit[2] = add_unreduced(b_recip_after_debit[2], p2);
        b_recip_after_debit[3] = add_unreduced(b_recip_after_debit[3], p3);
        tr.wipe_in_place_nofence();
    }
    b_recip_after_debit[0] = canon_le_p(b_recip_after_debit[0]);
    b_recip_after_debit[1] = canon_le_p(b_recip_after_debit[1]);
    b_recip_after_debit[2] = canon_le_p(b_recip_after_debit[2]);
    b_recip_after_debit[3] = canon_le_p(b_recip_after_debit[3]);

    // 6. Fold linear conservation checks into [Z]:
    //    - B_sender - v - r == 0
    //    - (B_recip_after_debit + v) - recip_new == 0 (M-05)
    //    - sum(e_k) - 1 == 0
    //    - sum(s_k) - 1 == 0
    //    - req.amount_share - v == 0
    z[0] = add_unreduced(
        mul_unreduced(z[0], gamma),
        sub_mod(sub_mod(b_sender[0], v_shares[0]), r_shares[0]),
    );
    z[1] = add_unreduced(
        mul_unreduced(z[1], gamma),
        sub_mod(sub_mod(b_sender[1], v_shares[1]), r_shares[1]),
    );
    z[2] = add_unreduced(
        mul_unreduced(z[2], gamma),
        sub_mod(sub_mod(b_sender[2], v_shares[2]), r_shares[2]),
    );
    z[3] = add_unreduced(
        mul_unreduced(z[3], gamma),
        sub_mod(sub_mod(b_sender[3], v_shares[3]), r_shares[3]),
    );
    zeroize_share4_nofence(&mut b_sender);
    zeroize_share4_nofence(&mut r_shares);
    z_const = mul_unreduced(z_const, gamma);

    // Recipient post-credit balance conservation (M-05): B_recip_after_debit + v - recip_new == 0.
    z[0] = add_unreduced(
        mul_unreduced(z[0], gamma),
        sub_mod(
            add_mod(b_recip_after_debit[0], v_shares[0]),
            recip_new_shares[0],
        ),
    );
    z[1] = add_unreduced(
        mul_unreduced(z[1], gamma),
        sub_mod(
            add_mod(b_recip_after_debit[1], v_shares[1]),
            recip_new_shares[1],
        ),
    );
    z[2] = add_unreduced(
        mul_unreduced(z[2], gamma),
        sub_mod(
            add_mod(b_recip_after_debit[2], v_shares[2]),
            recip_new_shares[2],
        ),
    );
    z[3] = add_unreduced(
        mul_unreduced(z[3], gamma),
        sub_mod(
            add_mod(b_recip_after_debit[3], v_shares[3]),
            recip_new_shares[3],
        ),
    );
    zeroize_share4_nofence(&mut b_recip_after_debit);
    zeroize_share4_nofence(&mut recip_new_shares);
    z_const = mul_unreduced(z_const, gamma);

    // sum(e_k) - 1 == 0.
    z[0] = add_unreduced(mul_unreduced(z[0], gamma), sum_e[0]);
    z[1] = add_unreduced(mul_unreduced(z[1], gamma), sum_e[1]);
    z[2] = add_unreduced(mul_unreduced(z[2], gamma), sum_e[2]);
    z[3] = add_unreduced(mul_unreduced(z[3], gamma), sum_e[3]);
    z_const = add_unreduced(mul_unreduced(z_const, gamma), PRIME_P - 1);
    zeroize_share4_nofence(&mut sum_e);

    // sum(s_k) - 1 == 0.
    z[0] = add_unreduced(mul_unreduced(z[0], gamma), sum_s[0]);
    z[1] = add_unreduced(mul_unreduced(z[1], gamma), sum_s[1]);
    z[2] = add_unreduced(mul_unreduced(z[2], gamma), sum_s[2]);
    z[3] = add_unreduced(mul_unreduced(z[3], gamma), sum_s[3]);
    z_const = add_unreduced(mul_unreduced(z_const, gamma), PRIME_P - 1);
    zeroize_share4_nofence(&mut sum_s);

    // Fold `req.amount_share - v_shares == 0` into the blinded RLC.
    z[0] = add_unreduced(
        mul_unreduced(z[0], gamma),
        sub_mod(req.amount_share[0], v_shares[0]),
    );
    z[1] = add_unreduced(
        mul_unreduced(z[1], gamma),
        sub_mod(req.amount_share[1], v_shares[1]),
    );
    z[2] = add_unreduced(
        mul_unreduced(z[2], gamma),
        sub_mod(req.amount_share[2], v_shares[2]),
    );
    z[3] = add_unreduced(
        mul_unreduced(z[3], gamma),
        sub_mod(req.amount_share[3], v_shares[3]),
    );
    z_const = mul_unreduced(z_const, gamma);

    let mut z_final: Share4 = [
        canon_le_p(add_unreduced(z[0], z_const)),
        canon_le_p(add_unreduced(z[1], z_const)),
        canon_le_p(add_unreduced(z[2], z_const)),
        canon_le_p(add_unreduced(z[3], z_const)),
    ];
    zeroize_u128(&mut z_const);
    zeroize_share4_nofence(&mut z);

    // 7. Blinded Schwartz-Zippel RLC verification via `triples[32..34]` (`HIGH-10`: prove
    //    `[rho * rho_inv] == 1` BEFORE multiplying `[Z]` by `[rho]`).
    let (mut rho, mut rho_inv) = random_nonzero_pair_share4_fast();
    let (blind_slice, nonzero_slice) = triples[2 * TURBO_BUCKET_SIZE..].split_at_mut(1);
    let blind_triple = &mut blind_slice[0];
    let nonzero_triple = &mut nonzero_slice[0];

    let mut d_nz = match TurboLagrange2Of4::open_diff(&rho, &nonzero_triple.a) {
        Ok(v) => v,
        Err(e) => {
            blind_triple.wipe_in_place_nofence();
            nonzero_triple.wipe_in_place_nofence();
            zeroize_share4_nofence(&mut rho);
            zeroize_share4_nofence(&mut rho_inv);
            zeroize_share4_nofence(&mut z_final);
            zeroize_share4_slice(&mut debits);
            zeroize_share4_slice(&mut credits);
            zeroize_share4(&mut v_shares);
            return Err(e);
        }
    };
    let mut e_nz = match TurboLagrange2Of4::open_diff(&rho_inv, &nonzero_triple.b) {
        Ok(v) => v,
        Err(e) => {
            blind_triple.wipe_in_place_nofence();
            nonzero_triple.wipe_in_place_nofence();
            zeroize_u128(&mut d_nz);
            zeroize_share4_nofence(&mut rho);
            zeroize_share4_nofence(&mut rho_inv);
            zeroize_share4_nofence(&mut z_final);
            zeroize_share4_slice(&mut debits);
            zeroize_share4_slice(&mut credits);
            zeroize_share4(&mut v_shares);
            return Err(e);
        }
    };
    let mut de_nz = mul_mod_fast(d_nz, e_nz);
    let mut rho_prod: Share4 = [
        canon_le_p(add_unreduced(
            add_unreduced(nonzero_triple.c[0], mul_unreduced(d_nz, nonzero_triple.b[0])),
            add_unreduced(mul_unreduced(e_nz, nonzero_triple.a[0]), de_nz),
        )),
        canon_le_p(add_unreduced(
            add_unreduced(nonzero_triple.c[1], mul_unreduced(d_nz, nonzero_triple.b[1])),
            add_unreduced(mul_unreduced(e_nz, nonzero_triple.a[1]), de_nz),
        )),
        canon_le_p(add_unreduced(
            add_unreduced(nonzero_triple.c[2], mul_unreduced(d_nz, nonzero_triple.b[2])),
            add_unreduced(mul_unreduced(e_nz, nonzero_triple.a[2]), de_nz),
        )),
        canon_le_p(add_unreduced(
            add_unreduced(nonzero_triple.c[3], mul_unreduced(d_nz, nonzero_triple.b[3])),
            add_unreduced(mul_unreduced(e_nz, nonzero_triple.a[3]), de_nz),
        )),
    ];
    nonzero_triple.wipe_in_place_nofence();
    zeroize_u128(&mut d_nz);
    zeroize_u128(&mut e_nz);
    zeroize_u128(&mut de_nz);
    zeroize_share4_nofence(&mut rho_inv);
    let opened_rho_prod = TurboLagrange2Of4::reconstruct_and_verify(&rho_prod);
    zeroize_share4_nofence(&mut rho_prod);
    match opened_rho_prod {
        Ok(1) => {}
        Ok(_) => {
            blind_triple.wipe_in_place_nofence();
            zeroize_share4_nofence(&mut rho);
            zeroize_share4_nofence(&mut z_final);
            zeroize_share4_slice(&mut debits);
            zeroize_share4_slice(&mut credits);
            zeroize_share4(&mut v_shares);
            return Err(TurboShieldedError::RlcCheckFailed);
        }
        Err(e) => {
            blind_triple.wipe_in_place_nofence();
            zeroize_share4_nofence(&mut rho);
            zeroize_share4_nofence(&mut z_final);
            zeroize_share4_slice(&mut debits);
            zeroize_share4_slice(&mut credits);
            zeroize_share4(&mut v_shares);
            return Err(e);
        }
    }

    let mut d_r = match TurboLagrange2Of4::open_diff(&rho, &blind_triple.a) {
        Ok(v) => v,
        Err(e) => {
            blind_triple.wipe_in_place_nofence();
            zeroize_share4_nofence(&mut rho);
            zeroize_share4_nofence(&mut z_final);
            zeroize_share4_slice(&mut debits);
            zeroize_share4_slice(&mut credits);
            zeroize_share4(&mut v_shares);
            return Err(e);
        }
    };
    let mut e_z = match TurboLagrange2Of4::open_diff(&z_final, &blind_triple.b) {
        Ok(v) => v,
        Err(e) => {
            blind_triple.wipe_in_place_nofence();
            zeroize_u128(&mut d_r);
            zeroize_share4_nofence(&mut rho);
            zeroize_share4_nofence(&mut z_final);
            zeroize_share4_slice(&mut debits);
            zeroize_share4_slice(&mut credits);
            zeroize_share4(&mut v_shares);
            return Err(e);
        }
    };
    let mut de = mul_mod_fast(d_r, e_z);
    let mut z_blind: Share4 = [
        canon_le_p(add_unreduced(
            add_unreduced(blind_triple.c[0], mul_unreduced(d_r, blind_triple.b[0])),
            add_unreduced(mul_unreduced(e_z, blind_triple.a[0]), de),
        )),
        canon_le_p(add_unreduced(
            add_unreduced(blind_triple.c[1], mul_unreduced(d_r, blind_triple.b[1])),
            add_unreduced(mul_unreduced(e_z, blind_triple.a[1]), de),
        )),
        canon_le_p(add_unreduced(
            add_unreduced(blind_triple.c[2], mul_unreduced(d_r, blind_triple.b[2])),
            add_unreduced(mul_unreduced(e_z, blind_triple.a[2]), de),
        )),
        canon_le_p(add_unreduced(
            add_unreduced(blind_triple.c[3], mul_unreduced(d_r, blind_triple.b[3])),
            add_unreduced(mul_unreduced(e_z, blind_triple.a[3]), de),
        )),
    ];
    blind_triple.wipe_in_place_nofence();
    zeroize_u128(&mut d_r);
    zeroize_u128(&mut e_z);
    zeroize_u128(&mut de);
    zeroize_share4_nofence(&mut rho);
    zeroize_share4_nofence(&mut z_final);

    let opened_z = TurboLagrange2Of4::reconstruct_and_verify(&z_blind);
    zeroize_share4_nofence(&mut z_blind);

    match opened_z {
        Ok(0) => {}
        Ok(_) => {
            zeroize_share4_slice(&mut debits);
            zeroize_share4_slice(&mut credits);
            zeroize_share4(&mut v_shares);
            return Err(TurboShieldedError::RlcCheckFailed);
        }
        Err(e) => {
            zeroize_share4_slice(&mut debits);
            zeroize_share4_slice(&mut credits);
            zeroize_share4(&mut v_shares);
            return Err(e);
        }
    }

    // 8. All checks passed! Atomically apply debits and credits in place.
    for k in 0..TURBO_BUCKET_SIZE {
        let bal = &mut sender_balances[k];
        bal[0] = sub_mod(bal[0], debits[k][0]);
        bal[1] = sub_mod(bal[1], debits[k][1]);
        bal[2] = sub_mod(bal[2], debits[k][2]);
        bal[3] = sub_mod(bal[3], debits[k][3]);
    }
    let dst_balances: &mut [Share4; TURBO_BUCKET_SIZE] = match recipient_balances.as_deref_mut() {
        Some(dst) => dst,
        None => sender_balances,
    };
    for k in 0..TURBO_BUCKET_SIZE {
        let bal = &mut dst_balances[k];
        bal[0] = add_mod(bal[0], credits[k][0]);
        bal[1] = add_mod(bal[1], credits[k][1]);
        bal[2] = add_mod(bal[2], credits[k][2]);
        bal[3] = add_mod(bal[3], credits[k][3]);
    }

    zeroize_share4_slice(&mut debits);
    zeroize_share4_slice(&mut credits);
    zeroize_share4(&mut v_shares);
    Ok(())
}

// ============================================================================
// 4. Persistent Multi-Core Sharded Bucket Pool (`TurboShieldedCluster`)
// ============================================================================

/// Cache-line-aligned anonymity bucket preventing false sharing across parallel CPU cores.
#[repr(C, align(64))]
#[derive(Clone)]
struct TurboAnonymityBucket {
    balances: [Share4; TURBO_BUCKET_SIZE],
}

impl fmt::Debug for TurboAnonymityBucket {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TurboAnonymityBucket")
            .field("slots", &TURBO_BUCKET_SIZE)
            .field("balances", &"<redacted>")
            .finish()
    }
}

impl Drop for TurboAnonymityBucket {
    fn drop(&mut self) {
        zeroize_share4_slice(&mut self.balances);
    }
}

/// Per-worker disjoint job descriptor written by the coordinator before incrementing `epoch`.
#[derive(Clone, Copy)]
struct WorkerJob {
    bucket_start: usize,
    bucket_end: usize,
    buckets_ptr: *const TurboAnonymityBucket,
    staged_ptr: *mut TurboAnonymityBucket,
    bucket_offsets_ptr: *const usize,
    sorted_indices_ptr: *const usize,
    requests_ptr: *const TurboTransferRequest,
    squares_ptr: *mut BeaverSquare,
    stars_ptr: *mut BeaverStar16,
    triples_ptr: *mut BeaverTriple4,
    gamma: u128,
}

// SAFETY: Every worker receives strictly disjoint `[bucket_start..bucket_end)`, disjoint
// `staged_ptr` subrange, disjoint `squares_ptr`/`stars_ptr`/`triples_ptr` subranges, and immutable
// shared views of `buckets_ptr`, `bucket_offsets_ptr`, `sorted_indices_ptr`, and `requests_ptr`.
// All pointers remain valid for the entire epoch while the coordinator waits on `done_count`.
unsafe impl Send for WorkerJob {}

impl WorkerJob {
    const fn empty() -> Self {
        Self {
            bucket_start: 0,
            bucket_end: 0,
            buckets_ptr: std::ptr::null(),
            staged_ptr: std::ptr::null_mut(),
            bucket_offsets_ptr: std::ptr::null(),
            sorted_indices_ptr: std::ptr::null(),
            requests_ptr: std::ptr::null(),
            squares_ptr: std::ptr::null_mut(),
            stars_ptr: std::ptr::null_mut(),
            triples_ptr: std::ptr::null_mut(),
            gamma: 1,
        }
    }
}

/// Cache-line-padded per-worker slot avoiding false sharing between persistent threads.
#[repr(C, align(64))]
struct WorkerSlot {
    job: UnsafeCell<WorkerJob>,
    result: UnsafeCell<Option<TurboShieldedError>>,
}

// SAFETY: Synchronized via `PoolShared::epoch` (coordinator writes `job` before `epoch` release;
// worker reads `job` after `epoch` acquire and writes `result` before `done_count` release;
// coordinator reads `result` only after `done_count` acquire).
unsafe impl Sync for WorkerSlot {}

/// Shared coordination state for persistent worker threads.
struct PoolShared {
    epoch: AtomicU64,
    shutdown: AtomicBool,
    worker_panicked: AtomicBool,
    done_count: AtomicUsize,
    sleeping: AtomicUsize,
    wake_mu: Mutex<()>,
    wake_cv: Condvar,
    slots: Box<[WorkerSlot]>,
}

/// RAII drop guard executed inside each background worker iteration so `done_count` is ALWAYS
/// incremented even if `run_worker_job` panics, preventing permanent coordinator spin deadlock (CRIT-06).
struct WorkerDoneGuard<'a> {
    shared: &'a PoolShared,
    completed_cleanly: bool,
}

impl Drop for WorkerDoneGuard<'_> {
    fn drop(&mut self) {
        if !self.completed_cleanly {
            self.shared.worker_panicked.store(true, Ordering::Release);
        }
        self.shared.done_count.fetch_add(1, Ordering::Release);
    }
}

/// RAII unwind guard in `execute_parallel_batch` ensuring every background worker has finished
/// reading the current batch's raw pointers and cleared its slot BEFORE any caller slice or
/// `&mut TurboBeaverBank` reference can drop (eliminates CRIT-06 coordinator-panic UAF!).
struct TurboBatchDispatchGuard<'a> {
    shared: &'a PoolShared,
    bg_workers: usize,
    dispatched: bool,
    armed: bool,
}

impl Drop for TurboBatchDispatchGuard<'_> {
    fn drop(&mut self) {
        if self.armed && self.dispatched && self.bg_workers > 0 {
            while self.shared.done_count.load(Ordering::Acquire) < self.bg_workers {
                std::hint::spin_loop();
            }
            for w in 0..self.bg_workers {
                // SAFETY: All background workers have finished this epoch and incremented `done_count`
                // with Release (synchronized via Acquire above), so no worker accesses `slots[w]`.
                unsafe {
                    *self.shared.slots[w].job.get() = WorkerJob::empty();
                    let _ = (*self.shared.slots[w].result.get()).take();
                }
            }
        }
    }
}

/// Execute one worker's disjoint bucket range `[bucket_start..bucket_end)` against its
/// pre-allocated `staged` buckets and disjoint Beaver slices.
///
/// # Safety
/// Caller guarantees all pointers in `job` are valid and non-aliasing with all other workers
/// for the full duration of the call.
unsafe fn run_worker_job(job: WorkerJob) -> Option<TurboShieldedError> {
    if job.bucket_start >= job.bucket_end {
        return None;
    }

    let mut sq_off = 0usize;
    let mut star_off = 0usize;
    let mut triple_off = 0usize;

    for b in job.bucket_start..job.bucket_end {
        // SAFETY: `bucket_offsets_ptr` has length `num_buckets + 1` and `b < bucket_end <= num_buckets`.
        let start = unsafe { *job.bucket_offsets_ptr.add(b) };
        let end = unsafe { *job.bucket_offsets_ptr.add(b + 1) };
        if start == end {
            continue;
        }

        // Copy committed bucket balances into this bucket's disjoint staged buffer.
        // SAFETY: `b` is exclusively owned by this worker in `[bucket_start..bucket_end)`.
        let staged_bucket = unsafe { &mut *job.staged_ptr.add(b) };
        let src_bucket = unsafe { &*job.buckets_ptr.add(b) };
        staged_bucket.balances = src_bucket.balances;

        for idx_pos in start..end {
            // SAFETY: `idx_pos` is within `requests.len()`.
            let req_idx = unsafe { *job.sorted_indices_ptr.add(idx_pos) };
            let req = unsafe { &*job.requests_ptr.add(req_idx) };
            let tx_squares = unsafe {
                std::slice::from_raw_parts_mut(job.squares_ptr.add(sq_off), SQUARES_PER_TURBO_TX)
            };
            let tx_star = unsafe { &mut *job.stars_ptr.add(star_off) };
            let tx_triples = unsafe {
                std::slice::from_raw_parts_mut(
                    job.triples_ptr.add(triple_off),
                    TRIPLES_PER_TURBO_TX,
                )
            };
            sq_off += SQUARES_PER_TURBO_TX;
            star_off += STARS_PER_TURBO_TX;
            triple_off += TRIPLES_PER_TURBO_TX;

            if let Err(e) = execute_transfer_in_bucket(
                &mut staged_bucket.balances,
                req,
                tx_squares,
                tx_star,
                tx_triples,
                job.gamma,
            ) {
                // Wipe any remaining unconsumed Beaver items assigned to this worker's shard
                // so no partially-allocated randomness lingers in memory on error.
                let total_txs_in_shard = unsafe {
                    *job.bucket_offsets_ptr.add(job.bucket_end)
                        - *job.bucket_offsets_ptr.add(job.bucket_start)
                };
                let total_sq = total_txs_in_shard * SQUARES_PER_TURBO_TX;
                let total_st = total_txs_in_shard * STARS_PER_TURBO_TX;
                let total_tr = total_txs_in_shard * TRIPLES_PER_TURBO_TX;
                if sq_off < total_sq {
                    let rem_sq = unsafe {
                        std::slice::from_raw_parts_mut(
                            job.squares_ptr.add(sq_off),
                            total_sq - sq_off,
                        )
                    };
                    for sq in rem_sq {
                        sq.wipe_in_place_nofence();
                    }
                }
                if star_off < total_st {
                    let rem_st = unsafe {
                        std::slice::from_raw_parts_mut(
                            job.stars_ptr.add(star_off),
                            total_st - star_off,
                        )
                    };
                    for st in rem_st {
                        st.wipe_in_place_nofence();
                    }
                }
                if triple_off < total_tr {
                    let rem_tr = unsafe {
                        std::slice::from_raw_parts_mut(
                            job.triples_ptr.add(triple_off),
                            total_tr - triple_off,
                        )
                    };
                    for tr in rem_tr {
                        tr.wipe_in_place_nofence();
                    }
                }
                compiler_fence(Ordering::SeqCst);
                return Some(e);
            }
        }
    }

    None
}

/// Persistent multi-core sharded `(3, 4)` Shamir IT-MPC shielded ledger cluster.
///
/// Spawns persistent OS worker threads ONCE at construction time (sized to
/// `std::thread::available_parallelism()`, capped by `num_buckets`), partitions disjoint
/// anonymity buckets across workers with zero lock contention, zero per-batch thread spawn
/// overhead, zero per-transfer heap allocations, and atomic cluster-wide rollback on any error.
pub struct TurboShieldedCluster {
    buckets: Vec<TurboAnonymityBucket>,
    staged: Vec<TurboAnonymityBucket>,
    /// Domain separator binding sender ownership tags and replay nullifiers (`HIGH-10`).
    domain_id: [u8; 32],
    /// Registered sender ownership auth keys per `(bucket_id, slot)` (`HIGH-10`).
    slot_auth_keys: Vec<[[u8; 32]; TURBO_BUCKET_SIZE]>,
    /// Registration bitmask per `(bucket_id, slot)`.
    slot_auth_registered: Vec<[bool; TURBO_BUCKET_SIZE]>,
    /// Registered sender bucket auth keys for symmetric blinded transfers (`HIGH-10`).
    bucket_auth_keys: Vec<Option<[u8; 32]>>,
    /// Spent transfer request nullifiers blocking replay attacks (`HIGH-10`).
    spent_nullifiers: HashSet<[u8; 32]>,
    /// Cumulative minted supply per connected bucket component (indexed by Union-Find root,
    /// capped at `2^52 - 1` so no sequence of intra- or cross-bucket transfers can ever overflow
    /// any slot above `max_val` and permanently lock funds, closing H-08).
    bucket_minted: Vec<u128>,
    /// Disjoint-set parent pointers tracking buckets connected by cross-bucket transfers.
    bucket_parent: Vec<usize>,
    /// Reusable O(N) counting-sort scratch buffers for zero-alloc batch partitioning.
    bucket_counts: Vec<usize>,
    bucket_offsets: Vec<usize>,
    bucket_write_pos: Vec<usize>,
    sorted_indices: Vec<usize>,
    /// Total worker count including coordinator thread 0.
    num_workers: usize,
    /// Shared epoch coordinator + persistent background worker handles (`num_workers - 1`).
    shared: Arc<PoolShared>,
    workers: Vec<JoinHandle<()>>,
}

impl fmt::Debug for TurboShieldedCluster {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TurboShieldedCluster")
            .field("num_buckets", &self.buckets.len())
            .field("num_workers", &self.num_workers)
            .field("spent_nullifiers", &self.spent_nullifiers.len())
            .field("auth_keys", &"<redacted>")
            .finish()
    }
}

impl TurboShieldedCluster {
    /// Initialize a shielded cluster with `num_buckets` anonymity buckets of 16 accounts each
    /// and spawn persistent multi-core worker threads ONCE.
    pub fn new(num_buckets: usize) -> Result<Self, TurboShieldedError> {
        let cores = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1);
        Self::with_workers(num_buckets, cores)
    }

    /// Initialize a shielded cluster with an explicit worker thread count (clamped to `[1, num_buckets]`).
    pub fn with_workers(
        num_buckets: usize,
        requested_workers: usize,
    ) -> Result<Self, TurboShieldedError> {
        if num_buckets == 0 {
            return Err(TurboShieldedError::InvalidParameters(
                "num_buckets must be >= 1",
            ));
        }

        let total_accounts = num_buckets
            .checked_mul(TURBO_BUCKET_SIZE)
            .ok_or(TurboShieldedError::InvalidParameters(
                "num_buckets overflow",
            ))?;
        let mut rands = vec![0u128; total_accounts];
        fill_random_field_elems(&mut rands);

        let mut domain_id = [0u8; 32];
        fill_os_random_fast(&mut domain_id);

        let mut buckets = Vec::with_capacity(num_buckets);
        let mut staged = Vec::with_capacity(num_buckets);
        let mut r_idx = 0usize;
        for _ in 0..num_buckets {
            let mut balances = [[0u128; 4]; TURBO_BUCKET_SIZE];
            for slot in balances.iter_mut() {
                *slot = TurboLagrange2Of4::eval_poly_deg1(0, rands[r_idx]);
                r_idx += 1;
            }
            buckets.push(TurboAnonymityBucket { balances });
            staged.push(TurboAnonymityBucket {
                balances: [[0u128; 4]; TURBO_BUCKET_SIZE],
            });
        }
        zeroize_u128_slice(&mut rands);

        let num_workers = requested_workers.max(1).min(num_buckets);
        let bg_workers = num_workers - 1;

        let slots: Box<[WorkerSlot]> = (0..bg_workers)
            .map(|_| WorkerSlot {
                job: UnsafeCell::new(WorkerJob::empty()),
                result: UnsafeCell::new(None),
            })
            .collect();

        let shared = Arc::new(PoolShared {
            epoch: AtomicU64::new(0),
            shutdown: AtomicBool::new(false),
            worker_panicked: AtomicBool::new(false),
            done_count: AtomicUsize::new(0),
            sleeping: AtomicUsize::new(0),
            wake_mu: Mutex::new(()),
            wake_cv: Condvar::new(),
            slots,
        });

        let mut workers = Vec::with_capacity(bg_workers);
        for w in 0..bg_workers {
            let shared_clone = Arc::clone(&shared);
            let handle = std::thread::Builder::new()
                .name(format!("vernam-turbo-mpc-{w}"))
                .spawn(move || {
                    let mut seen_epoch = 0u64;
                    loop {
                        let mut spins = 0u32;
                        let mut cur = shared_clone.epoch.load(Ordering::Acquire);
                        while cur == seen_epoch {
                            if shared_clone.shutdown.load(Ordering::Acquire) {
                                return;
                            }
                            if spins < 4096 {
                                spins += 1;
                                std::hint::spin_loop();
                                cur = shared_clone.epoch.load(Ordering::Acquire);
                            } else {
                                let mut guard = shared_clone
                                    .wake_mu
                                    .lock()
                                    .unwrap_or_else(|e| e.into_inner());
                                shared_clone.sleeping.fetch_add(1, Ordering::SeqCst);
                                loop {
                                    cur = shared_clone.epoch.load(Ordering::SeqCst);
                                    if cur != seen_epoch
                                        || shared_clone.shutdown.load(Ordering::SeqCst)
                                    {
                                        break;
                                    }
                                    guard = shared_clone
                                        .wake_cv
                                        .wait(guard)
                                        .unwrap_or_else(|e| e.into_inner());
                                }
                                shared_clone.sleeping.fetch_sub(1, Ordering::SeqCst);
                                drop(guard);
                                if shared_clone.shutdown.load(Ordering::Acquire) {
                                    return;
                                }
                                break;
                            }
                        }
                        seen_epoch = cur;

                        // CRIT-06: Install a panic-safe drop guard + catch_unwind so a worker panic
                        // ALWAYS signals `done_count` and sets `worker_panicked` instead of
                        // deadlocking the coordinator thread forever.
                        let mut done_guard = WorkerDoneGuard {
                            shared: &shared_clone,
                            completed_cleanly: false,
                        };
                        // SAFETY: Coordinator wrote `slots[w].job` before incrementing `epoch`
                        // with Release/SeqCst and will not read `slots[w].result` or clear `job`
                        // until `done_count` reaches `bg_workers`.
                        let job = unsafe { *shared_clone.slots[w].job.get() };
                        let res = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(
                            || unsafe { run_worker_job(job) },
                        )) {
                            Ok(r) => {
                                done_guard.completed_cleanly = true;
                                r
                            }
                            Err(_) => {
                                shared_clone.worker_panicked.store(true, Ordering::Release);
                                Some(TurboShieldedError::InvalidParameters(
                                    "turbo shielded worker panicked during batch execution",
                                ))
                            }
                        };
                        unsafe {
                            *shared_clone.slots[w].result.get() = res;
                        }
                        drop(done_guard);
                    }
                })
                .map_err(|_| {
                    TurboShieldedError::InvalidParameters(
                        "failed to spawn persistent turbo MPC worker thread",
                    )
                })?;
            workers.push(handle);
        }

        Ok(Self {
            buckets,
            staged,
            domain_id,
            slot_auth_keys: vec![[[0u8; 32]; TURBO_BUCKET_SIZE]; num_buckets],
            slot_auth_registered: vec![[false; TURBO_BUCKET_SIZE]; num_buckets],
            bucket_auth_keys: vec![None; num_buckets],
            spent_nullifiers: HashSet::new(),
            bucket_minted: vec![0u128; num_buckets],
            bucket_parent: (0..num_buckets).collect(),
            bucket_counts: vec![0usize; num_buckets],
            bucket_offsets: vec![0usize; num_buckets + 1],
            bucket_write_pos: vec![0usize; num_buckets],
            sorted_indices: Vec::new(),
            num_workers,
            shared,
            workers,
        })
    }

    /// Cluster domain separator binding sender auth tags and replay nullifiers (`HIGH-10`).
    #[inline]
    pub fn domain_id(&self) -> [u8; 32] {
        self.domain_id
    }

    /// Register a sender ownership auth key for `(bucket_id, slot)` (`HIGH-10`).
    pub fn register_slot_auth_key(
        &mut self,
        bucket_id: usize,
        slot: usize,
        auth_key: [u8; 32],
    ) -> Result<(), TurboShieldedError> {
        if bucket_id >= self.buckets.len() {
            return Err(TurboShieldedError::InvalidBucket { bucket_id });
        }
        if slot >= TURBO_BUCKET_SIZE {
            return Err(TurboShieldedError::InvalidSlot { slot });
        }
        self.slot_auth_keys[bucket_id][slot] = auth_key;
        self.slot_auth_registered[bucket_id][slot] = true;
        Ok(())
    }

    /// Register a sender bucket auth key for symmetric blinded transfers (`HIGH-10`).
    pub fn register_bucket_auth_key(
        &mut self,
        bucket_id: usize,
        auth_key: [u8; 32],
    ) -> Result<(), TurboShieldedError> {
        if bucket_id >= self.buckets.len() {
            return Err(TurboShieldedError::InvalidBucket { bucket_id });
        }
        self.bucket_auth_keys[bucket_id] = Some(auth_key);
        Ok(())
    }

    fn verify_turbo_request_auth(
        &self,
        req: &TurboTransferRequest,
    ) -> Result<[u8; 32], TurboShieldedError> {
        if req.bucket_id >= self.buckets.len() {
            return Err(TurboShieldedError::InvalidBucket {
                bucket_id: req.bucket_id,
            });
        }
        if req.sender_slot >= TURBO_BUCKET_SIZE {
            return Err(TurboShieldedError::InvalidSlot {
                slot: req.sender_slot,
            });
        }
        if !self.slot_auth_registered[req.bucket_id][req.sender_slot] {
            return Err(TurboShieldedError::UnauthorizedSender);
        }
        let key = &self.slot_auth_keys[req.bucket_id][req.sender_slot];
        let mut expected = req.compute_sender_auth_tag(&self.domain_id, key);
        let ok = ct_eq_bytes(&expected, &req.sender_auth_tag);
        zeroize_slice(&mut expected);
        if !ok {
            return Err(TurboShieldedError::UnauthorizedSender);
        }
        let nullifier = req.request_nullifier(&self.domain_id);
        if self.spent_nullifiers.contains(&nullifier) {
            return Err(TurboShieldedError::ReplayNullifierDetected);
        }
        Ok(nullifier)
    }

    fn verify_symmetric_request_auth(
        &self,
        req: &SymmetricShieldedTxRequest,
    ) -> Result<[u8; 32], TurboShieldedError> {
        if req.sender_bucket >= self.buckets.len() {
            return Err(TurboShieldedError::InvalidBucket {
                bucket_id: req.sender_bucket,
            });
        }
        let key = self.bucket_auth_keys[req.sender_bucket]
            .as_ref()
            .ok_or(TurboShieldedError::UnauthorizedSender)?;
        let mut expected = req.compute_sender_auth_tag(&self.domain_id, key);
        let ok = ct_eq_bytes(&expected, &req.sender_auth_tag);
        zeroize_slice(&mut expected);
        if !ok {
            return Err(TurboShieldedError::UnauthorizedSender);
        }
        let nullifier = req.request_nullifier(&self.domain_id);
        if self.spent_nullifiers.contains(&nullifier) {
            return Err(TurboShieldedError::ReplayNullifierDetected);
        }
        Ok(nullifier)
    }

    /// Number of anonymity buckets in this cluster.
    #[inline]
    pub fn num_buckets(&self) -> usize {
        self.buckets.len()
    }

    /// Total accounts (`num_buckets * 16`).
    #[inline]
    pub fn total_accounts(&self) -> usize {
        self.buckets.len() * TURBO_BUCKET_SIZE
    }

    /// Number of persistent parallel workers (including coordinator lane 0).
    #[inline]
    pub fn num_workers(&self) -> usize {
        self.num_workers
    }

    /// Mint an initial confidential balance into `(bucket_id, slot)` using fresh `(3, 4)` shares.
    ///
    /// Enforces `existing_balance + amount <= 2^16 - 1` and `bucket_supply + amount <= 2^16 - 1`
    /// so no intra-bucket transfer can ever overflow any slot above `2^16 - 1`.
    pub fn mint_balance(
        &mut self,
        bucket_id: usize,
        slot: usize,
        amount: u128,
    ) -> Result<(), TurboShieldedError> {
        let max_val = (1u128 << TURBO_RANGE_BITS) - 1;
        if amount > max_val {
            return Err(TurboShieldedError::InvalidParameters(
                "mint amount exceeds 2^16 - 1",
            ));
        }
        if slot >= TURBO_BUCKET_SIZE {
            return Err(TurboShieldedError::InvalidSlot { slot });
        }
        let bucket = self
            .buckets
            .get_mut(bucket_id)
            .ok_or(TurboShieldedError::InvalidBucket { bucket_id })?;
        let existing = TurboLagrange2Of4::reconstruct_and_verify(&bucket.balances[slot])?;
        if existing.checked_add(amount).is_none_or(|sum| sum > max_val) {
            return Err(TurboShieldedError::InvalidParameters(
                "existing balance + mint amount exceeds 2^52 - 1",
            ));
        }
        let root = Self::uf_find(&mut self.bucket_parent, bucket_id);
        if self.bucket_minted[root]
            .checked_add(amount)
            .is_none_or(|sum| sum > max_val)
        {
            return Err(TurboShieldedError::InvalidParameters(
                "bucket component supply would exceed safe 2^52 - 1 cap",
            ));
        }
        let mut delta = TurboLagrange2Of4::split_secret(amount)?;
        self.buckets[bucket_id].balances[slot] =
            share4_add(&self.buckets[bucket_id].balances[slot], &delta);
        self.bucket_minted[root] += amount;
        zeroize_share4(&mut delta);
        Ok(())
    }

    fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    }

    fn uf_check_and_union(
        parent: &mut [usize],
        comp_supply: &mut [u128],
        a: usize,
        b: usize,
        max_val: u128,
    ) -> Result<(), TurboShieldedError> {
        let ra = Self::uf_find(parent, a);
        let rb = Self::uf_find(parent, b);
        if ra == rb {
            return Ok(());
        }
        let combined = comp_supply[ra]
            .checked_add(comp_supply[rb])
            .ok_or(TurboShieldedError::InvalidParameters(
                "cross-bucket supply bound overflow",
            ))?;
        if combined > max_val {
            return Err(TurboShieldedError::InvalidParameters(
                "cross-bucket transfer could exceed safe 2^16 - 1 recipient bucket cap",
            ));
        }
        parent[rb] = ra;
        comp_supply[ra] = combined;
        Ok(())
    }

    /// Read-only view of the `(3, 4)` Shamir balance shares for `(bucket_id, slot)`.
    pub fn balance_shares(
        &self,
        bucket_id: usize,
        slot: usize,
    ) -> Result<&Share4, TurboShieldedError> {
        if slot >= TURBO_BUCKET_SIZE {
            return Err(TurboShieldedError::InvalidSlot { slot });
        }
        let bucket = self
            .buckets
            .get(bucket_id)
            .ok_or(TurboShieldedError::InvalidBucket { bucket_id })?;
        Ok(&bucket.balances[slot])
    }

    /// Reconstruct and degree-1-verify the balance of `(bucket_id, slot)` (for auditing/tests).
    pub fn reconstruct_balance(
        &self,
        bucket_id: usize,
        slot: usize,
    ) -> Result<u128, TurboShieldedError> {
        let shares = self.balance_shares(bucket_id, slot)?;
        TurboLagrange2Of4::reconstruct_and_verify(shares)
    }

    /// Execute a single confidential transfer atomically (rolls back automatically on any error).
    ///
    /// Enforces mandatory sender ownership authentication and persistent replay nullifiers (`HIGH-10`).
    pub fn execute_single_transfer(
        &mut self,
        req: &TurboTransferRequest,
        bank: &mut TurboBeaverBank,
    ) -> Result<(), TurboShieldedError> {
        let nullifier = self.verify_turbo_request_auth(req)?;

        let (squares, stars, triples) = bank.reserve_for_txs(1)?;
        let gamma = random_nonzero_challenge();
        let mut staged = self.buckets[req.bucket_id].balances;

        let res = execute_transfer_in_bucket(
            &mut staged,
            req,
            squares,
            &mut stars[0],
            triples,
            gamma,
        );
        match res {
            Ok(()) => {
                self.buckets[req.bucket_id].balances = staged;
                self.spent_nullifiers.insert(nullifier);
                zeroize_share4_slice(&mut staged);
                Ok(())
            }
            Err(e) => {
                zeroize_share4_slice(&mut staged);
                Err(e)
            }
        }
    }

    /// Execute a single **Symmetric Blinded** confidential transfer hiding BOTH the sender slot
    /// inside `req.sender_bucket` AND the recipient slot inside `req.recipient_bucket`, with full
    /// atomic rollback on any failure, mandatory sender auth, and replay nullifier protection.
    pub fn execute_symmetric_blinded_transfer(
        &mut self,
        req: &SymmetricShieldedTxRequest,
        bank: &mut TurboBeaverBank,
    ) -> Result<(), TurboShieldedError> {
        let num_buckets = self.buckets.len();
        if req.sender_bucket >= num_buckets {
            return Err(TurboShieldedError::InvalidBucket {
                bucket_id: req.sender_bucket,
            });
        }
        if req.recipient_bucket >= num_buckets {
            return Err(TurboShieldedError::InvalidBucket {
                bucket_id: req.recipient_bucket,
            });
        }
        let nullifier = self.verify_symmetric_request_auth(req)?;

        // L-10 / H-08: Validate cross-bucket component supply cap BEFORE reserving Beaver material!
        let mut staged_parent = self.bucket_parent.clone();
        let mut staged_minted = self.bucket_minted.clone();
        if req.sender_bucket != req.recipient_bucket {
            let max_val = (1u128 << TURBO_RANGE_BITS) - 1;
            Self::uf_check_and_union(
                &mut staged_parent,
                &mut staged_minted,
                req.sender_bucket,
                req.recipient_bucket,
                max_val,
            )?;
        }

        let (squares, stars32, triples) = bank.reserve_for_symmetric_txs(1)?;
        let gamma = random_nonzero_challenge();

        if req.sender_bucket == req.recipient_bucket {
            let mut staged = self.buckets[req.sender_bucket].balances;
            let res = execute_symmetric_blinded_transfer_in_buckets(
                &mut staged,
                None,
                req,
                squares,
                &mut stars32[0],
                triples,
                gamma,
            );
            match res {
                Ok(()) => {
                    self.buckets[req.sender_bucket].balances = staged;
                    self.spent_nullifiers.insert(nullifier);
                    zeroize_share4_slice(&mut staged);
                    Ok(())
                }
                Err(e) => {
                    zeroize_share4_slice(&mut staged);
                    Err(e)
                }
            }
        } else {
            let mut staged_src = self.buckets[req.sender_bucket].balances;
            let mut staged_dst = self.buckets[req.recipient_bucket].balances;
            let res = execute_symmetric_blinded_transfer_in_buckets(
                &mut staged_src,
                Some(&mut staged_dst),
                req,
                squares,
                &mut stars32[0],
                triples,
                gamma,
            );
            match res {
                Ok(()) => {
                    self.buckets[req.sender_bucket].balances = staged_src;
                    self.buckets[req.recipient_bucket].balances = staged_dst;
                    self.bucket_parent = staged_parent;
                    self.bucket_minted = staged_minted;
                    self.spent_nullifiers.insert(nullifier);
                    zeroize_share4_slice(&mut staged_src);
                    zeroize_share4_slice(&mut staged_dst);
                    Ok(())
                }
                Err(e) => {
                    zeroize_share4_slice(&mut staged_src);
                    zeroize_share4_slice(&mut staged_dst);
                    Err(e)
                }
            }
        }
    }

    /// Execute a batch of symmetric blinded transfers with full cluster-wide atomic rollback.
    ///
    /// Automatically parallelizes across disjoint multi-bucket shards via `std::thread::scope`
    /// whenever all requests stay within disjoint shards (including both intra-bucket and
    /// paired cross-bucket transfers `(2k, 2k+1)`), and falls back to exact sequential ordering
    /// if a request spans shard boundaries.
    pub fn execute_symmetric_parallel_batch(
        &mut self,
        requests: &[SymmetricShieldedTxRequest],
        bank: &mut TurboBeaverBank,
    ) -> Result<usize, TurboShieldedError> {
        if requests.is_empty() {
            return Ok(0);
        }
        let num_buckets = self.buckets.len();
        self.bucket_counts.fill(0);
        // H-08 & L-10: Enforce cross-bucket component `bucket_minted` upper-bound caps across ALL
        // requests via Union-Find BEFORE reserving single-use Beaver material!
        let max_val = (1u128 << TURBO_RANGE_BITS) - 1;
        let mut staged_parent = self.bucket_parent.clone();
        let mut staged_minted = self.bucket_minted.clone();
        let mut batch_nullifiers = HashSet::with_capacity(requests.len());
        for req in requests {
            if req.sender_bucket >= num_buckets {
                return Err(TurboShieldedError::InvalidBucket {
                    bucket_id: req.sender_bucket,
                });
            }
            if req.recipient_bucket >= num_buckets {
                return Err(TurboShieldedError::InvalidBucket {
                    bucket_id: req.recipient_bucket,
                });
            }
            let nullifier = self.verify_symmetric_request_auth(req)?;
            if !batch_nullifiers.insert(nullifier) {
                return Err(TurboShieldedError::ReplayNullifierDetected);
            }
            if req.sender_bucket != req.recipient_bucket {
                Self::uf_check_and_union(
                    &mut staged_parent,
                    &mut staged_minted,
                    req.sender_bucket,
                    req.recipient_bucket,
                    max_val,
                )?;
            }
            self.bucket_counts[req.sender_bucket] += 1;
            self.bucket_counts[req.recipient_bucket] += 1;
        }

        // Reserve all offline Beaver material upfront.
        let (squares, stars32, triples) = bank.reserve_for_symmetric_txs(requests.len())?;
        let gamma = random_nonzero_challenge();

        // Copy all touched buckets into `self.staged`.
        for b in 0..num_buckets {
            if self.bucket_counts[b] > 0 {
                self.staged[b].balances = self.buckets[b].balances;
            }
        }

        // Partition buckets into even-aligned shards (so paired cross-bucket `(2k, 2k+1)` txs stay
        // shard-local) when we have multiple workers and >= 2 buckets per shard.
        let num_shards = if num_buckets >= 2 {
            let max_pair_shards = num_buckets / 2;
            self.num_workers.min(max_pair_shards).max(1)
        } else {
            1
        };
        let mut shard_bounds = Vec::with_capacity(num_shards + 1);
        shard_bounds.push(0usize);
        if num_shards == 1 {
            shard_bounds.push(num_buckets);
        } else {
            let total_pairs = num_buckets / 2;
            let base_pairs = total_pairs / num_shards;
            let rem_pairs = total_pairs % num_shards;
            let mut cursor = 0usize;
            for s in 0..num_shards {
                let pairs = base_pairs + usize::from(s < rem_pairs);
                cursor += pairs * 2;
                if s + 1 == num_shards {
                    cursor = num_buckets;
                }
                shard_bounds.push(cursor);
            }
        }

        let shard_of = |b: usize| -> usize {
            for s in 0..num_shards {
                if b >= shard_bounds[s] && b < shard_bounds[s + 1] {
                    return s;
                }
            }
            num_shards - 1
        };

        let mut shard_reqs: Vec<Vec<usize>> = vec![Vec::new(); num_shards];
        let mut all_shard_local = num_shards > 1;
        if all_shard_local {
            for (idx, req) in requests.iter().enumerate() {
                let s_src = shard_of(req.sender_bucket);
                let s_dst = shard_of(req.recipient_bucket);
                if s_src != s_dst {
                    all_shard_local = false;
                    break;
                }
                shard_reqs[s_src].push(idx);
            }
        }

        let first_err: Option<TurboShieldedError> = if all_shard_local {
            // Split `self.staged`, `squares`, `stars32`, and `triples` into strictly disjoint
            // mutable slices per shard (100% safe Rust, zero lock contention).
            let mut staged_rest: &mut [TurboAnonymityBucket] = &mut self.staged[..];
            let mut sq_rest: &mut [BeaverSquare] = squares;
            let mut st_rest: &mut [BeaverStar32] = stars32;
            let mut tr_rest: &mut [BeaverTriple4] = triples;

            let mut shard_slices = Vec::with_capacity(num_shards);
            for s in 0..num_shards {
                let b_len = shard_bounds[s + 1] - shard_bounds[s];
                let tx_n = shard_reqs[s].len();
                let (b_slice, b_next) = staged_rest.split_at_mut(b_len);
                let (sq_slice, sq_next) = sq_rest.split_at_mut(tx_n * SQUARES_PER_SYMMETRIC_TX);
                let (st_slice, st_next) = st_rest.split_at_mut(tx_n * STARS32_PER_SYMMETRIC_TX);
                let (tr_slice, tr_next) = tr_rest.split_at_mut(tx_n * TRIPLES_PER_SYMMETRIC_TX);
                staged_rest = b_next;
                sq_rest = sq_next;
                st_rest = st_next;
                tr_rest = tr_next;
                shard_slices.push((
                    shard_bounds[s],
                    &shard_reqs[s],
                    b_slice,
                    sq_slice,
                    st_slice,
                    tr_slice,
                ));
            }

            std::thread::scope(|scope| {
                let mut handles = Vec::with_capacity(num_shards);
                for (b_base, req_idxs, b_slice, sq_slice, st_slice, tr_slice) in shard_slices {
                    handles.push(scope.spawn(move || -> Option<TurboShieldedError> {
                        for (local_i, &req_idx) in req_idxs.iter().enumerate() {
                            let req = &requests[req_idx];
                            let sq = &mut sq_slice[local_i * SQUARES_PER_SYMMETRIC_TX
                                ..(local_i + 1) * SQUARES_PER_SYMMETRIC_TX];
                            let st = &mut st_slice[local_i];
                            let tr = &mut tr_slice[local_i * TRIPLES_PER_SYMMETRIC_TX
                                ..(local_i + 1) * TRIPLES_PER_SYMMETRIC_TX];
                            let src_local = req.sender_bucket - b_base;
                            let dst_local = req.recipient_bucket - b_base;
                            let res = if src_local == dst_local {
                                execute_symmetric_blinded_transfer_in_buckets(
                                    &mut b_slice[src_local].balances,
                                    None,
                                    req,
                                    sq,
                                    st,
                                    tr,
                                    gamma,
                                )
                            } else if src_local < dst_local {
                                let (left, right) = b_slice.split_at_mut(dst_local);
                                execute_symmetric_blinded_transfer_in_buckets(
                                    &mut left[src_local].balances,
                                    Some(&mut right[0].balances),
                                    req,
                                    sq,
                                    st,
                                    tr,
                                    gamma,
                                )
                            } else {
                                let (left, right) = b_slice.split_at_mut(src_local);
                                execute_symmetric_blinded_transfer_in_buckets(
                                    &mut right[0].balances,
                                    Some(&mut left[dst_local].balances),
                                    req,
                                    sq,
                                    st,
                                    tr,
                                    gamma,
                                )
                            };
                            if let Err(e) = res {
                                for rem_sq in
                                    &mut sq_slice[(local_i + 1) * SQUARES_PER_SYMMETRIC_TX..]
                                {
                                    rem_sq.wipe_in_place_nofence();
                                }
                                for rem_st in &mut st_slice[(local_i + 1)..] {
                                    rem_st.wipe_in_place_nofence();
                                }
                                for rem_tr in
                                    &mut tr_slice[(local_i + 1) * TRIPLES_PER_SYMMETRIC_TX..]
                                {
                                    rem_tr.wipe_in_place_nofence();
                                }
                                compiler_fence(Ordering::SeqCst);
                                return Some(e);
                            }
                        }
                        None
                    }));
                }
                let mut err = None;
                for h in handles {
                    if let Some(e) = h.join().expect("symmetric shielded worker panicked")
                        && err.is_none()
                    {
                        err = Some(e);
                    }
                }
                err
            })
        } else {
            let mut err = None;
            for (i, req) in requests.iter().enumerate() {
                let sq = &mut squares
                    [i * SQUARES_PER_SYMMETRIC_TX..(i + 1) * SQUARES_PER_SYMMETRIC_TX];
                let st = &mut stars32[i];
                let tr = &mut triples
                    [i * TRIPLES_PER_SYMMETRIC_TX..(i + 1) * TRIPLES_PER_SYMMETRIC_TX];
                let res = if req.sender_bucket == req.recipient_bucket {
                    execute_symmetric_blinded_transfer_in_buckets(
                        &mut self.staged[req.sender_bucket].balances,
                        None,
                        req,
                        sq,
                        st,
                        tr,
                        gamma,
                    )
                } else if req.sender_bucket < req.recipient_bucket {
                    let (left, right) = self.staged.split_at_mut(req.recipient_bucket);
                    execute_symmetric_blinded_transfer_in_buckets(
                        &mut left[req.sender_bucket].balances,
                        Some(&mut right[0].balances),
                        req,
                        sq,
                        st,
                        tr,
                        gamma,
                    )
                } else {
                    let (left, right) = self.staged.split_at_mut(req.sender_bucket);
                    execute_symmetric_blinded_transfer_in_buckets(
                        &mut right[0].balances,
                        Some(&mut left[req.recipient_bucket].balances),
                        req,
                        sq,
                        st,
                        tr,
                        gamma,
                    )
                };
                if let Err(e) = res {
                    for rem_sq in &mut squares[(i + 1) * SQUARES_PER_SYMMETRIC_TX..] {
                        rem_sq.wipe_in_place_nofence();
                    }
                    for rem_st in &mut stars32[(i + 1)..] {
                        rem_st.wipe_in_place_nofence();
                    }
                    for rem_tr in &mut triples[(i + 1) * TRIPLES_PER_SYMMETRIC_TX..] {
                        rem_tr.wipe_in_place_nofence();
                    }
                    compiler_fence(Ordering::SeqCst);
                    err = Some(e);
                    break;
                }
            }
            err
        };

        if let Some(e) = first_err {
            for b in 0..num_buckets {
                if self.bucket_counts[b] > 0 {
                    zeroize_share4_slice(&mut self.staged[b].balances);
                }
            }
            return Err(e);
        }

        for b in 0..num_buckets {
            if self.bucket_counts[b] > 0 {
                self.buckets[b].balances = self.staged[b].balances;
                zeroize_share4_slice(&mut self.staged[b].balances);
            }
        }
        // H-08 & HIGH-10: Atomically commit updated cross-bucket component caps and spent nullifiers.
        self.bucket_parent = staged_parent;
        self.bucket_minted = staged_minted;
        self.spent_nullifiers.extend(batch_nullifiers);
        Ok(requests.len())
    }

    /// Execute a batch of confidential transfers across disjoint anonymity buckets on the
    /// persistent multi-core worker pool with zero lock contention and zero per-batch thread spawn.
    ///
    /// Atomicity guarantee: if ANY transfer in ANY bucket fails sender auth, replay nullifier
    /// check, Schwartz-Zippel RLC check, or degree-1 share verification, **zero** balances across
    /// the entire cluster are modified and the first error is returned.
    pub fn execute_parallel_batch(
        &mut self,
        requests: &[TurboTransferRequest],
        bank: &mut TurboBeaverBank,
    ) -> Result<usize, TurboShieldedError> {
        if requests.is_empty() {
            return Ok(0);
        }

        let num_buckets = self.buckets.len();

        // 1. Validate bucket/slot bounds, sender auth + replay nullifiers (HIGH-10), and count per bucket.
        self.bucket_counts.fill(0);
        let mut batch_nullifiers = HashSet::with_capacity(requests.len());
        for req in requests {
            let nullifier = self.verify_turbo_request_auth(req)?;
            if !batch_nullifiers.insert(nullifier) {
                return Err(TurboShieldedError::ReplayNullifierDetected);
            }
            self.bucket_counts[req.bucket_id] += 1;
        }

        // 2. Prefix sum offsets & O(N) counting sort into reusable `sorted_indices`.
        let mut acc = 0usize;
        for b in 0..num_buckets {
            self.bucket_offsets[b] = acc;
            self.bucket_write_pos[b] = acc;
            acc += self.bucket_counts[b];
        }
        self.bucket_offsets[num_buckets] = acc;

        if self.sorted_indices.len() < requests.len() {
            self.sorted_indices.resize(requests.len(), 0);
        }
        for (i, req) in requests.iter().enumerate() {
            let pos = self.bucket_write_pos[req.bucket_id];
            self.sorted_indices[pos] = i;
            self.bucket_write_pos[req.bucket_id] = pos + 1;
        }

        // 3. Reserve all Beaver squares, stars & blinding triples upfront (advances single-use cursors atomically).
        let (squares, stars, triples) = bank.reserve_for_txs(requests.len())?;

        // 4. Sample a fresh OS-random non-zero Schwartz–Zippel challenge AFTER the batch is fixed.
        let gamma = random_nonzero_challenge();

        // 5. Partition disjoint bucket ranges evenly across persistent workers.
        let num_workers = self.num_workers;
        let bg_workers = self.workers.len();
        let base_buckets = num_buckets / num_workers;
        let rem_buckets = num_buckets % num_workers;

        let buckets_ptr = self.buckets.as_ptr();
        let staged_ptr = self.staged.as_mut_ptr();
        let bucket_offsets_ptr = self.bucket_offsets.as_ptr();
        let sorted_indices_ptr = self.sorted_indices.as_ptr();
        let requests_ptr = requests.as_ptr();
        let squares_base = squares.as_mut_ptr();
        let stars_base = stars.as_mut_ptr();
        let triples_base = triples.as_mut_ptr();

        let mut b_cursor = 0usize;
        let mut main_job = WorkerJob::empty();

        if self.shared.worker_panicked.load(Ordering::Acquire) {
            return Err(TurboShieldedError::InvalidParameters(
                "turbo shielded worker pool is poisoned after prior panic",
            ));
        }

        // CRIT-06: Install RAII unwind guard BEFORE publishing raw pointers or releasing workers so
        // even a coordinator panic waits for all background workers and clears slots before unwind!
        let mut dispatch_guard = TurboBatchDispatchGuard {
            shared: &self.shared,
            bg_workers,
            dispatched: false,
            armed: true,
        };

        for w in 0..num_workers {
            let b_len = base_buckets + usize::from(w < rem_buckets);
            let b_start = b_cursor;
            let b_end = b_start + b_len;
            b_cursor = b_end;

            let tx_offset = self.bucket_offsets[b_start];
            let job = WorkerJob {
                bucket_start: b_start,
                bucket_end: b_end,
                buckets_ptr,
                staged_ptr,
                bucket_offsets_ptr,
                sorted_indices_ptr,
                requests_ptr,
                // SAFETY: Disjoint worker ranges map to disjoint `tx_offset` slices within
                // `squares`, `stars`, and `triples`.
                squares_ptr: unsafe { squares_base.add(tx_offset * SQUARES_PER_TURBO_TX) },
                stars_ptr: unsafe { stars_base.add(tx_offset * STARS_PER_TURBO_TX) },
                triples_ptr: unsafe { triples_base.add(tx_offset * TRIPLES_PER_TURBO_TX) },
                gamma,
            };

            if w == 0 {
                main_job = job;
            } else {
                // SAFETY: Background workers are idle waiting for the next `epoch`.
                unsafe {
                    *self.shared.slots[w - 1].job.get() = job;
                }
            }
        }

        // 6. Dispatch epoch to persistent background workers (zero thread spawn!).
        if bg_workers > 0 {
            self.shared.done_count.store(0, Ordering::Relaxed);
            dispatch_guard.dispatched = true;
            self.shared.epoch.fetch_add(1, Ordering::SeqCst);
            if self.shared.sleeping.load(Ordering::SeqCst) > 0 {
                let _guard = self
                    .shared
                    .wake_mu
                    .lock()
                    .unwrap_or_else(|e| e.into_inner());
                self.shared.wake_cv.notify_all();
            }
        }

        // 7. Execute shard 0 directly on the coordinator thread inside `catch_unwind` in parallel
        // with background workers (CRIT-06: zero UAF on coordinator panic!).
        let mut first_err = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            // SAFETY: Disjoint shard `[0..b_end_0)` and valid slices for the entire epoch.
            unsafe { run_worker_job(main_job) }
        })) {
            Ok(res) => res,
            Err(_) => {
                self.shared.worker_panicked.store(true, Ordering::Release);
                Some(TurboShieldedError::InvalidParameters(
                    "turbo shielded coordinator panicked during batch execution",
                ))
            }
        };

        // 8. Wait for all background workers to complete this epoch and clear raw-pointer slots.
        if bg_workers > 0 {
            while self.shared.done_count.load(Ordering::Acquire) < bg_workers {
                std::hint::spin_loop();
            }
            for w in 0..bg_workers {
                // SAFETY: All workers have published their results with Release before incrementing
                // `done_count`, and we synchronized via Acquire above.
                unsafe {
                    *self.shared.slots[w].job.get() = WorkerJob::empty();
                    let res = (*self.shared.slots[w].result.get()).take();
                    if first_err.is_none() {
                        first_err = res;
                    }
                }
            }
        }
        dispatch_guard.armed = false;
        drop(dispatch_guard);

        if self.shared.worker_panicked.load(Ordering::Acquire) && first_err.is_none() {
            first_err = Some(TurboShieldedError::InvalidParameters(
                "turbo shielded worker panicked during batch execution",
            ));
        }

        // 9. Atomic commit or rollback across all touched buckets.
        if let Some(err) = first_err {
            for b in 0..num_buckets {
                if self.bucket_counts[b] > 0 {
                    zeroize_share4_slice(&mut self.staged[b].balances);
                }
            }
            return Err(err);
        }

        for b in 0..num_buckets {
            if self.bucket_counts[b] > 0 {
                self.buckets[b].balances = self.staged[b].balances;
                zeroize_share4_slice(&mut self.staged[b].balances);
            }
        }
        self.spent_nullifiers.extend(batch_nullifiers);

        Ok(requests.len())
    }
}

impl Drop for TurboShieldedCluster {
    fn drop(&mut self) {
        self.shared.shutdown.store(true, Ordering::SeqCst);
        {
            let _guard = self
                .shared
                .wake_mu
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            self.shared.wake_cv.notify_all();
        }
        for handle in self.workers.drain(..) {
            let _ = handle.join();
        }
        for b_keys in &mut self.slot_auth_keys {
            for k in b_keys.iter_mut() {
                zeroize_slice(k);
            }
        }
        for k_opt in &mut self.bucket_auth_keys {
            if let Some(k) = k_opt.as_mut() {
                zeroize_slice(k);
            }
        }
    }
}

// ============================================================================
// 5. Live Throughput Benchmark (`TurboShieldedBench` & `run_turbo_shielded_bench`)
// ============================================================================

/// Real measured throughput telemetry produced by [`run_turbo_shielded_bench`].
#[derive(Debug, Clone)]
pub struct TurboShieldedBench {
    /// Measured Shielded `(3, 4)` IT-MPC throughput (confidential transfers per second).
    pub shielded_tps: f64,
    /// Total full 16-bit + 16-slot confidential transfers executed in the timed window.
    pub total_txs: usize,
    /// Wall-clock duration in seconds.
    pub elapsed_secs: f64,
    /// Number of persistent parallel workers / hardware threads used.
    pub cores_used: usize,
    /// Exact `(3, 4)` openings per confidential transfer (`68`, down from `178`).
    pub openings_per_tx: usize,
    /// Number of disjoint 16-account anonymity buckets used.
    pub buckets_used: usize,
}

impl fmt::Display for TurboShieldedBench {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "=== Vernam (VRNM) Turbo Shielded IT-MPC Benchmark ({} cores, {} buckets) ===",
            self.cores_used, self.buckets_used
        )?;
        writeln!(
            f,
            "  Shielded IT-MPC TPS : {:>12.0} tx/s ({} txs in {:.4}s)",
            self.shielded_tps, self.total_txs, self.elapsed_secs
        )?;
        write!(
            f,
            "  Openings / Transfer : {:>12} (vs {} baseline, {:.2}x reduction)",
            self.openings_per_tx,
            BASELINE_OPENINGS_PER_TX,
            (BASELINE_OPENINGS_PER_TX as f64) / (self.openings_per_tx as f64)
        )
    }
}

/// Run the live multi-core Shielded IT-MPC benchmark: `16,384` full 16-bit + 16-slot
/// confidential transfers across `64` disjoint anonymity buckets on persistent worker threads
/// (Beaver squares + blinded Schwartz–Zippel RLC + Shared-Factor Beaver Stars = `68` openings/tx).
pub fn run_turbo_shielded_bench() -> TurboShieldedBench {
    let num_buckets = 64usize;
    let txs_per_bucket = 256usize;
    let total_txs = num_buckets * txs_per_bucket; // 16,384 transfers

    let mut cluster =
        TurboShieldedCluster::new(num_buckets).expect("turbo shielded cluster init must succeed");
    let cores_used = cluster.num_workers();
    let domain_id = cluster.domain_id();
    let mut slot_keys = vec![[[0u8; 32]; TURBO_BUCKET_SIZE]; num_buckets];
    let mut nonces = vec![[1u64; TURBO_BUCKET_SIZE]; num_buckets];

    // 2_000 * 16 slots * 2 paired buckets = 64_000 <= 65_535 (H-08 safe cap).
    let initial_bal = 2_000u128;
    for b in 0..num_buckets {
        for slot in 0..TURBO_BUCKET_SIZE {
            let mut key = [0u8; 32];
            key[0] = (b & 0xFF) as u8;
            key[1] = slot as u8;
            key[2] = 0xA5;
            slot_keys[b][slot] = key;
            cluster
                .register_slot_auth_key(b, slot, key)
                .expect("register slot key");
            cluster
                .mint_balance(b, slot, initial_bal)
                .expect("mint must succeed");
        }
    }

    // Warm up persistent workers with 1 small batch (outside timed window) so threads are hot.
    let mut warmup_bank = TurboBeaverBank::new_for_txs(num_buckets);
    let mut tracked_bal = vec![[initial_bal; TURBO_BUCKET_SIZE]; num_buckets];
    let mut warmup_reqs = Vec::with_capacity(num_buckets);
    for b in 0..num_buckets {
        let mut req =
            TurboTransferRequest::new(b, 0, tracked_bal[b][0], 1, tracked_bal[b][1], 1)
                .expect("warmup req");
        req.authenticate(&domain_id, nonces[b][0], &slot_keys[b][0]);
        nonces[b][0] += 1;
        tracked_bal[b][0] -= 1;
        tracked_bal[b][1] += 1;
        warmup_reqs.push(req);
    }
    cluster
        .execute_parallel_batch(&warmup_reqs, &mut warmup_bank)
        .expect("warmup batch must succeed");

    // Offline correlated-randomness bank & client request generation.
    let mut bank = TurboBeaverBank::new_for_txs(total_txs);
    let mut requests = Vec::with_capacity(total_txs);
    for b in 0..num_buckets {
        for i in 0..txs_per_bucket {
            let sender = i % TURBO_BUCKET_SIZE;
            let recipient = (sender + 1) % TURBO_BUCKET_SIZE;
            let amount = 5u128;
            let mut req = TurboTransferRequest::new(
                b,
                sender,
                tracked_bal[b][sender],
                recipient,
                tracked_bal[b][recipient],
                amount,
            )
            .expect("valid request");
            req.authenticate(&domain_id, nonces[b][sender], &slot_keys[b][sender]);
            nonces[b][sender] += 1;
            tracked_bal[b][sender] -= amount;
            tracked_bal[b][recipient] += amount;
            requests.push(req);
        }
    }

    let start = Instant::now();
    let committed = cluster
        .execute_parallel_batch(&requests, &mut bank)
        .expect("turbo shielded batch must succeed");
    let elapsed_secs = start.elapsed().as_secs_f64().max(1e-9);
    let shielded_tps = (committed as f64) / elapsed_secs;

    TurboShieldedBench {
        shielded_tps,
        total_txs: committed,
        elapsed_secs,
        cores_used,
        openings_per_tx: OPENINGS_PER_TURBO_TX,
        buckets_used: num_buckets,
    }
}

/// Real measured throughput telemetry produced by [`run_symmetric_shielded_bench`].
#[derive(Debug, Clone)]
pub struct SymmetricShieldedBench {
    /// Measured Symmetric Blinded `(3, 4)` IT-MPC throughput (transfers per second).
    pub symmetric_tps: f64,
    /// Total full symmetric blinded transfers executed in the timed window.
    pub total_txs: usize,
    /// Wall-clock duration in seconds.
    pub elapsed_secs: f64,
    /// Number of parallel workers / hardware threads used.
    pub cores_used: usize,
    /// Exact `(3, 4)` openings per symmetric blinded transfer (`132`).
    pub openings_per_tx: usize,
    /// Exact Schwartz–Zippel RLC checks per transfer (`67`).
    pub rlc_checks_per_tx: usize,
    /// Number of anonymity buckets used.
    pub buckets_used: usize,
}

impl fmt::Display for SymmetricShieldedBench {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "=== Vernam (VRNM) Symmetric Blinded IT-MPC Benchmark ({} cores, {} buckets) ===",
            self.cores_used, self.buckets_used
        )?;
        writeln!(
            f,
            "  Symmetric Blinded TPS : {:>10.0} tx/s ({} txs in {:.4}s)",
            self.symmetric_tps, self.total_txs, self.elapsed_secs
        )?;
        write!(
            f,
            "  Openings / Checks     : {:>10} openings, {} RLC checks (2 RTTs)",
            self.openings_per_tx, self.rlc_checks_per_tx
        )
    }
}

/// Run the live multi-core Symmetric Blinded Sender + Recipient IT-MPC benchmark: `4,096`
/// cross-bucket symmetric blinded transfers across `64` buckets (`32` disjoint pairs `(2k, 2k+1)`),
/// hiding BOTH sender and recipient slots (`132` openings, `67`-check blinded RLC, `2` RTTs).
pub fn run_symmetric_shielded_bench() -> SymmetricShieldedBench {
    let num_buckets = 64usize;
    let txs_per_pair = 128usize;
    let total_txs = (num_buckets / 2) * txs_per_pair; // 4,096 cross-bucket symmetric blinded txs

    let mut cluster =
        TurboShieldedCluster::new(num_buckets).expect("cluster init must succeed");
    let cores_used = cluster.num_workers();
    let domain_id = cluster.domain_id();
    let mut bucket_keys = vec![[0u8; 32]; num_buckets];
    let mut bucket_nonces = vec![1u64; num_buckets];

    // 2_000 * 16 slots * 2 paired buckets = 64_000 <= 65_535 (H-08 safe cap).
    let initial_bal = 2_000u128;
    for b in 0..num_buckets {
        bucket_keys[b][0] = (b & 0xFF) as u8;
        bucket_keys[b][1] = 0x5A;
        cluster
            .register_bucket_auth_key(b, bucket_keys[b])
            .expect("register bucket key");
        for slot in 0..TURBO_BUCKET_SIZE {
            cluster
                .mint_balance(b, slot, initial_bal)
                .expect("mint must succeed");
        }
    }

    let mut tracked_bal = vec![[initial_bal; TURBO_BUCKET_SIZE]; num_buckets];
    let mut bank = TurboBeaverBank::new_for_symmetric_txs(total_txs);
    let mut requests = Vec::with_capacity(total_txs);

    for pair in 0..(num_buckets / 2) {
        let b_a = pair * 2;
        let b_b = pair * 2 + 1;
        for i in 0..txs_per_pair {
            let (src_b, dst_b) = if i % 2 == 0 { (b_a, b_b) } else { (b_b, b_a) };
            let sender = (i / 2) % TURBO_BUCKET_SIZE;
            let recipient = (sender + 3) % TURBO_BUCKET_SIZE;
            let amount = 5u128;
            let mut req = SymmetricShieldedTxRequest::new(
                src_b,
                dst_b,
                sender,
                tracked_bal[src_b][sender],
                recipient,
                tracked_bal[dst_b][recipient],
                amount,
            )
            .expect("valid symmetric blinded request");
            req.authenticate(&domain_id, bucket_nonces[src_b], &bucket_keys[src_b]);
            bucket_nonces[src_b] += 1;
            tracked_bal[src_b][sender] -= amount;
            tracked_bal[dst_b][recipient] += amount;
            requests.push(req);
        }
    }

    let start = Instant::now();
    let committed = cluster
        .execute_symmetric_parallel_batch(&requests, &mut bank)
        .expect("symmetric shielded parallel batch must succeed");
    let elapsed_secs = start.elapsed().as_secs_f64().max(1e-9);
    let symmetric_tps = (committed as f64) / elapsed_secs;

    SymmetricShieldedBench {
        symmetric_tps,
        total_txs: committed,
        elapsed_secs,
        cores_used,
        openings_per_tx: OPENINGS_PER_SYMMETRIC_TX,
        rlc_checks_per_tx: CHECKS_PER_SYMMETRIC_TX,
        buckets_used: num_buckets,
    }
}

// ============================================================================
// 6. Comprehensive Unit & Security Verification Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_branchless_mersenne_arithmetic_matches_field_exactly() {
        let edges = [
            0u128,
            1,
            2,
            3,
            (1u128 << 63) - 1,
            1u128 << 63,
            (1u128 << 64) - 1,
            1u128 << 64,
            PRIME_P - 2,
            PRIME_P - 1,
            PRIME_P,
        ];
        for &a in &edges {
            for &b in &edges {
                let u = mul_unreduced(a, b);
                assert!(u <= PRIME_P, "mul_unreduced exceeded PRIME_P for ({a}, {b})");
                assert_eq!(canon_le_p(u), mul_mod(a, b));

                let s = add_unreduced(a, b);
                assert!(s <= PRIME_P, "add_unreduced exceeded PRIME_P for ({a}, {b})");
                assert_eq!(
                    canon_le_p(s),
                    add_mod(if a == PRIME_P { 0 } else { a }, if b == PRIME_P { 0 } else { b })
                );
            }
        }

        let mut rands = [0u128; 2000];
        fill_random_field_elems(&mut rands);
        for pair in rands.chunks_exact(2) {
            let (a, b) = (pair[0], pair[1]);
            assert_eq!(mul_mod_fast(a, b), mul_mod(a, b));
            assert_eq!(canon_le_p(add_unreduced(a, b)), add_mod(a, b));
        }
    }

    fn test_slot_key(bucket: usize, slot: usize) -> [u8; 32] {
        let mut k = [0x42u8; 32];
        k[0] = (bucket & 0xFF) as u8;
        k[1] = slot as u8;
        k
    }

    fn test_bucket_key(bucket: usize) -> [u8; 32] {
        let mut k = [0x77u8; 32];
        k[0] = (bucket & 0xFF) as u8;
        k
    }

    fn register_all_test_keys(cluster: &mut TurboShieldedCluster) {
        for b in 0..cluster.num_buckets() {
            cluster.register_bucket_auth_key(b, test_bucket_key(b)).unwrap();
            for s in 0..TURBO_BUCKET_SIZE {
                cluster.register_slot_auth_key(b, s, test_slot_key(b, s)).unwrap();
            }
        }
    }

    #[test]
    fn test_beaver_square_and_triple_algebraic_identities() {
        let mut bank = TurboBeaverBank::new(16, 0, 8);
        assert_eq!(bank.available_squares(), 16);
        assert_eq!(bank.available_triples(), 8);

        for x_val in [0u128, 1, 2, 42, 65_535, PRIME_P - 1] {
            let x = TurboLagrange2Of4::split_secret(x_val).unwrap();
            let sq = bank.pop_square().unwrap();
            let x_sq = mpc_square_3_of_4(&x, sq).unwrap();
            assert_eq!(
                TurboLagrange2Of4::reconstruct_and_verify(&x_sq).unwrap(),
                mul_mod(x_val, x_val)
            );
        }

        let x = TurboLagrange2Of4::split_secret(12_345).unwrap();
        let y = TurboLagrange2Of4::split_secret(54_321).unwrap();
        let triple = bank.pop_triple().unwrap();
        let xy = mpc_mul_triple_3_of_4(&x, &y, triple).unwrap();
        assert_eq!(
            TurboLagrange2Of4::reconstruct_and_verify(&xy).unwrap(),
            mul_mod(12_345, 54_321)
        );
    }

    #[test]
    fn test_parallel_64_buckets_balance_preservation_and_it_privacy() {
        let num_buckets = 64usize;
        let mut cluster = TurboShieldedCluster::new(num_buckets).unwrap();
        register_all_test_keys(&mut cluster);
        let domain_id = cluster.domain_id();
        let mut expected = vec![[0u128; TURBO_BUCKET_SIZE]; num_buckets];

        for b in 0..num_buckets {
            for s in 0..TURBO_BUCKET_SIZE {
                let init = 1_000 + (b as u128) * 7 + (s as u128) * 3;
                cluster.mint_balance(b, s, init).unwrap();
                expected[b][s] = init;
            }
        }

        // Snapshot pre-transfer shares of bucket 0 to prove re-randomization & f = 1 secrecy.
        let pre_bucket0: Vec<Share4> = (0..TURBO_BUCKET_SIZE)
            .map(|s| *cluster.balance_shares(0, s).unwrap())
            .collect();

        // Build 512 parallel transfers (8 per bucket across all 64 disjoint buckets).
        let mut requests = Vec::with_capacity(num_buckets * 8);
        let mut nonce = 1u64;
        for b in 0..num_buckets {
            for i in 0..8 {
                let sender = (i * 2) % TURBO_BUCKET_SIZE;
                let recipient = (sender + 5) % TURBO_BUCKET_SIZE;
                let amount = 17 + ((b + i) as u128) % 50;
                let mut req = TurboTransferRequest::new(
                    b,
                    sender,
                    expected[b][sender],
                    recipient,
                    expected[b][recipient],
                    amount,
                )
                .unwrap();
                req.authenticate(&domain_id, nonce, &test_slot_key(b, sender));
                nonce += 1;
                expected[b][sender] -= amount;
                expected[b][recipient] += amount;
                requests.push(req);
            }
        }

        let mut bank = TurboBeaverBank::new_for_txs(requests.len());
        let committed = cluster.execute_parallel_batch(&requests, &mut bank).unwrap();
        assert_eq!(committed, requests.len());
        assert_eq!(bank.available_txs(), 0);

        // 1. Exact balance preservation across all 64 * 16 = 1,024 accounts.
        for b in 0..num_buckets {
            for s in 0..TURBO_BUCKET_SIZE {
                assert_eq!(
                    cluster.reconstruct_balance(b, s).unwrap(),
                    expected[b][s],
                    "balance mismatch at bucket {b}, slot {s}"
                );
            }
        }

        // 2. Information-theoretic privacy under (2, 4) active-secure honest-majority Shamir:
        //    EVERY slot in bucket 0 (including non-recipients!) re-randomized, and any single
        //    corrupt validator (`f = 1`) learns 0 bits (1 share perfectly explains ANY secret).
        for s in 0..TURBO_BUCKET_SIZE {
            let post = *cluster.balance_shares(0, s).unwrap();
            assert_ne!(
                post, pre_bucket0[s],
                "slot {s} share must re-randomize even when not a recipient"
            );
            let y1 = post[0];
            for hypothetical in [0u128, 777, 65_535, PRIME_P - 1] {
                let c1 = sub_mod(y1, hypothetical);
                let forged = TurboLagrange2Of4::eval_poly_deg1(hypothetical, c1);
                assert_eq!(forged[0], y1);
                assert_eq!(
                    TurboLagrange2Of4::reconstruct_and_verify(&forged).unwrap(),
                    hypothetical
                );
            }
        }
    }

    #[test]
    fn test_adversarial_attacks_caught_and_rolled_back_atomically() {
        let num_buckets = 4usize;
        let mut cluster = TurboShieldedCluster::new(num_buckets).unwrap();
        register_all_test_keys(&mut cluster);
        let domain_id = cluster.domain_id();
        let mut nonce = 1u64;
        let mut auth_req = |mut r: TurboTransferRequest| -> TurboTransferRequest {
            let k = test_slot_key(r.bucket_id, r.sender_slot);
            r.authenticate(&domain_id, nonce, &k);
            nonce += 1;
            r
        };
        let init_bal = 500u128;
        for b in 0..num_buckets {
            for s in 0..TURBO_BUCKET_SIZE {
                cluster.mint_balance(b, s, init_bal).unwrap();
            }
        }

        let mut bank = TurboBeaverBank::new_for_txs(64);

        let make_bits = |val: u128| -> [Share4; TURBO_RANGE_BITS] {
            let mut out = [[0u128; 4]; TURBO_RANGE_BITS];
            for j in 0..TURBO_RANGE_BITS {
                out[j] = TurboLagrange2Of4::split_secret((val >> j) & 1).unwrap();
            }
            out
        };
        let make_one_hot = |target: usize| -> [Share4; TURBO_BUCKET_SIZE] {
            let mut out = [[0u128; 4]; TURBO_BUCKET_SIZE];
            for k in 0..TURBO_BUCKET_SIZE {
                out[k] = TurboLagrange2Of4::split_secret(if k == target { 1 } else { 0 }).unwrap();
            }
            out
        };

        // Attack 1: Overdraft (B + 1 = 501 with r = 0).
        let overdraft_req = auth_req(TurboTransferRequest::new_raw(
            0,
            0,
            make_bits(init_bal + 1),
            make_bits(0),
            make_bits(init_bal + init_bal + 1),
            make_one_hot(1),
        ));
        assert_eq!(
            cluster.execute_single_transfer(&overdraft_req, &mut bank),
            Err(TurboShieldedError::RlcCheckFailed)
        );
        assert_eq!(cluster.reconstruct_balance(0, 0).unwrap(), init_bal);
        assert_eq!(cluster.reconstruct_balance(0, 1).unwrap(), init_bal);

        // Attack 2: Negative bit (v_0 = PRIME_P - 1 == -1 mod P, crafted so B - v - r == 0).
        let mut neg_v = make_bits(0);
        neg_v[0] = TurboLagrange2Of4::split_secret(PRIME_P - 1).unwrap();
        let neg_req = auth_req(TurboTransferRequest::new_raw(
            0,
            0,
            neg_v,
            make_bits(init_bal + 1),
            make_bits(init_bal - 1),
            make_one_hot(1),
        ));
        assert_eq!(
            cluster.execute_single_transfer(&neg_req, &mut bank),
            Err(TurboShieldedError::RlcCheckFailed)
        );
        assert_eq!(cluster.reconstruct_balance(0, 0).unwrap(), init_bal);

        // Attack 3: Non-binary bit (v_0 = 2, crafted so B - v - r == 0).
        let mut nonbin_v = make_bits(0);
        nonbin_v[0] = TurboLagrange2Of4::split_secret(2).unwrap();
        let nonbin_req = auth_req(TurboTransferRequest::new_raw(
            0,
            0,
            nonbin_v,
            make_bits(init_bal - 2),
            make_bits(init_bal + 2),
            make_one_hot(1),
        ));
        assert_eq!(
            cluster.execute_single_transfer(&nonbin_req, &mut bank),
            Err(TurboShieldedError::RlcCheckFailed)
        );
        assert_eq!(cluster.reconstruct_balance(0, 0).unwrap(), init_bal);

        // Attack 4: Double-recipient inflation (s_1 = 1 AND s_2 = 1 => sum = 2).
        let mut dbl_sel = make_one_hot(1);
        dbl_sel[2] = TurboLagrange2Of4::split_secret(1).unwrap();
        let dbl_req = auth_req(TurboTransferRequest::new_raw(
            0,
            0,
            make_bits(10),
            make_bits(init_bal - 10),
            make_bits(2 * init_bal + 10),
            dbl_sel,
        ));
        assert_eq!(
            cluster.execute_single_transfer(&dbl_req, &mut bank),
            Err(TurboShieldedError::RlcCheckFailed)
        );
        assert_eq!(cluster.reconstruct_balance(0, 0).unwrap(), init_bal);
        assert_eq!(cluster.reconstruct_balance(0, 1).unwrap(), init_bal);
        assert_eq!(cluster.reconstruct_balance(0, 2).unwrap(), init_bal);

        // Attack 5: Dual-parity tampered share on v_bits, r_bits, and selector_shares -> parity check.
        let mut tampered_v =
            TurboTransferRequest::new(0, 0, init_bal, 1, init_bal, 10).unwrap();
        tampered_v.v_bits[3][2] = add_mod(tampered_v.v_bits[3][2], 1);
        let tampered_v = auth_req(tampered_v);
        assert_eq!(
            cluster.execute_single_transfer(&tampered_v, &mut bank),
            Err(TurboShieldedError::InconsistentShares)
        );
        let mut tampered_r =
            TurboTransferRequest::new(0, 0, init_bal, 1, init_bal, 10).unwrap();
        tampered_r.r_bits[7][0] = add_mod(tampered_r.r_bits[7][0], 1);
        let tampered_r = auth_req(tampered_r);
        assert_eq!(
            cluster.execute_single_transfer(&tampered_r, &mut bank),
            Err(TurboShieldedError::InconsistentShares)
        );
        let mut tampered_s =
            TurboTransferRequest::new(0, 0, init_bal, 1, init_bal, 10).unwrap();
        tampered_s.selector_shares[5][3] = add_mod(tampered_s.selector_shares[5][3], 1);
        let tampered_s = auth_req(tampered_s);
        assert_eq!(
            cluster.execute_single_transfer(&tampered_s, &mut bank),
            Err(TurboShieldedError::InconsistentShares)
        );
        // Non-canonical field element (>= PRIME_P) rejected immediately.
        let mut non_canon =
            TurboTransferRequest::new(0, 0, init_bal, 1, init_bal, 10).unwrap();
        non_canon.v_bits[0][1] = PRIME_P;
        let non_canon = auth_req(non_canon);
        assert_eq!(
            cluster.execute_single_transfer(&non_canon, &mut bank),
            Err(TurboShieldedError::FieldElementOutOfRange)
        );
        // Zero-recipient burn (all s_k = 0 => sum = 0 != 1) rejected by RLC.
        let zero_sel = [[0u128; 4]; TURBO_BUCKET_SIZE];
        let burn_req = auth_req(TurboTransferRequest::new_raw(
            0,
            0,
            make_bits(10),
            make_bits(init_bal - 10),
            make_bits(10),
            zero_sel,
        ));
        assert_eq!(
            cluster.execute_single_transfer(&burn_req, &mut bank),
            Err(TurboShieldedError::RlcCheckFailed)
        );
        assert_eq!(cluster.reconstruct_balance(0, 0).unwrap(), init_bal);

        // Attack 6: Atomic parallel batch rollback - valid txs in buckets 0, 1, 2 MUST all roll
        // back when bucket 3 has an overdraft!
        let valid_b0 = auth_req(TurboTransferRequest::new(0, 0, init_bal, 1, init_bal, 50).unwrap());
        let valid_b1 = auth_req(TurboTransferRequest::new(1, 0, init_bal, 1, init_bal, 75).unwrap());
        let valid_b2 = auth_req(TurboTransferRequest::new(2, 0, init_bal, 1, init_bal, 90).unwrap());
        let bad_b3 = auth_req(TurboTransferRequest::new_raw(
            3,
            0,
            make_bits(init_bal + 1),
            make_bits(0),
            make_bits(init_bal + init_bal + 1),
            make_one_hot(1),
        ));
        let err = cluster
            .execute_parallel_batch(&[valid_b0, valid_b1, valid_b2, bad_b3], &mut bank)
            .expect_err("parallel batch with one invalid tx must abort atomically");
        assert_eq!(err, TurboShieldedError::RlcCheckFailed);

        // Verify ZERO balances changed in ANY bucket (0..4)!
        for b in 0..num_buckets {
            for s in 0..TURBO_BUCKET_SIZE {
                assert_eq!(
                    cluster.reconstruct_balance(b, s).unwrap(),
                    init_bal,
                    "bucket {b} slot {s} leaked partial state after batch rollback"
                );
            }
        }
    }

    #[test]
    fn test_persistent_pool_multi_epoch_and_bank_exhaustion() {
        let mut cluster = TurboShieldedCluster::new(8).unwrap();
        register_all_test_keys(&mut cluster);
        let domain_id = cluster.domain_id();
        for b in 0..8 {
            cluster.mint_balance(b, 0, 1_000).unwrap();
        }
        let mut bank = TurboBeaverBank::new_for_txs(16);
        let mut bal0 = [1_000u128; 8];
        let mut bal1 = [0u128; 8];
        let mut nonce = 1u64;

        // Run 2 consecutive batches on the same persistent worker pool.
        for _epoch in 0..2 {
            let mut batch = Vec::with_capacity(8);
            for b in 0..8 {
                let mut req = TurboTransferRequest::new(b, 0, bal0[b], 1, bal1[b], 25).unwrap();
                req.authenticate(&domain_id, nonce, &test_slot_key(b, 0));
                nonce += 1;
                bal0[b] -= 25;
                bal1[b] += 25;
                batch.push(req);
            }
            assert_eq!(cluster.execute_parallel_batch(&batch, &mut bank).unwrap(), 8);
        }

        for b in 0..8 {
            assert_eq!(cluster.reconstruct_balance(b, 0).unwrap(), 950);
            assert_eq!(cluster.reconstruct_balance(b, 1).unwrap(), 50);
        }

        // Bank is now exhausted: any additional transfer MUST fail cleanly without mutating state.
        let mut extra = TurboTransferRequest::new(0, 0, 950, 1, 50, 10).unwrap();
        extra.authenticate(&domain_id, nonce, &test_slot_key(0, 0));
        assert_eq!(
            cluster.execute_single_transfer(&extra, &mut bank),
            Err(TurboShieldedError::BeaverSquaresExhausted {
                needed: SQUARES_PER_TURBO_TX,
                available: 0,
            })
        );
        assert_eq!(cluster.reconstruct_balance(0, 0).unwrap(), 950);
    }

    #[test]
    fn test_run_turbo_shielded_bench_live_tps() {
        let report = run_turbo_shielded_bench();
        println!("\n{report}\n");
        assert_eq!(report.total_txs, 16_384);
        assert_eq!(report.openings_per_tx, OPENINGS_PER_TURBO_TX);
        assert_eq!(report.buckets_used, 64);
        assert!(report.shielded_tps > 0.0);
    }

    #[test]
    fn test_beaver_bank_compaction_overflow_cap_redacted_debug_and_early_wipe() {
        // H-8: TurboBeaverBank compaction bounds memory across repeated reserve/refill cycles.
        let mut bank = TurboBeaverBank::new_for_txs(8);
        let mut cluster = TurboShieldedCluster::new(1).unwrap();
        register_all_test_keys(&mut cluster);
        let domain_id = cluster.domain_id();
        cluster.mint_balance(0, 0, 1_000).unwrap();
        let mut bal0 = 1_000u128;
        let mut bal1 = 0u128;
        for nonce in 1u64..=16 {
            let mut req = TurboTransferRequest::new(0, 0, bal0, 1, bal1, 1).unwrap();
            req.authenticate(&domain_id, nonce, &test_slot_key(0, 0));
            bal0 -= 1;
            bal1 += 1;
            cluster.execute_single_transfer(&req, &mut bank).unwrap();
            if bank.available_txs() == 0 {
                bank.refill_for_txs(8);
            }
        }
        assert!(bank.squares.len() <= 8 * SQUARES_PER_TURBO_TX);
        assert!(bank.stars.len() <= 8 * STARS_PER_TURBO_TX);
        assert!(bank.triples.len() <= 8 * TRIPLES_PER_TURBO_TX);

        // C-2 / M-05: Cumulative balance and safe 52-bit bucket supply cap enforcement.
        let max_val = (1u128 << TURBO_RANGE_BITS) - 1;
        assert!(cluster.mint_balance(0, 0, max_val - 500).is_err());
        assert!(cluster.mint_balance(0, 2, max_val - 500).is_err());
        cluster.mint_balance(0, 2, max_val - 1_000).unwrap();
        assert!(cluster.mint_balance(0, 3, 1).is_err());

        // L-1: Redacted Debug and early-error wipe of squares, star, and triples.
        let mut bank2 = TurboBeaverBank::new_for_txs(1);
        assert!(format!("{bank2:?}").contains("<redacted>"));
        let (squares, stars, triples) = bank2.reserve_for_txs(1).unwrap();
        assert!(format!("{:?}", squares[0]).contains("<redacted>"));
        assert!(format!("{:?}", stars[0]).contains("<redacted>"));
        assert!(format!("{:?}", triples[0]).contains("<redacted>"));
        let mut dummy_bucket = [[0u128; 4]; TURBO_BUCKET_SIZE];
        let req = TurboTransferRequest::new(0, 0, 100, 1, 0, 10).unwrap();
        // Trigger early gamma == 0 error; all provided Beaver material must be zeroized!
        let err = execute_transfer_in_bucket(
            &mut dummy_bucket,
            &req,
            squares,
            &mut stars[0],
            triples,
            0,
        )
        .unwrap_err();
        assert_eq!(
            err,
            TurboShieldedError::InvalidParameters(
                "RLC challenge gamma must be in [1, PRIME_P)"
            )
        );
        for sq in squares.iter() {
            assert_eq!(*sq.a(), [0u128; 4]);
            assert_eq!(*sq.a_sq(), [0u128; 4]);
        }
        assert_eq!(*stars[0].b_v(), [0u128; 4]);
        for tr in triples.iter() {
            assert_eq!(*tr.a(), [0u128; 4]);
            assert_eq!(*tr.b(), [0u128; 4]);
            assert_eq!(*tr.c(), [0u128; 4]);
        }
    }

    #[test]
    fn test_adversarial_non_canonical_inputs_and_multi_bucket_fuzz_conservation() {
        // 1. Exhaustive rejection of non-canonical >= PRIME_P inputs on all entrypoints.
        for &bad_val in &[PRIME_P, PRIME_P + 1, 2 * PRIME_P, u128::MAX] {
            assert_eq!(
                TurboLagrange2Of4::split_secret(bad_val),
                Err(TurboShieldedError::FieldElementOutOfRange)
            );
            let mut shares = TurboLagrange2Of4::split_secret(123).unwrap();
            for lane in 0..4 {
                let saved = shares[lane];
                shares[lane] = bad_val;
                assert_eq!(
                    TurboLagrange2Of4::verify_degree1(&shares),
                    Err(TurboShieldedError::FieldElementOutOfRange)
                );
                assert_eq!(
                    TurboLagrange2Of4::reconstruct_and_verify(&shares),
                    Err(TurboShieldedError::FieldElementOutOfRange)
                );
                shares[lane] = saved;
            }

            // Non-canonical balance in a NON-sender slot (e.g. slot 15) MUST be rejected cleanly
            // without overflow panic or state mutation!
            let mut bucket = [[0u128; 4]; TURBO_BUCKET_SIZE];
            for slot in bucket.iter_mut() {
                *slot = TurboLagrange2Of4::split_secret(100).unwrap();
            }
            bucket[15][2] = bad_val;
            let req = TurboTransferRequest::new(0, 0, 100, 1, 100, 10).unwrap();
            let mut bank = TurboBeaverBank::new_for_txs(1);
            let (sq, st, tr) = bank.reserve_for_txs(1).unwrap();
            assert_eq!(
                execute_transfer_in_bucket(&mut bucket, &req, sq, &mut st[0], tr, 7),
                Err(TurboShieldedError::FieldElementOutOfRange)
            );
            // Beaver material must also have been zeroized on error.
            assert_eq!(*st[0].b_v(), [0u128; 4]);
            assert_eq!(*tr[0].a(), [0u128; 4]);

            // Non-canonical gamma >= PRIME_P rejected.
            let mut clean_bucket = [[0u128; 4]; TURBO_BUCKET_SIZE];
            let mut bank2 = TurboBeaverBank::new_for_txs(1);
            let (sq2, st2, tr2) = bank2.reserve_for_txs(1).unwrap();
            assert_eq!(
                execute_transfer_in_bucket(
                    &mut clean_bucket,
                    &req,
                    sq2,
                    &mut st2[0],
                    tr2,
                    bad_val
                ),
                Err(TurboShieldedError::InvalidParameters(
                    "RLC challenge gamma must be in [1, PRIME_P)"
                ))
            );
        }

        // 2. Multi-bucket adversarial fuzz sequence: 20 parallel batches across 8 buckets with
        //    random valid transfers, self-transfers, zero-value transfers, max-balance drains,
        //    plus injected invalid batches verifying 100% atomic rollback & exact conservation.
        let num_buckets = 8usize;
        let mut cluster = TurboShieldedCluster::new(num_buckets).unwrap();
        register_all_test_keys(&mut cluster);
        let domain_id = cluster.domain_id();
        let mut expected = vec![[0u128; TURBO_BUCKET_SIZE]; num_buckets];
        let mut bucket_supply = vec![0u128; num_buckets];

        for b in 0..num_buckets {
            for s in 0..TURBO_BUCKET_SIZE {
                let init = 1_500 + (b as u128) * 19 + (s as u128) * 11;
                cluster.mint_balance(b, s, init).unwrap();
                expected[b][s] = init;
                bucket_supply[b] += init;
            }
        }

        let mut bank = TurboBeaverBank::new_for_txs(2_048);
        let mut state: u64 = 0xCAFE_BABE_1234_5678;
        let mut next_u64 = || -> u64 {
            state ^= state >> 12;
            state ^= state << 25;
            state ^= state >> 27;
            state = state.wrapping_mul(0x2545_F491_4F6C_DD1D);
            state
        };
        let mut nonce = 1u64;

        for round in 0..20usize {
            let mut staged_exp = expected.clone();
            let mut batch = Vec::with_capacity(num_buckets * 4);
            for b in 0..num_buckets {
                for _ in 0..4 {
                    let sender = (next_u64() as usize) % TURBO_BUCKET_SIZE;
                    let recipient = (next_u64() as usize) % TURBO_BUCKET_SIZE;
                    let bal = staged_exp[b][sender];
                    let recip_bal = staged_exp[b][recipient];
                    let amount = if bal == 0 {
                        0
                    } else if round % 5 == 0 {
                        bal // full drain
                    } else {
                        (next_u64() as u128) % (bal + 1)
                    };
                    let mut req = TurboTransferRequest::new(
                        b, sender, bal, recipient, recip_bal, amount,
                    )
                    .unwrap();
                    req.authenticate(&domain_id, nonce, &test_slot_key(b, sender));
                    nonce += 1;
                    staged_exp[b][sender] -= amount;
                    staged_exp[b][recipient] += amount;
                    batch.push(req);
                }
            }

            if round % 4 == 3 {
                // Corrupt one request in the batch with a non-canonical field element and re-sign
                // so the test reaches the share bounds check -> whole batch MUST roll back!
                let victim = (next_u64() as usize) % batch.len();
                match round % 3 {
                    0 => batch[victim].v_bits[2][1] = PRIME_P,
                    1 => batch[victim].r_bits[5][3] = u128::MAX,
                    _ => batch[victim].selector_shares[7][0] = PRIME_P + 1,
                }
                let vb = batch[victim].bucket_id;
                let vs = batch[victim].sender_slot;
                let vn = batch[victim].tx_nonce;
                batch[victim].authenticate(&domain_id, vn, &test_slot_key(vb, vs));
                assert_eq!(
                    cluster.execute_parallel_batch(&batch, &mut bank),
                    Err(TurboShieldedError::FieldElementOutOfRange)
                );
            } else {
                let committed = cluster.execute_parallel_batch(&batch, &mut bank).unwrap();
                assert_eq!(committed, batch.len());
                expected = staged_exp;
            }
        }

        for b in 0..num_buckets {
            let mut sum = 0u128;
            for s in 0..TURBO_BUCKET_SIZE {
                let actual = cluster.reconstruct_balance(b, s).unwrap();
                assert_eq!(
                    actual, expected[b][s],
                    "fuzz balance mismatch at bucket {b}, slot {s}"
                );
                sum += actual;
            }
            assert_eq!(
                sum, bucket_supply[b],
                "total supply not conserved in bucket {b}"
            );
        }
    }

    #[test]
    fn test_symmetric_blinded_transfer_cross_and_intra_bucket_conservation_and_it_privacy() {
        let num_buckets = 4usize;
        let mut cluster = TurboShieldedCluster::new(num_buckets).unwrap();
        register_all_test_keys(&mut cluster);
        let domain_id = cluster.domain_id();
        let mut expected = vec![[0u128; TURBO_BUCKET_SIZE]; num_buckets];
        let mut total_supply = 0u128;

        for b in 0..num_buckets {
            for s in 0..TURBO_BUCKET_SIZE {
                let init = 1_000 + (b as u128) * 17 + (s as u128) * 5;
                cluster.mint_balance(b, s, init).unwrap();
                expected[b][s] = init;
                total_supply += init;
            }
        }

        // Snapshot ALL 16 shares of bucket 0 (sender bucket) and bucket 1 (recipient bucket).
        let pre_b0: Vec<Share4> = (0..TURBO_BUCKET_SIZE)
            .map(|s| *cluster.balance_shares(0, s).unwrap())
            .collect();
        let pre_b1: Vec<Share4> = (0..TURBO_BUCKET_SIZE)
            .map(|s| *cluster.balance_shares(1, s).unwrap())
            .collect();

        let mut bank = TurboBeaverBank::new_for_symmetric_txs(16);
        assert_eq!(bank.available_symmetric_txs(), 16);
        assert_eq!(OPENINGS_PER_SYMMETRIC_TX, 291);
        assert_eq!(CHECKS_PER_SYMMETRIC_TX, 193);

        // 1. Cross-bucket symmetric blinded transfer: (bucket 0, slot 7) -> (bucket 1, slot 12), amount 123.
        let mut req1 = SymmetricShieldedTxRequest::new(
            0,
            1,
            7,
            expected[0][7],
            12,
            expected[1][12],
            123,
        )
        .unwrap();
        req1.authenticate(&domain_id, 1, &test_bucket_key(0));
        assert!(format!("{req1:?}").contains("<redacted>"));
        cluster
            .execute_symmetric_blinded_transfer(&req1, &mut bank)
            .unwrap();
        expected[0][7] -= 123;
        expected[1][12] += 123;

        // Verify EVERY slot in BOTH sender_bucket 0 AND recipient_bucket 1 re-randomized!
        for s in 0..TURBO_BUCKET_SIZE {
            assert_ne!(
                *cluster.balance_shares(0, s).unwrap(),
                pre_b0[s],
                "sender bucket slot {s} must re-randomize to hide sender identity"
            );
            assert_ne!(
                *cluster.balance_shares(1, s).unwrap(),
                pre_b1[s],
                "recipient bucket slot {s} must re-randomize to hide recipient identity"
            );
        }

        // 2. Intra-bucket symmetric blinded transfer: (bucket 2, slot 3) -> (bucket 2, slot 14), amount 250.
        let mut req2 = SymmetricShieldedTxRequest::new(
            2,
            2,
            3,
            expected[2][3],
            14,
            expected[2][14],
            250,
        )
        .unwrap();
        req2.authenticate(&domain_id, 2, &test_bucket_key(2));
        cluster
            .execute_symmetric_blinded_transfer(&req2, &mut bank)
            .unwrap();
        expected[2][3] -= 250;
        expected[2][14] += 250;

        // 3. Self-transfer inside same bucket: (bucket 3, slot 5) -> (bucket 3, slot 5), amount 77.
        let mut req3 = SymmetricShieldedTxRequest::new(
            3,
            3,
            5,
            expected[3][5],
            5,
            expected[3][5],
            77,
        )
        .unwrap();
        req3.authenticate(&domain_id, 3, &test_bucket_key(3));
        cluster
            .execute_symmetric_blinded_transfer(&req3, &mut bank)
            .unwrap();

        // 4. Reverse cross-bucket transfer: (bucket 3, slot 15) -> (bucket 0, slot 0), amount 400.
        let mut req4 = SymmetricShieldedTxRequest::new(
            3,
            0,
            15,
            expected[3][15],
            0,
            expected[0][0],
            400,
        )
        .unwrap();
        req4.authenticate(&domain_id, 4, &test_bucket_key(3));
        cluster
            .execute_symmetric_blinded_transfer(&req4, &mut bank)
            .unwrap();
        expected[3][15] -= 400;
        expected[0][0] += 400;

        // Verify exact balance conservation across ALL buckets and slots!
        let mut actual_supply = 0u128;
        for b in 0..num_buckets {
            for s in 0..TURBO_BUCKET_SIZE {
                let bal = cluster.reconstruct_balance(b, s).unwrap();
                assert_eq!(
                    bal, expected[b][s],
                    "symmetric blinded balance mismatch at bucket {b}, slot {s}"
                );
                actual_supply += bal;
            }
        }
        assert_eq!(actual_supply, total_supply);
    }

    #[test]
    fn test_symmetric_blinded_forged_sender_selector_and_overdraft_rejected_and_rolled_back() {
        let num_buckets = 4usize;
        let mut cluster = TurboShieldedCluster::new(num_buckets).unwrap();
        register_all_test_keys(&mut cluster);
        let domain_id = cluster.domain_id();
        let mut nonce = 1u64;
        let mut auth_sym = |mut r: SymmetricShieldedTxRequest| -> SymmetricShieldedTxRequest {
            let k = test_bucket_key(r.sender_bucket);
            r.authenticate(&domain_id, nonce, &k);
            nonce += 1;
            r
        };
        let init_bal = 500u128;
        for b in 0..num_buckets {
            for s in 0..TURBO_BUCKET_SIZE {
                cluster.mint_balance(b, s, init_bal).unwrap();
            }
        }

        let mut bank = TurboBeaverBank::new_for_symmetric_txs(32);

        let make_bits = |val: u128| -> [Share4; TURBO_RANGE_BITS] {
            let mut out = [[0u128; 4]; TURBO_RANGE_BITS];
            for j in 0..TURBO_RANGE_BITS {
                out[j] = TurboLagrange2Of4::split_secret((val >> j) & 1).unwrap();
            }
            out
        };
        let make_one_hot = |target: usize| -> [Share4; TURBO_BUCKET_SIZE] {
            let mut out = [[0u128; 4]; TURBO_BUCKET_SIZE];
            for k in 0..TURBO_BUCKET_SIZE {
                out[k] = TurboLagrange2Of4::split_secret(if k == target { 1 } else { 0 }).unwrap();
            }
            out
        };

        // Attack 1: Forged non-binary sender selector (e_0 = 2, e_1 = -1 => sum = 1, but e_k not binary!).
        let mut nonbin_sender = make_one_hot(0);
        nonbin_sender[0] = TurboLagrange2Of4::split_secret(2).unwrap();
        nonbin_sender[1] = TurboLagrange2Of4::split_secret(PRIME_P - 1).unwrap();
        let req_nonbin = auth_sym(SymmetricShieldedTxRequest::new_raw(
            0,
            1,
            nonbin_sender,
            make_one_hot(2),
            make_bits(50),
            make_bits(init_bal - 50),
            make_bits(init_bal + 50),
        ));
        assert_eq!(
            cluster.execute_symmetric_blinded_transfer(&req_nonbin, &mut bank),
            Err(TurboShieldedError::RlcCheckFailed)
        );

        // Attack 2: Double-one sender selector (e_0 = 1 AND e_1 = 1 => B_sender = 1000, sum = 2 != 1!).
        let mut dbl_sender = make_one_hot(0);
        dbl_sender[1] = TurboLagrange2Of4::split_secret(1).unwrap();
        let req_dbl = auth_sym(SymmetricShieldedTxRequest::new_raw(
            0,
            1,
            dbl_sender,
            make_one_hot(2),
            make_bits(700),
            make_bits(300),
            make_bits(init_bal + 700),
        ));
        assert_eq!(
            cluster.execute_symmetric_blinded_transfer(&req_dbl, &mut bank),
            Err(TurboShieldedError::RlcCheckFailed)
        );

        // Attack 3: Zero sender selector (all e_k = 0 => sum = 0 != 1, tries to mint from thin air).
        let zero_sender = [[0u128; 4]; TURBO_BUCKET_SIZE];
        let req_zero_sender = auth_sym(SymmetricShieldedTxRequest::new_raw(
            0,
            1,
            zero_sender,
            make_one_hot(2),
            make_bits(0),
            make_bits(0),
            make_bits(init_bal),
        ));
        assert_eq!(
            cluster.execute_symmetric_blinded_transfer(&req_zero_sender, &mut bank),
            Err(TurboShieldedError::RlcCheckFailed)
        );

        // Attack 4: Overdraft (amount = init_bal + 1 = 501, remainder = 0).
        let req_overdraft = auth_sym(SymmetricShieldedTxRequest::new_raw(
            0,
            1,
            make_one_hot(3),
            make_one_hot(4),
            make_bits(init_bal + 1),
            make_bits(0),
            make_bits(init_bal + init_bal + 1),
        ));
        assert_eq!(
            cluster.execute_symmetric_blinded_transfer(&req_overdraft, &mut bank),
            Err(TurboShieldedError::RlcCheckFailed)
        );

        // Attack 5: Forged `amount_share` inconsistent with proven `v_bits`.
        let mut req_bad_amt =
            SymmetricShieldedTxRequest::new(0, 1, 0, init_bal, 1, init_bal, 10).unwrap();
        req_bad_amt.amount_share = TurboLagrange2Of4::split_secret(999).unwrap();
        let req_bad_amt = auth_sym(req_bad_amt);
        assert_eq!(
            cluster.execute_symmetric_blinded_transfer(&req_bad_amt, &mut bank),
            Err(TurboShieldedError::RlcCheckFailed)
        );

        // Attack 6: Atomic parallel batch rollback - valid cross-bucket tx in (0 -> 1) MUST roll
        // back when paired tx in (2 -> 3) has an overdraft!
        let valid_tx = auth_sym(
            SymmetricShieldedTxRequest::new(0, 1, 0, init_bal, 1, init_bal, 100).unwrap(),
        );
        let bad_tx = auth_sym(SymmetricShieldedTxRequest::new_raw(
            2,
            3,
            make_one_hot(0),
            make_one_hot(1),
            make_bits(init_bal + 5),
            make_bits(0),
            make_bits(init_bal + init_bal + 5),
        ));
        assert_eq!(
            cluster.execute_symmetric_parallel_batch(&[valid_tx, bad_tx], &mut bank),
            Err(TurboShieldedError::RlcCheckFailed)
        );

        // Verify ZERO balances changed across ANY bucket or slot!
        for b in 0..num_buckets {
            for s in 0..TURBO_BUCKET_SIZE {
                assert_eq!(
                    cluster.reconstruct_balance(b, s).unwrap(),
                    init_bal,
                    "bucket {b} slot {s} mutated after failed symmetric transfer"
                );
            }
        }
    }

    #[test]
    fn test_run_symmetric_shielded_bench_live_tps() {
        let report = run_symmetric_shielded_bench();
        println!("\n{report}\n");
        assert_eq!(report.total_txs, 4_096);
        assert_eq!(report.openings_per_tx, OPENINGS_PER_SYMMETRIC_TX);
        assert_eq!(report.rlc_checks_per_tx, CHECKS_PER_SYMMETRIC_TX);
        assert_eq!(report.buckets_used, 64);
        assert!(report.symmetric_tps > 0.0);
    }

    #[test]
    fn test_h08_regression_parallel_batch_enforces_cross_bucket_supply_cap() {
        let mut cluster = TurboShieldedCluster::new(4).unwrap();
        register_all_test_keys(&mut cluster);
        let domain_id = cluster.domain_id();
        let mut bank = TurboBeaverBank::new_for_symmetric_txs(8);
        let max_val = (1u128 << TURBO_RANGE_BITS) - 1;
        let half_plus = (max_val / 2) + 1_000;
        // Mint half_plus in bucket 0 and half_plus in bucket 1: each individually <= max_val,
        // but merging buckets 0 and 1 via a cross-bucket transfer exceeds max_val!
        cluster.mint_balance(0, 0, half_plus).unwrap();
        cluster.mint_balance(1, 0, half_plus).unwrap();

        let mut tx_overflow_cap =
            SymmetricShieldedTxRequest::new(0, 1, 0, half_plus, 1, 0, 1_000).unwrap();
        tx_overflow_cap.authenticate(&domain_id, 1, &test_bucket_key(0));
        assert!(matches!(
            cluster.execute_symmetric_parallel_batch(&[tx_overflow_cap], &mut bank),
            Err(TurboShieldedError::InvalidParameters(_))
        ));
        // Balances remain completely untouched!
        assert_eq!(cluster.reconstruct_balance(0, 0).unwrap(), half_plus);
        assert_eq!(cluster.reconstruct_balance(1, 0).unwrap(), half_plus);
    }

    #[test]
    fn test_c02_and_m05_2_of_4_l0_parity_forgery_and_recipient_overflow_rejected() {
        // C-02: Non-rushing 2-of-4 L_0(x) = (x-1)(x-2)/2 -> (0, 0, delta, 3*delta) shift MUST fail.
        let shares = TurboLagrange2Of4::split_secret(1_234).unwrap();
        let delta = 9_999u128;
        let forged = [
            shares[0],
            shares[1],
            add_mod(shares[2], delta),
            add_mod(shares[3], add_mod(add_mod(delta, delta), delta)),
        ];
        assert_eq!(
            TurboLagrange2Of4::verify_degree1(&forged),
            Err(TurboShieldedError::InconsistentShares)
        );
        assert_eq!(
            TurboLagrange2Of4::reconstruct_and_verify(&forged),
            Err(TurboShieldedError::InconsistentShares)
        );

        // M-05: Direct recipient post-credit overflow (> 2^52 - 1) in execute_transfer_in_bucket
        // AND execute_symmetric_blinded_transfer_in_buckets MUST be rejected by the 52-bit RLC!
        let max_val = (1u128 << TURBO_RANGE_BITS) - 1;
        let mut bucket = [[0u128; 4]; TURBO_BUCKET_SIZE];
        for slot in bucket.iter_mut() {
            *slot = TurboLagrange2Of4::split_secret(0).unwrap();
        }
        bucket[0] = TurboLagrange2Of4::split_secret(100).unwrap();
        bucket[1] = TurboLagrange2Of4::split_secret(max_val).unwrap();

        let make_bits = |val: u128| -> [Share4; TURBO_RANGE_BITS] {
            let mut out = [[0u128; 4]; TURBO_RANGE_BITS];
            for j in 0..TURBO_RANGE_BITS {
                out[j] = TurboLagrange2Of4::split_secret((val >> j) & 1).unwrap();
            }
            out
        };
        let make_one_hot = |target: usize| -> [Share4; TURBO_BUCKET_SIZE] {
            let mut out = [[0u128; 4]; TURBO_BUCKET_SIZE];
            for k in 0..TURBO_BUCKET_SIZE {
                out[k] = TurboLagrange2Of4::split_secret(if k == target { 1 } else { 0 }).unwrap();
            }
            out
        };

        // Try sending 10 to slot 1 whose balance is already max_val (post-credit = max_val + 10 > 2^52 - 1).
        let overflow_req = TurboTransferRequest::new_raw(
            0,
            0,
            make_bits(10),
            make_bits(90),
            make_bits(max_val), // Any 52-bit value fails B_recip + v - recip_new == 0
            make_one_hot(1),
        );
        let mut bank = TurboBeaverBank::new_for_txs(1);
        let (sq, st, tr) = bank.reserve_for_txs(1).unwrap();
        assert_eq!(
            execute_transfer_in_bucket(&mut bucket, &overflow_req, sq, &mut st[0], tr, 7),
            Err(TurboShieldedError::RlcCheckFailed)
        );
        assert_eq!(
            TurboLagrange2Of4::reconstruct_and_verify(&bucket[1]).unwrap(),
            max_val
        );

        // Same recipient overflow attack on execute_symmetric_blinded_transfer_in_buckets.
        let sym_overflow = SymmetricShieldedTxRequest::new_raw(
            0,
            0,
            make_one_hot(0),
            make_one_hot(1),
            make_bits(10),
            make_bits(90),
            make_bits(max_val),
        );
        let mut sym_bank = TurboBeaverBank::new_for_symmetric_txs(1);
        let (sq2, st32, tr2) = sym_bank.reserve_for_symmetric_txs(1).unwrap();
        assert_eq!(
            execute_symmetric_blinded_transfer_in_buckets(
                &mut bucket,
                None,
                &sym_overflow,
                sq2,
                &mut st32[0],
                tr2,
                11,
            ),
            Err(TurboShieldedError::RlcCheckFailed)
        );
        assert_eq!(
            TurboLagrange2Of4::reconstruct_and_verify(&bucket[1]).unwrap(),
            max_val
        );
    }

    #[test]
    fn test_high09_and_high10_auth_replay_and_beaver_sacrifice() {
        let mut cluster = TurboShieldedCluster::new(2).unwrap();
        let domain_id = cluster.domain_id();
        cluster.mint_balance(0, 0, 500).unwrap();
        let mut bank = TurboBeaverBank::new_for_txs(4);

        // 1. Unregistered/unauthenticated transfer MUST be rejected before spending Beaver.
        let unauth = TurboTransferRequest::new(0, 0, 500, 1, 0, 50).unwrap();
        assert_eq!(
            cluster.execute_single_transfer(&unauth, &mut bank),
            Err(TurboShieldedError::UnauthorizedSender)
        );
        assert_eq!(bank.available_txs(), 4);

        // 2. Register key, authenticate, commit once, then replay MUST fail.
        let key = test_slot_key(0, 0);
        cluster.register_slot_auth_key(0, 0, key).unwrap();
        let mut req = TurboTransferRequest::new(0, 0, 500, 1, 0, 50).unwrap();
        req.authenticate(&domain_id, 42, &key);
        cluster.execute_single_transfer(&req, &mut bank).unwrap();
        assert_eq!(cluster.reconstruct_balance(0, 0).unwrap(), 450);
        assert_eq!(cluster.reconstruct_balance(0, 1).unwrap(), 50);

        assert_eq!(
            cluster.execute_single_transfer(&req, &mut bank),
            Err(TurboShieldedError::ReplayNullifierDetected)
        );
        assert_eq!(cluster.reconstruct_balance(0, 0).unwrap(), 450);

        // 3. Corrupted Beaver square and triple MUST fail Beaver sacrifice check.
        let mut sac_bank = TurboBeaverBank::new(2, 0, 2);
        let mut bad_sq = sac_bank.pop_square().unwrap();
        let sac_sq = sac_bank.pop_square().unwrap();
        let one_share = TurboLagrange2Of4::split_secret(1).unwrap();
        bad_sq.a_sq = share4_add(&bad_sq.a_sq, &one_share);
        assert_eq!(
            verify_beaver_square_sacrifice(&bad_sq, sac_sq, 17),
            Err(TurboShieldedError::BeaverSacrificeFailed)
        );

        let mut bad_tr = sac_bank.pop_triple().unwrap();
        let sac_tr = sac_bank.pop_triple().unwrap();
        bad_tr.c = share4_add(&bad_tr.c, &one_share);
        assert_eq!(
            verify_beaver_triple_sacrifice(&bad_tr, sac_tr, 29),
            Err(TurboShieldedError::BeaverSacrificeFailed)
        );
    }
}
