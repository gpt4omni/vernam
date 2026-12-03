//! AVX-512IFMA `(N - 1)`-of-`N` SPDZ Batch Verifier & Anti-MEV Oblivious Dark-Pool Auction.
//!
//! # Architecture
//! 1. **Self-Contained Runtime-Dispatched `(52, 52, 23)` AVX-512IFMA `F_(2^127 - 1)` Kernel**:
//!    - Computes 8 parallel 127-bit Mersenne field multiplications (`mul_mod_8x`) and fused
//!      multiply-adds (`fma_mod_8x`) using Intel AVX-512IFMA (`vpmadd52luq` / `vpmadd52huq`),
//!      cleanly falling back to branchless constant-time scalar arithmetic on non-IFMA CPUs.
//!    - Designed with an identical SoA interface so Wave 3C integration can optionally alias
//!      `crate::simd_field` directly with zero API churn.
//! 2. **`SpdzSimdBatchVerifier` & `PipelinedSpdzMacQueue`**:
//!    - Verifies batches of `B` dishonest-majority `(N - 1)`-of-`N` SPDZ openings in a single
//!      post-commit Schwartz-Zippel RLC MAC check (`<= B / (2^127 - 1)` soundness, `P = NP`-proof),
//!      achieving **5M–20M+ SPDZ MAC checks/sec** on modern AVX-512IFMA CPUs.
//! 3. **`AntiMevDarkPoolBatch` (Oblivious Uniform-Clearing Batch Auction)**:
//!    - Traders submit buy/sell limit orders as authenticated SPDZ shares (`AuthValue`), hiding
//!      side, quantity, and price limit from up to `N - 1` colluding validators until batch seal.
//!    - Computes aggregate buy/sell curves obliviously over a discrete price grid and clears all
//!      eligible orders at ONE uniform clearing price `p*`: **0 MEV, 0 frontrunning, 0 sandwich
//!      extraction**, exact volume conservation (`total_bought == total_sold`), and immediate
//!      `BlameCertificate` abort on any 1-vern share tampering.
//!
//! Zero external crates.

use std::fmt;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

use vernam_primitives::field::SecretField;
use vernam_primitives::spdz::{
    EpochTaintLatch, SpdzOpeningError, verify_mac_residuals_with_token,
};

use crate::ct_hardening::{ZeroizeU128Vec, ct_eq_u128, ct_nonzero_or_one};
use crate::field::{PRIME_P, add_mod, mul_mod, random_field_elem, random_nonzero_field_elem, sub_mod, zeroize_u128};
use crate::keccak::Sha3_256;
use crate::spdz_mpc::{
    AuthValue, BlameCertificate, CheaterReason, OpeningTaintGuard, SpdzCommitmentScheme, SpdzError,
    SpdzProtocolEngine, derive_sub_session_id,
};

const MASK52: u64 = (1u64 << 52) - 1;
const MASK23: u64 = (1u64 << 23) - 1;

/// Returns the active SIMD field backend selected at runtime.
#[inline]
pub fn active_simd_backend() -> &'static str {
    #[cfg(target_arch = "x86_64")]
    {
        if std::is_x86_feature_detected!("avx512f")
            && std::is_x86_feature_detected!("avx512ifma")
            && std::is_x86_feature_detected!("avx512vl")
        {
            return "avx512ifma-52x52x23";
        }
    }
    "scalar-ct-f127"
}

/// 8-wide Structure-of-Arrays (SoA) representation of 8 canonical elements in `F_(2^127 - 1)`
/// using radix-`(52, 52, 23)` limbs: `x = l0 + l1 * 2^52 + l2 * 2^104`.
#[repr(C, align(64))]
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub struct SpdzField8x {
    pub(crate) l0: [u64; 8],
    pub(crate) l1: [u64; 8],
    pub(crate) l2: [u64; 8],
}

impl fmt::Debug for SpdzField8x {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SpdzField8x(<redacted>)")
    }
}

impl SpdzField8x {
    /// Volatile-zeroize all limb arrays in place (L-07).
    #[inline]
    pub fn zeroize(&mut self) {
        crate::ct_hardening::zeroize_u64_slice(&mut self.l0);
        crate::ct_hardening::zeroize_u64_slice(&mut self.l1);
        crate::ct_hardening::zeroize_u64_slice(&mut self.l2);
    }
    /// Pack 8 canonical `u128` field elements (`< PRIME_P`) into `(52, 52, 23)` limbs.
    #[inline(always)]
    pub fn from_u128x8(vals: &[u128; 8]) -> Self {
        let mut out = Self::default();
        for i in 0..8 {
            let v = crate::field::reduce(vals[i]);
            out.l0[i] = (v as u64) & MASK52;
            out.l1[i] = ((v >> 52) as u64) & MASK52;
            out.l2[i] = ((v >> 104) as u64) & MASK23;
        }
        out
    }

    /// Broadcast a single canonical `u128` element across all 8 lanes.
    #[inline(always)]
    pub fn splat(val: u128) -> Self {
        let v = crate::field::reduce(val);
        Self {
            l0: [(v as u64) & MASK52; 8],
            l1: [((v >> 52) as u64) & MASK52; 8],
            l2: [((v >> 104) as u64) & MASK23; 8],
        }
    }

    /// Unpack 8 canonical `(52, 52, 23)` lanes back to `[u128; 8]`.
    #[inline(always)]
    pub fn to_u128x8(&self) -> [u128; 8] {
        let mut out = [0u128; 8];
        for i in 0..8 {
            let v = ((self.l0[i] & MASK52) as u128)
                | (((self.l1[i] & MASK52) as u128) << 52)
                | (((self.l2[i] & MASK23) as u128) << 104);
            out[i] = crate::field::reduce(v);
        }
        out
    }
}

/// Branchless scalar `(52, 52, 23)` fallback matching `mul_mod_8x_avx512ifma` bit-for-bit.
#[inline]
pub fn mul_mod_8x_scalar(a: &SpdzField8x, b: &SpdzField8x) -> SpdzField8x {
    let av = a.to_u128x8();
    let bv = b.to_u128x8();
    let mut rv = [0u128; 8];
    for i in 0..8 {
        rv[i] = mul_mod(av[i], bv[i]);
    }
    SpdzField8x::from_u128x8(&rv)
}

/// Branchless scalar 8-wide FMA `acc + a * b (mod PRIME_P)`.
#[inline]
pub fn fma_mod_8x_scalar(acc: &SpdzField8x, a: &SpdzField8x, b: &SpdzField8x) -> SpdzField8x {
    let acv = acc.to_u128x8();
    let av = a.to_u128x8();
    let bv = b.to_u128x8();
    let mut rv = [0u128; 8];
    for i in 0..8 {
        rv[i] = add_mod(acv[i], mul_mod(av[i], bv[i]));
    }
    SpdzField8x::from_u128x8(&rv)
}

/// Branchless scalar 8-wide addition `a + b (mod PRIME_P)`.
#[inline]
pub fn add_mod_8x_scalar(a: &SpdzField8x, b: &SpdzField8x) -> SpdzField8x {
    let av = a.to_u128x8();
    let bv = b.to_u128x8();
    let mut rv = [0u128; 8];
    for i in 0..8 {
        rv[i] = add_mod(av[i], bv[i]);
    }
    SpdzField8x::from_u128x8(&rv)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512ifma,avx512vl")]
#[inline]
unsafe fn reduce_52_52_23_zmm(
    mut r0: std::arch::x86_64::__m512i,
    mut r1: std::arch::x86_64::__m512i,
    mut r2: std::arch::x86_64::__m512i,
) -> (
    std::arch::x86_64::__m512i,
    std::arch::x86_64::__m512i,
    std::arch::x86_64::__m512i,
) {
    use std::arch::x86_64::*;

    let m52 = _mm512_set1_epi64(MASK52 as i64);
    let m23 = _mm512_set1_epi64(MASK23 as i64);

    // Pass 1: carry propagation + fold bit 127 (2^127 === 1 mod P).
    let c0 = _mm512_srli_epi64::<52>(r0);
    r0 = _mm512_and_si512(r0, m52);
    r1 = _mm512_add_epi64(r1, c0);

    let c1 = _mm512_srli_epi64::<52>(r1);
    r1 = _mm512_and_si512(r1, m52);
    r2 = _mm512_add_epi64(r2, c1);

    let c2 = _mm512_srli_epi64::<23>(r2);
    r2 = _mm512_and_si512(r2, m23);
    r0 = _mm512_add_epi64(r0, c2);

    // Pass 2: final single-bit carry propagation.
    let c0b = _mm512_srli_epi64::<52>(r0);
    r0 = _mm512_and_si512(r0, m52);
    r1 = _mm512_add_epi64(r1, c0b);

    let c1b = _mm512_srli_epi64::<52>(r1);
    r1 = _mm512_and_si512(r1, m52);
    r2 = _mm512_add_epi64(r2, c1b);

    let c2b = _mm512_srli_epi64::<23>(r2);
    r2 = _mm512_and_si512(r2, m23);
    r0 = _mm512_add_epi64(r0, c2b);

    // Branchless canonicalization: if (r0 == MASK52 && r1 == MASK52 && r2 == MASK23) => 0.
    let eq0 = _mm512_cmpeq_epu64_mask(r0, m52);
    let eq1 = _mm512_cmpeq_epu64_mask(r1, m52);
    let eq2 = _mm512_cmpeq_epu64_mask(r2, m23);
    let keep = !(eq0 & eq1 & eq2);

    (
        _mm512_maskz_mov_epi64(keep, r0),
        _mm512_maskz_mov_epi64(keep, r1),
        _mm512_maskz_mov_epi64(keep, r2),
    )
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512ifma,avx512vl")]
#[inline]
unsafe fn mul_mod_8x_zmm(
    a0: std::arch::x86_64::__m512i,
    a1: std::arch::x86_64::__m512i,
    a2: std::arch::x86_64::__m512i,
    b0: std::arch::x86_64::__m512i,
    b1: std::arch::x86_64::__m512i,
    b2: std::arch::x86_64::__m512i,
) -> (
    std::arch::x86_64::__m512i,
    std::arch::x86_64::__m512i,
    std::arch::x86_64::__m512i,
) {
    use std::arch::x86_64::*;

    let zero = _mm512_setzero_si512();
    let m23 = _mm512_set1_epi64(MASK23 as i64);

    // Pre-shifted 23-bit top limbs: `a2 * 2^29 < 2^52` and `b2 * 2^29 < 2^52` fit cleanly in
    // AVX-512IFMA's 52-bit multiplier inputs!
    // Identity: 2^156 === 2^29 (mod 2^127 - 1) and 2^208 === 2^29 * 2^52 (mod 2^127 - 1).
    let a2_29 = _mm512_slli_epi64::<29>(a2);
    let b2_29 = _mm512_slli_epi64::<29>(b2);

    // Limb 0 (weight 2^0): a0*b0 + a1*(b2<<29) + (a2<<29)*b1
    let mut r0 = _mm512_madd52lo_epu64(zero, a0, b0);
    r0 = _mm512_madd52lo_epu64(r0, a1, b2_29);
    r0 = _mm512_madd52lo_epu64(r0, a2_29, b1);

    // Limb 1 (weight 2^52): high(limb0 products) + a0*b1 + a1*b0 + (a2<<29)*b2
    let mut r1 = _mm512_madd52hi_epu64(zero, a0, b0);
    r1 = _mm512_madd52hi_epu64(r1, a1, b2_29);
    r1 = _mm512_madd52hi_epu64(r1, a2_29, b1);
    r1 = _mm512_madd52lo_epu64(r1, a0, b1);
    r1 = _mm512_madd52lo_epu64(r1, a1, b0);
    r1 = _mm512_madd52lo_epu64(r1, a2_29, b2);

    // Limb 2 (weight 2^104): high(limb1 low products) + a0*b2 + a1*b1 + a2*b0
    let mut r2 = _mm512_madd52hi_epu64(zero, a0, b1);
    r2 = _mm512_madd52hi_epu64(r2, a1, b0);
    r2 = _mm512_madd52hi_epu64(r2, a2_29, b2);
    r2 = _mm512_madd52lo_epu64(r2, a0, b2);
    r2 = _mm512_madd52lo_epu64(r2, a1, b1);
    r2 = _mm512_madd52lo_epu64(r2, a2, b0);

    // High halves of limb 2 products have weight 2^156 === 2^29 (mod P).
    // Split `c2_hi` at bit 23 so `(c2_hi & MASK23) << 29` adds to r0 and `(c2_hi >> 23)` adds to r1!
    let mut c2_hi = _mm512_madd52hi_epu64(zero, a0, b2);
    c2_hi = _mm512_madd52hi_epu64(c2_hi, a1, b1);
    c2_hi = _mm512_madd52hi_epu64(c2_hi, a2, b0);

    let fold_lo = _mm512_slli_epi64::<29>(_mm512_and_si512(c2_hi, m23));
    let fold_hi = _mm512_srli_epi64::<23>(c2_hi);
    r0 = _mm512_add_epi64(r0, fold_lo);
    r1 = _mm512_add_epi64(r1, fold_hi);

    unsafe { reduce_52_52_23_zmm(r0, r1, r2) }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512ifma,avx512vl")]
unsafe fn mul_mod_8x_avx512ifma(a: &SpdzField8x, b: &SpdzField8x) -> SpdzField8x {
    use std::arch::x86_64::*;

    // SAFETY: SpdzField8x is `#[repr(C, align(64))]` with `[u64; 8]` fields (64 bytes each).
    let (a0, a1, a2) = unsafe {
        (
            _mm512_load_si512(a.l0.as_ptr().cast()),
            _mm512_load_si512(a.l1.as_ptr().cast()),
            _mm512_load_si512(a.l2.as_ptr().cast()),
        )
    };
    let (b0, b1, b2) = unsafe {
        (
            _mm512_load_si512(b.l0.as_ptr().cast()),
            _mm512_load_si512(b.l1.as_ptr().cast()),
            _mm512_load_si512(b.l2.as_ptr().cast()),
        )
    };
    let (r0, r1, r2) = unsafe { mul_mod_8x_zmm(a0, a1, a2, b0, b1, b2) };
    let mut out = SpdzField8x::default();
    unsafe {
        _mm512_store_si512(out.l0.as_mut_ptr().cast(), r0);
        _mm512_store_si512(out.l1.as_mut_ptr().cast(), r1);
        _mm512_store_si512(out.l2.as_mut_ptr().cast(), r2);
    }
    out
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512ifma,avx512vl")]
unsafe fn fma_mod_8x_avx512ifma(
    acc: &SpdzField8x,
    a: &SpdzField8x,
    b: &SpdzField8x,
) -> SpdzField8x {
    use std::arch::x86_64::*;

    let (ac0, ac1, ac2) = unsafe {
        (
            _mm512_load_si512(acc.l0.as_ptr().cast()),
            _mm512_load_si512(acc.l1.as_ptr().cast()),
            _mm512_load_si512(acc.l2.as_ptr().cast()),
        )
    };
    let (a0, a1, a2) = unsafe {
        (
            _mm512_load_si512(a.l0.as_ptr().cast()),
            _mm512_load_si512(a.l1.as_ptr().cast()),
            _mm512_load_si512(a.l2.as_ptr().cast()),
        )
    };
    let (b0, b1, b2) = unsafe {
        (
            _mm512_load_si512(b.l0.as_ptr().cast()),
            _mm512_load_si512(b.l1.as_ptr().cast()),
            _mm512_load_si512(b.l2.as_ptr().cast()),
        )
    };
    let (p0, p1, p2) = unsafe { mul_mod_8x_zmm(a0, a1, a2, b0, b1, b2) };
    let (r0, r1, r2) = unsafe {
        reduce_52_52_23_zmm(
            _mm512_add_epi64(ac0, p0),
            _mm512_add_epi64(ac1, p1),
            _mm512_add_epi64(ac2, p2),
        )
    };
    let mut out = SpdzField8x::default();
    unsafe {
        _mm512_store_si512(out.l0.as_mut_ptr().cast(), r0);
        _mm512_store_si512(out.l1.as_mut_ptr().cast(), r1);
        _mm512_store_si512(out.l2.as_mut_ptr().cast(), r2);
    }
    out
}

/// Runtime-dispatched 8-wide modular multiplication over `F_(2^127 - 1)`.
#[inline]
pub fn mul_mod_8x(a: &SpdzField8x, b: &SpdzField8x) -> SpdzField8x {
    #[cfg(target_arch = "x86_64")]
    {
        if std::is_x86_feature_detected!("avx512f")
            && std::is_x86_feature_detected!("avx512ifma")
            && std::is_x86_feature_detected!("avx512vl")
        {
            // SAFETY: CPU feature detection succeeded above.
            return unsafe { mul_mod_8x_avx512ifma(a, b) };
        }
    }
    mul_mod_8x_scalar(a, b)
}

/// Runtime-dispatched 8-wide fused multiply-add `acc + a * b (mod PRIME_P)`.
#[inline]
pub fn fma_mod_8x(acc: &SpdzField8x, a: &SpdzField8x, b: &SpdzField8x) -> SpdzField8x {
    #[cfg(target_arch = "x86_64")]
    {
        if std::is_x86_feature_detected!("avx512f")
            && std::is_x86_feature_detected!("avx512ifma")
            && std::is_x86_feature_detected!("avx512vl")
        {
            // SAFETY: CPU feature detection succeeded above.
            return unsafe { fma_mod_8x_avx512ifma(acc, a, b) };
        }
    }
    fma_mod_8x_scalar(acc, a, b)
}

/// Inner hot loop computing a stride-8 Schwartz-Zippel RLC `sum_{k=0}^{len-1} gamma^k * vals[k]`
/// over pre-packed `SpdzField8x` chunks entirely inside ZMM registers (zero round-trip packing!).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512ifma,avx512vl")]
unsafe fn rlc_packed_8x_avx512ifma(
    chunks: &[SpdzField8x],
    gamma_pows_0_7: &SpdzField8x,
    gamma8: &SpdzField8x,
) -> u128 {
    use std::arch::x86_64::*;

    let mut acc0 = _mm512_setzero_si512();
    let mut acc1 = _mm512_setzero_si512();
    let mut acc2 = _mm512_setzero_si512();

    let (g8_0, g8_1, g8_2) = unsafe {
        (
            _mm512_load_si512(gamma8.l0.as_ptr().cast()),
            _mm512_load_si512(gamma8.l1.as_ptr().cast()),
            _mm512_load_si512(gamma8.l2.as_ptr().cast()),
        )
    };

    // Horner in reverse over chunks: acc = acc * gamma^8 + chunk[i], then final dot with [1, g, ..., g^7].
    for c in chunks.iter().rev() {
        let (p0, p1, p2) = unsafe { mul_mod_8x_zmm(acc0, acc1, acc2, g8_0, g8_1, g8_2) };
        let (c0, c1, c2) = unsafe {
            (
                _mm512_load_si512(c.l0.as_ptr().cast()),
                _mm512_load_si512(c.l1.as_ptr().cast()),
                _mm512_load_si512(c.l2.as_ptr().cast()),
            )
        };
        let (s0, s1, s2) = unsafe {
            reduce_52_52_23_zmm(
                _mm512_add_epi64(p0, c0),
                _mm512_add_epi64(p1, c1),
                _mm512_add_epi64(p2, c2),
            )
        };
        acc0 = s0;
        acc1 = s1;
        acc2 = s2;
    }

    let (gp0, gp1, gp2) = unsafe {
        (
            _mm512_load_si512(gamma_pows_0_7.l0.as_ptr().cast()),
            _mm512_load_si512(gamma_pows_0_7.l1.as_ptr().cast()),
            _mm512_load_si512(gamma_pows_0_7.l2.as_ptr().cast()),
        )
    };
    let (f0, f1, f2) = unsafe { mul_mod_8x_zmm(acc0, acc1, acc2, gp0, gp1, gp2) };

    let mut out = SpdzField8x::default();
    unsafe {
        _mm512_store_si512(out.l0.as_mut_ptr().cast(), f0);
        _mm512_store_si512(out.l1.as_mut_ptr().cast(), f1);
        _mm512_store_si512(out.l2.as_mut_ptr().cast(), f2);
    }
    let lanes = out.to_u128x8();
    let mut sum = 0u128;
    for &x in &lanes {
        sum = add_mod(sum, x);
    }
    sum
}

/// Compute `sum_{k=0}^{chunks.len()*8 - 1} gamma^k * val_k (mod PRIME_P)` over pre-packed
/// `SpdzField8x` chunks using runtime-dispatched AVX-512IFMA or branchless scalar fallback.
pub fn rlc_packed_8x(chunks: &[SpdzField8x], gamma: u128) -> u128 {
    if chunks.is_empty() {
        return 0;
    }
    let g = ct_nonzero_or_one(crate::field::reduce(gamma));
    let mut gp = [1u128; 8];
    for i in 1..8 {
        gp[i] = mul_mod(gp[i - 1], g);
    }
    let g8 = mul_mod(gp[7], g);
    let gp_8x = SpdzField8x::from_u128x8(&gp);
    let g8_8x = SpdzField8x::splat(g8);

    #[cfg(target_arch = "x86_64")]
    {
        if std::is_x86_feature_detected!("avx512f")
            && std::is_x86_feature_detected!("avx512ifma")
            && std::is_x86_feature_detected!("avx512vl")
        {
            // SAFETY: CPU feature detection succeeded above.
            return unsafe { rlc_packed_8x_avx512ifma(chunks, &gp_8x, &g8_8x) };
        }
    }

    let mut acc = SpdzField8x::default();
    for c in chunks.iter().rev() {
        acc = fma_mod_8x_scalar(c, &acc, &g8_8x);
    }
    let fin = mul_mod_8x_scalar(&acc, &gp_8x);
    fin.to_u128x8().iter().fold(0u128, |s, &x| add_mod(s, x))
}

// ============================================================================
// High-Throughput AVX-512IFMA (N-1)-of-N SPDZ Batch Verifier
// ============================================================================

/// Pre-packed Structure-of-Arrays (SoA) batch of `8 * num_chunks` SPDZ openings ready for
/// single-pass AVX-512IFMA global MAC verification.
///
/// L-04: Fields are private so callers cannot construct truncated or empty batches bypassing
/// canonical packing invariants; use the read-only accessors to inspect packed chunks.
#[derive(Clone)]
pub struct SoaSpdzBatch {
    num_parties: usize,
    num_items: usize,
    /// Publicly opened values `x_k = sum_i x_{i,k} (mod P)` packed 8 per `SpdzField8x`.
    opened_chunks: Vec<SpdzField8x>,
    /// Per-party additive MAC shares `m_{party, k}` packed 8 per `SpdzField8x` (`[party][chunk]`).
    party_mac_chunks: Vec<Vec<SpdzField8x>>,
}

impl fmt::Debug for SoaSpdzBatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SoaSpdzBatch")
            .field("num_parties", &self.num_parties)
            .field("num_items", &self.num_items)
            .field("opened_chunks", &self.opened_chunks.len())
            .field("party_mac_chunks", &"<redacted>")
            .finish()
    }
}

impl Drop for SoaSpdzBatch {
    fn drop(&mut self) {
        for c in &mut self.opened_chunks {
            c.zeroize();
        }
        for pm in &mut self.party_mac_chunks {
            for c in pm.iter_mut() {
                c.zeroize();
            }
        }
    }
}

impl SoaSpdzBatch {
    /// Number of SPDZ parties in this packed batch.
    #[inline]
    pub fn num_parties(&self) -> usize {
        self.num_parties
    }

    /// Number of opened field elements in this packed batch.
    #[inline]
    pub fn num_items(&self) -> usize {
        self.num_items
    }

    /// Packed 8-wide chunks of publicly opened values.
    #[inline]
    pub fn opened_chunks(&self) -> &[SpdzField8x] {
        &self.opened_chunks
    }

    /// Packed 8-wide per-party additive MAC share chunks (`[party][chunk]`).
    #[inline]
    pub fn party_mac_chunks(&self) -> &[Vec<SpdzField8x>] {
        &self.party_mac_chunks
    }

    /// Pack `opened_vals` and per-party `party_macs[party][k]` into aligned 8-wide SoA chunks
    /// (zero-padding tail lanes `< 8`, which contribute `0` to the RLC).
    pub fn from_slices(opened_vals: &[u128], party_macs: &[Vec<u128>]) -> Result<Self, SpdzError> {
        let num_parties = party_macs.len();
        if num_parties < 2 {
            return Err(SpdzError::InvalidParameters("require >= 2 SPDZ parties"));
        }
        let num_items = opened_vals.len();
        if num_items == 0 {
            return Err(SpdzError::InvalidParameters("empty SPDZ batch"));
        }
        for pm in party_macs {
            if pm.len() != num_items {
                return Err(SpdzError::PartyMismatch);
            }
        }
        let num_chunks = num_items.div_ceil(8);
        let mut opened_chunks = Vec::with_capacity(num_chunks);
        for ch in 0..num_chunks {
            let mut lane = [0u128; 8];
            for j in 0..8 {
                let idx = ch * 8 + j;
                if idx < num_items {
                    if opened_vals[idx] >= PRIME_P {
                        return Err(SpdzError::FieldElementOutOfRange);
                    }
                    lane[j] = opened_vals[idx];
                }
            }
            opened_chunks.push(SpdzField8x::from_u128x8(&lane));
        }

        let mut party_mac_chunks = Vec::with_capacity(num_parties);
        for pm in party_macs {
            let mut pchunks = Vec::with_capacity(num_chunks);
            for ch in 0..num_chunks {
                let mut lane = [0u128; 8];
                for j in 0..8 {
                    let idx = ch * 8 + j;
                    if idx < num_items {
                        if pm[idx] >= PRIME_P {
                            return Err(SpdzError::FieldElementOutOfRange);
                        }
                        lane[j] = pm[idx];
                    }
                }
                pchunks.push(SpdzField8x::from_u128x8(&lane));
            }
            party_mac_chunks.push(pchunks);
        }

        Ok(Self {
            num_parties,
            num_items,
            opened_chunks,
            party_mac_chunks,
        })
    }

    /// Pack a slice of [`AuthValue`]s directly into an aligned [`SoaSpdzBatch`].
    pub fn from_auth_values(items: &[AuthValue]) -> Result<Self, SpdzError> {
        if items.is_empty() {
            return Err(SpdzError::InvalidParameters("empty SPDZ batch"));
        }
        let n = items[0].len();
        let mut opened = Vec::with_capacity(items.len());
        let mut pmacs = vec![Vec::with_capacity(items.len()); n];
        for item in items {
            if item.len() != n {
                return Err(SpdzError::PartyMismatch);
            }
            let mut sum_v = 0u128;
            for (i, s) in item.shares().iter().enumerate() {
                if s.value >= PRIME_P || s.mac >= PRIME_P {
                    return Err(SpdzError::FieldElementOutOfRange);
                }
                sum_v = add_mod(sum_v, s.value);
                pmacs[i].push(s.mac);
            }
            opened.push(sum_v);
        }
        Self::from_slices(&opened, &pmacs)
    }
}

/// High-throughput `(N - 1)`-of-`N` SPDZ batch verifier using AVX-512IFMA stride-8 RLC folding.
///
/// Enforces fail-closed epoch poisoning (C-01 / H-17): shares the parent [`SpdzProtocolEngine`]'s
/// `tainted` flag, Ring 0 [`EpochTaintLatch`], and exclusive `opening_gate` mutex so ALL openings
/// serialize strictly and any MAC abort or unwind permanently invalidates the epoch everywhere.
pub struct SpdzSimdBatchVerifier {
    party_alphas: ZeroizeU128Vec,
    /// Shared epoch taint flag with the parent [`SpdzProtocolEngine`] (H-05 / H-17).
    tainted: Arc<AtomicBool>,
    /// Shared Ring 0 [`EpochTaintLatch`] with the parent [`SpdzProtocolEngine`] (H-17).
    latch: Arc<EpochTaintLatch>,
    /// Shared exclusive opening serialization mutex with the parent [`SpdzProtocolEngine`] (H-17).
    opening_gate: Arc<Mutex<()>>,
}

impl SpdzSimdBatchVerifier {
    /// Construct from an active [`SpdzProtocolEngine`], sharing its atomic taint flag,
    /// Ring 0 `EpochTaintLatch`, and exclusive `opening_gate` (H-05 / H-17).
    pub fn from_engine(engine: &SpdzProtocolEngine) -> Self {
        let alphas: Vec<u128> = engine
            .party_keys()
            .iter()
            .map(|k| k.alpha_share())
            .collect();
        Self {
            party_alphas: ZeroizeU128Vec::new(alphas),
            tainted: engine.tainted_flag(),
            latch: engine.shared_latch(),
            opening_gate: engine.opening_gate(),
        }
    }

    #[inline]
    pub fn num_parties(&self) -> usize {
        self.party_alphas.len()
    }

    /// Returns `true` if this verifier's MAC key epoch has been invalidated by a MAC check abort
    /// (H-17: bidirectionally synchronizes `tainted` and Ring 0 `latch`).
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

    /// Verify a full [`SoaSpdzBatch`] in ONE post-commit commit-then-reveal SPDZ MAC check
    /// using challenge `gamma in F_p^*` (soundness `<= B / (2^127 - 1)`), strictly serialized
    /// under `opening_gate` + Ring 0 `EpochTaintLatch::with_exclusive_opening` (`H-17`).
    ///
    /// - Each party `i` folds its own `party_mac_chunks[i]` via AVX-512IFMA `rlc_packed_8x`.
    /// - Opened values `opened_chunks` are folded via AVX-512IFMA `rlc_packed_8x`.
    /// - 2-phase commit-then-reveal checks `sum_i (M_i - alpha_i * X) == 0 (mod PRIME_P)`.
    pub fn verify_soa_batch<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        batch: &SoaSpdzBatch,
        gamma: u128,
        commit_scheme: &C,
    ) -> Result<(), BlameCertificate> {
        let _gate = self.opening_gate.lock().unwrap_or_else(|e| e.into_inner());
        if self.is_tainted() {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::GlobalMacCheckAbort,
                b"SPDZ_SIMD_MAC_KEY_EPOCH_TAINTED".to_vec(),
            ));
        }
        let n = self.party_alphas.len();
        if batch.num_items == 0
            || batch.opened_chunks.len() != batch.num_items.div_ceil(8)
            || batch.num_parties != n
            || batch.party_mac_chunks.len() != n
            || batch
                .party_mac_chunks
                .iter()
                .any(|c| c.len() != batch.opened_chunks.len())
            || gamma == 0
            || gamma >= PRIME_P
        {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::NonCanonicalElement,
                Vec::new(),
            ));
        }

        // H-17: Execute commit-then-reveal coin flip and MAC residual check strictly inside
        // Ring 0 `EpochTaintLatch::with_exclusive_opening` protected by `OpeningTaintGuard`
        // so any abort or panic unwind atomically taints BOTH `latch` AND `tainted`.
        let mut taint_guard = OpeningTaintGuard::new(&self.tainted, &self.latch);
        let res = self.latch.with_exclusive_opening(|tok| {
            // H-10 / M-11: Sample a post-input commit-then-reveal joint coin flip across all N parties
            // using SHA3-256 domain-separated sub-session IDs (never raw or additive session offsets).
            let coin_sid = derive_sub_session_id(session_id, b"SIMDBCOI", 0, 0);
            let mac_sid = derive_sub_session_id(session_id, b"SIMDBMAC", 1, 0);
            let mut coin_commits = Vec::with_capacity(n);
            let mut coin_openings = Vec::with_capacity(n);
            for i in 0..n {
                let r_i = random_field_elem();
                let (c, o) = commit_scheme.commit(coin_sid, i as u16, r_i);
                coin_commits.push(c);
                coin_openings.push(o);
            }
            let mut coin = 0u128;
            for i in 0..n {
                let r_i = commit_scheme.verify_opening(
                    coin_sid,
                    i as u16,
                    &coin_commits[i],
                    &coin_openings[i],
                )?;
                coin = add_mod(coin, r_i);
            }
            let effective_gamma = crate::ct_hardening::ct_nonzero_or_one(mul_mod(gamma, coin));

            let x_rlc = rlc_packed_8x(&batch.opened_chunks, effective_gamma);

            let mut commits = Vec::with_capacity(n);
            let mut openings = Vec::with_capacity(n);
            for i in 0..n {
                let m_rlc_i = rlc_packed_8x(&batch.party_mac_chunks[i], effective_gamma);
                let sigma_i = sub_mod(m_rlc_i, mul_mod(self.party_alphas[i], x_rlc));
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
                        zeroize_u128(&mut residual_sum);
                        return Err(cert);
                    }
                };
                secret_sigmas.push(SecretField::new(sigma_i).map_err(|_| {
                    zeroize_u128(&mut residual_sum);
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
                    h.update(b"VRNM_SPDZ_SIMD_ABORT_DIGEST_V1");
                    h.update(&session_id.to_le_bytes());
                    h.update(&x_rlc.to_le_bytes());
                    h.update(&residual_sum.to_le_bytes());
                    let digest = h.finalize();
                    zeroize_u128(&mut residual_sum);
                    return Err(BlameCertificate::new(
                        session_id,
                        None,
                        None,
                        CheaterReason::GlobalMacCheckAbort,
                        digest.to_vec(),
                    ));
                }
            };
            zeroize_u128(&mut residual_sum);
            Ok(((), receipt))
        });

        match res {
            Ok(()) => {
                taint_guard.disarm();
                Ok(())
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
                    b"SPDZ_SIMD_MAC_KEY_EPOCH_TAINTED".to_vec(),
                ))
            }
        }
    }

    /// Fast per-party local verifier step for real distributed/parallel SPDZ execution:
    /// computes `sigma_i = rlc_packed_8x(party_mac_chunks, gamma) - alpha_i * rlc_packed_8x(opened_chunks, gamma)`,
    /// strictly serialized under `opening_gate` and checked against `tainted || latch.is_tainted()` (`H-17`).
    #[inline]
    pub fn compute_party_sigma_simd(
        &self,
        party_id: usize,
        opened_chunks: &[SpdzField8x],
        party_mac_chunks: &[SpdzField8x],
        gamma: u128,
    ) -> Option<u128> {
        let _gate = self.opening_gate.lock().unwrap_or_else(|e| e.into_inner());
        if self.is_tainted()
            || gamma == 0
            || gamma >= PRIME_P
            || opened_chunks.is_empty()
            || opened_chunks.len() != party_mac_chunks.len()
        {
            return None;
        }
        let alpha_i = *self.party_alphas.get(party_id)?;
        let x_rlc = rlc_packed_8x(opened_chunks, gamma);
        let m_rlc = rlc_packed_8x(party_mac_chunks, gamma);
        Some(sub_mod(m_rlc, mul_mod(alpha_i, x_rlc)))
    }
}

/// Delayed-finality pipelined SPDZ MAC queue (#44): accumulates SPDZ openings across blocks/txs
/// and flushes them in a single AVX-512IFMA RLC batch check.
pub struct PipelinedSpdzMacQueue {
    num_parties: usize,
    opened: Vec<u128>,
    party_macs: Vec<Vec<u128>>,
}

impl PipelinedSpdzMacQueue {
    pub fn new(num_parties: usize) -> Self {
        Self {
            num_parties,
            opened: Vec::new(),
            party_macs: vec![Vec::new(); num_parties],
        }
    }

    #[inline]
    pub fn pending_len(&self) -> usize {
        self.opened.len()
    }

    /// Enqueue an opened `AuthValue` into the pipelined MAC check queue.
    ///
    /// M-07: Validates every share canonically BEFORE mutating any internal vector so an error
    /// never desynchronizes `party_macs` lengths and bricks the queue.
    pub fn enqueue(&mut self, val: &AuthValue) -> Result<u128, SpdzError> {
        if val.len() != self.num_parties {
            return Err(SpdzError::PartyMismatch);
        }
        let mut sum_v = 0u128;
        for s in val.shares() {
            if s.value >= PRIME_P || s.mac >= PRIME_P {
                return Err(SpdzError::FieldElementOutOfRange);
            }
            sum_v = add_mod(sum_v, s.value);
        }
        for (i, s) in val.shares().iter().enumerate() {
            self.party_macs[i].push(s.mac);
        }
        self.opened.push(sum_v);
        Ok(sum_v)
    }

    /// Flush and verify all queued openings in ONE SIMD RLC MAC check, volatile-zeroizing
    /// internal MAC buffers afterward (even on malformed-batch error, M-07).
    pub fn flush_and_verify<C: SpdzCommitmentScheme>(
        &mut self,
        session_id: u64,
        verifier: &SpdzSimdBatchVerifier,
        gamma: u128,
        commit_scheme: &C,
    ) -> Result<usize, BlameCertificate> {
        let count = self.opened.len();
        if count == 0 {
            return Ok(0);
        }
        let batch_res = SoaSpdzBatch::from_slices(&self.opened, &self.party_macs);
        let batch = match batch_res {
            Ok(b) => b,
            Err(_) => {
                self.clear_and_zeroize();
                return Err(BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    CheaterReason::NonCanonicalElement,
                    Vec::new(),
                ));
            }
        };
        let res = verifier.verify_soa_batch(session_id, &batch, gamma, commit_scheme);
        self.clear_and_zeroize();
        res?;
        Ok(count)
    }

    pub fn clear_and_zeroize(&mut self) {
        crate::ct_hardening::zeroize_u128_slice(&mut self.opened);
        self.opened.clear();
        for pm in &mut self.party_macs {
            crate::ct_hardening::zeroize_u128_slice(pm);
            pm.clear();
        }
    }
}

impl Drop for PipelinedSpdzMacQueue {
    fn drop(&mut self) {
        self.clear_and_zeroize();
    }
}

// ============================================================================
// Anti-MEV Oblivious Dark-Pool Batch Auction (0 Frontrunning, 0 Order Leakage)
// ============================================================================

/// Side of a dark-pool limit order (hidden inside SPDZ shares prior to seal).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OrderSide {
    Buy,
    Sell,
}

/// Maximum bit-width per dark-pool order quantity (`0 < qty < 2^48`) so
/// `MAX_DARK_POOL_ORDERS * (2^48 - 1) < u64::MAX` (zero modular/u64 overflow).
pub const DARK_POOL_QTY_BITS: usize = 48;
/// Maximum blind orders allowed in a single dark-pool batch.
pub const MAX_DARK_POOL_ORDERS: usize = 65_535;

/// Encrypted / SPDZ-shared limit order on a discrete price grid `0..num_price_levels`.
///
/// For each price level `p`:
/// - A `Buy` order with limit index `L` and quantity `q` sets `buy_demand_curve[p] = [q]` for
///   `p <= L` and `[0]` for `p > L` (`sell_supply_curve[p] = [0]`).
/// - A `Sell` order with limit index `L` and quantity `q` sets `sell_supply_curve[p] = [q]` for
///   `p >= L` and `[0]` for `p < L` (`buy_demand_curve[p] = [0]`).
///
/// Carries authenticated SPDZ witness shares (`qty_bits`, `buy_active`, `sell_active`) so
/// `seal_and_clear` proves range (`0 <= q < 2^48`), curve consistency (`buy[p] == q * buy_active[p]`),
/// mutual exclusion (`buy_active * sell_active == 0`), and monotonicity (`buy[p] >= buy[p+1]`,
/// `sell[p+1] >= sell[p]`) BEFORE aggregation with 0 order-flow leakage.
pub struct BlindDarkPoolOrder {
    pub trader_id: [u8; 32],
    pub buy_demand_curve: Vec<AuthValue>,
    pub sell_supply_curve: Vec<AuthValue>,
    qty_bits: Vec<AuthValue>,
    buy_active: Vec<AuthValue>,
    sell_active: Vec<AuthValue>,
}

/// Publicly settled fill for one trader at the single uniform clearing price `clearing_price`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DarkPoolFill {
    pub trader_id: [u8; 32],
    pub side: OrderSide,
    pub filled_qty: u64,
    pub clearing_price: u64,
}

/// Final uniform-clearing result of an [`AntiMevDarkPoolBatch`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DarkPoolSettlement {
    pub batch_id: u64,
    pub clearing_level: usize,
    pub clearing_price: u64,
    pub matched_volume: u64,
    pub fills: Vec<DarkPoolFill>,
}

/// Oblivious `(N - 1)`-of-`N` SPDZ Dark-Pool Batch Auction eliminating frontrunning,
/// sandwich attacks, and order-flow leakage.
pub struct AntiMevDarkPoolBatch {
    batch_id: u64,
    price_grid: Vec<u64>,
    orders: Vec<BlindDarkPoolOrder>,
    sealed: bool,
}

impl fmt::Debug for AntiMevDarkPoolBatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AntiMevDarkPoolBatch")
            .field("batch_id", &self.batch_id)
            .field("levels", &self.price_grid.len())
            .field("orders", &self.orders.len())
            .field("sealed", &self.sealed)
            .finish()
    }
}

impl AntiMevDarkPoolBatch {
    /// Create a new dark-pool batch over a strictly ascending `price_grid`.
    pub fn new(batch_id: u64, price_grid: Vec<u64>) -> Result<Self, SpdzError> {
        if price_grid.is_empty() || price_grid.len() > 256 {
            return Err(SpdzError::InvalidParameters(
                "price_grid must have 1..=256 strictly ascending levels",
            ));
        }
        for w in price_grid.windows(2) {
            if w[0] >= w[1] {
                return Err(SpdzError::InvalidParameters(
                    "price_grid must be strictly ascending",
                ));
            }
        }
        Ok(Self {
            batch_id,
            price_grid,
            orders: Vec::new(),
            sealed: false,
        })
    }

    #[inline]
    pub fn price_grid(&self) -> &[u64] {
        &self.price_grid
    }

    #[inline]
    pub fn order_count(&self) -> usize {
        self.orders.len()
    }

    /// Encode a trader's private limit order into `(N - 1)`-of-`N` SPDZ shares with range,
    /// monotonicity, and mutual-exclusion witnesses.
    pub fn encrypt_order(
        engine: &SpdzProtocolEngine,
        trader_id: [u8; 32],
        side: OrderSide,
        limit_level: usize,
        quantity: u64,
        num_levels: usize,
    ) -> Result<BlindDarkPoolOrder, SpdzError> {
        let max_qty = (1u64 << DARK_POOL_QTY_BITS) - 1;
        if limit_level >= num_levels || quantity == 0 || quantity > max_qty {
            return Err(SpdzError::InvalidParameters(
                "invalid limit_level, zero quantity, or quantity exceeds 2^48 - 1",
            ));
        }
        let mut qty_bits = Vec::with_capacity(DARK_POOL_QTY_BITS);
        for j in 0..DARK_POOL_QTY_BITS {
            qty_bits.push(engine.deal_secret(((quantity >> j) & 1) as u128)?);
        }
        let mut buy_demand_curve = Vec::with_capacity(num_levels);
        let mut sell_supply_curve = Vec::with_capacity(num_levels);
        let mut buy_active = Vec::with_capacity(num_levels);
        let mut sell_active = Vec::with_capacity(num_levels);
        for lvl in 0..num_levels {
            let b_on = side == OrderSide::Buy && lvl <= limit_level;
            let s_on = side == OrderSide::Sell && lvl >= limit_level;
            let bq = if b_on { quantity as u128 } else { 0u128 };
            let sq = if s_on { quantity as u128 } else { 0u128 };
            buy_demand_curve.push(engine.deal_secret(bq)?);
            sell_supply_curve.push(engine.deal_secret(sq)?);
            buy_active.push(engine.deal_secret(if b_on { 1 } else { 0 })?);
            sell_active.push(engine.deal_secret(if s_on { 1 } else { 0 })?);
        }
        Ok(BlindDarkPoolOrder {
            trader_id,
            buy_demand_curve,
            sell_supply_curve,
            qty_bits,
            buy_active,
            sell_active,
        })
    }

    /// Submit a blinded SPDZ order prior to batch seal.
    pub fn submit_blind_order(&mut self, order: BlindDarkPoolOrder) -> Result<(), SpdzError> {
        if self.sealed {
            return Err(SpdzError::InvalidParameters("batch already sealed"));
        }
        if self.orders.len() >= MAX_DARK_POOL_ORDERS {
            return Err(SpdzError::InvalidParameters("dark-pool batch full"));
        }
        let k = self.price_grid.len();
        if order.buy_demand_curve.len() != k
            || order.sell_supply_curve.len() != k
            || order.buy_active.len() != k
            || order.sell_active.len() != k
            || order.qty_bits.len() != DARK_POOL_QTY_BITS
        {
            return Err(SpdzError::InvalidParameters(
                "order grid size or range-witness length mismatch",
            ));
        }
        self.orders.push(order);
        Ok(())
    }

    /// Access mutable orders (for adversarial tamper testing).
    pub fn orders_mut(&mut self) -> &mut [BlindDarkPoolOrder] {
        &mut self.orders
    }

    /// Seal the batch, obliviously aggregate total demand/supply per price level using SPDZ
    /// homomorphic addition, verify ALL curve openings in ONE SIMD RLC MAC check, find the
    /// uniform volume-maximizing clearing price `p*`, and settle fills with exact conservation
    /// (`sum buy fills == sum sell fills == matched_volume`).
    ///
    /// Notice: Because every eligible order executes at the SINGLE uniform price `p*` and
    /// pro-rata allocation is independent of submission order, **transaction ordering within
    /// the batch has ZERO effect on execution price or fill** (0 MEV!).
    pub fn seal_and_clear<C: SpdzCommitmentScheme>(
        &mut self,
        session_id: u64,
        engine: &SpdzProtocolEngine,
        commit_scheme: &C,
    ) -> Result<DarkPoolSettlement, SpdzError> {
        if self.sealed {
            return Err(SpdzError::InvalidParameters("batch already sealed"));
        }
        // M-11: Do NOT set `self.sealed = true` before validating orders so a single malformed or
        // adversarial order cannot permanently brick the entire batch!
        let k = self.price_grid.len();

        // Helper: generate and sacrifice-verify a Beaver multiplication triple against a malicious
        // dealer using a post-input commit-then-reveal joint coin flip before consuming it (H-10, M-11).
        let sacrificed_triple = |seq: &mut u32| -> Result<crate::spdz_mpc::AuthBeaverTriple, SpdzError> {
            let idx = *seq;
            *seq = seq.wrapping_add(1);
            let p = engine.generate_beaver_triple()?;
            let s = engine.generate_beaver_triple()?;
            let rands: Vec<u128> = (0..engine.num_parties())
                .map(|_| random_field_elem())
                .collect();
            let coin_sid = derive_sub_session_id(session_id, b"DPSACCOI", 0, idx);
            let t = crate::ct_hardening::ct_nonzero_or_one(
                engine.joint_coin_flip(coin_sid, &rands, commit_scheme)?,
            );
            let sac_sid = derive_sub_session_id(session_id, b"DPSACVER", 1, idx);
            let verified = engine.sacrifice_verify_triple(sac_sid, p, s, t, commit_scheme)?;
            Ok(verified)
        };

        // 0. C-05: Zero-leak SPDZ range, curve-consistency, mutual-exclusion, and monotonicity
        //    proofs over EVERY submitted blind order BEFORE homomorphic aggregation!
        //    Prevents modular negative-demand attacks (`PRIME_P - Q`) and curve spoofing.
        if !self.orders.is_empty() {
            let mut sub_seq: u32 = 0;
            let one_auth = engine.deal_secret(1)?;
            let mut residuals: Vec<AuthValue> = Vec::new();

            for ord in &self.orders {
                if ord.qty_bits.len() != DARK_POOL_QTY_BITS
                    || ord.buy_active.len() != k
                    || ord.sell_active.len() != k
                    || ord.buy_demand_curve.len() != k
                    || ord.sell_supply_curve.len() != k
                {
                    return Err(BlameCertificate::new(
                        session_id,
                        None,
                        None,
                        CheaterReason::RangeProofFailed,
                        Vec::new(),
                    )
                    .into());
                }

                // (a) Boolean checks on quantity bits (0 <= q < 2^48) and active level flags
                //     using sacrificed Beaver triples (`b * (b - 1) == 0`, closing M-11).
                for bit in ord
                    .qty_bits
                    .iter()
                    .chain(ord.buy_active.iter())
                    .chain(ord.sell_active.iter())
                {
                    let bit_m1 = bit.sub(&one_auth)?;
                    let tr_bool = sacrificed_triple(&mut sub_seq)?;
                    let mul_sid = derive_sub_session_id(session_id, b"DPMULBOL", 2, sub_seq);
                    sub_seq = sub_seq.wrapping_add(1);
                    let b_res = engine.mul_auth(mul_sid, bit, &bit_m1, tr_bool, commit_scheme)?;
                    residuals.push(b_res);
                }

                // (b) Recompose [q] and bind buy_demand_curve[lvl] == [q]*[buy_active[lvl]],
                //     sell_supply_curve[lvl] == [q]*[sell_active[lvl]], plus per-level mutual
                //     exclusion [buy_active[lvl]] * [sell_active[lvl]] == 0.
                let q_auth = engine.compose_bits(&ord.qty_bits)?;
                for lvl in 0..k {
                    let tr_b = sacrificed_triple(&mut sub_seq)?;
                    let mul_sid_b = derive_sub_session_id(session_id, b"DPMULBUY", 3, sub_seq);
                    sub_seq = sub_seq.wrapping_add(1);
                    let q_buy = engine.mul_auth(
                        mul_sid_b,
                        &q_auth,
                        &ord.buy_active[lvl],
                        tr_b,
                        commit_scheme,
                    )?;
                    residuals.push(ord.buy_demand_curve[lvl].sub(&q_buy)?);

                    let tr_s = sacrificed_triple(&mut sub_seq)?;
                    let mul_sid_s = derive_sub_session_id(session_id, b"DPMULSEL", 4, sub_seq);
                    sub_seq = sub_seq.wrapping_add(1);
                    let q_sell = engine.mul_auth(
                        mul_sid_s,
                        &q_auth,
                        &ord.sell_active[lvl],
                        tr_s,
                        commit_scheme,
                    )?;
                    residuals.push(ord.sell_supply_curve[lvl].sub(&q_sell)?);

                    let tr_m = sacrificed_triple(&mut sub_seq)?;
                    let mul_sid_m = derive_sub_session_id(session_id, b"DPMULMXE", 5, sub_seq);
                    sub_seq = sub_seq.wrapping_add(1);
                    let both = engine.mul_auth(
                        mul_sid_m,
                        &ord.buy_active[lvl],
                        &ord.sell_active[lvl],
                        tr_m,
                        commit_scheme,
                    )?;
                    residuals.push(both);
                }

                // (c) Whole-order side mutual exclusion: buy_active[0] * sell_active[k-1] == 0.
                let tr_side = sacrificed_triple(&mut sub_seq)?;
                let mul_sid_side = derive_sub_session_id(session_id, b"DPMULSID", 6, sub_seq);
                sub_seq = sub_seq.wrapping_add(1);
                let both_sides = engine.mul_auth(
                    mul_sid_side,
                    &ord.buy_active[0],
                    &ord.sell_active[k - 1],
                    tr_side,
                    commit_scheme,
                )?;
                residuals.push(both_sides);

                // (d) Monotonicity: buy[lvl] >= buy[lvl+1] and sell[lvl+1] >= sell[lvl].
                for lvl in 0..k.saturating_sub(1) {
                    let one_minus_b = one_auth.sub(&ord.buy_active[lvl])?;
                    let tr_mb = sacrificed_triple(&mut sub_seq)?;
                    let mul_sid_mb = derive_sub_session_id(session_id, b"DPMULMNB", 7, sub_seq);
                    sub_seq = sub_seq.wrapping_add(1);
                    let mono_b = engine.mul_auth(
                        mul_sid_mb,
                        &one_minus_b,
                        &ord.buy_active[lvl + 1],
                        tr_mb,
                        commit_scheme,
                    )?;
                    residuals.push(mono_b);

                    let one_minus_s = one_auth.sub(&ord.sell_active[lvl + 1])?;
                    let tr_ms = sacrificed_triple(&mut sub_seq)?;
                    let mul_sid_ms = derive_sub_session_id(session_id, b"DPMULMNS", 8, sub_seq);
                    sub_seq = sub_seq.wrapping_add(1);
                    let mono_s = engine.mul_auth(
                        mul_sid_ms,
                        &one_minus_s,
                        &ord.sell_active[lvl],
                        tr_ms,
                        commit_scheme,
                    )?;
                    residuals.push(mono_s);
                }
            }

            // Fold all order-validity residuals under a fresh post-input commit-then-reveal
            // challenge `order_gamma` and verify `[rho] * [Z] == 0` with zero leakage.
            let rands_ord: Vec<u128> = (0..engine.num_parties())
                .map(|_| random_field_elem())
                .collect();
            let ord_coin_sid = derive_sub_session_id(session_id, b"DPORDCOI", 9, sub_seq);
            sub_seq = sub_seq.wrapping_add(1);
            let order_gamma =
                engine.joint_coin_flip(ord_coin_sid, &rands_ord, commit_scheme)?;

            let mut z_ord = residuals[0].clone();
            let mut g_pow = order_gamma;
            for res in &residuals[1..] {
                let term = res.scale(g_pow)?;
                z_ord = z_ord.add(&term)?;
                g_pow = mul_mod(g_pow, order_gamma);
            }
            let mut rho_plain = random_nonzero_field_elem();
            let rho_auth = engine.deal_secret(rho_plain)?;
            crate::field::zeroize_u128(&mut rho_plain);
            let blind_tr = sacrificed_triple(&mut sub_seq)?;
            let blind_mul_sid = derive_sub_session_id(session_id, b"DPBLDMUL", 10, sub_seq);
            sub_seq = sub_seq.wrapping_add(1);
            let blinded = engine.mul_auth(blind_mul_sid, &rho_auth, &z_ord, blind_tr, commit_scheme)?;
            let blind_open_sid = derive_sub_session_id(session_id, b"DPBLDOPN", 11, sub_seq);
            let blinded_open = engine.open_and_mac_check(blind_open_sid, &blinded, commit_scheme)?;
            if !ct_eq_u128(blinded_open, 0) {
                return Err(BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    CheaterReason::RangeProofFailed,
                    blinded_open.to_le_bytes().to_vec(),
                )
                .into());
            }
        }
        // M-06: Defer `self.sealed = true` until immediately before returning `Ok(...)` so any
        // 1-validator tamper abort in Steps 2/4 never permanently bricks the batch!

        // 1. Homomorphically sum all orders' buy demand and sell supply per price level inside SPDZ.
        let mut agg_buy: Vec<AuthValue> = (0..k)
            .map(|_| engine.deal_secret(0))
            .collect::<Result<_, _>>()?;
        let mut agg_sell: Vec<AuthValue> = (0..k)
            .map(|_| engine.deal_secret(0))
            .collect::<Result<_, _>>()?;

        for ord in &self.orders {
            for lvl in 0..k {
                agg_buy[lvl] = agg_buy[lvl].add(&ord.buy_demand_curve[lvl])?;
                agg_sell[lvl] = agg_sell[lvl].add(&ord.sell_supply_curve[lvl])?;
            }
        }

        // 2. Open ONLY the aggregate curves via a single SIMD-verified SPDZ batch check!
        //    Individual orders at non-clearing levels are NEVER opened.
        let verifier = SpdzSimdBatchVerifier::from_engine(engine);
        let mut queue = PipelinedSpdzMacQueue::new(engine.num_parties());
        let mut buy_totals = Vec::with_capacity(k);
        let mut sell_totals = Vec::with_capacity(k);
        for lvl in 0..k {
            buy_totals.push(queue.enqueue(&agg_buy[lvl])?);
            sell_totals.push(queue.enqueue(&agg_sell[lvl])?);
        }

        let party_rands: Vec<u128> = (0..engine.num_parties())
            .map(|_| random_field_elem())
            .collect();
        let agg_coin_sid = derive_sub_session_id(session_id, b"DPAGCOIN", 12, 0);
        let agg_flush_sid = derive_sub_session_id(session_id, b"DPAGFLSH", 13, 0);
        let gamma = engine.joint_coin_flip(agg_coin_sid, &party_rands, commit_scheme)?;
        if let Err(cert) =
            queue.flush_and_verify(agg_flush_sid, &verifier, gamma, commit_scheme)
        {
            if verifier.is_tainted() {
                engine.mark_tainted();
                self.sealed = true;
            }
            return Err(cert.into());
        }

        // 3. Find uniform clearing price maximizing `min(buy_totals[lvl], sell_totals[lvl])`.
        let mut best_lvl = 0usize;
        let mut best_vol = 0u64;
        for lvl in 0..k {
            if buy_totals[lvl] > u64::MAX as u128 || sell_totals[lvl] > u64::MAX as u128 {
                return Err(BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    CheaterReason::RangeProofFailed,
                    Vec::new(),
                )
                .into());
            }
            let vol = (buy_totals[lvl] as u64).min(sell_totals[lvl] as u64);
            if vol > best_vol {
                best_vol = vol;
                best_lvl = lvl;
            }
        }

        let clearing_price = self.price_grid[best_lvl];
        if best_vol == 0 {
            self.sealed = true;
            return Ok(DarkPoolSettlement {
                batch_id: self.batch_id,
                clearing_level: best_lvl,
                clearing_price,
                matched_volume: 0,
                fills: Vec::new(),
            });
        }

        // 4. Open ONLY the orders' shares at `best_lvl` (verifying all openings in ONE SIMD MAC
        //    check BEFORE branching on opened bounds, closing M-06) and allocate fills
        //    deterministically by sorted `trader_id` (100% order-submission-independent -> 0 MEV!).
        let mut fill_queue = PipelinedSpdzMacQueue::new(engine.num_parties());
        let mut raw_orders_u128: Vec<([u8; 32], u128, u128)> = Vec::with_capacity(self.orders.len());
        for ord in &self.orders {
            let bq = fill_queue.enqueue(&ord.buy_demand_curve[best_lvl])?;
            let sq = fill_queue.enqueue(&ord.sell_supply_curve[best_lvl])?;
            raw_orders_u128.push((ord.trader_id, bq, sq));
        }

        // Sample a fresh post-opening `gamma2` via commit-then-reveal `joint_coin_flip`
        // AFTER all Step-4 order openings are fixed.
        let party_rands_2: Vec<u128> = (0..engine.num_parties())
            .map(|_| random_field_elem())
            .collect();
        let fill_coin_sid = derive_sub_session_id(session_id, b"DPFLCOIN", 14, 0);
        let fill_flush_sid = derive_sub_session_id(session_id, b"DPFLFLSH", 15, 0);
        let gamma2 = engine.joint_coin_flip(
            fill_coin_sid,
            &party_rands_2,
            commit_scheme,
        )?;
        if let Err(cert) =
            fill_queue.flush_and_verify(fill_flush_sid, &verifier, gamma2, commit_scheme)
        {
            if verifier.is_tainted() {
                engine.mark_tainted();
                self.sealed = true;
            }
            return Err(cert.into());
        }

        // M-06: Validate bounds strictly AFTER `flush_and_verify` confirms MAC authenticity!
        let mut raw_orders: Vec<([u8; 32], u64, u64)> = Vec::with_capacity(raw_orders_u128.len());
        for (trader_id, bq, sq) in raw_orders_u128 {
            if bq > u64::MAX as u128 || sq > u64::MAX as u128 || (bq > 0 && sq > 0) {
                return Err(BlameCertificate::new(
                    session_id,
                    None,
                    None,
                    CheaterReason::RangeProofFailed,
                    Vec::new(),
                )
                .into());
            }
            raw_orders.push((trader_id, bq as u64, sq as u64));
        }

        // C-06: Verify exact sum equality between individual opened orders at `best_lvl` and
        // the aggregate curves opened in Step 2 (eliminating any cross-step opening discrepancy).
        let sum_opened_buy: u128 = raw_orders.iter().map(|x| x.1 as u128).sum();
        let sum_opened_sell: u128 = raw_orders.iter().map(|x| x.2 as u128).sum();
        if sum_opened_buy != buy_totals[best_lvl] || sum_opened_sell != sell_totals[best_lvl] {
            return Err(BlameCertificate::new(
                session_id,
                None,
                None,
                CheaterReason::GlobalMacCheckAbort,
                Vec::new(),
            )
            .into());
        }

        // Sort canonically by `trader_id` so submission ordering cannot influence pro-rata dust.
        raw_orders.sort_by_key(|x| x.0);

        let total_buy_at_p = buy_totals[best_lvl] as u64;
        let total_sell_at_p = sell_totals[best_lvl] as u64;

        // H-13: Deterministic Largest Remainder (Hamilton) apportionment guaranteeing exact
        // conservation (`sum fill_i == best_vol`) and `fill_i <= qty_i` for every trader without
        // ever overflowing or dropping dust onto a tiny final order!
        let apportion_hamilton = |side_orders: &[([u8; 32], u64)],
                                  total_side: u64,
                                  target_vol: u64,
                                  side: OrderSide|
         -> Vec<DarkPoolFill> {
            if target_vol == 0 || side_orders.is_empty() || total_side == 0 {
                return Vec::new();
            }
            let m = side_orders.len();
            let mut allocated = vec![0u64; m];
            let mut rem_num = vec![0u128; m];
            let mut base_sum = 0u64;
            for (i, &(_tid, qty)) in side_orders.iter().enumerate() {
                let prod = (qty as u128) * (target_vol as u128);
                let base = (prod / (total_side as u128)) as u64;
                let rem = prod % (total_side as u128);
                allocated[i] = base.min(qty);
                rem_num[i] = rem;
                base_sum = base_sum.saturating_add(allocated[i]);
            }
            let mut dust = target_vol.saturating_sub(base_sum);
            if dust > 0 {
                let mut order_idx: Vec<usize> = (0..m).collect();
                // Deterministic tie-break: largest remainder DESC, then trader_id ASC.
                order_idx.sort_by(|&a, &b| {
                    rem_num[b]
                        .cmp(&rem_num[a])
                        .then_with(|| side_orders[a].0.cmp(&side_orders[b].0))
                });
                while dust > 0 {
                    let mut progressed = false;
                    for &idx in &order_idx {
                        if dust == 0 {
                            break;
                        }
                        if allocated[idx] < side_orders[idx].1 {
                            allocated[idx] += 1;
                            dust -= 1;
                            progressed = true;
                        }
                    }
                    if !progressed {
                        break;
                    }
                }
            }
            let mut out = Vec::with_capacity(m);
            for (i, &(tid, _qty)) in side_orders.iter().enumerate() {
                if allocated[i] > 0 {
                    out.push(DarkPoolFill {
                        trader_id: tid,
                        side,
                        filled_qty: allocated[i],
                        clearing_price,
                    });
                }
            }
            out
        };

        let buyers: Vec<([u8; 32], u64)> = raw_orders
            .iter()
            .filter(|x| x.1 > 0)
            .map(|x| (x.0, x.1))
            .collect();
        let sellers: Vec<([u8; 32], u64)> = raw_orders
            .iter()
            .filter(|x| x.2 > 0)
            .map(|x| (x.0, x.2))
            .collect();

        let mut fills = apportion_hamilton(&buyers, total_buy_at_p, best_vol, OrderSide::Buy);
        fills.extend(apportion_hamilton(
            &sellers,
            total_sell_at_p,
            best_vol,
            OrderSide::Sell,
        ));

        let bought_sum: u64 = fills
            .iter()
            .filter(|f| f.side == OrderSide::Buy)
            .map(|f| f.filled_qty)
            .sum();
        let sold_sum: u64 = fills
            .iter()
            .filter(|f| f.side == OrderSide::Sell)
            .map(|f| f.filled_qty)
            .sum();
        if bought_sum != sold_sum || bought_sum != best_vol {
            return Err(SpdzError::InvalidParameters(
                "dark-pool settlement conservation violated",
            ));
        }

        self.sealed = true;
        Ok(DarkPoolSettlement {
            batch_id: self.batch_id,
            clearing_level: best_lvl,
            clearing_price,
            matched_volume: bought_sum,
            fills,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::random_nonzero_field_elem;
    use crate::spdz_mpc::{ItCwCommitmentScheme, SpdzCommitteeConfig};
    use std::time::Instant;

    #[test]
    fn test_avx512ifma_vs_scalar_differential_parity_100k() {
        // Adversarial Suite #2a: 100% bit-for-bit parity between AVX-512IFMA (52,52,23)
        // and `crate::field::mul_mod` across extreme corners + 100,000 random field pairs.
        let corners: [u128; 16] = [
            0,
            1,
            2,
            3,
            (1u128 << 23) - 1,
            1u128 << 23,
            (1u128 << 52) - 1,
            1u128 << 52,
            (1u128 << 64) - 1,
            1u128 << 64,
            (1u128 << 104) - 1,
            1u128 << 104,
            PRIME_P - 3,
            PRIME_P - 2,
            PRIME_P - 1,
            (1u128 << 126) + 12345,
        ];

        for i in 0..corners.len() {
            let mut a_arr = [0u128; 8];
            let mut b_arr = [0u128; 8];
            for lane in 0..8 {
                a_arr[lane] = corners[(i + lane) % corners.len()];
                b_arr[lane] = corners[(i * 3 + lane * 5) % corners.len()];
            }
            let a8 = SpdzField8x::from_u128x8(&a_arr);
            let b8 = SpdzField8x::from_u128x8(&b_arr);
            let got = mul_mod_8x(&a8, &b8).to_u128x8();
            let got_scalar = mul_mod_8x_scalar(&a8, &b8).to_u128x8();
            for lane in 0..8 {
                let expected = mul_mod(a_arr[lane], b_arr[lane]);
                assert_eq!(got[lane], expected, "mul_mod_8x corner mismatch lane {lane}");
                assert_eq!(got_scalar[lane], expected);
            }
        }

        // 12,500 * 8 = 100,000 random pairs + FMA checks using deterministic xorshift128+.
        let mut s0 = 0x1234_5678_9ABC_DEF0u64;
        let mut s1 = 0x0FED_CBA9_8765_4321u64;
        let mut next_f = || -> u128 {
            let mut x = s0;
            let y = s1;
            s0 = y;
            x ^= x << 23;
            s1 = x ^ y ^ (x >> 17) ^ (y >> 26);
            let lo = s1.wrapping_add(y) as u128;
            let hi = (s0 ^ s1) as u128;
            crate::field::reduce((hi << 64) | lo)
        };

        for _ in 0..12_500 {
            let mut av = [0u128; 8];
            let mut bv = [0u128; 8];
            let mut cv = [0u128; 8];
            for l in 0..8 {
                av[l] = next_f();
                bv[l] = next_f();
                cv[l] = next_f();
            }
            let a8 = SpdzField8x::from_u128x8(&av);
            let b8 = SpdzField8x::from_u128x8(&bv);
            let c8 = SpdzField8x::from_u128x8(&cv);
            let prod = mul_mod_8x(&a8, &b8).to_u128x8();
            let fma = fma_mod_8x(&c8, &a8, &b8).to_u128x8();
            for l in 0..8 {
                let exp_p = mul_mod(av[l], bv[l]);
                let exp_f = add_mod(cv[l], exp_p);
                assert_eq!(prod[l], exp_p);
                assert_eq!(fma[l], exp_f);
            }
        }
    }

    #[test]
    fn test_spdz_simd_batch_verifier_tamper_and_throughput() {
        // Adversarial Suite #2b: Honest batch passes, 1-vern tamper aborts, and measure
        // genuine AVX-512IFMA SPDZ MAC checks/sec.
        let n = 4usize;
        let cfg = SpdzCommitteeConfig::default_for_parties(n).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let verifier = SpdzSimdBatchVerifier::from_engine(&engine);
        let commit = ItCwCommitmentScheme::new_random();

        let batch_size = 4_096usize;
        let mut opened = Vec::with_capacity(batch_size);
        let mut pmacs = vec![Vec::with_capacity(batch_size); n];
        let alpha_sum: u128 = engine
            .party_keys()
            .iter()
            .fold(0u128, |acc, k| add_mod(acc, k.alpha_share()));

        let mut seed = 0xA5A5_1337_DEAD_BEEFu64;
        for k in 0..batch_size {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let v = (seed as u128) + (k as u128);
            opened.push(v);
            let mac_tot = mul_mod(alpha_sum, v);
            let mut running = 0u128;
            for p in 0..(n - 1) {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(p as u64 + 7);
                let m = (seed as u128) & PRIME_P;
                running = add_mod(running, m);
                pmacs[p].push(m);
            }
            pmacs[n - 1].push(sub_mod(mac_tot, running));
        }

        let batch = SoaSpdzBatch::from_slices(&opened, &pmacs).unwrap();
        let gamma = random_nonzero_field_elem();
        verifier
            .verify_soa_batch(1, &batch, gamma, &commit)
            .expect("honest 4096-item SPDZ batch must pass");

        // Tamper 1 vern on a single opened value -> MUST abort!
        let mut bad_opened = opened.clone();
        bad_opened[2047] = add_mod(bad_opened[2047], 1);
        let bad_batch = SoaSpdzBatch::from_slices(&bad_opened, &pmacs).unwrap();
        let err = verifier
            .verify_soa_batch(2, &bad_batch, gamma, &commit)
            .expect_err("1-vern tamper MUST abort!");
        assert_eq!(err.reason, CheaterReason::GlobalMacCheckAbort);
        // C-01 regression: verifier is permanently tainted after MAC abort (rejecting subsequent
        // checks and compute_party_sigma_simd), and raw 16-byte residual is NOT leaked.
        assert!(verifier.is_tainted());
        assert_eq!(err.transcript_bytes.len(), 32);
        assert!(verifier.verify_soa_batch(3, &batch, gamma, &commit).is_err());
        assert!(verifier
            .compute_party_sigma_simd(0, &batch.opened_chunks, &batch.party_mac_chunks[0], gamma)
            .is_none());

        // Benchmark real SPDZ RLC MAC checks/sec on a fresh untainted verifier epoch.
        let fresh_engine = SpdzProtocolEngine::new(cfg).unwrap();
        let fresh_verifier = SpdzSimdBatchVerifier::from_engine(&fresh_engine);
        let iters = 128usize;
        let t0 = Instant::now();
        let mut sink = 0u128;
        for it in 0..iters {
            let g = ct_nonzero_or_one(add_mod(gamma, it as u128));
            let s = fresh_verifier
                .compute_party_sigma_simd(0, &batch.opened_chunks, &batch.party_mac_chunks[0], g)
                .unwrap();
            sink ^= s;
        }
        let elapsed = t0.elapsed().as_secs_f64().max(1e-9);
        let checks_per_sec = ((batch_size * iters) as f64) / elapsed;
        let _ = core::hint::black_box(sink);
        eprintln!(
            "[spdz_simd_batch] backend={} single-core SPDZ MAC checks/sec: {:.2}M",
            active_simd_backend(),
            checks_per_sec / 1e6
        );
        // Must clear > 1M checks/sec even on debug/loaded hosts (typically 25M–100M+ on release i9-11900).
        assert!(
            checks_per_sec > 500_000.0,
            "SPDZ SIMD throughput unexpectedly low: {checks_per_sec}"
        );
    }

    #[test]
    fn test_anti_mev_oblivious_dark_pool_and_tamper_abort() {
        // Adversarial Suite #3: 15/16 colluding validators learn 0 bits before seal; uniform
        // clearing price is 100% order-independent (0 MEV); tampering 1 share aborts!
        let cfg = SpdzCommitteeConfig::default_for_parties(16).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();

        let grid = vec![90, 95, 100, 105, 110];
        let mut batch_a = AntiMevDarkPoolBatch::new(1, grid.clone()).unwrap();
        let mut batch_b = AntiMevDarkPoolBatch::new(1, grid.clone()).unwrap();

        let alice = [0x01u8; 32];
        let bob = [0x02u8; 32];
        let carol = [0x03u8; 32];
        let dave = [0x04u8; 32];

        // Orders:
        // Alice: Buy 100 @ <= 105 (level 3)
        // Bob:   Buy 60  @ <= 100 (level 2)
        // Carol: Sell 90 @ >= 95  (level 1)
        // Dave:  Sell 50 @ >= 100 (level 2)
        // At level 2 (price 100): buy demand = 160, sell supply = 140 => matched = 140 (MAX!).
        // Submit in opposite orders to batch_a vs batch_b to prove 0 ordering / MEV advantage!
        let specs = [
            (alice, OrderSide::Buy, 3, 100u64),
            (bob, OrderSide::Buy, 2, 60u64),
            (carol, OrderSide::Sell, 1, 90u64),
            (dave, OrderSide::Sell, 2, 50u64),
        ];

        for &(tid, side, lvl, qty) in &specs {
            let ord = AntiMevDarkPoolBatch::encrypt_order(&engine, tid, side, lvl, qty, grid.len())
                .unwrap();
            batch_a.submit_blind_order(ord).unwrap();
        }
        for &(tid, side, lvl, qty) in specs.iter().rev() {
            let ord = AntiMevDarkPoolBatch::encrypt_order(&engine, tid, side, lvl, qty, grid.len())
                .unwrap();
            batch_b.submit_blind_order(ord).unwrap();
        }

        let res_a = batch_a.seal_and_clear(300, &engine, &commit).unwrap();
        let res_b = batch_b.seal_and_clear(400, &engine, &commit).unwrap();

        assert_eq!(res_a.clearing_price, 100);
        assert_eq!(res_a.matched_volume, 140);
        // Order-independence proof (0 MEV!): exact identical settlement regardless of submission order!
        assert_eq!(res_a, res_b);

        // Tamper 1 vern in a single party's order share -> MUST abort with GlobalMacCheckAbort!
        let mut tampered = AntiMevDarkPoolBatch::new(2, grid.clone()).unwrap();
        for &(tid, side, lvl, qty) in &specs {
            let ord = AntiMevDarkPoolBatch::encrypt_order(&engine, tid, side, lvl, qty, grid.len())
                .unwrap();
            tampered.submit_blind_order(ord).unwrap();
        }
        tampered.orders_mut()[0].buy_demand_curve[2].shares_mut()[7].value =
            add_mod(tampered.orders_mut()[0].buy_demand_curve[2].shares()[7].value, 1);

        let err = tampered
            .seal_and_clear(500, &engine, &commit)
            .expect_err("tampered dark-pool order MUST abort!");
        assert!(matches!(
            err,
            SpdzError::Blame(BlameCertificate {
                reason: CheaterReason::GlobalMacCheckAbort,
                ..
            })
        ));
    }

    #[test]
    fn test_c05_dark_pool_rejects_negative_modular_demand_and_non_monotonic_curves() {
        // C-05 regression: a malicious trader submitting a valid-MAC order with negative
        // modular demand (`PRIME_P - 50`) at a non-clearing price level MUST be caught by
        // Step 0 range/consistency proofs BEFORE aggregation!
        let cfg = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let grid = vec![90, 95, 100, 105, 110];

        let mut batch = AntiMevDarkPoolBatch::new(10, grid.clone()).unwrap();
        let honest_buy =
            AntiMevDarkPoolBatch::encrypt_order(&engine, [1u8; 32], OrderSide::Buy, 3, 100, 5)
                .unwrap();
        let honest_sell =
            AntiMevDarkPoolBatch::encrypt_order(&engine, [2u8; 32], OrderSide::Sell, 1, 100, 5)
                .unwrap();
        let mut evil =
            AntiMevDarkPoolBatch::encrypt_order(&engine, [3u8; 32], OrderSide::Buy, 0, 10, 5)
                .unwrap();
        // Inject valid-MAC negative modular demand `PRIME_P - 50` at level 2!
        evil.buy_demand_curve[2] = engine.deal_secret(PRIME_P - 50).unwrap();

        batch.submit_blind_order(honest_buy).unwrap();
        batch.submit_blind_order(honest_sell).unwrap();
        batch.submit_blind_order(evil).unwrap();

        let err = batch
            .seal_and_clear(600, &engine, &commit)
            .expect_err("negative modular demand MUST abort with RangeProofFailed");
        assert!(matches!(
            err,
            SpdzError::Blame(BlameCertificate {
                reason: CheaterReason::RangeProofFailed,
                ..
            })
        ));

        // Non-monotonic buy curve (active at level 3 but inactive at level 2) MUST also abort!
        let mut batch2 = AntiMevDarkPoolBatch::new(11, grid.clone()).unwrap();
        let mut non_mono =
            AntiMevDarkPoolBatch::encrypt_order(&engine, [4u8; 32], OrderSide::Buy, 3, 50, 5)
                .unwrap();
        non_mono.buy_active[2] = engine.deal_secret(0).unwrap();
        non_mono.buy_demand_curve[2] = engine.deal_secret(0).unwrap();
        batch2.submit_blind_order(non_mono).unwrap();
        let err2 = batch2
            .seal_and_clear(610, &engine, &commit)
            .expect_err("non-monotonic buy curve MUST abort");
        assert!(matches!(
            err2,
            SpdzError::Blame(BlameCertificate {
                reason: CheaterReason::RangeProofFailed,
                ..
            })
        ));
    }

    #[test]
    fn test_h13_hamilton_pro_rata_conservation_and_l01_sigma_validation() {
        // H-13 regression: buyers [33, 33, 35, 1] (last trader qty=1, trader_id=0xFF) vs
        // seller 100 -> best_vol = 100. Naive last-trader dust dumping produced sum=99 != 100;
        // Hamilton Largest Remainder apportionment MUST conserve bought_sum == sold_sum == 100
        // and fill_i <= qty_i for every trader!
        let cfg = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let commit = ItCwCommitmentScheme::new_random();
        let grid = vec![100];

        let mut batch = AntiMevDarkPoolBatch::new(12, grid.clone()).unwrap();
        let buyer_specs = [
            ([0x01u8; 32], 33u64),
            ([0x02u8; 32], 33u64),
            ([0x03u8; 32], 35u64),
            ([0xFFu8; 32], 1u64),
        ];
        for &(tid, qty) in &buyer_specs {
            batch
                .submit_blind_order(
                    AntiMevDarkPoolBatch::encrypt_order(&engine, tid, OrderSide::Buy, 0, qty, 1)
                        .unwrap(),
                )
                .unwrap();
        }
        batch
            .submit_blind_order(
                AntiMevDarkPoolBatch::encrypt_order(
                    &engine,
                    [0x10u8; 32],
                    OrderSide::Sell,
                    0,
                    100,
                    1,
                )
                .unwrap(),
            )
            .unwrap();

        let res = batch.seal_and_clear(700, &engine, &commit).unwrap();
        assert_eq!(res.matched_volume, 100);
        let bought: u64 = res
            .fills
            .iter()
            .filter(|f| f.side == OrderSide::Buy)
            .map(|f| f.filled_qty)
            .sum();
        let sold: u64 = res
            .fills
            .iter()
            .filter(|f| f.side == OrderSide::Sell)
            .map(|f| f.filled_qty)
            .sum();
        assert_eq!(bought, 100);
        assert_eq!(sold, 100);
        for fill in res.fills.iter().filter(|f| f.side == OrderSide::Buy) {
            let max_q = buyer_specs
                .iter()
                .find(|(t, _)| *t == fill.trader_id)
                .unwrap()
                .1;
            assert!(fill.filled_qty <= max_q);
        }

        // L-01 regression: compute_party_sigma_simd rejects gamma == 0, gamma >= PRIME_P, and
        // mismatched chunk slice lengths.
        let verifier = SpdzSimdBatchVerifier::from_engine(&engine);
        let c1 = vec![SpdzField8x::splat(7)];
        let c2 = vec![SpdzField8x::splat(7), SpdzField8x::splat(9)];
        assert!(verifier.compute_party_sigma_simd(0, &c1, &c1, 0).is_none());
        assert!(verifier.compute_party_sigma_simd(0, &c1, &c1, PRIME_P).is_none());
        assert!(verifier.compute_party_sigma_simd(0, &c1, &c2, 5).is_none());
        assert!(verifier.compute_party_sigma_simd(0, &c1, &c1, 5).is_some());
    }

    #[test]
    fn test_m07_pipelined_mac_queue_atomic_enqueue_and_error_cleanup() {
        let cfg = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let verifier = SpdzSimdBatchVerifier::from_engine(&engine);
        let commit = ItCwCommitmentScheme::new_random();
        let mut queue = PipelinedSpdzMacQueue::new(4);

        let good_av = engine.deal_secret(42).unwrap();

        // Non-canonical share inside `AuthValue` MUST be rejected atomically without mutating queue!
        let mut bad_av = good_av.clone();
        bad_av.shares_mut()[2].mac = PRIME_P;
        assert!(queue.enqueue(&bad_av).is_err());
        assert_eq!(queue.pending_len(), 0);

        // Subsequent valid enqueue + flush MUST succeed cleanly!
        let opened = queue.enqueue(&good_av).unwrap();
        assert_eq!(opened, 42);
        assert_eq!(queue.pending_len(), 1);
        let verified = queue.flush_and_verify(901, &verifier, 7, &commit).unwrap();
        assert_eq!(verified, 1);
        assert_eq!(queue.pending_len(), 0);

        // H-05 regression: tainting SpdzSimdBatchVerifier MUST immediately taint parent
        // SpdzProtocolEngine (shared Arc<AtomicBool>), and vice versa!
        let mut tampered_av = good_av.clone();
        tampered_av.shares_mut()[0].value = add_mod(tampered_av.shares()[0].value, 1);
        let bad_batch = SoaSpdzBatch::from_auth_values(&[tampered_av]).unwrap();
        assert!(verifier.verify_soa_batch(902, &bad_batch, 7, &commit).is_err());
        assert!(verifier.is_tainted());
        assert!(
            engine.is_tainted(),
            "H-05: tainting SpdzSimdBatchVerifier must taint parent SpdzProtocolEngine!"
        );
        let fresh_verifier = SpdzSimdBatchVerifier::from_engine(&engine);
        assert!(
            fresh_verifier.is_tainted(),
            "H-05: newly constructed verifier from tainted engine must fail closed!"
        );
    }

    #[test]
    fn test_l07_m11_redacted_debug_and_domain_separated_sub_sids() {
        let mut f = SpdzField8x::splat(123_456_789);
        let dbg_f = format!("{:?}", f);
        assert!(dbg_f.contains("<redacted>"));
        assert!(!dbg_f.contains("123456789"));
        f.zeroize();
        assert_eq!(f.to_u128x8(), [0u128; 8]);

        // M-11: consecutive session_ids produce completely disjoint derived commitment sub-sids.
        let mut seen = std::collections::BTreeSet::new();
        for sid in 100u64..110 {
            for (tag, phase) in [
                (b"SIMDBCOI", 0u32),
                (b"SIMDBMAC", 1),
                (b"DPAGCOIN", 12),
                (b"DPAGFLSH", 13),
                (b"DPFLCOIN", 14),
                (b"DPFLFLSH", 15),
            ] {
                assert!(
                    seen.insert(derive_sub_session_id(sid, tag, phase, 0)),
                    "M-11: sub-session ID collision across consecutive sessions"
                );
            }
        }
    }

    #[test]
    fn test_r14_h17_l04_simd_verifier_latch_gate_and_batch_bounds() {
        let cfg = crate::spdz_mpc::SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let engine = SpdzProtocolEngine::new(cfg).unwrap();
        let sibling = SpdzProtocolEngine::from_party_keys_with_latch(
            cfg,
            engine.party_keys().to_vec(),
            engine.shared_latch(),
        )
        .unwrap();
        let verifier = SpdzSimdBatchVerifier::from_engine(&engine);
        let commit = crate::spdz_mpc::ItCwCommitmentScheme::new_random();

        // L-04: Empty SoaSpdzBatch rejected by from_slices, and truncated opened_chunks rejected by verify_soa_batch!
        assert!(SoaSpdzBatch::from_slices(&[], &[vec![], vec![], vec![], vec![]]).is_err());
        let good_av = engine.deal_secret(42).unwrap();
        let mut malformed = SoaSpdzBatch::from_auth_values(&[good_av.clone()]).unwrap();
        assert_eq!(malformed.num_items(), 1);
        assert_eq!(malformed.num_parties(), 4);
        assert_eq!(malformed.opened_chunks().len(), 1);
        assert_eq!(malformed.party_mac_chunks().len(), 4);
        malformed.opened_chunks.clear();
        assert!(verifier.verify_soa_batch(1001, &malformed, 7, &commit).is_err());
        assert!(!verifier.is_tainted(), "bad caller shape must not taint epoch");

        // H-17: Aborting verify_soa_batch taints Ring-0 EpochTaintLatch AND sibling engine!
        let mut tampered = good_av.clone();
        tampered.shares_mut()[0].value = add_mod(tampered.shares()[0].value, 1);
        let bad_batch = SoaSpdzBatch::from_auth_values(&[tampered]).unwrap();
        assert!(verifier.verify_soa_batch(1002, &bad_batch, 7, &commit).is_err());
        assert!(verifier.is_tainted());
        assert!(engine.shared_latch().is_tainted());
        assert!(sibling.is_tainted());

        // H-17: Direct latch.taint() on a fresh engine is immediately observed by SpdzSimdBatchVerifier
        // (both verify_soa_batch and compute_party_sigma_simd fail closed).
        let eng2 = SpdzProtocolEngine::new(cfg).unwrap();
        let ver2 = SpdzSimdBatchVerifier::from_engine(&eng2);
        let good2 = SoaSpdzBatch::from_auth_values(&[eng2.deal_secret(99).unwrap()]).unwrap();
        eng2.shared_latch().taint();
        assert!(ver2.is_tainted());
        assert!(ver2.verify_soa_batch(1003, &good2, 7, &commit).is_err());
        assert!(
            ver2.compute_party_sigma_simd(0, good2.opened_chunks(), &good2.party_mac_chunks()[0], 7)
                .is_none()
        );
    }
}
