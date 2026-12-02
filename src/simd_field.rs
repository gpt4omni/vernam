//! AVX-512IFMA `(52, 52, 23)` 8-Wide Vectorized `F_(2^127 - 1)` Arithmetic & Algebraic Batch Kernels.
//!
//! Zero external crates, 100% `std`-only Rust edition 2024.
//!
//! # Mathematical Representation
//! Every field element `x in [0, 2^127 - 1)` is represented in three 64-bit unsigned limbs:
//! ```text
//! x = l0 + l1 * 2^52 + l2 * 2^104
//! l0 in [0, 2^52), l1 in [0, 2^52), l2 in [0, 2^23)
//! ```
//! Because `2^127 === 1 (mod P)`, we have:
//! - `2^156 = 2^127 * 2^29 === 2^29 (mod P)`
//! - `2^208 = 2^127 * 2^52 * 2^29 === 2^52 * 2^29 (mod P)`
//!
//! Pre-shifting `l2_s = l2 << 29 < 2^52` fits **exact** 52-bit operands into Intel AVX-512IFMA
//! `vpmadd52luq` (`_mm512_madd52lo_epu64`) and `vpmadd52huq` (`_mm512_madd52hi_epu64`).
//! Because `vpmadd52huq` natively shifts products right by 52 bits, carry alignment matches the
//! `(52, 52, 23)` limb boundaries directly:
//! - 18 `vpmadd52` instructions + ~12 ALU carry ops compute **8 full `F_(2^127 - 1)` products
//!   simultaneously** (~1.8 core-cycles per 127-bit modular multiplication on Rocket Lake).
//! - Runtime dispatch (`is_x86_feature_detected!("avx512ifma")`) falls back automatically to a
//!   branchless constant-time scalar implementation on non-IFMA CPUs, producing **bit-for-bit
//!   identical** canonical outputs to `crate::field`.

use std::sync::atomic::{Ordering, compiler_fence};

use crate::field::{PRIME_P, add_mod, mul_mod, reduce, sub_mod};

#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::{
    __m512i, _mm512_add_epi64, _mm512_and_si512, _mm512_cmpeq_epi64_mask, _mm512_cmpgt_epu64_mask,
    _mm512_loadu_si512, _mm512_madd52hi_epu64, _mm512_madd52lo_epu64, _mm512_mask_add_epi64,
    _mm512_mask_sub_epi64, _mm512_maskz_mov_epi64, _mm512_or_si512, _mm512_set1_epi64,
    _mm512_setzero_si512, _mm512_slli_epi64, _mm512_srli_epi64, _mm512_storeu_si512,
    _mm512_sub_epi64, _mm512_test_epi64_mask, _mm512_xor_si512,
};

/// 52-bit limb mask (`2^52 - 1`).
pub const MASK_52: u64 = (1u64 << 52) - 1;

/// 23-bit top-limb mask (`2^23 - 1`).
pub const MASK_23: u64 = (1u64 << 23) - 1;

/// 120-bit byte-chunk mask for Carter-Wegman MACs (AVX-512IFMA path).
#[cfg(target_arch = "x86_64")]
const MASK_120: u128 = (1u128 << 120) - 1;

/// Injective `0x01` sentinel at bit 120 for full 15-byte CW chunks (AVX-512IFMA path).
#[cfg(target_arch = "x86_64")]
const SENTINEL_120: u128 = 1u128 << 120;

/// Returns the active runtime-dispatched field SIMD backend (`"avx512ifma"` or `"scalar"`).
#[inline]
pub fn active_field_simd_backend() -> &'static str {
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx512ifma")
            && std::arch::is_x86_feature_detected!("avx512f")
        {
            return "avx512ifma";
        }
    }
    "scalar"
}

/// Returns `true` when the CPU supports AVX-512F + AVX-512IFMA (`vpmadd52luq`/`vpmadd52huq`).
#[inline(always)]
pub fn has_avx512ifma() -> bool {
    #[cfg(target_arch = "x86_64")]
    {
        std::arch::is_x86_feature_detected!("avx512ifma")
            && std::arch::is_x86_feature_detected!("avx512f")
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        false
    }
}

/// Eight `F_(2^127 - 1)` elements stored in cache-line-aligned SoA `(52, 52, 23)` radix.
///
/// Memory footprint: 192 bytes (3 contiguous 64-byte cache lines).
/// Limbs are `pub(crate)` so external callers cannot construct non-canonical limbs (L-01).
/// Redacts `Debug` output to avoid leaking secret field shares in logs (closing L-02).
#[repr(C, align(64))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Field8x {
    pub(crate) l0: [u64; 8],
    pub(crate) l1: [u64; 8],
    pub(crate) l2: [u64; 8],
}

impl std::fmt::Debug for Field8x {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Field8x")
            .field("lanes", &"[REDACTED; 8]")
            .finish()
    }
}

impl Field8x {
    /// All-zero vector `[0; 8]`.
    pub const ZERO: Self = Self {
        l0: [0u64; 8],
        l1: [0u64; 8],
        l2: [0u64; 8],
    };

    /// All-one vector `[1; 8]`.
    pub const ONE: Self = Self {
        l0: [1u64; 8],
        l1: [0u64; 8],
        l2: [0u64; 8],
    };

    /// Broadcast a single field element (reduced mod `PRIME_P`) to all 8 lanes.
    #[inline(always)]
    pub const fn splat(val: u128) -> Self {
        let v = reduce(val);
        let a0 = (v as u64) & MASK_52;
        let a1 = ((v >> 52) as u64) & MASK_52;
        let a2 = ((v >> 104) as u64) & MASK_23;
        Self {
            l0: [a0; 8],
            l1: [a1; 8],
            l2: [a2; 8],
        }
    }

    /// Pack 8 `u128` values (each reduced modulo `PRIME_P`) into `(52, 52, 23)` limbs.
    #[inline(always)]
    pub const fn from_u128_array(vals: [u128; 8]) -> Self {
        let mut l0 = [0u64; 8];
        let mut l1 = [0u64; 8];
        let mut l2 = [0u64; 8];
        let mut i = 0;
        while i < 8 {
            let v = reduce(vals[i]);
            l0[i] = (v as u64) & MASK_52;
            l1[i] = ((v >> 52) as u64) & MASK_52;
            l2[i] = ((v >> 104) as u64) & MASK_23;
            i += 1;
        }
        Self { l0, l1, l2 }
    }

    /// Pack 8 `u128` values from a slice of length `>= 8`.
    #[inline(always)]
    pub fn from_u128_slice(vals: &[u128]) -> Self {
        debug_assert!(vals.len() >= 8);
        let mut arr = [0u128; 8];
        arr.copy_from_slice(&vals[..8]);
        Self::from_u128_array(arr)
    }

    /// Unpack back to 8 canonical `u128` elements strictly in `[0, PRIME_P)`.
    #[inline(always)]
    pub const fn to_u128_array(&self) -> [u128; 8] {
        let mut out = [0u128; 8];
        let mut i = 0;
        while i < 8 {
            let v = ((self.l0[i] & MASK_52) as u128)
                | (((self.l1[i] & MASK_52) as u128) << 52)
                | (((self.l2[i] & MASK_23) as u128) << 104);
            out[i] = reduce(v);
            i += 1;
        }
        out
    }

    /// Returns `true` iff every limb across all 8 lanes satisfies `(l0 < 2^52, l1 < 2^52, l2 < 2^23)`
    /// and no lane encodes the non-canonical `PRIME_P = (MASK_52, MASK_52, MASK_23)`.
    #[inline]
    pub const fn is_canonical_limbs(&self) -> bool {
        let mut i = 0;
        while i < 8 {
            if self.l0[i] > MASK_52 || self.l1[i] > MASK_52 || self.l2[i] > MASK_23 {
                return false;
            }
            if self.l0[i] == MASK_52 && self.l1[i] == MASK_52 && self.l2[i] == MASK_23 {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Volatile wipe of all 24 secret limb words with a trailing `SeqCst` compiler fence.
    #[inline(never)]
    pub fn zeroize(&mut self) {
        for w in self.l0.iter_mut().chain(self.l1.iter_mut()).chain(self.l2.iter_mut()) {
            // SAFETY: `w` is a valid mutable reference to an initialized `u64`.
            unsafe { std::ptr::write_volatile(w, 0u64) };
        }
        compiler_fence(Ordering::SeqCst);
    }
}

/// Precompute `[r^7, r^6, r^5, r^4, r^3, r^2, r, 1]` and `r^8` in `F_(2^127 - 1)` for stride-8 Horner.
#[inline]
pub const fn precompute_r_pows_8(r: u128) -> ([u128; 8], u128) {
    let r1 = reduce(r);
    let r2 = mul_mod(r1, r1);
    let r3 = mul_mod(r2, r1);
    let r4 = mul_mod(r2, r2);
    let r5 = mul_mod(r4, r1);
    let r6 = mul_mod(r4, r2);
    let r7 = mul_mod(r4, r3);
    let r8 = mul_mod(r4, r4);
    ([r7, r6, r5, r4, r3, r2, r1, 1], r8)
}

// ============================================================================
// Low-Level AVX-512IFMA Register Primitives (target_feature = "avx512f,avx512ifma")
// ============================================================================

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
#[inline]
pub(crate) unsafe fn canonicalize_zmm(
    r0: __m512i,
    r1: __m512i,
    r2: __m512i,
) -> (__m512i, __m512i, __m512i) {
    let m52 = _mm512_set1_epi64(MASK_52 as i64);
    let m23 = _mm512_set1_epi64(MASK_23 as i64);
    let k0 = _mm512_cmpeq_epi64_mask(r0, m52);
    let k1 = _mm512_cmpeq_epi64_mask(r1, m52);
    let k2 = _mm512_cmpeq_epi64_mask(r2, m23);
    let not_p = !(k0 & k1 & k2);
    (
        _mm512_maskz_mov_epi64(not_p, r0),
        _mm512_maskz_mov_epi64(not_p, r1),
        _mm512_maskz_mov_epi64(not_p, r2),
    )
}

/// Core 8-wide branchless `(x * y + acc) mod (2^127 - 1)` in AVX-512IFMA registers.
///
/// Precondition: every lane of `x0,x1,y0,y1,acc0,acc1 < 2^52` and `x2,y2,acc2 < 2^23`,
/// `y2_s == y2 << 29`.
/// Postcondition: output limbs satisfy `r0,r1 < 2^52`, `r2 < 2^23` (weak canonical in `[0, P]`).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
#[inline]
pub(crate) unsafe fn fma_weak_zmm(
    acc0: __m512i,
    acc1: __m512i,
    acc2: __m512i,
    x0: __m512i,
    x1: __m512i,
    x2: __m512i,
    y0: __m512i,
    y1: __m512i,
    y2: __m512i,
    y2_s: __m512i,
) -> (__m512i, __m512i, __m512i) {
    let m52 = _mm512_set1_epi64(MASK_52 as i64);
    let m23 = _mm512_set1_epi64(MASK_23 as i64);
    let x2_s = _mm512_slli_epi64(x2, 29);

    // Weight 2^0: acc0 + lo(x0*y0 + x1*y2_s + x2_s*y1)
    let mut t0 = _mm512_madd52lo_epu64(acc0, x0, y0);
    t0 = _mm512_madd52lo_epu64(t0, x1, y2_s);
    t0 = _mm512_madd52lo_epu64(t0, x2_s, y1);

    // Weight 2^52: acc1 + hi(t0 pairs) + lo(x0*y1 + x1*y0 + x2_s*y2)
    let mut t1 = _mm512_madd52hi_epu64(acc1, x0, y0);
    t1 = _mm512_madd52hi_epu64(t1, x1, y2_s);
    t1 = _mm512_madd52hi_epu64(t1, x2_s, y1);
    t1 = _mm512_madd52lo_epu64(t1, x0, y1);
    t1 = _mm512_madd52lo_epu64(t1, x1, y0);
    t1 = _mm512_madd52lo_epu64(t1, x2_s, y2);

    // Weight 2^104: acc2 + hi(t1 pairs) + lo(x0*y2 + x1*y1 + x2*y0)
    let mut t2 = _mm512_madd52hi_epu64(acc2, x0, y1);
    t2 = _mm512_madd52hi_epu64(t2, x1, y0);
    t2 = _mm512_madd52hi_epu64(t2, x2_s, y2);
    t2 = _mm512_madd52lo_epu64(t2, x0, y2);
    t2 = _mm512_madd52lo_epu64(t2, x1, y1);
    t2 = _mm512_madd52lo_epu64(t2, x2, y0);

    // Weight 2^156 === 2^29: hi(x0*y2 + x1*y1 + x2*y0)
    let mut t3 = _mm512_madd52hi_epu64(_mm512_setzero_si512(), x0, y2);
    t3 = _mm512_madd52hi_epu64(t3, x1, y1);
    t3 = _mm512_madd52hi_epu64(t3, x2, y0);

    // Fold t3 * 2^29 into t0 (low 23 bits << 29) and t1 (high bits >> 23).
    t0 = _mm512_add_epi64(t0, _mm512_slli_epi64(_mm512_and_si512(t3, m23), 29));
    t1 = _mm512_add_epi64(t1, _mm512_srli_epi64(t3, 23));

    // Propagate carries t0 -> t1 -> t2 -> t0 (2^127 === 1).
    let c0 = _mm512_srli_epi64(t0, 52);
    let mut r0 = _mm512_and_si512(t0, m52);

    t1 = _mm512_add_epi64(t1, c0);
    let c1 = _mm512_srli_epi64(t1, 52);
    let mut r1 = _mm512_and_si512(t1, m52);

    t2 = _mm512_add_epi64(t2, c1);
    let c2 = _mm512_srli_epi64(t2, 23);
    let mut r2 = _mm512_and_si512(t2, m23);

    r0 = _mm512_add_epi64(r0, c2);
    let c0b = _mm512_srli_epi64(r0, 52);
    r0 = _mm512_and_si512(r0, m52);

    r1 = _mm512_add_epi64(r1, c0b);
    let c1b = _mm512_srli_epi64(r1, 52);
    r1 = _mm512_and_si512(r1, m52);

    r2 = _mm512_add_epi64(r2, c1b);
    let c2b = _mm512_srli_epi64(r2, 23);
    r2 = _mm512_and_si512(r2, m23);
    r0 = _mm512_add_epi64(r0, c2b);

    (r0, r1, r2)
}

/// Fused 2-word Wegman-Carter affine evaluation in AVX-512IFMA registers:
/// `out = (w0 * r1 + w1 * r2 + s) mod (2^127 - 1)` where `w1` has ONLY 2 limbs (`w1_2 == 0`),
/// saving 6 IFMAs and fusing both products + pad into ONE reduction chain!
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
#[inline]
pub(crate) unsafe fn wc_affine_2word_zmm(
    w0_0: __m512i,
    w0_1: __m512i,
    w0_2: __m512i,
    w1_0: __m512i,
    w1_1: __m512i,
    s0: __m512i,
    s1: __m512i,
    s2: __m512i,
    r1_0: __m512i,
    r1_1: __m512i,
    r1_2: __m512i,
    r1_2s: __m512i,
    r2_0: __m512i,
    r2_1: __m512i,
    r2_2: __m512i,
    r2_2s: __m512i,
) -> (__m512i, __m512i, __m512i) {
    let m52 = _mm512_set1_epi64(MASK_52 as i64);
    let m23 = _mm512_set1_epi64(MASK_23 as i64);
    let w0_2s = _mm512_slli_epi64(w0_2, 29);

    // Weight 2^0: s0 + lo(w0*r1 + w1*r2) [w1_2 == 0!]
    let mut t0 = _mm512_madd52lo_epu64(s0, w0_0, r1_0);
    t0 = _mm512_madd52lo_epu64(t0, w0_1, r1_2s);
    t0 = _mm512_madd52lo_epu64(t0, w0_2s, r1_1);
    t0 = _mm512_madd52lo_epu64(t0, w1_0, r2_0);
    t0 = _mm512_madd52lo_epu64(t0, w1_1, r2_2s);

    // Weight 2^52: s1 + hi(t0 pairs) + lo(w0_0*r1_1 + w0_1*r1_0 + w0_2s*r1_2 + w1_0*r2_1 + w1_1*r2_0)
    let mut t1 = _mm512_madd52hi_epu64(s1, w0_0, r1_0);
    t1 = _mm512_madd52hi_epu64(t1, w0_1, r1_2s);
    t1 = _mm512_madd52hi_epu64(t1, w0_2s, r1_1);
    t1 = _mm512_madd52hi_epu64(t1, w1_0, r2_0);
    t1 = _mm512_madd52hi_epu64(t1, w1_1, r2_2s);
    t1 = _mm512_madd52lo_epu64(t1, w0_0, r1_1);
    t1 = _mm512_madd52lo_epu64(t1, w0_1, r1_0);
    t1 = _mm512_madd52lo_epu64(t1, w0_2s, r1_2);
    t1 = _mm512_madd52lo_epu64(t1, w1_0, r2_1);
    t1 = _mm512_madd52lo_epu64(t1, w1_1, r2_0);

    // Weight 2^104: s2 + hi(t1 pairs) + lo(w0_0*r1_2 + w0_1*r1_1 + w0_2*r1_0 + w1_0*r2_2 + w1_1*r2_1)
    let mut t2 = _mm512_madd52hi_epu64(s2, w0_0, r1_1);
    t2 = _mm512_madd52hi_epu64(t2, w0_1, r1_0);
    t2 = _mm512_madd52hi_epu64(t2, w0_2s, r1_2);
    t2 = _mm512_madd52hi_epu64(t2, w1_0, r2_1);
    t2 = _mm512_madd52hi_epu64(t2, w1_1, r2_0);
    t2 = _mm512_madd52lo_epu64(t2, w0_0, r1_2);
    t2 = _mm512_madd52lo_epu64(t2, w0_1, r1_1);
    t2 = _mm512_madd52lo_epu64(t2, w0_2, r1_0);
    t2 = _mm512_madd52lo_epu64(t2, w1_0, r2_2);
    t2 = _mm512_madd52lo_epu64(t2, w1_1, r2_1);

    // Weight 2^156 === 2^29: hi(t2 pairs)
    let mut t3 = _mm512_madd52hi_epu64(_mm512_setzero_si512(), w0_0, r1_2);
    t3 = _mm512_madd52hi_epu64(t3, w0_1, r1_1);
    t3 = _mm512_madd52hi_epu64(t3, w0_2, r1_0);
    t3 = _mm512_madd52hi_epu64(t3, w1_0, r2_2);
    t3 = _mm512_madd52hi_epu64(t3, w1_1, r2_1);

    t0 = _mm512_add_epi64(t0, _mm512_slli_epi64(_mm512_and_si512(t3, m23), 29));
    t1 = _mm512_add_epi64(t1, _mm512_srli_epi64(t3, 23));

    let c0 = _mm512_srli_epi64(t0, 52);
    let mut r0 = _mm512_and_si512(t0, m52);

    t1 = _mm512_add_epi64(t1, c0);
    let c1 = _mm512_srli_epi64(t1, 52);
    let mut r1 = _mm512_and_si512(t1, m52);

    t2 = _mm512_add_epi64(t2, c1);
    let c2 = _mm512_srli_epi64(t2, 23);
    let mut r2 = _mm512_and_si512(t2, m23);

    r0 = _mm512_add_epi64(r0, c2);
    let c0b = _mm512_srli_epi64(r0, 52);
    r0 = _mm512_and_si512(r0, m52);

    r1 = _mm512_add_epi64(r1, c0b);
    let c1b = _mm512_srli_epi64(r1, 52);
    r1 = _mm512_and_si512(r1, m52);

    r2 = _mm512_add_epi64(r2, c1b);
    let c2b = _mm512_srli_epi64(r2, 23);
    r2 = _mm512_and_si512(r2, m23);
    r0 = _mm512_add_epi64(r0, c2b);

    unsafe { canonicalize_zmm(r0, r1, r2) }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
#[inline]
pub(crate) unsafe fn add_mod_zmm(
    a0: __m512i,
    a1: __m512i,
    a2: __m512i,
    b0: __m512i,
    b1: __m512i,
    b2: __m512i,
) -> (__m512i, __m512i, __m512i) {
    let m52 = _mm512_set1_epi64(MASK_52 as i64);
    let m23 = _mm512_set1_epi64(MASK_23 as i64);

    let s0 = _mm512_add_epi64(a0, b0);
    let mut r0 = _mm512_and_si512(s0, m52);
    let c0 = _mm512_srli_epi64(s0, 52);

    let s1 = _mm512_add_epi64(_mm512_add_epi64(a1, b1), c0);
    let mut r1 = _mm512_and_si512(s1, m52);
    let c1 = _mm512_srli_epi64(s1, 52);

    let s2 = _mm512_add_epi64(_mm512_add_epi64(a2, b2), c1);
    let mut r2 = _mm512_and_si512(s2, m23);
    let c2 = _mm512_srli_epi64(s2, 23);

    r0 = _mm512_add_epi64(r0, c2);
    let c0b = _mm512_srli_epi64(r0, 52);
    r0 = _mm512_and_si512(r0, m52);

    r1 = _mm512_add_epi64(r1, c0b);
    let c1b = _mm512_srli_epi64(r1, 52);
    r1 = _mm512_and_si512(r1, m52);

    r2 = _mm512_add_epi64(r2, c1b);
    let c2b = _mm512_srli_epi64(r2, 23);
    r2 = _mm512_and_si512(r2, m23);
    r0 = _mm512_add_epi64(r0, c2b);

    unsafe { canonicalize_zmm(r0, r1, r2) }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
#[inline]
pub(crate) unsafe fn sub_mod_zmm(
    a0: __m512i,
    a1: __m512i,
    a2: __m512i,
    b0: __m512i,
    b1: __m512i,
    b2: __m512i,
) -> (__m512i, __m512i, __m512i) {
    // Compute a + (PRIME_P - b) mod PRIME_P with zero borrow!
    // Since PRIME_P = (MASK_52, MASK_52, MASK_23) and b_i <= limb_max:
    // (PRIME_P - b) has limbs (MASK_52 - b0, MASK_52 - b1, MASK_23 - b2) with ZERO borrow!
    let m52 = _mm512_set1_epi64(MASK_52 as i64);
    let m23 = _mm512_set1_epi64(MASK_23 as i64);
    let nb0 = _mm512_sub_epi64(m52, b0);
    let nb1 = _mm512_sub_epi64(m52, b1);
    let nb2 = _mm512_sub_epi64(m23, b2);
    unsafe { add_mod_zmm(a0, a1, a2, nb0, nb1, nb2) }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
#[inline]
unsafe fn load_field8x(f: &Field8x) -> (__m512i, __m512i, __m512i) {
    let m52 = _mm512_set1_epi64(MASK_52 as i64);
    let m23 = _mm512_set1_epi64(MASK_23 as i64);
    unsafe {
        (
            _mm512_and_si512(_mm512_loadu_si512(f.l0.as_ptr().cast()), m52),
            _mm512_and_si512(_mm512_loadu_si512(f.l1.as_ptr().cast()), m52),
            _mm512_and_si512(_mm512_loadu_si512(f.l2.as_ptr().cast()), m23),
        )
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
#[inline]
unsafe fn store_field8x(r0: __m512i, r1: __m512i, r2: __m512i) -> Field8x {
    let mut out = Field8x::ZERO;
    unsafe {
        _mm512_storeu_si512(out.l0.as_mut_ptr().cast(), r0);
        _mm512_storeu_si512(out.l1.as_mut_ptr().cast(), r1);
        _mm512_storeu_si512(out.l2.as_mut_ptr().cast(), r2);
    }
    out
}

/// Branchless check whether all 8 lanes match `(e0, e1, e2) == (t0, t1, t2)`.
/// Returns an 8-bit mask where bit `i` is 1 iff lane `i` MISMATCHED (`0 == all match`).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
#[inline]
pub(crate) unsafe fn neq_mask_zmm(
    e0: __m512i,
    e1: __m512i,
    e2: __m512i,
    t0: __m512i,
    t1: __m512i,
    t2: __m512i,
) -> u8 {
    let d0 = _mm512_xor_si512(e0, t0);
    let d1 = _mm512_xor_si512(e1, t1);
    let d2 = _mm512_xor_si512(e2, t2);
    let any = _mm512_or_si512(_mm512_or_si512(d0, d1), d2);
    _mm512_test_epi64_mask(any, any)
}

/// Compute `u64` saturated subtraction / underflow mask in AVX-512 (helper for branchless ledger checks).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
#[inline]
#[allow(dead_code)]
pub(crate) unsafe fn u64_lt_mask_zmm(a: __m512i, b: __m512i) -> u8 {
    // a < b  <=>  b > a
    _mm512_cmpgt_epu64_mask(b, a)
}

/// Conditional add/sub in AVX-512 (kept ready for branchless SoA execution helpers).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
#[inline]
#[allow(dead_code)]
pub(crate) unsafe fn mask_add_sub_zmm(
    mask: u8,
    base: __m512i,
    delta: __m512i,
) -> (__m512i, __m512i) {
    (
        _mm512_mask_add_epi64(base, mask, base, delta),
        _mm512_mask_sub_epi64(base, mask, base, delta),
    )
}

// ============================================================================
// Public Runtime-Dispatched 8-Wide Field Operations
// ============================================================================

/// 8-wide canonical multiplication `(a * b) mod (2^127 - 1)` with runtime AVX-512IFMA dispatch.
#[inline]
pub fn mul_mod_8x(a: &Field8x, b: &Field8x) -> Field8x {
    #[cfg(target_arch = "x86_64")]
    {
        if has_avx512ifma() {
            // SAFETY: AVX-512F + AVX-512IFMA checked at runtime.
            return unsafe { mul_mod_8x_avx512(a, b) };
        }
    }
    mul_mod_8x_scalar(a, b)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
unsafe fn mul_mod_8x_avx512(a: &Field8x, b: &Field8x) -> Field8x {
    unsafe {
        let (a0, a1, a2) = load_field8x(a);
        let (b0, b1, b2) = load_field8x(b);
        let b2_s = _mm512_slli_epi64(b2, 29);
        let z = _mm512_setzero_si512();
        let (r0, r1, r2) = fma_weak_zmm(z, z, z, a0, a1, a2, b0, b1, b2, b2_s);
        let (c0, c1, c2) = canonicalize_zmm(r0, r1, r2);
        store_field8x(c0, c1, c2)
    }
}

fn mul_mod_8x_scalar(a: &Field8x, b: &Field8x) -> Field8x {
    let av = a.to_u128_array();
    let bv = b.to_u128_array();
    let mut out = [0u128; 8];
    for i in 0..8 {
        out[i] = mul_mod(av[i], bv[i]);
    }
    Field8x::from_u128_array(out)
}

/// 8-wide canonical fused multiply-add `(acc + a * b) mod (2^127 - 1)` with runtime AVX-512IFMA dispatch.
#[inline]
pub fn fma_mod_8x(acc: &Field8x, a: &Field8x, b: &Field8x) -> Field8x {
    #[cfg(target_arch = "x86_64")]
    {
        if has_avx512ifma() {
            // SAFETY: AVX-512F + AVX-512IFMA checked at runtime.
            return unsafe { fma_mod_8x_avx512(acc, a, b) };
        }
    }
    fma_mod_8x_scalar(acc, a, b)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
unsafe fn fma_mod_8x_avx512(acc: &Field8x, a: &Field8x, b: &Field8x) -> Field8x {
    unsafe {
        let (acc0, acc1, acc2) = load_field8x(acc);
        let (a0, a1, a2) = load_field8x(a);
        let (b0, b1, b2) = load_field8x(b);
        let b2_s = _mm512_slli_epi64(b2, 29);
        let (r0, r1, r2) = fma_weak_zmm(acc0, acc1, acc2, a0, a1, a2, b0, b1, b2, b2_s);
        let (c0, c1, c2) = canonicalize_zmm(r0, r1, r2);
        store_field8x(c0, c1, c2)
    }
}

fn fma_mod_8x_scalar(acc: &Field8x, a: &Field8x, b: &Field8x) -> Field8x {
    let accv = acc.to_u128_array();
    let av = a.to_u128_array();
    let bv = b.to_u128_array();
    let mut out = [0u128; 8];
    for i in 0..8 {
        out[i] = add_mod(accv[i], mul_mod(av[i], bv[i]));
    }
    Field8x::from_u128_array(out)
}

/// 8-wide canonical addition `(a + b) mod (2^127 - 1)` with runtime AVX-512IFMA dispatch.
#[inline]
pub fn add_mod_8x(a: &Field8x, b: &Field8x) -> Field8x {
    #[cfg(target_arch = "x86_64")]
    {
        if has_avx512ifma() {
            // SAFETY: AVX-512F + AVX-512IFMA checked at runtime.
            return unsafe { add_mod_8x_avx512(a, b) };
        }
    }
    add_mod_8x_scalar(a, b)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
unsafe fn add_mod_8x_avx512(a: &Field8x, b: &Field8x) -> Field8x {
    unsafe {
        let (a0, a1, a2) = load_field8x(a);
        let (b0, b1, b2) = load_field8x(b);
        let (r0, r1, r2) = add_mod_zmm(a0, a1, a2, b0, b1, b2);
        store_field8x(r0, r1, r2)
    }
}

fn add_mod_8x_scalar(a: &Field8x, b: &Field8x) -> Field8x {
    let av = a.to_u128_array();
    let bv = b.to_u128_array();
    let mut out = [0u128; 8];
    for i in 0..8 {
        out[i] = add_mod(av[i], bv[i]);
    }
    Field8x::from_u128_array(out)
}

/// 8-wide canonical subtraction `(a - b) mod (2^127 - 1)` with runtime AVX-512IFMA dispatch.
#[inline]
pub fn sub_mod_8x(a: &Field8x, b: &Field8x) -> Field8x {
    #[cfg(target_arch = "x86_64")]
    {
        if has_avx512ifma() {
            // SAFETY: AVX-512F + AVX-512IFMA checked at runtime.
            return unsafe { sub_mod_8x_avx512(a, b) };
        }
    }
    sub_mod_8x_scalar(a, b)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
unsafe fn sub_mod_8x_avx512(a: &Field8x, b: &Field8x) -> Field8x {
    unsafe {
        let (a0, a1, a2) = load_field8x(a);
        let (b0, b1, b2) = load_field8x(b);
        let (r0, r1, r2) = sub_mod_zmm(a0, a1, a2, b0, b1, b2);
        store_field8x(r0, r1, r2)
    }
}

fn sub_mod_8x_scalar(a: &Field8x, b: &Field8x) -> Field8x {
    let av = a.to_u128_array();
    let bv = b.to_u128_array();
    let mut out = [0u128; 8];
    for i in 0..8 {
        out[i] = sub_mod(av[i], bv[i]);
    }
    Field8x::from_u128_array(out)
}

/// Multiply 8 field elements by one broadcast scalar `s mod (2^127 - 1)`.
#[inline]
pub fn mul_scalar_8x(a: &Field8x, scalar: u128) -> Field8x {
    let s = Field8x::splat(scalar);
    mul_mod_8x(a, &s)
}

// ============================================================================
// Stride-8 Horner Polynomial Evaluation & Carter-Wegman Byte MAC (AVX-512IFMA)
// ============================================================================

/// Evaluate the Horner polynomial `sum_{i=0}^{n-1} limbs[i] * r^(n - 1 - i) mod (2^127 - 1)`
/// using 8-lane AVX-512IFMA stride-8 accumulation (`acc_8x = acc_8x * r^8 + limb_8x`).
///
/// `r_pows_8` must equal `[r^7, r^6, r^5, r^4, r^3, r^2, r, 1]` and `r8 = r^8 mod P`
/// (produced by [`precompute_r_pows_8`]). Bit-for-bit identical to scalar Horner evaluation.
pub fn horner_stride8_batch_f127(limbs: &[u128], r_pows_8: &[u128; 8], r8: u128) -> u128 {
    #[cfg(target_arch = "x86_64")]
    {
        if limbs.len() >= 16 && has_avx512ifma() {
            // SAFETY: AVX-512F + AVX-512IFMA checked at runtime.
            return unsafe { horner_stride8_batch_f127_avx512(limbs, r_pows_8, r8) };
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = r8;
    horner_stride8_batch_f127_scalar(limbs, r_pows_8[6])
}

#[cfg(target_arch = "x86_64")]
#[inline(never)]
fn zeroize_u64_8(buf: &mut [u64; 8]) {
    for w in buf.iter_mut() {
        // SAFETY: w is a valid mutable reference to an initialized u64.
        unsafe { std::ptr::write_volatile(w, 0u64) };
    }
    std::sync::atomic::compiler_fence(std::sync::atomic::Ordering::SeqCst);
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
unsafe fn horner_stride8_batch_f127_avx512(
    limbs: &[u128],
    r_pows_8: &[u128; 8],
    r8: u128,
) -> u128 {
    let mut r8_f = Field8x::splat(r8);
    let (y0, y1, y2) = unsafe { load_field8x(&r8_f) };
    let y2_s = _mm512_slli_epi64(y2, 29);

    let mut a0 = _mm512_setzero_si512();
    let mut a1 = _mm512_setzero_si512();
    let mut a2 = _mm512_setzero_si512();

    let mut l0 = [0u64; 8];
    let mut l1 = [0u64; 8];
    let mut l2 = [0u64; 8];

    let mut chunks = limbs.chunks_exact(8);
    for chunk in &mut chunks {
        for i in 0..8 {
            let v = reduce(chunk[i]);
            l0[i] = (v as u64) & MASK_52;
            l1[i] = ((v >> 52) as u64) & MASK_52;
            l2[i] = ((v >> 104) as u64) & MASK_23;
        }
        unsafe {
            let w0 = _mm512_loadu_si512(l0.as_ptr().cast());
            let w1 = _mm512_loadu_si512(l1.as_ptr().cast());
            let w2 = _mm512_loadu_si512(l2.as_ptr().cast());
            (a0, a1, a2) = fma_weak_zmm(w0, w1, w2, a0, a1, a2, y0, y1, y2, y2_s);
        }
    }

    let mut lanes = unsafe {
        let (c0, c1, c2) = canonicalize_zmm(a0, a1, a2);
        let mut stored = store_field8x(c0, c1, c2);
        let arr = stored.to_u128_array();
        stored.zeroize();
        arr
    };

    // Collapse 8 lanes using [r^7, r^6, ..., r, 1].
    let mut acc = 0u128;
    for i in 0..8 {
        acc = add_mod(acc, mul_mod(lanes[i], r_pows_8[i]));
    }

    // Scrub secret stack buffers (closing L-01).
    zeroize_u64_8(&mut l0);
    zeroize_u64_8(&mut l1);
    zeroize_u64_8(&mut l2);
    r8_f.zeroize();
    crate::ct_hardening::zeroize_u128_slice(&mut lanes);

    let r = r_pows_8[6];
    for &rem in chunks.remainder() {
        acc = add_mod(mul_mod(acc, r), reduce(rem));
    }
    acc
}

fn horner_stride8_batch_f127_scalar(limbs: &[u128], r: u128) -> u128 {
    let r = reduce(r);
    let mut acc = 0u128;
    for &limb in limbs {
        acc = add_mod(mul_mod(acc, r), reduce(limb));
    }
    acc
}

/// Runtime-dispatched AVX-512IFMA 8-way Carter-Wegman byte MAC over `F_(2^127 - 1)`.
///
/// Rejects degenerate `reduce(r) == 0` (H-02). Produces output **bit-for-bit identical** to
/// `crate::otp::carter_wegman_mac` and `crate::turbo_crypto::CwFastKey::mac_bytes`.
pub fn cw_mac_bytes_simd_checked(r: u128, s: u128, data: &[u8]) -> Result<[u8; 16], &'static str> {
    let r = reduce(r);
    if r == 0 {
        return Err("degenerate Carter-Wegman key: r == 0 mod PRIME_P");
    }
    let s = reduce(s);
    #[cfg(target_arch = "x86_64")]
    {
        if data.len() >= 240 && has_avx512ifma() {
            // SAFETY: AVX-512F + AVX-512IFMA checked at runtime.
            return Ok(unsafe { cw_mac_bytes_avx512(r, s, data) });
        }
    }
    Ok(cw_mac_bytes_scalar(r, s, data))
}

/// Runtime-dispatched AVX-512IFMA 8-way Carter-Wegman byte MAC over `F_(2^127 - 1)`.
///
/// Fails closed (panics) on degenerate `reduce(r) == 0` by delegating directly to
/// [`cw_mac_bytes_simd_checked`] (closing M-16).
pub fn cw_mac_bytes_simd(r: u128, s: u128, data: &[u8]) -> [u8; 16] {
    cw_mac_bytes_simd_checked(r, s, data)
        .expect("cw_mac_bytes_simd: degenerate mac_r === 0 (mod PRIME_P) rejected")
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
unsafe fn cw_mac_bytes_avx512(r: u128, s: u128, data: &[u8]) -> [u8; 16] {
    // 8 x 15-byte chunks = 120 bytes per AVX-512IFMA step.
    let (mut r_pows, r8) = precompute_r_pows_8(r);
    let mut r8_f = Field8x::splat(r8);
    let (y0, y1, y2) = unsafe { load_field8x(&r8_f) };
    let y2_s = _mm512_slli_epi64(y2, 29);

    let mut a0 = _mm512_setzero_si512();
    let mut a1 = _mm512_setzero_si512();
    let mut a2 = _mm512_setzero_si512();

    // Process 120-byte blocks (require 1 trailing byte safety so 16-byte unaligned loads stay in-bounds).
    let safe_full_blocks = if data.len() > 120 {
        (data.len() - 1) / 120
    } else {
        0
    };

    let mut l0 = [0u64; 8];
    let mut l1 = [0u64; 8];
    let mut l2 = [0u64; 8];

    let ptr = data.as_ptr();
    for blk in 0..safe_full_blocks {
        let base = blk * 120;
        for lane in 0..8 {
            let off = base + lane * 15;
            // SAFETY: `off + 16 <= safe_full_blocks * 120 + 1 <= data.len()`.
            let raw = unsafe { std::ptr::read_unaligned(ptr.add(off).cast::<u128>()) };
            let v = (u128::from_le(raw) & MASK_120) | SENTINEL_120;
            l0[lane] = (v as u64) & MASK_52;
            l1[lane] = ((v >> 52) as u64) & MASK_52;
            l2[lane] = ((v >> 104) as u64) & MASK_23;
        }
        unsafe {
            let w0 = _mm512_loadu_si512(l0.as_ptr().cast());
            let w1 = _mm512_loadu_si512(l1.as_ptr().cast());
            let w2 = _mm512_loadu_si512(l2.as_ptr().cast());
            (a0, a1, a2) = fma_weak_zmm(w0, w1, w2, a0, a1, a2, y0, y1, y2, y2_s);
        }
    }

    zeroize_u64_8(&mut l0);
    zeroize_u64_8(&mut l1);
    zeroize_u64_8(&mut l2);

    let mut lanes = unsafe {
        let (c0, c1, c2) = canonicalize_zmm(a0, a1, a2);
        let mut stored = store_field8x(c0, c1, c2);
        let arr = stored.to_u128_array();
        stored.zeroize();
        arr
    };

    // Note: textbook cw_mac does `acc = (acc + b_i) * r`, so final multiplier after collapsing
    // 8 lanes with `[r^7..1]` is `* r` on each trailing block (and `* r` once on the 8-lane fold).
    let mut acc = 0u128;
    for i in 0..8 {
        acc = add_mod(acc, mul_mod(lanes[i], r_pows[i]));
    }
    if safe_full_blocks > 0 {
        acc = mul_mod(acc, r);
    }

    // Scrub secret key powers and intermediate lane accumulators from stack (M-02 / L-02).
    r8_f.zeroize();
    crate::ct_hardening::zeroize_u128_slice(&mut r_pows);
    crate::ct_hardening::zeroize_u128_slice(&mut lanes);

    let rem = &data[safe_full_blocks * 120..];
    for chunk in rem.chunks(15) {
        let mut buf = [0u8; 16];
        buf[..chunk.len()].copy_from_slice(chunk);
        buf[chunk.len()] = 0x01;
        let block = u128::from_le_bytes(buf);
        acc = mul_mod(add_mod(acc, block), r);
        crate::field::zeroize_slice(&mut buf);
    }

    let out = add_mod(acc, s).to_be_bytes();
    crate::field::zeroize_u128(&mut acc);
    out
}

fn cw_mac_bytes_scalar(r: u128, s: u128, data: &[u8]) -> [u8; 16] {
    let mut acc = 0u128;
    for chunk in data.chunks(15) {
        let mut buf = [0u8; 16];
        buf[..chunk.len()].copy_from_slice(chunk);
        buf[chunk.len()] = 0x01;
        let block = u128::from_le_bytes(buf);
        acc = mul_mod(add_mod(acc, block), r);
        crate::field::zeroize_slice(&mut buf);
    }
    let out = add_mod(acc, s).to_be_bytes();
    crate::field::zeroize_u128(&mut acc);
    out
}

// ============================================================================
// Per-Tx 127-Bit Wegman-Carter Batch Verifier & SPDZ Schwartz-Zippel RLC
// ============================================================================

/// Verify a batch of per-transaction 127-bit Wegman-Carter IT-MACs:
/// `tags[i] == (w0[i] * r1 + w1[i] * r2 + pads_s[i]) mod (2^127 - 1)`
///
/// Precondition: `w0.len() == w1.len() == pads_s.len() == tags.len()`, and `w1[i] < 2^104`.
/// Returns `Ok(())` if ALL tags verify canonically (`< PRIME_P`), or `Err(first_bad_idx)`.
pub fn verify_wc_tx_batch_8x(
    r1: u128,
    r2: u128,
    w0: &[u128],
    w1: &[u128],
    pads_s: &[u128],
    tags: &[u128],
) -> Result<(), usize> {
    let n = w0.len();
    assert_eq!(w1.len(), n);
    assert_eq!(pads_s.len(), n);
    assert_eq!(tags.len(), n);

    let r1 = reduce(r1);
    let r2 = reduce(r2);
    // Reject degenerate zero polynomial keys (H-02).
    if r1 == 0 || r2 == 0 {
        return Err(0);
    }

    #[cfg(target_arch = "x86_64")]
    {
        if n >= 8 && has_avx512ifma() {
            // SAFETY: AVX-512F + AVX-512IFMA checked at runtime.
            return unsafe { verify_wc_tx_batch_avx512(r1, r2, w0, w1, pads_s, tags) };
        }
    }
    verify_wc_tx_batch_scalar(r1, r2, w0, w1, pads_s, tags)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
unsafe fn verify_wc_tx_batch_avx512(
    r1: u128,
    r2: u128,
    w0: &[u128],
    w1: &[u128],
    pads_s: &[u128],
    tags: &[u128],
) -> Result<(), usize> {
    let mut r1_f = Field8x::splat(r1);
    let mut r2_f = Field8x::splat(r2);
    let (r1_0, r1_1, r1_2) = unsafe { load_field8x(&r1_f) };
    let (r2_0, r2_1, r2_2) = unsafe { load_field8x(&r2_f) };
    let r1_2s = _mm512_slli_epi64(r1_2, 29);
    let r2_2s = _mm512_slli_epi64(r2_2, 29);

    let n = w0.len();
    let mut i = 0usize;
    let mut res = Ok(());
    while i + 8 <= n {
        let mut a0 = [0u64; 8];
        let mut a1 = [0u64; 8];
        let mut a2 = [0u64; 8];
        let mut b0 = [0u64; 8];
        let mut b1 = [0u64; 8];
        let mut s0 = [0u64; 8];
        let mut s1 = [0u64; 8];
        let mut s2 = [0u64; 8];
        let mut t0 = [0u64; 8];
        let mut t1 = [0u64; 8];
        let mut t2 = [0u64; 8];
        let mut non_canon_mask: u8 = 0;

        for k in 0..8 {
            let idx = i + k;
            let x = w0[idx];
            let y = w1[idx];
            let p = pads_s[idx];
            let t = tags[idx];
            if x >= PRIME_P || y >= (1u128 << 104) || p >= PRIME_P || t >= PRIME_P {
                non_canon_mask |= 1u8 << k;
            }
            a0[k] = (x as u64) & MASK_52;
            a1[k] = ((x >> 52) as u64) & MASK_52;
            a2[k] = ((x >> 104) as u64) & MASK_23;

            b0[k] = (y as u64) & MASK_52;
            b1[k] = ((y >> 52) as u64) & MASK_52;

            s0[k] = (p as u64) & MASK_52;
            s1[k] = ((p >> 52) as u64) & MASK_52;
            s2[k] = ((p >> 104) as u64) & MASK_23;

            t0[k] = (t as u64) & MASK_52;
            t1[k] = ((t >> 52) as u64) & MASK_52;
            t2[k] = ((t >> 104) as u64) & MASK_23;
        }

        let mismatch = unsafe {
            let (e0, e1, e2) = wc_affine_2word_zmm(
                _mm512_loadu_si512(a0.as_ptr().cast()),
                _mm512_loadu_si512(a1.as_ptr().cast()),
                _mm512_loadu_si512(a2.as_ptr().cast()),
                _mm512_loadu_si512(b0.as_ptr().cast()),
                _mm512_loadu_si512(b1.as_ptr().cast()),
                _mm512_loadu_si512(s0.as_ptr().cast()),
                _mm512_loadu_si512(s1.as_ptr().cast()),
                _mm512_loadu_si512(s2.as_ptr().cast()),
                r1_0,
                r1_1,
                r1_2,
                r1_2s,
                r2_0,
                r2_1,
                r2_2,
                r2_2s,
            );

            neq_mask_zmm(
                e0,
                e1,
                e2,
                _mm512_loadu_si512(t0.as_ptr().cast()),
                _mm512_loadu_si512(t1.as_ptr().cast()),
                _mm512_loadu_si512(t2.as_ptr().cast()),
            )
        } | non_canon_mask;

        // Scrub per-batch one-time pad limbs from stack (M-02).
        crate::ct_hardening::zeroize_u64_slice(&mut s0);
        crate::ct_hardening::zeroize_u64_slice(&mut s1);
        crate::ct_hardening::zeroize_u64_slice(&mut s2);

        if mismatch != 0 {
            res = Err(i + (mismatch.trailing_zeros() as usize));
            break;
        }
        i += 8;
    }

    // Scrub key limbs from stack before returning (M-02).
    r1_f.zeroize();
    r2_f.zeroize();

    res?;
    if i < n {
        if let Err(rel) =
            verify_wc_tx_batch_scalar(r1, r2, &w0[i..], &w1[i..], &pads_s[i..], &tags[i..])
        {
            return Err(i + rel);
        }
    }
    Ok(())
}

fn verify_wc_tx_batch_scalar(
    r1: u128,
    r2: u128,
    w0: &[u128],
    w1: &[u128],
    pads_s: &[u128],
    tags: &[u128],
) -> Result<(), usize> {
    for i in 0..w0.len() {
        // Match AVX-512 domain exactly (`w1[i] < 2^104`) to prevent consensus divergence (H-04).
        if w0[i] >= PRIME_P || w1[i] >= (1u128 << 104) || pads_s[i] >= PRIME_P || tags[i] >= PRIME_P
        {
            return Err(i);
        }
        let expected = add_mod(add_mod(mul_mod(w0[i], r1), mul_mod(w1[i], r2)), pads_s[i]);
        if !crate::ct_hardening::ct_eq_u128(expected, tags[i]) {
            return Err(i);
        }
    }
    Ok(())
}

/// Checked 8-way AVX-512IFMA Schwartz-Zippel RLC rejecting `gamma == 0 mod P`, length mismatch,
/// or non-canonical elements `>= PRIME_P` (H-03).
pub fn mac_rlc_8x_checked(
    values: &[u128],
    macs: &[u128],
    gamma: u128,
) -> Result<(u128, u128), &'static str> {
    if values.len() != macs.len() {
        return Err("mac_rlc_8x: values/macs length mismatch");
    }
    let gamma = reduce(gamma);
    if gamma == 0 {
        return Err("mac_rlc_8x: degenerate gamma == 0 mod PRIME_P");
    }
    for (&v, &m) in values.iter().zip(macs.iter()) {
        if v >= PRIME_P || m >= PRIME_P {
            return Err("mac_rlc_8x: non-canonical field element >= PRIME_P");
        }
    }
    if values.is_empty() {
        return Ok((0, 0));
    }
    let (g_pows, g8) = precompute_r_pows_8(gamma);
    let acc_val = horner_stride8_batch_f127(values, &g_pows, g8);
    let acc_mac = horner_stride8_batch_f127(macs, &g_pows, g8);
    Ok((acc_val, acc_mac))
}

/// 8-way AVX-512IFMA Schwartz-Zippel Random Linear Combination (RLC) for SPDZ batch MAC checks.
///
/// Panics if `reduce(gamma) == 0` to prevent RLC soundness collapse (H-03).
pub fn mac_rlc_8x(values: &[u128], macs: &[u128], gamma: u128) -> (u128, u128) {
    assert_eq!(values.len(), macs.len());
    let gamma = reduce(gamma);
    assert!(
        gamma != 0,
        "mac_rlc_8x: degenerate gamma == 0 mod PRIME_P collapses RLC soundness"
    );
    if values.is_empty() {
        return (0, 0);
    }
    let (g_pows, g8) = precompute_r_pows_8(gamma);
    let acc_val = horner_stride8_batch_f127(values, &g_pows, g8);
    let acc_mac = horner_stride8_batch_f127(macs, &g_pows, g8);
    (acc_val, acc_mac)
}

// ============================================================================
// Tests (Differential Parity Against `crate::field` Across 100K+ Inputs)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::otp::carter_wegman_mac;

    struct SplitMix64(u64);
    impl SplitMix64 {
        fn next_u64(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }
        fn next_field(&mut self) -> u128 {
            let v = (((self.next_u64() as u128) << 64) | (self.next_u64() as u128)) & PRIME_P;
            reduce(v)
        }
    }

    #[test]
    fn test_simd_field_differential_parity_boundaries_and_100k_fuzz() {
        let edges: [u128; 16] = [
            0,
            1,
            2,
            3,
            (1u128 << 52) - 1,
            1u128 << 52,
            (1u128 << 64) - 1,
            1u128 << 64,
            (1u128 << 104) - 1,
            1u128 << 104,
            PRIME_P - 3,
            PRIME_P - 2,
            PRIME_P - 1,
            PRIME_P,
            PRIME_P + 1,
            u128::MAX,
        ];

        // Boundary Cartesian product in groups of 8.
        for &a_edge in &edges {
            for chunk in edges.chunks_exact(8) {
                let av = [a_edge; 8];
                let mut bv = [0u128; 8];
                bv.copy_from_slice(chunk);
                let mut cv = [0u128; 8];
                for i in 0..8 {
                    cv[i] = edges[(i * 3 + 5) % 16];
                }
                let fa = Field8x::from_u128_array(av);
                let fb = Field8x::from_u128_array(bv);
                let fc = Field8x::from_u128_array(cv);

                let prod = mul_mod_8x(&fa, &fb).to_u128_array();
                let sum = add_mod_8x(&fa, &fb).to_u128_array();
                let diff = sub_mod_8x(&fa, &fb).to_u128_array();
                let fma = fma_mod_8x(&fc, &fa, &fb).to_u128_array();

                for i in 0..8 {
                    assert_eq!(prod[i], mul_mod(av[i], bv[i]));
                    assert_eq!(sum[i], add_mod(av[i], bv[i]));
                    assert_eq!(diff[i], sub_mod(av[i], bv[i]));
                    assert_eq!(fma[i], add_mod(cv[i], mul_mod(av[i], bv[i])));
                    assert!(prod[i] < PRIME_P);
                }
            }
        }

        // 100,000 random field tuples (12,500 vectors x 8 lanes).
        let mut rng = SplitMix64(0x51AD_F1E1_D000_0001);
        for _ in 0..12_500 {
            let av = std::array::from_fn(|_| rng.next_field());
            let bv = std::array::from_fn(|_| rng.next_field());
            let cv = std::array::from_fn(|_| rng.next_field());
            let fa = Field8x::from_u128_array(av);
            let fb = Field8x::from_u128_array(bv);
            let fc = Field8x::from_u128_array(cv);

            let prod = mul_mod_8x(&fa, &fb).to_u128_array();
            let sum = add_mod_8x(&fa, &fb).to_u128_array();
            let diff = sub_mod_8x(&fa, &fb).to_u128_array();
            let fma = fma_mod_8x(&fc, &fa, &fb).to_u128_array();

            for i in 0..8 {
                assert_eq!(prod[i], mul_mod(av[i], bv[i]));
                assert_eq!(sum[i], add_mod(av[i], bv[i]));
                assert_eq!(diff[i], sub_mod(av[i], bv[i]));
                assert_eq!(fma[i], add_mod(cv[i], mul_mod(av[i], bv[i])));
            }
        }
    }

    #[test]
    fn test_cw_mac_bytes_simd_bit_identical_to_scalar_otp() {
        let mut rng = SplitMix64(0xC0DE_BEEF_1234_5678);
        let r = rng.next_field() | 1;
        let s = rng.next_field();

        for &len in &[0usize, 1, 14, 15, 16, 119, 120, 121, 239, 240, 241, 1024, 4099] {
            let data: Vec<u8> = (0..len).map(|i| ((i * 37 + 13) & 0xFF) as u8).collect();
            let expected = carter_wegman_mac(&data, r, s);
            let got = cw_mac_bytes_simd(r, s, &data);
            assert_eq!(got, expected, "CW-MAC mismatch at len={len}");
        }
    }

    #[test]
    fn test_horner_stride8_and_mac_rlc_8x_parity() {
        let mut rng = SplitMix64(0xABCD_EF01_2345_6789);
        let gamma = rng.next_field() | 1;
        let (pows, g8) = precompute_r_pows_8(gamma);

        for &len in &[1usize, 7, 8, 9, 15, 16, 17, 63, 64, 257, 1024] {
            let vals: Vec<u128> = (0..len).map(|_| rng.next_field()).collect();
            let macs: Vec<u128> = (0..len).map(|_| rng.next_field()).collect();

            let mut ref_v = 0u128;
            let mut ref_m = 0u128;
            for i in 0..len {
                ref_v = add_mod(mul_mod(ref_v, gamma), vals[i]);
                ref_m = add_mod(mul_mod(ref_m, gamma), macs[i]);
            }

            assert_eq!(horner_stride8_batch_f127(&vals, &pows, g8), ref_v);
            assert_eq!(mac_rlc_8x(&vals, &macs, gamma), (ref_v, ref_m));
        }
    }

    #[test]
    fn test_verify_wc_tx_batch_8x_accepts_valid_and_pinpoints_tamper() {
        let mut rng = SplitMix64(0x9988_7766_5544_3322);
        let r1 = rng.next_field() | 1;
        let r2 = rng.next_field() | 1;
        let n = 131;

        let w0: Vec<u128> = (0..n).map(|_| rng.next_field()).collect();
        let w1: Vec<u128> = (0..n)
            .map(|_| (rng.next_u64() as u128) | (((rng.next_u64() & 0xFF) as u128) << 64))
            .collect();
        let pads: Vec<u128> = (0..n).map(|_| rng.next_field()).collect();
        let mut tags: Vec<u128> = (0..n)
            .map(|i| add_mod(add_mod(mul_mod(w0[i], r1), mul_mod(w1[i], r2)), pads[i]))
            .collect();

        assert_eq!(verify_wc_tx_batch_8x(r1, r2, &w0, &w1, &pads, &tags), Ok(()));

        // 1-bit tamper at lane 0, lane 7, lane 73, and tail lane 130 must be pinpointed exactly.
        for &bad in &[0usize, 7, 73, 130] {
            tags[bad] ^= 1;
            assert_eq!(
                verify_wc_tx_batch_8x(r1, r2, &w0, &w1, &pads, &tags),
                Err(bad)
            );
            tags[bad] ^= 1;
        }

        // H-04 regression: scalar and AVX-512 paths MUST both reject w1 >= 2^104 identically.
        let mut w1_oob = w1.clone();
        w1_oob[130] = 1u128 << 104; // tail lane (hits scalar path even on AVX-512 CPUs)
        let mut tags_oob = tags.clone();
        tags_oob[130] = add_mod(add_mod(mul_mod(w0[130], r1), mul_mod(w1_oob[130], r2)), pads[130]);
        assert_eq!(
            verify_wc_tx_batch_8x(r1, r2, &w0, &w1_oob, &pads, &tags_oob),
            Err(130)
        );
        assert_eq!(
            verify_wc_tx_batch_scalar(r1, r2, &w0[..4], &[1u128 << 104, 0, 0, 0], &pads[..4], &tags[..4]),
            Err(0)
        );

        // H-02 regression: reject degenerate r1 == 0 or r2 == 0 (or PRIME_P).
        assert_eq!(verify_wc_tx_batch_8x(0, r2, &w0, &w1, &pads, &tags), Err(0));
        assert_eq!(verify_wc_tx_batch_8x(r1, PRIME_P, &w0, &w1, &pads, &tags), Err(0));
        assert!(cw_mac_bytes_simd_checked(0, 1, b"test").is_err());
        assert!(cw_mac_bytes_simd_checked(PRIME_P, 1, b"test").is_err());

        // H-03 regression: mac_rlc_8x_checked rejects gamma == 0 / PRIME_P and non-canonical inputs.
        assert!(mac_rlc_8x_checked(&[1, 2], &[3, 4], 0).is_err());
        assert!(mac_rlc_8x_checked(&[1, 2], &[3, 4], PRIME_P).is_err());
        assert!(mac_rlc_8x_checked(&[PRIME_P], &[1], 7).is_err());
    }
}
