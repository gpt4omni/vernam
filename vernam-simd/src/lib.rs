//! Isolated `#![no_std]` leaf crate for pure fixed-size `[u64; 8]` / `[u128; 8]`
//! 8-wide `F_(2^127 - 1)` arithmetic using AVX-512IFMA (`(52, 52, 23)` limb radix)
//! with a branchless scalar fallback.
//!
//! Security boundary:
//! - Zero external crate dependencies.
//! - Zero dependency on `vernam-primitives`, `vernam-kernel`, or `vernam-persist`.
//! - Operates strictly on stack-value `[u128; 8]` / `[u64; 8]` arrays; holds zero raw
//!   pointers to any account, ledger, or consensus state memory.

#![no_std]

use core::fmt;
use core::sync::atomic::{Ordering, compiler_fence};

/// Mersenne prime modulus `P = 2^127 - 1`.
pub const PRIME_P: u128 = (1u128 << 127) - 1;

/// 52-bit limb mask (`2^52 - 1`).
pub const MASK_52: u64 = (1u64 << 52) - 1;

/// 23-bit top-limb mask (`2^23 - 1`).
pub const MASK_23: u64 = (1u64 << 23) - 1;

/// Branchless reduction of any `u128` modulo `PRIME_P = 2^127 - 1` into `[0, PRIME_P)`.
#[inline(always)]
const fn reduce_scalar(x: u128) -> u128 {
    let r = (x & PRIME_P) + (x >> 127);
    let carry = (r + 1) >> 127;
    (r + carry) & PRIME_P
}

#[inline(always)]
const fn add_mod_scalar(a: u128, b: u128) -> u128 {
    let (s, c) = a.overflowing_add(b);
    let r = (s & PRIME_P) + (s >> 127) + ((c as u128) << 1);
    let carry = (r + 1) >> 127;
    (r + carry) & PRIME_P
}

#[inline(always)]
const fn sub_mod_scalar(a: u128, b: u128) -> u128 {
    let a = reduce_scalar(a);
    let b = reduce_scalar(b);
    let r = a + (PRIME_P - b);
    let carry = (r + 1) >> 127;
    (r + carry) & PRIME_P
}

#[inline(always)]
const fn mul_mod_scalar(a: u128, b: u128) -> u128 {
    let a = reduce_scalar(a);
    let b = reduce_scalar(b);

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
    reduce_scalar(u)
}

/// Detect AVX-512F + AVX-512IFMA + OS ZMM state support cleanly in `#![no_std]`.
#[inline]
pub fn has_avx512ifma() -> bool {
    #[cfg(target_arch = "x86_64")]
    {
        let max_leaf = core::arch::x86_64::__cpuid(0).eax;
        if max_leaf < 7 {
            return false;
        }
        // Leaf 1 ECX bit 27: OSXSAVE (required before executing XGETBV).
        let leaf1 = core::arch::x86_64::__cpuid(1);
        if (leaf1.ecx & (1u32 << 27)) == 0 {
            return false;
        }
        // Check XCR0 bits: XMM(1), YMM(2), opmask(5), ZMM_Hi256(6), Hi16_ZMM(7) -> 0xE6.
        let eax: u32;
        let _edx: u32;
        // SAFETY: OSXSAVE bit in CPUID leaf 1 ECX confirmed XGETBV is enabled by CPU and OS.
        unsafe {
            core::arch::asm!(
                "xgetbv",
                in("ecx") 0u32,
                out("eax") eax,
                out("edx") _edx,
                options(nomem, nostack, preserves_flags)
            );
        }
        if (eax & 0xE6) != 0xE6 {
            return false;
        }
        // Leaf 7 subleaf 0 EBX: bit 16 = AVX512F, bit 21 = AVX512IFMA.
        let leaf7 = core::arch::x86_64::__cpuid_count(7, 0);
        let req = (1u32 << 16) | (1u32 << 21);
        (leaf7.ebx & req) == req
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        false
    }
}

/// Returns the active runtime-dispatched backend name (`"avx512ifma"` or `"scalar"`).
#[inline]
pub fn active_backend_name() -> &'static str {
    if has_avx512ifma() {
        "avx512ifma"
    } else {
        "scalar"
    }
}

/// Eight canonical `F_(2^127 - 1)` elements in cache-line-aligned `(52, 52, 23)` limb radix.
///
/// Private limb arrays prevent external callers from forging non-canonical limbs.
/// Redacts `Debug` output to prevent accidental leakage of secret shares.
#[repr(C, align(64))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Field8x {
    l0: [u64; 8],
    l1: [u64; 8],
    l2: [u64; 8],
}

impl fmt::Debug for Field8x {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Field8x")
            .field("lanes", &"[REDACTED; 8]")
            .finish()
    }
}

impl Field8x {
    /// All-zero 8-lane vector.
    pub const ZERO: Self = Self {
        l0: [0u64; 8],
        l1: [0u64; 8],
        l2: [0u64; 8],
    };

    /// All-one 8-lane vector.
    pub const ONE: Self = Self {
        l0: [1u64; 8],
        l1: [0u64; 8],
        l2: [0u64; 8],
    };

    /// Broadcast a single field element (reduced mod `PRIME_P`) to all 8 lanes.
    #[inline(always)]
    pub const fn splat(val: u128) -> Self {
        let v = reduce_scalar(val);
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
        let mut i = 0usize;
        while i < 8 {
            let v = reduce_scalar(vals[i]);
            l0[i] = (v as u64) & MASK_52;
            l1[i] = ((v >> 52) as u64) & MASK_52;
            l2[i] = ((v >> 104) as u64) & MASK_23;
            i += 1;
        }
        Self { l0, l1, l2 }
    }

    /// Unpack 8 canonical `u128` elements strictly in `[0, PRIME_P)`.
    #[inline(always)]
    pub const fn to_u128_array(&self) -> [u128; 8] {
        let mut out = [0u128; 8];
        let mut i = 0usize;
        while i < 8 {
            let v = ((self.l0[i] & MASK_52) as u128)
                | (((self.l1[i] & MASK_52) as u128) << 52)
                | (((self.l2[i] & MASK_23) as u128) << 104);
            out[i] = reduce_scalar(v);
            i += 1;
        }
        out
    }

    /// Returns `true` iff every lane satisfies strict canonical `(52, 52, 23)` bounds
    /// and no lane encodes `PRIME_P = (MASK_52, MASK_52, MASK_23)`.
    #[inline]
    pub const fn is_canonical_limbs(&self) -> bool {
        let mut i = 0usize;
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

    /// Volatile wipe of all 24 limb words with a trailing `SeqCst` compiler fence.
    #[inline(never)]
    pub fn zeroize(&mut self) {
        let mut i = 0usize;
        while i < 8 {
            // SAFETY: Valid uniquely borrowed stack/struct elements.
            unsafe {
                core::ptr::write_volatile(&mut self.l0[i], 0u64);
                core::ptr::write_volatile(&mut self.l1[i], 0u64);
                core::ptr::write_volatile(&mut self.l2[i], 0u64);
            }
            i += 1;
        }
        compiler_fence(Ordering::SeqCst);
    }

    /// 8-wide canonical modular addition `(self + rhs) mod PRIME_P`.
    #[inline]
    pub fn add_mod(&self, rhs: &Self) -> Self {
        #[cfg(target_arch = "x86_64")]
        if has_avx512ifma() {
            // SAFETY: `has_avx512ifma()` verified AVX-512F + AVX-512IFMA + OS ZMM support.
            return unsafe { avx512::add_mod_field8x(self, rhs) };
        }
        let a = self.to_u128_array();
        let b = rhs.to_u128_array();
        let mut out = [0u128; 8];
        let mut i = 0usize;
        while i < 8 {
            out[i] = add_mod_scalar(a[i], b[i]);
            i += 1;
        }
        Self::from_u128_array(out)
    }

    /// 8-wide canonical modular subtraction `(self - rhs) mod PRIME_P`.
    #[inline]
    pub fn sub_mod(&self, rhs: &Self) -> Self {
        #[cfg(target_arch = "x86_64")]
        if has_avx512ifma() {
            // SAFETY: `has_avx512ifma()` verified AVX-512F + AVX-512IFMA + OS ZMM support.
            return unsafe { avx512::sub_mod_field8x(self, rhs) };
        }
        let a = self.to_u128_array();
        let b = rhs.to_u128_array();
        let mut out = [0u128; 8];
        let mut i = 0usize;
        while i < 8 {
            out[i] = sub_mod_scalar(a[i], b[i]);
            i += 1;
        }
        Self::from_u128_array(out)
    }

    /// 8-wide canonical modular multiplication `(self * rhs) mod PRIME_P`.
    #[inline]
    pub fn mul_mod(&self, rhs: &Self) -> Self {
        #[cfg(target_arch = "x86_64")]
        if has_avx512ifma() {
            // SAFETY: `has_avx512ifma()` verified AVX-512F + AVX-512IFMA + OS ZMM support.
            return unsafe { avx512::mul_mod_field8x(self, rhs) };
        }
        let a = self.to_u128_array();
        let b = rhs.to_u128_array();
        let mut out = [0u128; 8];
        let mut i = 0usize;
        while i < 8 {
            out[i] = mul_mod_scalar(a[i], b[i]);
            i += 1;
        }
        Self::from_u128_array(out)
    }

    /// 8-wide canonical fused multiply-add `(acc + self * rhs) mod PRIME_P`.
    #[inline]
    pub fn fma_mod(&self, rhs: &Self, acc: &Self) -> Self {
        #[cfg(target_arch = "x86_64")]
        if has_avx512ifma() {
            // SAFETY: `has_avx512ifma()` verified AVX-512F + AVX-512IFMA + OS ZMM support.
            return unsafe { avx512::fma_mod_field8x(acc, self, rhs) };
        }
        let c = acc.to_u128_array();
        let a = self.to_u128_array();
        let b = rhs.to_u128_array();
        let mut out = [0u128; 8];
        let mut i = 0usize;
        while i < 8 {
            out[i] = add_mod_scalar(c[i], mul_mod_scalar(a[i], b[i]));
            i += 1;
        }
        Self::from_u128_array(out)
    }

    /// 8-wide canonical modular scalar multiplication `(self * scalar) mod PRIME_P`.
    #[inline]
    pub fn mul_scalar(&self, scalar: u128) -> Self {
        let s = Self::splat(scalar);
        self.mul_mod(&s)
    }
}

/// 8-wide canonical addition `(a[i] + b[i]) mod PRIME_P` on fixed stack arrays.
#[inline]
pub fn add_mod_8x(a: &[u128; 8], b: &[u128; 8]) -> [u128; 8] {
    let fa = Field8x::from_u128_array(*a);
    let fb = Field8x::from_u128_array(*b);
    fa.add_mod(&fb).to_u128_array()
}

/// 8-wide canonical subtraction `(a[i] - b[i]) mod PRIME_P` on fixed stack arrays.
#[inline]
pub fn sub_mod_8x(a: &[u128; 8], b: &[u128; 8]) -> [u128; 8] {
    let fa = Field8x::from_u128_array(*a);
    let fb = Field8x::from_u128_array(*b);
    fa.sub_mod(&fb).to_u128_array()
}

/// 8-wide canonical multiplication `(a[i] * b[i]) mod PRIME_P` on fixed stack arrays.
#[inline]
pub fn mul_mod_8x(a: &[u128; 8], b: &[u128; 8]) -> [u128; 8] {
    let fa = Field8x::from_u128_array(*a);
    let fb = Field8x::from_u128_array(*b);
    fa.mul_mod(&fb).to_u128_array()
}

/// 8-wide canonical fused multiply-add `(acc[i] + a[i] * b[i]) mod PRIME_P` on fixed stack arrays.
#[inline]
pub fn fma_mod_8x(acc: &[u128; 8], a: &[u128; 8], b: &[u128; 8]) -> [u128; 8] {
    let facc = Field8x::from_u128_array(*acc);
    let fa = Field8x::from_u128_array(*a);
    let fb = Field8x::from_u128_array(*b);
    fa.fma_mod(&fb, &facc).to_u128_array()
}

/// 8-wide canonical scalar multiplication `(a[i] * scalar) mod PRIME_P` on fixed stack arrays.
#[inline]
pub fn mul_scalar_8x(a: &[u128; 8], scalar: u128) -> [u128; 8] {
    let fa = Field8x::from_u128_array(*a);
    fa.mul_scalar(scalar).to_u128_array()
}

#[cfg(target_arch = "x86_64")]
mod avx512 {
    use core::arch::x86_64::{
        __m512i, _mm512_add_epi64, _mm512_and_si512, _mm512_cmpeq_epi64_mask, _mm512_loadu_si512,
        _mm512_madd52hi_epu64, _mm512_madd52lo_epu64, _mm512_maskz_mov_epi64, _mm512_set1_epi64,
        _mm512_setzero_si512, _mm512_slli_epi64, _mm512_srli_epi64, _mm512_storeu_si512,
        _mm512_sub_epi64,
    };

    use super::{Field8x, MASK_23, MASK_52};

    #[target_feature(enable = "avx512f", enable = "avx512ifma")]
    #[inline]
    unsafe fn load_field8x(f: &Field8x) -> (__m512i, __m512i, __m512i) {
        let m52 = _mm512_set1_epi64(MASK_52 as i64);
        let m23 = _mm512_set1_epi64(MASK_23 as i64);
        // SAFETY: `f.l0`, `f.l1`, `f.l2` are fixed-size `[u64; 8]` (64 bytes each).
        unsafe {
            (
                _mm512_and_si512(_mm512_loadu_si512(f.l0.as_ptr().cast()), m52),
                _mm512_and_si512(_mm512_loadu_si512(f.l1.as_ptr().cast()), m52),
                _mm512_and_si512(_mm512_loadu_si512(f.l2.as_ptr().cast()), m23),
            )
        }
    }

    #[target_feature(enable = "avx512f", enable = "avx512ifma")]
    #[inline]
    unsafe fn store_field8x(r0: __m512i, r1: __m512i, r2: __m512i) -> Field8x {
        let mut out = Field8x::ZERO;
        // SAFETY: `out.l0`, `out.l1`, `out.l2` are fixed-size `[u64; 8]` (64 bytes each).
        unsafe {
            _mm512_storeu_si512(out.l0.as_mut_ptr().cast(), r0);
            _mm512_storeu_si512(out.l1.as_mut_ptr().cast(), r1);
            _mm512_storeu_si512(out.l2.as_mut_ptr().cast(), r2);
        }
        out
    }

    #[target_feature(enable = "avx512f", enable = "avx512ifma")]
    #[inline]
    unsafe fn canonicalize_zmm(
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

    #[target_feature(enable = "avx512f", enable = "avx512ifma")]
    #[inline]
    unsafe fn add_mod_zmm(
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

    #[target_feature(enable = "avx512f", enable = "avx512ifma")]
    #[inline]
    unsafe fn fma_mod_zmm(
        acc0: __m512i,
        acc1: __m512i,
        acc2: __m512i,
        x0: __m512i,
        x1: __m512i,
        x2: __m512i,
        y0: __m512i,
        y1: __m512i,
        y2: __m512i,
    ) -> (__m512i, __m512i, __m512i) {
        let m52 = _mm512_set1_epi64(MASK_52 as i64);
        let m23 = _mm512_set1_epi64(MASK_23 as i64);
        let x2_s = _mm512_slli_epi64(x2, 29);
        let y2_s = _mm512_slli_epi64(y2, 29);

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

        // Weight 2^156 === 2^29 (mod P): hi(x0*y2 + x1*y1 + x2*y0)
        let mut t3 = _mm512_madd52hi_epu64(_mm512_setzero_si512(), x0, y2);
        t3 = _mm512_madd52hi_epu64(t3, x1, y1);
        t3 = _mm512_madd52hi_epu64(t3, x2, y0);

        // Fold t3 * 2^29 into t0 and t1.
        t0 = _mm512_add_epi64(t0, _mm512_slli_epi64(_mm512_and_si512(t3, m23), 29));
        t1 = _mm512_add_epi64(t1, _mm512_srli_epi64(t3, 23));

        // Carry propagation t0 -> t1 -> t2 -> t0 (2^127 === 1).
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

    #[target_feature(enable = "avx512f", enable = "avx512ifma")]
    pub unsafe fn add_mod_field8x(a: &Field8x, b: &Field8x) -> Field8x {
        unsafe {
            let (a0, a1, a2) = load_field8x(a);
            let (b0, b1, b2) = load_field8x(b);
            let (r0, r1, r2) = add_mod_zmm(a0, a1, a2, b0, b1, b2);
            store_field8x(r0, r1, r2)
        }
    }

    #[target_feature(enable = "avx512f", enable = "avx512ifma")]
    pub unsafe fn sub_mod_field8x(a: &Field8x, b: &Field8x) -> Field8x {
        let m52 = _mm512_set1_epi64(MASK_52 as i64);
        let m23 = _mm512_set1_epi64(MASK_23 as i64);
        unsafe {
            let (a0, a1, a2) = load_field8x(a);
            let (b0, b1, b2) = load_field8x(b);
            let nb0 = _mm512_sub_epi64(m52, b0);
            let nb1 = _mm512_sub_epi64(m52, b1);
            let nb2 = _mm512_sub_epi64(m23, b2);
            let (r0, r1, r2) = add_mod_zmm(a0, a1, a2, nb0, nb1, nb2);
            store_field8x(r0, r1, r2)
        }
    }

    #[target_feature(enable = "avx512f", enable = "avx512ifma")]
    pub unsafe fn mul_mod_field8x(a: &Field8x, b: &Field8x) -> Field8x {
        let zero = _mm512_setzero_si512();
        unsafe {
            let (a0, a1, a2) = load_field8x(a);
            let (b0, b1, b2) = load_field8x(b);
            let (r0, r1, r2) = fma_mod_zmm(zero, zero, zero, a0, a1, a2, b0, b1, b2);
            store_field8x(r0, r1, r2)
        }
    }

    #[target_feature(enable = "avx512f", enable = "avx512ifma")]
    pub unsafe fn fma_mod_field8x(acc: &Field8x, a: &Field8x, b: &Field8x) -> Field8x {
        unsafe {
            let (c0, c1, c2) = load_field8x(acc);
            let (a0, a1, a2) = load_field8x(a);
            let (b0, b1, b2) = load_field8x(b);
            let (r0, r1, r2) = fma_mod_zmm(c0, c1, c2, a0, a1, a2, b0, b1, b2);
            store_field8x(r0, r1, r2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn next_u128(state: &mut u64) -> u128 {
        let mut step = || {
            *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let z = *state;
            (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9)
        };
        ((step() as u128) << 64) | (step() as u128)
    }

    #[test]
    fn test_simd_boundary_values_bit_exact() {
        let boundaries: [u128; 16] = [
            0,
            1,
            2,
            (1u128 << 52) - 1,
            1u128 << 52,
            (1u128 << 64) - 1,
            1u128 << 64,
            (1u128 << 104) - 1,
            1u128 << 104,
            PRIME_P - 2,
            PRIME_P - 1,
            PRIME_P,
            PRIME_P + 1,
            PRIME_P + 42,
            u128::MAX - 1,
            u128::MAX,
        ];

        let mut a = [0u128; 8];
        let mut b = [0u128; 8];
        let mut acc = [0u128; 8];

        for shift in 0..16 {
            for lane in 0..8 {
                a[lane] = boundaries[(lane + shift) % 16];
                b[lane] = boundaries[(lane * 3 + shift) % 16];
                acc[lane] = boundaries[(lane * 5 + shift) % 16];
            }

            let sum = add_mod_8x(&a, &b);
            let diff = sub_mod_8x(&a, &b);
            let prod = mul_mod_8x(&a, &b);
            let fma = fma_mod_8x(&acc, &a, &b);
            let scaled = mul_scalar_8x(&a, boundaries[shift]);

            for lane in 0..8 {
                assert_eq!(sum[lane], add_mod_scalar(a[lane], b[lane]));
                assert_eq!(diff[lane], sub_mod_scalar(a[lane], b[lane]));
                assert_eq!(prod[lane], mul_mod_scalar(a[lane], b[lane]));
                assert_eq!(
                    fma[lane],
                    add_mod_scalar(acc[lane], mul_mod_scalar(a[lane], b[lane]))
                );
                assert_eq!(scaled[lane], mul_mod_scalar(a[lane], boundaries[shift]));
                assert!(sum[lane] < PRIME_P);
                assert!(diff[lane] < PRIME_P);
                assert!(prod[lane] < PRIME_P);
                assert!(fma[lane] < PRIME_P);
                assert!(scaled[lane] < PRIME_P);
            }
        }
    }

    #[test]
    fn test_simd_randomized_parity_and_canonical_limbs() {
        let mut rng = 0x5EED_CAFE_1234_5678u64;
        for _ in 0..512 {
            let mut a = [0u128; 8];
            let mut b = [0u128; 8];
            let mut acc = [0u128; 8];
            for i in 0..8 {
                a[i] = next_u128(&mut rng);
                b[i] = next_u128(&mut rng);
                acc[i] = next_u128(&mut rng);
            }
            let fa = Field8x::from_u128_array(a);
            let fb = Field8x::from_u128_array(b);
            let facc = Field8x::from_u128_array(acc);
            assert!(fa.is_canonical_limbs());
            assert!(fb.is_canonical_limbs());

            let f_add = fa.add_mod(&fb);
            let f_sub = fa.sub_mod(&fb);
            let f_mul = fa.mul_mod(&fb);
            let f_fma = fa.fma_mod(&fb, &facc);
            assert!(f_add.is_canonical_limbs());
            assert!(f_sub.is_canonical_limbs());
            assert!(f_mul.is_canonical_limbs());
            assert!(f_fma.is_canonical_limbs());

            let out_add = f_add.to_u128_array();
            let out_sub = f_sub.to_u128_array();
            let out_mul = f_mul.to_u128_array();
            let out_fma = f_fma.to_u128_array();
            for i in 0..8 {
                assert_eq!(out_add[i], add_mod_scalar(a[i], b[i]));
                assert_eq!(out_sub[i], sub_mod_scalar(a[i], b[i]));
                assert_eq!(out_mul[i], mul_mod_scalar(a[i], b[i]));
                assert_eq!(
                    out_fma[i],
                    add_mod_scalar(acc[i], mul_mod_scalar(a[i], b[i]))
                );
            }
        }
        let mut z = Field8x::ONE;
        z.zeroize();
        assert_eq!(z, Field8x::ZERO);
        let backend = active_backend_name();
        assert!(backend == "avx512ifma" || backend == "scalar");
    }
}
