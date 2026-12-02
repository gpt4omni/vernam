//! Branchless, panic-free Mersenne prime field `F_(2^127 - 1)` arithmetic (`#![no_std]`,
//! `#![forbid(unsafe_code)]`), typed `PublicField` vs `SecretField` newtypes, and the
//! portable `(52, 52, 23)` `ifma_model` matching AVX-512IFMA bit-for-bit.

use core::fmt;
use core::mem::size_of;

use vernam_mem::{
    ZeroizeSlot, ct_barrier_u128, ct_eq_bytes_barrier, ct_eq_u128_barrier, volatile_zero_u128,
    volatile_zero_u128_unscoped,
};

/// Mersenne prime modulus `p = 2^127 - 1`.
pub const PRIME_P: u128 = (1u128 << 127) - 1;

/// Errors produced when constructing canonical or non-zero field elements.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FieldError {
    /// Input value was `>= PRIME_P`.
    NonCanonical,
    /// Input value was `0` where a non-zero element in `[1, PRIME_P)` was required.
    ZeroValue,
}

/// Returns `true` iff `x` is a canonical element in `[0, PRIME_P)`.
#[inline(always)]
pub const fn is_canonical(x: u128) -> bool {
    x < PRIME_P
}

/// Branchless reduction of any `u128` modulo `PRIME_P = 2^127 - 1` into `[0, PRIME_P)`.
#[inline(always)]
pub const fn reduce(x: u128) -> u128 {
    let r = (x & PRIME_P) + (x >> 127);
    let carry = (r + 1) >> 127;
    (r + carry) & PRIME_P
}

/// Branchless `(a + b) mod PRIME_P`, exact and overflow-free for all `u128` inputs.
#[inline(always)]
pub const fn add_mod(a: u128, b: u128) -> u128 {
    let (s, c) = a.overflowing_add(b);
    let r = (s & PRIME_P) + (s >> 127) + ((c as u128) << 1);
    let carry = (r + 1) >> 127;
    (r + carry) & PRIME_P
}

/// Branchless `(a - b) mod PRIME_P`, exact and underflow-free for all `u128` inputs.
#[inline(always)]
pub const fn sub_mod(a: u128, b: u128) -> u128 {
    let a = reduce(a);
    let b = reduce(b);
    let r = a + (PRIME_P - b);
    let carry = (r + 1) >> 127;
    (r + carry) & PRIME_P
}

/// Branchless exact `(a * b) mod PRIME_P` without overflow or division.
#[inline(always)]
pub const fn mul_mod(a: u128, b: u128) -> u128 {
    let a = reduce(a);
    let b = reduce(b);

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
    reduce(u)
}

/// Const-compatible branchless selection helper (public-exponent / `const` contexts only).
#[inline(always)]
pub const fn ct_select_u128(cond: u128, a: u128, b: u128) -> u128 {
    let is_nonzero = (cond | cond.wrapping_neg()) >> 127;
    let mask = 0u128.wrapping_sub(is_nonzero);
    (a & mask) | (b & !mask)
}

/// Barrier-hardened constant-time selection safe for secret conditions.
#[inline(never)]
pub fn ct_select_u128_barrier(cond: u128, a: u128, b: u128) -> u128 {
    let c = ct_barrier_u128(cond);
    let is_nonzero = (c | c.wrapping_neg()) >> 127;
    let mask = ct_barrier_u128(0u128.wrapping_sub(is_nonzero));
    ct_barrier_u128((ct_barrier_u128(a) & mask) | (ct_barrier_u128(b) & !mask))
}

/// Constant-time equality comparison for two `u128` values using register barriers.
#[inline(never)]
pub fn ct_eq_u128(a: u128, b: u128) -> bool {
    ct_eq_u128_barrier(a, b)
}

/// Constant-time 16-byte tag equality comparison using register barriers.
#[inline(never)]
pub fn ct_eq_16(a: &[u8; 16], b: &[u8; 16]) -> bool {
    ct_eq_bytes_barrier(a, b)
}

/// Const-compatible modular exponentiation `base^exp mod PRIME_P` for public exponents.
pub const fn pow_mod(mut base: u128, mut exp: u128) -> u128 {
    let mut result = 1u128;
    base = reduce(base);
    let mut i = 0u32;
    while i < 128 {
        let prod = mul_mod(result, base);
        result = ct_select_u128(exp & 1, prod, result);
        base = mul_mod(base, base);
        exp >>= 1;
        i += 1;
    }
    result
}

/// Barrier-hardened constant-time modular exponentiation `base^exp mod PRIME_P` safe for
/// secret exponents (fixed 128-step ladder).
#[inline(never)]
pub fn ct_pow_mod(base: u128, exp: u128) -> u128 {
    let mut result = 1u128;
    let mut b = ct_barrier_u128(reduce(base));
    let mut e = ct_barrier_u128(exp);
    let mut i = 0u32;
    while i < 128 {
        let prod = mul_mod(result, b);
        result = ct_select_u128_barrier(e & 1, prod, result);
        b = mul_mod(b, b);
        e = ct_barrier_u128(e >> 1);
        i += 1;
    }
    ct_barrier_u128(result)
}

/// Panic-free multiplicative inverse `a^(-1) mod PRIME_P` via Fermat's Little Theorem.
/// Returns `None` iff `a === 0 (mod PRIME_P)`.
#[inline]
pub const fn inv_mod(a: u128) -> Option<u128> {
    let r = reduce(a);
    if r == 0 {
        None
    } else {
        Some(pow_mod(r, PRIME_P - 2))
    }
}

/// Public canonical element in `[0, PRIME_P)` (challenges, domain tags, public sums).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct PublicField(u128);

impl PublicField {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    /// Construct a validated canonical public element in `[0, PRIME_P)`.
    #[inline(always)]
    pub const fn new(raw: u128) -> Result<Self, FieldError> {
        if raw < PRIME_P {
            Ok(Self(raw))
        } else {
            Err(FieldError::NonCanonical)
        }
    }

    /// Construct from any `u64` (always strictly less than `PRIME_P`).
    #[inline(always)]
    pub const fn from_u64(v: u64) -> Self {
        Self(v as u128)
    }

    /// Reduce an arbitrary `u128` modulo `PRIME_P` into a canonical `PublicField`.
    #[inline(always)]
    pub const fn reduce_from(raw: u128) -> Self {
        Self(reduce(raw))
    }

    #[inline(always)]
    pub const fn as_u128(self) -> u128 {
        self.0
    }

    #[inline(always)]
    pub const fn is_zero(self) -> bool {
        self.0 == 0
    }

    #[inline(always)]
    pub const fn add(self, rhs: Self) -> Self {
        Self(add_mod(self.0, rhs.0))
    }

    #[inline(always)]
    pub const fn sub(self, rhs: Self) -> Self {
        Self(sub_mod(self.0, rhs.0))
    }

    #[inline(always)]
    pub const fn mul(self, rhs: Self) -> Self {
        Self(mul_mod(self.0, rhs.0))
    }

    #[inline(always)]
    pub const fn neg(self) -> Self {
        Self(sub_mod(0, self.0))
    }

    #[inline(always)]
    pub const fn to_nonzero(self) -> Result<NonZeroPublicField, FieldError> {
        if self.0 == 0 {
            Err(FieldError::ZeroValue)
        } else {
            Ok(NonZeroPublicField(self.0))
        }
    }
}

/// Public non-zero canonical element in `[1, PRIME_P)` supporting total, panic-free `.inv()`.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct NonZeroPublicField(u128);

impl NonZeroPublicField {
    pub const ONE: Self = Self(1);

    /// Construct a validated canonical non-zero public element in `[1, PRIME_P)`.
    #[inline(always)]
    pub const fn new(raw: u128) -> Result<Self, FieldError> {
        if raw == 0 {
            Err(FieldError::ZeroValue)
        } else if raw < PRIME_P {
            Ok(Self(raw))
        } else {
            Err(FieldError::NonCanonical)
        }
    }

    #[inline(always)]
    pub const fn as_public(self) -> PublicField {
        PublicField(self.0)
    }

    #[inline(always)]
    pub const fn as_u128(self) -> u128 {
        self.0
    }

    /// Total, panic-free multiplicative inverse in `[1, PRIME_P)`.
    #[inline]
    pub const fn inv(self) -> Self {
        Self(pow_mod(self.0, PRIME_P - 2))
    }

    /// Product of two non-zero elements in a prime field is always non-zero.
    #[inline(always)]
    pub const fn mul(self, rhs: Self) -> Self {
        Self(mul_mod(self.0, rhs.0))
    }
}

/// Secret canonical element in `[0, PRIME_P)` (SPDZ shares, MAC tags, OTP/CW pads, keys).
///
/// Security invariants enforced by the Rust type system:
/// - Does NOT implement `PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Hash`, `Copy`, or `Clone`.
/// - Constant-time comparison is exposed ONLY via [`SecretField::ct_eq`].
/// - `Debug` is permanently redacted.
/// - Volatile-zeroizes its backing `u128` via `vernam_mem::volatile_zero_u128` on `Drop`.
#[repr(transparent)]
pub struct SecretField(u128);

impl SecretField {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    /// Construct a validated canonical secret field element in `[0, PRIME_P)`.
    #[inline(always)]
    pub const fn new(raw: u128) -> Result<Self, FieldError> {
        if raw < PRIME_P {
            Ok(Self(raw))
        } else {
            Err(FieldError::NonCanonical)
        }
    }

    /// Reduce an arbitrary `u128` modulo `PRIME_P` into a canonical `SecretField`.
    #[inline(always)]
    pub const fn reduce_from(raw: u128) -> Self {
        Self(reduce(raw))
    }

    /// Explicit duplication for audited algebraic fan-out (never implicit `Copy`/`Clone`).
    #[inline(always)]
    pub const fn duplicate(&self) -> Self {
        Self(self.0)
    }

    #[inline(always)]
    pub const fn add(&self, rhs: &Self) -> Self {
        Self(add_mod(self.0, rhs.0))
    }

    #[inline(always)]
    pub const fn sub(&self, rhs: &Self) -> Self {
        Self(sub_mod(self.0, rhs.0))
    }

    #[inline(always)]
    pub const fn mul(&self, rhs: &Self) -> Self {
        Self(mul_mod(self.0, rhs.0))
    }

    #[inline(always)]
    pub const fn add_public(&self, rhs: PublicField) -> Self {
        Self(add_mod(self.0, rhs.0))
    }

    #[inline(always)]
    pub const fn sub_public(&self, rhs: PublicField) -> Self {
        Self(sub_mod(self.0, rhs.0))
    }

    #[inline(always)]
    pub const fn mul_public(&self, rhs: PublicField) -> Self {
        Self(mul_mod(self.0, rhs.0))
    }

    /// Constant-time equality comparison using register barriers in `vernam-mem`.
    #[inline(never)]
    pub fn ct_eq(&self, rhs: &Self) -> bool {
        ct_eq_u128_barrier(self.0, rhs.0)
    }

    /// Constant-time equality check against a public field element.
    #[inline(never)]
    pub fn ct_eq_public(&self, rhs: PublicField) -> bool {
        ct_eq_u128_barrier(self.0, rhs.0)
    }

    /// Constant-time conditional selection (`if cond != 0 { a } else { b }`).
    #[inline(never)]
    pub fn ct_select(cond: u128, a: &Self, b: &Self) -> Self {
        Self(ct_select_u128_barrier(cond, a.0, b.0))
    }

    /// Explicitly declassify this secret into a `PublicField` (e.g. after authenticated opening).
    #[inline(always)]
    pub const fn declassify_public(&self) -> PublicField {
        PublicField(self.0)
    }

    /// Unscoped volatile wipe for tight bulk scrubs followed by `vernam_mem::scrub_fence()`.
    #[inline(always)]
    pub(crate) fn volatile_zero_unscoped(&mut self) {
        volatile_zero_u128_unscoped(&mut self.0);
    }

    /// Convert to canonical raw `u128` strictly within `vernam-primitives`.
    #[inline(always)]
    pub(crate) const fn raw_internal(&self) -> u128 {
        self.0
    }
}

impl ZeroizeSlot for SecretField {
    #[inline]
    fn zeroize_in_place(&mut self) {
        volatile_zero_u128(&mut self.0);
    }
}

impl Drop for SecretField {
    fn drop(&mut self) {
        volatile_zero_u128(&mut self.0);
    }
}

impl fmt::Debug for SecretField {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SecretField([REDACTED])")
    }
}

/// Secret non-zero canonical element in `[1, PRIME_P)` (CW-MAC slope `r`, BDOZ `k`, blinder `rho`).
///
/// Omits `PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Hash`, `Copy`, and `Clone`, redacts `Debug`,
/// and volatile-zeroizes on `Drop`.
#[repr(transparent)]
pub struct NonZeroSecretField(u128);

impl NonZeroSecretField {
    /// Construct a validated canonical non-zero secret field element in `[1, PRIME_P)`.
    #[inline(always)]
    pub const fn new(raw: u128) -> Result<Self, FieldError> {
        if raw == 0 {
            Err(FieldError::ZeroValue)
        } else if raw < PRIME_P {
            Ok(Self(raw))
        } else {
            Err(FieldError::NonCanonical)
        }
    }

    /// Promote a `SecretField` to `NonZeroSecretField` if non-zero.
    #[inline(always)]
    pub const fn from_secret(val: &SecretField) -> Result<Self, FieldError> {
        Self::new(val.0)
    }

    #[inline(always)]
    pub const fn duplicate(&self) -> Self {
        Self(self.0)
    }

    #[inline(always)]
    pub const fn to_secret(&self) -> SecretField {
        SecretField(self.0)
    }

    /// Constant-time multiplicative inverse in `[1, PRIME_P)`.
    #[inline(never)]
    pub fn ct_inv(&self) -> Self {
        Self(ct_pow_mod(self.0, PRIME_P - 2))
    }

    #[inline(never)]
    pub fn ct_eq(&self, rhs: &Self) -> bool {
        ct_eq_u128_barrier(self.0, rhs.0)
    }

    #[inline(always)]
    pub(crate) const fn raw_internal(&self) -> u128 {
        self.0
    }
}

impl ZeroizeSlot for NonZeroSecretField {
    #[inline]
    fn zeroize_in_place(&mut self) {
        volatile_zero_u128(&mut self.0);
    }
}

impl Drop for NonZeroSecretField {
    fn drop(&mut self) {
        volatile_zero_u128(&mut self.0);
    }
}

impl fmt::Debug for NonZeroSecretField {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("NonZeroSecretField([REDACTED])")
    }
}

// Compile-time Ring 0 layout proofs.
const _: () = {
    assert!(size_of::<PublicField>() == 16);
    assert!(size_of::<NonZeroPublicField>() == 16);
    assert!(size_of::<SecretField>() == 16);
    assert!(size_of::<NonZeroSecretField>() == 16);
};

/// Portable `(52, 52, 23)` IFMA limb arithmetic model for Lean 4 / Kani verification
/// and differential equivalence checking against `vernam-simd` AVX-512IFMA intrinsics.
pub mod ifma_model {
    use super::reduce;

    /// 52-bit limb mask (`2^52 - 1`).
    pub const MASK_52: u64 = (1u64 << 52) - 1;

    /// 23-bit top-limb mask (`2^23 - 1`).
    pub const MASK_23: u64 = (1u64 << 23) - 1;

    /// Decompose any `u128` (reduced mod `PRIME_P`) into canonical `(52, 52, 23)` limbs.
    #[inline(always)]
    pub const fn to_limbs_52_52_23(x: u128) -> [u64; 3] {
        let v = reduce(x);
        [
            (v as u64) & MASK_52,
            ((v >> 52) as u64) & MASK_52,
            ((v >> 104) as u64) & MASK_23,
        ]
    }

    /// Reconstruct a canonical `u128` in `[0, PRIME_P)` from `(52, 52, 23)` limbs.
    #[inline(always)]
    pub const fn from_limbs_52_52_23(limbs: [u64; 3]) -> u128 {
        let v = ((limbs[0] & MASK_52) as u128)
            | (((limbs[1] & MASK_52) as u128) << 52)
            | (((limbs[2] & MASK_23) as u128) << 104);
        reduce(v)
    }

    /// Exact portable model of Intel AVX-512IFMA `vpmadd52luq`:
    /// `acc + (((a & MASK_52) * (b & MASK_52)) & MASK_52)`.
    #[inline(always)]
    pub const fn madd52lo(acc: u64, a: u64, b: u64) -> u64 {
        let prod = ((a & MASK_52) as u128) * ((b & MASK_52) as u128);
        acc.wrapping_add((prod as u64) & MASK_52)
    }

    /// Exact portable model of Intel AVX-512IFMA `vpmadd52huq`:
    /// `acc + (((a & MASK_52) * (b & MASK_52)) >> 52)`.
    #[inline(always)]
    pub const fn madd52hi(acc: u64, a: u64, b: u64) -> u64 {
        let prod = ((a & MASK_52) as u128) * ((b & MASK_52) as u128);
        acc.wrapping_add((prod >> 52) as u64)
    }

    /// Map `(MASK_52, MASK_52, MASK_23)` (`== PRIME_P`) to `(0, 0, 0)` branchlessly.
    #[inline(always)]
    pub const fn canonicalize_limbs(limbs: [u64; 3]) -> [u64; 3] {
        let is_p = (limbs[0] == MASK_52) & (limbs[1] == MASK_52) & (limbs[2] == MASK_23);
        let keep_mask = if is_p { 0u64 } else { u64::MAX };
        [
            limbs[0] & keep_mask,
            limbs[1] & keep_mask,
            limbs[2] & keep_mask,
        ]
    }

    /// Portable `(52, 52, 23)` fused multiply-add `(acc + x * y) mod PRIME_P` matching
    /// `vernam-simd`'s AVX-512IFMA register pipeline instruction-for-instruction.
    #[inline]
    pub const fn fma_mod_ifma_model(acc: [u64; 3], x: [u64; 3], y: [u64; 3]) -> [u64; 3] {
        let x0 = x[0] & MASK_52;
        let x1 = x[1] & MASK_52;
        let x2 = x[2] & MASK_23;
        let y0 = y[0] & MASK_52;
        let y1 = y[1] & MASK_52;
        let y2 = y[2] & MASK_23;

        let x2_s = x2 << 29;
        let y2_s = y2 << 29;

        let mut t0 = madd52lo(acc[0] & MASK_52, x0, y0);
        t0 = madd52lo(t0, x1, y2_s);
        t0 = madd52lo(t0, x2_s, y1);

        let mut t1 = madd52hi(acc[1] & MASK_52, x0, y0);
        t1 = madd52hi(t1, x1, y2_s);
        t1 = madd52hi(t1, x2_s, y1);
        t1 = madd52lo(t1, x0, y1);
        t1 = madd52lo(t1, x1, y0);
        t1 = madd52lo(t1, x2_s, y2);

        let mut t2 = madd52hi(acc[2] & MASK_23, x0, y1);
        t2 = madd52hi(t2, x1, y0);
        t2 = madd52hi(t2, x2_s, y2);
        t2 = madd52lo(t2, x0, y2);
        t2 = madd52lo(t2, x1, y1);
        t2 = madd52lo(t2, x2, y0);

        let mut t3 = madd52hi(0, x0, y2);
        t3 = madd52hi(t3, x1, y1);
        t3 = madd52hi(t3, x2, y0);

        t0 += (t3 & MASK_23) << 29;
        t1 += t3 >> 23;

        let c0 = t0 >> 52;
        let mut r0 = t0 & MASK_52;

        t1 += c0;
        let c1 = t1 >> 52;
        let mut r1 = t1 & MASK_52;

        t2 += c1;
        let c2 = t2 >> 23;
        let mut r2 = t2 & MASK_23;

        r0 += c2;
        let c0b = r0 >> 52;
        r0 &= MASK_52;

        r1 += c0b;
        let c1b = r1 >> 52;
        r1 &= MASK_52;

        r2 += c1b;
        let c2b = r2 >> 23;
        r2 &= MASK_23;
        r0 += c2b;

        canonicalize_limbs([r0, r1, r2])
    }

    /// Portable `(52, 52, 23)` modular multiplication `(a * b) mod PRIME_P`.
    #[inline]
    pub const fn mul_mod_ifma_model(a: u128, b: u128) -> u128 {
        let la = to_limbs_52_52_23(a);
        let lb = to_limbs_52_52_23(b);
        let prod = fma_mod_ifma_model([0, 0, 0], la, lb);
        from_limbs_52_52_23(prod)
    }

    /// Portable `(52, 52, 23)` modular addition `(a + b) mod PRIME_P`.
    #[inline]
    pub const fn add_mod_ifma_model(a: u128, b: u128) -> u128 {
        let la = to_limbs_52_52_23(a);
        let lb = to_limbs_52_52_23(b);

        let s0 = la[0] + lb[0];
        let mut r0 = s0 & MASK_52;
        let c0 = s0 >> 52;

        let s1 = la[1] + lb[1] + c0;
        let mut r1 = s1 & MASK_52;
        let c1 = s1 >> 52;

        let s2 = la[2] + lb[2] + c1;
        let mut r2 = s2 & MASK_23;
        let c2 = s2 >> 23;

        r0 += c2;
        let c0b = r0 >> 52;
        r0 &= MASK_52;

        r1 += c0b;
        let c1b = r1 >> 52;
        r1 &= MASK_52;

        r2 += c1b;
        let c2b = r2 >> 23;
        r2 &= MASK_23;
        r0 += c2b;

        from_limbs_52_52_23(canonicalize_limbs([r0, r1, r2]))
    }

    /// Portable `(52, 52, 23)` modular subtraction `(a - b) mod PRIME_P`.
    #[inline]
    pub const fn sub_mod_ifma_model(a: u128, b: u128) -> u128 {
        let lb = to_limbs_52_52_23(b);
        let neg_b = from_limbs_52_52_23([MASK_52 - lb[0], MASK_52 - lb[1], MASK_23 - lb[2]]);
        add_mod_ifma_model(a, neg_b)
    }
}

#[cfg(test)]
mod tests {
    use super::ifma_model::*;
    use super::*;

    #[test]
    fn test_typed_public_and_secret_fields() {
        assert_eq!(PublicField::new(PRIME_P), Err(FieldError::NonCanonical));
        assert_eq!(NonZeroPublicField::new(0), Err(FieldError::ZeroValue));
        assert!(SecretField::new(PRIME_P).is_err());
        assert!(NonZeroSecretField::new(0).is_err());

        let p = NonZeroPublicField::new(42).unwrap();
        let p_inv = p.inv();
        assert_eq!(p.mul(p_inv), NonZeroPublicField::ONE);

        let s1 = SecretField::new(123456789).unwrap();
        let s2 = SecretField::new(123456789).unwrap();
        let s3 = SecretField::new(987654321).unwrap();
        assert!(s1.ct_eq(&s2));
        assert!(!s1.ct_eq(&s3));
        assert!(s1.add(&s3).ct_eq_public(PublicField::from_u64(123456789 + 987654321)));

        let nz = NonZeroSecretField::new(PRIME_P - 7).unwrap();
        let nz_inv = nz.ct_inv();
        assert!(nz.to_secret().mul(&nz_inv.to_secret()).ct_eq_public(PublicField::ONE));
    }

    #[test]
    fn test_ifma_model_matches_scalar_across_boundaries() {
        let boundaries: [u128; 14] = [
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
            u128::MAX,
        ];
        for &a in &boundaries {
            assert_eq!(from_limbs_52_52_23(to_limbs_52_52_23(a)), reduce(a));
            for &b in &boundaries {
                assert_eq!(mul_mod_ifma_model(a, b), mul_mod(a, b));
                assert_eq!(add_mod_ifma_model(a, b), add_mod(a, b));
                assert_eq!(sub_mod_ifma_model(a, b), sub_mod(a, b));
            }
        }
    }
}
