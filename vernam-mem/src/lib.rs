//! Audited `#![no_std]` leaf crate providing volatile memory zeroization,
//! constant-time compiler/register barriers, and in-place `SecretSlot<T>`.
//!
//! Zero external crate dependencies. All `unsafe` in the Vernam Nest core TCB
//! for memory scrubbing and constant-time value barriers is quarantined here.

#![no_std]

use core::sync::atomic::{Ordering, compiler_fence};

/// Volatile-zero every byte in `buf`, followed by a `SeqCst` compiler fence.
#[inline(never)]
pub fn volatile_zero_bytes(buf: &mut [u8]) {
    for b in buf.iter_mut() {
        // SAFETY: `b` is a valid, aligned, uniquely borrowed mutable reference to `u8`.
        unsafe { core::ptr::write_volatile(b, 0u8) };
    }
    compiler_fence(Ordering::SeqCst);
}

/// Volatile-zero a single `u64`, followed by a `SeqCst` compiler fence.
#[inline(never)]
pub fn volatile_zero_u64(val: &mut u64) {
    // SAFETY: `val` is a valid, aligned, uniquely borrowed mutable reference to `u64`.
    unsafe { core::ptr::write_volatile(val, 0u64) };
    compiler_fence(Ordering::SeqCst);
}

/// Volatile-zero a single `u128`, followed by a `SeqCst` compiler fence.
#[inline(never)]
pub fn volatile_zero_u128(val: &mut u128) {
    // SAFETY: `val` is a valid, aligned, uniquely borrowed mutable reference to `u128`.
    unsafe { core::ptr::write_volatile(val, 0u128) };
    compiler_fence(Ordering::SeqCst);
}

/// Volatile-zero a single `u128` without emitting a fence (for tight bulk loops
/// that emit a single trailing [`scrub_fence`]).
#[inline(always)]
pub fn volatile_zero_u128_unscoped(val: &mut u128) {
    // SAFETY: `val` is a valid, aligned, uniquely borrowed mutable reference to `u128`.
    unsafe { core::ptr::write_volatile(val, 0u128) };
}

/// Volatile-zero every element of a `u64` slice, followed by a `SeqCst` compiler fence.
#[inline(never)]
pub fn volatile_zero_u64_slice(slice: &mut [u64]) {
    for w in slice.iter_mut() {
        // SAFETY: `w` is a valid, aligned, uniquely borrowed mutable reference to `u64`.
        unsafe { core::ptr::write_volatile(w, 0u64) };
    }
    compiler_fence(Ordering::SeqCst);
}

/// Volatile-zero every element of a `u128` slice, followed by a `SeqCst` compiler fence.
#[inline(never)]
pub fn volatile_zero_u128_slice(slice: &mut [u128]) {
    for w in slice.iter_mut() {
        // SAFETY: `w` is a valid, aligned, uniquely borrowed mutable reference to `u128`.
        unsafe { core::ptr::write_volatile(w, 0u128) };
    }
    compiler_fence(Ordering::SeqCst);
}

/// Emit a `SeqCst` compiler fence after unscoped bulk volatile zeroization.
#[inline(always)]
pub fn scrub_fence() {
    compiler_fence(Ordering::SeqCst);
}

/// Opaque optimization barrier for a `u64` register value (prevents LLVM branch
/// synthesis or value propagation across secret-dependent expressions).
#[inline(always)]
pub fn ct_barrier_u64(mut x: u64) -> u64 {
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    {
        // SAFETY: Empty asm with `inout(reg)` is a pure value-opaque register barrier
        // with no side effects, memory accesses, or flag clobbers.
        unsafe {
            core::arch::asm!(
                "/* {0} */",
                inout(reg) x,
                options(nomem, nostack, preserves_flags, pure)
            );
        }
        x
    }
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    {
        core::hint::black_box(x)
    }
}

/// Opaque optimization barrier for a `u8` value.
#[inline(always)]
pub fn ct_barrier_u8(x: u8) -> u8 {
    ct_barrier_u64(x as u64) as u8
}

/// Opaque optimization barrier for a `u128` value split across two 64-bit register barriers.
#[inline(always)]
pub fn ct_barrier_u128(x: u128) -> u128 {
    let lo = ct_barrier_u64(x as u64);
    let hi = ct_barrier_u64((x >> 64) as u64);
    (lo as u128) | ((hi as u128) << 64)
}

/// Constant-time `u128` equality check hardened with register barriers.
#[inline(never)]
pub fn ct_eq_u128_barrier(a: u128, b: u128) -> bool {
    let diff = ct_barrier_u128(ct_barrier_u128(a) ^ ct_barrier_u128(b));
    let lo = diff as u64;
    let hi = (diff >> 64) as u64;
    let combined = ct_barrier_u64(lo | hi);
    let is_nonzero = (combined | combined.wrapping_neg()) >> 63;
    ct_barrier_u64(is_nonzero) == 0
}

/// Constant-time byte-slice equality check hardened with register barriers.
/// Returns `false` if slice lengths differ; otherwise scans every byte without short-circuiting.
#[inline(never)]
pub fn ct_eq_bytes_barrier(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut acc: u64 = 0;
    let mut i = 0usize;
    while i < a.len() {
        let av = ct_barrier_u64(a[i] as u64);
        let bv = ct_barrier_u64(b[i] as u64);
        acc = ct_barrier_u64(acc | (av ^ bv));
        i += 1;
    }
    let is_nonzero = (acc | acc.wrapping_neg()) >> 63;
    ct_barrier_u64(is_nonzero) == 0
}

/// Trait for secret types capable of safe in-place volatile zeroization.
pub trait ZeroizeSlot {
    /// Overwrite all secret contents in place using volatile stores.
    fn zeroize_in_place(&mut self);
}

impl ZeroizeSlot for u64 {
    #[inline]
    fn zeroize_in_place(&mut self) {
        volatile_zero_u64(self);
    }
}

impl ZeroizeSlot for u128 {
    #[inline]
    fn zeroize_in_place(&mut self) {
        volatile_zero_u128(self);
    }
}

impl<const N: usize> ZeroizeSlot for [u8; N] {
    #[inline]
    fn zeroize_in_place(&mut self) {
        volatile_zero_bytes(self);
    }
}

impl<const N: usize> ZeroizeSlot for [u64; N] {
    #[inline]
    fn zeroize_in_place(&mut self) {
        volatile_zero_u64_slice(self);
    }
}

impl<const N: usize> ZeroizeSlot for [u128; N] {
    #[inline]
    fn zeroize_in_place(&mut self) {
        volatile_zero_u128_slice(self);
    }
}

/// Non-moving single-use secret slot that zeroizes its inner secret in place upon
/// consumption or `Drop`, preventing unzeroized stack-move copies.
pub struct SecretSlot<T: ZeroizeSlot> {
    inner: T,
    ready: bool,
}

impl<T: ZeroizeSlot> SecretSlot<T> {
    /// Wrap `secret` in a ready, single-use slot.
    #[inline]
    pub const fn new(secret: T) -> Self {
        Self {
            inner: secret,
            ready: true,
        }
    }

    /// Returns `true` iff this slot has not yet been consumed or burned.
    #[inline]
    pub const fn is_ready(&self) -> bool {
        self.ready
    }

    /// Consume the secret in place by running `op(&self.inner)` and immediately
    /// zeroizing `self.inner` in place BEFORE returning (even on panic via drop guard).
    pub fn consume_in_place<R>(&mut self, op: impl FnOnce(&T) -> R) -> Option<R> {
        if !self.ready {
            return None;
        }
        self.ready = false;

        struct ScrubOnExit<'a, U: ZeroizeSlot>(&'a mut U);
        impl<U: ZeroizeSlot> Drop for ScrubOnExit<'_, U> {
            fn drop(&mut self) {
                self.0.zeroize_in_place();
            }
        }

        let guard = ScrubOnExit(&mut self.inner);
        Some(op(guard.0))
    }

    /// Explicitly burn and volatile-zero the slot immediately.
    pub fn burn(&mut self) {
        self.ready = false;
        self.inner.zeroize_in_place();
    }
}

impl<T: ZeroizeSlot> Drop for SecretSlot<T> {
    fn drop(&mut self) {
        self.ready = false;
        self.inner.zeroize_in_place();
    }
}

impl<T: ZeroizeSlot> core::fmt::Debug for SecretSlot<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SecretSlot")
            .field("ready", &self.ready)
            .field("inner", &"[REDACTED]")
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_volatile_zero_and_ct_barriers() {
        let mut bytes = [0xAAu8; 32];
        volatile_zero_bytes(&mut bytes);
        assert_eq!(bytes, [0u8; 32]);

        let mut x64 = 0xDEAD_BEEF_CAFE_BABEu64;
        volatile_zero_u64(&mut x64);
        assert_eq!(x64, 0);

        let mut x128 = 0x0123_4567_89AB_CDEF_FEDC_BA98_7654_3210u128;
        volatile_zero_u128(&mut x128);
        assert_eq!(x128, 0);

        assert!(ct_eq_u128_barrier(0, 0));
        assert!(ct_eq_u128_barrier(u128::MAX, u128::MAX));
        assert!(!ct_eq_u128_barrier(u128::MAX, u128::MAX - 1));
        assert!(!ct_eq_u128_barrier(1u128 << 127, 0));

        let a = [1u8, 2, 3, 4, 5, 6, 7, 8];
        let mut b = a;
        assert!(ct_eq_bytes_barrier(&a, &b));
        b[7] ^= 1;
        assert!(!ct_eq_bytes_barrier(&a, &b));
        assert!(!ct_eq_bytes_barrier(&a, &a[..7]));
    }

    #[test]
    fn test_secret_slot_consumes_once_and_scrubs_in_place() {
        let mut slot = SecretSlot::new([0x55u8; 16]);
        assert!(slot.is_ready());
        let first = slot.consume_in_place(|s| s[0]);
        assert_eq!(first, Some(0x55));
        assert!(!slot.is_ready());
        assert_eq!(slot.inner, [0u8; 16]);
        assert_eq!(slot.consume_in_place(|s| s[0]), None);
    }
}
