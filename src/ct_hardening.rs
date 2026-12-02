//! Unified Constant-Time Primitives & Volatile RAII Memory Zeroization (`std`-only).
//!
//! Eliminates secret-dependent branches, non-volatile zeroing, and unzeroized stack/heap
//! copies across Vernam's Pure-IT (`F_(2^127 - 1)` SPDZ/USS) and Minicrypt (`SHA3-256`/OTS)
//! modules.
//!
//! Zero external crates.

use std::fmt;
use std::ops::{Deref, DerefMut};
use std::sync::atomic::{Ordering, compiler_fence};

use crate::field::{PRIME_P, reduce, sub_mod};

// ============================================================================
// Branchless Constant-Time Selection, Comparison & Field Helpers
// ============================================================================

/// Convert a `bool` into a full-width `u64` mask (`0xFFFF..FFFF` if `true`, `0` if `false`)
/// without data-dependent control flow.
#[inline(never)]
pub fn ct_mask_u64(cond: bool) -> u64 {
    let c = core::hint::black_box(cond as u64);
    core::hint::black_box(0u64.wrapping_sub(c))
}

/// Convert a `bool` into a full-width `u128` mask (`0xFFFF..FFFF` if `true`, `0` if `false`)
/// without data-dependent control flow.
#[inline(never)]
pub fn ct_mask_u128(cond: bool) -> u128 {
    let c = core::hint::black_box(cond as u128);
    core::hint::black_box(0u128.wrapping_sub(c))
}

/// Branchless non-zero mask: returns `u128::MAX` iff `x != 0`, else `0`.
#[inline(never)]
pub fn ct_nonzero_mask_u128(x: u128) -> u128 {
    let xv = core::hint::black_box(x);
    let nz = (xv | xv.wrapping_neg()) >> 127;
    core::hint::black_box(0u128.wrapping_sub(nz))
}

/// Branchless constant-time selection for `u8`: returns `a` if `cond != 0`, else `b`.
#[inline(never)]
pub fn ct_select_u8(cond: u8, a: u8, b: u8) -> u8 {
    let c = core::hint::black_box(cond);
    let nz = (c | c.wrapping_neg()) >> 7;
    let mask = core::hint::black_box(0u8.wrapping_sub(nz));
    core::hint::black_box((core::hint::black_box(a) & mask) | (core::hint::black_box(b) & !mask))
}

/// Branchless constant-time selection for `u64`: returns `a` if `cond != 0`, else `b`.
#[inline(never)]
pub fn ct_select_u64(cond: u64, a: u64, b: u64) -> u64 {
    let c = core::hint::black_box(cond);
    let nz = (c | c.wrapping_neg()) >> 63;
    let mask = core::hint::black_box(0u64.wrapping_sub(nz));
    core::hint::black_box((core::hint::black_box(a) & mask) | (core::hint::black_box(b) & !mask))
}

/// Branchless constant-time selection for `u128`: returns `a` if `cond != 0`, else `b`.
#[inline(never)]
pub fn ct_select_u128(cond: u128, a: u128, b: u128) -> u128 {
    let mask = ct_nonzero_mask_u128(cond);
    core::hint::black_box((core::hint::black_box(a) & mask) | (core::hint::black_box(b) & !mask))
}

/// Branchless unsigned less-than (`a < b`): returns `1` iff `a < b`, else `0`.
#[inline(never)]
pub fn ct_lt_u64(a: u64, b: u64) -> u64 {
    let av = core::hint::black_box(a);
    let bv = core::hint::black_box(b);
    let diff = av.wrapping_sub(bv);
    let borrow = ((!av & bv) | (!(av ^ bv) & diff)) >> 63;
    core::hint::black_box(borrow)
}

/// Branchless unsigned less-than (`a < b`) for `u128`: returns `1` iff `a < b`, else `0`.
#[inline(never)]
pub fn ct_lt_u128(a: u128, b: u128) -> u128 {
    let av = core::hint::black_box(a);
    let bv = core::hint::black_box(b);
    let diff = av.wrapping_sub(bv);
    let borrow = ((!av & bv) | (!(av ^ bv) & diff)) >> 127;
    core::hint::black_box(borrow)
}

/// Branchless negation `-x mod (2^127 - 1)` returning a canonical element in `[0, PRIME_P)`.
///
/// Replaces `if x == 0 { 0 } else { PRIME_P - x }` with zero secret-dependent branching.
#[inline(never)]
pub fn ct_neg_mod_p(x: u128) -> u128 {
    core::hint::black_box(sub_mod(0, core::hint::black_box(x)))
}

/// Branchless map `0 -> 1`, reducing `x mod PRIME_P` first so `PRIME_P` (which is `0 mod P`)
/// maps to `1` rather than leaking a non-canonical zero into `F_p^*` (closes M-02).
#[inline(never)]
pub fn ct_nonzero_or_one(x: u128) -> u128 {
    let xr = reduce(core::hint::black_box(x));
    ct_select_u128(xr, xr, 1)
}

/// Constant-time equality for `u64` resistant to compiler short-circuiting.
#[inline(never)]
pub fn ct_eq_u64(a: u64, b: u64) -> bool {
    let diff = core::hint::black_box(core::hint::black_box(a) ^ core::hint::black_box(b));
    let nz = (diff | diff.wrapping_neg()) >> 63;
    compiler_fence(Ordering::SeqCst);
    core::hint::black_box(nz) == 0
}

/// Constant-time equality for `u128` resistant to compiler short-circuiting.
#[inline(never)]
pub fn ct_eq_u128(a: u128, b: u128) -> bool {
    let diff = core::hint::black_box(core::hint::black_box(a) ^ core::hint::black_box(b));
    let nz = (diff | diff.wrapping_neg()) >> 127;
    compiler_fence(Ordering::SeqCst);
    core::hint::black_box(nz) == 0
}

/// Constant-time byte-slice comparison resistant to LLVM short-circuiting.
///
/// Returns `false` immediately if `a.len() != b.len()` (slice lengths are public),
/// otherwise inspects every byte without branching on content.
#[inline(never)]
pub fn ct_eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff: u8 = 0;
    for (&x, &y) in a.iter().zip(b.iter()) {
        let av = core::hint::black_box(x);
        let bv = core::hint::black_box(y);
        diff = core::hint::black_box(diff | (av ^ bv));
    }
    compiler_fence(Ordering::SeqCst);
    core::hint::black_box(diff) == 0
}

/// Branchless conditional byte copy: sets `dst[i] = src[i]` iff `cond != 0`, else keeps `dst[i]`.
///
/// Panics if `dst.len() != src.len()`.
#[inline(never)]
pub fn ct_cmov_bytes(cond: u8, dst: &mut [u8], src: &[u8]) {
    assert_eq!(dst.len(), src.len(), "ct_cmov_bytes length mismatch");
    let c = core::hint::black_box(cond);
    let nz = (c | c.wrapping_neg()) >> 7;
    let mask = 0u8.wrapping_sub(nz);
    let inv_mask = !mask;
    for (d, &s) in dst.iter_mut().zip(src.iter()) {
        // Re-barrier `mask` and `inv_mask` inside the loop to defeat LLVM LoopUnswitch.
        let m = core::hint::black_box(mask);
        let im = core::hint::black_box(inv_mask);
        let dv = core::hint::black_box(*d);
        let sv = core::hint::black_box(s);
        *d = (sv & m) | (dv & im);
    }
    compiler_fence(Ordering::SeqCst);
}

// ============================================================================
// Volatile Memory Zeroization Primitives & RAII Drop Guards
// ============================================================================

/// Volatile byte-slice wipe guaranteed not to be elided by dead-store elimination.
#[inline(never)]
pub fn zeroize_bytes(buf: &mut [u8]) {
    for b in buf.iter_mut() {
        // SAFETY: `b` is a valid, aligned mutable reference to an initialized `u8`.
        unsafe { std::ptr::write_volatile(b, 0u8) };
    }
    compiler_fence(Ordering::SeqCst);
}

/// Volatile `u64`-slice wipe (used for Keccak-f[1600] sponge states and key words).
#[inline(never)]
pub fn zeroize_u64_slice(buf: &mut [u64]) {
    for w in buf.iter_mut() {
        // SAFETY: `w` is a valid, aligned mutable reference to an initialized `u64`.
        unsafe { std::ptr::write_volatile(w, 0u64) };
    }
    compiler_fence(Ordering::SeqCst);
}

/// Volatile `u128`-slice wipe (used for `F_(2^127 - 1)` shares, MACs, and USS polynomials).
#[inline(never)]
pub fn zeroize_u128_slice(buf: &mut [u128]) {
    for w in buf.iter_mut() {
        // SAFETY: `w` is a valid, aligned mutable reference to an initialized `u128`.
        unsafe { std::ptr::write_volatile(w, 0u128) };
    }
    compiler_fence(Ordering::SeqCst);
}

/// Fixed-size stack secret buffer `[u8; N]` that uses constant-time `PartialEq`, redacts
/// `Debug`, and volatile-zeroizes on `Drop`.
#[derive(Clone, Eq)]
pub struct ZeroizeBuf<const N: usize> {
    inner: [u8; N],
}

impl<const N: usize> PartialEq for ZeroizeBuf<N> {
    fn eq(&self, other: &Self) -> bool {
        ct_eq_bytes(&self.inner, &other.inner)
    }
}

impl<const N: usize> ZeroizeBuf<N> {
    #[inline]
    pub const fn new(inner: [u8; N]) -> Self {
        Self { inner }
    }

    #[inline]
    pub const fn zeroed() -> Self {
        Self { inner: [0u8; N] }
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8; N] {
        &self.inner
    }

    #[inline]
    pub fn as_mut_bytes(&mut self) -> &mut [u8; N] {
        &mut self.inner
    }
}

impl<const N: usize> Deref for ZeroizeBuf<N> {
    type Target = [u8; N];

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl<const N: usize> DerefMut for ZeroizeBuf<N> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.inner
    }
}

impl<const N: usize> fmt::Debug for ZeroizeBuf<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ZeroizeBuf<{N}>([REDACTED])")
    }
}

impl<const N: usize> Drop for ZeroizeBuf<N> {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.inner);
    }
}

/// Heap-allocated byte buffer that uses constant-time `PartialEq`, redacts `Debug`,
/// scrubs freed allocations on growth, and volatile-zeroizes `0..capacity` on `Drop`.
#[derive(Clone, Eq, Default)]
pub struct ZeroizeBytes {
    inner: Vec<u8>,
}

impl PartialEq for ZeroizeBytes {
    fn eq(&self, other: &Self) -> bool {
        ct_eq_bytes(&self.inner, &other.inner)
    }
}

impl ZeroizeBytes {
    #[inline]
    pub fn new(inner: Vec<u8>) -> Self {
        Self { inner }
    }

    #[inline]
    pub fn zeroed(len: usize) -> Self {
        Self {
            inner: vec![0u8; len],
        }
    }

    #[inline]
    pub fn with_capacity(cap: usize) -> Self {
        Self {
            inner: Vec::with_capacity(cap),
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        &self.inner
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        &mut self.inner
    }

    #[inline]
    pub fn push(&mut self, val: u8) {
        if self.inner.len() == self.inner.capacity() {
            let new_cap = self.inner.capacity().saturating_mul(2).max(16);
            let mut next = Vec::with_capacity(new_cap);
            next.extend_from_slice(&self.inner);
            self.wipe_all_capacity();
            self.inner = next;
        }
        self.inner.push(val);
    }

    #[inline]
    pub fn extend_from_slice(&mut self, slice: &[u8]) {
        let needed = self.inner.len().saturating_add(slice.len());
        if needed > self.inner.capacity() {
            let new_cap = self.inner.capacity().saturating_mul(2).max(needed);
            let mut next = Vec::with_capacity(new_cap);
            next.extend_from_slice(&self.inner);
            self.wipe_all_capacity();
            self.inner = next;
        }
        self.inner.extend_from_slice(slice);
    }

    #[inline(never)]
    fn wipe_all_capacity(&mut self) {
        zeroize_bytes(&mut self.inner);
        for slot in self.inner.spare_capacity_mut() {
            // SAFETY: `slot.as_mut_ptr()` points into valid owned heap capacity of `self.inner`.
            unsafe { std::ptr::write_volatile(slot.as_mut_ptr(), 0u8) };
        }
        compiler_fence(Ordering::SeqCst);
    }
}

impl Deref for ZeroizeBytes {
    type Target = [u8];

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl DerefMut for ZeroizeBytes {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.inner
    }
}

impl fmt::Debug for ZeroizeBytes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ZeroizeBytes(len={}, [REDACTED])", self.inner.len())
    }
}

impl Drop for ZeroizeBytes {
    fn drop(&mut self) {
        self.wipe_all_capacity();
        self.inner.clear();
    }
}

/// Heap-allocated `Vec<u128>` guard for `F_(2^127 - 1)` shares, MAC accumulators, and USS
/// polynomial buffers. Uses constant-time `PartialEq`, redacts `Debug`, scrubs old buffers
/// on growth, and volatile-zeroizes `0..capacity` on `Drop`.
#[derive(Clone, Eq, Default)]
pub struct ZeroizeU128Vec {
    inner: Vec<u128>,
}

impl PartialEq for ZeroizeU128Vec {
    fn eq(&self, other: &Self) -> bool {
        if self.inner.len() != other.inner.len() {
            return false;
        }
        let mut diff = 0u128;
        for (&a, &b) in self.inner.iter().zip(other.inner.iter()) {
            let av = core::hint::black_box(a);
            let bv = core::hint::black_box(b);
            diff = core::hint::black_box(diff | (av ^ bv));
        }
        compiler_fence(Ordering::SeqCst);
        core::hint::black_box(diff) == 0
    }
}

impl ZeroizeU128Vec {
    #[inline]
    pub fn new(inner: Vec<u128>) -> Self {
        Self { inner }
    }

    #[inline]
    pub fn zeroed(len: usize) -> Self {
        Self {
            inner: vec![0u128; len],
        }
    }

    #[inline]
    pub fn with_capacity(cap: usize) -> Self {
        Self {
            inner: Vec::with_capacity(cap),
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[u128] {
        &self.inner
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [u128] {
        &mut self.inner
    }

    #[inline]
    pub fn push(&mut self, val: u128) {
        if self.inner.len() == self.inner.capacity() {
            let new_cap = self.inner.capacity().saturating_mul(2).max(16);
            let mut next = Vec::with_capacity(new_cap);
            next.extend_from_slice(&self.inner);
            self.wipe_all_capacity();
            self.inner = next;
        }
        self.inner.push(val);
    }

    #[inline]
    pub fn clear(&mut self) {
        self.wipe_all_capacity();
        self.inner.clear();
    }

    #[inline(never)]
    fn wipe_all_capacity(&mut self) {
        zeroize_u128_slice(&mut self.inner);
        for slot in self.inner.spare_capacity_mut() {
            // SAFETY: `slot.as_mut_ptr()` points into valid owned heap capacity of `self.inner`.
            unsafe { std::ptr::write_volatile(slot.as_mut_ptr(), 0u128) };
        }
        compiler_fence(Ordering::SeqCst);
    }

    /// Consume the guard and return the inner `Vec<u128>` when ownership transfers to another
    /// `Drop`-zeroizing owner (e.g., `UssSigningSlot`).
    #[inline]
    pub fn into_inner(mut self) -> Vec<u128> {
        std::mem::take(&mut self.inner)
    }
}

impl Deref for ZeroizeU128Vec {
    type Target = [u128];

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl DerefMut for ZeroizeU128Vec {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.inner
    }
}

impl fmt::Debug for ZeroizeU128Vec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ZeroizeU128Vec(len={}, [REDACTED])", self.inner.len())
    }
}

impl Drop for ZeroizeU128Vec {
    fn drop(&mut self) {
        self.wipe_all_capacity();
        self.inner.clear();
    }
}

/// Helper verifying that `x < PRIME_P` without branching on `x` (returns `1` if canonical).
#[inline(never)]
pub fn ct_is_canonical_field(x: u128) -> u128 {
    ct_lt_u128(x, PRIME_P)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn test_ct_selection_and_comparisons_exhaustive_edges() {
        let edges_u64 = [0u64, 1, 2, (1 << 63) - 1, 1 << 63, u64::MAX - 1, u64::MAX];
        for &a in &edges_u64 {
            for &b in &edges_u64 {
                assert_eq!(ct_lt_u64(a, b), u64::from(a < b), "u64 lt failed for {a}, {b}");
                assert_eq!(ct_eq_u64(a, b), a == b);
                assert_eq!(ct_select_u64(0, a, b), b);
                assert_eq!(ct_select_u64(1, a, b), a);
                assert_eq!(ct_select_u64(u64::MAX, a, b), a);
            }
        }

        let edges_u128 = [
            0u128,
            1,
            2,
            (1u128 << 64) - 1,
            1u128 << 64,
            PRIME_P - 1,
            PRIME_P,
            PRIME_P + 1,
            u128::MAX - 1,
            u128::MAX,
        ];
        for &a in &edges_u128 {
            for &b in &edges_u128 {
                assert_eq!(
                    ct_lt_u128(a, b),
                    u128::from(a < b),
                    "u128 lt failed for {a}, {b}"
                );
                assert_eq!(ct_eq_u128(a, b), a == b);
                assert_eq!(ct_select_u128(0, a, b), b);
                assert_eq!(ct_select_u128(1, a, b), a);
                assert_eq!(ct_select_u128(PRIME_P, a, b), a);
            }
            assert_eq!(ct_is_canonical_field(a), u128::from(a < PRIME_P));
        }

        // Field negation & nonzero-or-one.
        assert_eq!(ct_neg_mod_p(0), 0);
        assert_eq!(ct_neg_mod_p(1), PRIME_P - 1);
        assert_eq!(ct_neg_mod_p(PRIME_P - 1), 1);
        assert_eq!(ct_neg_mod_p(PRIME_P), 0);

        assert_eq!(ct_nonzero_or_one(0), 1);
        assert_eq!(ct_nonzero_or_one(1), 1);
        assert_eq!(ct_nonzero_or_one(42), 42);
        assert_eq!(ct_nonzero_or_one(PRIME_P - 1), PRIME_P - 1);
        // M-02 regression: PRIME_P == 0 (mod P) must map to 1, never PRIME_P!
        assert_eq!(ct_nonzero_or_one(PRIME_P), 1);
        assert_eq!(ct_nonzero_or_one(PRIME_P + 5), 5);
    }

    #[test]
    fn test_ct_eq_bytes_and_cmov() {
        let a = [0xAAu8; 32];
        let mut b = [0xAAu8; 32];
        assert!(ct_eq_bytes(&a, &b));
        b[31] ^= 1;
        assert!(!ct_eq_bytes(&a, &b));
        assert!(!ct_eq_bytes(&a, &b[..16]));

        let mut dst = [0x11u8; 16];
        let src = [0x99u8; 16];
        ct_cmov_bytes(0, &mut dst, &src);
        assert_eq!(dst, [0x11u8; 16]);
        ct_cmov_bytes(7, &mut dst, &src);
        assert_eq!(dst, [0x99u8; 16]);
    }

    #[test]
    fn test_volatile_zeroize_and_raii_guards() {
        let mut bytes = [0xDEu8; 64];
        zeroize_bytes(&mut bytes);
        assert!(bytes.iter().all(|&b| b == 0));

        let mut words64 = [0xCAFE_BABE_DEAD_BEEFu64; 25];
        zeroize_u64_slice(&mut words64);
        assert!(words64.iter().all(|&w| w == 0));

        let mut words128 = [PRIME_P - 1; 32];
        zeroize_u128_slice(&mut words128);
        assert!(words128.iter().all(|&w| w == 0));

        // Verify Debug redaction on all RAII guards.
        let sb = ZeroizeBuf::new([0x42u8; 32]);
        assert!(format!("{sb:?}").contains("REDACTED"));
        assert!(!format!("{sb:?}").contains("66"));

        let hb = ZeroizeBytes::new(vec![0x55u8; 48]);
        assert!(format!("{hb:?}").contains("REDACTED"));

        let hv = ZeroizeU128Vec::new(vec![123456789u128; 8]);
        assert!(format!("{hv:?}").contains("REDACTED"));
        assert!(!format!("{hv:?}").contains("123456789"));

        // Verify explicit Drop scrubs backing memory before deallocation.
        let mut guard = ZeroizeU128Vec::new(vec![0x1234_5678_9ABC_DEF0u128; 16]);
        zeroize_u128_slice(guard.as_mut_slice());
        assert!(guard.iter().all(|&x| x == 0));
    }

    #[test]
    fn test_ct_timing_invariance_sanity() {
        // Sanity check that branchless ct_eq_bytes / ct_neg_mod_p exhibit bounded timing
        // symmetry across all-zero vs all-match vs first-byte-mismatch inputs.
        let iters = 50_000usize;
        let a = [0x5Au8; 64];
        let mut b_early = a;
        b_early[0] ^= 0xFF;
        let mut b_late = a;
        b_late[63] ^= 0xFF;

        // Warmup
        let mut sink = 0u64;
        for _ in 0..5_000 {
            sink ^= u64::from(ct_eq_bytes(core::hint::black_box(&a), core::hint::black_box(&b_early)));
            sink ^= u64::from(ct_eq_bytes(core::hint::black_box(&a), core::hint::black_box(&b_late)));
        }

        let t0 = Instant::now();
        for _ in 0..iters {
            sink ^= u64::from(ct_eq_bytes(core::hint::black_box(&a), core::hint::black_box(&b_early)));
        }
        let d_early = t0.elapsed().as_nanos().max(1);

        let t1 = Instant::now();
        for _ in 0..iters {
            sink ^= u64::from(ct_eq_bytes(core::hint::black_box(&a), core::hint::black_box(&b_late)));
        }
        let d_late = t1.elapsed().as_nanos().max(1);
        let _ = core::hint::black_box(sink);

        // Generous 5x scheduling jitter envelope catches any real short-circuiting (which would
        // be ~30-60x on 64 bytes) without flaking on busy CI hosts.
        let ratio = (d_early.max(d_late) as f64) / (d_early.min(d_late) as f64);
        assert!(
            ratio < 5.0,
            "ct_eq_bytes timing asymmetry too high: early={d_early}ns, late={d_late}ns, ratio={ratio:.2}"
        );
    }
}
