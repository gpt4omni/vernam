//! Isolated `#![no_std]` leaf crate for hardware cycle-counter (`rdtsc` / `cntvct_el0`)
//! and optional hardware `rdseed64` entropy reads. Zero external crate dependencies.

#![no_std]

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
use core::sync::atomic::{AtomicU64, Ordering};

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
static FALLBACK_COUNTER: AtomicU64 = AtomicU64::new(1);

/// Read the hardware monotonic cycle/timer counter (`rdtsc` on x86_64, `cntvct_el0` on
/// aarch64, or an atomic fallback counter on unsupported architectures).
#[inline]
pub fn read_hw_counter() -> u64 {
    #[cfg(target_arch = "x86_64")]
    {
        // SAFETY: `rdtsc` is universally available on all x86_64 CPUs and has no memory
        // side effects.
        unsafe { core::arch::x86_64::_rdtsc() }
    }
    #[cfg(target_arch = "aarch64")]
    {
        let cnt: u64;
        // SAFETY: Reading the EL0 virtual timer counter `cntvct_el0` is unprivileged on aarch64.
        unsafe {
            core::arch::asm!("mrs {}, cntvct_el0", out(reg) cnt, options(nomem, nostack, preserves_flags));
        }
        cnt
    }
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    {
        FALLBACK_COUNTER.fetch_add(1, Ordering::Relaxed)
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "rdseed")]
unsafe fn rdseed64_unchecked() -> Option<u64> {
    let mut val = 0u64;
    for _ in 0..16 {
        if core::arch::x86_64::_rdseed64_step(&mut val) == 1 {
            return Some(val);
        }
        core::hint::spin_loop();
    }
    None
}

/// Attempt to read 64 bits of hardware-conditioned entropy via x86_64 `RDSEED`.
/// Returns `None` if unsupported by the CPU or if the hardware conditioner is momentarily busy.
#[inline]
pub fn rdseed64() -> Option<u64> {
    #[cfg(target_arch = "x86_64")]
    {
        // Check CPUID leaf 7, subleaf 0, EBX bit 18 (RDSEED) directly in `#![no_std]`.
        let max_leaf = core::arch::x86_64::__cpuid(0).eax;
        if max_leaf < 7 {
            return None;
        }
        let leaf7 = core::arch::x86_64::__cpuid_count(7, 0);
        if (leaf7.ebx & (1u32 << 18)) == 0 {
            return None;
        }
        // SAFETY: CPUID leaf 7 EBX bit 18 confirmed hardware `rdseed` support above.
        unsafe { rdseed64_unchecked() }
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_hw_counter_monotonic() {
        let t0 = read_hw_counter();
        core::hint::spin_loop();
        let t1 = read_hw_counter();
        assert!(t1 >= t0);
    }

    #[test]
    fn test_rdseed64_optional_does_not_panic() {
        let _ = rdseed64();
    }
}
