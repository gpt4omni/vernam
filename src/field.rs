//! Ultra-fast Mersenne prime field F_(2^127 - 1), OS entropy, and memory zeroization.
//!
//! Zero external crates, zero computational crypto (no SHA-256/RSA/ECDSA/AES).
//! All core field arithmetic, constant-time comparisons, and volatile memory zeroization
//! delegate directly to Ring 0 `vernam_primitives::field` and `vernam_mem`.

use std::fs::File;
use std::io::Read;
use std::sync::{Mutex, OnceLock};

pub use vernam_primitives::field::{
    FieldError, NonZeroPublicField, NonZeroSecretField, PRIME_P, PublicField, SecretField, add_mod,
    ct_eq_16, ct_eq_u128, ct_pow_mod, mul_mod, pow_mod, reduce, sub_mod,
};

/// Branchless constant-time selection with register barrier: returns `a` if `cond != 0`,
/// otherwise `b` (delegates directly to `vernam_primitives::field::ct_select_u128_barrier`).
#[inline(always)]
pub fn ct_select_u128(cond: u128, a: u128, b: u128) -> u128 {
    vernam_primitives::field::ct_select_u128_barrier(cond, a, b)
}

/// Panic-free multiplicative inverse `a^(-1) mod PRIME_P` via Fermat's Little Theorem.
/// Returns `None` iff `reduce(a) == 0`.
#[inline(always)]
pub const fn try_inv_mod(a: u128) -> Option<u128> {
    vernam_primitives::field::inv_mod(a)
}

/// Alias for [`try_inv_mod`] (M-03): panic-free multiplicative inverse `a^(-1) mod PRIME_P`.
/// Returns `None` iff `reduce(a) == 0`.
#[inline(always)]
pub const fn checked_inv_mod(a: u128) -> Option<u128> {
    vernam_primitives::field::inv_mod(a)
}

/// Volatile memory wipe preventing the compiler from optimizing away key zeroing.
/// Delegates directly to `vernam_mem::volatile_zero_bytes`.
#[inline(always)]
pub fn zeroize_slice(buf: &mut [u8]) {
    vernam_mem::volatile_zero_bytes(buf);
}

/// Volatile wipe for a u128 secret.
/// Delegates directly to `vernam_mem::volatile_zero_u128`.
#[inline(always)]
pub fn zeroize_u128(val: &mut u128) {
    vernam_mem::volatile_zero_u128(val);
}

/// Fill buffer with OS cryptographic randomness using a cached `/dev/urandom` handle so
/// high-frequency calls cannot exhaust process file descriptors with `EMFILE` (closing L-04).
pub fn fill_os_random(buf: &mut [u8]) {
    if buf.is_empty() {
        return;
    }
    static URANDOM: OnceLock<Mutex<File>> = OnceLock::new();
    let lock = URANDOM.get_or_init(|| {
        Mutex::new(File::open("/dev/urandom").expect("failed to open /dev/urandom"))
    });
    let mut f = lock.lock().unwrap_or_else(|e| e.into_inner());
    f.read_exact(buf).expect("failed to read from /dev/urandom");
}

/// Fill buffer using the best available physical QRNG (`/dev/hwrng` or `VRNM_QRNG_DEVICE` gated
/// by NIST SP 800-90B continuous health tests and XOR-mixed with OS CSPRNG), cleanly falling back
/// to [`fill_os_random`] when no hardware entropy device is present.
///
/// Recommended for offline key generation (`OtsSecretSeed`, `UssSigningSlot`) where startup
/// hardware probing cost is negligible.
pub fn fill_best_entropy(buf: &mut [u8]) {
    use crate::qkd::EntropySource;
    if buf.is_empty() {
        return;
    }
    let mut src = crate::hw_entropy::discover_best_entropy_source();
    if src.fill_random(buf).is_err() {
        fill_os_random(buf);
    }
}

/// Uniform random element in [0, PRIME_P) using rejection sampling (zero modulo bias).
pub fn random_field_elem() -> u128 {
    let mut bytes = [0u8; 16];
    loop {
        fill_os_random(&mut bytes);
        let v = u128::from_le_bytes(bytes) & PRIME_P;
        if v < PRIME_P {
            zeroize_slice(&mut bytes);
            return v;
        }
    }
}

/// Uniform random non-zero element in [1, PRIME_P) using rejection sampling.
pub fn random_nonzero_field_elem() -> u128 {
    loop {
        let v = random_field_elem();
        if v != 0 {
            return v;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mersenne_field_identities() {
        assert_eq!(reduce(PRIME_P), 0);
        assert_eq!(reduce(PRIME_P + 5), 5);
        assert_eq!(add_mod(PRIME_P - 1, 2), 1);
        assert_eq!(sub_mod(1, 2), PRIME_P - 1);

        // (P - 1) * (P - 1) === (-1)*(-1) === 1 (mod P)
        assert_eq!(mul_mod(PRIME_P - 1, PRIME_P - 1), 1);
        assert_eq!(mul_mod(1u128 << 64, 1u128 << 63), 1);

        for _ in 0..100 {
            let a = random_field_elem();
            if a == 0 {
                continue;
            }
            let inv = try_inv_mod(a).expect("non-zero element must invert");
            assert_eq!(mul_mod(a, inv), 1);
        }
    }

    /// Independent 256-bit schoolbook reference math for differential testing against `field.rs`.
    /// Represents a 256-bit unsigned integer as `[w0, w1, w2, w3]` in little-endian 64-bit limbs.
    fn ref_reduce_u128(x: u128) -> u128 {
        x % PRIME_P
    }

    fn ref_add_u128(a: u128, b: u128) -> u128 {
        let ra = a % PRIME_P;
        let rb = b % PRIME_P;
        let (sum, carry) = ra.overflowing_add(rb);
        // Since ra, rb < 2^127 - 1, sum < 2^128 - 2, carry is always false.
        debug_assert!(!carry);
        sum % PRIME_P
    }

    fn ref_sub_u128(a: u128, b: u128) -> u128 {
        let ra = a % PRIME_P;
        let rb = b % PRIME_P;
        if ra >= rb {
            ra - rb
        } else {
            PRIME_P - (rb - ra)
        }
    }

    fn ref_mul_u128(a: u128, b: u128) -> u128 {
        // Exact 256-bit product modulo P = 2^127 - 1 via bit-by-bit shift-and-add (zero shared code).
        let mut x = a % PRIME_P;
        let mut y = b % PRIME_P;
        let mut acc: u128 = 0;
        while y > 0 {
            if (y & 1) == 1 {
                acc = (acc + x) % PRIME_P;
            }
            x = (x + x) % PRIME_P;
            y >>= 1;
        }
        acc
    }

    fn ref_pow_u128(base: u128, mut exp: u128) -> u128 {
        let mut res = 1u128;
        let mut b = base % PRIME_P;
        while exp > 0 {
            if (exp & 1) == 1 {
                res = ref_mul_u128(res, b);
            }
            b = ref_mul_u128(b, b);
            exp >>= 1;
        }
        res
    }

    struct DetRng(u64);
    impl DetRng {
        fn new(seed: u64) -> Self {
            Self(seed | 1)
        }
        fn next_u64(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x >> 12;
            x ^= x << 25;
            x ^= x >> 27;
            self.0 = x;
            x.wrapping_mul(0x2545_F491_4F6C_DD1D)
        }
        fn next_u128(&mut self) -> u128 {
            ((self.next_u64() as u128) << 64) | (self.next_u64() as u128)
        }
    }

    #[test]
    fn test_branchless_field_differential_boundaries_and_10k_fuzz() {
        let boundaries: [u128; 16] = [
            0,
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
            PRIME_P + 1,
            PRIME_P + 2,
            2 * PRIME_P - 1,
            2 * PRIME_P,
            u128::MAX,
        ];

        for &a in &boundaries {
            let r = reduce(a);
            assert!(r < PRIME_P, "reduce({a:#x}) not canonical");
            assert_eq!(r, ref_reduce_u128(a), "reduce mismatch for {a:#x}");
            if r != 0 {
                let inv = try_inv_mod(a).expect("non-zero boundary must invert");
                assert!(inv < PRIME_P);
                assert_eq!(mul_mod(a, inv), 1, "try_inv_mod failed for {a:#x}");
            } else {
                assert_eq!(try_inv_mod(a), None);
            }

            for &b in &boundaries {
                let s = add_mod(a, b);
                assert!(s < PRIME_P);
                assert_eq!(s, ref_add_u128(a, b), "add_mod mismatch ({a:#x}, {b:#x})");

                let d = sub_mod(a, b);
                assert!(d < PRIME_P);
                assert_eq!(d, ref_sub_u128(a, b), "sub_mod mismatch ({a:#x}, {b:#x})");
                assert_eq!(add_mod(d, b), reduce(a), "sub/add inverse failed");

                let p = mul_mod(a, b);
                assert!(p < PRIME_P);
                assert_eq!(p, ref_mul_u128(a, b), "mul_mod mismatch ({a:#x}, {b:#x})");
            }
        }

        // 10,000 deterministic random pairs covering full u128 space (including >= PRIME_P).
        let mut rng = DetRng::new(0xF1E1_D5AF_E000_0001);
        for _ in 0..10_000 {
            let a = rng.next_u128();
            let b = rng.next_u128();

            let ra = reduce(a);
            assert!(ra < PRIME_P);
            assert_eq!(ra, ref_reduce_u128(a));

            let s = add_mod(a, b);
            assert!(s < PRIME_P);
            assert_eq!(s, ref_add_u128(a, b));

            let d = sub_mod(a, b);
            assert!(d < PRIME_P);
            assert_eq!(d, ref_sub_u128(a, b));

            let p = mul_mod(a, b);
            assert!(p < PRIME_P);
            assert_eq!(p, ref_mul_u128(a, b));
        }

        // Verify constant-time pow_mod against reference on edge and random exponents.
        for &(base, exp) in &[
            (0u128, 0u128),
            (0, 1),
            (1, 0),
            (PRIME_P, 5),
            (PRIME_P - 1, 2),
            (PRIME_P - 1, 3),
            (u128::MAX, u128::MAX),
            (42, PRIME_P - 1),
        ] {
            assert_eq!(pow_mod(base, exp), ref_pow_u128(base, exp));
        }
        for _ in 0..256 {
            let base = rng.next_u128();
            let exp = rng.next_u128();
            assert_eq!(pow_mod(base, exp), ref_pow_u128(base, exp));
        }

        // Verify ct_eq_u128, ct_select_u128, and ct_eq_16 across edge cases.
        for &v in &boundaries {
            assert!(ct_eq_u128(v, v));
            assert!(!ct_eq_u128(v, v ^ 1));
            assert!(!ct_eq_u128(v, v ^ (1u128 << 127)));
            assert_eq!(ct_select_u128(0, v, v.wrapping_add(7)), v.wrapping_add(7));
            assert_eq!(ct_select_u128(1, v, v.wrapping_add(7)), v);
            assert_eq!(ct_select_u128(u128::MAX, v, v.wrapping_add(7)), v);
            assert_eq!(ct_select_u128(1u128 << 127, v, v.wrapping_add(7)), v);
            let bytes = v.to_be_bytes();
            assert!(ct_eq_16(&bytes, &bytes));
            for bit in 0..128 {
                let mut flipped = bytes;
                flipped[bit / 8] ^= 1u8 << (bit % 8);
                assert!(!ct_eq_16(&bytes, &flipped));
            }
        }
    }
}
