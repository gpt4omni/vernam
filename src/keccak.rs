//! Zero-Dependency Pure-Rust NIST FIPS 202 (`SHA3-256` and `SHAKE256`) over `Keccak-f[1600]`.
//!
//! # Honest Cryptographic Layering Notice
//! Vernam (`VRNM`) separates its cryptographic primitives into two explicit security tiers:
//! 1. **Pure Information-Theoretic (`P = NP`-proof) Core** (`crate::field`, `crate::otp`,
//!    `crate::turbo_crypto`, `crate::uss_it`): zero hashes, zero computational assumptions.
//! 2. **Minicrypt Post-Quantum Hash Layer** (`crate::keccak`, `crate::address`, `crate::ots_sig`):
//!    relies solely on symmetric hash preimage / second-preimage resistance (no ECC, RSA,
//!    pairings, or lattices) to enable **zero-setup air-gapped offline key generation**,
//!    deterministic `vrnm1...` addresses, and defense-in-depth `AuthTier::HybridDual`.
//!
//! Zero external crates, zero `unsafe` code, and automatic volatile zeroization of internal
//! sponge states on `Drop` so secret seeds fed into PRF/KDF derivations do not linger in RAM.

use std::fmt;
use std::sync::atomic::{Ordering, compiler_fence};

use crate::field::zeroize_slice;

/// Output digest length of `SHA3-256` in bytes (256 bits).
pub const SHA3_256_BYTES: usize = 32;

/// Sponge absorption rate for both `SHA3-256` and `SHAKE256` in bytes (`1088 / 8 = 136` bytes,
/// capacity = `512` bits).
pub const KECCAK_RATE_256: usize = 136;

/// FIPS 202 domain separation suffix for `SHA3-256` (`01` + `10*1` pad => `0x06`).
const SHA3_DOMAIN_SUFFIX: u8 = 0x06;

/// FIPS 202 domain separation suffix for `SHAKE256` (`1111` + `10*1` pad => `0x1F`).
const SHAKE_DOMAIN_SUFFIX: u8 = 0x1F;

/// Standard 24 Keccak-f[1600] round constants (FIPS 202, Table 2).
const RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808A,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808B,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008A,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000A,
    0x0000_0000_8000_808B,
    0x8000_0000_0000_008B,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800A,
    0x8000_0000_8000_000A,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

/// Pi permutation destination lane indices along the 24-element cycle starting from `(x=1, y=0)`.
const PI_LANES: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

/// Rho left-rotation offsets `(t + 1) * (t + 2) / 2 mod 64` for `t = 0..24`.
const RHO_OFFSETS: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];

/// Volatile zeroization for a `[u64; 25]` Keccak state without `unsafe` in this module
/// (delegates to true `write_volatile` scrubbing in `crate::ct_hardening::zeroize_u64_slice`).
#[inline(never)]
fn zeroize_state(state: &mut [u64; 25]) {
    crate::ct_hardening::zeroize_u64_slice(state);
}

/// Constant-time 32-byte digest comparison resistant to compiler short-circuiting.
#[inline(never)]
pub fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff: u8 = 0;
    for i in 0..32 {
        let av = core::hint::black_box(a[i]);
        let bv = core::hint::black_box(b[i]);
        diff = core::hint::black_box(diff | (av ^ bv));
    }
    compiler_fence(Ordering::SeqCst);
    core::hint::black_box(diff) == 0
}

/// Core 24-round `Keccak-f[1600]` permutation (FIPS 202 Section 3.3).
#[inline]
pub fn keccak_f1600(state: &mut [u64; 25]) {
    for &rc in &RC {
        // Theta
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20];
        }
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                state[x + 5 * y] ^= d;
            }
        }

        // Rho + Pi
        let mut current = state[1];
        for i in 0..24 {
            let dest = PI_LANES[i];
            let next = state[dest];
            state[dest] = current.rotate_left(RHO_OFFSETS[i]);
            current = next;
        }

        // Chi
        for y in 0..5 {
            let row = 5 * y;
            let t0 = state[row];
            let t1 = state[row + 1];
            let t2 = state[row + 2];
            let t3 = state[row + 3];
            let t4 = state[row + 4];
            state[row] = t0 ^ ((!t1) & t2);
            state[row + 1] = t1 ^ ((!t2) & t3);
            state[row + 2] = t2 ^ ((!t3) & t4);
            state[row + 3] = t3 ^ ((!t4) & t0);
            state[row + 4] = t4 ^ ((!t0) & t1);
        }

        // Iota
        state[0] ^= rc;
    }
}

/// Internal sponge core shared by `Sha3_256` and `Shake256Xof`.
#[derive(Clone)]
struct KeccakSponge {
    state: [u64; 25],
    buf: [u8; KECCAK_RATE_256],
    buf_len: usize,
}

impl KeccakSponge {
    #[inline]
    const fn new() -> Self {
        Self {
            state: [0u64; 25],
            buf: [0u8; KECCAK_RATE_256],
            buf_len: 0,
        }
    }

    #[inline]
    fn absorb_block(&mut self, block: &[u8; KECCAK_RATE_256]) {
        for (i, chunk) in block.chunks_exact(8).enumerate() {
            self.state[i] ^= u64::from_le_bytes(chunk.try_into().unwrap());
        }
        keccak_f1600(&mut self.state);
    }

    #[inline]
    fn absorb_internal_buf(&mut self) {
        for (i, chunk) in self.buf.chunks_exact(8).enumerate() {
            self.state[i] ^= u64::from_le_bytes(chunk.try_into().unwrap());
        }
        keccak_f1600(&mut self.state);
        zeroize_slice(&mut self.buf);
    }

    fn update(&mut self, mut data: &[u8]) {
        if self.buf_len > 0 {
            let take = (KECCAK_RATE_256 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == KECCAK_RATE_256 {
                self.absorb_internal_buf();
                self.buf_len = 0;
            }
        }

        while data.len() >= KECCAK_RATE_256 {
            let block: &[u8; KECCAK_RATE_256] = data[..KECCAK_RATE_256].try_into().unwrap();
            self.absorb_block(block);
            data = &data[KECCAK_RATE_256..];
        }

        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    fn pad_and_permute(&mut self, domain_suffix: u8) {
        for b in &mut self.buf[self.buf_len..] {
            *b = 0;
        }
        self.buf[self.buf_len] ^= domain_suffix;
        self.buf[KECCAK_RATE_256 - 1] ^= 0x80;
        self.absorb_internal_buf();
        self.buf_len = 0;
    }

    #[inline]
    fn extract_rate_block(&self, out: &mut [u8; KECCAK_RATE_256]) {
        for (i, chunk) in out.chunks_exact_mut(8).enumerate() {
            chunk.copy_from_slice(&self.state[i].to_le_bytes());
        }
    }
}

impl Drop for KeccakSponge {
    fn drop(&mut self) {
        zeroize_state(&mut self.state);
        zeroize_slice(&mut self.buf);
        self.buf_len = 0;
    }
}

/// Streaming NIST FIPS 202 `SHA3-256` hasher with automatic volatile zeroization on `Drop`.
#[derive(Clone)]
pub struct Sha3_256 {
    sponge: KeccakSponge,
}

impl Sha3_256 {
    /// Create a fresh `SHA3-256` streaming hasher.
    #[inline]
    pub const fn new() -> Self {
        Self {
            sponge: KeccakSponge::new(),
        }
    }

    /// Absorb `data` into the sponge.
    #[inline]
    pub fn update(&mut self, data: &[u8]) {
        self.sponge.update(data);
    }

    /// Finalize and return the 32-byte `SHA3-256` digest, wiping internal sponge state on drop.
    #[inline]
    pub fn finalize(mut self) -> [u8; SHA3_256_BYTES] {
        self.sponge.pad_and_permute(SHA3_DOMAIN_SUFFIX);
        let mut out = [0u8; SHA3_256_BYTES];
        for (i, chunk) in out.chunks_exact_mut(8).enumerate() {
            chunk.copy_from_slice(&self.sponge.state[i].to_le_bytes());
        }
        out
    }
}

impl Default for Sha3_256 {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for Sha3_256 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Sha3_256([REDACTED])")
    }
}

/// Compute the 32-byte NIST FIPS 202 `SHA3-256` digest of `data`.
#[inline]
pub fn sha3_256(data: &[u8]) -> [u8; SHA3_256_BYTES] {
    let mut h = Sha3_256::new();
    h.update(data);
    h.finalize()
}

/// Compute a length-prefixed domain-separated `SHA3-256` digest (`len(domain) || domain || data`).
#[inline]
pub fn sha3_256_domain(domain: &[u8], data: &[u8]) -> [u8; SHA3_256_BYTES] {
    let mut h = Sha3_256::new();
    h.update(&(domain.len() as u64).to_le_bytes());
    h.update(domain);
    h.update(data);
    h.finalize()
}

/// Streaming NIST FIPS 202 `SHAKE256` Extendable-Output Function (XOF).
#[derive(Clone)]
pub struct Shake256Xof {
    sponge: KeccakSponge,
}

impl Shake256Xof {
    /// Create a fresh `SHAKE256` XOF absorber.
    #[inline]
    pub const fn new() -> Self {
        Self {
            sponge: KeccakSponge::new(),
        }
    }

    /// Absorb `data` into the `SHAKE256` sponge.
    #[inline]
    pub fn update(&mut self, data: &[u8]) {
        self.sponge.update(data);
    }

    /// Finalize absorption and transition to an arbitrary-length XOF squeezing reader.
    pub fn finalize_xof(mut self) -> Shake256Reader {
        self.sponge.pad_and_permute(SHAKE_DOMAIN_SUFFIX);
        let mut block = [0u8; KECCAK_RATE_256];
        self.sponge.extract_rate_block(&mut block);
        Shake256Reader {
            sponge: self.sponge,
            block,
            offset: 0,
        }
    }
}

impl Default for Shake256Xof {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for Shake256Xof {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Shake256Xof([REDACTED])")
    }
}

/// Streaming reader squeezing arbitrary-length output from a finalized `SHAKE256` sponge.
pub struct Shake256Reader {
    sponge: KeccakSponge,
    block: [u8; KECCAK_RATE_256],
    offset: usize,
}

impl Shake256Reader {
    /// Fill `out` with the next `out.len()` pseudorandom bytes from the `SHAKE256` XOF stream.
    pub fn squeeze(&mut self, mut out: &mut [u8]) {
        while !out.is_empty() {
            if self.offset == KECCAK_RATE_256 {
                keccak_f1600(&mut self.sponge.state);
                self.sponge.extract_rate_block(&mut self.block);
                self.offset = 0;
            }
            let avail = KECCAK_RATE_256 - self.offset;
            let take = avail.min(out.len());
            out[..take].copy_from_slice(&self.block[self.offset..self.offset + take]);
            self.offset += take;
            out = &mut out[take..];
        }
    }
}

impl Drop for Shake256Reader {
    fn drop(&mut self) {
        zeroize_slice(&mut self.block);
        self.offset = 0;
    }
}

impl fmt::Debug for Shake256Reader {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Shake256Reader([REDACTED])")
    }
}

/// One-shot NIST FIPS 202 `SHAKE256(input)` filling `out`.
pub fn shake256(input: &[u8], out: &mut [u8]) {
    let mut xof = Shake256Xof::new();
    xof.update(input);
    let mut reader = xof.finalize_xof();
    reader.squeeze(out);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn to_hex(bytes: &[u8]) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut s = String::with_capacity(bytes.len() * 2);
        for &b in bytes {
            s.push(HEX[(b >> 4) as usize] as char);
            s.push(HEX[(b & 0x0f) as usize] as char);
        }
        s
    }

    #[test]
    fn test_nist_fips202_sha3_256_kats() {
        // Official NIST FIPS 202 / CSRC SHA3-256 test vectors.
        assert_eq!(
            to_hex(&sha3_256(b"")),
            "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
        );
        assert_eq!(
            to_hex(&sha3_256(b"abc")),
            "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"
        );
        assert_eq!(
            to_hex(&sha3_256(
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
            )),
            "41c0dba2a9d6240849100376a8235e2c82e1b9998a999e21db32dd97496d3376"
        );
        assert_eq!(
            to_hex(&sha3_256(
                b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
            )),
            "916f6061fe879741ca6469b43971dfdb28b1a32dc36cb3254e812be27aad1d18"
        );
        // 1,000,000 repetitions of 'a' (official NIST long message vector).
        let million_a = vec![b'a'; 1_000_000];
        assert_eq!(
            to_hex(&sha3_256(&million_a)),
            "5c8875ae474a3634ba4fd55ec85bffd661f32aca75c6d699d0cdcb6c115891c1"
        );
    }

    #[test]
    fn test_nist_fips202_shake256_kats_and_streaming() {
        // Official NIST FIPS 202 SHAKE256("") 32-byte and 64-byte outputs.
        let mut out32 = [0u8; 32];
        shake256(b"", &mut out32);
        assert_eq!(
            to_hex(&out32),
            "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
        );

        // Official NIST FIPS 202 SHAKE256("abc", 512 bits / 64 bytes).
        let mut out64 = [0u8; 64];
        shake256(b"abc", &mut out64);
        assert_eq!(
            to_hex(&out64),
            "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739d5a15bef186a5386c75744c0527e1faa9f8726e462a12a4feb06bd8801e751e4"
        );

        // Multi-block streaming XOF squeeze across 136-byte rate boundaries must match one-shot.
        let mut oneshot = [0u8; 400];
        shake256(b"vernam-rate-boundary-check", &mut oneshot);

        let mut xof = Shake256Xof::new();
        xof.update(b"vernam-");
        xof.update(b"rate-boundary-");
        xof.update(b"check");
        let mut reader = xof.finalize_xof();
        let mut streamed = [0u8; 400];
        let mut off = 0;
        for step in [1, 7, 13, 136, 135, 19, 89] {
            reader.squeeze(&mut streamed[off..off + step]);
            off += step;
        }
        assert_eq!(off, 400);
        assert_eq!(oneshot, streamed);
    }

    #[test]
    fn test_sha3_256_streaming_rate_boundaries() {
        for len in [0, 1, 135, 136, 137, 271, 272, 273, 512] {
            let data: Vec<u8> = (0..len).map(|i| (i * 37 + 11) as u8).collect();
            let direct = sha3_256(&data);

            let mut h = Sha3_256::new();
            for chunk in data.chunks(17) {
                h.update(chunk);
            }
            assert_eq!(direct, h.finalize(), "streaming mismatch at len={len}");
        }
    }

    #[test]
    fn test_ct_eq_32_every_bit() {
        let a = sha3_256(b"constant-time-check");
        assert!(ct_eq_32(&a, &a));
        for bit in 0..256 {
            let mut b = a;
            b[bit / 8] ^= 1u8 << (bit % 8);
            assert!(!ct_eq_32(&a, &b), "failed to detect flip at bit {bit}");
        }
    }
}
