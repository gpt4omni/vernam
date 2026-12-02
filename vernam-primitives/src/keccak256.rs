//! Minimal `#![no_std]`, `#![forbid(unsafe_code)]` NIST FIPS 202 `SHA3-256`
//! over `Keccak-f[1600]` with automatic volatile sponge zeroization on `Drop`.

use core::fmt;

use vernam_mem::{ct_eq_bytes_barrier, volatile_zero_bytes, volatile_zero_u64_slice};

/// Output digest length of `SHA3-256` in bytes (256 bits).
pub const SHA3_256_BYTES: usize = 32;

/// Sponge absorption rate for `SHA3-256` in bytes (`1088 / 8 = 136` bytes).
pub const KECCAK_RATE_256: usize = 136;

/// FIPS 202 domain separation suffix for `SHA3-256` (`01` + `10*1` pad => `0x06`).
const SHA3_DOMAIN_SUFFIX: u8 = 0x06;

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

const PI_LANES: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

const RHO_OFFSETS: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];

/// Constant-time 32-byte digest comparison hardened with register barriers.
#[inline(never)]
pub fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    ct_eq_bytes_barrier(a, b)
}

/// Core 24-round `Keccak-f[1600]` permutation (FIPS 202 Section 3.3).
#[inline]
pub fn keccak_f1600(state: &mut [u64; 25]) {
    let mut round = 0usize;
    while round < 24 {
        let mut c = [0u64; 5];
        let mut x = 0usize;
        while x < 5 {
            c[x] = state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20];
            x += 1;
        }
        let mut x = 0usize;
        while x < 5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            let mut y = 0usize;
            while y < 5 {
                state[x + 5 * y] ^= d;
                y += 1;
            }
            x += 1;
        }

        let mut current = state[1];
        let mut i = 0usize;
        while i < 24 {
            let dest = PI_LANES[i];
            let next = state[dest];
            state[dest] = current.rotate_left(RHO_OFFSETS[i]);
            current = next;
            i += 1;
        }

        let mut y = 0usize;
        while y < 5 {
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
            y += 1;
        }

        state[0] ^= RC[round];
        round += 1;
    }
}

/// Streaming NIST FIPS 202 `SHA3-256` hasher with volatile zeroization on `Drop`.
pub struct Sha3_256 {
    state: [u64; 25],
    buf: [u8; KECCAK_RATE_256],
    buf_len: usize,
}

impl Sha3_256 {
    /// Create a fresh `SHA3-256` streaming hasher.
    #[inline]
    pub const fn new() -> Self {
        Self {
            state: [0u64; 25],
            buf: [0u8; KECCAK_RATE_256],
            buf_len: 0,
        }
    }

    #[inline]
    fn absorb_slice_block(&mut self, block: &[u8]) {
        let mut lane = 0usize;
        while lane < 17 {
            let o = lane * 8;
            let word = u64::from_le_bytes([
                block[o],
                block[o + 1],
                block[o + 2],
                block[o + 3],
                block[o + 4],
                block[o + 5],
                block[o + 6],
                block[o + 7],
            ]);
            self.state[lane] ^= word;
            lane += 1;
        }
        keccak_f1600(&mut self.state);
    }

    #[inline]
    fn absorb_internal_buf(&mut self) {
        let mut lane = 0usize;
        while lane < 17 {
            let o = lane * 8;
            let word = u64::from_le_bytes([
                self.buf[o],
                self.buf[o + 1],
                self.buf[o + 2],
                self.buf[o + 3],
                self.buf[o + 4],
                self.buf[o + 5],
                self.buf[o + 6],
                self.buf[o + 7],
            ]);
            self.state[lane] ^= word;
            lane += 1;
        }
        keccak_f1600(&mut self.state);
        volatile_zero_bytes(&mut self.buf);
    }

    /// Absorb `data` into the sponge.
    pub fn update(&mut self, mut data: &[u8]) {
        if self.buf_len > 0 {
            let avail = KECCAK_RATE_256 - self.buf_len;
            let take = if data.len() < avail { data.len() } else { avail };
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == KECCAK_RATE_256 {
                self.absorb_internal_buf();
                self.buf_len = 0;
            }
        }

        while data.len() >= KECCAK_RATE_256 {
            self.absorb_slice_block(&data[..KECCAK_RATE_256]);
            data = &data[KECCAK_RATE_256..];
        }

        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    /// Finalize and return the 32-byte `SHA3-256` digest, wiping internal sponge state on drop.
    pub fn finalize(mut self) -> [u8; SHA3_256_BYTES] {
        let mut i = self.buf_len;
        while i < KECCAK_RATE_256 {
            self.buf[i] = 0;
            i += 1;
        }
        self.buf[self.buf_len] ^= SHA3_DOMAIN_SUFFIX;
        self.buf[KECCAK_RATE_256 - 1] ^= 0x80;
        self.absorb_internal_buf();
        self.buf_len = 0;

        let mut out = [0u8; SHA3_256_BYTES];
        let mut lane = 0usize;
        while lane < 4 {
            let bytes = self.state[lane].to_le_bytes();
            let o = lane * 8;
            out[o..o + 8].copy_from_slice(&bytes);
            lane += 1;
        }
        out
    }
}

impl Default for Sha3_256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for Sha3_256 {
    fn drop(&mut self) {
        volatile_zero_u64_slice(&mut self.state);
        volatile_zero_bytes(&mut self.buf);
        self.buf_len = 0;
    }
}

impl fmt::Debug for Sha3_256 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Sha3_256")
            .field("buf_len", &self.buf_len)
            .field("state", &"[REDACTED]")
            .finish()
    }
}

/// One-shot `SHA3-256` digest of `data`.
#[inline]
pub fn sha3_256(data: &[u8]) -> [u8; SHA3_256_BYTES] {
    let mut h = Sha3_256::new();
    h.update(data);
    h.finalize()
}

/// One-shot `SHA3-256` digest over a slice of byte chunks.
#[inline]
pub fn sha3_256_concat(parts: &[&[u8]]) -> [u8; SHA3_256_BYTES] {
    let mut h = Sha3_256::new();
    let mut i = 0usize;
    while i < parts.len() {
        h.update(parts[i]);
        i += 1;
    }
    h.finalize()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sha3_256_fips_202_vectors() {
        // Official NIST FIPS 202 vector: SHA3-256("")
        let empty = sha3_256(b"");
        assert_eq!(
            empty,
            [
                0xa7, 0xff, 0xc6, 0xf8, 0xbf, 0x1e, 0xd7, 0x66,
                0x51, 0xc1, 0x47, 0x56, 0xa0, 0x61, 0xd6, 0x62,
                0xf5, 0x80, 0xff, 0x4d, 0xe4, 0x3b, 0x49, 0xfa,
                0x82, 0xd8, 0x0a, 0x4b, 0x80, 0xf8, 0x43, 0x4a,
            ]
        );

        // Official NIST FIPS 202 vector: SHA3-256("abc")
        let abc = sha3_256(b"abc");
        assert_eq!(
            abc,
            [
                0x3a, 0x98, 0x5d, 0xa7, 0x4f, 0xe2, 0x25, 0xb2,
                0x04, 0x5c, 0x17, 0x2d, 0x6b, 0xd3, 0x90, 0xbd,
                0x85, 0x5f, 0x08, 0x6e, 0x3e, 0x9d, 0x52, 0x5b,
                0x46, 0xbf, 0xe2, 0x45, 0x11, 0x43, 0x15, 0x32,
            ]
        );

        // Streaming rate-boundary equivalence
        let mut msg = [0u8; 300];
        for (i, b) in msg.iter_mut().enumerate() {
            *b = (i.wrapping_mul(37) & 0xFF) as u8;
        }
        let oneshot = sha3_256(&msg);
        let mut h = Sha3_256::new();
        h.update(&msg[..100]);
        h.update(&msg[100..236]);
        h.update(&msg[236..]);
        assert!(ct_eq_32(&oneshot, &h.finalize()));
    }
}
