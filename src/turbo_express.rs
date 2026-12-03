//! In-Process Shared-Memory Persistent-Pool 4-Validator BFT Express Engine for Vernam (VRNM).
//!
//! **Scope & Cryptographic Clarity (B-06 / B-07):**
//! - `TurboExpressCluster` runs an **in-process shared-memory** 4-validator (`N = 4, f = 1,
//!   quorum = 3`) 2-phase BFT microbenchmark over persistent OS threads (zero TCP sockets, zero
//!   disk persistence, fixed-size account table). Throughput numbers must be reported strictly
//!   as in-process shared-memory microbenchmarks, not WAN/network consensus TPS.
//! - Block sealing and pairwise BFT vote frames use single-use information-theoretic OTP +
//!   Carter-Wegman MACs over `F_(2^127 - 1)` with directed leader-to-follower keys and mandatory
//!   trailing `* r` (C-01 / C-26), while per-sender split-verifier transaction auth and public
//!   block digests use domain-separated `SHA3-256`.
//!
//! # Key Architectural Features
//! 1. **88-Byte Signed [`TurboTx`] (`#[repr(C)]`)**:
//!    `sender_id: u32, recipient_id: u32, amount: u64, page_id: u64` + `4 x 16B` independent
//!    per-validator split-verifier sender auth tags (C-26).
//! 2. **4-Way / AVX-512IFMA 8-Way Carter-Wegman Block Seal ([`seal_tx_batch_4way`])**:
//!    Precomputes `(r, r2, r3, r4, s)` (rejecting `reduce(r) == 0`, M-13), folds `leader_id`
//!    and transaction auth tags, and applies trailing `* r` before `+ s` (C-01).
//! 3. **Cache-Line Aligned (`#[repr(align(64))]`) Persistent 4-Validator BFT Pool
//!    ([`TurboExpressCluster`])**:
//!    - Spawns 4 persistent validator threads once with directed `(leader -> follower)` sealing
//!      keys (zero shared `master_seals`, C-26) and dynamic view-key replenishment (H-07).
//! 4. **Bounded Collision-Safe BIP-152 Compact Batch Relay ([`TurboMempool`])**:
//!    8-byte per-round Carter-Wegman universal-hash short IDs with capacity cap and bucketed
//!    collision handling (M-13).

use std::cell::UnsafeCell;
use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering, compiler_fence};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::field::{
    PRIME_P, add_mod, ct_eq_16, fill_os_random, mul_mod, random_field_elem,
    random_nonzero_field_elem, reduce, zeroize_slice, zeroize_u128,
};
use crate::keccak::{ct_eq_32, sha3_256};

// ============================================================================
// Constants & Compile-Time Layout Assertions
// ============================================================================

/// Fixed serialized byte length of a [`TurboTx`] (24B body + 4x16B per-validator sender auth).
pub const TURBO_TX_SIZE: usize = 24 + TURBO_NUM_VALIDATORS * 16;

/// Hard cap on pending transactions in [`TurboMempool`] to prevent unbounded growth (M-13).
pub const MAX_TURBO_MEMPOOL_TXS: usize = 131_072;

/// Maximum colliding transactions stored per 64-bit short-ID bucket (M-13).
const MAX_TURBO_SHORT_ID_BUCKET_DEPTH: usize = 8;

/// Fixed wire header size of a [`TurboCompactBatch`]:
/// `height (8) + view (8) + leader_id (4) + short_count (4) + prev_tag (32) + block_tag (32) = 88 bytes`.
pub const TURBO_COMPACT_HEADER_SIZE: usize = 88;

/// Genesis chain integrity tag (height 0, full 256-bit SHA3-256 digest space, H-23).
pub const TURBO_GENESIS_TAG: [u8; 32] = [0u8; 32];

/// Fixed validator count for the 4-validator (`N = 4, f = 1`) BFT pool.
pub const TURBO_NUM_VALIDATORS: usize = 4;

/// Byzantine quorum threshold `2f + 1 = 3` for `N = 4, f = 1`.
pub const TURBO_QUORUM: usize = 3;

/// Fixed plaintext/ciphertext length of a pairwise OTP+CW BFT vote payload:
/// `kind (1) + pad (3) + voter_id (4) + height (8) + view (8) + block_tag (32) = 56 bytes`.
const VOTE_PAYLOAD_LEN: usize = 56;

/// Initial views pre-provisioned per height; higher views are provisioned dynamically on demand (H-07).
const INITIAL_VIEWS_PER_HEIGHT: usize = 4;

/// High-bit tag in `TurboLedger::undo_log` marking a balance-only recipient rollback entry
/// (eliminating the unnecessary `last_pages[recipient]` read on the hot path).
const RECIPIENT_UNDO_FLAG: u32 = 0x8000_0000;

/// Maximum supported account count (`2^31 - 1`) due to `RECIPIENT_UNDO_FLAG`.
const MAX_TURBO_ACCOUNTS: usize = (RECIPIENT_UNDO_FLAG - 1) as usize;

const _: () = assert!(std::mem::size_of::<TurboTx>() == TURBO_TX_SIZE);

// ============================================================================
// Errors
// ============================================================================

/// Errors returned by the Vernam Turbo Express BFT engine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TurboExpressError {
    /// Invalid configuration or protocol parameter.
    InvalidParameters(&'static str),
    /// Transaction failed deterministic ledger validation.
    InvalidTx { index: usize, reason: &'static str },
    /// Account ID exceeds the fixed flat ledger table size.
    AccountOutOfRange { account_id: u32, max_accounts: usize },
    /// Block height or `prev_tag` does not chain onto the current tip.
    ChainLinkMismatch { expected_height: u64, got_height: u64 },
    /// Dedicated single-use Carter-Wegman block sealing key is missing or already spent.
    MissingBlockSealKey { height: u64 },
    /// Single-use Carter-Wegman block integrity seal verification failed.
    InvalidBlockSeal { height: u64 },
    /// Compact batch proposal referenced a short ID missing from the mempool and fallback list.
    MissingCompactTx { short_id: u64 },
    /// Binary wire decoding failed due to truncated or malformed bytes.
    InvalidEncoding(&'static str),
    /// Pairwise OTP+CW vote deck exhausted or slot replayed.
    OtpDeckExhausted,
    /// Constant-time Carter-Wegman MAC verification failed on a vote frame.
    InvalidMac,
    /// BFT consensus phase failed to collect `>= 3` distinct authenticated validator votes.
    QuorumNotReached {
        phase: &'static str,
        votes: usize,
        quorum: usize,
    },
    /// Field element is outside canonical range `[0, PRIME_P)`.
    FieldElementOutOfRange,
    /// Persistent cluster has already shut down.
    ClusterShutdown,
}

impl fmt::Display for TurboExpressError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for TurboExpressError {}

// ============================================================================
// Internal Zeroization, Entropy & Branchless F_(2^127 - 1) Multiply-Add Helpers
// ============================================================================

/// Volatile wipe for a slice of `u128` secrets.
#[inline]
fn zeroize_u128_slice(slice: &mut [u128]) {
    for elem in slice.iter_mut() {
        // SAFETY: `elem` is a valid mutable reference to an initialized `u128`.
        unsafe { std::ptr::write_volatile(elem, 0u128) };
    }
    compiler_fence(Ordering::SeqCst);
}

/// Fill `out` with uniform unbiased elements in `[0, PRIME_P)` via batched `/dev/urandom` reads.
fn fill_random_field_elems(out: &mut [u128]) {
    const CHUNK_ELEMS: usize = 2048;
    let mut raw = [0u8; CHUNK_ELEMS * 16];
    for chunk in out.chunks_mut(CHUNK_ELEMS) {
        let byte_len = chunk.len() * 16;
        fill_os_random(&mut raw[..byte_len]);
        for (dst, bytes_slice) in chunk.iter_mut().zip(raw[..byte_len].chunks_exact(16)) {
            let mut b = [0u8; 16];
            b.copy_from_slice(bytes_slice);
            let cand = u128::from_le_bytes(b) & PRIME_P;
            *dst = if cand < PRIME_P {
                cand
            } else {
                random_field_elem()
            };
        }
    }
    zeroize_slice(&mut raw);
}

/// Branchless fused multiply-add `(a * b + w) mod PRIME_P` returning a value in `[0, PRIME_P]`.
///
/// Preconditions (satisfied by construction across all callers):
/// - `a <= PRIME_P` (`a1 <= 2^63 - 1`, `a0 <= 2^64 - 1`)
/// - `b <= PRIME_P` (`b1 <= 2^63 - 1`, `b0 <= 2^64 - 1`)
/// - `w < 2^120` (all packed `TurboTx` field words and header words satisfy this)
///
/// Mathematical proof of zero overflow and exact congruence mod `PRIME_P = 2^127 - 1`:
/// - `lo = a0 * b0 <= 2^128 - 2^65 + 1` => `lo_lo <= 2^127 - 1`, `lo_hi <= 1`
/// - `hi_2 = (a1 * b1) << 1 <= 2^127 - 2^65 + 2`
/// - `s0 = lo_lo + hi_2 <= 2^128 - 2^65 + 1` => `s0_red = (s0 & P) + (s0 >> 127) <= P`
/// - `mid = a1 * b0 + a0 * b1 <= 2^128 - 3*2^64 + 2`
///   => `mid_lo <= 2^127 - 2^64`, `mid_hi <= 2^65 - 3`
/// - `s1 = mid_lo + mid_hi + lo_hi <= 2^127 + 2^64 - 2` => `s1_red <= P`
/// - `t = s0_red + s1_red <= 2^128 - 2` => `t_red <= P`
/// - `u = t_red + w <= (2^127 - 1) + (2^120 - 1) < 2^128` => `u_red <= P`
///
/// The result `<= PRIME_P` is a valid input `a` to the next `fma_mod_p` iteration with zero
/// conditional branches; callers normalize `PRIME_P -> 0` via `reduce()` once at the end.
#[inline(always)]
const fn fma_mod_p(a: u128, b0: u128, b1: u128, w: u128) -> u128 {
    let a0 = a & 0xFFFF_FFFF_FFFF_FFFF;
    let a1 = a >> 64;

    let lo = a0 * b0;
    let hi_2 = (a1 * b1) << 1;
    let mid = (a1 * b0) + (a0 * b1);

    let s0 = (lo & PRIME_P) + hi_2;
    let s0_red = (s0 & PRIME_P) + (s0 >> 127);

    let mid_lo = (mid & ((1u128 << 63) - 1)) << 64;
    let mid_hi = mid >> 63;
    let s1 = mid_lo + mid_hi + (lo >> 127);
    let s1_red = (s1 & PRIME_P) + (s1 >> 127);

    let t = s0_red + s1_red;
    let t_red = (t & PRIME_P) + (t >> 127);

    let u = t_red + w;
    (u & PRIME_P) + (u >> 127)
}

// ============================================================================
// 1. Compact 88-Byte Signed Transaction (`TurboTx`: 24B body + 64B split auth)
// ============================================================================

/// Zero-allocation stack-only 1-permutation `SHA3-256` per-validator sender auth tag (C-26).
/// Fits inside a single 136-byte SHA3-256 rate block (68 bytes total) for maximum throughput
/// while giving every validator strictly independent per-account verifier keys.
#[inline(always)]
pub fn compute_turbo_tx_validator_auth(
    validator_id: u32,
    sender_verifier_key: &[u8; 32],
    sender_id: u32,
    recipient_id: u32,
    amount: u64,
    page_id: u64,
) -> [u8; 16] {
    let mut buf = [0u8; 68];
    buf[0..8].copy_from_slice(b"VRNMTXA2");
    buf[8..12].copy_from_slice(&validator_id.to_le_bytes());
    buf[12..44].copy_from_slice(sender_verifier_key);
    buf[44..48].copy_from_slice(&sender_id.to_le_bytes());
    buf[48..52].copy_from_slice(&recipient_id.to_le_bytes());
    buf[52..60].copy_from_slice(&amount.to_le_bytes());
    buf[60..68].copy_from_slice(&page_id.to_le_bytes());
    let digest = sha3_256(&buf);
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&digest[..16]);
    tag
}

/// Compute the deterministic public 256-bit (`SHA3-256`) block commitment tag over `(prev_tag,
/// height, view, leader_id, txs)` so all 4 validators vote on the exact same collision-resistant
/// 256-bit `block_tag` (H-23) while verifying independent directed `(leader -> follower)` CW seals.
pub fn compute_turbo_public_block_tag(
    prev_tag: &[u8; 32],
    height: u64,
    view: u64,
    leader_id: u32,
    txs: &[TurboTx],
) -> [u8; 32] {
    let mut raw = Vec::with_capacity(72 + txs.len() * TURBO_TX_SIZE);
    raw.extend_from_slice(b"VRNM_TB_TAG3");
    raw.extend_from_slice(prev_tag);
    raw.extend_from_slice(&height.to_le_bytes());
    raw.extend_from_slice(&view.to_le_bytes());
    raw.extend_from_slice(&leader_id.to_le_bytes());
    raw.extend_from_slice(&(txs.len() as u64).to_le_bytes());
    for tx in txs {
        raw.extend_from_slice(&tx.to_bytes());
    }
    sha3_256(&raw)
}

/// 88-byte `#[repr(C)]` transaction for Vernam's Turbo Express lane (`24B body + 64B split auth`).
///
/// Wire layout (little-endian):
/// - `[0..4]`   `sender_id: u32`
/// - `[4..8]`   `recipient_id: u32`
/// - `[8..16]`  `amount: u64`
/// - `[16..24]` `page_id: u64` (strictly monotonic per sender for O(1) replay protection)
/// - `[24..88]` `auth_tags: [[u8; 16]; 4]` (per-validator independent sender auth, C-26)
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TurboTx {
    pub sender_id: u32,
    pub recipient_id: u32,
    pub amount: u64,
    pub page_id: u64,
    pub auth_tags: [[u8; 16]; TURBO_NUM_VALIDATORS],
}

impl TurboTx {
    /// Construct an unsigned 88-byte `TurboTx` (`auth_tags = 0`).
    /// `TurboLedger::stage_batch` rejects unsigned transactions until signed via
    /// `sign_with_verifier_keys` / `cluster.sign_tx`.
    #[inline(always)]
    pub const fn new(sender_id: u32, recipient_id: u32, amount: u64, page_id: u64) -> Self {
        Self {
            sender_id,
            recipient_id,
            amount,
            page_id,
            auth_tags: [[0u8; 16]; TURBO_NUM_VALIDATORS],
        }
    }

    /// Populate all 4 per-validator independent sender authorization tags (C-26).
    #[inline]
    pub fn sign_with_verifier_keys(
        &mut self,
        per_validator_sender_keys: &[[u8; 32]; TURBO_NUM_VALIDATORS],
    ) {
        for (vid, key) in per_validator_sender_keys.iter().enumerate() {
            self.auth_tags[vid] = compute_turbo_tx_validator_auth(
                vid as u32,
                key,
                self.sender_id,
                self.recipient_id,
                self.amount,
                self.page_id,
            );
        }
    }

    /// Verify this transaction's sender authorization tag for `validator_id` in constant time.
    #[inline(always)]
    pub fn verify_validator_auth(&self, validator_id: usize, sender_verifier_key: &[u8; 32]) -> bool {
        if validator_id >= TURBO_NUM_VALIDATORS {
            return false;
        }
        let expected = compute_turbo_tx_validator_auth(
            validator_id as u32,
            sender_verifier_key,
            self.sender_id,
            self.recipient_id,
            self.amount,
            self.page_id,
        );
        ct_eq_16(&expected, &self.auth_tags[validator_id])
    }

    /// Zero-allocation serialization into a fixed 88-byte little-endian array.
    #[inline(always)]
    pub fn to_bytes(&self) -> [u8; TURBO_TX_SIZE] {
        let mut out = [0u8; TURBO_TX_SIZE];
        out[0..4].copy_from_slice(&self.sender_id.to_le_bytes());
        out[4..8].copy_from_slice(&self.recipient_id.to_le_bytes());
        out[8..16].copy_from_slice(&self.amount.to_le_bytes());
        out[16..24].copy_from_slice(&self.page_id.to_le_bytes());
        for (i, tag) in self.auth_tags.iter().enumerate() {
            let off = 24 + i * 16;
            out[off..off + 16].copy_from_slice(tag);
        }
        out
    }

    /// Zero-allocation deserialization from a fixed 88-byte little-endian array.
    #[inline(always)]
    pub fn from_bytes(b: &[u8; TURBO_TX_SIZE]) -> Self {
        let mut auth_tags = [[0u8; 16]; TURBO_NUM_VALIDATORS];
        for (i, tag) in auth_tags.iter_mut().enumerate() {
            let off = 24 + i * 16;
            tag.copy_from_slice(&b[off..off + 16]);
        }
        Self {
            sender_id: u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
            recipient_id: u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
            amount: u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]),
            page_id: u64::from_le_bytes([b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]]),
            auth_tags,
        }
    }

    /// Bijectively pack all 192 body bits of this transaction into two canonical `F_(2^127 - 1)`
    /// elements `(w0, w1)` strictly `< 2^120 < PRIME_P`.
    #[inline(always)]
    pub const fn to_field_words(&self) -> (u128, u128) {
        let w0 = (self.sender_id as u128)
            | ((self.recipient_id as u128) << 32)
            | (((self.amount & 0x00FF_FFFF_FFFF_FFFF) as u128) << 64);
        let w1 = ((self.amount >> 56) as u128) | ((self.page_id as u128) << 8);
        (w0, w1)
    }

    /// Pack all 64 bytes of `auth_tags` into 8 canonical `< 2^64 < PRIME_P` field words.
    #[inline(always)]
    pub fn auth_field_words(&self) -> [u128; 8] {
        let mut words = [0u128; 8];
        for (i, tag) in self.auth_tags.iter().enumerate() {
            words[i * 2] = u64::from_le_bytes(tag[0..8].try_into().unwrap()) as u128;
            words[i * 2 + 1] = u64::from_le_bytes(tag[8..16].try_into().unwrap()) as u128;
        }
        words
    }
}

// ============================================================================
// 2. 4-Way Pipelined Carter-Wegman Block Seal (`TurboCwKey` & `seal_tx_batch_4way`)
// ============================================================================

/// Strictly single-use Carter-Wegman polynomial MAC key with precomputed powers
/// `(r, r2, r3, r4, s)` over `F_(2^127 - 1)`.
///
/// Intentionally does NOT implement `Copy` or `Clone`; every field is volatile-zeroized on `Drop`.
pub struct TurboCwKey {
    r: u128,
    r2: u128,
    r3: u128,
    r4: u128,
    s: u128,
}

impl TurboCwKey {
    /// Construct from pre-validated canonical field elements `0 < r < PRIME_P, s < PRIME_P`.
    #[inline]
    fn from_canonical(r: u128, s: u128) -> Self {
        debug_assert!(r != 0 && r < PRIME_P && s < PRIME_P);
        let r2 = mul_mod(r, r);
        let r3 = mul_mod(r2, r);
        let r4 = mul_mod(r2, r2);
        Self { r, r2, r3, r4, s }
    }

    /// Sample a fresh OS-random single-use Carter-Wegman key with `r != 0` (C-01 / M-13).
    pub fn generate() -> Self {
        let r = random_nonzero_field_elem();
        let s = random_field_elem();
        Self::from_canonical(r, s)
    }

    /// Construct from raw canonical field elements with `0 < r < PRIME_P` and `s < PRIME_P` (M-13).
    pub fn from_raw(r: u128, s: u128) -> Result<Self, TurboExpressError> {
        if r == 0 || r >= PRIME_P || s >= PRIME_P {
            return Err(TurboExpressError::FieldElementOutOfRange);
        }
        Ok(Self::from_canonical(r, s))
    }

    /// Generate `count` independent single-use keys in a single batched OS entropy read,
    /// enforcing `r != 0` on every key (M-13).
    pub fn generate_batch(count: usize) -> Vec<Self> {
        let total_elems = count
            .checked_mul(2)
            .expect("TurboCwKey batch size overflow");
        let mut elems = vec![0u128; total_elems];
        fill_random_field_elems(&mut elems);
        let mut keys = Vec::with_capacity(count);
        for pair in elems.chunks_exact(2) {
            let r = if reduce(pair[0]) == 0 {
                random_nonzero_field_elem()
            } else {
                pair[0]
            };
            keys.push(Self::from_canonical(r, pair[1]));
        }
        zeroize_u128_slice(&mut elems);
        keys
    }

    /// Generate one directed single-use key pair `(sender_key, receiver_key)` shared strictly
    /// between one leader and one specific follower (C-26).
    pub fn generate_directed_pair() -> (Self, Self) {
        let k = Self::generate();
        let copy = Self {
            r: k.r,
            r2: k.r2,
            r3: k.r3,
            r4: k.r4,
            s: k.s,
        };
        (k, copy)
    }

    /// Consume this single-use key to seal `prev_tag || height || view || leader_id || len || txs`
    /// using 8-lane pipelined Carter-Wegman evaluation with mandatory trailing `* r` before `+ s`
    /// (C-01, H-23: binds all 32 bytes of `prev_tag`). Output is bit-for-bit identical to serial
    /// Horner evaluation and AVX-512IFMA stride-8.
    pub fn seal_tx_batch_4way(
        self,
        prev_tag: &[u8; 32],
        height: u64,
        view: u64,
        leader_id: u32,
        txs: &[TurboTx],
    ) -> [u8; 16] {
        let mut r = self.r;
        let mut r2 = self.r2;
        let mut r3 = self.r3;
        let mut r4 = self.r4;
        let mut s = self.s;
        drop(self);

        let r_lo = r & 0xFFFF_FFFF_FFFF_FFFF;
        let r_hi = r >> 64;

        let p0 = u64::from_le_bytes(prev_tag[0..8].try_into().unwrap()) as u128;
        let p1 = u64::from_le_bytes(prev_tag[8..16].try_into().unwrap()) as u128;
        let p2 = u64::from_le_bytes(prev_tag[16..24].try_into().unwrap()) as u128;
        let p3 = u64::from_le_bytes(prev_tag[24..32].try_into().unwrap()) as u128;

        // Fold fixed header words: prev_tag[0..32] (4 words), height, view, leader_id, txs.len().
        let mut header_acc = fma_mod_p(p0, r_lo, r_hi, p1);
        header_acc = fma_mod_p(header_acc, r_lo, r_hi, p2);
        header_acc = fma_mod_p(header_acc, r_lo, r_hi, p3);
        header_acc = fma_mod_p(header_acc, r_lo, r_hi, height as u128);
        header_acc = fma_mod_p(header_acc, r_lo, r_hi, view as u128);
        header_acc = fma_mod_p(header_acc, r_lo, r_hi, leader_id as u128);
        header_acc = fma_mod_p(header_acc, r_lo, r_hi, txs.len() as u128);

        let mut r8 = mul_mod(r4, r4);
        let r8_lo = r8 & 0xFFFF_FFFF_FFFF_FFFF;
        let r8_hi = r8 >> 64;

        // 8 independent field-word lanes stepping by r^8 (4 transactions = 40 words = 5 exact
        // 8-word blocks per iteration, preserving exact algebraic equivalence with serial Horner!).
        let mut a0 = 0u128;
        let mut a1 = 0u128;
        let mut a2 = 0u128;
        let mut a3 = 0u128;
        let mut a4 = 0u128;
        let mut a5 = 0u128;
        let mut a6 = 0u128;
        let mut a7 = header_acc;

        let mut chunks = txs.chunks_exact(4);
        for chunk in &mut chunks {
            let mut blk = [0u128; 40];
            for (k, tx) in chunk.iter().enumerate() {
                let (w0, w1) = tx.to_field_words();
                let aw = tx.auth_field_words();
                let base = k * 10;
                blk[base] = w0;
                blk[base + 1] = w1;
                blk[base + 2..base + 10].copy_from_slice(&aw);
            }
            for step in 0..5 {
                let o = step * 8;
                a0 = fma_mod_p(a0, r8_lo, r8_hi, blk[o]);
                a1 = fma_mod_p(a1, r8_lo, r8_hi, blk[o + 1]);
                a2 = fma_mod_p(a2, r8_lo, r8_hi, blk[o + 2]);
                a3 = fma_mod_p(a3, r8_lo, r8_hi, blk[o + 3]);
                a4 = fma_mod_p(a4, r8_lo, r8_hi, blk[o + 4]);
                a5 = fma_mod_p(a5, r8_lo, r8_hi, blk[o + 5]);
                a6 = fma_mod_p(a6, r8_lo, r8_hi, blk[o + 6]);
                a7 = fma_mod_p(a7, r8_lo, r8_hi, blk[o + 7]);
            }
        }

        // Collapse 8 lanes back into a single canonical Horner accumulator using (r, r2, r3, r4).
        let hi_half = add_mod(
            add_mod(mul_mod(a0, r3), mul_mod(a1, r2)),
            add_mod(mul_mod(a2, r), reduce(a3)),
        );
        let lo_half = add_mod(
            add_mod(mul_mod(a4, r3), mul_mod(a5, r2)),
            add_mod(mul_mod(a6, r), reduce(a7)),
        );
        let mut acc = add_mod(mul_mod(hi_half, r4), lo_half);

        // Fold any trailing 0..3 transactions.
        for tx in chunks.remainder() {
            let (w0, w1) = tx.to_field_words();
            acc = fma_mod_p(acc, r_lo, r_hi, w0);
            acc = fma_mod_p(acc, r_lo, r_hi, w1);
            for aw in tx.auth_field_words() {
                acc = fma_mod_p(acc, r_lo, r_hi, aw);
            }
        }

        // C-01: Mandatory trailing `* r` before adding `s` defeats zero-key last-word forgery!
        let tag = add_mod(mul_mod(reduce(acc), r), s);

        // Volatile-zeroize all local key powers and intermediate accumulators.
        zeroize_u128(&mut r);
        zeroize_u128(&mut r2);
        zeroize_u128(&mut r3);
        zeroize_u128(&mut r4);
        zeroize_u128(&mut r8);
        zeroize_u128(&mut s);
        zeroize_u128(&mut a0);
        zeroize_u128(&mut a1);
        zeroize_u128(&mut a2);
        zeroize_u128(&mut a3);
        zeroize_u128(&mut a4);
        zeroize_u128(&mut a5);
        zeroize_u128(&mut a6);
        zeroize_u128(&mut a7);
        zeroize_u128(&mut acc);

        tag.to_le_bytes()
    }

    /// Consume this single-use key to authenticate a 56-byte BFT vote frame header + ciphertext
    /// with mandatory trailing `* r` before `+ s` (C-01).
    fn mac_vote_consume(
        self,
        slot_id: u64,
        from: u32,
        to: u32,
        ct: &[u8; VOTE_PAYLOAD_LEN],
    ) -> [u8; 16] {
        let mut r = self.r;
        let mut r2 = self.r2;
        let mut r3 = self.r3;
        let mut r4 = self.r4;
        let mut s = self.s;
        drop(self);

        let r_lo = r & 0xFFFF_FFFF_FFFF_FFFF;
        let r_hi = r >> 64;

        let hdr_lo = slot_id as u128;
        let hdr_hi = (from as u128) | ((to as u128) << 32);
        let w0 = u64::from_le_bytes(ct[0..8].try_into().unwrap()) as u128;
        let w1 = u64::from_le_bytes(ct[8..16].try_into().unwrap()) as u128;
        let w2 = u64::from_le_bytes(ct[16..24].try_into().unwrap()) as u128;
        let w3 = u64::from_le_bytes(ct[24..32].try_into().unwrap()) as u128;
        let w4 = u64::from_le_bytes(ct[32..40].try_into().unwrap()) as u128;
        let w5 = u64::from_le_bytes(ct[40..48].try_into().unwrap()) as u128;
        let w6 = u64::from_le_bytes(ct[48..56].try_into().unwrap()) as u128;

        // Fold (hdr_lo, hdr_hi, w0, w1, w2) then 4-way fold (w3, w4, w5, w6) using (r, r2, r3, r4),
        // followed by mandatory trailing `* r` before `+ s` (C-01).
        let acc0 = fma_mod_p(hdr_lo, r_lo, r_hi, hdr_hi);
        let acc1 = fma_mod_p(acc0, r_lo, r_hi, w0);
        let acc2 = fma_mod_p(acc1, r_lo, r_hi, w1);
        let acc3 = fma_mod_p(acc2, r_lo, r_hi, w2);
        let poly = add_mod(
            add_mod(mul_mod(reduce(acc3), r4), mul_mod(w3, r3)),
            add_mod(mul_mod(w4, r2), add_mod(mul_mod(w5, r), w6)),
        );
        let tag = add_mod(mul_mod(poly, r), s);

        zeroize_u128(&mut r);
        zeroize_u128(&mut r2);
        zeroize_u128(&mut r3);
        zeroize_u128(&mut r4);
        zeroize_u128(&mut s);

        tag.to_le_bytes()
    }
}

impl Drop for TurboCwKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.r2);
        zeroize_u128(&mut self.r3);
        zeroize_u128(&mut self.r4);
        zeroize_u128(&mut self.s);
    }
}

/// Top-level 4-way / AVX-512IFMA 8-way pipelined Carter-Wegman block seal consuming a single-use
/// [`TurboCwKey`]. Bit-for-bit identical across AVX-512IFMA and portable scalar backends (C-01).
#[inline]
pub fn seal_tx_batch_4way(
    key: TurboCwKey,
    prev_tag: &[u8; 32],
    height: u64,
    view: u64,
    leader_id: u32,
    txs: &[TurboTx],
) -> [u8; 16] {
    #[cfg(target_arch = "x86_64")]
    {
        if txs.len() >= 16 && crate::simd_field::has_avx512ifma() {
            return seal_tx_batch_avx512_exact(key, prev_tag, height, view, leader_id, txs);
        }
    }
    key.seal_tx_batch_4way(prev_tag, height, view, leader_id, txs)
}

#[cfg(target_arch = "x86_64")]
fn seal_tx_batch_avx512_exact(
    key: TurboCwKey,
    prev_tag: &[u8; 32],
    height: u64,
    view: u64,
    leader_id: u32,
    txs: &[TurboTx],
) -> [u8; 16] {
    let mut r = key.r;
    let mut s = key.s;
    drop(key);

    let p0 = u64::from_le_bytes(prev_tag[0..8].try_into().unwrap()) as u128;
    let p1 = u64::from_le_bytes(prev_tag[8..16].try_into().unwrap()) as u128;
    let p2 = u64::from_le_bytes(prev_tag[16..24].try_into().unwrap()) as u128;
    let p3 = u64::from_le_bytes(prev_tag[24..32].try_into().unwrap()) as u128;

    let mut words = Vec::with_capacity(8 + txs.len() * 10);
    words.push(p0);
    words.push(p1);
    words.push(p2);
    words.push(p3);
    words.push(height as u128);
    words.push(view as u128);
    words.push(leader_id as u128);
    words.push(txs.len() as u128);
    for tx in txs {
        let (w0, w1) = tx.to_field_words();
        words.push(w0);
        words.push(w1);
        words.extend_from_slice(&tx.auth_field_words());
    }

    let (pows, r8) = crate::simd_field::precompute_r_pows_8(r);
    let acc = crate::simd_field::horner_stride8_batch_f127(&words, &pows, r8);
    // C-01: Mandatory trailing `* r` before adding `s` matches scalar 4-way bit-for-bit!
    let tag = add_mod(mul_mod(acc, r), s);
    zeroize_u128(&mut r);
    zeroize_u128(&mut s);
    tag.to_le_bytes()
}

// ============================================================================
// 3. BIP-152 Compact Batch Relay (`TurboShortIdKey`, `TurboCompactBatch`, `TurboMempool`)
// ============================================================================

/// Per-round Carter-Wegman universal-hash session key `(r, s)` over `F_(2^127 - 1)` for 8-byte
/// BIP-152 transaction short IDs (volatile-zeroized on `Drop`).
pub struct TurboShortIdKey {
    r: u128,
    s: u128,
}

impl TurboShortIdKey {
    /// Sample a fresh OS-random per-round short-ID session key with `r != 0` (M-13).
    pub fn generate() -> Self {
        let r = random_nonzero_field_elem();
        let s = random_field_elem();
        Self { r, s }
    }

    /// Construct from raw canonical field elements with `0 < r < PRIME_P` and `s < PRIME_P` (M-13).
    pub fn from_raw(r: u128, s: u128) -> Result<Self, TurboExpressError> {
        if r == 0 || r >= PRIME_P || s >= PRIME_P {
            return Err(TurboExpressError::FieldElementOutOfRange);
        }
        Ok(Self { r, s })
    }

    /// Duplicate the session key for sharing across validators within the same round.
    pub fn duplicate_for_round(&self) -> Self {
        Self {
            r: self.r,
            s: self.s,
        }
    }

    /// Compute the 8-byte Carter-Wegman universal-hash short ID for `tx` (binding body + auth).
    #[inline(always)]
    pub fn short_id(&self, tx: &TurboTx) -> u64 {
        let (w0, w1) = tx.to_field_words();
        let r_lo = self.r & 0xFFFF_FFFF_FFFF_FFFF;
        let r_hi = self.r >> 64;
        let mut acc = fma_mod_p(w0, r_lo, r_hi, w1);
        for aw in tx.auth_field_words() {
            acc = fma_mod_p(acc, r_lo, r_hi, aw);
        }
        let h = add_mod(mul_mod(reduce(acc), self.r), self.s);
        h as u64
    }
}

impl Drop for TurboShortIdKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.s);
    }
}

/// BIP-152-inspired compact block proposal transmitting 8-byte Carter-Wegman `short_ids` instead
/// of 88-byte full [`TurboTx`] entries (~11x wire bandwidth reduction on mempool hits for signed
/// transactions; 24B body + 64B split-verifier sender auth).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TurboCompactBatch {
    pub height: u64,
    pub view: u64,
    pub leader_id: u32,
    pub prev_tag: [u8; 32],
    pub block_tag: [u8; 32],
    pub short_ids: Vec<u64>,
    pub prefilled_txs: Vec<(u32, TurboTx)>,
}

impl TurboCompactBatch {
    /// Total number of transactions represented by this compact batch.
    #[inline]
    pub fn tx_count(&self) -> usize {
        self.short_ids.len().saturating_add(self.prefilled_txs.len())
    }

    /// Exact wire byte length of this compact batch.
    #[inline]
    pub fn wire_bytes(&self) -> usize {
        TURBO_COMPACT_HEADER_SIZE
            .saturating_add(4)
            .saturating_add(self.short_ids.len().saturating_mul(8))
            .saturating_add(self.prefilled_txs.len().saturating_mul(4 + TURBO_TX_SIZE))
    }

    /// Wire byte length of the equivalent full (non-compact) batch of 88-byte signed [`TurboTx`]s.
    #[inline]
    pub const fn full_block_wire_bytes(tx_count: usize) -> usize {
        TURBO_COMPACT_HEADER_SIZE.saturating_add(tx_count.saturating_mul(TURBO_TX_SIZE))
    }

    /// Bandwidth reduction ratio (`full_block_wire_bytes / wire_bytes`).
    #[inline]
    pub fn bandwidth_ratio(&self) -> f64 {
        let full = Self::full_block_wire_bytes(self.tx_count()) as f64;
        let compact = self.wire_bytes() as f64;
        if compact == 0.0 { 1.0 } else { full / compact }
    }

    /// Serialize to a compact little-endian wire buffer.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_bytes());
        out.extend_from_slice(&self.height.to_le_bytes());
        out.extend_from_slice(&self.view.to_le_bytes());
        out.extend_from_slice(&self.leader_id.to_le_bytes());
        out.extend_from_slice(&(self.short_ids.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.prev_tag);
        out.extend_from_slice(&self.block_tag);
        out.extend_from_slice(&(self.prefilled_txs.len() as u32).to_le_bytes());
        for &sid in &self.short_ids {
            out.extend_from_slice(&sid.to_le_bytes());
        }
        for &(idx, tx) in &self.prefilled_txs {
            out.extend_from_slice(&idx.to_le_bytes());
            out.extend_from_slice(&tx.to_bytes());
        }
        out
    }

    /// Deserialize from wire bytes.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, TurboExpressError> {
        if bytes.len() < TURBO_COMPACT_HEADER_SIZE + 4 {
            return Err(TurboExpressError::InvalidEncoding(
                "compact batch header truncated",
            ));
        }
        let height = u64::from_le_bytes(bytes[0..8].try_into().unwrap());
        let view = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
        let leader_id = u32::from_le_bytes(bytes[16..20].try_into().unwrap());
        let short_count = u32::from_le_bytes(bytes[20..24].try_into().unwrap()) as usize;
        let mut prev_tag = [0u8; 32];
        prev_tag.copy_from_slice(&bytes[24..56]);
        let mut block_tag = [0u8; 32];
        block_tag.copy_from_slice(&bytes[56..88]);
        let prefilled_count = u32::from_le_bytes(bytes[88..92].try_into().unwrap()) as usize;

        let short_bytes = short_count
            .checked_mul(8)
            .ok_or(TurboExpressError::InvalidEncoding(
                "compact batch short_ids length overflow",
            ))?;
        let prefilled_bytes = prefilled_count
            .checked_mul(4 + TURBO_TX_SIZE)
            .ok_or(TurboExpressError::InvalidEncoding(
                "compact batch prefilled length overflow",
            ))?;
        let expected = (TURBO_COMPACT_HEADER_SIZE + 4)
            .checked_add(short_bytes)
            .and_then(|v| v.checked_add(prefilled_bytes))
            .ok_or(TurboExpressError::InvalidEncoding(
                "compact batch total length overflow",
            ))?;
        if bytes.len() != expected {
            return Err(TurboExpressError::InvalidEncoding(
                "compact batch length mismatch",
            ));
        }

        let mut offset = TURBO_COMPACT_HEADER_SIZE + 4;
        let mut short_ids = Vec::with_capacity(short_count);
        for _ in 0..short_count {
            short_ids.push(u64::from_le_bytes(
                bytes[offset..offset + 8].try_into().unwrap(),
            ));
            offset += 8;
        }
        let mut prefilled_txs = Vec::with_capacity(prefilled_count);
        for _ in 0..prefilled_count {
            let idx = u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap());
            offset += 4;
            let raw: &[u8; TURBO_TX_SIZE] = bytes[offset..offset + TURBO_TX_SIZE]
                .try_into()
                .unwrap();
            prefilled_txs.push((idx, TurboTx::from_bytes(raw)));
            offset += TURBO_TX_SIZE;
        }

        Ok(Self {
            height,
            view,
            leader_id,
            prev_tag,
            block_tag,
            short_ids,
            prefilled_txs,
        })
    }
}

/// Collision-safe mempool bucket storing contiguous transactions alongside monotonic admission
/// sequence numbers so stale FIFO entries never evict newly re-inserted transactions (`L-03`).
#[derive(Default)]
struct TurboMempoolBucket {
    txs: Vec<TurboTx>,
    seqs: Vec<u64>,
}

/// Bounded, collision-safe O(1) short-ID-indexed mempool supporting BIP-152 compact batch relay
/// with validator-local sender authentication and bounded FIFO eviction (M-13).
pub struct TurboMempool {
    round_key: TurboShortIdKey,
    by_short_id: HashMap<u64, TurboMempoolBucket>,
    fifo_order: VecDeque<(u64, u64)>,
    next_admission_seq: u64,
    total_txs: usize,
    max_txs: usize,
    evict_oldest_on_full: bool,
    /// Optional validator-local `(verifier_id, sender_auth_keys)` enforcing authenticated admission (M-13).
    validator_auth: Option<(usize, Vec<[u8; 32]>)>,
}

impl Drop for TurboMempool {
    fn drop(&mut self) {
        if let Some((_, ref mut keys)) = self.validator_auth {
            for k in keys.iter_mut() {
                zeroize_slice(k);
            }
        }
    }
}

impl TurboMempool {
    /// Create a new mempool indexed under `round_key` with default `MAX_TURBO_MEMPOOL_TXS` cap.
    pub fn new(round_key: TurboShortIdKey) -> Self {
        Self {
            round_key,
            by_short_id: HashMap::new(),
            fifo_order: VecDeque::new(),
            next_admission_seq: 0,
            total_txs: 0,
            max_txs: MAX_TURBO_MEMPOOL_TXS,
            evict_oldest_on_full: false,
            validator_auth: None,
        }
    }

    /// Create an authenticated validator-local mempool enforcing `tx.verify_validator_auth` on
    /// every admission (`insert`, `insert_batch`, and `patch_missing_txs`) (M-13).
    pub fn new_authenticated(
        round_key: TurboShortIdKey,
        max_txs: usize,
        verifier_id: usize,
        sender_auth_keys: Vec<[u8; 32]>,
    ) -> Result<Self, TurboExpressError> {
        if verifier_id >= TURBO_NUM_VALIDATORS {
            return Err(TurboExpressError::InvalidParameters(
                "verifier_id out of range",
            ));
        }
        let cap = max_txs.max(1).min(MAX_TURBO_MEMPOOL_TXS);
        Ok(Self {
            round_key,
            by_short_id: HashMap::with_capacity(cap.min(4096)),
            fifo_order: VecDeque::with_capacity(cap.min(4096)),
            next_admission_seq: 0,
            total_txs: 0,
            max_txs: cap,
            evict_oldest_on_full: false,
            validator_auth: Some((verifier_id, sender_auth_keys)),
        })
    }

    /// Create a mempool pre-sized for `capacity` pending transactions (capped at `MAX_TURBO_MEMPOOL_TXS`).
    pub fn with_capacity(round_key: TurboShortIdKey, capacity: usize) -> Self {
        let cap = capacity.min(MAX_TURBO_MEMPOOL_TXS);
        Self {
            round_key,
            by_short_id: HashMap::with_capacity(cap),
            fifo_order: VecDeque::with_capacity(cap.min(4096)),
            next_admission_seq: 0,
            total_txs: 0,
            max_txs: MAX_TURBO_MEMPOOL_TXS,
            evict_oldest_on_full: false,
            validator_auth: None,
        }
    }

    /// Create a mempool with an explicit maximum pending transaction cap (M-13).
    pub fn with_max_txs(round_key: TurboShortIdKey, max_txs: usize) -> Self {
        let cap = max_txs.max(1).min(MAX_TURBO_MEMPOOL_TXS);
        Self {
            round_key,
            by_short_id: HashMap::with_capacity(cap.min(4096)),
            fifo_order: VecDeque::with_capacity(cap.min(4096)),
            next_admission_seq: 0,
            total_txs: 0,
            max_txs: cap,
            evict_oldest_on_full: false,
            validator_auth: None,
        }
    }

    /// Enable or disable bounded FIFO eviction of the oldest admitted entry when full (M-13).
    pub fn set_evict_oldest_on_full(&mut self, enabled: bool) {
        self.evict_oldest_on_full = enabled;
    }

    /// Evict up to `count` oldest admitted transactions in O(count) amortized time (M-13, L-03).
    pub fn evict_oldest(&mut self, count: usize) -> usize {
        let mut evicted = 0usize;
        while evicted < count {
            let Some((old_seq, old_sid)) = self.fifo_order.pop_front() else {
                break;
            };
            if let Some(bucket) = self.by_short_id.get_mut(&old_sid) {
                if let Some(pos) = bucket.seqs.iter().position(|&s| s == old_seq) {
                    bucket.txs.remove(pos);
                    bucket.seqs.remove(pos);
                    self.total_txs = self.total_txs.saturating_sub(1);
                    evicted += 1;
                }
                if bucket.txs.is_empty() {
                    self.by_short_id.remove(&old_sid);
                }
            }
        }
        evicted
    }

    /// Number of transactions currently indexed in this mempool.
    #[inline]
    pub fn len(&self) -> usize {
        self.total_txs
    }

    /// Whether the mempool is empty.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.total_txs == 0
    }

    /// Compute the 8-byte Carter-Wegman short ID for `tx`.
    #[inline(always)]
    pub fn compute_short_id(&self, tx: &TurboTx) -> u64 {
        self.round_key.short_id(tx)
    }

    fn validate_tx_for_admission(
        &self,
        index: usize,
        tx: &TurboTx,
        explicit_auth: Option<(usize, &[[u8; 32]])>,
    ) -> Result<(), TurboExpressError> {
        if tx.amount == 0 {
            return Err(TurboExpressError::InvalidTx {
                index,
                reason: "zero transfer amount",
            });
        }
        if tx.sender_id == tx.recipient_id {
            return Err(TurboExpressError::InvalidTx {
                index,
                reason: "self-transfer forbidden",
            });
        }
        if tx.page_id == 0 {
            return Err(TurboExpressError::InvalidTx {
                index,
                reason: "page_id must be >= 1",
            });
        }
        let auth_pair = explicit_auth.or_else(|| {
            self.validator_auth
                .as_ref()
                .map(|(vid, keys)| (*vid, keys.as_slice()))
        });
        if let Some((verifier_id, keys)) = auth_pair {
            if verifier_id >= TURBO_NUM_VALIDATORS {
                return Err(TurboExpressError::InvalidParameters(
                    "verifier_id out of range",
                ));
            }
            let s = tx.sender_id as usize;
            let r = tx.recipient_id as usize;
            if s >= keys.len() {
                return Err(TurboExpressError::AccountOutOfRange {
                    account_id: tx.sender_id,
                    max_accounts: keys.len(),
                });
            }
            if r >= keys.len() {
                return Err(TurboExpressError::AccountOutOfRange {
                    account_id: tx.recipient_id,
                    max_accounts: keys.len(),
                });
            }
            if !tx.verify_validator_auth(verifier_id, &keys[s]) {
                return Err(TurboExpressError::InvalidTx {
                    index,
                    reason: "invalid per-sender authorization",
                });
            }
        }
        Ok(())
    }

    fn validate_batch_admission(
        &self,
        txs: &[TurboTx],
        explicit_auth: Option<(usize, &[[u8; 32]])>,
    ) -> Result<Vec<u64>, TurboExpressError> {
        let mut sids = Vec::with_capacity(txs.len());
        let mut seen_first: HashMap<u64, usize> = HashMap::with_capacity(txs.len());
        let mut seen_extra: HashMap<u64, Vec<usize>> = HashMap::new();
        let mut new_count = 0usize;
        for (index, tx) in txs.iter().enumerate() {
            self.validate_tx_for_admission(index, tx, explicit_auth)?;
            let sid = self.round_key.short_id(tx);
            sids.push(sid);
            let existing_bucket = self.by_short_id.get(&sid);
            if existing_bucket.is_some_and(|b| b.txs.contains(tx)) {
                continue;
            }
            let existing_len = existing_bucket.map_or(0, |b| b.txs.len());
            let pending_for_sid = if let Some(&first_idx) = seen_first.get(&sid) {
                if &txs[first_idx] == tx {
                    continue;
                }
                let extra = seen_extra.entry(sid).or_default();
                if extra.iter().any(|&idx| &txs[idx] == tx) {
                    continue;
                }
                extra.push(index);
                1 + extra.len()
            } else {
                seen_first.insert(sid, index);
                1
            };
            if existing_len.saturating_add(pending_for_sid) > MAX_TURBO_SHORT_ID_BUCKET_DEPTH {
                return Err(TurboExpressError::InvalidParameters(
                    "turbo mempool short-ID collision bucket full",
                ));
            }
            new_count += 1;
        }
        if !self.evict_oldest_on_full && self.total_txs.saturating_add(new_count) > self.max_txs {
            return Err(TurboExpressError::InvalidParameters(
                "turbo mempool capacity exceeded",
            ));
        }
        Ok(sids)
    }

    fn insert_bucketed(&mut self, sid: u64, tx: TurboTx) -> Result<(), TurboExpressError> {
        if let Some(bucket) = self.by_short_id.get(&sid)
            && bucket.txs.contains(&tx)
        {
            return Ok(());
        }
        if self.total_txs >= self.max_txs {
            if self.evict_oldest_on_full && self.evict_oldest(1) > 0 {
                // Freed one slot via bounded FIFO eviction.
            } else {
                return Err(TurboExpressError::InvalidParameters(
                    "turbo mempool capacity exceeded",
                ));
            }
        }
        let bucket = self.by_short_id.entry(sid).or_default();
        if bucket.txs.len() >= MAX_TURBO_SHORT_ID_BUCKET_DEPTH {
            return Err(TurboExpressError::InvalidParameters(
                "turbo mempool short-ID collision bucket full",
            ));
        }
        let seq = self.next_admission_seq;
        self.next_admission_seq = self.next_admission_seq.wrapping_add(1);
        bucket.txs.push(tx);
        bucket.seqs.push(seq);
        self.fifo_order.push_back((seq, sid));
        self.total_txs += 1;
        Ok(())
    }

    /// Admit and index a single transaction without silent short-ID collision overwrite (M-13).
    #[inline]
    pub fn insert(&mut self, tx: TurboTx) -> Result<u64, TurboExpressError> {
        self.validate_tx_for_admission(0, &tx, None)?;
        let sid = self.round_key.short_id(&tx);
        self.insert_bucketed(sid, tx)?;
        Ok(sid)
    }

    /// Admit and index a single transaction after verifying validator-local sender authentication (M-13).
    pub fn insert_authenticated(
        &mut self,
        tx: TurboTx,
        verifier_id: usize,
        sender_auth_keys: &[[u8; 32]],
    ) -> Result<u64, TurboExpressError> {
        self.validate_tx_for_admission(0, &tx, Some((verifier_id, sender_auth_keys)))?;
        let sid = self.round_key.short_id(&tx);
        self.insert_bucketed(sid, tx)?;
        Ok(sid)
    }

    /// Admit and index a slice of transactions in O(N), returning their 8-byte short IDs (L-02).
    pub fn insert_batch(&mut self, txs: &[TurboTx]) -> Result<Vec<u64>, TurboExpressError> {
        let sids = self.validate_batch_admission(txs, None)?;
        let reserve_n = txs.len().min(self.max_txs.saturating_sub(self.total_txs));
        self.by_short_id.reserve(reserve_n);
        for (&tx, &sid) in txs.iter().zip(sids.iter()) {
            self.insert_bucketed(sid, tx)?;
        }
        Ok(sids)
    }

    /// Admit and index a slice of transactions after verifying validator-local sender authentication (M-13, L-02).
    pub fn insert_batch_authenticated(
        &mut self,
        txs: &[TurboTx],
        verifier_id: usize,
        sender_auth_keys: &[[u8; 32]],
    ) -> Result<Vec<u64>, TurboExpressError> {
        let sids = self.validate_batch_admission(txs, Some((verifier_id, sender_auth_keys)))?;
        let reserve_n = txs.len().min(self.max_txs.saturating_sub(self.total_txs));
        self.by_short_id.reserve(reserve_n);
        for (&tx, &sid) in txs.iter().zip(sids.iter()) {
            self.insert_bucketed(sid, tx)?;
        }
        Ok(sids)
    }

    /// O(1) lookup by 8-byte short ID. Returns `Some(tx)` only if unambiguous (bucket len == 1).
    #[inline(always)]
    pub fn get(&self, short_id: u64) -> Option<TurboTx> {
        let bucket = self.by_short_id.get(&short_id)?;
        if bucket.txs.len() == 1 {
            Some(bucket.txs[0])
        } else {
            None
        }
    }

    /// Evict committed transactions by their short IDs.
    pub fn evict_short_ids(&mut self, short_ids: &[u64]) {
        for &sid in short_ids {
            if let Some(removed) = self.by_short_id.remove(&sid) {
                self.total_txs = self.total_txs.saturating_sub(removed.txs.len());
            }
        }
        if self.total_txs == 0 {
            self.fifo_order.clear();
        } else if self.fifo_order.len() > self.total_txs.saturating_mul(2).max(1024) {
            self.fifo_order.retain(|&(seq, sid)| {
                self.by_short_id
                    .get(&sid)
                    .is_some_and(|b| b.seqs.contains(&seq))
            });
        }
    }

    /// Build a [`TurboCompactBatch`] with a full 256-bit `SHA3-256` `block_tag` (H-23) alongside
    /// a 4-way pipelined Carter-Wegman seal tag and 8-byte universal-hash short IDs.
    pub fn build_compact_batch(
        &self,
        height: u64,
        view: u64,
        leader_id: u32,
        prev_tag: [u8; 32],
        txs: &[TurboTx],
        seal_key: TurboCwKey,
    ) -> (TurboCompactBatch, [u8; 16]) {
        build_compact_batch(
            &self.round_key,
            height,
            view,
            leader_id,
            prev_tag,
            txs,
            seal_key,
        )
    }

    /// Reconstruct a full transaction batch in O(N) from a [`TurboCompactBatch`].
    pub fn reconstruct_batch(
        &self,
        compact: &TurboCompactBatch,
        out: &mut Vec<TurboTx>,
    ) -> Result<(), Vec<usize>> {
        reconstruct_batch_with_lookup(|sid| self.get(sid), compact, out)
    }

    /// Patch missing indices returned by [`reconstruct_batch`] and index them into the mempool
    /// after validating structural and (if configured) per-sender auth invariants (M-13).
    pub fn patch_missing_txs(
        &mut self,
        buf: &mut [TurboTx],
        fetched: &[(usize, TurboTx)],
    ) -> Result<(), TurboExpressError> {
        for &(idx, ref tx) in fetched {
            if idx >= buf.len() {
                return Err(TurboExpressError::InvalidParameters(
                    "missing tx patch index out of bounds",
                ));
            }
            self.validate_tx_for_admission(idx, tx, None)?;
        }
        for &(idx, tx) in fetched {
            buf[idx] = tx;
            let sid = self.round_key.short_id(&tx);
            let _ = self.insert_bucketed(sid, tx);
        }
        Ok(())
    }
}

/// Build a BIP-152 [`TurboCompactBatch`] with a full 256-bit `SHA3-256` `block_tag` (H-23),
/// 8-byte Carter-Wegman short IDs, and a 4-way pipelined single-use CW block seal (C-01).
pub fn build_compact_batch(
    short_id_key: &TurboShortIdKey,
    height: u64,
    view: u64,
    leader_id: u32,
    prev_tag: [u8; 32],
    txs: &[TurboTx],
    seal_key: TurboCwKey,
) -> (TurboCompactBatch, [u8; 16]) {
    let block_tag = compute_turbo_public_block_tag(&prev_tag, height, view, leader_id, txs);
    let cw_seal = seal_tx_batch_4way(seal_key, &prev_tag, height, view, leader_id, txs);
    let mut short_ids = Vec::with_capacity(txs.len());
    for tx in txs {
        short_ids.push(short_id_key.short_id(tx));
    }
    (
        TurboCompactBatch {
            height,
            view,
            leader_id,
            prev_tag,
            block_tag,
            short_ids,
            prefilled_txs: Vec::new(),
        },
        cw_seal,
    )
}

fn reconstruct_batch_with_lookup(
    lookup_unique: impl Fn(u64) -> Option<TurboTx>,
    compact: &TurboCompactBatch,
    out: &mut Vec<TurboTx>,
) -> Result<(), Vec<usize>> {
    let Some(total) = compact
        .short_ids
        .len()
        .checked_add(compact.prefilled_txs.len())
    else {
        return Err(vec![usize::MAX]);
    };
    out.clear();
    out.reserve(total);

    if compact.prefilled_txs.is_empty() {
        let mut missing = Vec::new();
        for (idx, &sid) in compact.short_ids.iter().enumerate() {
            if let Some(tx) = lookup_unique(sid) {
                out.push(tx);
            } else {
                missing.push(idx);
                out.push(TurboTx::new(0, 0, 0, 0));
            }
        }
        if missing.is_empty() {
            Ok(())
        } else {
            Err(missing)
        }
    } else {
        let mut slots: Vec<Option<TurboTx>> = vec![None; total];
        for &(idx, tx) in &compact.prefilled_txs {
            let i = idx as usize;
            if i >= total || slots[i].is_some() {
                return Err(vec![i]);
            }
            slots[i] = Some(tx);
        }
        let mut sid_iter = compact.short_ids.iter();
        let mut missing = Vec::new();
        for (idx, slot) in slots.iter_mut().enumerate() {
            if slot.is_some() {
                continue;
            }
            if let Some(&sid) = sid_iter.next() {
                if let Some(tx) = lookup_unique(sid) {
                    *slot = Some(tx);
                } else {
                    missing.push(idx);
                }
            } else {
                missing.push(idx);
            }
        }
        for slot in slots {
            out.push(slot.unwrap_or(TurboTx::new(0, 0, 0, 0)));
        }
        if !missing.is_empty() {
            return Err(missing);
        }
        Ok(())
    }
}

/// Reconstruct a full transaction batch from a BIP-152 [`TurboCompactBatch`] against a
/// collision-safe bucketed `short_id -> Vec<TurboTx>` mempool table (M-13).
pub fn reconstruct_batch_bucketed(
    mempool: &HashMap<u64, Vec<TurboTx>>,
    compact: &TurboCompactBatch,
    out: &mut Vec<TurboTx>,
) -> Result<(), Vec<usize>> {
    reconstruct_batch_with_lookup(
        |sid| {
            let bucket = mempool.get(&sid)?;
            if bucket.len() == 1 {
                Some(bucket[0])
            } else {
                None
            }
        },
        compact,
        out,
    )
}

/// Reconstruct a full transaction batch from a BIP-152 [`TurboCompactBatch`] against a
/// `short_id -> TurboTx` map (compatibility wrapper).
pub fn reconstruct_batch(
    mempool: &HashMap<u64, TurboTx>,
    compact: &TurboCompactBatch,
    out: &mut Vec<TurboTx>,
) -> Result<(), Vec<usize>> {
    let bucketed: HashMap<u64, Vec<TurboTx>> =
        mempool.iter().map(|(&k, &v)| (k, vec![v])).collect();
    reconstruct_batch_bucketed(&bucketed, compact, out)
}

// ============================================================================
// 4. Isolated Flat `TurboLedger` with Zero-Alloc LIFO Undo-Log Rollback
// ============================================================================

/// Private unforgeable witness proving `>= TURBO_QUORUM` authenticated peer `Commit` votes
/// certified a batch at `height` (H-10).
struct QuorumOverrideProof {
    height: u64,
    peer_commit_votes: usize,
}

/// Isolated O(1) flat-array validator ledger with per-validator independent sender auth keys (C-26).
#[derive(Clone)]
pub struct TurboLedger {
    pub height: u64,
    pub tip_tag: [u8; 32],
    verifier_id: usize,
    balances: Vec<u64>,
    last_pages: Vec<u64>,
    /// Per-account verifier secret held strictly by this validator (`verifier_id`, C-26).
    sender_auth_keys: Vec<[u8; 32]>,
    /// Pre-allocated LIFO undo log `(tagged_account_id, prev_balance, prev_page_id)`.
    undo_log: Vec<(u32, u64, u64)>,
    undo_len: usize,
    /// Target height of the currently staged uncommitted batch, if any (L-04).
    staged_height: Option<u64>,
}

impl fmt::Debug for TurboLedger {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TurboLedger")
            .field("height", &self.height)
            .field("tip_tag", &self.tip_tag)
            .field("verifier_id", &self.verifier_id)
            .field("num_accounts", &self.balances.len())
            .field("sender_auth_keys", &"<REDACTED>")
            .field("undo_len", &self.undo_len)
            .finish()
    }
}

impl Drop for TurboLedger {
    fn drop(&mut self) {
        for k in self.sender_auth_keys.iter_mut() {
            zeroize_slice(k);
        }
    }
}

impl TurboLedger {
    /// Initialize a standalone flat ledger (validator 0) with OS-random per-account sender auth keys.
    pub fn new(initial_balances: Vec<u64>) -> Self {
        let n = initial_balances.len();
        let mut keys = vec![[0u8; 32]; n];
        let mut raw = vec![0u8; n.saturating_mul(32)];
        if !raw.is_empty() {
            fill_os_random(&mut raw);
            for (i, dst) in keys.iter_mut().enumerate() {
                dst.copy_from_slice(&raw[i * 32..(i + 1) * 32]);
            }
            zeroize_slice(&mut raw);
        }
        Self::new_for_validator(0, initial_balances, keys)
    }

    /// Initialize an isolated validator ledger with this validator's independent per-account
    /// sender verifier keys (C-26).
    pub fn new_for_validator(
        verifier_id: usize,
        initial_balances: Vec<u64>,
        sender_auth_keys: Vec<[u8; 32]>,
    ) -> Self {
        assert!(
            verifier_id < TURBO_NUM_VALIDATORS,
            "verifier_id out of range"
        );
        assert!(
            initial_balances.len() <= MAX_TURBO_ACCOUNTS,
            "account count exceeds 2^31 - 1"
        );
        assert_eq!(
            initial_balances.len(),
            sender_auth_keys.len(),
            "sender_auth_keys length must match initial_balances"
        );
        let n = initial_balances.len();
        Self {
            height: 0,
            tip_tag: TURBO_GENESIS_TAG,
            verifier_id,
            balances: initial_balances,
            last_pages: vec![0u64; n],
            sender_auth_keys,
            undo_log: vec![(0u32, 0u64, 0u64); 20_480],
            undo_len: 0,
            staged_height: None,
        }
    }

    /// Sign `tx` for this standalone ledger's `verifier_id`.
    pub fn sign_tx_for_self(&self, tx: &mut TurboTx) -> Result<(), TurboExpressError> {
        let s = tx.sender_id as usize;
        let key = self
            .sender_auth_keys
            .get(s)
            .ok_or(TurboExpressError::AccountOutOfRange {
                account_id: tx.sender_id,
                max_accounts: self.balances.len(),
            })?;
        tx.auth_tags[self.verifier_id] = compute_turbo_tx_validator_auth(
            self.verifier_id as u32,
            key,
            tx.sender_id,
            tx.recipient_id,
            tx.amount,
            tx.page_id,
        );
        Ok(())
    }

    /// Number of accounts in the flat ledger table.
    #[inline(always)]
    pub fn num_accounts(&self) -> usize {
        self.balances.len()
    }

    /// O(1) balance query.
    #[inline(always)]
    pub fn balance_of(&self, account_id: u32) -> u64 {
        self.balances.get(account_id as usize).copied().unwrap_or(0)
    }

    /// O(1) last committed monotonic `page_id` query.
    #[inline(always)]
    pub fn last_page_of(&self, account_id: u32) -> u64 {
        self.last_pages.get(account_id as usize).copied().unwrap_or(0)
    }

    /// Contiguous read-only slice of all account balances.
    #[inline]
    pub fn balances(&self) -> &[u64] {
        &self.balances
    }

    /// Contiguous read-only slice of all monotonic `last_pages`.
    #[inline]
    pub fn last_pages(&self) -> &[u64] {
        &self.last_pages
    }

    /// Roll back all staged speculative mutations in exact reverse LIFO order.
    #[inline]
    fn rollback_undo_log(&mut self) {
        let len = self.undo_len;
        if len == 0 {
            self.staged_height = None;
            return;
        }
        let balances = self.balances.as_mut_slice();
        let last_pages = self.last_pages.as_mut_slice();
        for &(tagged_acct, old_bal, old_page) in self.undo_log[..len].iter().rev() {
            if (tagged_acct & RECIPIENT_UNDO_FLAG) != 0 {
                let idx = (tagged_acct & !RECIPIENT_UNDO_FLAG) as usize;
                balances[idx] = old_bal;
            } else {
                let idx = tagged_acct as usize;
                balances[idx] = old_bal;
                last_pages[idx] = old_page;
            }
        }
        self.undo_len = 0;
        self.staged_height = None;
    }

    /// Speculatively validate and stage `txs` in-place with zero heap allocations on the steady
    /// path. If ANY transaction fails (zero amount, self-transfer, out-of-range account,
    /// non-monotonic/replayed `page_id`, overdraft, or `u64` overflow), rolls back every earlier
    /// mutation in exact LIFO order before returning `Err`.
    pub fn stage_batch(
        &mut self,
        height: u64,
        prev_tag: &[u8; 32],
        txs: &[TurboTx],
    ) -> Result<(), TurboExpressError> {
        if self.staged_height.is_some() || self.undo_len != 0 {
            return Err(TurboExpressError::InvalidParameters(
                "cannot stage_batch while a previous staged batch is still uncommitted",
            ));
        }
        let expected_height = self
            .height
            .checked_add(1)
            .ok_or(TurboExpressError::ChainLinkMismatch {
                expected_height: u64::MAX,
                got_height: height,
            })?;
        if height != expected_height || !ct_eq_32(prev_tag, &self.tip_tag) {
            return Err(TurboExpressError::ChainLinkMismatch {
                expected_height,
                got_height: height,
            });
        }

        let needed = txs.len().checked_mul(2).ok_or(
            TurboExpressError::InvalidParameters("batch too large for undo log"),
        )?;
        if self.undo_log.len() < needed {
            self.undo_log.resize(needed, (0, 0, 0));
        }
        self.undo_len = 0;

        let max_accounts = self.balances.len();
        let verifier_id = self.verifier_id;
        let balances = self.balances.as_mut_slice();
        let last_pages = self.last_pages.as_mut_slice();
        let sender_auth_keys = self.sender_auth_keys.as_slice();
        let undo_pairs = self.undo_log[..needed].chunks_exact_mut(2);

        let mut applied = 0usize;
        let mut fail: Option<TurboExpressError> = None;

        for (index, (tx, log_pair)) in txs.iter().zip(undo_pairs).enumerate() {
            let amount = tx.amount;
            let sender = tx.sender_id;
            let recipient = tx.recipient_id;
            let page_id = tx.page_id;

            if amount == 0 {
                fail = Some(TurboExpressError::InvalidTx {
                    index,
                    reason: "zero transfer amount",
                });
                break;
            }
            if sender == recipient {
                fail = Some(TurboExpressError::InvalidTx {
                    index,
                    reason: "self-transfer forbidden",
                });
                break;
            }
            let s = sender as usize;
            let r = recipient as usize;
            if s >= max_accounts {
                fail = Some(TurboExpressError::AccountOutOfRange {
                    account_id: sender,
                    max_accounts,
                });
                break;
            }
            if r >= max_accounts {
                fail = Some(TurboExpressError::AccountOutOfRange {
                    account_id: recipient,
                    max_accounts,
                });
                break;
            }

            // C-26: Strictly verify per-sender independent authorization BEFORE state checks!
            if !tx.verify_validator_auth(verifier_id, &sender_auth_keys[s]) {
                fail = Some(TurboExpressError::InvalidTx {
                    index,
                    reason: "invalid per-sender authorization",
                });
                break;
            }

            let old_s_page = last_pages[s];
            if page_id <= old_s_page {
                fail = Some(TurboExpressError::InvalidTx {
                    index,
                    reason: "non-monotonic or replayed page_id",
                });
                break;
            }

            let old_s_bal = balances[s];
            if old_s_bal < amount {
                fail = Some(TurboExpressError::InvalidTx {
                    index,
                    reason: "insufficient balance",
                });
                break;
            }

            let old_r_bal = balances[r];
            let Some(new_r_bal) = old_r_bal.checked_add(amount) else {
                fail = Some(TurboExpressError::InvalidTx {
                    index,
                    reason: "recipient balance overflow",
                });
                break;
            };

            log_pair[0] = (sender, old_s_bal, old_s_page);
            log_pair[1] = (recipient | RECIPIENT_UNDO_FLAG, old_r_bal, 0);
            applied += 2;

            balances[s] = old_s_bal - amount;
            last_pages[s] = page_id;
            balances[r] = new_r_bal;
        }

        self.undo_len = applied;
        if let Some(err) = fail {
            self.rollback_undo_log();
            return Err(err);
        }
        self.staged_height = Some(height);
        Ok(())
    }

    /// Stage a batch whose state transition has ALREADY been certified by `>= TURBO_QUORUM` (3)
    /// authenticated peer `Commit` votes from the other validators (H-20 quorum commit-override),
    /// validating 100% of state, balance, nonce, and chain-link invariants while bypassing only
    /// this 4th validator's corrupted non-transferable symmetric `auth_tags[me]`.
    ///
    /// H-10: Privatized and gated by an unforgeable [`QuorumOverrideProof`] witness constructible
    /// ONLY inside this module after verifying `>= TURBO_QUORUM` distinct authenticated peer commits.
    fn stage_batch_quorum_override(
        &mut self,
        proof: QuorumOverrideProof,
        expected_height: u64,
        expected_prev_tag: &[u8; 32],
        batch: &[TurboTx],
    ) -> Result<(), TurboExpressError> {
        if proof.peer_commit_votes < TURBO_QUORUM || proof.height != expected_height {
            return Err(TurboExpressError::QuorumNotReached {
                phase: "CommitOverride",
                votes: proof.peer_commit_votes,
                quorum: TURBO_QUORUM,
            });
        }
        // M-16 / L-04: Mirror `stage_batch` uncommitted-staging guard and checked arithmetic so a prior
        // uncommitted `undo_log` or empty staged batch can never be overwritten.
        if self.staged_height.is_some() || self.undo_len != 0 {
            return Err(TurboExpressError::InvalidParameters(
                "cannot stage_batch_quorum_override while a previous staged batch is still uncommitted",
            ));
        }
        let next_height = self
            .height
            .checked_add(1)
            .ok_or(TurboExpressError::ChainLinkMismatch {
                expected_height: u64::MAX,
                got_height: expected_height,
            })?;
        if expected_height != next_height || !ct_eq_32(expected_prev_tag, &self.tip_tag) {
            return Err(TurboExpressError::ChainLinkMismatch {
                expected_height: next_height,
                got_height: expected_height,
            });
        }
        let needed = batch.len().checked_mul(2).ok_or(
            TurboExpressError::InvalidParameters("batch too large for undo log"),
        )?;
        if self.undo_log.len() < needed {
            self.undo_log.resize(needed, (0, 0, 0));
        }
        self.undo_len = 0;

        let max_accounts = self.balances.len();
        let balances = self.balances.as_mut_slice();
        let last_pages = self.last_pages.as_mut_slice();
        let undo_pairs = self.undo_log[..needed].chunks_exact_mut(2);

        let mut applied = 0usize;
        let mut fail: Option<TurboExpressError> = None;

        for (index, (tx, log_pair)) in batch.iter().zip(undo_pairs).enumerate() {
            let sender = tx.sender_id;
            let recipient = tx.recipient_id;
            let amount = tx.amount;
            let page_id = tx.page_id;

            if amount == 0 {
                fail = Some(TurboExpressError::InvalidTx {
                    index,
                    reason: "zero transfer amount",
                });
                break;
            }
            if sender == recipient {
                fail = Some(TurboExpressError::InvalidTx {
                    index,
                    reason: "self-transfer forbidden",
                });
                break;
            }
            let s = sender as usize;
            let r = recipient as usize;
            if s >= max_accounts {
                fail = Some(TurboExpressError::AccountOutOfRange {
                    account_id: sender,
                    max_accounts,
                });
                break;
            }
            if r >= max_accounts {
                fail = Some(TurboExpressError::AccountOutOfRange {
                    account_id: recipient,
                    max_accounts,
                });
                break;
            }

            let old_s_page = last_pages[s];
            if page_id <= old_s_page {
                fail = Some(TurboExpressError::InvalidTx {
                    index,
                    reason: "non-monotonic or replayed page_id",
                });
                break;
            }

            let old_s_bal = balances[s];
            if old_s_bal < amount {
                fail = Some(TurboExpressError::InvalidTx {
                    index,
                    reason: "insufficient balance",
                });
                break;
            }

            let old_r_bal = balances[r];
            let Some(new_r_bal) = old_r_bal.checked_add(amount) else {
                fail = Some(TurboExpressError::InvalidTx {
                    index,
                    reason: "recipient balance overflow",
                });
                break;
            };

            log_pair[0] = (sender, old_s_bal, old_s_page);
            log_pair[1] = (recipient | RECIPIENT_UNDO_FLAG, old_r_bal, 0);
            applied += 2;

            balances[s] = old_s_bal - amount;
            last_pages[s] = page_id;
            balances[r] = new_r_bal;
        }

        self.undo_len = applied;
        if let Some(err) = fail {
            self.rollback_undo_log();
            return Err(err);
        }
        self.staged_height = Some(expected_height);
        Ok(())
    }

    /// Finalize the currently staged batch in O(1), advancing `height` and `tip_tag` (L-04).
    #[inline]
    pub fn commit_staged(
        &mut self,
        height: u64,
        block_tag: [u8; 32],
    ) -> Result<(), TurboExpressError> {
        let expected_height = self
            .height
            .checked_add(1)
            .ok_or(TurboExpressError::ChainLinkMismatch {
                expected_height: u64::MAX,
                got_height: height,
            })?;
        if self.staged_height != Some(height) {
            return Err(TurboExpressError::InvalidParameters(
                "cannot commit_staged without a matching staged batch",
            ));
        }
        if height != expected_height {
            return Err(TurboExpressError::ChainLinkMismatch {
                expected_height,
                got_height: height,
            });
        }
        self.height = height;
        self.tip_tag = block_tag;
        self.undo_len = 0;
        self.staged_height = None;
        Ok(())
    }

    /// Abort the currently staged batch, restoring exact pre-batch balances and `last_pages`.
    #[inline]
    pub fn abort_staged(&mut self) {
        self.rollback_undo_log();
    }
}

// ============================================================================
// 5. Flat Pairwise OTP+CW Vote Decks (`TurboLinkDeck`)
// ============================================================================

/// Fixed-size 56-byte single-use OTP pad volatile-zeroized on `Drop`.
struct TurboOtpPad([u8; VOTE_PAYLOAD_LEN]);

impl Drop for TurboOtpPad {
    fn drop(&mut self) {
        zeroize_slice(&mut self.0);
    }
}

/// Single-use pairwise OTP pad + Carter-Wegman MAC key slot for one BFT vote frame.
struct TurboLinkSlot {
    otp_pad: TurboOtpPad,
    cw_key: TurboCwKey,
}

/// Pre-provisioned flat O(1) pairwise OTP+CW vote deck with O(1) prefix draining (M-14).
struct TurboLinkDeck {
    slots: VecDeque<Option<TurboLinkSlot>>,
    base_slot_id: u64,
    next_send_idx: u64,
}

impl TurboLinkDeck {
    fn create_pair(count: usize) -> (Self, Self) {
        let (out_slots, in_slots) = Self::generate_slot_pairs(count);
        (
            Self {
                slots: VecDeque::from(out_slots),
                base_slot_id: 0,
                next_send_idx: 0,
            },
            Self {
                slots: VecDeque::from(in_slots),
                base_slot_id: 0,
                next_send_idx: 0,
            },
        )
    }

    fn generate_slot_pairs(count: usize) -> (Vec<Option<TurboLinkSlot>>, Vec<Option<TurboLinkSlot>>) {
        let mut out_slots = Vec::with_capacity(count);
        let mut in_slots = Vec::with_capacity(count);
        if count == 0 {
            return (out_slots, in_slots);
        }
        let pad_bytes = count
            .checked_mul(VOTE_PAYLOAD_LEN)
            .expect("TurboLinkDeck pad buffer overflow");
        let mut pads = vec![0u8; pad_bytes];
        fill_os_random(&mut pads);

        for i in 0..count {
            let (cw_a, cw_b) = TurboCwKey::generate_directed_pair();
            let mut pad = [0u8; VOTE_PAYLOAD_LEN];
            pad.copy_from_slice(&pads[i * VOTE_PAYLOAD_LEN..(i + 1) * VOTE_PAYLOAD_LEN]);
            out_slots.push(Some(TurboLinkSlot {
                otp_pad: TurboOtpPad(pad),
                cw_key: cw_a,
            }));
            in_slots.push(Some(TurboLinkSlot {
                otp_pad: TurboOtpPad(pad),
                cw_key: cw_b,
            }));
            zeroize_slice(&mut pad);
        }
        zeroize_slice(&mut pads);
        (out_slots, in_slots)
    }

    fn append_slots(&mut self, extra: Vec<Option<TurboLinkSlot>>) {
        self.slots.extend(extra);
    }

    #[inline]
    fn drain_consumed_prefix(&mut self) {
        while matches!(self.slots.front(), Some(None)) {
            self.slots.pop_front();
            self.base_slot_id = self.base_slot_id.saturating_add(1);
        }
    }

    #[inline]
    fn seal_vote(
        &mut self,
        from: u32,
        to: u32,
        payload: &[u8; VOTE_PAYLOAD_LEN],
    ) -> Result<TurboVoteFrame, TurboExpressError> {
        let idx = self.next_send_idx;
        let next_idx = idx
            .checked_add(1)
            .ok_or(TurboExpressError::OtpDeckExhausted)?;
        let rel = idx
            .checked_sub(self.base_slot_id)
            .and_then(|v| usize::try_from(v).ok())
            .ok_or(TurboExpressError::OtpDeckExhausted)?;
        let slot = self
            .slots
            .get_mut(rel)
            .and_then(Option::take)
            .ok_or(TurboExpressError::OtpDeckExhausted)?;
        self.next_send_idx = next_idx;
        self.drain_consumed_prefix();

        let TurboLinkSlot { otp_pad, cw_key } = slot;
        let mut ct = [0u8; VOTE_PAYLOAD_LEN];
        for i in 0..VOTE_PAYLOAD_LEN {
            ct[i] = payload[i] ^ otp_pad.0[i];
        }
        drop(otp_pad);

        let tag = cw_key.mac_vote_consume(idx, from, to, &ct);
        Ok(TurboVoteFrame {
            slot_id: idx,
            from,
            to,
            ciphertext: ct,
            tag,
        })
    }

    #[inline]
    fn open_vote(
        &mut self,
        frame: &TurboVoteFrame,
        expected_from: u32,
        expected_to: u32,
    ) -> Result<[u8; VOTE_PAYLOAD_LEN], TurboExpressError> {
        if frame.from != expected_from || frame.to != expected_to {
            return Err(TurboExpressError::InvalidEncoding("vote endpoint mismatch"));
        }
        let rel = frame
            .slot_id
            .checked_sub(self.base_slot_id)
            .and_then(|v| usize::try_from(v).ok())
            .ok_or(TurboExpressError::OtpDeckExhausted)?;
        let slot = self
            .slots
            .get_mut(rel)
            .and_then(Option::take)
            .ok_or(TurboExpressError::OtpDeckExhausted)?;

        let TurboLinkSlot { otp_pad, cw_key } = slot;
        let computed = cw_key.mac_vote_consume(frame.slot_id, frame.from, frame.to, &frame.ciphertext);
        if !ct_eq_16(&computed, &frame.tag) {
            drop(otp_pad);
            self.drain_consumed_prefix();
            return Err(TurboExpressError::InvalidMac);
        }

        // M-07: Strictly after Carter-Wegman MAC verification succeeds, drop and zeroize any
        // skipped prior slots in `0..rel` before draining the prefix so unconsumed skipped votes
        // can never jam prefix draining or retain secret OTP/CW keys forever.
        for skipped in 0..rel {
            drop(self.slots[skipped].take());
        }
        self.drain_consumed_prefix();

        let mut pt = [0u8; VOTE_PAYLOAD_LEN];
        for i in 0..VOTE_PAYLOAD_LEN {
            pt[i] = frame.ciphertext[i] ^ otp_pad.0[i];
        }
        drop(otp_pad);
        Ok(pt)
    }
}

/// Fixed-size OTP-encrypted + Carter-Wegman-authenticated peer vote frame.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct TurboVoteFrame {
    slot_id: u64,
    from: u32,
    to: u32,
    ciphertext: [u8; VOTE_PAYLOAD_LEN],
    tag: [u8; 16],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum TurboVoteKind {
    Prepare = 2,
    Commit = 3,
}

#[inline(always)]
fn encode_vote(
    kind: TurboVoteKind,
    voter_id: u32,
    height: u64,
    view: u64,
    block_tag: &[u8; 32],
) -> [u8; VOTE_PAYLOAD_LEN] {
    let mut buf = [0u8; VOTE_PAYLOAD_LEN];
    buf[0] = kind as u8;
    buf[4..8].copy_from_slice(&voter_id.to_le_bytes());
    buf[8..16].copy_from_slice(&height.to_le_bytes());
    buf[16..24].copy_from_slice(&view.to_le_bytes());
    buf[24..56].copy_from_slice(block_tag);
    buf
}

#[inline(always)]
fn decode_and_check_vote(
    buf: &[u8; VOTE_PAYLOAD_LEN],
    expected_kind: TurboVoteKind,
    expected_voter: u32,
    expected_height: u64,
    expected_view: u64,
    expected_tag: &[u8; 32],
) -> bool {
    if buf[0] != expected_kind as u8 {
        return false;
    }
    let voter = u32::from_le_bytes(buf[4..8].try_into().unwrap());
    let height = u64::from_le_bytes(buf[8..16].try_into().unwrap());
    let view = u64::from_le_bytes(buf[16..24].try_into().unwrap());
    let mut tag = [0u8; 32];
    tag.copy_from_slice(&buf[24..56]);
    voter == expected_voter
        && height == expected_height
        && view == expected_view
        && ct_eq_32(&tag, expected_tag)
}

// ============================================================================
// 6. Cache-Line Aligned Lock-Free Persistent 4-Validator BFT Pool (`TurboExpressCluster`)
// ============================================================================

/// Quorum certificate emitted when a batch achieves 2-phase BFT finality (`>= 3` of 4).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TurboBlockCert {
    pub height: u64,
    pub view: u64,
    pub leader_id: u32,
    pub prev_tag: [u8; 32],
    pub block_tag: [u8; 32],
    pub tx_count: usize,
    pub commit_voters: [bool; TURBO_NUM_VALIDATORS],
    pub commit_quorum: usize,
}

/// Consistent read-only snapshot of an individual validator's isolated [`TurboLedger`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TurboValidatorSnapshot {
    pub validator_id: u32,
    pub height: u64,
    pub tip_tag: [u8; 32],
    pub balances: Vec<u64>,
    pub last_pages: Vec<u64>,
}

/// Cache-line-aligned (`64 B`) atomic `u64` preventing false sharing between validator threads.
#[repr(align(64))]
struct AlignedAtomicU64(AtomicU64);

impl AlignedAtomicU64 {
    const fn new(val: u64) -> Self {
        Self(AtomicU64::new(val))
    }
}

/// Cache-line-aligned (`64 B`) atomic `u32`.
#[repr(align(64))]
struct AlignedAtomicU32(AtomicU32);

impl AlignedAtomicU32 {
    const fn new(val: u32) -> Self {
        Self(AtomicU32::new(val))
    }
}

/// Cache-line-aligned (`64 B`) single-writer / synchronized-reader cell.
#[repr(align(64))]
struct SyncSlot<T>(UnsafeCell<T>);

impl<T> SyncSlot<T> {
    const fn new(val: T) -> Self {
        Self(UnsafeCell::new(val))
    }
}

// SAFETY: Every `SyncSlot<T>` instance inside `ClusterShared` obeys a strict single-writer,
// disjoint-phase Acquire/Release happens-before contract enforced by `AlignedAtomicU64`
// generation counters:
// - `cmd`: written only by coordinator while all 4 `worker_done == gen - 1`; read by workers
//   only between `cmd_gen.load(Acquire) == gen` and `worker_done[me].store(gen, Release)`.
// - `leader_tag`: written only by `leader_id` before `leader_tag_gen.store(gen, Release)`;
//   read by followers only after `leader_tag_gen.load(Acquire) == gen`.
// - `prepare_mailboxes[sender]` / `commit_mailboxes[sender]`: row `sender` written only by
//   validator `sender` before `prepare_ready[sender]` / `commit_ready[sender]` Release store;
//   read by peers only after matching Acquire load.
// - `worker_err[i]` / `worker_voters[i]` / `worker_snapshot[i]`: written only by validator `i`
//   before `worker_done[i].store(gen, Release)`; read by coordinator only after all 4
//   `worker_done` Acquire loads equal `gen`.
unsafe impl<T: Send> Sync for SyncSlot<T> {}

/// Low-latency adaptive spin-yield-sleep wait for a generation counter reaching `target`.
/// Returns `false` immediately if the cluster `poisoned` sentinel is set (worker panic),
/// preventing deadlocks across coordinator and sibling worker threads.
#[inline(always)]
fn wait_gen_eq(atom: &AtomicU64, target: u64, poisoned: &AtomicBool) -> bool {
    // Fast spin path: covers intra-round peer barriers and back-to-back blocks in < 500 ns.
    for _ in 0..8192u32 {
        if atom.load(Ordering::Acquire) == target {
            return true;
        }
        if poisoned.load(Ordering::Acquire) {
            return false;
        }
        std::hint::spin_loop();
    }
    // Medium yield path: polite to OS scheduler under contention.
    for _ in 0..64u32 {
        if atom.load(Ordering::Acquire) == target {
            return true;
        }
        if poisoned.load(Ordering::Acquire) {
            return false;
        }
        thread::yield_now();
    }
    // Idle sleep path: prevents idle clusters from burning CPU between bursts.
    while atom.load(Ordering::Acquire) != target {
        if poisoned.load(Ordering::Acquire) {
            return false;
        }
        thread::sleep(Duration::from_micros(25));
    }
    true
}

/// Panic sentinel guard: if a persistent validator thread unwinds before clean `Shutdown`,
/// marks `ClusterShared::poisoned = true` so no peer or coordinator can deadlock or race on `Drop`.
struct WorkerPanicGuard {
    shared: Arc<ClusterShared>,
    armed: bool,
}

impl WorkerPanicGuard {
    fn new(shared: Arc<ClusterShared>) -> Self {
        Self {
            shared,
            armed: true,
        }
    }

    fn disarm(&mut self) {
        self.armed = false;
    }
}

impl Drop for WorkerPanicGuard {
    fn drop(&mut self) {
        if self.armed {
            self.shared.poisoned.store(true, Ordering::SeqCst);
        }
    }
}

struct RoundJob {
    height: u64,
    view: u64,
    leader_id: usize,
    prev_tag: [u8; 32],
    batch: Arc<[TurboTx]>,
    /// Optional Byzantine forged block commitment tag for adversarial testing.
    forced_block_tag: Option<[u8; 32]>,
}

/// Per-validator key replenishment payload for dynamic view changes & vote deck refills (H-07/C-26).
struct ValidatorKeyDelivery {
    round_key: Option<(u64, u64)>,
    out_seal: Option<[Option<TurboCwKey>; TURBO_NUM_VALIDATORS]>,
    in_seal: Option<TurboCwKey>,
    extra_outbound: [Vec<Option<TurboLinkSlot>>; TURBO_NUM_VALIDATORS],
    extra_inbound: [Vec<Option<TurboLinkSlot>>; TURBO_NUM_VALIDATORS],
}

enum ClusterCommand {
    Idle,
    Round(RoundJob),
    ProvisionKeys([Mutex<Option<ValidatorKeyDelivery>>; TURBO_NUM_VALIDATORS]),
    Snapshot,
    Shutdown,
}

/// Cache-line-aligned shared coordination arena for the 4 persistent validator threads.
#[repr(align(64))]
struct ClusterShared {
    /// Monotonic command generation bumped by the coordinator (`Release`).
    cmd_gen: AlignedAtomicU64,
    /// Current command payload (disjoint write/read via `cmd_gen` & `worker_done`).
    cmd: SyncSlot<ClusterCommand>,

    /// Published deterministic public 256-bit block commitment tag for the current generation (H-23).
    leader_tag: SyncSlot<[u8; 32]>,
    /// Published per-follower directed CW seals `[peer]` computed by the designated leader (C-26).
    leader_peer_seals: SyncSlot<[[u8; 16]; TURBO_NUM_VALIDATORS]>,
    /// `1` if leader successfully published `leader_tag`, `0` if leader errored before sealing.
    leader_tag_ok: AlignedAtomicU32,
    /// Generation at which `leader_tag` & `leader_peer_seals` were published (`Release`).
    leader_tag_gen: AlignedAtomicU64,

    /// Per-validator Prepare vote outbound rows (`[sender][receiver]`).
    prepare_mailboxes: [SyncSlot<[Option<TurboVoteFrame>; TURBO_NUM_VALIDATORS]>; TURBO_NUM_VALIDATORS],
    /// Per-validator Phase 1 completion barrier generation (`Release`).
    prepare_ready: [AlignedAtomicU64; TURBO_NUM_VALIDATORS],

    /// Per-validator Commit vote outbound rows (`[sender][receiver]`).
    commit_mailboxes: [SyncSlot<[Option<TurboVoteFrame>; TURBO_NUM_VALIDATORS]>; TURBO_NUM_VALIDATORS],
    /// Per-validator Phase 2 completion barrier generation (`Release`).
    commit_ready: [AlignedAtomicU64; TURBO_NUM_VALIDATORS],

    /// Per-validator final outcome slots read by coordinator after `worker_done == gen`.
    worker_err: [SyncSlot<Option<TurboExpressError>>; TURBO_NUM_VALIDATORS],
    worker_voters: [SyncSlot<[bool; TURBO_NUM_VALIDATORS]>; TURBO_NUM_VALIDATORS],
    worker_snapshot: [SyncSlot<Option<TurboValidatorSnapshot>>; TURBO_NUM_VALIDATORS],

    /// Per-validator end-of-command completion generation (`Release`).
    worker_done: [AlignedAtomicU64; TURBO_NUM_VALIDATORS],
    /// Worker panic sentinel checked by `wait_gen_eq` and `Drop` to prevent deadlocks or UB.
    poisoned: AtomicBool,
}

impl ClusterShared {
    fn new() -> Self {
        Self {
            cmd_gen: AlignedAtomicU64::new(0),
            cmd: SyncSlot::new(ClusterCommand::Idle),
            leader_tag: SyncSlot::new([0u8; 32]),
            leader_peer_seals: SyncSlot::new([[0u8; 16]; TURBO_NUM_VALIDATORS]),
            leader_tag_ok: AlignedAtomicU32::new(0),
            leader_tag_gen: AlignedAtomicU64::new(0),
            prepare_mailboxes: std::array::from_fn(|_| SyncSlot::new([None; TURBO_NUM_VALIDATORS])),
            prepare_ready: std::array::from_fn(|_| AlignedAtomicU64::new(0)),
            commit_mailboxes: std::array::from_fn(|_| SyncSlot::new([None; TURBO_NUM_VALIDATORS])),
            commit_ready: std::array::from_fn(|_| AlignedAtomicU64::new(0)),
            worker_err: std::array::from_fn(|_| SyncSlot::new(None)),
            worker_voters: std::array::from_fn(|_| SyncSlot::new([false; TURBO_NUM_VALIDATORS])),
            worker_snapshot: std::array::from_fn(|_| SyncSlot::new(None)),
            worker_done: std::array::from_fn(|_| AlignedAtomicU64::new(0)),
            poisoned: AtomicBool::new(false),
        }
    }
}

/// Private state owned exclusively by one persistent OS validator thread.
struct PersistentValidator {
    id: u32,
    ledger: TurboLedger,
    /// Directed outbound single-use CW sealing keys `(height, view) -> [peer_key; 4]`.
    /// ONLY the designated leader for `(height, view)` holds outbound keys (C-26).
    out_seal_keys: HashMap<(u64, u64), [Option<TurboCwKey>; TURBO_NUM_VALIDATORS]>,
    /// Directed inbound single-use CW verification key `(height, view) -> key_from_leader`.
    /// Each follower holds ONLY its private `(leader -> self)` key (C-26).
    in_seal_keys: HashMap<(u64, u64), TurboCwKey>,
    outbound: [Option<TurboLinkDeck>; TURBO_NUM_VALIDATORS],
    inbound: [Option<TurboLinkDeck>; TURBO_NUM_VALIDATORS],
}

impl PersistentValidator {
    /// Main event loop for persistent validator thread `self.id`.
    fn run_loop(mut self, shared: Arc<ClusterShared>) {
        let mut panic_guard = WorkerPanicGuard::new(Arc::clone(&shared));
        let me = self.id as usize;
        let mut next_gen = 1u64;

        loop {
            if !wait_gen_eq(&shared.cmd_gen.0, next_gen, &shared.poisoned) {
                panic_guard.disarm();
                return;
            }

            // SAFETY: Coordinator wrote `shared.cmd` before `cmd_gen.store(next_gen, Release)`
            // and will not mutate `shared.cmd` until all 4 `worker_done` reach `next_gen`.
            let cmd = unsafe { &*shared.cmd.0.get() };
            match cmd {
                ClusterCommand::Idle => {}
                ClusterCommand::Shutdown => {
                    shared.worker_done[me].0.store(next_gen, Ordering::Release);
                    panic_guard.disarm();
                    return;
                }
                ClusterCommand::ProvisionKeys(deliveries) => {
                    if let Some(delivery) = deliveries[me]
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .take()
                    {
                        if let Some((h, v)) = delivery.round_key {
                            if let Some(out_k) = delivery.out_seal {
                                self.out_seal_keys.insert((h, v), out_k);
                            }
                            if let Some(in_k) = delivery.in_seal {
                                self.in_seal_keys.insert((h, v), in_k);
                            }
                        }
                        for (peer, extra) in delivery.extra_outbound.into_iter().enumerate() {
                            if !extra.is_empty()
                                && let Some(deck) = self.outbound[peer].as_mut()
                            {
                                deck.append_slots(extra);
                            }
                        }
                        for (peer, extra) in delivery.extra_inbound.into_iter().enumerate() {
                            if !extra.is_empty()
                                && let Some(deck) = self.inbound[peer].as_mut()
                            {
                                deck.append_slots(extra);
                            }
                        }
                    }
                }
                ClusterCommand::Snapshot => {
                    let snap = TurboValidatorSnapshot {
                        validator_id: self.id,
                        height: self.ledger.height,
                        tip_tag: self.ledger.tip_tag,
                        balances: self.ledger.balances.clone(),
                        last_pages: self.ledger.last_pages.clone(),
                    };
                    // SAFETY: Only validator `me` writes `worker_snapshot[me]` prior to `worker_done[me]`.
                    unsafe {
                        *shared.worker_snapshot[me].0.get() = Some(snap);
                    }
                }
                ClusterCommand::Round(job) => {
                    self.execute_bft_round(next_gen, job, &shared);
                }
            }

            shared.worker_done[me].0.store(next_gen, Ordering::Release);
            next_gen += 1;
        }
    }

    /// Execute a complete 2-phase BFT round (`PrePrepare -> Prepare -> Commit -> Finalize`)
    /// peer-to-peer with the other 3 persistent validator threads.
    fn execute_bft_round(&mut self, gen_id: u64, job: &RoundJob, shared: &ClusterShared) {
        let me = self.id as usize;
        let is_leader = me == job.leader_id;
        let height = job.height;
        let view = job.view;
        let prev_tag = job.prev_tag;
        let batch: &[TurboTx] = &job.batch;

        let mut local_err: Option<TurboExpressError> = None;
        let mut staged = false;
        let mut proposed_tag = [0u8; 32];
        let mut prepare_out = [None; TURBO_NUM_VALIDATORS];

        // --------------------------------------------------------------------
        // Phase 1: PrePrepare Directed Seals + Speculative Flat Ledger Staging + Prepare Votes
        // --------------------------------------------------------------------
        if is_leader {
            let out_keys_opt = self.out_seal_keys.remove(&(height, view));

            match out_keys_opt {
                Some(out_keys) => {
                    let public_tag = compute_turbo_public_block_tag(
                        &prev_tag,
                        height,
                        view,
                        job.leader_id as u32,
                        batch,
                    );
                    let mut peer_seals = [[0u8; 16]; TURBO_NUM_VALIDATORS];
                    if let Some(forged) = job.forced_block_tag {
                        proposed_tag = forged;
                        let mut forged_seal = [0u8; 16];
                        forged_seal.copy_from_slice(&forged[..16]);
                        peer_seals = [forged_seal; TURBO_NUM_VALIDATORS];
                    } else {
                        proposed_tag = public_tag;
                        for (peer, key_opt) in out_keys.into_iter().enumerate() {
                            if peer == me {
                                continue;
                            }
                            if let Some(key) = key_opt {
                                peer_seals[peer] = seal_tx_batch_4way(
                                    key,
                                    &prev_tag,
                                    height,
                                    view,
                                    job.leader_id as u32,
                                    batch,
                                );
                            }
                        }
                    }
                    // SAFETY: Only `job.leader_id` writes `leader_tag` and `leader_peer_seals`
                    // before releasing `leader_tag_gen`.
                    unsafe {
                        *shared.leader_tag.0.get() = proposed_tag;
                        *shared.leader_peer_seals.0.get() = peer_seals;
                    }
                    shared.leader_tag_ok.0.store(1, Ordering::Relaxed);
                    shared.leader_tag_gen.0.store(gen_id, Ordering::Release);

                    // Speculatively validate per-sender auth and stage batch onto isolated TurboLedger.
                    match self.ledger.stage_batch(height, &prev_tag, batch) {
                        Ok(()) => staged = true,
                        Err(err) => local_err = Some(err),
                    }
                }
                None => {
                    shared.leader_tag_ok.0.store(0, Ordering::Relaxed);
                    shared.leader_tag_gen.0.store(gen_id, Ordering::Release);
                    local_err = Some(TurboExpressError::MissingBlockSealKey { height });
                }
            }
        } else {
            // Follower overlaps its own private directed CW block seal computation AND speculative
            // ledger staging in parallel with the leader, then verifies BOTH its directed CW seal
            // AND the public `block_tag` BEFORE casting any Prepare vote (C-26)!
            let seal_key_opt = self.in_seal_keys.remove(&(height, view));

            match seal_key_opt {
                Some(seal_key) => {
                    let computed_seal = seal_tx_batch_4way(
                        seal_key,
                        &prev_tag,
                        height,
                        view,
                        job.leader_id as u32,
                        batch,
                    );
                    let expected_public_tag = compute_turbo_public_block_tag(
                        &prev_tag,
                        height,
                        view,
                        job.leader_id as u32,
                        batch,
                    );

                    match self.ledger.stage_batch(height, &prev_tag, batch) {
                        Ok(()) => staged = true,
                        Err(err) => local_err = Some(err),
                    }

                    // Wait for leader's published PrePrepare block tag & directed peer seals.
                    if !wait_gen_eq(&shared.leader_tag_gen.0, gen_id, &shared.poisoned) {
                        if staged {
                            self.ledger.abort_staged();
                        }
                        return;
                    }
                    if shared.leader_tag_ok.0.load(Ordering::Relaxed) == 0 {
                        if staged {
                            self.ledger.abort_staged();
                            staged = false;
                        }
                        if local_err.is_none() {
                            local_err = Some(TurboExpressError::MissingBlockSealKey { height });
                        }
                    } else {
                        // SAFETY: Leader finished writing `leader_tag` & `leader_peer_seals` before Release.
                        proposed_tag = unsafe { *shared.leader_tag.0.get() };
                        let my_peer_seal = unsafe { (*shared.leader_peer_seals.0.get())[me] };
                        if !ct_eq_16(&computed_seal, &my_peer_seal)
                            || !ct_eq_32(&expected_public_tag, &proposed_tag)
                        {
                            if staged {
                                self.ledger.abort_staged();
                                staged = false;
                            }
                            local_err = Some(TurboExpressError::InvalidBlockSeal { height });
                        }
                    }
                }
                None => {
                    if !wait_gen_eq(&shared.leader_tag_gen.0, gen_id, &shared.poisoned) {
                        return;
                    }
                    local_err = Some(TurboExpressError::MissingBlockSealKey { height });
                }
            }
        }

        // If Phase 1 validation & seal succeeded, seal 3 outbound OTP+CW Prepare vote frames.
        if local_err.is_none() && staged {
            let payload = encode_vote(TurboVoteKind::Prepare, self.id, height, view, &proposed_tag);
            for peer in 0..TURBO_NUM_VALIDATORS {
                if peer == me {
                    continue;
                }
                match self.outbound[peer].as_mut() {
                    Some(deck) => match deck.seal_vote(self.id, peer as u32, &payload) {
                        Ok(frame) => prepare_out[peer] = Some(frame),
                        Err(err) => {
                            self.ledger.abort_staged();
                            staged = false;
                            local_err = Some(err);
                            prepare_out = [None; TURBO_NUM_VALIDATORS];
                            break;
                        }
                    },
                    None => {
                        self.ledger.abort_staged();
                        staged = false;
                        local_err = Some(TurboExpressError::OtpDeckExhausted);
                        prepare_out = [None; TURBO_NUM_VALIDATORS];
                        break;
                    }
                }
            }
        }

        // Publish our Prepare vote row and signal Phase 1 barrier.
        // SAFETY: Only validator `me` writes `prepare_mailboxes[me]` before `prepare_ready[me]` Release.
        unsafe {
            *shared.prepare_mailboxes[me].0.get() = prepare_out;
        }
        shared.prepare_ready[me].0.store(gen_id, Ordering::Release);

        // --------------------------------------------------------------------
        // Phase 2: Authenticate Inbound Prepare Votes -> Quorum (>= 3) -> Commit Votes
        // --------------------------------------------------------------------
        for sender in 0..TURBO_NUM_VALIDATORS {
            if sender != me && !wait_gen_eq(&shared.prepare_ready[sender].0, gen_id, &shared.poisoned) {
                if staged {
                    self.ledger.abort_staged();
                }
                return;
            }
        }

        let mut commit_out = [None; TURBO_NUM_VALIDATORS];
        let mut opened_prepare = false;

        if local_err.is_none() && staged {
            opened_prepare = true;
            let mut prepare_votes = 1usize; // self vote
            for sender in 0..TURBO_NUM_VALIDATORS {
                if sender == me {
                    continue;
                }
                // SAFETY: `sender` released `prepare_ready[sender] == gen_id` after writing its row.
                let frame_opt = unsafe { (*shared.prepare_mailboxes[sender].0.get())[me] };
                if let Some(frame) = frame_opt {
                    // Tolerate up to f = 1 Byzantine bad vote frame; count only valid peer votes.
                    if let Some(deck) = self.inbound[sender].as_mut()
                        && let Ok(pt) = deck.open_vote(&frame, sender as u32, self.id)
                        && decode_and_check_vote(
                            &pt,
                            TurboVoteKind::Prepare,
                            sender as u32,
                            height,
                            view,
                            &proposed_tag,
                        )
                    {
                        prepare_votes += 1;
                    }
                }
            }

            if prepare_votes < TURBO_QUORUM {
                self.ledger.abort_staged();
                staged = false;
                local_err = Some(TurboExpressError::QuorumNotReached {
                    phase: "Prepare",
                    votes: prepare_votes,
                    quorum: TURBO_QUORUM,
                });
            } else {
                // Prepare quorum reached! Seal 3 outbound OTP+CW Commit vote frames.
                let payload =
                    encode_vote(TurboVoteKind::Commit, self.id, height, view, &proposed_tag);
                for peer in 0..TURBO_NUM_VALIDATORS {
                    if peer == me {
                        continue;
                    }
                    match self.outbound[peer].as_mut() {
                        Some(deck) => match deck.seal_vote(self.id, peer as u32, &payload) {
                            Ok(frame) => commit_out[peer] = Some(frame),
                            Err(err) => {
                                self.ledger.abort_staged();
                                staged = false;
                                local_err = Some(err);
                                commit_out = [None; TURBO_NUM_VALIDATORS];
                                break;
                            }
                        },
                        None => {
                            self.ledger.abort_staged();
                            staged = false;
                            local_err = Some(TurboExpressError::OtpDeckExhausted);
                            commit_out = [None; TURBO_NUM_VALIDATORS];
                            break;
                        }
                    }
                }
            }
        }

        // Publish our Commit vote row and signal Phase 2 barrier.
        // SAFETY: Only validator `me` writes `commit_mailboxes[me]` before `commit_ready[me]` Release.
        unsafe {
            *shared.commit_mailboxes[me].0.get() = commit_out;
        }
        shared.commit_ready[me].0.store(gen_id, Ordering::Release);

        // --------------------------------------------------------------------
        // Phase 3: Authenticate Inbound Commit Votes -> Quorum (>= 3) -> O(1) Commit / Rollback
        // --------------------------------------------------------------------
        for sender in 0..TURBO_NUM_VALIDATORS {
            if sender != me && !wait_gen_eq(&shared.commit_ready[sender].0, gen_id, &shared.poisoned) {
                if staged {
                    self.ledger.abort_staged();
                }
                return;
            }
        }

        let mut voters = [false; TURBO_NUM_VALIDATORS];
        if local_err.is_none() && staged {
            voters[me] = true;
            let mut commit_votes = 1usize;

            for sender in 0..TURBO_NUM_VALIDATORS {
                if sender == me {
                    continue;
                }
                // SAFETY: `sender` released `commit_ready[sender] == gen_id` after writing its row.
                let frame_opt = unsafe { (*shared.commit_mailboxes[sender].0.get())[me] };
                if let Some(frame) = frame_opt {
                    // Tolerate up to f = 1 Byzantine bad Commit frame; commit if >= 3 honest votes.
                    if let Some(deck) = self.inbound[sender].as_mut()
                        && let Ok(pt) = deck.open_vote(&frame, sender as u32, self.id)
                        && decode_and_check_vote(
                            &pt,
                            TurboVoteKind::Commit,
                            sender as u32,
                            height,
                            view,
                            &proposed_tag,
                        )
                    {
                        voters[sender] = true;
                        commit_votes += 1;
                    }
                }
            }

            if commit_votes >= TURBO_QUORUM {
                if let Err(commit_err) = self.ledger.commit_staged(height, proposed_tag) {
                    self.ledger.abort_staged();
                    voters = [false; TURBO_NUM_VALIDATORS];
                    local_err = Some(commit_err);
                } else {
                    // M-14: Prune unused view seal keys for finalized `height` in O(views).
                    let max_v = view.max(INITIAL_VIEWS_PER_HEIGHT as u64 - 1);
                    for v in 0..=max_v {
                        self.out_seal_keys.remove(&(height, v));
                        self.in_seal_keys.remove(&(height, v));
                    }
                }
            } else {
                self.ledger.abort_staged();
                voters = [false; TURBO_NUM_VALIDATORS];
                local_err = Some(TurboExpressError::QuorumNotReached {
                    phase: "Commit",
                    votes: commit_votes,
                    quorum: TURBO_QUORUM,
                });
            }
        } else if matches!(
            local_err,
            Some(TurboExpressError::InvalidTx {
                reason: "invalid per-sender authorization",
                ..
            }) | Some(TurboExpressError::InvalidBlockSeal { .. })
                | Some(TurboExpressError::MissingBlockSealKey { .. })
                | Some(TurboExpressError::QuorumNotReached {
                    phase: "Prepare",
                    ..
                })
        ) && !staged
        {
            // H-20 / HIGH-18: Generalized 4th-validator quorum catch-up!
            // Covers split-verifier per-sender auth failures, Byzantine directed block-seal faults
            // (`InvalidBlockSeal`), missing per-view seal keys (`MissingBlockSealKey`), and
            // Prepare-phase drops (`QuorumNotReached { phase: "Prepare" }`).
            // Independently compute `expected_public_tag` from `(prev_tag, height, view, leader_id,
            // batch)` and verify `>= TURBO_QUORUM` (all 3 other peers = `2f + 1`) sent
            // authenticated Commit votes certifying `(height, view, expected_public_tag)`.
            // Opening each peer's Commit vote (or draining its unconsumed Prepare vote if no Commit
            // vote was sent) also drains and volatile-zeroizes skipped inbound `TurboLinkDeck`
            // OTP/CW slots so no inbound vote-deck keys ever leak.
            let expected_public_tag = compute_turbo_public_block_tag(
                &prev_tag,
                height,
                view,
                job.leader_id as u32,
                batch,
            );
            let mut peer_commit_votes = 0usize;
            for sender in 0..TURBO_NUM_VALIDATORS {
                if sender == me {
                    continue;
                }
                // SAFETY: `sender` released `commit_ready[sender] == gen_id` after writing its row.
                let commit_frame_opt = unsafe { (*shared.commit_mailboxes[sender].0.get())[me] };
                if let Some(frame) = commit_frame_opt {
                    if let Some(deck) = self.inbound[sender].as_mut()
                        && let Ok(pt) = deck.open_vote(&frame, sender as u32, self.id)
                        && decode_and_check_vote(
                            &pt,
                            TurboVoteKind::Commit,
                            sender as u32,
                            height,
                            view,
                            &expected_public_tag,
                        )
                    {
                        voters[sender] = true;
                        peer_commit_votes += 1;
                    }
                } else if !opened_prepare {
                    // Drain any unconsumed Prepare frame from this sender so its inbound OTP/CW
                    // slot is immediately zeroized rather than leaked across failed rounds.
                    let prep_frame_opt = unsafe { (*shared.prepare_mailboxes[sender].0.get())[me] };
                    if let Some(pframe) = prep_frame_opt
                        && let Some(deck) = self.inbound[sender].as_mut()
                    {
                        let _ = deck.open_vote(&pframe, sender as u32, self.id);
                    }
                }
            }
            if peer_commit_votes >= TURBO_QUORUM {
                let proof = QuorumOverrideProof {
                    height,
                    peer_commit_votes,
                };
                match self
                    .ledger
                    .stage_batch_quorum_override(proof, height, &prev_tag, batch)
                {
                    Ok(()) => {
                        if let Err(commit_err) =
                            self.ledger.commit_staged(height, expected_public_tag)
                        {
                            self.ledger.abort_staged();
                            voters = [false; TURBO_NUM_VALIDATORS];
                            local_err = Some(commit_err);
                        } else {
                            // M-14: Prune unused view seal keys for finalized `height`.
                            let max_v = view.max(INITIAL_VIEWS_PER_HEIGHT as u64 - 1);
                            for v in 0..=max_v {
                                self.out_seal_keys.remove(&(height, v));
                                self.in_seal_keys.remove(&(height, v));
                            }
                            local_err = None;
                        }
                    }
                    Err(override_err) => {
                        voters = [false; TURBO_NUM_VALIDATORS];
                        local_err = Some(override_err);
                    }
                }
            } else {
                voters = [false; TURBO_NUM_VALIDATORS];
            }
        }

        // Write final outcome for coordinator.
        // SAFETY: Only validator `me` writes `worker_err[me]` & `worker_voters[me]` before `worker_done[me]`.
        unsafe {
            *shared.worker_err[me].0.get() = local_err;
            *shared.worker_voters[me].0.get() = voters;
        }
    }
}

/// Persistent 4-validator (`N = 4, f = 1, quorum = 3`) 2-phase BFT Express cluster.
///
/// Spawns 4 long-lived OS validator threads ONCE at construction and coordinates rounds via
/// cache-line-aligned lock-free `AtomicU64` barriers with zero-copy `Arc<[TurboTx]>` batch
/// sharing and clean `Drop` shutdown.
pub struct TurboExpressCluster {
    shared: Arc<ClusterShared>,
    handles: Vec<JoinHandle<()>>,
    next_gen: u64,
    height: u64,
    tip_tag: [u8; 32],
    current_view: u64,
    provisioned_blocks: usize,
    /// Per-validator independent sender verifier keys kept in client-signing keyring so
    /// tests/benchmarks can sign transactions for each account without validators sharing keys.
    client_sender_keyring: Vec<[[u8; 32]; TURBO_NUM_VALIDATORS]>,
    /// Set of `(height, view)` tuples for which directed seal keys have been provisioned.
    provisioned_round_keys: HashSet<(u64, u64)>,
    /// Conservative remaining pairwise vote slots per link before dynamic refill (H-07).
    vote_slots_remaining: usize,
}

impl TurboExpressCluster {
    /// Provision an in-process persistent 4-validator `TurboExpressCluster` with
    /// `initial_balances`, independent per-validator sender auth keys, and directed
    /// `(leader -> follower)` CW block seals (C-26 / H-07).
    pub fn new(initial_balances: Vec<u64>, max_blocks: usize) -> Self {
        let num_accounts = initial_balances.len();
        let total_rounds = max_blocks
            .saturating_mul(INITIAL_VIEWS_PER_HEIGHT)
            .max(INITIAL_VIEWS_PER_HEIGHT);

        // 2 vote frames (Prepare + Commit) per directed peer link per round.
        let slots_per_link = total_rounds.saturating_mul(2).max(16);
        let mut out_decks: Vec<[Option<TurboLinkDeck>; TURBO_NUM_VALIDATORS]> =
            (0..TURBO_NUM_VALIDATORS)
                .map(|_| [None, None, None, None])
                .collect();
        let mut in_decks: Vec<[Option<TurboLinkDeck>; TURBO_NUM_VALIDATORS]> =
            (0..TURBO_NUM_VALIDATORS)
                .map(|_| [None, None, None, None])
                .collect();

        for from in 0..TURBO_NUM_VALIDATORS {
            for to in 0..TURBO_NUM_VALIDATORS {
                if from == to {
                    continue;
                }
                let (out_d, in_d) = TurboLinkDeck::create_pair(slots_per_link);
                out_decks[from][to] = Some(out_d);
                in_decks[to][from] = Some(in_d);
            }
        }

        // C-26: Provision strictly directed per-(leader, follower) CW sealing keys (NO shared
        // group `master_seals`!).
        let mut per_val_out_seals: [HashMap<(u64, u64), [Option<TurboCwKey>; TURBO_NUM_VALIDATORS]>;
            TURBO_NUM_VALIDATORS] = std::array::from_fn(|_| HashMap::with_capacity(total_rounds / 2));
        let mut per_val_in_seals: [HashMap<(u64, u64), TurboCwKey>; TURBO_NUM_VALIDATORS] =
            std::array::from_fn(|_| HashMap::with_capacity(total_rounds));
        let mut provisioned_round_keys = HashSet::with_capacity(total_rounds);

        for h in 1..=(max_blocks.max(1) as u64) {
            for v in 0..(INITIAL_VIEWS_PER_HEIGHT as u64) {
                let leader_id =
                    (((h as u128) + (v as u128)) % (TURBO_NUM_VALIDATORS as u128)) as usize;
                let mut leader_out: [Option<TurboCwKey>; TURBO_NUM_VALIDATORS] =
                    [None, None, None, None];
                for peer in 0..TURBO_NUM_VALIDATORS {
                    if peer == leader_id {
                        continue;
                    }
                    let (l_key, f_key) = TurboCwKey::generate_directed_pair();
                    leader_out[peer] = Some(l_key);
                    per_val_in_seals[peer].insert((h, v), f_key);
                }
                per_val_out_seals[leader_id].insert((h, v), leader_out);
                provisioned_round_keys.insert((h, v));
            }
        }

        // C-26: Provision strictly independent per-validator per-account sender verifier keys.
        let mut client_sender_keyring = vec![[[0u8; 32]; TURBO_NUM_VALIDATORS]; num_accounts];
        let mut per_val_sender_keys: [Vec<[u8; 32]>; TURBO_NUM_VALIDATORS] =
            std::array::from_fn(|_| vec![[0u8; 32]; num_accounts]);
        let key_bytes = num_accounts.saturating_mul(TURBO_NUM_VALIDATORS * 32);
        let mut raw_keys = vec![0u8; key_bytes];
        if !raw_keys.is_empty() {
            fill_os_random(&mut raw_keys);
            let mut off = 0usize;
            for acct in 0..num_accounts {
                for vid in 0..TURBO_NUM_VALIDATORS {
                    let mut k = [0u8; 32];
                    k.copy_from_slice(&raw_keys[off..off + 32]);
                    off += 32;
                    client_sender_keyring[acct][vid] = k;
                    per_val_sender_keys[vid][acct] = k;
                }
            }
            zeroize_slice(&mut raw_keys);
        }

        let shared = Arc::new(ClusterShared::new());
        let mut handles = Vec::with_capacity(TURBO_NUM_VALIDATORS);

        let mut out_iter = out_decks.into_iter();
        let mut in_iter = in_decks.into_iter();
        let mut out_seal_iter = per_val_out_seals.into_iter();
        let mut in_seal_iter = per_val_in_seals.into_iter();
        let mut sender_key_iter = per_val_sender_keys.into_iter();

        for id in 0..TURBO_NUM_VALIDATORS {
            let validator = PersistentValidator {
                id: id as u32,
                ledger: TurboLedger::new_for_validator(
                    id,
                    initial_balances.clone(),
                    sender_key_iter.next().unwrap(),
                ),
                out_seal_keys: out_seal_iter.next().unwrap(),
                in_seal_keys: in_seal_iter.next().unwrap(),
                outbound: out_iter.next().unwrap(),
                inbound: in_iter.next().unwrap(),
            };
            let shared_clone = Arc::clone(&shared);
            let handle = thread::Builder::new()
                .name(format!("vernam-turbo-val-{id}"))
                .spawn(move || validator.run_loop(shared_clone))
                .expect("failed to spawn persistent validator thread");
            handles.push(handle);
        }

        Self {
            shared,
            handles,
            next_gen: 1,
            height: 0,
            tip_tag: TURBO_GENESIS_TAG,
            current_view: 0,
            provisioned_blocks: max_blocks,
            client_sender_keyring,
            provisioned_round_keys,
            vote_slots_remaining: slots_per_link,
        }
    }

    /// Sign a `TurboTx` using the sender's 4 independent per-validator auth keys (C-26).
    #[inline]
    pub fn sign_tx(&self, tx: &mut TurboTx) -> Result<(), TurboExpressError> {
        let s = tx.sender_id as usize;
        let keys = self
            .client_sender_keyring
            .get(s)
            .ok_or(TurboExpressError::AccountOutOfRange {
                account_id: tx.sender_id,
                max_accounts: self.client_sender_keyring.len(),
            })?;
        tx.sign_with_verifier_keys(keys);
        Ok(())
    }

    /// Sign a slice of `TurboTx`s with their respective per-validator auth keys (C-26).
    pub fn sign_txs(&self, txs: &mut [TurboTx]) -> Result<(), TurboExpressError> {
        for tx in txs.iter_mut() {
            self.sign_tx(tx)?;
        }
        Ok(())
    }

    /// Dynamically provision directed `(leader -> follower)` block seal keys for `(height, view)`
    /// and replenish pairwise vote decks whenever needed so arbitrary view changes never brick
    /// the cluster (H-07).
    fn ensure_keys_for_round(&mut self, height: u64, view: u64) -> Result<(), TurboExpressError> {
        let need_round = !self.provisioned_round_keys.contains(&(height, view));
        let need_votes = self.vote_slots_remaining < 4;
        if !need_round && !need_votes {
            return Ok(());
        }

        let mut deliveries: [ValidatorKeyDelivery; TURBO_NUM_VALIDATORS] = std::array::from_fn(|_| {
            ValidatorKeyDelivery {
                round_key: None,
                out_seal: None,
                in_seal: None,
                extra_outbound: std::array::from_fn(|_| Vec::new()),
                extra_inbound: std::array::from_fn(|_| Vec::new()),
            }
        });

        if need_round {
            let leader_id =
                (((height as u128) + (view as u128)) % (TURBO_NUM_VALIDATORS as u128)) as usize;
            let mut leader_out: [Option<TurboCwKey>; TURBO_NUM_VALIDATORS] =
                [None, None, None, None];
            for peer in 0..TURBO_NUM_VALIDATORS {
                if peer == leader_id {
                    continue;
                }
                let (l_key, f_key) = TurboCwKey::generate_directed_pair();
                leader_out[peer] = Some(l_key);
                deliveries[peer].round_key = Some((height, view));
                deliveries[peer].in_seal = Some(f_key);
            }
            deliveries[leader_id].round_key = Some((height, view));
            deliveries[leader_id].out_seal = Some(leader_out);
            self.provisioned_round_keys.insert((height, view));
        }

        if need_votes {
            const REFILL: usize = 32;
            for from in 0..TURBO_NUM_VALIDATORS {
                for to in 0..TURBO_NUM_VALIDATORS {
                    if from == to {
                        continue;
                    }
                    let (out_slots, in_slots) = TurboLinkDeck::generate_slot_pairs(REFILL);
                    deliveries[from].extra_outbound[to] = out_slots;
                    deliveries[to].extra_inbound[from] = in_slots;
                }
            }
            self.vote_slots_remaining += REFILL;
        }

        let wrapped = deliveries.map(|d| Mutex::new(Some(d)));
        self.dispatch_and_wait(ClusterCommand::ProvisionKeys(wrapped))?;
        Ok(())
    }

    /// Current finalized chain height (identical across all 4 honest validators).
    #[inline]
    pub fn height(&self) -> u64 {
        self.height
    }

    /// Current finalized chain integrity tip tag (full 256-bit SHA3-256 digest, H-23).
    #[inline]
    pub fn tip_tag(&self) -> [u8; 32] {
        self.tip_tag
    }

    /// Current view counter for the next uncommitted height.
    #[inline]
    pub fn current_view(&self) -> u64 {
        self.current_view
    }

    /// Total number of blocks for which single-use sealing/vote keys were provisioned.
    #[inline]
    pub fn provisioned_blocks(&self) -> usize {
        self.provisioned_blocks
    }

    /// Dispatch a command to all 4 persistent validator threads and wait for all 4 to finish.
    /// Returns `Err(ClusterShutdown)` immediately if any worker thread has panicked/poisoned.
    #[inline]
    fn dispatch_and_wait(&mut self, cmd: ClusterCommand) -> Result<u64, TurboExpressError> {
        if self.shared.poisoned.load(Ordering::Acquire) {
            return Err(TurboExpressError::ClusterShutdown);
        }
        let gen_id = self.next_gen;
        self.next_gen += 1;

        // SAFETY: All 4 workers finished `gen_id - 1` before returning from the prior call,
        // so the coordinator has exclusive access to `shared.cmd`.
        unsafe {
            *self.shared.cmd.0.get() = cmd;
        }
        self.shared.cmd_gen.0.store(gen_id, Ordering::Release);

        for i in 0..TURBO_NUM_VALIDATORS {
            if !wait_gen_eq(&self.shared.worker_done[i].0, gen_id, &self.shared.poisoned) {
                return Err(TurboExpressError::ClusterShutdown);
            }
        }

        // Release any `Arc<[TurboTx]>` held inside `shared.cmd` immediately once quiescent.
        // SAFETY: All 4 workers have reached `worker_done == gen_id` and will not read `cmd`
        // until `cmd_gen` advances to `gen_id + 1`.
        unsafe {
            *self.shared.cmd.0.get() = ClusterCommand::Idle;
        }

        Ok(gen_id)
    }

    /// Execute a full 2-phase BFT round (`PrePrepare -> Prepare -> Commit`) across all 4
    /// persistent validator threads sharing `batch` zero-copy.
    pub fn commit_batch(
        &mut self,
        batch: Arc<[TurboTx]>,
    ) -> Result<TurboBlockCert, TurboExpressError> {
        self.commit_batch_internal(batch, None)
    }

    /// Convenience wrapper cloning `txs` once into an `Arc<[TurboTx]>` and committing across the
    /// persistent 4-validator BFT pool.
    pub fn commit_slice(&mut self, txs: &[TurboTx]) -> Result<TurboBlockCert, TurboExpressError> {
        self.commit_batch(Arc::from(txs))
    }

    /// Adversarial helper simulating a Byzantine leader proposing `forged_tag` as the
    /// Carter-Wegman block seal. Honest followers MUST detect the forgery, refuse to vote
    /// Prepare, and roll back/preserve exact pre-batch state across all 4 validators.
    pub fn commit_batch_with_forged_seal(
        &mut self,
        batch: Arc<[TurboTx]>,
        forged_tag: [u8; 32],
    ) -> Result<TurboBlockCert, TurboExpressError> {
        self.commit_batch_internal(batch, Some(forged_tag))
    }

    fn commit_batch_internal(
        &mut self,
        batch: Arc<[TurboTx]>,
        forced_block_tag: Option<[u8; 32]>,
    ) -> Result<TurboBlockCert, TurboExpressError> {
        if self.handles.is_empty() {
            return Err(TurboExpressError::ClusterShutdown);
        }

        let height = self
            .height
            .checked_add(1)
            .ok_or(TurboExpressError::ChainLinkMismatch {
                expected_height: u64::MAX,
                got_height: u64::MAX,
            })?;
        let view = self.current_view;
        // H-07: Dynamically replenish directed seal & vote keys for ANY `(height, view)` so
        // >= 4 failed batches / view changes NEVER permanently brick the cluster!
        self.ensure_keys_for_round(height, view)?;
        self.vote_slots_remaining = self.vote_slots_remaining.saturating_sub(2);
        self.provisioned_round_keys.remove(&(height, view));

        let leader_id =
            (((height as u128) + (view as u128)) % (TURBO_NUM_VALIDATORS as u128)) as usize;
        let prev_tag = self.tip_tag;
        let tx_count = batch.len();

        self.dispatch_and_wait(ClusterCommand::Round(RoundJob {
            height,
            view,
            leader_id,
            prev_tag,
            batch,
            forced_block_tag,
        }))?;

        // Collect per-validator outcomes (all 4 workers are now quiescent).
        let mut commit_voters = [false; TURBO_NUM_VALIDATORS];
        let mut first_root_err: Option<TurboExpressError> = None;
        let mut first_any_err: Option<TurboExpressError> = None;
        let mut committed_validators = 0usize;

        for vid in 0..TURBO_NUM_VALIDATORS {
            // SAFETY: All 4 workers released `worker_done == gen_id` before we reach here.
            let err_opt = unsafe { (*self.shared.worker_err[vid].0.get()).take() };
            let v_voters = unsafe { *self.shared.worker_voters[vid].0.get() };

            if let Some(err) = err_opt {
                if !matches!(err, TurboExpressError::QuorumNotReached { .. })
                    && first_root_err.is_none()
                {
                    first_root_err = Some(err.clone());
                }
                if first_any_err.is_none() {
                    first_any_err = Some(err);
                }
            } else {
                committed_validators += 1;
                for (dst, src) in commit_voters.iter_mut().zip(v_voters.iter()) {
                    *dst |= *src;
                }
            }
        }

        if committed_validators < TURBO_QUORUM {
            self.current_view = self.current_view.saturating_add(1);
            return Err(first_root_err.or(first_any_err).unwrap_or(
                TurboExpressError::QuorumNotReached {
                    phase: "Commit",
                    votes: committed_validators,
                    quorum: TURBO_QUORUM,
                },
            ));
        }

        // SAFETY: Leader published `leader_tag` during Phase 1 before `worker_done` Release.
        let block_tag = unsafe { *self.shared.leader_tag.0.get() };
        let commit_quorum = commit_voters.iter().filter(|&&b| b).count();

        self.height = height;
        self.tip_tag = block_tag;
        self.current_view = 0;
        // M-14: Prune provisioned round-key markers for finalized `height`.
        let max_v = view.max(INITIAL_VIEWS_PER_HEIGHT as u64 - 1);
        for v in 0..=max_v {
            self.provisioned_round_keys.remove(&(height, v));
        }

        Ok(TurboBlockCert {
            height,
            view,
            leader_id: leader_id as u32,
            prev_tag,
            block_tag,
            tx_count,
            commit_voters,
            commit_quorum,
        })
    }

    /// Capture consistent read-only snapshots of all 4 isolated validator ledgers.
    pub fn all_validator_snapshots(&mut self) -> [TurboValidatorSnapshot; TURBO_NUM_VALIDATORS] {
        self.dispatch_and_wait(ClusterCommand::Snapshot)
            .expect("cluster poisoned while taking snapshots");
        std::array::from_fn(|vid| {
            // SAFETY: All 4 workers wrote `worker_snapshot[vid]` before `worker_done[vid]` Release.
            unsafe {
                (*self.shared.worker_snapshot[vid].0.get())
                    .take()
                    .expect("validator snapshot missing")
            }
        })
    }

    /// Capture a consistent read-only snapshot of validator `validator_id`'s isolated ledger.
    pub fn validator_snapshot(&mut self, validator_id: usize) -> TurboValidatorSnapshot {
        assert!(
            validator_id < TURBO_NUM_VALIDATORS,
            "validator_id out of range"
        );
        let mut all = self.all_validator_snapshots();
        std::mem::replace(
            &mut all[validator_id],
            TurboValidatorSnapshot {
                validator_id: 0,
                height: 0,
                tip_tag: TURBO_GENESIS_TAG,
                balances: Vec::new(),
                last_pages: Vec::new(),
            },
        )
    }
}

impl Drop for TurboExpressCluster {
    fn drop(&mut self) {
        // L-12: Volatile-zeroize client sender auth keyring on drop.
        for per_acct in self.client_sender_keyring.iter_mut() {
            for k in per_acct.iter_mut() {
                zeroize_slice(k);
            }
        }
        if self.handles.is_empty() {
            return;
        }

        // Wait for quiescence on `self.next_gen - 1` before touching `UnsafeCell` `shared.cmd`.
        // If any worker panicked (`poisoned == true`), NEVER mutate `shared.cmd`; signal
        // `poisoned` so all remaining workers exit their `wait_gen_eq` loops safely!
        let prev_gen = self.next_gen - 1;
        let mut all_quiescent = !self.shared.poisoned.load(Ordering::Acquire);
        if all_quiescent {
            for i in 0..TURBO_NUM_VALIDATORS {
                if !wait_gen_eq(&self.shared.worker_done[i].0, prev_gen, &self.shared.poisoned) {
                    all_quiescent = false;
                    break;
                }
            }
        }

        if all_quiescent && !self.shared.poisoned.load(Ordering::Acquire) {
            let gen_id = self.next_gen;
            self.next_gen += 1;

            // SAFETY: All 4 workers are verified quiescent at `prev_gen`, waiting on `cmd_gen == gen_id`.
            unsafe {
                *self.shared.cmd.0.get() = ClusterCommand::Shutdown;
            }
            self.shared.cmd_gen.0.store(gen_id, Ordering::Release);
        } else {
            // Poisoned fallback: wake any waiting workers via `poisoned = true` without touching `cmd`.
            self.shared.poisoned.store(true, Ordering::SeqCst);
        }

        for handle in self.handles.drain(..) {
            let _ = handle.join();
        }
    }
}

// ============================================================================
// 7. Live Multi-Block Benchmark (`TurboExpressBench` & `run_turbo_express_bench`)
// ============================================================================

/// Real measured throughput metrics from [`run_turbo_express_bench`].
#[derive(Debug, Clone)]
pub struct TurboExpressBench {
    /// Finalized 4-validator 2-phase BFT execution throughput in tx/s (excl. batch prep/signing).
    pub express_tps: f64,
    /// Combined throughput including batch creation + split-verifier signing prep (B-02).
    pub combined_prep_exec_tps: f64,
    /// Wall-clock duration of batch creation + per-sender split-verifier signing prep in seconds.
    pub prep_secs: f64,
    /// Total transactions finalized across all 4 persistent BFT validators.
    pub total_txs: usize,
    /// Total BFT blocks finalized.
    pub blocks: usize,
    /// Wall-clock duration of the timed execution loop in seconds.
    pub elapsed_secs: f64,
    /// Average wall-clock finality latency per block in milliseconds.
    pub ms_per_block: f64,
}

impl fmt::Display for TurboExpressBench {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "TurboExpress 4-Val In-Process Shared-Memory BFT Microbench (zero TCP/disk; 88B signed txs + directed CW seals): {:.0} tx/s exec-only ({} txs across {} blocks in {:.4}s, {:.3} ms/block) | {:.0} tx/s prep+exec (prep {:.4}s)",
            self.express_tps,
            self.total_txs,
            self.blocks,
            self.elapsed_secs,
            self.ms_per_block,
            self.combined_prep_exec_tps,
            self.prep_secs
        )
    }
}

/// Run an in-process shared-memory microbenchmark (B-06: zero TCP sockets, zero disk persistence)
/// reporting BOTH execution-only and combined `prep + exec` throughput (B-02), finalizing
/// 50 blocks x 10,000 signed txs = 500,000 txs across 4 persistent validator threads
/// with per-sender split-verifier auth, directed CW block seals, full 256-bit block tags,
/// and 24 pairwise OTP+CW votes/block.
pub fn run_turbo_express_bench() -> TurboExpressBench {
    let num_accounts = 2_000usize;
    let blocks = 50usize;
    let txs_per_block = 10_000usize;
    let total_txs = blocks * txs_per_block;

    // B-04: Start `prep_start` BEFORE `TurboExpressCluster::new(...)` so `prep_secs` and
    // `combined_prep_exec_tps` honestly include cluster OTP/CW link-deck & seal-key provisioning
    // as well as batch construction and per-sender signing.
    let prep_start = Instant::now();
    let initial_balances = vec![10_000_000u64; num_accounts];
    let mut cluster = TurboExpressCluster::new(initial_balances, blocks + 4);

    // Pre-build 50 valid signed zero-copy Arc<[TurboTx]> batches with strictly monotonic page_ids (timed for B-02/B-04).
    let mut next_page = vec![1u64; num_accounts];
    let mut batches: Vec<Arc<[TurboTx]>> = Vec::with_capacity(blocks);
    for b in 0..blocks {
        let mut txs = Vec::with_capacity(txs_per_block);
        for i in 0..txs_per_block {
            let sender = ((b * txs_per_block + i) % num_accounts) as u32;
            let recipient = ((sender as usize + 1) % num_accounts) as u32;
            let page_id = next_page[sender as usize];
            next_page[sender as usize] += 1;
            let mut tx = TurboTx::new(sender, recipient, 1, page_id);
            cluster.sign_tx(&mut tx).expect("sign_tx must succeed");
            txs.push(tx);
        }
        batches.push(Arc::from(txs));
    }
    let prep_secs = prep_start.elapsed().as_secs_f64().max(1e-9);

    // Warm up the 4 persistent OS validator threads so they are scheduled on physical cores.
    let _ = cluster.all_validator_snapshots();

    let start = Instant::now();
    for batch in batches {
        let cert = cluster
            .commit_batch(batch)
            .expect("turbo express benchmark block must commit");
        debug_assert_eq!(cert.commit_quorum, TURBO_NUM_VALIDATORS);
    }
    let elapsed_secs = start.elapsed().as_secs_f64().max(1e-9);
    let express_tps = (total_txs as f64) / elapsed_secs;
    let combined_prep_exec_tps = (total_txs as f64) / (prep_secs + elapsed_secs);
    let ms_per_block = (elapsed_secs * 1_000.0) / (blocks as f64);

    assert_eq!(cluster.height(), blocks as u64);

    TurboExpressBench {
        express_tps,
        combined_prep_exec_tps,
        prep_secs,
        total_txs,
        blocks,
        elapsed_secs,
        ms_per_block,
    }
}

// ============================================================================
// 8. Comprehensive Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Textbook serial Horner Carter-Wegman reference implementation with trailing `* r` (C-01).
    fn reference_horner_seal(
        r: u128,
        s: u128,
        prev_tag: &[u8; 32],
        height: u64,
        view: u64,
        leader_id: u32,
        txs: &[TurboTx],
    ) -> [u8; 16] {
        let p0 = u64::from_le_bytes(prev_tag[0..8].try_into().unwrap()) as u128;
        let p1 = u64::from_le_bytes(prev_tag[8..16].try_into().unwrap()) as u128;
        let p2 = u64::from_le_bytes(prev_tag[16..24].try_into().unwrap()) as u128;
        let p3 = u64::from_le_bytes(prev_tag[24..32].try_into().unwrap()) as u128;
        let mut acc = add_mod(mul_mod(p0, r), p1);
        acc = add_mod(mul_mod(acc, r), p2);
        acc = add_mod(mul_mod(acc, r), p3);
        acc = add_mod(mul_mod(acc, r), height as u128);
        acc = add_mod(mul_mod(acc, r), view as u128);
        acc = add_mod(mul_mod(acc, r), leader_id as u128);
        acc = add_mod(mul_mod(acc, r), txs.len() as u128);
        for tx in txs {
            let (w0, w1) = tx.to_field_words();
            acc = add_mod(mul_mod(acc, r), w0);
            acc = add_mod(mul_mod(acc, r), w1);
            for aw in tx.auth_field_words() {
                acc = add_mod(mul_mod(acc, r), aw);
            }
        }
        add_mod(mul_mod(acc, r), s).to_le_bytes()
    }

    #[test]
    fn test_turbo_tx_layout_and_4way_seal_equivalence() {
        assert_eq!(std::mem::size_of::<TurboTx>(), TURBO_TX_SIZE);
        let mut sample = TurboTx::new(77, 888_888, 987_654_321_012_345, 42_424_242);
        sample.auth_tags[2] = [0x5A; 16];
        let raw = sample.to_bytes();
        assert_eq!(TurboTx::from_bytes(&raw), sample);

        // Verify branchless fma_mod_p matches add_mod(mul_mod(a, b), w) across extreme edge cases.
        let max_w = (1u128 << 120) - 1;
        let edge_cases = [
            (0u128, 0u128, 0u128),
            (PRIME_P, PRIME_P - 1, max_w),
            (PRIME_P - 1, PRIME_P - 1, max_w),
            (PRIME_P - 1, 1u128 << 64, 1u128 << 119),
            ((1u128 << 64) - 1, (1u128 << 126) + 12345, max_w),
        ];
        for (a, b, w) in edge_cases {
            let got = reduce(fma_mod_p(a, b & 0xFFFF_FFFF_FFFF_FFFF, b >> 64, w));
            let expected = add_mod(mul_mod(a, b), w);
            assert_eq!(got, expected);
        }

        // Verify 4-way & AVX-512IFMA 8-way CW block seals match textbook serial Horner bit-for-bit
        // across every remainder class (0..3 mod 4) and large batches.
        let prev_tag = [0xABu8; 32];
        for len in [0usize, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 63, 64, 65, 257] {
            let txs: Vec<TurboTx> = (0..len as u32)
                .map(|i| {
                    let mut tx = TurboTx::new(
                        i,
                        i.wrapping_mul(31).wrapping_add(7),
                        ((i as u64) << 40) ^ 0xDEAD_BEEF_CAFE_BABEu64,
                        (i as u64) + 1,
                    );
                    tx.auth_tags[0][0] = (i & 0xFF) as u8;
                    tx.auth_tags[3][15] = ((i >> 3) & 0xFF) as u8;
                    tx
                })
                .collect();
            let r = random_nonzero_field_elem();
            let s = random_field_elem();
            let key = TurboCwKey::from_raw(r, s).unwrap();
            let got = seal_tx_batch_4way(key, &prev_tag, 19, 2, 3, &txs);
            let expected = reference_horner_seal(r, s, &prev_tag, 19, 2, 3, &txs);
            assert_eq!(got, expected, "4-way CW seal mismatch for len={len}");
        }
    }

    #[test]
    fn test_bip152_compact_batch_relay_roundtrip() {
        let key = TurboShortIdKey::generate();
        let mut leader_mp = TurboMempool::with_capacity(key.duplicate_for_round(), 1024);
        let mut follower_mp = TurboMempool::with_capacity(key.duplicate_for_round(), 1024);

        let txs: Vec<TurboTx> = (0..1_000u32)
            .map(|i| TurboTx::new(i % 500, (i + 1) % 500, (i as u64) + 5, (i as u64) + 1))
            .collect();

        leader_mp.insert_batch(&txs).unwrap();
        follower_mp.insert_batch(&txs[..997]).unwrap();

        let (seal_key, verify_key) = TurboCwKey::generate_directed_pair();
        let (compact, cw_seal) =
            leader_mp.build_compact_batch(1, 0, 1, TURBO_GENESIS_TAG, &txs, seal_key);

        // Wire roundtrip & bandwidth reduction.
        let wire = compact.to_bytes();
        let decoded = TurboCompactBatch::from_bytes(&wire).unwrap();
        assert_eq!(decoded, compact);
        assert!(
            decoded.bandwidth_ratio() > 2.95,
            "expected > 2.95x compact bandwidth ratio, got {:.2}x",
            decoded.bandwidth_ratio()
        );

        // 3 mempool misses reported cleanly -> patched -> 256-bit block tag & 4-way CW seal match!
        let mut reconstructed = Vec::new();
        let missing = follower_mp
            .reconstruct_batch(&decoded, &mut reconstructed)
            .expect_err("expected 3 missing txs");
        assert_eq!(missing, vec![997, 998, 999]);

        follower_mp
            .patch_missing_txs(
                &mut reconstructed,
                &[(997, txs[997]), (998, txs[998]), (999, txs[999])],
            )
            .unwrap();
        assert_eq!(reconstructed, txs);

        let expected_public =
            compute_turbo_public_block_tag(&TURBO_GENESIS_TAG, 1, 0, 1, &reconstructed);
        assert!(ct_eq_32(&expected_public, &decoded.block_tag));
        let computed =
            seal_tx_batch_4way(verify_key, &TURBO_GENESIS_TAG, 1, 0, 1, &reconstructed);
        assert!(ct_eq_16(&computed, &cw_seal));

        // 100% mempool hit succeeds immediately.
        let mut full_hit = Vec::new();
        follower_mp
            .reconstruct_batch(&decoded, &mut full_hit)
            .expect("100% hit must succeed");
        assert_eq!(full_hit, txs);
    }

    #[test]
    fn test_50k_txs_across_4_persistent_bft_validators() {
        let num_accounts = 1_000usize;
        let blocks = 10usize;
        let txs_per_block = 5_000usize;
        let initial_bal = 100_000u64;

        let mut cluster = TurboExpressCluster::new(vec![initial_bal; num_accounts], blocks + 4);
        let mut expected_bal = vec![initial_bal; num_accounts];
        let mut next_page = vec![1u64; num_accounts];

        for b in 0..blocks {
            let mut txs = Vec::with_capacity(txs_per_block);
            for i in 0..txs_per_block {
                let s = (b * txs_per_block + i) % num_accounts;
                let r = (s + 13) % num_accounts;
                let amt = ((i % 19) + 1) as u64;
                let pid = next_page[s];
                next_page[s] += 1;
                expected_bal[s] -= amt;
                expected_bal[r] += amt;
                let mut tx = TurboTx::new(s as u32, r as u32, amt, pid);
                cluster.sign_tx(&mut tx).unwrap();
                txs.push(tx);
            }
            let cert = cluster.commit_batch(Arc::from(txs)).unwrap();
            assert_eq!(cert.height, (b + 1) as u64);
            assert_eq!(cert.tx_count, txs_per_block);
            assert_eq!(cert.commit_quorum, TURBO_NUM_VALIDATORS);
            assert_eq!(cert.commit_voters, [true; TURBO_NUM_VALIDATORS]);
        }

        assert_eq!(cluster.height(), blocks as u64);
        let tip = cluster.tip_tag();
        assert_ne!(tip, TURBO_GENESIS_TAG);

        let snapshots = cluster.all_validator_snapshots();
        for (vid, snap) in snapshots.iter().enumerate() {
            assert_eq!(snap.validator_id, vid as u32);
            assert_eq!(snap.height, blocks as u64);
            assert_eq!(snap.tip_tag, tip);
            assert_eq!(snap.balances, expected_bal);
            for acct in 0..num_accounts {
                assert_eq!(snap.last_pages[acct], next_page[acct] - 1);
            }
        }
    }

    #[test]
    fn test_mid_batch_overdraft_atomic_rollback_all_validators() {
        let num_accounts = 500usize;
        let initial_bal = 1_000u64;
        let mut cluster = TurboExpressCluster::new(vec![initial_bal; num_accounts], 10);

        // Commit 1 valid signed warm-up block so height == 1 with non-genesis tip_tag.
        let mut warmup: Vec<TurboTx> = (0..200u32)
            .map(|i| TurboTx::new(i, i + 1, 10, 1))
            .collect();
        cluster.sign_txs(&mut warmup).unwrap();
        let cert1 = cluster.commit_batch(Arc::from(warmup)).unwrap();
        assert_eq!(cert1.height, 1);

        let pre_snaps = cluster.all_validator_snapshots();

        // Build a 1,000-tx batch where txs 0..500 are completely valid (mutating hundreds of
        // accounts + page_ids) and tx #500 attempts an overdraft!
        let mut bad_batch = Vec::with_capacity(1_000);
        let mut local_page = pre_snaps[0].last_pages.clone();
        for i in 0..1_000usize {
            let s = i % num_accounts;
            let r = (s + 7) % num_accounts;
            local_page[s] += 1;
            let amt = if i == 500 { 999_999 } else { 1 };
            let mut tx = TurboTx::new(s as u32, r as u32, amt, local_page[s]);
            cluster.sign_tx(&mut tx).unwrap();
            bad_batch.push(tx);
        }

        let err = cluster
            .commit_batch(Arc::from(bad_batch))
            .expect_err("mid-batch overdraft must be rejected");
        assert_eq!(
            err,
            TurboExpressError::InvalidTx {
                index: 500,
                reason: "insufficient balance",
            }
        );

        // Verify EVERY SINGLE ONE of the 4 validators rolled back bit-for-bit to pre-batch state!
        assert_eq!(cluster.height(), 1);
        assert_eq!(cluster.tip_tag(), cert1.block_tag);
        let post_snaps = cluster.all_validator_snapshots();
        for vid in 0..TURBO_NUM_VALIDATORS {
            assert_eq!(post_snaps[vid].height, pre_snaps[vid].height);
            assert_eq!(post_snaps[vid].tip_tag, pre_snaps[vid].tip_tag);
            assert_eq!(post_snaps[vid].balances, pre_snaps[vid].balances);
            assert_eq!(post_snaps[vid].last_pages, pre_snaps[vid].last_pages);
        }
    }

    #[test]
    fn test_replayed_page_id_rejected_atomically() {
        let mut cluster = TurboExpressCluster::new(vec![10_000u64; 100], 10);

        // Commit tx with sender 0, page_id = 5.
        let mut b1 = [TurboTx::new(0, 1, 100, 5), TurboTx::new(2, 3, 50, 1)];
        cluster.sign_txs(&mut b1).unwrap();
        let batch1 = Arc::from(b1);
        let cert1 = cluster.commit_batch(batch1).unwrap();
        assert_eq!(cert1.height, 1);

        let pre_snaps = cluster.all_validator_snapshots();

        // Attempt a batch where tx 0 is valid (sender 4, page_id = 1) and tx 1 replays sender 0's page_id = 5.
        let mut rb = [TurboTx::new(4, 5, 25, 1), TurboTx::new(0, 1, 10, 5)];
        cluster.sign_txs(&mut rb).unwrap();
        let replay_batch = Arc::from(rb);
        let err = cluster
            .commit_batch(replay_batch)
            .expect_err("replayed page_id must be rejected");
        assert_eq!(
            err,
            TurboExpressError::InvalidTx {
                index: 1,
                reason: "non-monotonic or replayed page_id",
            }
        );

        // Also test strictly smaller page_id = 4.
        let mut sb = [TurboTx::new(0, 1, 10, 4)];
        cluster.sign_txs(&mut sb).unwrap();
        let stale_batch = Arc::from(sb);
        let err2 = cluster
            .commit_batch(stale_batch)
            .expect_err("stale page_id must be rejected");
        assert_eq!(
            err2,
            TurboExpressError::InvalidTx {
                index: 0,
                reason: "non-monotonic or replayed page_id",
            }
        );

        // All 4 validators remain untouched at height 1 (even valid tx 0 from replay_batch was rolled back!).
        assert_eq!(cluster.height(), 1);
        let post_snaps = cluster.all_validator_snapshots();
        for vid in 0..TURBO_NUM_VALIDATORS {
            assert_eq!(post_snaps[vid], pre_snaps[vid]);
        }
    }

    #[test]
    fn test_forged_cw_block_seal_rejected_across_honest_validators() {
        let mut cluster = TurboExpressCluster::new(vec![50_000u64; 64], 10);

        // Commit a legitimate block 1 first.
        let mut b1_arr = [TurboTx::new(0, 1, 200, 1), TurboTx::new(2, 3, 300, 1)];
        cluster.sign_txs(&mut b1_arr).unwrap();
        let b1 = Arc::from(b1_arr);
        let cert1 = cluster.commit_batch(b1).unwrap();
        assert_eq!(cert1.height, 1);
        let pre_snaps = cluster.all_validator_snapshots();

        // Byzantine leader proposes a valid transaction batch paired with a FORGED 32-byte block tag / CW seal!
        let mut b2_arr = [TurboTx::new(0, 1, 50, 2), TurboTx::new(4, 5, 75, 1)];
        cluster.sign_txs(&mut b2_arr).unwrap();
        let b2 = Arc::from(b2_arr);
        let forged_tag = [0xDEu8; 32];
        let err = cluster
            .commit_batch_with_forged_seal(Arc::clone(&b2), forged_tag)
            .expect_err("forged Carter-Wegman block seal must be rejected");
        assert_eq!(err, TurboExpressError::InvalidBlockSeal { height: 2 });

        // Verify ALL 4 validators (including the simulated Byzantine leader, which failed to reach
        // Prepare quorum and rolled back!) preserved exact pre-batch state.
        assert_eq!(cluster.height(), 1);
        assert_eq!(cluster.tip_tag(), cert1.block_tag);
        let post_snaps = cluster.all_validator_snapshots();
        for vid in 0..TURBO_NUM_VALIDATORS {
            assert_eq!(post_snaps[vid], pre_snaps[vid]);
        }

        // Recovery on the next view: honest leader commits the exact same valid batch cleanly!
        let cert2 = cluster
            .commit_batch(b2)
            .expect("honest view-change commit after forged seal rejection must succeed");
        assert_eq!(cert2.height, 2);
        assert_eq!(cert2.view, 1);
        assert_eq!(cert2.commit_quorum, TURBO_NUM_VALIDATORS);
        assert_eq!(cluster.validator_snapshot(0).balances[0], 50_000 - 250);
    }

    #[test]
    fn test_run_turbo_express_bench_and_print_tps() {
        let bench = run_turbo_express_bench();
        println!("{bench}");
        assert_eq!(bench.blocks, 50);
        assert_eq!(bench.total_txs, 500_000);
        assert!(bench.express_tps > 200_000.0);
        assert!(bench.combined_prep_exec_tps > 0.0 && bench.combined_prep_exec_tps <= bench.express_tps);
        assert!(bench.prep_secs > 0.0);
        assert!(bench.elapsed_secs > 0.0);
        assert!(bench.ms_per_block > 0.0);
    }

    #[test]
    fn test_stage_batch_rejects_uncommitted_and_reconstruct_validates_prefilled_bounds() {
        let mut ledger = TurboLedger::new(vec![1_000u64; 8]);
        let mut tx1 = [TurboTx::new(0, 1, 100, 1)];
        ledger.sign_tx_for_self(&mut tx1[0]).unwrap();
        ledger.stage_batch(1, &TURBO_GENESIS_TAG, &tx1).unwrap();
        // M-5: Second stage_batch before commit/abort MUST fail without corrupting undo_log.
        let err = ledger
            .stage_batch(1, &TURBO_GENESIS_TAG, &tx1)
            .unwrap_err();
        assert!(matches!(err, TurboExpressError::InvalidParameters(_)));
        ledger.abort_staged();
        assert_eq!(ledger.balance_of(0), 1_000);
        assert_eq!(ledger.balance_of(1), 1_000);

        // M-5: Out-of-bounds and duplicate prefilled_txs indices must be rejected cleanly.
        let mp = HashMap::new();
        let mut out = Vec::new();
        let oob_compact = TurboCompactBatch {
            height: 1,
            view: 0,
            leader_id: 0,
            prev_tag: TURBO_GENESIS_TAG,
            block_tag: [0u8; 32],
            short_ids: vec![],
            prefilled_txs: vec![(99, TurboTx::new(0, 1, 10, 1))],
        };
        assert!(reconstruct_batch(&mp, &oob_compact, &mut out).is_err());

        let dup_compact = TurboCompactBatch {
            height: 1,
            view: 0,
            leader_id: 0,
            prev_tag: TURBO_GENESIS_TAG,
            block_tag: [0u8; 32],
            short_ids: vec![],
            prefilled_txs: vec![
                (0, TurboTx::new(0, 1, 10, 1)),
                (0, TurboTx::new(0, 1, 20, 2)),
            ],
        };
        assert!(reconstruct_batch(&mp, &dup_compact, &mut out).is_err());
    }

    #[test]
    fn test_turbo_compact_prefilled_miss_patching_and_adversarial_worker_conservation() {
        // 1. Crafted overflowing compact batch counts must return InvalidEncoding without panic.
        let mut malformed = vec![0u8; TURBO_COMPACT_HEADER_SIZE + 4];
        malformed[20..24].copy_from_slice(&u32::MAX.to_le_bytes());
        malformed[TURBO_COMPACT_HEADER_SIZE..TURBO_COMPACT_HEADER_SIZE + 4]
            .copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(matches!(
            TurboCompactBatch::from_bytes(&malformed),
            Err(TurboExpressError::InvalidEncoding(_))
        ));

        // 2. Non-empty prefilled_txs + mempool miss populates `out` for patch_missing_txs.
        let key = TurboShortIdKey::generate();
        let mut mp = TurboMempool::new(key.duplicate_for_round());
        let tx0 = TurboTx::new(0, 1, 10, 1);
        let tx1 = TurboTx::new(1, 2, 20, 1);
        let tx2 = TurboTx::new(2, 3, 30, 1);
        mp.insert(tx2).unwrap();

        let compact = TurboCompactBatch {
            height: 1,
            view: 0,
            leader_id: 0,
            prev_tag: TURBO_GENESIS_TAG,
            block_tag: [0u8; 32],
            short_ids: vec![key.short_id(&tx1), key.short_id(&tx2)],
            prefilled_txs: vec![(0, tx0)],
        };
        let mut out = Vec::new();
        let missing = mp.reconstruct_batch(&compact, &mut out).unwrap_err();
        assert_eq!(missing, vec![1]);
        assert_eq!(out.len(), 3);
        assert_eq!(out[0], tx0);
        assert_eq!(out[2], tx2);
        mp.patch_missing_txs(&mut out, &[(1, tx1)]).unwrap();
        assert_eq!(out, vec![tx0, tx1, tx2]);

        // 3. Multi-round persistent worker-pool stress test mixing valid commits, forged seals,
        //    overdraft rollbacks, and replay attacks -> exact coin conservation & 0 divergence!
        let num_accounts = 64usize;
        let initial_bal = 50_000u64;
        let expected_total: u64 = initial_bal * num_accounts as u64;
        let mut cluster = TurboExpressCluster::new(vec![initial_bal; num_accounts], 32);
        let mut next_page = vec![1u64; num_accounts];

        for h in 1..=12u64 {
            // Interleave forged seal on odd heights and overdraft rollback on multiples of 3.
            if h % 2 == 1 {
                let mut fb = [TurboTx::new(0, 1, 10, next_page[0])];
                cluster.sign_txs(&mut fb).unwrap();
                let forged_batch = Arc::from(fb);
                assert_eq!(
                    cluster.commit_batch_with_forged_seal(forged_batch, [0xAAu8; 32]),
                    Err(TurboExpressError::InvalidBlockSeal { height: h })
                );
            }
            if h % 3 == 0 {
                let mut bb = [
                    TurboTx::new(0, 1, 5, next_page[0]),
                    TurboTx::new(1, 2, u64::MAX, next_page[1]),
                ];
                cluster.sign_txs(&mut bb).unwrap();
                let bad_batch = Arc::from(bb);
                assert!(matches!(
                    cluster.commit_batch(bad_batch),
                    Err(TurboExpressError::InvalidTx { index: 1, .. })
                ));
            }
            let mut valid = Vec::with_capacity(32);
            for i in 0..32usize {
                let s = (i + h as usize) % num_accounts;
                let r = (s + 5) % num_accounts;
                let pid = next_page[s];
                next_page[s] += 1;
                let mut tx = TurboTx::new(s as u32, r as u32, 7, pid);
                cluster.sign_tx(&mut tx).unwrap();
                valid.push(tx);
            }
            let cert = cluster.commit_batch(Arc::from(valid)).unwrap();
            assert_eq!(cert.height, h);

            let snaps = cluster.all_validator_snapshots();
            for vid in 0..TURBO_NUM_VALIDATORS {
                assert_eq!(snaps[vid].height, h);
                assert_eq!(snaps[vid].tip_tag, cert.block_tag);
                assert_eq!(snaps[vid].balances, snaps[0].balances);
                assert_eq!(snaps[vid].last_pages, snaps[0].last_pages);
                assert_eq!(snaps[vid].balances.iter().sum::<u64>(), expected_total);
            }
        }
    }

    #[test]
    fn test_c01_c26_h07_m13_turbo_express_hardening_regressions() {
        // 1. C-01: Zero-key last-word block seal forgery & vote MAC forgery MUST fail!
        let (k_seal, k_verify) = TurboCwKey::generate_directed_pair();
        let tx = TurboTx::new(1, 2, 100, 1);
        let orig_tag = seal_tx_batch_4way(k_seal, &TURBO_GENESIS_TAG, 1, 0, 1, &[tx]);
        let mut forged_tx = tx;
        forged_tx.auth_tags[3][15] ^= 1;
        let orig_last = tx.auth_field_words()[7];
        let new_last = forged_tx.auth_field_words()[7];
        let delta = crate::field::sub_mod(new_last, orig_last);
        let forged_tag = add_mod(u128::from_le_bytes(orig_tag), delta).to_le_bytes();
        let recomputed = seal_tx_batch_4way(k_verify, &TURBO_GENESIS_TAG, 1, 0, 1, &[forged_tx]);
        assert!(!ct_eq_16(&recomputed, &forged_tag));

        // C-01: Zero-key encrypted vote MAC forgery on last 8 bytes ct[48..56] MUST fail!
        let (mut out_d, mut in_d) = TurboLinkDeck::create_pair(4);
        let pt = encode_vote(TurboVoteKind::Prepare, 0, 1, 0, &[0x22; 32]);
        let mut frame = out_d.seal_vote(0, 1, &pt).unwrap();
        let w_last_old = u64::from_le_bytes(frame.ciphertext[48..56].try_into().unwrap()) as u128;
        frame.ciphertext[48] ^= 1;
        let w_last_new = u64::from_le_bytes(frame.ciphertext[48..56].try_into().unwrap()) as u128;
        let delta_v = crate::field::sub_mod(w_last_new, w_last_old);
        frame.tag = add_mod(u128::from_le_bytes(frame.tag), delta_v).to_le_bytes();
        assert_eq!(
            in_d.open_vote(&frame, 0, 1),
            Err(TurboExpressError::InvalidMac)
        );

        // M-13: Reject r == 0 in key constructors & enforce mempool capacity cap.
        assert_eq!(
            TurboCwKey::from_raw(0, 1).err(),
            Some(TurboExpressError::FieldElementOutOfRange)
        );
        assert_eq!(
            TurboShortIdKey::from_raw(0, 1).err(),
            Some(TurboExpressError::FieldElementOutOfRange)
        );
        let rkey = TurboShortIdKey::generate();
        let mut mp = TurboMempool::with_max_txs(rkey, 2);
        mp.insert(TurboTx::new(0, 1, 1, 1)).unwrap();
        mp.insert(TurboTx::new(1, 2, 1, 1)).unwrap();
        assert!(mp.insert(TurboTx::new(2, 3, 1, 1)).is_err());

        // 2. C-26: Unsigned tx rejected across all validators.
        let mut cluster = TurboExpressCluster::new(vec![10_000; 16], 4);
        let unsigned = Arc::from([TurboTx::new(0, 1, 50, 1)]);
        assert!(matches!(
            cluster.commit_batch(unsigned),
            Err(TurboExpressError::InvalidTx {
                index: 0,
                reason: "invalid per-sender authorization"
            })
        ));

        // 3. H-07: >= 8 consecutive failed views (exceeding old VIEWS_PER_HEIGHT = 4) MUST recover!
        let mut good = [TurboTx::new(0, 1, 50, 1)];
        cluster.sign_txs(&mut good).unwrap();
        let good_arc: Arc<[TurboTx]> = Arc::from(good);
        for _ in 0..8 {
            assert!(
                cluster
                    .commit_batch_with_forged_seal(Arc::clone(&good_arc), [0xCC; 32])
                    .is_err()
            );
        }
        assert!(cluster.current_view() >= 8);
        let cert = cluster
            .commit_batch(good_arc)
            .expect("H-07: TurboExpressCluster must remain live after > 4 failed views");
        assert_eq!(cert.height, 1);
        assert_eq!(cert.block_tag.len(), 32);
        assert_ne!(cert.block_tag[16..32], [0u8; 16]);
        assert_eq!(cluster.validator_snapshot(0).balances[1], 10_050);

        // 4. H-20: Split-verifier partial-tag tx (3 valid auth_tags + 1 corrupted auth_tag[3])
        //    MUST commit on the 3 validators AND quorum-override the 4th honest validator so ALL 4
        //    stay synced at height 2 and commit height 3 cleanly with zero fork!
        let mut split_tx = [TurboTx::new(0, 1, 100, 2)];
        cluster.sign_txs(&mut split_tx).unwrap();
        split_tx[0].auth_tags[3][0] ^= 0xFF;
        let cert2 = cluster
            .commit_batch(Arc::from(split_tx))
            .expect("H-20: 3-of-4 valid auth_tags must commit and quorum-override 4th validator");
        assert_eq!(cert2.height, 2);
        for v in 0..TURBO_NUM_VALIDATORS {
            let snap = cluster.validator_snapshot(v);
            assert_eq!(snap.height, 2, "H-20: validator {v} must not fork at height 1");
            assert_eq!(snap.balances[1], 10_150);
        }
        // Subsequent block at height 3 succeeds across all 4 validators with zero ChainLinkMismatch!
        let mut next_tx = [TurboTx::new(0, 1, 25, 3)];
        cluster.sign_txs(&mut next_tx).unwrap();
        let cert3 = cluster
            .commit_batch(Arc::from(next_tx))
            .expect("H-20: height 3 must succeed cleanly on all 4 synced validators");
        assert_eq!(cert3.height, 3);
        for v in 0..TURBO_NUM_VALIDATORS {
            assert_eq!(cluster.validator_snapshot(v).balances[1], 10_175);
        }

        // 5. M-16 / H-10: `stage_batch_quorum_override` requires a valid QuorumOverrideProof AND
        //    MUST reject being called while a prior `stage_batch` is uncommitted!
        let mut ledger = TurboLedger::new(vec![1_000; 4]);
        let mut staged_tx = TurboTx::new(0, 1, 200, 1);
        ledger.sign_tx_for_self(&mut staged_tx).unwrap();
        ledger.stage_batch(1, &TURBO_GENESIS_TAG, &[staged_tx]).unwrap();
        assert_eq!(ledger.balance_of(0), 800);
        let override_tx = TurboTx::new(2, 3, 50, 1);
        // Insufficient quorum proof fails closed.
        let weak_proof = QuorumOverrideProof {
            height: 1,
            peer_commit_votes: TURBO_QUORUM - 1,
        };
        assert!(matches!(
            ledger.stage_batch_quorum_override(weak_proof, 1, &TURBO_GENESIS_TAG, &[override_tx]),
            Err(TurboExpressError::QuorumNotReached { .. })
        ));
        let valid_proof = QuorumOverrideProof {
            height: 1,
            peer_commit_votes: TURBO_QUORUM,
        };
        assert!(
            matches!(
                ledger.stage_batch_quorum_override(valid_proof, 1, &TURBO_GENESIS_TAG, &[override_tx]),
                Err(TurboExpressError::InvalidParameters(_))
            ),
            "M-16: stage_batch_quorum_override must fail closed while prior staged batch is uncommitted"
        );
        // Rolling back the prior staged batch MUST restore exact initial balances/pages.
        ledger.rollback_undo_log();
        assert_eq!(ledger.balance_of(0), 1_000);
        assert_eq!(ledger.balance_of(1), 1_000);
        assert_eq!(ledger.balance_of(2), 1_000);
        assert_eq!(ledger.balance_of(3), 1_000);
        // Once rolled back (`undo_len == 0`), `stage_batch_quorum_override` succeeds cleanly.
        let valid_proof2 = QuorumOverrideProof {
            height: 1,
            peer_commit_votes: TURBO_QUORUM,
        };
        ledger
            .stage_batch_quorum_override(valid_proof2, 1, &TURBO_GENESIS_TAG, &[override_tx])
            .expect("M-16: quorum override succeeds cleanly once prior staging is cleared");
        assert_eq!(ledger.balance_of(2), 950);
        assert_eq!(ledger.balance_of(3), 1_050);

        // 6. M-13, M-14, L-12 regressions:
        //    - Authenticated TurboMempool rejects unsigned txs in insert / insert_batch / patch_missing_txs
        //    - Bounded FIFO eviction works when enabled
        //    - TurboLinkDeck drains leading None tombstones so VecDeque length stays bounded
        //    - TurboLedger Debug redacts sender_auth_keys; full_block_wire_bytes saturates cleanly
        let auth_keys = vec![[0x33u8; 32]; 4];
        let mut auth_mp =
            TurboMempool::new_authenticated(TurboShortIdKey::generate(), 2, 0, auth_keys.clone())
                .unwrap();
        let unsigned_mp_tx = TurboTx::new(0, 1, 10, 1);
        assert!(matches!(
            auth_mp.insert(unsigned_mp_tx),
            Err(TurboExpressError::InvalidTx {
                reason: "invalid per-sender authorization",
                ..
            })
        ));
        let mut patch_buf = [TurboTx::new(0, 1, 10, 1)];
        assert!(
            auth_mp
                .patch_missing_txs(&mut patch_buf, &[(0, unsigned_mp_tx)])
                .is_err(),
            "M-13: patch_missing_txs must reject unsigned/invalid txs"
        );
        let mut signed_a = TurboTx::new(0, 1, 10, 1);
        signed_a.auth_tags[0] = compute_turbo_tx_validator_auth(0, &auth_keys[0], 0, 1, 10, 1);
        let mut signed_b = TurboTx::new(1, 2, 10, 1);
        signed_b.auth_tags[0] = compute_turbo_tx_validator_auth(0, &auth_keys[1], 1, 2, 10, 1);
        let mut signed_c = TurboTx::new(2, 3, 10, 1);
        signed_c.auth_tags[0] = compute_turbo_tx_validator_auth(0, &auth_keys[2], 2, 3, 10, 1);
        auth_mp.set_evict_oldest_on_full(true);
        auth_mp.insert(signed_a).unwrap();
        auth_mp.insert(signed_b).unwrap();
        auth_mp.insert(signed_c).unwrap();
        assert_eq!(auth_mp.len(), 2, "M-13: bounded FIFO eviction maintains cap");

        // M-14: TurboLinkDeck drains consumed prefix instead of growing linearly forever.
        let (mut out_d, mut in_d) = TurboLinkDeck::create_pair(4);
        let dummy_payload = [0x5Au8; VOTE_PAYLOAD_LEN];
        for _ in 0..4 {
            let f = out_d.seal_vote(0, 1, &dummy_payload).unwrap();
            let pt = in_d.open_vote(&f, 0, 1).unwrap();
            assert_eq!(pt, dummy_payload);
        }
        assert_eq!(out_d.slots.len(), 0, "M-14: consumed outbound slots must be drained");
        assert_eq!(in_d.slots.len(), 0, "M-14: consumed inbound slots must be drained");
        assert_eq!(out_d.base_slot_id, 4);
        assert_eq!(in_d.base_slot_id, 4);

        // L-12: Redacted Debug & saturating full_block_wire_bytes.
        let dbg = format!("{ledger:?}");
        assert!(dbg.contains("<REDACTED>"));
        assert_eq!(TurboCompactBatch::full_block_wire_bytes(usize::MAX), usize::MAX);
    }

    #[test]
    fn test_r12_turbo_express_m07_l02_l03_l04_regressions() {
        // M-07: Skipped inbound vote slots are zeroized/drained only after MAC verification succeeds.
        let (mut out_d, mut in_d) = TurboLinkDeck::create_pair(6);
        let vp0 = [0x11u8; VOTE_PAYLOAD_LEN];
        let vp1 = [0x22u8; VOTE_PAYLOAD_LEN];
        let vp2 = [0x33u8; VOTE_PAYLOAD_LEN];
        let f0 = out_d.seal_vote(0, 1, &vp0).unwrap();
        let f1 = out_d.seal_vote(0, 1, &vp1).unwrap();
        let mut f2_forged = out_d.seal_vote(0, 1, &vp2).unwrap();
        f2_forged.tag[0] ^= 0xFF;
        assert_eq!(
            in_d.open_vote(&f2_forged, 0, 1),
            Err(TurboExpressError::InvalidMac)
        );
        assert_eq!(in_d.base_slot_id, 0);
        assert_eq!(in_d.open_vote(&f1, 0, 1).unwrap(), vp1);
        assert_eq!(in_d.base_slot_id, 3);
        assert_eq!(in_d.slots.len(), 3);
        assert!(in_d.open_vote(&f0, 0, 1).is_err());

        // L-02: Both insert_batch and insert_batch_authenticated are atomic on capacity error.
        let mut mp_unauth = TurboMempool::with_max_txs(TurboShortIdKey::generate(), 2);
        let raw_txs = vec![
            TurboTx::new(0, 1, 10, 1),
            TurboTx::new(1, 2, 10, 1),
            TurboTx::new(2, 3, 10, 1),
        ];
        assert!(mp_unauth.insert_batch(&raw_txs).is_err());
        assert_eq!(mp_unauth.len(), 0);

        let auth_keys = vec![[0x55u8; 32]; 4];
        let mut mp_auth = TurboMempool::new_authenticated(
            TurboShortIdKey::generate(),
            2,
            0,
            auth_keys.clone(),
        )
        .unwrap();
        let mut signed_txs = Vec::new();
        for i in 0..3u32 {
            let mut tx = TurboTx::new(i, (i + 1) % 4, 10, 1);
            tx.auth_tags[0] = compute_turbo_tx_validator_auth(
                0,
                &auth_keys[i as usize],
                tx.sender_id,
                tx.recipient_id,
                tx.amount,
                tx.page_id,
            );
            signed_txs.push(tx);
        }
        assert!(mp_auth
            .insert_batch_authenticated(&signed_txs, 0, &auth_keys)
            .is_err());
        assert_eq!(mp_auth.len(), 0);

        // L-03: Stale fifo_order entry after evict_short_ids must not evict re-inserted tx.
        let mut mp3 = TurboMempool::with_max_txs(TurboShortIdKey::generate(), 2);
        mp3.set_evict_oldest_on_full(true);
        let tx_a = TurboTx::new(0, 1, 10, 1);
        let tx_b = TurboTx::new(1, 2, 10, 1);
        let tx_c = TurboTx::new(2, 3, 10, 1);
        let sid_a = mp3.insert(tx_a).unwrap();
        let sid_b = mp3.insert(tx_b).unwrap();
        mp3.evict_short_ids(&[sid_a]);
        assert_eq!(mp3.insert(tx_a).unwrap(), sid_a);
        let sid_c = mp3.insert(tx_c).unwrap();
        assert_eq!(mp3.len(), 2);
        assert!(mp3.get(sid_b).is_none());
        assert_eq!(mp3.get(sid_a), Some(tx_a));
        assert_eq!(mp3.get(sid_c), Some(tx_c));

        // L-04: TurboLedger rejects overlapping empty stage_batch, unstaged commit, and u64::MAX.
        let mut ledger = TurboLedger::new(vec![100, 100]);
        assert!(ledger.commit_staged(1, [0xAA; 32]).is_err());
        ledger.stage_batch(1, &TURBO_GENESIS_TAG, &[]).unwrap();
        assert!(ledger.stage_batch(1, &TURBO_GENESIS_TAG, &[]).is_err());
        assert!(ledger.commit_staged(2, [0xAA; 32]).is_err());
        ledger.commit_staged(1, [0xAA; 32]).unwrap();
        assert_eq!(ledger.height, 1);
        assert!(ledger.commit_staged(1, [0xBB; 32]).is_err());
        ledger.height = u64::MAX;
        assert!(ledger.stage_batch(u64::MAX, &[0xAA; 32], &[]).is_err());
        assert!(ledger.commit_staged(u64::MAX, [0xCC; 32]).is_err());
    }

    /// HIGH-18 adversarial regression test:
    /// Proves that when the 4th honest validator (`V3`) suffers EITHER:
    /// 1. A Byzantine directed CW block seal mismatch (`InvalidBlockSeal`), OR
    /// 2. A missing block seal key (`MissingBlockSealKey`)
    /// while the other 3 validators (`V0, V1, V2`) reach Commit quorum on `expected_public_tag`,
    /// `V3` catches up atomically via Phase 3 quorum override, drains skipped inbound vote-deck
    /// slots, stays synchronized at identical `(height, tip_tag, balances)`, and continues
    /// participating in subsequent rounds (preserving `f = 1` fault tolerance!).
    #[test]
    fn test_high18_fourth_validator_recovers_from_directed_seal_fault_and_missing_key() {
        let mut cluster = TurboExpressCluster::new(vec![1_000, 1_000, 1_000, 1_000], 64);

        // 1. Corrupt ONLY V3's inbound block seal key for (height=1, view=0) to simulate a
        //    Byzantine leader sending a bad directed CW seal to V3 (`InvalidBlockSeal`).
        let bad_deliveries: [Mutex<Option<ValidatorKeyDelivery>>; TURBO_NUM_VALIDATORS] = [
            Mutex::new(None),
            Mutex::new(None),
            Mutex::new(None),
            Mutex::new(Some(ValidatorKeyDelivery {
                round_key: Some((1, 0)),
                out_seal: None,
                in_seal: Some(TurboCwKey::generate()),
                extra_outbound: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
                extra_inbound: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
            })),
        ];
        cluster
            .dispatch_and_wait(ClusterCommand::ProvisionKeys(bad_deliveries))
            .unwrap();

        let mut tx1 = TurboTx::new(0, 1, 100, 1);
        cluster.sign_tx(&mut tx1).unwrap();
        let cert1 = cluster.commit_batch(Arc::from(vec![tx1])).unwrap();
        assert_eq!(cert1.height, 1);

        // ALL 4 validators (including V3!) MUST be at height 1 with identical tip_tag & balances!
        let snaps1 = cluster.all_validator_snapshots();
        for snap in &snaps1 {
            assert_eq!(
                snap.height, 1,
                "HIGH-18: V{} must catch up on InvalidBlockSeal instead of forking at height 0",
                snap.validator_id
            );
            assert_eq!(snap.tip_tag, cert1.block_tag);
            assert_eq!(snap.balances, vec![900, 1_100, 1_000, 1_000]);
        }

        // 2. Now commit height 2 normally: V3 MUST stay synchronized (not ChainLinkMismatch!)
        let mut tx2 = TurboTx::new(1, 2, 200, 1);
        cluster.sign_tx(&mut tx2).unwrap();
        let cert2 = cluster.commit_batch(Arc::from(vec![tx2])).unwrap();
        assert_eq!(cert2.height, 2);
        let snaps2 = cluster.all_validator_snapshots();
        for snap in &snaps2 {
            assert_eq!(snap.height, 2);
            assert_eq!(snap.tip_tag, cert2.block_tag);
            assert_eq!(snap.balances, vec![900, 900, 1_200, 1_000]);
        }

        // 3. Simulate `MissingBlockSealKey` on V3 alone at height 1, view 99 (unprovisioned in
        //    initial horizon) by provisioning ONLY leader (0) and followers V1, V2!
        let mut c2 = TurboExpressCluster::new(vec![500, 500], 32);
        let leader = 0usize;
        let (k1_out, k1_in) = TurboCwKey::generate_directed_pair();
        let (k2_out, k2_in) = TurboCwKey::generate_directed_pair();
        let out_keys: [Option<TurboCwKey>; TURBO_NUM_VALIDATORS] =
            [None, Some(k1_out), Some(k2_out), None];
        let deliv: [Mutex<Option<ValidatorKeyDelivery>>; TURBO_NUM_VALIDATORS] = [
            Mutex::new(Some(ValidatorKeyDelivery {
                round_key: Some((1, 99)),
                out_seal: Some(out_keys),
                in_seal: None,
                extra_outbound: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
                extra_inbound: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
            })),
            Mutex::new(Some(ValidatorKeyDelivery {
                round_key: Some((1, 99)),
                out_seal: None,
                in_seal: Some(k1_in),
                extra_outbound: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
                extra_inbound: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
            })),
            Mutex::new(Some(ValidatorKeyDelivery {
                round_key: Some((1, 99)),
                out_seal: None,
                in_seal: Some(k2_in),
                extra_outbound: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
                extra_inbound: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
            })),
            Mutex::new(None),
        ];
        c2.dispatch_and_wait(ClusterCommand::ProvisionKeys(deliv))
            .unwrap();
        let mut tx_m = TurboTx::new(0, 1, 50, 1);
        c2.sign_tx(&mut tx_m).unwrap();
        c2.dispatch_and_wait(ClusterCommand::Round(RoundJob {
            height: 1,
            view: 99,
            leader_id: leader,
            prev_tag: TURBO_GENESIS_TAG,
            batch: Arc::from(vec![tx_m]),
            forced_block_tag: None,
        }))
        .unwrap();
        let snaps_m = c2.all_validator_snapshots();
        for snap in &snaps_m {
            assert_eq!(
                snap.height, 1,
                "HIGH-18: V{} must catch up on MissingBlockSealKey via 3-peer Commit quorum",
                snap.validator_id
            );
            assert_eq!(snap.balances, vec![450, 550]);
        }
    }
}
