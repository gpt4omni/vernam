//! In-Process Shared-Memory Execution Engine Microbenchmark & Primitives for Vernam (VRNM).
//!
//! Adapts systems optimizations from **Bitcoin Core** (BIP-152 Compact Block Relay,
//! `CCoinsViewCache` in-memory transactional state overlay, `CCheckQueue` parallel worker queues,
//! mempool indexing, and pipelined validation) and **Solana Sealevel** (flat contiguous account
//! arrays and parallel disjoint-lane execution).
//!
//! **Scope & Cryptographic Clarity (B-06 / B-07):**
//! - `FastExpressCluster` runs an **in-process shared-memory** 4-validator 2-phase BFT loop
//!   (zero TCP sockets, zero disk persistence, fixed-size account table) and must be reported
//!   strictly as an in-process microbenchmark rather than WAN/network consensus TPS.
//! - Block sealing and pairwise BFT vote frames use single-use information-theoretic OTP +
//!   Carter-Wegman MACs over `F_(2^127 - 1)` with directed leader-to-follower keys, while
//!   per-sender split-verifier transaction auth and public block digests use computational
//!   domain-separated `SHA3-256`.
//! - `FastShieldedCluster` runs `(3, 4)` Shamir IT-MPC over `F_(2^127 - 1)` with per-sender
//!   split-verifier auth and monotonic nonce replay protection checked before Beaver triple use.
//!
//! # Architecture Overview
//! - [`CompactTx`]: 88-byte `#[repr(C)]` transaction carrying 24B body + 4x16B per-validator
//!   split-verifier sender auth tags.
//! - [`FastMempool`] & [`CompactBatchProposal`]: Bounded, collision-safe BIP-152 compact batch
//!   relay indexing pending transactions by 64-bit Carter-Wegman universal-hash short IDs.
//! - [`IndexedLedger`]: O(1) flat contiguous `Vec<u64>` balances + monotonic `last_page_id` arrays
//!   with per-validator independent sender auth verification and undo-log rollback.
//! - [`FastExpressCluster`]: In-process 4-validator (`N = 4, f = 1, quorum = 3`) 2-phase BFT
//!   engine with directed per-(leader, follower) CW block seals and replenishable view keys.
//! - [`Lagrange3Of4`], [`FastBeaverPool`], & [`FastShieldedCluster`]: Stack `[u128; 4]` `(3, 4)`
//!   Shamir IT-MPC engine with 16-bit range proofs, blinded one-hot recipient updates, degree-2
//!   tamper detection, and pre-MPC sender auth + monotonic nonce checks.

use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::sync::atomic::{Ordering, compiler_fence};
use std::time::Instant;

use crate::field::{
    PRIME_P, add_mod, ct_eq_16, fill_os_random, mul_mod, random_field_elem,
    random_nonzero_field_elem, reduce, sub_mod, zeroize_slice, zeroize_u128,
};
use crate::keccak::ct_eq_32;
use crate::safety_finality::domain_digest_256;

// ============================================================================
// Constants & Type Aliases
// ============================================================================

/// Fixed serialized byte length of a [`CompactTx`] (24B body + 4x16B per-validator sender auth).
pub const COMPACT_TX_SIZE: usize = 24 + FAST_NUM_VALIDATORS * 16;

/// Hard cap on pending transactions in [`FastMempool`] to prevent unbounded memory growth (M-13).
pub const MAX_FAST_MEMPOOL_TXS: usize = 131_072;

/// Maximum colliding transactions stored per 64-bit short-ID bucket (M-13).
const MAX_SHORT_ID_BUCKET_DEPTH: usize = 8;

/// Fixed wire size of a [`CompactBatchProposal`] header:
/// `height (8) + view (8) + leader_id (4) + tx_count (4) + prev_tag (32) + block_tag (32) = 88 bytes`.
pub const COMPACT_HEADER_SIZE: usize = 88;

/// Genesis chain integrity tag (height 0, full 256-bit SHA3-256 digest space, H-23).
pub const FAST_GENESIS_TAG: [u8; 32] = [0u8; 32];

/// Fixed validator count for the `(3, 4)` BFT and Shamir IT-MPC engine.
pub const FAST_NUM_VALIDATORS: usize = 4;

/// Byzantine quorum threshold `2f + 1 = 3` for `N = 4, f = 1`.
pub const FAST_QUORUM: usize = 3;

/// Fixed 16-bit confidential range proof width (`0 <= v < 2^16`).
pub const FAST_RANGE_BITS: usize = 16;

/// Fixed anonymity bucket size (`O(1)` blinded updates per shielded transfer).
pub const FAST_BUCKET_SIZE: usize = 16;

/// Exact number of single-use Beaver triples consumed per 16-bit shielded transfer
/// (`16` amount bits + `16` remainder bits + `16` selector bits + `16` blinded credits + `4`
/// multiplicative `[rho]` blinding triples for zero-leak range, balance, non-zero amount `v != 0`,
/// and selector checks = `68`).
pub const TRIPLES_PER_SHIELDED_TX: usize = 2 * FAST_RANGE_BITS + 2 * FAST_BUCKET_SIZE + 4;

/// Fixed-size stack-allocated `(3, 4)` Shamir share tuple `[P(1), P(2), P(3), P(4)]`.
pub type Share4 = [u128; FAST_NUM_VALIDATORS];

/// Fixed wire payload length for a fast BFT vote (`kind(1) + pad(3) + voter(4) + height(8) + view(8) + tag(32)`).
const FAST_VOTE_PAYLOAD_LEN: usize = 56;

// Compile-time layout guarantee for CompactTx.
const _: () = assert!(std::mem::size_of::<CompactTx>() == COMPACT_TX_SIZE);

// ============================================================================
// Errors
// ============================================================================

/// Errors returned by the Vernam high-throughput Express and Shielded engines.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FastEngineError {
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
    /// BFT consensus phase failed to collect `>= 3` distinct validator votes.
    QuorumNotReached {
        phase: &'static str,
        votes: usize,
        quorum: usize,
    },
    /// Field element is outside canonical range `[0, PRIME_P)`.
    FieldElementOutOfRange,
    /// `(3, 4)` Shamir shares failed degree-2 Lagrange parity check (tampered or corrupted).
    InconsistentShares,
    /// Offline Beaver triple pool lacks enough single-use triples for the batch.
    BeaverPoolExhausted { needed: usize, available: usize },
    /// Anonymity bucket ID out of range.
    InvalidBucket { bucket_id: usize },
    /// Slot index inside an anonymity bucket is out of range.
    InvalidSlot { slot: usize },
    /// Confidential range proof bit check (`b * (b - 1) == 0`) failed.
    RangeProofFailed,
    /// Confidential balance equation (`B_sender - v - r == 0`) failed (e.g., overdraft).
    BalanceCheckFailed,
    /// Blinded one-hot recipient selector check (`s_k * (s_k - 1) == 0` or `sum(s_k) == 1`) failed.
    SelectorCheckFailed,
}

impl fmt::Display for FastEngineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for FastEngineError {}

// ============================================================================
// Internal Zeroization & Batched Entropy Helpers
// ============================================================================

/// Volatile wipe for a stack-allocated [`Share4`] with a single trailing compiler fence.
#[inline(always)]
fn zeroize_share4(shares: &mut Share4) {
    for elem in shares.iter_mut() {
        // SAFETY: `elem` is a valid mutable reference to an initialized `u128`.
        unsafe { std::ptr::write_volatile(elem, 0u128) };
    }
    compiler_fence(Ordering::SeqCst);
}

/// Volatile wipe for a slice of [`Share4`] tuples.
#[inline]
fn zeroize_share4_slice(slice: &mut [Share4]) {
    for shares in slice.iter_mut() {
        for elem in shares.iter_mut() {
            // SAFETY: `elem` is a valid mutable reference to an initialized `u128`.
            unsafe { std::ptr::write_volatile(elem, 0u128) };
        }
    }
    compiler_fence(Ordering::SeqCst);
}

/// Volatile wipe for a slice of `u128` secrets.
#[inline]
fn zeroize_u128_slice(slice: &mut [u128]) {
    for elem in slice.iter_mut() {
        // SAFETY: `elem` is a valid mutable reference to an initialized `u128`.
        unsafe { std::ptr::write_volatile(elem, 0u128) };
    }
    compiler_fence(Ordering::SeqCst);
}

/// Fill `out` with uniform unbiased elements in `[0, PRIME_P)` using batched OS entropy reads.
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

// ============================================================================
// 1. Compact 88-Byte Binary Transaction (`CompactTx`: 24B body + 64B split auth)
// ============================================================================

/// Compute one validator's 16-byte split-verifier sender authorization tag for an 88-byte [`CompactTx`].
/// Each validator holds its own independent per-account verifier secret so compromising 1
/// validator leaks zero key material for any other validator (C-26).
#[inline]
pub fn compute_compact_tx_validator_auth(
    validator_id: u32,
    sender_verifier_key: &[u8; 32],
    sender_id: u32,
    recipient_id: u32,
    amount: u64,
    page_id: u64,
) -> [u8; 16] {
    let digest = domain_digest_256(
        b"VRNM_FAST_TX_AUTH_V2",
        &[
            &validator_id.to_le_bytes(),
            sender_verifier_key,
            &sender_id.to_le_bytes(),
            &recipient_id.to_le_bytes(),
            &amount.to_le_bytes(),
            &page_id.to_le_bytes(),
        ],
    );
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&digest[..16]);
    tag
}

/// Compute the deterministic public 256-bit (`SHA3-256`) block commitment tag over header + batch
/// transactions so all 4 validators vote on the exact same collision-resistant 256-bit `block_tag`
/// (H-23) while verifying independent directed leader-to-follower Carter-Wegman seals (C-26).
pub fn compute_fast_public_block_tag(
    prev_tag: &[u8; 32],
    height: u64,
    view: u64,
    leader_id: u32,
    txs: &[CompactTx],
) -> [u8; 32] {
    let mut raw = Vec::with_capacity(60 + txs.len() * COMPACT_TX_SIZE);
    raw.extend_from_slice(prev_tag);
    raw.extend_from_slice(&height.to_le_bytes());
    raw.extend_from_slice(&view.to_le_bytes());
    raw.extend_from_slice(&leader_id.to_le_bytes());
    raw.extend_from_slice(&(txs.len() as u64).to_le_bytes());
    for tx in txs {
        raw.extend_from_slice(&tx.to_bytes());
    }
    domain_digest_256(b"VRNM_FAST_BLOCK_COMMIT_V3", &[&raw])
}

/// 88-byte transaction carrying 24B body + 4x16B per-validator split-verifier sender auth tags.
///
/// Wire layout (little-endian):
/// - `[0..4]`   `sender_id: u32`
/// - `[4..8]`   `recipient_id: u32`
/// - `[8..16]`  `amount: u64`
/// - `[16..24]` `page_id: u64`
/// - `[24..88]` `auth_tags: [[u8; 16]; 4]` (per-validator independent sender auth, C-26)
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct CompactTx {
    pub sender_id: u32,
    pub recipient_id: u32,
    pub amount: u64,
    pub page_id: u64,
    pub auth_tags: [[u8; 16]; FAST_NUM_VALIDATORS],
}

impl CompactTx {
    /// Construct an unsigned `CompactTx` (`auth_tags = 0`).
    /// Note: `IndexedLedger::stage_batch` strictly rejects unsigned transactions until signed
    /// with per-validator sender auth keys (`sign_with_verifier_keys` / `cluster.sign_tx`).
    #[inline(always)]
    pub const fn new(sender_id: u32, recipient_id: u32, amount: u64, page_id: u64) -> Self {
        Self {
            sender_id,
            recipient_id,
            amount,
            page_id,
            auth_tags: [[0u8; 16]; FAST_NUM_VALIDATORS],
        }
    }

    /// Construct a signed `CompactTx` authenticated independently to all 4 validators (C-26).
    pub fn new_signed(
        sender_id: u32,
        recipient_id: u32,
        amount: u64,
        page_id: u64,
        per_validator_sender_keys: &[[u8; 32]; FAST_NUM_VALIDATORS],
    ) -> Self {
        let mut tx = Self::new(sender_id, recipient_id, amount, page_id);
        tx.sign_with_verifier_keys(per_validator_sender_keys);
        tx
    }

    /// Populate all 4 per-validator independent sender authorization tags (C-26).
    pub fn sign_with_verifier_keys(
        &mut self,
        per_validator_sender_keys: &[[u8; 32]; FAST_NUM_VALIDATORS],
    ) {
        for (vid, key) in per_validator_sender_keys.iter().enumerate() {
            self.auth_tags[vid] = compute_compact_tx_validator_auth(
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
    #[inline]
    pub fn verify_validator_auth(&self, validator_id: usize, sender_verifier_key: &[u8; 32]) -> bool {
        if validator_id >= FAST_NUM_VALIDATORS {
            return false;
        }
        let expected = compute_compact_tx_validator_auth(
            validator_id as u32,
            sender_verifier_key,
            self.sender_id,
            self.recipient_id,
            self.amount,
            self.page_id,
        );
        ct_eq_16(&expected, &self.auth_tags[validator_id])
    }

    /// Zero-allocation serialization into a fixed 88-byte array.
    #[inline(always)]
    pub fn to_bytes(&self) -> [u8; COMPACT_TX_SIZE] {
        let mut out = [0u8; COMPACT_TX_SIZE];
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

    /// Zero-allocation deserialization from a fixed 88-byte array.
    #[inline(always)]
    pub fn from_bytes(b: &[u8; COMPACT_TX_SIZE]) -> Self {
        let mut auth_tags = [[0u8; 16]; FAST_NUM_VALIDATORS];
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

    /// Bijectively pack all 192 body bits of this transaction into two canonical field elements
    /// `(w0, w1)` strictly `< 2^120 < PRIME_P` for Carter-Wegman polynomial hashing.
    #[inline(always)]
    pub const fn to_field_words(&self) -> (u128, u128) {
        let w0 = (self.sender_id as u128)
            | ((self.recipient_id as u128) << 32)
            | (((self.amount & 0x00FF_FFFF_FFFF_FFFF) as u128) << 64);
        let w1 = ((self.amount >> 56) as u128) | ((self.page_id as u128) << 8);
        (w0, w1)
    }

    /// Pack all 64 bytes of `auth_tags` into eight canonical `< 2^64 < PRIME_P` field words.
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
// Information-Theoretic Carter-Wegman Keys (Short IDs & Block Seals)
// ============================================================================

/// Per-round session key `(r, s)` over `F_(2^127 - 1)` for computing 64-bit BIP-152-style
/// universal-hash transaction short IDs.
pub struct RoundShortIdKey {
    r: u128,
    s: u128,
}

impl RoundShortIdKey {
    /// Sample a fresh OS-random per-round short-ID session key with non-zero `r` (M-13).
    pub fn generate() -> Self {
        let r = random_nonzero_field_elem();
        let s = random_field_elem();
        Self { r, s }
    }

    /// Construct from raw canonical field elements with `0 < r < PRIME_P` and `s < PRIME_P` (M-13).
    pub fn from_raw(r: u128, s: u128) -> Result<Self, FastEngineError> {
        if r == 0 || r >= PRIME_P || s >= PRIME_P {
            return Err(FastEngineError::FieldElementOutOfRange);
        }
        Ok(Self { r, s })
    }

    /// Duplicate the session key for sharing across validators within the same consensus round.
    pub fn duplicate_for_round(&self) -> Self {
        Self {
            r: self.r,
            s: self.s,
        }
    }

    /// Compute the 64-bit Carter-Wegman universal-hash short ID for `tx` (binding body + auth).
    #[inline(always)]
    pub fn short_id(&self, tx: &CompactTx) -> u64 {
        let (w0, w1) = tx.to_field_words();
        let mut acc = add_mod(mul_mod(w0, self.r), w1);
        for w in tx.auth_field_words() {
            acc = add_mod(mul_mod(acc, self.r), w);
        }
        let h = add_mod(mul_mod(acc, self.r), self.s);
        h as u64
    }
}

impl Drop for RoundShortIdKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.s);
    }
}

/// Strictly single-use Carter-Wegman polynomial MAC key `(r, s)` over `F_(2^127 - 1)`.
///
/// Intentionally does NOT implement `Copy` or `Clone`; zeroizes itself via volatile writes on drop.
pub struct FastCwKey {
    r: u128,
    s: u128,
}

impl FastCwKey {
    /// Sample a fresh OS-random single-use Carter-Wegman key with `r != 0` (C-01 / M-13).
    pub fn generate() -> Self {
        let r = random_nonzero_field_elem();
        let s = random_field_elem();
        Self { r, s }
    }

    /// Construct from raw canonical field elements with `0 < r < PRIME_P` and `s < PRIME_P`.
    pub fn from_raw(r: u128, s: u128) -> Result<Self, FastEngineError> {
        if r == 0 || r >= PRIME_P || s >= PRIME_P {
            return Err(FastEngineError::FieldElementOutOfRange);
        }
        Ok(Self { r, s })
    }

    /// Generate `count` independent single-use keys in a single batched OS entropy read,
    /// guaranteeing every key satisfies `reduce(r) != 0` (C-01 / M-13).
    pub fn generate_batch(count: usize) -> Vec<Self> {
        let total_elems = count
            .checked_mul(2)
            .expect("FastCwKey batch size overflow");
        let mut elems = vec![0u128; total_elems];
        fill_random_field_elems(&mut elems);
        let mut keys = Vec::with_capacity(count);
        for pair in elems.chunks_exact(2) {
            let r = if reduce(pair[0]) == 0 {
                random_nonzero_field_elem()
            } else {
                pair[0]
            };
            keys.push(Self { r, s: pair[1] });
        }
        zeroize_u128_slice(&mut elems);
        keys
    }

    /// Generate one directed single-use key pair `(sender_key, receiver_key)` shared strictly
    /// between one leader and one specific follower (C-26: never shared with other followers!).
    pub fn generate_directed_pair() -> (Self, Self) {
        let k = Self::generate();
        let copy = Self { r: k.r, s: k.s };
        (k, copy)
    }

    /// Consume this single-use key to seal `prev_tag || height || view || leader_id || len || txs`
    /// with trailing `* r` before `+ s` so every message word (including the last) is blinded by `r`
    /// (C-01, H-23: binds all 32 bytes of the 256-bit `prev_tag`).
    pub fn seal_batch_consume(
        self,
        prev_tag: &[u8; 32],
        height: u64,
        view: u64,
        leader_id: u32,
        txs: &[CompactTx],
    ) -> [u8; 16] {
        let mut r = self.r;
        let mut s = self.s;
        // Drop consumes and zeroizes `self.r` and `self.s`.
        drop(self);

        let mut acc = 0u128;
        for chunk in prev_tag.chunks_exact(8) {
            let w = u64::from_le_bytes(chunk.try_into().unwrap()) as u128;
            acc = add_mod(mul_mod(acc, r), w);
        }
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

        // C-01: Mandatory trailing `* r` before adding `s` prevents zero-key last-word forgery!
        let tag = add_mod(mul_mod(acc, r), s);
        zeroize_u128(&mut r);
        zeroize_u128(&mut acc);
        zeroize_u128(&mut s);
        tag.to_le_bytes()
    }

    /// Consume this single-use key to authenticate a fixed 56-byte vote frame header + ciphertext
    /// with mandatory trailing `* r` before `+ s` (C-01).
    fn mac_vote_consume(
        self,
        slot_id: u64,
        from: u32,
        to: u32,
        ct: &[u8; FAST_VOTE_PAYLOAD_LEN],
    ) -> [u8; 16] {
        let mut r = self.r;
        let mut s = self.s;
        drop(self);

        let hdr_lo = slot_id as u128;
        let hdr_hi = (from as u128) | ((to as u128) << 32);

        let mut acc = add_mod(mul_mod(hdr_lo, r), hdr_hi);
        // 56 bytes = 7 x 8-byte words (< 2^64 < PRIME_P).
        for chunk in ct.chunks_exact(8) {
            let w = u64::from_le_bytes(chunk.try_into().unwrap()) as u128;
            acc = add_mod(mul_mod(acc, r), w);
        }
        // C-01: Mandatory trailing `* r` prevents zero-key ciphertext-malleability MAC forgery!
        let tag = add_mod(mul_mod(acc, r), s);
        zeroize_u128(&mut r);
        zeroize_u128(&mut acc);
        zeroize_u128(&mut s);
        tag.to_le_bytes()
    }
}

impl Drop for FastCwKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.s);
    }
}

// ============================================================================
// 2. Bitcoin Core BIP-152-Inspired Compact Batch Relay (`FastMempool` & `CompactBatchProposal`)
// ============================================================================

/// Bitcoin Core BIP-152-inspired compact block proposal transmitting 8-byte universal-hash
/// `short_ids` instead of 88-byte full [`CompactTx`] entries (~11x wire bandwidth reduction on
/// mempool hits for signed transactions; 24B body + 64B split-verifier sender auth).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompactBatchProposal {
    pub height: u64,
    pub view: u64,
    pub leader_id: u32,
    pub prev_tag: [u8; 32],
    pub block_tag: [u8; 32],
    /// 8-byte per-round Carter-Wegman short IDs in canonical batch order.
    pub short_ids: Vec<u64>,
    /// Optional pre-filled transactions `(batch_index, tx)` for txs unlikely to be in peer mempools.
    pub prefilled_txs: Vec<(u32, CompactTx)>,
}

impl CompactBatchProposal {
    /// Total number of transactions represented by this compact proposal.
    #[inline]
    pub fn tx_count(&self) -> usize {
        self.short_ids.len().saturating_add(self.prefilled_txs.len())
    }

    /// Exact wire byte length of this compact batch proposal.
    #[inline]
    pub fn wire_bytes(&self) -> usize {
        COMPACT_HEADER_SIZE
            .saturating_add(4)
            .saturating_add(self.short_ids.len().saturating_mul(8))
            .saturating_add(
                self.prefilled_txs
                    .len()
                    .saturating_mul(4 + COMPACT_TX_SIZE),
            )
    }

    /// Wire byte length of the equivalent full (non-compact) batch of [`CompactTx`] entries.
    #[inline]
    pub const fn full_block_wire_bytes(tx_count: usize) -> usize {
        COMPACT_HEADER_SIZE.saturating_add(tx_count.saturating_mul(COMPACT_TX_SIZE))
    }

    /// Bandwidth reduction factor (`full_wire_bytes / compact_wire_bytes`).
    #[inline]
    pub fn bandwidth_ratio(&self) -> f64 {
        let full = Self::full_block_wire_bytes(self.tx_count()) as f64;
        let compact = self.wire_bytes() as f64;
        if compact == 0.0 { 1.0 } else { full / compact }
    }

    /// Serialize the compact proposal to a tight binary wire buffer.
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

    /// Deserialize a compact proposal from wire bytes.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, FastEngineError> {
        if bytes.len() < COMPACT_HEADER_SIZE + 4 {
            return Err(FastEngineError::InvalidEncoding("compact proposal header truncated"));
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
            .ok_or(FastEngineError::InvalidEncoding(
                "compact proposal short_ids length overflow",
            ))?;
        let prefilled_bytes = prefilled_count
            .checked_mul(4 + COMPACT_TX_SIZE)
            .ok_or(FastEngineError::InvalidEncoding(
                "compact proposal prefilled length overflow",
            ))?;
        let expected_len = (COMPACT_HEADER_SIZE + 4)
            .checked_add(short_bytes)
            .and_then(|v| v.checked_add(prefilled_bytes))
            .ok_or(FastEngineError::InvalidEncoding(
                "compact proposal total length overflow",
            ))?;
        if bytes.len() != expected_len {
            return Err(FastEngineError::InvalidEncoding("compact proposal length mismatch"));
        }

        let mut offset = COMPACT_HEADER_SIZE + 4;
        let mut short_ids = Vec::with_capacity(short_count);
        for _ in 0..short_count {
            short_ids.push(u64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap()));
            offset += 8;
        }

        let mut prefilled_txs = Vec::with_capacity(prefilled_count);
        for _ in 0..prefilled_count {
            let idx = u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap());
            offset += 4;
            let raw: &[u8; COMPACT_TX_SIZE] = bytes[offset..offset + COMPACT_TX_SIZE]
                .try_into()
                .unwrap();
            prefilled_txs.push((idx, CompactTx::from_bytes(raw)));
            offset += COMPACT_TX_SIZE;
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

/// Collision-safe mempool bucket storing contiguous transactions alongside their monotonic
/// admission sequence numbers so stale FIFO queue entries can never evict newly inserted
/// transactions sharing a recycled short ID (`L-03`).
#[derive(Default)]
struct FastMempoolBucket {
    txs: Vec<CompactTx>,
    seqs: Vec<u64>,
}

/// High-speed bounded, collision-safe mempool supporting BIP-152-style compact batch relay
/// using per-round Carter-Wegman universal-hash 64-bit short IDs with validator-local sender
/// authentication and bounded FIFO eviction (M-13).
pub struct FastMempool {
    round_key: RoundShortIdKey,
    by_short_id: HashMap<u64, FastMempoolBucket>,
    fifo_order: VecDeque<(u64, u64)>,
    next_admission_seq: u64,
    total_txs: usize,
    max_txs: usize,
    evict_oldest_on_full: bool,
    /// Optional validator-local `(verifier_id, sender_auth_keys)` enforcing authenticated admission (M-13).
    validator_auth: Option<(usize, Vec<[u8; 32]>)>,
}

impl Drop for FastMempool {
    fn drop(&mut self) {
        if let Some((_, ref mut keys)) = self.validator_auth {
            for k in keys.iter_mut() {
                zeroize_slice(k);
            }
        }
    }
}

impl FastMempool {
    /// Create a new mempool indexed under `round_key` with default `MAX_FAST_MEMPOOL_TXS` cap.
    pub fn new(round_key: RoundShortIdKey) -> Self {
        Self {
            round_key,
            by_short_id: HashMap::new(),
            fifo_order: VecDeque::new(),
            next_admission_seq: 0,
            total_txs: 0,
            max_txs: MAX_FAST_MEMPOOL_TXS,
            evict_oldest_on_full: false,
            validator_auth: None,
        }
    }

    /// Create an authenticated validator-local mempool enforcing `tx.verify_validator_auth` on
    /// every admission (`insert`, `insert_batch`, and `patch_missing_txs`) (M-13).
    pub fn new_authenticated(
        round_key: RoundShortIdKey,
        max_txs: usize,
        verifier_id: usize,
        sender_auth_keys: Vec<[u8; 32]>,
    ) -> Result<Self, FastEngineError> {
        if verifier_id >= FAST_NUM_VALIDATORS {
            return Err(FastEngineError::InvalidParameters(
                "verifier_id out of range",
            ));
        }
        let cap = max_txs.max(1).min(MAX_FAST_MEMPOOL_TXS);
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

    /// Create a new mempool pre-sized for `capacity` pending transactions (capped at `MAX_FAST_MEMPOOL_TXS`).
    pub fn with_capacity(round_key: RoundShortIdKey, capacity: usize) -> Self {
        let cap = capacity.min(MAX_FAST_MEMPOOL_TXS);
        Self {
            round_key,
            by_short_id: HashMap::with_capacity(cap),
            fifo_order: VecDeque::with_capacity(cap.min(4096)),
            next_admission_seq: 0,
            total_txs: 0,
            max_txs: MAX_FAST_MEMPOOL_TXS,
            evict_oldest_on_full: false,
            validator_auth: None,
        }
    }

    /// Create a new mempool with an explicit maximum pending transaction cap (M-13).
    pub fn with_max_txs(round_key: RoundShortIdKey, max_txs: usize) -> Self {
        let cap = max_txs.max(1).min(MAX_FAST_MEMPOOL_TXS);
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

    /// Number of pending transactions currently indexed in the mempool.
    #[inline]
    pub fn len(&self) -> usize {
        self.total_txs
    }

    /// Whether the mempool is empty.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.total_txs == 0
    }

    /// Compute the current round's 64-bit universal-hash short ID for `tx`.
    #[inline(always)]
    pub fn compute_short_id(&self, tx: &CompactTx) -> u64 {
        self.round_key.short_id(tx)
    }

    fn validate_tx_for_admission(
        &self,
        index: usize,
        tx: &CompactTx,
        explicit_auth: Option<(usize, &[[u8; 32]])>,
    ) -> Result<(), FastEngineError> {
        if tx.amount == 0 {
            return Err(FastEngineError::InvalidTx {
                index,
                reason: "zero transfer amount",
            });
        }
        if tx.sender_id == tx.recipient_id {
            return Err(FastEngineError::InvalidTx {
                index,
                reason: "self-transfer forbidden",
            });
        }
        if tx.page_id == 0 {
            return Err(FastEngineError::InvalidTx {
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
            if verifier_id >= FAST_NUM_VALIDATORS {
                return Err(FastEngineError::InvalidParameters(
                    "verifier_id out of range",
                ));
            }
            let s = tx.sender_id as usize;
            let r = tx.recipient_id as usize;
            if s >= keys.len() {
                return Err(FastEngineError::AccountOutOfRange {
                    account_id: tx.sender_id,
                    max_accounts: keys.len(),
                });
            }
            if r >= keys.len() {
                return Err(FastEngineError::AccountOutOfRange {
                    account_id: tx.recipient_id,
                    max_accounts: keys.len(),
                });
            }
            if !tx.verify_validator_auth(verifier_id, &keys[s]) {
                return Err(FastEngineError::InvalidTx {
                    index,
                    reason: "invalid per-sender authorization",
                });
            }
        }
        Ok(())
    }

    fn validate_batch_admission(
        &self,
        txs: &[CompactTx],
        explicit_auth: Option<(usize, &[[u8; 32]])>,
    ) -> Result<Vec<u64>, FastEngineError> {
        let mut sids = Vec::with_capacity(txs.len());
        let mut seen_first: HashMap<u64, usize> = HashMap::with_capacity(txs.len());
        let mut seen_extra: HashMap<u64, Vec<usize>> = HashMap::new();
        let mut new_count = 0usize;
        for (i, tx) in txs.iter().enumerate() {
            self.validate_tx_for_admission(i, tx, explicit_auth)?;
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
                extra.push(i);
                1 + extra.len()
            } else {
                seen_first.insert(sid, i);
                1
            };
            if existing_len.saturating_add(pending_for_sid) > MAX_SHORT_ID_BUCKET_DEPTH {
                return Err(FastEngineError::InvalidParameters(
                    "fast mempool short-ID collision bucket full",
                ));
            }
            new_count += 1;
        }
        if !self.evict_oldest_on_full && self.total_txs.saturating_add(new_count) > self.max_txs {
            return Err(FastEngineError::InvalidParameters(
                "fast mempool capacity exceeded",
            ));
        }
        Ok(sids)
    }

    fn insert_bucketed(&mut self, sid: u64, tx: CompactTx) -> Result<(), FastEngineError> {
        if let Some(bucket) = self.by_short_id.get(&sid)
            && bucket.txs.contains(&tx)
        {
            return Ok(());
        }
        if self.total_txs >= self.max_txs {
            if self.evict_oldest_on_full && self.evict_oldest(1) > 0 {
                // Freed one slot via bounded FIFO eviction.
            } else {
                return Err(FastEngineError::InvalidParameters(
                    "fast mempool capacity exceeded",
                ));
            }
        }
        let bucket = self.by_short_id.entry(sid).or_default();
        if bucket.txs.len() >= MAX_SHORT_ID_BUCKET_DEPTH {
            return Err(FastEngineError::InvalidParameters(
                "fast mempool short-ID collision bucket full",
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

    /// Admit and index a single transaction in O(1), returning its 64-bit short ID.
    /// Enforces `max_txs` capacity cap, collision-safe bucketing, and (when configured)
    /// validator-local sender authentication (M-13).
    #[inline]
    pub fn insert(&mut self, tx: CompactTx) -> Result<u64, FastEngineError> {
        self.validate_tx_for_admission(0, &tx, None)?;
        let sid = self.round_key.short_id(&tx);
        self.insert_bucketed(sid, tx)?;
        Ok(sid)
    }

    /// Admit and index a single transaction after verifying validator-local sender auth (M-13).
    pub fn insert_authenticated(
        &mut self,
        tx: CompactTx,
        verifier_id: usize,
        sender_auth_keys: &[[u8; 32]],
    ) -> Result<u64, FastEngineError> {
        self.validate_tx_for_admission(0, &tx, Some((verifier_id, sender_auth_keys)))?;
        let sid = self.round_key.short_id(&tx);
        self.insert_bucketed(sid, tx)?;
        Ok(sid)
    }

    /// Admit and index a slice of transactions in O(N), returning their 64-bit short IDs.
    pub fn insert_batch(&mut self, txs: &[CompactTx]) -> Result<Vec<u64>, FastEngineError> {
        let sids = self.validate_batch_admission(txs, None)?;
        let reserve_n = txs.len().min(self.max_txs.saturating_sub(self.total_txs));
        self.by_short_id.reserve(reserve_n);
        for (&tx, &sid) in txs.iter().zip(sids.iter()) {
            self.insert_bucketed(sid, tx)?;
        }
        Ok(sids)
    }

    /// Admit and index a slice of transactions after verifying validator-local sender auth (M-13, L-02).
    pub fn insert_batch_authenticated(
        &mut self,
        txs: &[CompactTx],
        verifier_id: usize,
        sender_auth_keys: &[[u8; 32]],
    ) -> Result<Vec<u64>, FastEngineError> {
        let sids = self.validate_batch_admission(txs, Some((verifier_id, sender_auth_keys)))?;
        let reserve_n = txs.len().min(self.max_txs.saturating_sub(self.total_txs));
        self.by_short_id.reserve(reserve_n);
        for (&tx, &sid) in txs.iter().zip(sids.iter()) {
            self.insert_bucketed(sid, tx)?;
        }
        Ok(sids)
    }

    /// O(1) lookup by 64-bit short ID. Returns `Some(tx)` only when unambiguous (bucket len == 1),
    /// preventing silent corruption on 64-bit short-ID collisions (M-13).
    #[inline(always)]
    pub fn get(&self, short_id: u64) -> Option<CompactTx> {
        let bucket = self.by_short_id.get(&short_id)?;
        if bucket.txs.len() == 1 {
            Some(bucket.txs[0])
        } else {
            None
        }
    }

    /// Read all transactions sharing `short_id` (for collision inspection).
    #[inline]
    pub fn get_bucket(&self, short_id: u64) -> Option<&[CompactTx]> {
        self.by_short_id
            .get(&short_id)
            .map(|b| b.txs.as_slice())
    }

    /// Rotate to a fresh per-round Carter-Wegman session key, re-indexing all remaining
    /// mempool transactions in O(M) without losing colliding entries.
    pub fn rotate_round_key(&mut self, new_key: RoundShortIdKey) {
        let mut old_map = std::mem::take(&mut self.by_short_id);
        let old_fifo = std::mem::take(&mut self.fifo_order);
        let mut next_map: HashMap<u64, FastMempoolBucket> = HashMap::with_capacity(old_map.len());
        let mut next_fifo: VecDeque<(u64, u64)> = VecDeque::with_capacity(self.total_txs);
        let mut count = 0usize;
        for (old_seq, old_sid) in old_fifo {
            if let Some(bucket) = old_map.get_mut(&old_sid)
                && let Some(pos) = bucket.seqs.iter().position(|&s| s == old_seq)
            {
                let tx = bucket.txs.remove(pos);
                bucket.seqs.remove(pos);
                let new_sid = new_key.short_id(&tx);
                let dst = next_map.entry(new_sid).or_default();
                if !dst.txs.contains(&tx) && dst.txs.len() < MAX_SHORT_ID_BUCKET_DEPTH {
                    let seq = self.next_admission_seq;
                    self.next_admission_seq = self.next_admission_seq.wrapping_add(1);
                    dst.txs.push(tx);
                    dst.seqs.push(seq);
                    next_fifo.push_back((seq, new_sid));
                    count += 1;
                }
            }
        }
        self.round_key = new_key;
        self.by_short_id = next_map;
        self.fifo_order = next_fifo;
        self.total_txs = count;
    }

    /// Evict committed transactions by their short IDs after block finalization.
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

    /// Build a [`CompactBatchProposal`] with a full 256-bit `SHA3-256` `block_tag` (H-23)
    /// alongside a directed single-use Carter-Wegman seal tag (binding `leader_id`, C-01).
    pub fn build_compact_proposal(
        &self,
        height: u64,
        view: u64,
        leader_id: u32,
        prev_tag: [u8; 32],
        txs: &[CompactTx],
        seal_key: FastCwKey,
    ) -> (CompactBatchProposal, [u8; 16]) {
        let block_tag = compute_fast_public_block_tag(&prev_tag, height, view, leader_id, txs);
        let cw_seal = seal_key.seal_batch_consume(&prev_tag, height, view, leader_id, txs);
        let mut short_ids = Vec::with_capacity(txs.len());
        for tx in txs {
            short_ids.push(self.round_key.short_id(tx));
        }
        (
            CompactBatchProposal {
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

    /// Reconstruct a full transaction batch in O(N) from a [`CompactBatchProposal`].
    ///
    /// Returns `Ok(())` when every short ID resolves unambiguously in the local mempool, or
    /// `Err(missing_indices)` listing the exact batch slots requiring a BIP-152 `getblocktxn`
    /// round-trip (including any 64-bit short-ID collision bucket with `len > 1`, M-13).
    pub fn reconstruct_batch(
        &self,
        proposal: &CompactBatchProposal,
        out: &mut Vec<CompactTx>,
    ) -> Result<(), Vec<usize>> {
        let Some(total) = proposal
            .short_ids
            .len()
            .checked_add(proposal.prefilled_txs.len())
        else {
            return Err(vec![usize::MAX]);
        };
        out.clear();
        out.reserve(total);

        if proposal.prefilled_txs.is_empty() {
            let mut missing = Vec::new();
            for (idx, &sid) in proposal.short_ids.iter().enumerate() {
                if let Some(tx) = self.get(sid) {
                    out.push(tx);
                } else {
                    missing.push(idx);
                    out.push(CompactTx::new(0, 0, 0, 0));
                }
            }
            if missing.is_empty() {
                Ok(())
            } else {
                Err(missing)
            }
        } else {
            // Merge prefilled transactions at their exact target indices with short_ids.
            let mut slots: Vec<Option<CompactTx>> = vec![None; total];
            for &(idx, tx) in &proposal.prefilled_txs {
                let i = idx as usize;
                if i >= total || slots[i].is_some() {
                    return Err(vec![i]);
                }
                slots[i] = Some(tx);
            }
            let mut sid_iter = proposal.short_ids.iter();
            let mut missing = Vec::new();
            for (idx, slot) in slots.iter_mut().enumerate() {
                if slot.is_some() {
                    continue;
                }
                if let Some(&sid) = sid_iter.next() {
                    if let Some(tx) = self.get(sid) {
                        *slot = Some(tx);
                    } else {
                        missing.push(idx);
                    }
                } else {
                    missing.push(idx);
                }
            }
            for slot in slots {
                out.push(slot.unwrap_or(CompactTx::new(0, 0, 0, 0)));
            }
            if !missing.is_empty() {
                return Err(missing);
            }
            Ok(())
        }
    }

    /// Map a batch slot index from [`reconstruct_batch`] to its corresponding `short_id` in
    /// `proposal.short_ids`, accounting for any `prefilled_txs` placed before `batch_idx` (M-13).
    pub fn short_id_for_missing_batch_index(
        proposal: &CompactBatchProposal,
        batch_idx: usize,
    ) -> Option<u64> {
        let prefilled_before = proposal
            .prefilled_txs
            .iter()
            .filter(|&&(pidx, _)| (pidx as usize) < batch_idx)
            .count();
        let is_prefilled = proposal
            .prefilled_txs
            .iter()
            .any(|&(pidx, _)| (pidx as usize) == batch_idx);
        if is_prefilled {
            return None;
        }
        let sid_pos = batch_idx.checked_sub(prefilled_before)?;
        proposal.short_ids.get(sid_pos).copied()
    }

    /// Complete batch reconstruction by patching missing indices fetched via `blocktxn` fallback
    /// after validating structural and (if configured) per-sender auth invariants (M-13).
    pub fn patch_missing_txs(
        &mut self,
        buf: &mut [CompactTx],
        fetched: &[(usize, CompactTx)],
    ) -> Result<(), FastEngineError> {
        for &(idx, ref tx) in fetched {
            if idx >= buf.len() {
                return Err(FastEngineError::InvalidParameters(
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

// ============================================================================
// 3. O(1) Flat `IndexedLedger` (Bitcoin Core CCoinsViewCache + Solana Flat Arrays)
// ============================================================================

/// O(1) flat indexed ledger state with per-validator independent sender authorization keys (C-26).
#[derive(Clone)]
pub struct IndexedLedger {
    pub height: u64,
    pub tip_tag: [u8; 32],
    verifier_id: usize,
    balances: Vec<u64>,
    last_page_id: Vec<u64>,
    /// Per-account verifier secret held strictly by this validator (`verifier_id`).
    sender_auth_keys: Vec<[u8; 32]>,
    /// Reusable LIFO undo log `(account_id, prev_balance, prev_page_id)` for atomic rollback.
    undo_log: Vec<(u32, u64, u64)>,
    /// Target height of the currently staged uncommitted batch, if any (L-04).
    staged_height: Option<u64>,
}

impl fmt::Debug for IndexedLedger {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("IndexedLedger")
            .field("height", &self.height)
            .field("tip_tag", &self.tip_tag)
            .field("verifier_id", &self.verifier_id)
            .field("num_accounts", &self.balances.len())
            .field("sender_auth_keys", &"<REDACTED>")
            .finish()
    }
}

impl Drop for IndexedLedger {
    fn drop(&mut self) {
        for k in self.sender_auth_keys.iter_mut() {
            zeroize_slice(k);
        }
    }
}

impl IndexedLedger {
    /// Initialize a standalone flat indexed ledger (validator 0) with fresh OS-random per-account
    /// sender auth keys.
    pub fn new(initial_balances: Vec<u64>) -> Self {
        let n = initial_balances.len();
        let mut keys = vec![[0u8; 32]; n];
        let mut raw = vec![0u8; n.saturating_mul(32)];
        if !raw.is_empty() {
            fill_os_random(&mut raw);
            for (i, k) in keys.iter_mut().enumerate() {
                k.copy_from_slice(&raw[i * 32..(i + 1) * 32]);
            }
            zeroize_slice(&mut raw);
        }
        Self::new_for_validator(0, initial_balances, keys)
    }

    /// Initialize a validator-isolated flat indexed ledger with this validator's independent
    /// per-account sender verifier keys (C-26).
    pub fn new_for_validator(
        verifier_id: usize,
        initial_balances: Vec<u64>,
        sender_auth_keys: Vec<[u8; 32]>,
    ) -> Self {
        assert!(
            verifier_id < FAST_NUM_VALIDATORS,
            "verifier_id out of range"
        );
        assert_eq!(
            initial_balances.len(),
            sender_auth_keys.len(),
            "sender_auth_keys length must match initial_balances"
        );
        let n = initial_balances.len();
        Self {
            height: 0,
            tip_tag: FAST_GENESIS_TAG,
            verifier_id,
            balances: initial_balances,
            last_page_id: vec![0u64; n],
            sender_auth_keys,
            undo_log: Vec::with_capacity(4096),
            staged_height: None,
        }
    }

    /// Sign `tx` for this ledger's `verifier_id` (helper for single-ledger tests).
    pub fn sign_tx_for_self(&self, tx: &mut CompactTx) -> Result<(), FastEngineError> {
        let s = tx.sender_id as usize;
        let key = self
            .sender_auth_keys
            .get(s)
            .ok_or(FastEngineError::AccountOutOfRange {
                account_id: tx.sender_id,
                max_accounts: self.balances.len(),
            })?;
        tx.auth_tags[self.verifier_id] = compute_compact_tx_validator_auth(
            self.verifier_id as u32,
            key,
            tx.sender_id,
            tx.recipient_id,
            tx.amount,
            tx.page_id,
        );
        Ok(())
    }

    /// Total number of accounts allocated in the flat table.
    #[inline(always)]
    pub fn num_accounts(&self) -> usize {
        self.balances.len()
    }

    /// O(1) balance lookup for `account_id`.
    #[inline(always)]
    pub fn balance_of(&self, account_id: u32) -> u64 {
        self.balances.get(account_id as usize).copied().unwrap_or(0)
    }

    /// O(1) last committed monotonic OTP `page_id` for `account_id`.
    #[inline(always)]
    pub fn last_page_of(&self, account_id: u32) -> u64 {
        self.last_page_id
            .get(account_id as usize)
            .copied()
            .unwrap_or(0)
    }

    /// Contiguous read-only slice of all balances (useful for state root / equality checks).
    #[inline]
    pub fn balances(&self) -> &[u64] {
        &self.balances
    }

    /// Roll back every speculative mutation recorded in `self.undo_log` in exact reverse LIFO order.
    #[inline]
    fn rollback_undo_log(&mut self) {
        for &(acct, old_bal, old_page) in self.undo_log.iter().rev() {
            let idx = acct as usize;
            self.balances[idx] = old_bal;
            self.last_page_id[idx] = old_page;
        }
        self.undo_log.clear();
        self.staged_height = None;
    }

    /// Speculatively execute a batch in-place, rolling back automatically via the undo log if ANY
    /// transaction fails validation. Leaves mutations staged in `self.undo_log` on success so the
    /// caller can either [`commit_staged`] or [`abort_staged`] in O(1) / O(batch_len).
    pub fn stage_batch(
        &mut self,
        height: u64,
        prev_tag: &[u8; 32],
        txs: &[CompactTx],
    ) -> Result<(), FastEngineError> {
        if self.staged_height.is_some() || !self.undo_log.is_empty() {
            return Err(FastEngineError::InvalidParameters(
                "cannot stage_batch while a previous staged batch is still uncommitted",
            ));
        }
        let expected_height = self
            .height
            .checked_add(1)
            .ok_or(FastEngineError::ChainLinkMismatch {
                expected_height: u64::MAX,
                got_height: height,
            })?;
        if height != expected_height || !ct_eq_32(prev_tag, &self.tip_tag) {
            return Err(FastEngineError::ChainLinkMismatch {
                expected_height,
                got_height: height,
            });
        }

        let max_accounts = self.balances.len();
        self.undo_log.clear();
        let needed_cap = txs.len().checked_mul(2).ok_or(
            FastEngineError::InvalidParameters("batch too large for undo log"),
        )?;
        if self.undo_log.capacity() < needed_cap {
            self.undo_log.reserve(needed_cap - self.undo_log.len());
        }

        for (index, tx) in txs.iter().enumerate() {
            if tx.amount == 0 {
                self.rollback_undo_log();
                return Err(FastEngineError::InvalidTx {
                    index,
                    reason: "zero transfer amount",
                });
            }
            if tx.sender_id == tx.recipient_id {
                self.rollback_undo_log();
                return Err(FastEngineError::InvalidTx {
                    index,
                    reason: "self-transfer forbidden",
                });
            }
            let s = tx.sender_id as usize;
            let r = tx.recipient_id as usize;
            if s >= max_accounts {
                self.rollback_undo_log();
                return Err(FastEngineError::AccountOutOfRange {
                    account_id: tx.sender_id,
                    max_accounts,
                });
            }
            if r >= max_accounts {
                self.rollback_undo_log();
                return Err(FastEngineError::AccountOutOfRange {
                    account_id: tx.recipient_id,
                    max_accounts,
                });
            }

            // C-26: Strictly verify per-sender independent authorization BEFORE state checks/mutation!
            if !tx.verify_validator_auth(self.verifier_id, &self.sender_auth_keys[s]) {
                self.rollback_undo_log();
                return Err(FastEngineError::InvalidTx {
                    index,
                    reason: "invalid per-sender authorization",
                });
            }

            let old_s_page = self.last_page_id[s];
            if tx.page_id <= old_s_page {
                self.rollback_undo_log();
                return Err(FastEngineError::InvalidTx {
                    index,
                    reason: "non-monotonic or replayed page_id",
                });
            }

            let old_s_bal = self.balances[s];
            if old_s_bal < tx.amount {
                self.rollback_undo_log();
                return Err(FastEngineError::InvalidTx {
                    index,
                    reason: "insufficient balance",
                });
            }

            let old_r_bal = self.balances[r];
            let Some(new_r_bal) = old_r_bal.checked_add(tx.amount) else {
                self.rollback_undo_log();
                return Err(FastEngineError::InvalidTx {
                    index,
                    reason: "recipient balance overflow",
                });
            };
            let old_r_page = self.last_page_id[r];

            self.undo_log.push((tx.sender_id, old_s_bal, old_s_page));
            self.undo_log.push((tx.recipient_id, old_r_bal, old_r_page));

            self.balances[s] = old_s_bal - tx.amount;
            self.last_page_id[s] = tx.page_id;
            self.balances[r] = new_r_bal;
        }

        self.staged_height = Some(height);
        Ok(())
    }

    /// Finalize the currently staged batch in O(1), advancing `height` and `tip_tag` (L-04).
    #[inline]
    pub fn commit_staged(
        &mut self,
        height: u64,
        block_tag: [u8; 32],
    ) -> Result<(), FastEngineError> {
        let expected_height = self
            .height
            .checked_add(1)
            .ok_or(FastEngineError::ChainLinkMismatch {
                expected_height: u64::MAX,
                got_height: height,
            })?;
        if self.staged_height != Some(height) {
            return Err(FastEngineError::InvalidParameters(
                "cannot commit_staged without a matching staged batch",
            ));
        }
        if height != expected_height {
            return Err(FastEngineError::ChainLinkMismatch {
                expected_height,
                got_height: height,
            });
        }
        self.height = height;
        self.tip_tag = block_tag;
        self.undo_log.clear();
        self.staged_height = None;
        Ok(())
    }

    /// Abort the currently staged batch, restoring exact pre-batch state.
    #[inline]
    pub fn abort_staged(&mut self) {
        self.rollback_undo_log();
    }

    /// Atomically validate and commit a batch in a single zero-allocation pass.
    pub fn apply_batch_atomic(
        &mut self,
        height: u64,
        prev_tag: &[u8; 32],
        block_tag: [u8; 32],
        txs: &[CompactTx],
    ) -> Result<(), FastEngineError> {
        self.stage_batch(height, prev_tag, txs)?;
        self.commit_staged(height, block_tag)?;
        Ok(())
    }
}

// ============================================================================
// 4. Parallel 4-Validator 2-Phase Batched BFT (`FastExpressCluster`)
// ============================================================================

/// Fixed-size vote OTP pad automatically zeroized with volatile writes on drop.
struct FastOtpPad([u8; FAST_VOTE_PAYLOAD_LEN]);

impl Drop for FastOtpPad {
    fn drop(&mut self) {
        zeroize_slice(&mut self.0);
    }
}

/// O(1) pairwise single-use OTP + Carter-Wegman slot for fast BFT vote frames.
/// Both `otp_pad` and `cw_key` zeroize themselves automatically on drop.
struct FastLinkSlot {
    otp_pad: FastOtpPad,
    cw_key: FastCwKey,
}

/// Flat contiguous O(1) single-use pairwise OTP+CW deck with O(1) prefix draining (M-14).
struct FastLinkDeck {
    slots: VecDeque<Option<FastLinkSlot>>,
    base_slot_id: u64,
    next_send_idx: u64,
}

impl FastLinkDeck {
    fn create_pair(count: usize) -> (Self, Self) {
        let mut out_deck = Self {
            slots: VecDeque::with_capacity(count),
            base_slot_id: 0,
            next_send_idx: 0,
        };
        let mut in_deck = Self {
            slots: VecDeque::with_capacity(count),
            base_slot_id: 0,
            next_send_idx: 0,
        };
        Self::replenish_pair(&mut out_deck, &mut in_deck, count);
        (out_deck, in_deck)
    }

    /// Replenish a directed pairwise OTP+CW vote deck pair with `extra` fresh single-use slots
    /// (H-07: prevents vote deck exhaustion across > 4 view changes).
    fn replenish_pair(out_deck: &mut Self, in_deck: &mut Self, extra: usize) {
        if extra == 0 {
            return;
        }
        let pad_bytes = extra
            .checked_mul(FAST_VOTE_PAYLOAD_LEN)
            .expect("FastLinkDeck pad buffer overflow");
        let mut pads = vec![0u8; pad_bytes];
        fill_os_random(&mut pads);

        out_deck.slots.reserve(extra);
        in_deck.slots.reserve(extra);
        for i in 0..extra {
            let (cw_a, cw_b) = FastCwKey::generate_directed_pair();
            let mut pad = [0u8; FAST_VOTE_PAYLOAD_LEN];
            pad.copy_from_slice(
                &pads[i * FAST_VOTE_PAYLOAD_LEN..(i + 1) * FAST_VOTE_PAYLOAD_LEN],
            );
            out_deck.slots.push_back(Some(FastLinkSlot {
                otp_pad: FastOtpPad(pad),
                cw_key: cw_a,
            }));
            in_deck.slots.push_back(Some(FastLinkSlot {
                otp_pad: FastOtpPad(pad),
                cw_key: cw_b,
            }));
            zeroize_slice(&mut pad);
        }
        zeroize_slice(&mut pads);
    }

    #[inline]
    fn drain_consumed_prefix(&mut self) {
        while matches!(self.slots.front(), Some(None)) {
            self.slots.pop_front();
            self.base_slot_id = self.base_slot_id.saturating_add(1);
        }
    }

    #[inline]
    fn remaining_send_slots(&self) -> usize {
        let end_id = self.base_slot_id.saturating_add(self.slots.len() as u64);
        usize::try_from(end_id.saturating_sub(self.next_send_idx)).unwrap_or(usize::MAX)
    }

    fn seal_vote(
        &mut self,
        from: u32,
        to: u32,
        payload: &[u8; FAST_VOTE_PAYLOAD_LEN],
    ) -> Result<FastVoteFrame, FastEngineError> {
        let idx = self.next_send_idx;
        let next_idx = idx
            .checked_add(1)
            .ok_or(FastEngineError::OtpDeckExhausted)?;
        let rel = idx
            .checked_sub(self.base_slot_id)
            .and_then(|v| usize::try_from(v).ok())
            .ok_or(FastEngineError::OtpDeckExhausted)?;
        let slot = self
            .slots
            .get_mut(rel)
            .and_then(Option::take)
            .ok_or(FastEngineError::OtpDeckExhausted)?;
        self.next_send_idx = next_idx;
        self.drain_consumed_prefix();

        let FastLinkSlot { otp_pad, cw_key } = slot;
        let mut ct = [0u8; FAST_VOTE_PAYLOAD_LEN];
        for i in 0..FAST_VOTE_PAYLOAD_LEN {
            ct[i] = payload[i] ^ otp_pad.0[i];
        }
        drop(otp_pad);

        let tag = cw_key.mac_vote_consume(idx, from, to, &ct);
        Ok(FastVoteFrame {
            slot_id: idx,
            from,
            to,
            ciphertext: ct,
            tag,
        })
    }

    fn open_vote(
        &mut self,
        frame: &FastVoteFrame,
        expected_from: u32,
        expected_to: u32,
    ) -> Result<[u8; FAST_VOTE_PAYLOAD_LEN], FastEngineError> {
        if frame.from != expected_from || frame.to != expected_to {
            return Err(FastEngineError::InvalidEncoding("vote endpoint mismatch"));
        }
        let rel = frame
            .slot_id
            .checked_sub(self.base_slot_id)
            .and_then(|v| usize::try_from(v).ok())
            .ok_or(FastEngineError::OtpDeckExhausted)?;
        let slot = self
            .slots
            .get_mut(rel)
            .and_then(Option::take)
            .ok_or(FastEngineError::OtpDeckExhausted)?;

        let FastLinkSlot { otp_pad, cw_key } = slot;
        let computed = cw_key.mac_vote_consume(frame.slot_id, frame.from, frame.to, &frame.ciphertext);
        if !ct_eq_16(&computed, &frame.tag) {
            drop(otp_pad);
            self.drain_consumed_prefix();
            return Err(FastEngineError::InvalidMac);
        }

        // M-07: Strictly after Carter-Wegman MAC verification succeeds, drop and zeroize any
        // skipped prior slots in `0..rel` before draining the prefix so unconsumed skipped votes
        // can never jam prefix draining or retain secret OTP/CW keys forever.
        for skipped in 0..rel {
            drop(self.slots[skipped].take());
        }
        self.drain_consumed_prefix();

        let mut pt = [0u8; FAST_VOTE_PAYLOAD_LEN];
        for i in 0..FAST_VOTE_PAYLOAD_LEN {
            pt[i] = frame.ciphertext[i] ^ otp_pad.0[i];
        }
        drop(otp_pad);
        Ok(pt)
    }
}

/// Fixed-size OTP-encrypted + Carter-Wegman-authenticated BFT vote frame.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct FastVoteFrame {
    slot_id: u64,
    from: u32,
    to: u32,
    ciphertext: [u8; FAST_VOTE_PAYLOAD_LEN],
    tag: [u8; 16],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum FastVoteKind {
    Prepare = 2,
    Commit = 3,
}

#[inline]
fn encode_vote(
    kind: FastVoteKind,
    voter_id: u32,
    height: u64,
    view: u64,
    block_tag: &[u8; 32],
) -> [u8; FAST_VOTE_PAYLOAD_LEN] {
    let mut buf = [0u8; FAST_VOTE_PAYLOAD_LEN];
    buf[0] = kind as u8;
    buf[4..8].copy_from_slice(&voter_id.to_le_bytes());
    buf[8..16].copy_from_slice(&height.to_le_bytes());
    buf[16..24].copy_from_slice(&view.to_le_bytes());
    buf[24..56].copy_from_slice(block_tag);
    buf
}

#[inline]
fn decode_and_check_vote(
    buf: &[u8; FAST_VOTE_PAYLOAD_LEN],
    expected_kind: FastVoteKind,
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

/// Quorum certificate returned when a batch is finalized across `FastExpressCluster`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FastBlockCert {
    pub height: u64,
    pub view: u64,
    pub leader_id: u32,
    pub prev_tag: [u8; 32],
    pub block_tag: [u8; 32],
    pub tx_count: usize,
    pub commit_voters: [bool; FAST_NUM_VALIDATORS],
    pub commit_quorum: usize,
}

/// Initial pre-allocated view keys per block height; additional views are provisioned dynamically
/// on demand so failed batches never permanently brick the cluster (H-07).
const INITIAL_VIEWS_PER_HEIGHT: usize = 4;

/// Independent validator state inside [`FastExpressCluster`].
struct FastValidator {
    id: u32,
    ledger: IndexedLedger,
    mempool: FastMempool,
    /// Pre-allocated scratch buffer for compact batch reconstruction (zero per-round allocs).
    tx_scratch: Vec<CompactTx>,
    /// Directed outbound single-use CW block sealing keys `(height, view) -> [peer_key; 4]`.
    /// ONLY the designated leader for `(height, view)` holds these keys (C-26).
    out_seal_keys: HashMap<(u64, u64), [Option<FastCwKey>; FAST_NUM_VALIDATORS]>,
    /// Directed inbound single-use CW block verification keys `(height, view) -> key_from_leader`.
    /// Each follower holds ONLY its own private `(leader -> self)` key (C-26).
    in_seal_keys: HashMap<(u64, u64), FastCwKey>,
    /// Directed pairwise outbound OTP+CW vote decks (index = peer validator id).
    outbound: [Option<FastLinkDeck>; FAST_NUM_VALIDATORS],
    /// Directed pairwise inbound OTP+CW vote decks (index = peer validator id).
    inbound: [Option<FastLinkDeck>; FAST_NUM_VALIDATORS],
}

/// In-process shared-memory 4-validator (`N = 4, f = 1, quorum = 3`) 2-phase batched BFT cluster.
///
/// Combines:
/// - **Per-Sender Split-Verifier Transaction Auth** (independent per-validator keys, C-26),
/// - **Directed Per-(Leader, Follower) CW Block Seals** (zero shared `master_seals`, C-26),
/// - **BIP-152 Compact Batch Relay** (`FastMempool` + bounded collision-safe 8-byte short IDs, M-13),
/// - **O(1) Flat `IndexedLedger`** with zero-alloc undo-log staging/rollback,
/// - **Replenishable View-Change Keys** (no permanent `VIEWS_PER_HEIGHT = 4` bricking, H-07),
/// - **O(1) Pairwise OTP+CW Vote Decks** for Prepare + Commit 2-phase BFT finality.
pub struct FastExpressCluster {
    validators: [FastValidator; FAST_NUM_VALIDATORS],
    provisioned_blocks: usize,
    current_view: u64,
}

impl FastExpressCluster {
    /// Provision an in-process 4-validator `FastExpressCluster` with `initial_balances` and
    /// initial single-use key capacity for `max_blocks` BFT heights.
    pub fn new(initial_balances: Vec<u64>, max_blocks: usize) -> Self {
        let round_key = RoundShortIdKey::generate();
        let num_accounts = initial_balances.len();
        let total_rounds = max_blocks
            .saturating_mul(INITIAL_VIEWS_PER_HEIGHT)
            .max(INITIAL_VIEWS_PER_HEIGHT);

        // Pre-share pairwise OTP+CW vote decks (2 vote frames per peer per round: Prepare + Commit).
        let slots_per_link = total_rounds.saturating_mul(2).max(16);
        let mut out_decks: Vec<[Option<FastLinkDeck>; FAST_NUM_VALIDATORS]> =
            (0..FAST_NUM_VALIDATORS).map(|_| [None, None, None, None]).collect();
        let mut in_decks: Vec<[Option<FastLinkDeck>; FAST_NUM_VALIDATORS]> =
            (0..FAST_NUM_VALIDATORS).map(|_| [None, None, None, None]).collect();

        for from in 0..FAST_NUM_VALIDATORS {
            for to in 0..FAST_NUM_VALIDATORS {
                if from == to {
                    continue;
                }
                let (out_d, in_d) = FastLinkDeck::create_pair(slots_per_link);
                out_decks[from][to] = Some(out_d);
                in_decks[to][from] = Some(in_d);
            }
        }

        // C-26: Provision strictly independent per-validator per-account sender verifier keys!
        let mut validators_vec = Vec::with_capacity(FAST_NUM_VALIDATORS);
        for (id, (outbound, inbound)) in out_decks
            .into_iter()
            .zip(in_decks.into_iter())
            .enumerate()
        {
            let mut per_acct_keys = vec![[0u8; 32]; num_accounts];
            let mut raw = vec![0u8; num_accounts.saturating_mul(32)];
            if !raw.is_empty() {
                fill_os_random(&mut raw);
                for (a, dst) in per_acct_keys.iter_mut().enumerate() {
                    dst.copy_from_slice(&raw[a * 32..(a + 1) * 32]);
                }
                zeroize_slice(&mut raw);
            }
            let mempool_keys = per_acct_keys.clone();
            validators_vec.push(FastValidator {
                id: id as u32,
                ledger: IndexedLedger::new_for_validator(
                    id,
                    initial_balances.clone(),
                    per_acct_keys,
                ),
                mempool: FastMempool::new_authenticated(
                    round_key.duplicate_for_round(),
                    MAX_FAST_MEMPOOL_TXS,
                    id,
                    mempool_keys,
                )
                .expect("valid validator id"),
                tx_scratch: Vec::with_capacity(4096),
                out_seal_keys: HashMap::with_capacity(total_rounds / 2),
                in_seal_keys: HashMap::with_capacity(total_rounds),
                outbound,
                inbound,
            });
        }

        let validators: [FastValidator; FAST_NUM_VALIDATORS] = validators_vec
            .try_into()
            .unwrap_or_else(|_| panic!("expected exactly 4 validators"));

        let mut cluster = Self {
            validators,
            provisioned_blocks: max_blocks,
            current_view: 0,
        };
        for h in 1..=(max_blocks.max(1) as u64) {
            for v in 0..(INITIAL_VIEWS_PER_HEIGHT as u64) {
                cluster.provision_directed_round_seal_keys(h, v);
            }
        }
        cluster
    }

    /// Provision 3 independent directed `(leader -> follower)` CW sealing key pairs for `(height, view)`.
    /// No follower ever receives the key for any other follower (C-26).
    fn provision_directed_round_seal_keys(&mut self, height: u64, view: u64) {
        let leader_id =
            (((height as u128) + (view as u128)) % (FAST_NUM_VALIDATORS as u128)) as usize;
        if self.validators[leader_id]
            .out_seal_keys
            .contains_key(&(height, view))
        {
            return;
        }
        let mut leader_out: [Option<FastCwKey>; FAST_NUM_VALIDATORS] = [None, None, None, None];
        for peer in 0..FAST_NUM_VALIDATORS {
            if peer == leader_id {
                continue;
            }
            let (l_key, f_key) = FastCwKey::generate_directed_pair();
            leader_out[peer] = Some(l_key);
            self.validators[peer]
                .in_seal_keys
                .insert((height, view), f_key);
        }
        self.validators[leader_id]
            .out_seal_keys
            .insert((height, view), leader_out);
    }

    /// Ensure both directed block seal keys for `(height, view)` and pairwise vote deck slots are
    /// provisioned so arbitrary view changes never brick the cluster (H-07).
    fn ensure_keys_for_round(&mut self, height: u64, view: u64) {
        self.provision_directed_round_seal_keys(height, view);
        for from in 0..FAST_NUM_VALIDATORS {
            for to in 0..FAST_NUM_VALIDATORS {
                if from == to {
                    continue;
                }
                let need_refill = self.validators[from].outbound[to]
                    .as_ref()
                    .is_some_and(|d| d.remaining_send_slots() < 4);
                if need_refill {
                    let (lo, hi) = if from < to {
                        let (left, right) = self.validators.split_at_mut(to);
                        (
                            left[from].outbound[to].as_mut(),
                            right[0].inbound[from].as_mut(),
                        )
                    } else {
                        let (left, right) = self.validators.split_at_mut(from);
                        (
                            right[0].outbound[to].as_mut(),
                            left[to].inbound[from].as_mut(),
                        )
                    };
                    if let (Some(out_d), Some(in_d)) = (lo, hi) {
                        FastLinkDeck::replenish_pair(out_d, in_d, 32);
                    }
                }
            }
        }
    }

    /// Sign a `CompactTx` using the sender's per-validator independent auth keys (C-26).
    pub fn sign_tx(&self, tx: &mut CompactTx) -> Result<(), FastEngineError> {
        let s = tx.sender_id as usize;
        let max_accounts = self.validators[0].ledger.num_accounts();
        if s >= max_accounts {
            return Err(FastEngineError::AccountOutOfRange {
                account_id: tx.sender_id,
                max_accounts,
            });
        }
        let keys: [[u8; 32]; FAST_NUM_VALIDATORS] =
            std::array::from_fn(|vid| self.validators[vid].ledger.sender_auth_keys[s]);
        tx.sign_with_verifier_keys(&keys);
        Ok(())
    }

    /// Sign a slice of `CompactTx`s with their respective per-validator sender auth keys (C-26).
    pub fn sign_txs(&self, txs: &mut [CompactTx]) -> Result<(), FastEngineError> {
        for tx in txs.iter_mut() {
            self.sign_tx(tx)?;
        }
        Ok(())
    }

    /// Current committed block height (identical across all 4 honest validators).
    #[inline]
    pub fn height(&self) -> u64 {
        self.validators[0].ledger.height
    }

    /// Current chain integrity tip tag (full 256-bit SHA3-256 digest, H-23).
    #[inline]
    pub fn tip_tag(&self) -> [u8; 32] {
        self.validators[0].ledger.tip_tag
    }

    /// Current view counter for the next uncommitted height.
    #[inline]
    pub fn current_view(&self) -> u64 {
        self.current_view
    }

    /// Bounds-checked read-only view of validator `id`'s flat [`IndexedLedger`] (L-12).
    #[inline]
    pub fn try_validator_ledger(&self, validator_id: usize) -> Option<&IndexedLedger> {
        self.validators.get(validator_id).map(|v| &v.ledger)
    }

    /// Read-only view of validator `id`'s flat [`IndexedLedger`].
    #[inline]
    pub fn validator_ledger(&self, validator_id: usize) -> &IndexedLedger {
        self.try_validator_ledger(validator_id)
            .expect("validator_id out of range")
    }

    /// Bounds-checked read-only view of validator `id`'s [`FastMempool`] (L-12).
    #[inline]
    pub fn try_validator_mempool(&self, validator_id: usize) -> Option<&FastMempool> {
        self.validators.get(validator_id).map(|v| &v.mempool)
    }

    /// Read-only view of validator `id`'s [`FastMempool`].
    #[inline]
    pub fn validator_mempool(&self, validator_id: usize) -> &FastMempool {
        self.try_validator_mempool(validator_id)
            .expect("validator_id out of range")
    }

    /// Total number of blocks initially provisioned.
    #[inline]
    pub fn provisioned_blocks(&self) -> usize {
        self.provisioned_blocks
    }

    /// Atomically gossip a batch of authenticated transactions into all 4 validators'
    /// [`FastMempool`]s, pre-validating every validator before mutating any mempool so a partial
    /// error can never desynchronize peer mempools (M-13).
    pub fn gossip_to_mempools(&mut self, txs: &[CompactTx]) -> Result<Vec<u64>, FastEngineError> {
        for v in self.validators.iter() {
            v.mempool.validate_batch_admission(txs, None)?;
        }
        let mut first_sids = Vec::new();
        for (i, v) in self.validators.iter_mut().enumerate() {
            let sids = v.mempool.insert_batch(txs)?;
            if i == 0 {
                first_sids = sids;
            }
        }
        Ok(first_sids)
    }

    /// Adversarial test helper: verify whether follower `forger_id` (`!= leader_id`) can forge a
    /// leader block seal accepted by another honest follower `victim_id` for `(height, view)`.
    /// Under directed per-(leader, follower) keys (C-26), `forger_id` has NO outbound key for
    /// `(height, view)` and holds a completely independent key from `victim_id`.
    pub fn follower_has_outbound_seal_key(&self, validator_id: usize, height: u64, view: u64) -> bool {
        self.validators
            .get(validator_id)
            .is_some_and(|v| v.out_seal_keys.contains_key(&(height, view)))
    }

    /// Execute a full 2-phase BFT round (PrePrepare -> Prepare -> Commit) for `txs` across all
    /// 4 validators in parallel via `std::thread::scope`.
    pub fn commit_batch(&mut self, txs: &[CompactTx]) -> Result<FastBlockCert, FastEngineError> {
        let height = self.validators[0]
            .ledger
            .height
            .checked_add(1)
            .ok_or(FastEngineError::ChainLinkMismatch {
                expected_height: u64::MAX,
                got_height: u64::MAX,
            })?;
        let view = self.current_view;
        let leader_id =
            (((height as u128) + (view as u128)) % (FAST_NUM_VALIDATORS as u128)) as usize;
        let prev_tag = self.validators[0].ledger.tip_tag;

        // H-07: Pre-validate locally on leader BEFORE consuming view keys/advancing view!
        if let Err(e) = self.validators[leader_id]
            .ledger
            .stage_batch(height, &prev_tag, txs)
        {
            self.validators[leader_id].ledger.abort_staged();
            return Err(e);
        }
        self.validators[leader_id].ledger.abort_staged();

        // H-07: Dynamically replenish directed seal & vote keys for any `(height, view)`.
        self.ensure_keys_for_round(height, view);

        // Stage 1 (C-26): Leader computes deterministic public block_tag + 3 independent directed
        // CW seals (one per follower) so NO follower can forge a proposal to any other follower.
        let leader_out = self.validators[leader_id]
            .out_seal_keys
            .remove(&(height, view))
            .ok_or(FastEngineError::MissingBlockSealKey { height })?;
        let block_tag =
            compute_fast_public_block_tag(&prev_tag, height, view, leader_id as u32, txs);
        let mut peer_seals = [[0u8; 16]; FAST_NUM_VALIDATORS];
        for (peer, key_opt) in leader_out.into_iter().enumerate() {
            if peer == leader_id {
                continue;
            }
            let key = key_opt.ok_or(FastEngineError::MissingBlockSealKey { height })?;
            peer_seals[peer] =
                key.seal_batch_consume(&prev_tag, height, view, leader_id as u32, txs);
        }

        let res = self.run_parallel_bft_phases(
            height,
            view,
            leader_id,
            prev_tag,
            block_tag,
            peer_seals,
            None,
            Some(txs),
        );
        match res {
            Ok(cert) => {
                self.current_view = 0;
                Ok(cert)
            }
            Err(e) => {
                self.current_view = self.current_view.saturating_add(1);
                Err(e)
            }
        }
    }

    /// Adversarial helper forcing a forged directed block seal from the leader to test view-change
    /// resilience across arbitrarily many (> 4) failed views (H-07) and seal rejection (C-01/C-26).
    pub fn commit_batch_with_forged_seal(
        &mut self,
        txs: &[CompactTx],
        forged_peer_seal: [u8; 16],
    ) -> Result<FastBlockCert, FastEngineError> {
        let height = self.validators[0]
            .ledger
            .height
            .checked_add(1)
            .ok_or(FastEngineError::ChainLinkMismatch {
                expected_height: u64::MAX,
                got_height: u64::MAX,
            })?;
        let view = self.current_view;
        let leader_id =
            (((height as u128) + (view as u128)) % (FAST_NUM_VALIDATORS as u128)) as usize;
        let prev_tag = self.validators[0].ledger.tip_tag;
        self.ensure_keys_for_round(height, view);
        let _ = self.validators[leader_id]
            .out_seal_keys
            .remove(&(height, view));
        let block_tag =
            compute_fast_public_block_tag(&prev_tag, height, view, leader_id as u32, txs);
        let peer_seals = [forged_peer_seal; FAST_NUM_VALIDATORS];
        let res = self.run_parallel_bft_phases(
            height,
            view,
            leader_id,
            prev_tag,
            block_tag,
            peer_seals,
            None,
            Some(txs),
        );
        match res {
            Ok(cert) => {
                self.current_view = 0;
                Ok(cert)
            }
            Err(e) => {
                self.current_view = self.current_view.saturating_add(1);
                Err(e)
            }
        }
    }

    /// Execute a full 2-phase BFT round using **BIP-152 Compact Batch Relay** with per-sender
    /// transaction auth (C-26), directed leader-to-follower CW seals, and replenishable view keys.
    pub fn commit_compact_batch(
        &mut self,
        txs: &[CompactTx],
    ) -> Result<(FastBlockCert, CompactBatchProposal), FastEngineError> {
        let height = self.validators[0]
            .ledger
            .height
            .checked_add(1)
            .ok_or(FastEngineError::ChainLinkMismatch {
                expected_height: u64::MAX,
                got_height: u64::MAX,
            })?;
        let view = self.current_view;
        let leader_id =
            (((height as u128) + (view as u128)) % (FAST_NUM_VALIDATORS as u128)) as usize;
        let prev_tag = self.validators[0].ledger.tip_tag;

        // H-07: Pre-validate locally before burning round keys.
        if let Err(e) = self.validators[leader_id]
            .ledger
            .stage_batch(height, &prev_tag, txs)
        {
            self.validators[leader_id].ledger.abort_staged();
            return Err(e);
        }
        self.validators[leader_id].ledger.abort_staged();

        self.ensure_keys_for_round(height, view);

        let leader_out = self.validators[leader_id]
            .out_seal_keys
            .remove(&(height, view))
            .ok_or(FastEngineError::MissingBlockSealKey { height })?;
        let block_tag =
            compute_fast_public_block_tag(&prev_tag, height, view, leader_id as u32, txs);
        let mut peer_seals = [[0u8; 16]; FAST_NUM_VALIDATORS];
        for (peer, key_opt) in leader_out.into_iter().enumerate() {
            if peer == leader_id {
                continue;
            }
            let key = key_opt.ok_or(FastEngineError::MissingBlockSealKey { height })?;
            peer_seals[peer] =
                key.seal_batch_consume(&prev_tag, height, view, leader_id as u32, txs);
        }

        let mut short_ids = Vec::with_capacity(txs.len());
        for tx in txs {
            short_ids.push(self.validators[leader_id].mempool.compute_short_id(tx));
        }
        let proposal = CompactBatchProposal {
            height,
            view,
            leader_id: leader_id as u32,
            prev_tag,
            block_tag,
            short_ids,
            prefilled_txs: Vec::new(),
        };

        let cert = match self.run_parallel_bft_phases(
            height,
            view,
            leader_id,
            prev_tag,
            proposal.block_tag,
            peer_seals,
            Some(&proposal),
            Some(txs),
        ) {
            Ok(c) => {
                self.current_view = 0;
                c
            }
            Err(e) => {
                self.current_view = self.current_view.saturating_add(1);
                return Err(e);
            }
        };

        // Evict committed short IDs from all mempools in parallel.
        let short_ids = &proposal.short_ids;
        std::thread::scope(|scope| {
            for v in self.validators.iter_mut() {
                scope.spawn(move || {
                    v.mempool.evict_short_ids(short_ids);
                });
            }
        });

        Ok((cert, proposal))
    }

    /// Core pipelined parallel 2-phase BFT execution across all 4 validators via `std::thread::scope`.
    #[allow(clippy::too_many_arguments)]
    fn run_parallel_bft_phases(
        &mut self,
        height: u64,
        view: u64,
        leader_id: usize,
        prev_tag: [u8; 32],
        block_tag: [u8; 32],
        peer_seals: [[u8; 16]; FAST_NUM_VALIDATORS],
        compact_proposal: Option<&CompactBatchProposal>,
        fallback_txs: Option<&[CompactTx]>,
    ) -> Result<FastBlockCert, FastEngineError> {
        // Phase 1 (Parallel across 4 validators):
        // - Followers reconstruct compact batch (if compact mode) & verify dedicated directed CW seal.
        // - Every validator verifies per-sender tx auth & stages batch into its flat IndexedLedger.
        // - Every validator seals 3 outbound Prepare OTP+CW vote frames.
        let prepare_results: [Result<[Option<FastVoteFrame>; FAST_NUM_VALIDATORS], FastEngineError>;
            FAST_NUM_VALIDATORS] = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(FAST_NUM_VALIDATORS);
            for v in self.validators.iter_mut() {
                handles.push(scope.spawn(move || {
                    let is_leader = v.id as usize == leader_id;

                    // Determine transaction slice (reconstructing from mempool if compact proposal).
                    if let Some(prop) = compact_proposal {
                        if !is_leader {
                            if let Err(missing) = v.mempool.reconstruct_batch(prop, &mut v.tx_scratch)
                            {
                                // BIP-152 `getblocktxn` / `blocktxn` fallback for any mempool miss.
                                if let Some(src) = fallback_txs {
                                    for idx in missing {
                                        if idx < v.tx_scratch.len() && idx < src.len() {
                                            v.tx_scratch[idx] = src[idx];
                                        } else {
                                            // M-13: Account for prefilled_txs before `idx`!
                                            let sid = FastMempool::short_id_for_missing_batch_index(
                                                prop, idx,
                                            )
                                            .unwrap_or(0);
                                            return Err(FastEngineError::MissingCompactTx {
                                                short_id: sid,
                                            });
                                        }
                                    }
                                } else {
                                    let sid = missing
                                        .first()
                                        .and_then(|&idx| {
                                            FastMempool::short_id_for_missing_batch_index(prop, idx)
                                        })
                                        .unwrap_or(0);
                                    return Err(FastEngineError::MissingCompactTx {
                                        short_id: sid,
                                    });
                                }
                            }
                        } else if let Some(src) = fallback_txs {
                            v.tx_scratch.clear();
                            v.tx_scratch.extend_from_slice(src);
                        }
                    } else if let Some(src) = fallback_txs {
                        v.tx_scratch.clear();
                        v.tx_scratch.extend_from_slice(src);
                    }

                    // Followers consume their private directed `(leader -> self)` CW sealing key
                    // and verify both the directed CW seal and public `block_tag` (C-26).
                    if !is_leader {
                        let seal_key = v
                            .in_seal_keys
                            .remove(&(height, view))
                            .ok_or(FastEngineError::MissingBlockSealKey { height })?;
                        let computed_seal = seal_key.seal_batch_consume(
                            &prev_tag,
                            height,
                            view,
                            leader_id as u32,
                            &v.tx_scratch,
                        );
                        if !ct_eq_16(&computed_seal, &peer_seals[v.id as usize]) {
                            return Err(FastEngineError::InvalidBlockSeal { height });
                        }
                        let expected_public_tag = compute_fast_public_block_tag(
                            &prev_tag,
                            height,
                            view,
                            leader_id as u32,
                            &v.tx_scratch,
                        );
                        if !ct_eq_32(&expected_public_tag, &block_tag) {
                            return Err(FastEngineError::InvalidBlockSeal { height });
                        }
                    }

                    // Zero-alloc speculative batch validation + staging onto flat IndexedLedger.
                    v.ledger.stage_batch(height, &prev_tag, &v.tx_scratch)?;

                    // Seal pairwise OTP+CW authenticated Prepare vote frames to all 3 peers.
                    let payload =
                        encode_vote(FastVoteKind::Prepare, v.id, height, view, &block_tag);
                    let mut frames: [Option<FastVoteFrame>; FAST_NUM_VALIDATORS] = [None; 4];
                    for peer in 0..FAST_NUM_VALIDATORS {
                        if peer == v.id as usize {
                            continue;
                        }
                        let deck = v.outbound[peer]
                            .as_mut()
                            .ok_or(FastEngineError::OtpDeckExhausted)?;
                        frames[peer] = Some(deck.seal_vote(v.id, peer as u32, &payload)?);
                    }
                    Ok(frames)
                }));
            }

            let mut out = [const { Ok([None; 4]) }; FAST_NUM_VALIDATORS];
            for (i, h) in handles.into_iter().enumerate() {
                out[i] = h.join().expect("validator worker thread panicked");
            }
            out
        });

        // If any validator failed validation or sealing, abort all staged ledgers cleanly.
        // M-18: Proceed on >= FAST_QUORUM (3-of-4) across Phases 1-3 (tolerating f = 1 lagging
        // or faulty validator) instead of stalling on 4-of-4 unanimity or splitting 3-vs-1!
        let mut prepare_matrix: [[Option<FastVoteFrame>; FAST_NUM_VALIDATORS]; FAST_NUM_VALIDATORS] =
            [[None; 4]; 4];
        let mut phase1_ok = [false; FAST_NUM_VALIDATORS];
        let mut phase1_ok_count = 0usize;
        let mut first_phase1_err: Option<FastEngineError> = None;
        for (i, res) in prepare_results.into_iter().enumerate() {
            match res {
                Ok(frames) => {
                    prepare_matrix[i] = frames;
                    phase1_ok[i] = true;
                    phase1_ok_count += 1;
                }
                Err(err) => {
                    self.validators[i].ledger.abort_staged();
                    if first_phase1_err.is_none() {
                        first_phase1_err = Some(err);
                    }
                }
            }
        }
        if phase1_ok_count < FAST_QUORUM {
            for v in self.validators.iter_mut() {
                v.ledger.abort_staged();
            }
            return Err(first_phase1_err.unwrap_or(FastEngineError::QuorumNotReached {
                phase: "Prepare",
                votes: phase1_ok_count,
                quorum: FAST_QUORUM,
            }));
        }

        // Phase 2 (Parallel across 4 validators):
        // - Each validator that passed Phase 1 opens and authenticates all inbound Prepare frames,
        //   verifies >= 3 quorum, and emits 3 outbound OTP+CW authenticated Commit frames.
        let commit_results: [Result<[Option<FastVoteFrame>; FAST_NUM_VALIDATORS], FastEngineError>;
            FAST_NUM_VALIDATORS] = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(FAST_NUM_VALIDATORS);
            let prep_ref = &prepare_matrix;
            let p1_ok_ref = &phase1_ok;
            for v in self.validators.iter_mut() {
                handles.push(scope.spawn(move || {
                    let me = v.id as usize;
                    if !p1_ok_ref[me] {
                        return Err(FastEngineError::QuorumNotReached {
                            phase: "Prepare",
                            votes: 0,
                            quorum: FAST_QUORUM,
                        });
                    }
                    let mut prepare_votes = 1usize; // self vote
                    for sender in 0..FAST_NUM_VALIDATORS {
                        if sender == me {
                            continue;
                        }
                        if let Some(frame) = prep_ref[sender][me] {
                            // Tolerate up to f = 1 Byzantine bad Prepare vote frame.
                            if let Some(deck) = v.inbound[sender].as_mut()
                                && let Ok(pt) = deck.open_vote(&frame, sender as u32, v.id)
                                && decode_and_check_vote(
                                    &pt,
                                    FastVoteKind::Prepare,
                                    sender as u32,
                                    height,
                                    view,
                                    &block_tag,
                                )
                            {
                                prepare_votes += 1;
                            }
                        }
                    }
                    if prepare_votes < FAST_QUORUM {
                        return Err(FastEngineError::QuorumNotReached {
                            phase: "Prepare",
                            votes: prepare_votes,
                            quorum: FAST_QUORUM,
                        });
                    }

                    let payload =
                        encode_vote(FastVoteKind::Commit, v.id, height, view, &block_tag);
                    let mut frames: [Option<FastVoteFrame>; FAST_NUM_VALIDATORS] = [None; 4];
                    for peer in 0..FAST_NUM_VALIDATORS {
                        if peer == me {
                            continue;
                        }
                        let deck = v.outbound[peer]
                            .as_mut()
                            .ok_or(FastEngineError::OtpDeckExhausted)?;
                        frames[peer] = Some(deck.seal_vote(v.id, peer as u32, &payload)?);
                    }
                    Ok(frames)
                }));
            }

            let mut out = [const { Ok([None; 4]) }; FAST_NUM_VALIDATORS];
            for (i, h) in handles.into_iter().enumerate() {
                out[i] = h.join().expect("validator worker thread panicked");
            }
            out
        });

        let mut commit_matrix: [[Option<FastVoteFrame>; FAST_NUM_VALIDATORS]; FAST_NUM_VALIDATORS] =
            [[None; 4]; 4];
        let mut phase2_ok = [false; FAST_NUM_VALIDATORS];
        let mut phase2_ok_count = 0usize;
        let mut first_phase2_err: Option<FastEngineError> = None;
        for (i, res) in commit_results.into_iter().enumerate() {
            match res {
                Ok(frames) => {
                    commit_matrix[i] = frames;
                    phase2_ok[i] = true;
                    phase2_ok_count += 1;
                }
                Err(err) => {
                    self.validators[i].ledger.abort_staged();
                    if first_phase2_err.is_none() {
                        first_phase2_err = Some(err);
                    }
                }
            }
        }
        if phase2_ok_count < FAST_QUORUM {
            for v in self.validators.iter_mut() {
                v.ledger.abort_staged();
            }
            return Err(first_phase2_err.unwrap_or(FastEngineError::QuorumNotReached {
                phase: "Commit",
                votes: phase2_ok_count,
                quorum: FAST_QUORUM,
            }));
        }

        // Phase 3 (Parallel across 4 validators):
        // - Verify >= 3 distinct Commit frames FIRST without mutating committed state until
        //   quorum agreement is confirmed, then atomically commit & sync any lagging validator (M-18).
        let finalize_results: [Result<[bool; FAST_NUM_VALIDATORS], FastEngineError>;
            FAST_NUM_VALIDATORS] = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(FAST_NUM_VALIDATORS);
            let commit_ref = &commit_matrix;
            let p2_ok_ref = &phase2_ok;
            for v in self.validators.iter_mut() {
                handles.push(scope.spawn(move || {
                    let me = v.id as usize;
                    let mut voters = [false; FAST_NUM_VALIDATORS];
                    let mut count = 0usize;
                    if p2_ok_ref[me] {
                        voters[me] = true;
                        count = 1;
                    }

                    for sender in 0..FAST_NUM_VALIDATORS {
                        if sender == me {
                            continue;
                        }
                        if let Some(frame) = commit_ref[sender][me] {
                            // Tolerate up to f = 1 Byzantine bad Commit vote frame.
                            if let Some(deck) = v.inbound[sender].as_mut()
                                && let Ok(pt) = deck.open_vote(&frame, sender as u32, v.id)
                                && decode_and_check_vote(
                                    &pt,
                                    FastVoteKind::Commit,
                                    sender as u32,
                                    height,
                                    view,
                                    &block_tag,
                                )
                            {
                                voters[sender] = true;
                                count += 1;
                            }
                        }
                    }

                    if count < FAST_QUORUM {
                        return Err(FastEngineError::QuorumNotReached {
                            phase: "Commit",
                            votes: count,
                            quorum: FAST_QUORUM,
                        });
                    }
                    Ok(voters)
                }));
            }

            let mut out = [const { Ok([false; 4]) }; FAST_NUM_VALIDATORS];
            for (i, h) in handles.into_iter().enumerate() {
                out[i] = h.join().expect("validator worker thread panicked");
            }
            out
        });

        let mut commit_voters = [false; FAST_NUM_VALIDATORS];
        let mut phase3_ok = [false; FAST_NUM_VALIDATORS];
        let mut phase3_ok_count = 0usize;
        let mut first_phase3_err: Option<FastEngineError> = None;
        for (i, res) in finalize_results.into_iter().enumerate() {
            match res {
                Ok(v_votes) => {
                    phase3_ok[i] = true;
                    phase3_ok_count += 1;
                    for (dst, src) in commit_voters.iter_mut().zip(v_votes.iter()) {
                        *dst |= *src;
                    }
                }
                Err(err) => {
                    if first_phase3_err.is_none() {
                        first_phase3_err = Some(err);
                    }
                }
            }
        }
        if phase3_ok_count < FAST_QUORUM {
            for v in self.validators.iter_mut() {
                v.ledger.abort_staged();
            }
            return Err(first_phase3_err.unwrap_or(FastEngineError::QuorumNotReached {
                phase: "Commit",
                votes: phase3_ok_count,
                quorum: FAST_QUORUM,
            }));
        }

        // Atomic commit on all validators that staged & reached Commit quorum, then catch-up sync
        // any single lagging validator from a committed honest peer so all 4 stay in lockstep!
        let mut donor_idx: Option<usize> = None;
        for i in 0..FAST_NUM_VALIDATORS {
            if phase2_ok[i] && phase3_ok[i] {
                self.validators[i].ledger.commit_staged(height, block_tag)?;
                if donor_idx.is_none() {
                    donor_idx = Some(i);
                }
            } else {
                self.validators[i].ledger.abort_staged();
            }
        }
        if let Some(donor) = donor_idx {
            let donor_balances = self.validators[donor].ledger.balances.clone();
            let donor_pages = self.validators[donor].ledger.last_page_id.clone();
            let donor_txs = self.validators[donor].tx_scratch.clone();
            for i in 0..FAST_NUM_VALIDATORS {
                if !(phase2_ok[i] && phase3_ok[i]) {
                    self.validators[i].ledger.balances = donor_balances.clone();
                    self.validators[i].ledger.last_page_id = donor_pages.clone();
                    self.validators[i].ledger.height = height;
                    self.validators[i].ledger.tip_tag = block_tag;
                    self.validators[i].ledger.undo_log.clear();
                    self.validators[i].tx_scratch = donor_txs.clone();
                }
            }
        }
        // M-14: Prune all unused view seal keys for finalized `height` across every validator.
        let max_v = view.max(INITIAL_VIEWS_PER_HEIGHT as u64 - 1);
        for v in self.validators.iter_mut() {
            for vw in 0..=max_v {
                v.out_seal_keys.remove(&(height, vw));
                v.in_seal_keys.remove(&(height, vw));
            }
        }
        let commit_quorum = commit_voters.iter().filter(|&&b| b).count();
        let tx_count = self.validators[donor_idx.unwrap_or(0)].tx_scratch.len();

        Ok(FastBlockCert {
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
}

// ============================================================================
// 5. Compile-Time `Lagrange3Of4` & Stack-Only `(3, 4)` Shamir IT-MPC Primitives
// ============================================================================

/// Multiply a field element by 3 modulo `PRIME_P` using only 2 modular additions (zero `mul_mod`).
#[inline(always)]
const fn mul3_mod(x: u128) -> u128 {
    add_mod(add_mod(x, x), x)
}

/// Compile-time precomputed `(3, 4)` Shamir Lagrange interpolator and degree-2 verifier over
/// `F_(2^127 - 1)` for validator evaluation points `x = 1, 2, 3, 4`.
///
/// Eliminates all online `inv_mod` calls, all heap allocations, and even all `mul_mod` calls
/// during interpolation, parity checking, and polynomial evaluation via exact finite-difference
/// identities:
/// - `P(0) = 3*y1 - 3*y2 + y3 (mod P)`
/// - `P(4) = y1 - 3*y2 + 3*y3 (mod P)` (degree-2 parity check: `y1 - 3*y2 + 3*y3 - y4 == 0`)
pub struct Lagrange3Of4;

impl Lagrange3Of4 {
    /// Compile-time Lagrange basis coefficients `lambda_j(0)` for `x = 1, 2, 3`: `[3, -3, 1] mod P`.
    pub const ORIGIN_COEFFS: [u128; 3] = [3, PRIME_P - 3, 1];

    /// Compile-time Lagrange basis coefficients `ell_j(4)` for `x = 1, 2, 3`: `[1, -3, 3] mod P`.
    pub const VERIFY_X4_COEFFS: [u128; 3] = [1, PRIME_P - 3, 3];

    /// Compile-time parity-check vector `h` such that `dot(h, [y1, y2, y3, y4]) == 0` iff
    /// the 4 shares lie on a unique polynomial of degree `<= 2`.
    pub const PARITY_COEFFS: [u128; 4] = [1, PRIME_P - 3, 3, PRIME_P - 1];

    /// Evaluate degree-2 polynomial `c0 + c1*x + c2*x^2` at `x = 1, 2, 3, 4` using pure
    /// finite-difference additions (zero `mul_mod`, zero heap allocation).
    #[inline(always)]
    pub const fn eval_poly(c0: u128, c1: u128, c2: u128) -> Share4 {
        let d1 = add_mod(c1, c2);
        let d2 = add_mod(c2, c2);
        let y1 = add_mod(c0, d1);
        let step1 = add_mod(d1, d2);
        let y2 = add_mod(y1, step1);
        let step2 = add_mod(step1, d2);
        let y3 = add_mod(y2, step2);
        let step3 = add_mod(step2, d2);
        let y4 = add_mod(y3, step3);
        [y1, y2, y3, y4]
    }

    /// Split a secret in `[0, PRIME_P)` into a stack-allocated `(3, 4)` Shamir [`Share4`].
    #[inline]
    pub fn split_secret(secret: u128) -> Result<Share4, FastEngineError> {
        if secret >= PRIME_P {
            return Err(FastEngineError::FieldElementOutOfRange);
        }
        let mut r = [0u128; 2];
        fill_random_field_elems(&mut r);
        let shares = Self::eval_poly(secret, r[0], r[1]);
        zeroize_u128_slice(&mut r);
        Ok(shares)
    }

    /// Verify that all 4 shares are canonical (`< PRIME_P`) and lie on a single degree-`<= 2`
    /// polynomial without revealing `P(0)`. Zero `inv_mod`, zero `mul_mod`, zero heap allocation.
    #[inline(always)]
    pub const fn verify_degree2(shares: &Share4) -> Result<(), FastEngineError> {
        if shares[0] >= PRIME_P
            || shares[1] >= PRIME_P
            || shares[2] >= PRIME_P
            || shares[3] >= PRIME_P
        {
            return Err(FastEngineError::FieldElementOutOfRange);
        }
        // Expected P(4) = y1 - 3*y2 + 3*y3 (mod P).
        let expected_y4 = sub_mod(add_mod(shares[0], mul3_mod(shares[2])), mul3_mod(shares[1]));
        if expected_y4 != shares[3] {
            return Err(FastEngineError::InconsistentShares);
        }
        Ok(())
    }

    /// Fast unchecked reconstruction of `P(0) = 3*y1 - 3*y2 + y3 (mod P)`.
    #[inline(always)]
    pub const fn reconstruct_unchecked(shares: &Share4) -> u128 {
        sub_mod(add_mod(mul3_mod(shares[0]), shares[2]), mul3_mod(shares[1]))
    }

    /// Verify degree-2 consistency across all 4 validators and reconstruct `P(0)`.
    /// Detects any tampered, corrupted, or out-of-range share.
    #[inline(always)]
    pub const fn reconstruct_and_verify(shares: &Share4) -> Result<u128, FastEngineError> {
        if let Err(e) = Self::verify_degree2(shares) {
            return Err(e);
        }
        Ok(Self::reconstruct_unchecked(shares))
    }
}

/// Stack-only local share addition `[x] + [y]`.
#[inline(always)]
pub const fn share4_add(x: &Share4, y: &Share4) -> Share4 {
    [
        add_mod(x[0], y[0]),
        add_mod(x[1], y[1]),
        add_mod(x[2], y[2]),
        add_mod(x[3], y[3]),
    ]
}

/// Stack-only local share subtraction `[x] - [y]`.
#[inline(always)]
pub const fn share4_sub(x: &Share4, y: &Share4) -> Share4 {
    [
        sub_mod(x[0], y[0]),
        sub_mod(x[1], y[1]),
        sub_mod(x[2], y[2]),
        sub_mod(x[3], y[3]),
    ]
}

/// Stack-only local subtraction of public constant `1`: `[x] - 1`.
#[inline(always)]
const fn share4_sub_one(x: &Share4) -> Share4 {
    [
        sub_mod(x[0], 1),
        sub_mod(x[1], 1),
        sub_mod(x[2], 1),
        sub_mod(x[3], 1),
    ]
}

/// Zero-`mul_mod` Horner bit recomposition: `[v] = sum_{j=0}^{15} 2^j * [bit_j]`.
#[inline(always)]
fn compose_bits_16(bits: &[Share4; FAST_RANGE_BITS]) -> Share4 {
    let mut acc = [0u128; 4];
    let mut j = FAST_RANGE_BITS;
    while j > 0 {
        j -= 1;
        let b = &bits[j];
        acc[0] = add_mod(add_mod(acc[0], acc[0]), b[0]);
        acc[1] = add_mod(add_mod(acc[1], acc[1]), b[1]);
        acc[2] = add_mod(add_mod(acc[2], acc[2]), b[2]);
        acc[3] = add_mod(add_mod(acc[3], acc[3]), b[3]);
    }
    acc
}

// ============================================================================
// 6. Stack-Allocated `FastBeaverTriple` & `FastBeaverPool` (Zero Per-Triple Heap Allocs)
// ============================================================================

/// Strictly single-use stack-allocated `(3, 4)` Shamir Beaver triple `([a], [b], [c])` with `c = a * b`.
///
/// Uses fixed `[u128; 4]` arrays (zero per-triple heap allocations), omits `Copy`/`Clone` to
/// enforce move-only single-use semantics at compile time, redacts shares in `Debug` (L-12),
/// and wipes all shares on `Drop`.
pub struct FastBeaverTriple {
    a: Share4,
    b: Share4,
    c: Share4,
}

impl fmt::Debug for FastBeaverTriple {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FastBeaverTriple")
            .field("shares", &"<REDACTED>")
            .finish()
    }
}

impl FastBeaverTriple {
    /// Shares of `a`.
    #[inline(always)]
    pub fn a(&self) -> &Share4 {
        &self.a
    }

    /// Shares of `b`.
    #[inline(always)]
    pub fn b(&self) -> &Share4 {
        &self.b
    }

    /// Shares of `c = a * b (mod PRIME_P)`.
    #[inline(always)]
    pub fn c(&self) -> &Share4 {
        &self.c
    }
}

impl Drop for FastBeaverTriple {
    fn drop(&mut self) {
        for elem in self
            .a
            .iter_mut()
            .chain(self.b.iter_mut())
            .chain(self.c.iter_mut())
        {
            // SAFETY: `elem` is a valid mutable reference to an initialized `u128`.
            unsafe { std::ptr::write_volatile(elem, 0u128) };
        }
        compiler_fence(Ordering::SeqCst);
    }
}

/// Zero-per-triple-allocation offline Beaver triple factory storing contiguous [`FastBeaverTriple`]s.
pub struct FastBeaverPool {
    triples: Vec<FastBeaverTriple>,
}

impl fmt::Debug for FastBeaverPool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FastBeaverPool")
            .field("len", &self.triples.len())
            .field("triples", &"<REDACTED>")
            .finish()
    }
}

impl FastBeaverPool {
    /// Create a pool pre-filled with `initial_count` fresh single-use `(3, 4)` Beaver triples.
    pub fn new(initial_count: usize) -> Self {
        let mut pool = Self {
            triples: Vec::with_capacity(initial_count),
        };
        pool.refill(initial_count);
        pool
    }

    /// Pre-generate `count` fresh offline Beaver triples using batched OS entropy reads and
    /// zero-`mul_mod` finite-difference polynomial evaluation.
    pub fn refill(&mut self, count: usize) {
        if count == 0 {
            return;
        }
        self.triples.reserve(count);

        // 8 field elements per triple: a0, b0, a1, a2, b1, b2, c1, c2.
        const BATCH_TRIPLES: usize = 512;
        let mut entropy = [0u128; BATCH_TRIPLES * 8];
        let mut remaining = count;

        while remaining > 0 {
            let take = remaining.min(BATCH_TRIPLES);
            let slice = &mut entropy[..take * 8];
            fill_random_field_elems(slice);

            for chunk in slice.chunks_exact(8) {
                let mut a0 = chunk[0];
                let mut b0 = chunk[1];
                let mut c0 = mul_mod(a0, b0);

                let a = Lagrange3Of4::eval_poly(a0, chunk[2], chunk[3]);
                let b = Lagrange3Of4::eval_poly(b0, chunk[4], chunk[5]);
                let c = Lagrange3Of4::eval_poly(c0, chunk[6], chunk[7]);

                self.triples.push(FastBeaverTriple { a, b, c });

                zeroize_u128(&mut a0);
                zeroize_u128(&mut b0);
                zeroize_u128(&mut c0);
            }
            remaining -= take;
        }

        zeroize_u128_slice(&mut entropy);
    }

    /// Pop a single-use Beaver triple from the pool.
    #[inline(always)]
    pub fn pop(&mut self) -> Result<FastBeaverTriple, FastEngineError> {
        self.triples
            .pop()
            .ok_or(FastEngineError::BeaverPoolExhausted {
                needed: 1,
                available: 0,
            })
    }

    /// Split off `count` triples from the back of the pool for lock-free worker ownership.
    pub fn take_chunk(&mut self, count: usize) -> Result<Vec<FastBeaverTriple>, FastEngineError> {
        if self.triples.len() < count {
            return Err(FastEngineError::BeaverPoolExhausted {
                needed: count,
                available: self.triples.len(),
            });
        }
        let split_at = self.triples.len() - count;
        Ok(self.triples.split_off(split_at))
    }

    /// Remaining unused triples in the pool.
    #[inline]
    pub fn len(&self) -> usize {
        self.triples.len()
    }

    /// Whether the pool is empty.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.triples.is_empty()
    }
}

impl Drop for FastBeaverPool {
    fn drop(&mut self) {
        self.triples.clear();
    }
}

/// Zero-copy in-place Beaver multiplication `[x * y]` consuming and immediately wiping `triple`
/// in place (used by zero-copy parallel bucket workers whose owning pool truncates on exit).
#[inline(always)]
fn mpc_mul_3_of_4_in_place(
    x: &Share4,
    y: &Share4,
    triple: &mut FastBeaverTriple,
) -> Result<Share4, FastEngineError> {
    if x[0] >= PRIME_P
        || x[1] >= PRIME_P
        || x[2] >= PRIME_P
        || x[3] >= PRIME_P
        || y[0] >= PRIME_P
        || y[1] >= PRIME_P
        || y[2] >= PRIME_P
        || y[3] >= PRIME_P
    {
        zeroize_share4(&mut triple.a);
        zeroize_share4(&mut triple.b);
        zeroize_share4(&mut triple.c);
        return Err(FastEngineError::FieldElementOutOfRange);
    }

    let mut d_shares = [
        sub_mod(x[0], triple.a[0]),
        sub_mod(x[1], triple.a[1]),
        sub_mod(x[2], triple.a[2]),
        sub_mod(x[3], triple.a[3]),
    ];
    let mut e_shares = [
        sub_mod(y[0], triple.b[0]),
        sub_mod(y[1], triple.b[1]),
        sub_mod(y[2], triple.b[2]),
        sub_mod(y[3], triple.b[3]),
    ];

    let d_res = Lagrange3Of4::reconstruct_and_verify(&d_shares);
    let e_res = Lagrange3Of4::reconstruct_and_verify(&e_shares);
    zeroize_share4(&mut d_shares);
    zeroize_share4(&mut e_shares);

    let (d, e) = match (d_res, e_res) {
        (Ok(d), Ok(e)) => (d, e),
        (Err(err), _) | (_, Err(err)) => {
            zeroize_share4(&mut triple.a);
            zeroize_share4(&mut triple.b);
            zeroize_share4(&mut triple.c);
            return Err(err);
        }
    };

    let de = mul_mod(d, e);
    let prod = [
        add_mod(
            add_mod(triple.c[0], mul_mod(d, triple.b[0])),
            add_mod(mul_mod(e, triple.a[0]), de),
        ),
        add_mod(
            add_mod(triple.c[1], mul_mod(d, triple.b[1])),
            add_mod(mul_mod(e, triple.a[1]), de),
        ),
        add_mod(
            add_mod(triple.c[2], mul_mod(d, triple.b[2])),
            add_mod(mul_mod(e, triple.a[2]), de),
        ),
        add_mod(
            add_mod(triple.c[3], mul_mod(d, triple.b[3])),
            add_mod(mul_mod(e, triple.a[3]), de),
        ),
    ];

    // Immediately zeroize consumed triple in place (single-use guarantee).
    zeroize_share4(&mut triple.a);
    zeroize_share4(&mut triple.b);
    zeroize_share4(&mut triple.c);
    Ok(prod)
}

/// Zero-allocation online Beaver multiplication `[x * y]` over `(3, 4)` stack shares.
///
/// Opens only OTP-masked differences `d = x - a` and `e = y - b`, enforcing degree-2 consistency
/// across all 4 validators via [`Lagrange3Of4::reconstruct_and_verify`], and immediately drops
/// and zeroizes the consumed [`FastBeaverTriple`].
#[inline]
pub fn mpc_mul_3_of_4(
    x: &Share4,
    y: &Share4,
    mut triple: FastBeaverTriple,
) -> Result<Share4, FastEngineError> {
    mpc_mul_3_of_4_in_place(x, y, &mut triple)
}

// ============================================================================
// 7. Multi-Core Batched Sharded IT-MPC Engine (`FastShieldedCluster`)
// ============================================================================

/// Compute one validator's 16-byte split-verifier sender authorization tag for a
/// [`FastTransferRequest`], binding `(bucket_id, sender_slot, nonce, v_bits, r_bits, selector_shares)`
/// with strict `validator_id < FAST_NUM_VALIDATORS` bounds checking (L-12).
#[allow(clippy::too_many_arguments)]
pub fn compute_shielded_request_validator_auth(
    validator_id: u32,
    sender_verifier_key: &[u8; 32],
    bucket_id: usize,
    sender_slot: usize,
    nonce: u64,
    v_bits: &[Share4; FAST_RANGE_BITS],
    r_bits: &[Share4; FAST_RANGE_BITS],
    selector_shares: &[Share4; FAST_BUCKET_SIZE],
) -> Result<[u8; 16], FastEngineError> {
    let vid = validator_id as usize;
    if vid >= FAST_NUM_VALIDATORS {
        return Err(FastEngineError::InvalidParameters(
            "validator_id out of range",
        ));
    }
    let mut raw = Vec::with_capacity(4 + 32 + 8 + 8 + 8 + (FAST_RANGE_BITS * 2 + FAST_BUCKET_SIZE) * 16);
    raw.extend_from_slice(&validator_id.to_le_bytes());
    raw.extend_from_slice(sender_verifier_key);
    raw.extend_from_slice(&(bucket_id as u64).to_le_bytes());
    raw.extend_from_slice(&(sender_slot as u64).to_le_bytes());
    raw.extend_from_slice(&nonce.to_le_bytes());
    // Bind this validator's share across all 48 input polynomials (preserving < 3 privacy!).
    for bit in v_bits {
        raw.extend_from_slice(&bit[vid].to_le_bytes());
    }
    for bit in r_bits {
        raw.extend_from_slice(&bit[vid].to_le_bytes());
    }
    for sel in selector_shares {
        raw.extend_from_slice(&sel[vid].to_le_bytes());
    }
    let digest = domain_digest_256(b"VRNM_FAST_SHIELDED_AUTH_V2", &[&raw]);
    zeroize_slice(&mut raw);
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&digest[..16]);
    Ok(tag)
}

/// Zero-heap-allocation confidential transfer request for [`FastShieldedCluster`].
///
/// Contains stack-allocated `(3, 4)` Shamir shares of:
/// - 16 amount bits `v_j in {0, 1}`,
/// - 16 post-transfer remainder bits `r_j in {0, 1}` (`r = B_sender - v`),
/// - 16 blinded one-hot recipient selector bits `s_k in {0, 1}` with `sum(s_k) == 1`,
/// plus a strictly monotonic `nonce` and 4 independent per-validator sender auth tags (C-26).
pub struct FastTransferRequest {
    pub bucket_id: usize,
    pub sender_slot: usize,
    pub nonce: u64,
    pub sender_auth_tags: [[u8; 16]; FAST_NUM_VALIDATORS],
    pub v_bits: [Share4; FAST_RANGE_BITS],
    pub r_bits: [Share4; FAST_RANGE_BITS],
    pub selector_shares: [Share4; FAST_BUCKET_SIZE],
}

impl fmt::Debug for FastTransferRequest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FastTransferRequest")
            .field("bucket_id", &self.bucket_id)
            .field("sender_slot", &self.sender_slot)
            .field("nonce", &self.nonce)
            .field("shares", &"<REDACTED>")
            .finish()
    }
}

impl FastTransferRequest {
    /// Construct a valid confidential transfer inside `bucket_id` from `sender_slot` (with known
    /// `sender_balance`) sending `amount` (`> 0`) to `recipient_slot` using a single batched OS
    /// entropy read. Caller must sign with `cluster.sign_request(&mut req, nonce)` before execution
    /// (C-26: unsigned or `amount == 0` transfers are rejected before Beaver triple consumption).
    pub fn new(
        bucket_id: usize,
        sender_slot: usize,
        sender_balance: u128,
        recipient_slot: usize,
        amount: u128,
    ) -> Result<Self, FastEngineError> {
        if sender_slot >= FAST_BUCKET_SIZE {
            return Err(FastEngineError::InvalidSlot { slot: sender_slot });
        }
        if recipient_slot >= FAST_BUCKET_SIZE {
            return Err(FastEngineError::InvalidSlot {
                slot: recipient_slot,
            });
        }
        if amount == 0 {
            return Err(FastEngineError::InvalidParameters(
                "shielded transfer amount must be >= 1",
            ));
        }
        let max_val = (1u128 << FAST_RANGE_BITS) - 1;
        if amount > max_val || sender_balance < amount || (sender_balance - amount) > max_val {
            return Err(FastEngineError::InvalidParameters(
                "amount or remainder outside [1, 2^16)",
            ));
        }

        let remainder = sender_balance - amount;
        // 48 polynomials * 2 random degree coefficients = 96 field elements in one batched read.
        const TOTAL_POLYS: usize = FAST_RANGE_BITS + FAST_RANGE_BITS + FAST_BUCKET_SIZE;
        let mut rands = [0u128; TOTAL_POLYS * 2];
        fill_random_field_elems(&mut rands);

        let mut v_bits = [[0u128; 4]; FAST_RANGE_BITS];
        let mut r_bits = [[0u128; 4]; FAST_RANGE_BITS];
        let mut selector_shares = [[0u128; 4]; FAST_BUCKET_SIZE];

        let mut idx = 0usize;
        for j in 0..FAST_RANGE_BITS {
            let vb = (amount >> j) & 1;
            v_bits[j] = Lagrange3Of4::eval_poly(vb, rands[idx], rands[idx + 1]);
            idx += 2;
        }
        for j in 0..FAST_RANGE_BITS {
            let rb = (remainder >> j) & 1;
            r_bits[j] = Lagrange3Of4::eval_poly(rb, rands[idx], rands[idx + 1]);
            idx += 2;
        }
        for k in 0..FAST_BUCKET_SIZE {
            let sk = if k == recipient_slot { 1u128 } else { 0u128 };
            selector_shares[k] = Lagrange3Of4::eval_poly(sk, rands[idx], rands[idx + 1]);
            idx += 2;
        }

        zeroize_u128_slice(&mut rands);
        Ok(Self {
            bucket_id,
            sender_slot,
            nonce: 0,
            sender_auth_tags: [[0u8; 16]; FAST_NUM_VALIDATORS],
            v_bits,
            r_bits,
            selector_shares,
        })
    }

    /// Construct a request directly from raw share arrays (for distributed clients & adversarial tests).
    pub fn new_raw(
        bucket_id: usize,
        sender_slot: usize,
        v_bits: [Share4; FAST_RANGE_BITS],
        r_bits: [Share4; FAST_RANGE_BITS],
        selector_shares: [Share4; FAST_BUCKET_SIZE],
    ) -> Self {
        Self {
            bucket_id,
            sender_slot,
            nonce: 0,
            sender_auth_tags: [[0u8; 16]; FAST_NUM_VALIDATORS],
            v_bits,
            r_bits,
            selector_shares,
        }
    }
}

impl Drop for FastTransferRequest {
    fn drop(&mut self) {
        zeroize_share4_slice(&mut self.v_bits);
        zeroize_share4_slice(&mut self.r_bits);
        zeroize_share4_slice(&mut self.selector_shares);
    }
}

/// Fixed-size stack-array anonymity bucket storing `(3, 4)` Shamir balance shares for 16 accounts.
struct FastAnonymityBucket {
    balances: [Share4; FAST_BUCKET_SIZE],
}

impl fmt::Debug for FastAnonymityBucket {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FastAnonymityBucket")
            .field("balances", &"<REDACTED>")
            .finish()
    }
}

impl Drop for FastAnonymityBucket {
    fn drop(&mut self) {
        zeroize_share4_slice(&mut self.balances);
    }
}

/// Sample a fresh uniform non-zero `(3, 4)` Shamir blinder `[rho]` (`rho in [1, PRIME_P)`).
#[inline]
fn random_nonzero_share4() -> Share4 {
    let mut r = [0u128; 3];
    fill_random_field_elems(&mut r);
    while r[0] == 0 {
        r[0] = random_field_elem();
    }
    let out = Lagrange3Of4::eval_poly(r[0], r[1], r[2]);
    zeroize_u128_slice(&mut r);
    out
}

/// Sample a fresh uniform non-zero RLC challenge `gamma in [1, PRIME_P)`.
#[inline]
fn random_nonzero_gamma() -> u128 {
    loop {
        let g = random_field_elem();
        if g != 0 {
            return g;
        }
    }
}

/// Compute `[b * (b - 1)]` without opening the residual unblinded.
#[inline(always)]
fn bit_check_share_3_of_4_in_place(
    bit: &Share4,
    triple: &mut FastBeaverTriple,
) -> Result<Share4, FastEngineError> {
    let mut bit_minus_one = share4_sub_one(bit);
    let prod_res = mpc_mul_3_of_4_in_place(bit, &bit_minus_one, triple);
    zeroize_share4(&mut bit_minus_one);
    prod_res
}

/// Blind a secret-shared residual `[z]` with a fresh uniform non-zero `[rho]` via one Beaver triple
/// (`[rho * z]`) before opening so failed checks leak ZERO bits about balances or bits.
#[inline]
fn verify_blinded_zero_3_of_4(
    z: &Share4,
    blind_triple: &mut FastBeaverTriple,
    fail_err: FastEngineError,
) -> Result<(), FastEngineError> {
    let mut rho = random_nonzero_share4();
    let blinded_res = mpc_mul_3_of_4_in_place(&rho, z, blind_triple);
    zeroize_share4(&mut rho);
    let mut blinded = blinded_res?;
    let opened = Lagrange3Of4::reconstruct_and_verify(&blinded);
    zeroize_share4(&mut blinded);
    if opened? != 0 {
        return Err(fail_err);
    }
    Ok(())
}

/// Execute and verify a single confidential transfer against a mutable stack copy of one bucket's
/// 16 balance shares, consuming exactly `TRIPLES_PER_SHIELDED_TX = 68` single-use Beaver triples
/// zero-copy directly from `triples[0..68]`.
///
/// Enforces (with multiplicative `[rho]` blinding on EVERY opened check -> 0-bit leakage!):
/// 1. `v_j * (v_j - 1) == 0` and `r_j * (r_j - 1) == 0` via blinded `[rho_1 * Z_range] == 0`.
/// 2. `B_sender - v - r == 0` via blinded `[rho_2 * (B_sender - v - r)] == 0`.
/// 3. `v != 0` via blinded `[rho_nz * v] != 0` (B-05: enforces non-zero transfer in MPC even on raw shares).
/// 4. `s_k * (s_k - 1) == 0` and `sum(s_k) - 1 == 0` via blinded `[rho_3 * Z_sel] == 0`.
/// 5. Degree-2 Lagrange consistency across all 4 validators on every opening.
/// 6. Blinded credit `+[s_k * v]` applied to EVERY slot in the bucket to hide the recipient.
fn execute_transfer_on_bucket_state(
    balances: &mut [Share4; FAST_BUCKET_SIZE],
    req: &FastTransferRequest,
    triples: &mut [FastBeaverTriple],
) -> Result<(), FastEngineError> {
    if req.sender_slot >= FAST_BUCKET_SIZE {
        return Err(FastEngineError::InvalidSlot {
            slot: req.sender_slot,
        });
    }
    if triples.len() < TRIPLES_PER_SHIELDED_TX {
        return Err(FastEngineError::BeaverPoolExhausted {
            needed: TRIPLES_PER_SHIELDED_TX,
            available: triples.len(),
        });
    }

    let mut t_idx = 0usize;
    let gamma = random_nonzero_gamma();

    // 1 & 2. 16-bit amount & remainder range proofs folded into ONE blinded `[rho_1 * Z_range]`.
    let mut z_range = [0u128; 4];
    let mut power = 1u128;
    for bit in req.v_bits.iter().chain(req.r_bits.iter()) {
        let mut chk = bit_check_share_3_of_4_in_place(bit, &mut triples[t_idx])?;
        t_idx += 1;
        for i in 0..4 {
            z_range[i] = add_mod(z_range[i], mul_mod(chk[i], power));
        }
        zeroize_share4(&mut chk);
        power = mul_mod(power, gamma);
    }
    let range_res = verify_blinded_zero_3_of_4(
        &z_range,
        &mut triples[t_idx],
        FastEngineError::RangeProofFailed,
    );
    t_idx += 1;
    zeroize_share4(&mut z_range);
    range_res?;

    // 3. Recompose [v], [r] with zero `mul_mod` and verify `[rho_2 * (B_sender - v - r)] == 0`.
    let mut v_shares = compose_bits_16(&req.v_bits);
    let mut r_shares = compose_bits_16(&req.r_bits);
    let mut diff = share4_sub(&balances[req.sender_slot], &v_shares);
    let mut eq_check = share4_sub(&diff, &r_shares);
    let eq_res = verify_blinded_zero_3_of_4(
        &eq_check,
        &mut triples[t_idx],
        FastEngineError::BalanceCheckFailed,
    );
    t_idx += 1;
    zeroize_share4(&mut r_shares);
    zeroize_share4(&mut diff);
    zeroize_share4(&mut eq_check);
    if let Err(e) = eq_res {
        zeroize_share4(&mut v_shares);
        return Err(e);
    }

    // 3b. B-05: Zero-leakage blinded `v != 0` check via `[rho_nz * v] != 0` so crafted raw
    //     zero-amount requests are strictly rejected inside the MPC circuit as well.
    {
        let mut rho_nz = random_nonzero_share4();
        let blinded_res = mpc_mul_3_of_4_in_place(&rho_nz, &v_shares, &mut triples[t_idx]);
        t_idx += 1;
        zeroize_share4(&mut rho_nz);
        let mut blinded_v = match blinded_res {
            Ok(b) => b,
            Err(e) => {
                zeroize_share4(&mut v_shares);
                return Err(e);
            }
        };
        let opened_v = Lagrange3Of4::reconstruct_and_verify(&blinded_v);
        zeroize_share4(&mut blinded_v);
        match opened_v {
            Ok(0) => {
                zeroize_share4(&mut v_shares);
                return Err(FastEngineError::InvalidTx {
                    index: 0,
                    reason: "zero shielded transfer amount",
                });
            }
            Ok(_) => {}
            Err(e) => {
                zeroize_share4(&mut v_shares);
                return Err(e);
            }
        }
    }

    // 4. Blinded one-hot recipient selector check: fold all 16 bit checks + `(sum(s_k) - 1)` into
    //    ONE blinded `[rho_3 * Z_sel] == 0`.
    let mut sum_s = [0u128; 4];
    let mut z_sel = [0u128; 4];
    let mut sel_power = 1u128;
    for s_k in &req.selector_shares {
        let mut chk = match bit_check_share_3_of_4_in_place(s_k, &mut triples[t_idx]) {
            Ok(c) => c,
            Err(e) => {
                zeroize_share4(&mut v_shares);
                zeroize_share4(&mut sum_s);
                zeroize_share4(&mut z_sel);
                return Err(e);
            }
        };
        t_idx += 1;
        for i in 0..4 {
            z_sel[i] = add_mod(z_sel[i], mul_mod(chk[i], sel_power));
        }
        zeroize_share4(&mut chk);
        sel_power = mul_mod(sel_power, gamma);
        sum_s = share4_add(&sum_s, s_k);
    }
    let mut sum_m1 = share4_sub_one(&sum_s);
    for i in 0..4 {
        z_sel[i] = add_mod(z_sel[i], mul_mod(sum_m1[i], sel_power));
    }
    zeroize_share4(&mut sum_s);
    zeroize_share4(&mut sum_m1);
    let sel_res = verify_blinded_zero_3_of_4(
        &z_sel,
        &mut triples[t_idx],
        FastEngineError::SelectorCheckFailed,
    );
    t_idx += 1;
    zeroize_share4(&mut z_sel);
    if let Err(e) = sel_res {
        zeroize_share4(&mut v_shares);
        return Err(e);
    }

    // 5. Compute blinded credits [s_k * v] for EVERY slot in the anonymity bucket.
    let mut credits = [[0u128; 4]; FAST_BUCKET_SIZE];
    for (k, s_k) in req.selector_shares.iter().enumerate() {
        match mpc_mul_3_of_4_in_place(s_k, &v_shares, &mut triples[t_idx]) {
            Ok(c) => credits[k] = c,
            Err(e) => {
                zeroize_share4(&mut v_shares);
                zeroize_share4_slice(&mut credits);
                return Err(e);
            }
        }
        t_idx += 1;
    }

    // 6. Commit debit and all 16 blinded credits to the bucket's staged balances.
    balances[req.sender_slot] = share4_sub(&balances[req.sender_slot], &v_shares);
    for (bal, credit) in balances.iter_mut().zip(credits.iter()) {
        *bal = share4_add(bal, credit);
    }

    zeroize_share4(&mut v_shares);
    zeroize_share4_slice(&mut credits);
    Ok(())
}

/// Structured per-bucket outcome returned by [`FastShieldedCluster::execute_parallel_batch_with_report`]
/// (M-12: eliminates silent partial-commit ambiguity and guarantees honest users' nonces are NEVER
/// burned for rolled-back transactions).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParallelBatchReport {
    /// Total number of valid confidential transfers committed across all buckets.
    pub committed_txs: usize,
    /// Per-bucket `(bucket_id, committed_count)` for every bucket that committed >= 1 valid tx.
    pub committed_buckets: Vec<(usize, usize)>,
    /// Per-bucket `(bucket_id, failed_tx_index_in_bucket, err)` for every bucket that encountered
    /// an error (preceding valid txs in that bucket are checkpoint-committed alongside their
    /// nonces; the offending tx burns ONLY its own nonce; post-break txs preserve nonces + triples).
    pub rejected_buckets: Vec<(usize, usize, FastEngineError)>,
}

/// Multi-core parallel sharded IT-MPC shielded ledger cluster (`(3, 4)` Shamir threshold).
///
/// Inspired by **Solana Sealevel** and **Bitcoin Core `CCheckQueue`**:
/// partitions incoming confidential transfers by disjoint `bucket_id` and executes all buckets
/// simultaneously across all available CPU cores (`std::thread::available_parallelism()`) via
/// `std::thread::scope` with **zero lock contention** and **zero per-transfer heap allocations**.
pub struct FastShieldedCluster {
    buckets: Vec<FastAnonymityBucket>,
    bucket_minted: Vec<u128>,
    /// Independent per-validator per-(bucket, slot) sender auth keys (C-26).
    sender_keys: Vec<[[[u8; 32]; FAST_BUCKET_SIZE]; FAST_NUM_VALIDATORS]>,
    /// Strictly monotonic highest seen authenticated nonce per `(bucket, slot)` (C-26: blocks
    /// zero-amount or failed-transfer replay Beaver-triple DoS!).
    last_seen_nonce: Vec<[u64; FAST_BUCKET_SIZE]>,
}

impl fmt::Debug for FastShieldedCluster {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FastShieldedCluster")
            .field("num_buckets", &self.buckets.len())
            .field("sender_keys", &"<REDACTED>")
            .finish()
    }
}

impl Drop for FastShieldedCluster {
    fn drop(&mut self) {
        for b in self.sender_keys.iter_mut() {
            for v in b.iter_mut() {
                for slot_k in v.iter_mut() {
                    zeroize_slice(slot_k);
                }
            }
        }
    }
}

impl FastShieldedCluster {
    /// Initialize a shielded cluster with `num_buckets` anonymity buckets of 16 accounts each.
    /// Every account starts with a fresh `(3, 4)` Shamir sharing of `0` and independent
    /// per-validator sender auth keys.
    pub fn new(num_buckets: usize) -> Result<Self, FastEngineError> {
        if num_buckets == 0 {
            return Err(FastEngineError::InvalidParameters("num_buckets must be >= 1"));
        }
        let total_accounts = num_buckets
            .checked_mul(FAST_BUCKET_SIZE)
            .ok_or(FastEngineError::InvalidParameters("num_buckets overflow"))?;
        let rand_len = total_accounts
            .checked_mul(2)
            .ok_or(FastEngineError::InvalidParameters("num_buckets overflow"))?;
        let mut rands = vec![0u128; rand_len];
        fill_random_field_elems(&mut rands);

        let mut buckets = Vec::with_capacity(num_buckets);
        let mut r_idx = 0usize;
        for _ in 0..num_buckets {
            let mut balances = [[0u128; 4]; FAST_BUCKET_SIZE];
            for slot in balances.iter_mut() {
                *slot = Lagrange3Of4::eval_poly(0, rands[r_idx], rands[r_idx + 1]);
                r_idx += 2;
            }
            buckets.push(FastAnonymityBucket { balances });
        }
        zeroize_u128_slice(&mut rands);

        // Provision independent per-validator per-account auth keys.
        let key_bytes = total_accounts
            .checked_mul(FAST_NUM_VALIDATORS * 32)
            .ok_or(FastEngineError::InvalidParameters("sender_keys overflow"))?;
        let mut raw_keys = vec![0u8; key_bytes];
        fill_os_random(&mut raw_keys);
        let mut sender_keys =
            vec![[[[0u8; 32]; FAST_BUCKET_SIZE]; FAST_NUM_VALIDATORS]; num_buckets];
        let mut off = 0usize;
        for b in sender_keys.iter_mut() {
            for v in b.iter_mut() {
                for slot_k in v.iter_mut() {
                    slot_k.copy_from_slice(&raw_keys[off..off + 32]);
                    off += 32;
                }
            }
        }
        zeroize_slice(&mut raw_keys);

        Ok(Self {
            buckets,
            bucket_minted: vec![0u128; num_buckets],
            sender_keys,
            last_seen_nonce: vec![[0u64; FAST_BUCKET_SIZE]; num_buckets],
        })
    }

    /// Sign `req` with `nonce` using the sender's 4 independent per-validator auth keys (C-26).
    pub fn sign_request(
        &self,
        req: &mut FastTransferRequest,
        nonce: u64,
    ) -> Result<(), FastEngineError> {
        if req.bucket_id >= self.buckets.len() {
            return Err(FastEngineError::InvalidBucket {
                bucket_id: req.bucket_id,
            });
        }
        if req.sender_slot >= FAST_BUCKET_SIZE {
            return Err(FastEngineError::InvalidSlot {
                slot: req.sender_slot,
            });
        }
        req.nonce = nonce;
        for vid in 0..FAST_NUM_VALIDATORS {
            req.sender_auth_tags[vid] = compute_shielded_request_validator_auth(
                vid as u32,
                &self.sender_keys[req.bucket_id][vid][req.sender_slot],
                req.bucket_id,
                req.sender_slot,
                nonce,
                &req.v_bits,
                &req.r_bits,
                &req.selector_shares,
            )?;
        }
        Ok(())
    }

    /// Verify per-validator sender auth tags on `req` (every validator checks ONLY its own key
    /// and its own share view) BEFORE any Beaver triples are consumed (C-26).
    fn verify_request_auth(&self, req: &FastTransferRequest) -> Result<(), FastEngineError> {
        if req.bucket_id >= self.buckets.len() {
            return Err(FastEngineError::InvalidBucket {
                bucket_id: req.bucket_id,
            });
        }
        if req.sender_slot >= FAST_BUCKET_SIZE {
            return Err(FastEngineError::InvalidSlot {
                slot: req.sender_slot,
            });
        }
        for vid in 0..FAST_NUM_VALIDATORS {
            let expected = compute_shielded_request_validator_auth(
                vid as u32,
                &self.sender_keys[req.bucket_id][vid][req.sender_slot],
                req.bucket_id,
                req.sender_slot,
                req.nonce,
                &req.v_bits,
                &req.r_bits,
                &req.selector_shares,
            )?;
            if !ct_eq_16(&expected, &req.sender_auth_tags[vid]) {
                return Err(FastEngineError::InvalidTx {
                    index: 0,
                    reason: "invalid shielded sender authorization",
                });
            }
        }
        Ok(())
    }

    /// Verify `(3, 4)` Shamir degree-2 polynomial consistency across all 48 input share arrays
    /// (`v_bits`, `r_bits`, `selector_shares`) BEFORE burning any sender nonce or consuming any
    /// Beaver triples (`MED-12`: prevents a single compromised validator `f = 1` forging its
    /// symmetric `sender_auth_tags[vid]` from burning honest nonces, draining 68 Beaver triples,
    /// or aborting a bucket batch).
    #[inline]
    fn verify_request_degree2(req: &FastTransferRequest) -> Result<(), FastEngineError> {
        for bit in &req.v_bits {
            Lagrange3Of4::verify_degree2(bit)?;
        }
        for bit in &req.r_bits {
            Lagrange3Of4::verify_degree2(bit)?;
        }
        for sel in &req.selector_shares {
            Lagrange3Of4::verify_degree2(sel)?;
        }
        Ok(())
    }

    /// Number of anonymity buckets.
    #[inline]
    pub fn num_buckets(&self) -> usize {
        self.buckets.len()
    }

    /// Total accounts (`num_buckets * FAST_BUCKET_SIZE`).
    #[inline]
    pub fn total_accounts(&self) -> usize {
        self.buckets.len() * FAST_BUCKET_SIZE
    }

    /// Mint an initial confidential balance into `(bucket_id, slot)` using fresh `(3, 4)` shares.
    ///
    /// Enforces `existing_balance + amount <= 2^16 - 1` and safe bucket supply cap `<= 2^16 - 1`.
    pub fn mint_balance(
        &mut self,
        bucket_id: usize,
        slot: usize,
        amount: u128,
    ) -> Result<(), FastEngineError> {
        let max_val = (1u128 << FAST_RANGE_BITS) - 1;
        if amount > max_val {
            return Err(FastEngineError::InvalidParameters(
                "mint amount exceeds 2^16 - 1",
            ));
        }
        if slot >= FAST_BUCKET_SIZE {
            return Err(FastEngineError::InvalidSlot { slot });
        }
        let bucket = self
            .buckets
            .get_mut(bucket_id)
            .ok_or(FastEngineError::InvalidBucket { bucket_id })?;
        let existing = Lagrange3Of4::reconstruct_and_verify(&bucket.balances[slot])?;
        if existing.checked_add(amount).is_none_or(|sum| sum > max_val) {
            return Err(FastEngineError::InvalidParameters(
                "existing balance + mint amount exceeds 2^16 - 1",
            ));
        }
        if self.bucket_minted[bucket_id]
            .checked_add(amount)
            .is_none_or(|sum| sum > max_val)
        {
            return Err(FastEngineError::InvalidParameters(
                "bucket supply would exceed safe 2^16 - 1 cap",
            ));
        }
        let mut delta = Lagrange3Of4::split_secret(amount)?;
        bucket.balances[slot] = share4_add(&bucket.balances[slot], &delta);
        self.bucket_minted[bucket_id] += amount;
        zeroize_share4(&mut delta);
        Ok(())
    }

    /// Read-only view of the `(3, 4)` Shamir balance shares for `(bucket_id, slot)`.
    pub fn balance_shares(
        &self,
        bucket_id: usize,
        slot: usize,
    ) -> Result<&Share4, FastEngineError> {
        if slot >= FAST_BUCKET_SIZE {
            return Err(FastEngineError::InvalidSlot { slot });
        }
        let bucket = self
            .buckets
            .get(bucket_id)
            .ok_or(FastEngineError::InvalidBucket { bucket_id })?;
        Ok(&bucket.balances[slot])
    }

    /// Reconstruct and degree-2-verify the balance of `(bucket_id, slot)` (for auditing/testing).
    pub fn reconstruct_balance(
        &self,
        bucket_id: usize,
        slot: usize,
    ) -> Result<u128, FastEngineError> {
        let shares = self.balance_shares(bucket_id, slot)?;
        Lagrange3Of4::reconstruct_and_verify(shares)
    }

    /// Execute a single confidential transfer atomically (rolls back automatically on any error).
    /// Enforces per-sender split-verifier auth, `(3, 4)` degree-2 share consistency (`MED-12`),
    /// and monotonic nonce replay check BEFORE burning any nonce or consuming any Beaver triples.
    pub fn execute_single_transfer(
        &mut self,
        req: &FastTransferRequest,
        pool: &mut FastBeaverPool,
    ) -> Result<(), FastEngineError> {
        self.verify_request_auth(req)?;
        Self::verify_request_degree2(req)?;
        if req.nonce == 0 || req.nonce <= self.last_seen_nonce[req.bucket_id][req.sender_slot] {
            return Err(FastEngineError::InvalidTx {
                index: 0,
                reason: "non-monotonic or replayed shielded nonce",
            });
        }
        let bucket = self
            .buckets
            .get_mut(req.bucket_id)
            .ok_or(FastEngineError::InvalidBucket {
                bucket_id: req.bucket_id,
            })?;
        if pool.triples.len() < TRIPLES_PER_SHIELDED_TX {
            return Err(FastEngineError::BeaverPoolExhausted {
                needed: TRIPLES_PER_SHIELDED_TX,
                available: pool.triples.len(),
            });
        }
        // Burn authenticated nonce BEFORE consuming triples so replaying a bad tx never drains triples.
        self.last_seen_nonce[req.bucket_id][req.sender_slot] = req.nonce;
        let new_len = pool.triples.len() - TRIPLES_PER_SHIELDED_TX;
        let mut staged = bucket.balances;
        let res = execute_transfer_on_bucket_state(
            &mut staged,
            req,
            &mut pool.triples[new_len..],
        );
        // Unconditionally truncate and zeroize the consumed triple range (strict single-use).
        pool.triples.truncate(new_len);
        match res {
            Ok(()) => {
                bucket.balances = staged;
                zeroize_share4_slice(&mut staged);
                Ok(())
            }
            Err(e) => {
                zeroize_share4_slice(&mut staged);
                Err(e)
            }
        }
    }

    /// Execute a batch of confidential transfers across disjoint anonymity buckets in parallel,
    /// returning a structured [`ParallelBatchReport`] enumerating every committed and rejected
    /// bucket (M-12).
    ///
    /// Guarantees:
    /// - Preceding valid transfers in a bucket are checkpoint-committed alongside their nonces
    ///   (a later malicious transfer in the same 16-slot bucket can NEVER roll back an honest
    ///   user's transfer while burning its nonce).
    /// - A rejected transfer leaves bucket balances at the last valid checkpoint while burning
    ///   ONLY its own nonce against replay Beaver-triple drain.
    /// - All unexecuted post-break transfers preserve both their nonces and Beaver triples.
    pub fn execute_parallel_batch_with_report(
        &mut self,
        requests: &[FastTransferRequest],
        pool: &mut FastBeaverPool,
    ) -> Result<ParallelBatchReport, FastEngineError> {
        if requests.is_empty() {
            return Ok(ParallelBatchReport {
                committed_txs: 0,
                committed_buckets: Vec::new(),
                rejected_buckets: Vec::new(),
            });
        }
        let num_buckets = self.buckets.len();

        // 1. Validate bucket/slot indices, per-sender auth, `(3, 4)` degree-2 share consistency
        //    (`MED-12`), and strictly monotonic nonces BEFORE burning nonces or consuming triples.
        let mut staged_nonces = self.last_seen_nonce.clone();
        let mut per_bucket: Vec<Vec<&FastTransferRequest>> = vec![Vec::new(); num_buckets];
        let mut pre_rejected: Vec<(usize, FastEngineError)> = Vec::new();
        let mut valid_request_count = 0usize;
        for (idx, req) in requests.iter().enumerate() {
            if req.bucket_id >= num_buckets {
                return Err(FastEngineError::InvalidBucket {
                    bucket_id: req.bucket_id,
                });
            }
            if req.sender_slot >= FAST_BUCKET_SIZE {
                return Err(FastEngineError::InvalidSlot {
                    slot: req.sender_slot,
                });
            }
            self.verify_request_auth(req).map_err(|_| FastEngineError::InvalidTx {
                index: idx,
                reason: "invalid shielded sender authorization",
            })?;
            // MED-12: Reject any single-validator share corruption BEFORE burning the sender's
            // nonce, BEFORE consuming 68 Beaver triples, and WITHOUT aborting honest sibling txs
            // in the same bucket!
            if let Err(deg_err) = Self::verify_request_degree2(req) {
                pre_rejected.push((req.bucket_id, deg_err));
                continue;
            }
            if req.nonce == 0 || req.nonce <= staged_nonces[req.bucket_id][req.sender_slot] {
                return Err(FastEngineError::InvalidTx {
                    index: idx,
                    reason: "non-monotonic or replayed shielded nonce",
                });
            }
            staged_nonces[req.bucket_id][req.sender_slot] = req.nonce;
            per_bucket[req.bucket_id].push(req);
            valid_request_count += 1;
        }

        if valid_request_count == 0 {
            let rejected_buckets = pre_rejected
                .into_iter()
                .map(|(bid, err)| (bid, 0usize, err))
                .collect();
            return Ok(ParallelBatchReport {
                committed_txs: 0,
                committed_buckets: Vec::new(),
                rejected_buckets,
            });
        }

        // 2. Verify aggregate Beaver triple availability before spawning threads.
        let total_triples = valid_request_count
            .checked_mul(TRIPLES_PER_SHIELDED_TX)
            .ok_or(FastEngineError::InvalidParameters(
                "shielded batch request count overflow",
            ))?;
        if pool.triples.len() < total_triples {
            return Err(FastEngineError::BeaverPoolExhausted {
                needed: total_triples,
                available: pool.triples.len(),
            });
        }
        // Save pre-batch nonces so innocent buckets/slots are restored on rollback (M-19 / M-12).
        let prev_nonces = self.last_seen_nonce.clone();
        self.last_seen_nonce = staged_nonces;

        // 3. Zero-copy slice partitioning: carve disjoint `&mut [FastBeaverTriple]` slices directly
        //    out of `pool.triples` with zero heap allocation or copying.
        let new_pool_len = pool.triples.len() - total_triples;
        let mut triple_tail = &mut pool.triples[new_pool_len..];

        let mut active_jobs: Vec<(
            usize,
            [Share4; FAST_BUCKET_SIZE],
            Vec<&FastTransferRequest>,
            &mut [FastBeaverTriple],
            usize,
        )> = Vec::new();
        let mut rel_offset = 0usize;
        for (bucket_id, bucket_reqs) in per_bucket.into_iter().enumerate() {
            if bucket_reqs.is_empty() {
                continue;
            }
            let needed = bucket_reqs.len() * TRIPLES_PER_SHIELDED_TX;
            let (bucket_triples, rest) = triple_tail.split_at_mut(needed);
            triple_tail = rest;
            let staged_balances = self.buckets[bucket_id].balances;
            active_jobs.push((bucket_id, staged_balances, bucket_reqs, bucket_triples, rel_offset));
            rel_offset += needed;
        }

        let cores = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1);
        let worker_count = cores.min(active_jobs.len()).max(1);
        let chunk_size = active_jobs.len().div_ceil(worker_count);

        // 4. Execute all disjoint bucket lanes simultaneously across `worker_count` OS threads.
        //    `execute_transfer_on_bucket_state` mutates `staged_balances` ONLY on Ok(()), so
        //    every preceding valid transfer is cleanly checkpointed even if a later transfer fails (M-12).
        struct BucketExecResult {
            bucket_id: usize,
            rel_offset: usize,
            total_triples: usize,
            consumed_triples: usize,
            txs_attempted: usize,
            txs_committed: usize,
            err: Option<FastEngineError>,
        }
        let worker_results: Vec<Vec<BucketExecResult>> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(worker_count);
            for job_chunk in active_jobs.chunks_mut(chunk_size) {
                handles.push(scope.spawn(move || {
                    let mut out = Vec::with_capacity(job_chunk.len());
                    for (bucket_id, staged_balances, bucket_reqs, triples_slice, job_offset) in
                        job_chunk.iter_mut()
                    {
                        let mut attempted = 0usize;
                        let mut committed = 0usize;
                        let mut bucket_err: Option<FastEngineError> = None;
                        for (req, tx_triples) in bucket_reqs
                            .iter()
                            .zip(triples_slice.chunks_exact_mut(TRIPLES_PER_SHIELDED_TX))
                        {
                            attempted += 1;
                            match execute_transfer_on_bucket_state(
                                staged_balances,
                                req,
                                tx_triples,
                            ) {
                                Ok(()) => committed += 1,
                                Err(e) => {
                                    bucket_err = Some(e);
                                    break;
                                }
                            }
                        }
                        out.push(BucketExecResult {
                            bucket_id: *bucket_id,
                            rel_offset: *job_offset,
                            total_triples: bucket_reqs.len() * TRIPLES_PER_SHIELDED_TX,
                            consumed_triples: attempted * TRIPLES_PER_SHIELDED_TX,
                            txs_attempted: attempted,
                            txs_committed: committed,
                            err: bucket_err,
                        });
                    }
                    out
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().expect("shielded MPC worker thread panicked"))
                .collect()
        });

        // 5. M-12 / M-17: Commit every valid checkpointed prefix per bucket (matching its burned
        //    nonces 1:1), burn ONLY the offending tx's nonce on failure, preserve all unexecuted
        //    post-break nonces and Beaver triples, and return a complete ParallelBatchReport!
        let flat_results: Vec<BucketExecResult> = worker_results.into_iter().flatten().collect();
        let any_err = flat_results.iter().any(|r| r.err.is_some());

        let mut committed_txs = 0usize;
        let mut committed_buckets = Vec::new();
        let mut rejected_buckets = Vec::new();

        if any_err {
            let mut triple_ranges: Vec<(usize, usize, usize)> =
                Vec::with_capacity(flat_results.len());
            for (job, res) in active_jobs.into_iter().zip(flat_results.into_iter()) {
                let (bucket_id, mut staged, bucket_reqs, _, _) = job;
                debug_assert_eq!(bucket_id, res.bucket_id);
                triple_ranges.push((res.rel_offset, res.consumed_triples, res.total_triples));
                if res.txs_committed > 0 {
                    // M-12: Commit all valid checkpointed transfers in this bucket so honest users'
                    // valid transfers are NEVER rolled back while their nonces are burned!
                    self.buckets[bucket_id].balances = staged;
                    committed_txs += res.txs_committed;
                    committed_buckets.push((bucket_id, res.txs_committed));
                }
                if let Some(err) = res.err {
                    // Restore unexecuted post-break nonces; burn ONLY committed valid prefix + the
                    // single offending tx whose Beaver triples were actually consumed.
                    self.last_seen_nonce[bucket_id] = prev_nonces[bucket_id];
                    for req in bucket_reqs.iter().take(res.txs_attempted) {
                        if req.nonce > self.last_seen_nonce[bucket_id][req.sender_slot] {
                            self.last_seen_nonce[bucket_id][req.sender_slot] = req.nonce;
                        }
                    }
                    rejected_buckets.push((bucket_id, res.txs_committed, err));
                }
                zeroize_share4_slice(&mut staged);
            }
            // Compact untouched post-break triples leftward (`write_pos <= src` invariant holds
            // strictly) and truncate ONLY the actually consumed triples!
            let mut write_pos = new_pool_len;
            for &(job_offset, consumed, total) in &triple_ranges {
                let unused_start = new_pool_len + job_offset + consumed;
                let unused_end = new_pool_len + job_offset + total;
                for src in unused_start..unused_end {
                    if write_pos != src {
                        pool.triples.swap(write_pos, src);
                    }
                    write_pos += 1;
                }
            }
            pool.triples.truncate(write_pos);
            for (bid, err) in pre_rejected {
                let committed_in_b = committed_buckets
                    .iter()
                    .find(|&&(b, _)| b == bid)
                    .map(|&(_, c)| c)
                    .unwrap_or(0);
                rejected_buckets.push((bid, committed_in_b, err));
            }
            return Ok(ParallelBatchReport {
                committed_txs,
                committed_buckets,
                rejected_buckets,
            });
        }

        for (job, res) in active_jobs.into_iter().zip(flat_results.into_iter()) {
            let (bucket_id, mut staged, _, _, _) = job;
            self.buckets[bucket_id].balances = staged;
            committed_txs += res.txs_committed;
            committed_buckets.push((bucket_id, res.txs_committed));
            zeroize_share4_slice(&mut staged);
        }
        pool.triples.truncate(new_pool_len);
        for (bid, err) in pre_rejected {
            let committed_in_b = committed_buckets
                .iter()
                .find(|&&(b, _)| b == bid)
                .map(|&(_, c)| c)
                .unwrap_or(0);
            rejected_buckets.push((bid, committed_in_b, err));
        }

        Ok(ParallelBatchReport {
            committed_txs,
            committed_buckets,
            rejected_buckets,
        })
    }

    /// Execute a batch of confidential transfers across disjoint anonymity buckets in parallel
    /// across all available CPU cores via `std::thread::scope` with zero lock contention and
    /// zero Beaver-triple memory copies.
    ///
    /// Delegates to [`Self::execute_parallel_batch_with_report`], returning `Ok(committed_txs)`
    /// if every bucket succeeded or `Err(first_err)` if any bucket encountered a failing transfer.
    /// Callers requiring exact per-bucket commit/reject visibility should call
    /// [`Self::execute_parallel_batch_with_report`] directly (M-12).
    pub fn execute_parallel_batch(
        &mut self,
        requests: &[FastTransferRequest],
        pool: &mut FastBeaverPool,
    ) -> Result<usize, FastEngineError> {
        let report = self.execute_parallel_batch_with_report(requests, pool)?;
        if let Some((_, _, first_err)) = report.rejected_buckets.into_iter().next() {
            return Err(first_err);
        }
        Ok(report.committed_txs)
    }
}

// ============================================================================
// 8. Live Speed Benchmarks (`run_speed_benchmarks` -> `SpeedBenchmarkReport`)
// ============================================================================

/// Real measured throughput and bandwidth telemetry produced by [`run_speed_benchmarks`].
#[derive(Debug, Clone)]
pub struct SpeedBenchmarkReport {
    /// Measured Express-lane 4-validator 2-phase BFT execution throughput (tx/s, excl. prep).
    pub express_tps: f64,
    /// Combined Express-lane throughput including batch signing + mempool gossip prep (B-02).
    pub express_total_tps: f64,
    /// Express-lane prep duration (batch construction + split-verifier signing + mempool gossip).
    pub express_prep_secs: f64,
    /// Measured Shielded-lane multi-core `(3, 4)` IT-MPC online-only throughput (tx/s, excl. offline triples).
    pub shielded_tps: f64,
    /// Combined Shielded-lane throughput including offline Beaver triple generation + client signing (B-02).
    pub shielded_total_tps: f64,
    /// Shielded-lane offline prep duration (Beaver pool provisioning + Shamir request generation + signing).
    pub shielded_prep_secs: f64,
    /// Measured BIP-152 compact batch relay bandwidth reduction ratio (`full_bytes / compact_bytes`).
    pub compact_relay_bandwidth_ratio: f64,
    /// Number of hardware CPU threads used by parallel workers.
    pub cores_used: usize,
    /// Total Express transactions committed during the timed benchmark.
    pub express_txs_committed: usize,
    /// Wall-clock duration of the Express execution loop in seconds.
    pub express_elapsed_secs: f64,
    /// Total Shielded 16-bit confidential transfers committed during the timed benchmark.
    pub shielded_txs_committed: usize,
    /// Wall-clock duration of the Shielded online MPC phase in seconds.
    pub shielded_elapsed_secs: f64,
    /// Full wire size in bytes of an 88-byte `CompactTx` batch (24B body + 64B split-verifier auth).
    pub full_batch_bytes: usize,
    /// Compact wire size in bytes of the corresponding 8-byte short-ID [`CompactBatchProposal`].
    pub compact_batch_bytes: usize,
}

impl fmt::Display for SpeedBenchmarkReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "=== Vernam (VRNM) Fast Engine In-Process Shared-Memory Microbenchmarks ({} cores; zero TCP/disk) ===",
            self.cores_used
        )?;
        writeln!(
            f,
            "  Express 4-Val BFT (in-RAM) : {:>12.0} tx/s exec-only ({} txs in {:.4}s) | {:>10.0} tx/s prep+exec (prep {:.4}s)",
            self.express_tps,
            self.express_txs_committed,
            self.express_elapsed_secs,
            self.express_total_tps,
            self.express_prep_secs
        )?;
        writeln!(
            f,
            "  Shielded IT-MPC (in-RAM)   : {:>12.0} tx/s online-only ({} txs in {:.4}s) | {:>10.0} tx/s prep+online (offline prep {:.4}s)",
            self.shielded_tps,
            self.shielded_txs_committed,
            self.shielded_elapsed_secs,
            self.shielded_total_tps,
            self.shielded_prep_secs
        )?;
        write!(
            f,
            "  Compact Relay Ratio        : {:>12.2}x ({} B full 88B signed txs -> {} B compact 8B short-IDs)",
            self.compact_relay_bandwidth_ratio, self.full_batch_bytes, self.compact_batch_bytes
        )
    }
}

/// Run in-process shared-memory microbenchmarks (B-06: zero TCP sockets, zero disk persistence)
/// reporting BOTH execution-only and combined `prep + exec` throughput (B-02) for:
/// 1. 4-validator in-memory 2-phase batched BFT Express lane (`FastExpressCluster` with per-sender
///    split-verifier auth, directed CW block seals, full 256-bit block tags, and BIP-152 compact relay),
/// 2. Multi-core sharded `(3, 4)` 16-bit IT-MPC Shielded lane (`FastShieldedCluster` + pre-MPC
///    sender auth + `FastBeaverPool`),
/// 3. BIP-152 compact relay wire bandwidth compression ratio.
pub fn run_speed_benchmarks() -> SpeedBenchmarkReport {
    let cores_used = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);

    // ------------------------------------------------------------------------
    // Benchmark 1: Express Lane (In-process shared-memory 4-validator 2-phase BFT + Compact Relay)
    // ------------------------------------------------------------------------
    let num_accounts = 2_000usize;
    let num_batches = 10usize;
    let batch_size = 5_000usize;
    let total_express_txs = num_batches * batch_size;

    // B-04: Start `express_prep_start` BEFORE `FastExpressCluster::new(...)` so `express_prep_secs`
    // and `express_total_tps` honestly include cluster OTP/CW link-deck & seal-key provisioning
    // as well as batch construction, per-sender signing, and mempool gossip.
    let express_prep_start = Instant::now();
    let initial_balances = vec![1_000_000u64; num_accounts];
    let mut express = FastExpressCluster::new(initial_balances, num_batches + 2);

    // Pre-build deterministic valid signed batches with strictly monotonic page_ids per sender (timed for B-02/B-04).
    let mut next_page = vec![1u64; num_accounts];
    let mut batches: Vec<Vec<CompactTx>> = Vec::with_capacity(num_batches);
    for b in 0..num_batches {
        let mut txs = Vec::with_capacity(batch_size);
        for i in 0..batch_size {
            let sender = ((b * batch_size + i) % num_accounts) as u32;
            let recipient = ((sender as usize + 1) % num_accounts) as u32;
            let page_id = next_page[sender as usize];
            next_page[sender as usize] += 1;
            let mut tx = CompactTx::new(sender, recipient, 1, page_id);
            express.sign_tx(&mut tx).expect("sign_tx must succeed");
            txs.push(tx);
        }
        // Pre-gossip batch into all 4 validators' mempools (mirrors steady-state P2P mempool sync).
        express
            .gossip_to_mempools(&txs)
            .expect("mempool gossip must succeed");
        batches.push(txs);
    }
    let express_prep_secs = express_prep_start.elapsed().as_secs_f64().max(1e-9);

    let mut full_batch_bytes = 0usize;
    let mut compact_batch_bytes = 0usize;
    let mut compact_relay_bandwidth_ratio = 1.0f64;

    let express_start = Instant::now();
    for (idx, batch) in batches.iter().enumerate() {
        let (_cert, proposal) = express
            .commit_compact_batch(batch)
            .expect("express compact batch commit must succeed");
        if idx == 0 {
            full_batch_bytes = CompactBatchProposal::full_block_wire_bytes(proposal.tx_count());
            compact_batch_bytes = proposal.wire_bytes();
            compact_relay_bandwidth_ratio = proposal.bandwidth_ratio();
        }
    }
    let express_elapsed_secs = express_start.elapsed().as_secs_f64().max(1e-9);
    let express_tps = (total_express_txs as f64) / express_elapsed_secs;
    let express_total_tps = (total_express_txs as f64) / (express_prep_secs + express_elapsed_secs);

    // ------------------------------------------------------------------------
    // Benchmark 2: Shielded Lane (In-process multi-core parallel (3, 4) 16-bit IT-MPC)
    // ------------------------------------------------------------------------
    let num_buckets = (cores_used * 4).max(16);
    let txs_per_bucket = 64usize;
    let total_shielded_txs = num_buckets * txs_per_bucket;

    let mut shielded =
        FastShieldedCluster::new(num_buckets).expect("shielded cluster creation must succeed");
    let initial_bal = 3_000u128;
    for b in 0..num_buckets {
        for slot in 0..FAST_BUCKET_SIZE {
            shielded
                .mint_balance(b, slot, initial_bal)
                .expect("mint must succeed");
        }
    }

    // Offline client request generation + signing + offline Beaver triple pool provisioning (timed for B-02).
    let shielded_prep_start = Instant::now();
    let mut pool = FastBeaverPool::new(total_shielded_txs * TRIPLES_PER_SHIELDED_TX);
    let mut requests = Vec::with_capacity(total_shielded_txs);
    let mut tracked_bal = vec![[initial_bal; FAST_BUCKET_SIZE]; num_buckets];
    let mut next_nonce = vec![[1u64; FAST_BUCKET_SIZE]; num_buckets];
    for b in 0..num_buckets {
        for i in 0..txs_per_bucket {
            let sender = i % FAST_BUCKET_SIZE;
            let recipient = (sender + 1) % FAST_BUCKET_SIZE;
            let amount = 5u128;
            let mut req =
                FastTransferRequest::new(b, sender, tracked_bal[b][sender], recipient, amount)
                    .expect("valid request");
            let nonce = next_nonce[b][sender];
            next_nonce[b][sender] += 1;
            shielded
                .sign_request(&mut req, nonce)
                .expect("sign_request must succeed");
            tracked_bal[b][sender] -= amount;
            tracked_bal[b][recipient] += amount;
            requests.push(req);
        }
    }
    let shielded_prep_secs = shielded_prep_start.elapsed().as_secs_f64().max(1e-9);

    let shielded_start = Instant::now();
    let committed = shielded
        .execute_parallel_batch(&requests, &mut pool)
        .expect("parallel shielded batch must succeed");
    let shielded_elapsed_secs = shielded_start.elapsed().as_secs_f64().max(1e-9);
    let shielded_tps = (committed as f64) / shielded_elapsed_secs;
    let shielded_total_tps = (committed as f64) / (shielded_prep_secs + shielded_elapsed_secs);

    SpeedBenchmarkReport {
        express_tps,
        express_total_tps,
        express_prep_secs,
        shielded_tps,
        shielded_total_tps,
        shielded_prep_secs,
        compact_relay_bandwidth_ratio,
        cores_used,
        express_txs_committed: total_express_txs,
        express_elapsed_secs,
        shielded_txs_committed: committed,
        shielded_elapsed_secs,
        full_batch_bytes,
        compact_batch_bytes,
    }
}

// ============================================================================
// Comprehensive Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_compact_tx_roundtrip_and_size() {
        assert_eq!(std::mem::size_of::<CompactTx>(), COMPACT_TX_SIZE);
        let mut tx = CompactTx::new(42, 999_999, 123_456_789_012_345, 77_777);
        tx.auth_tags[0] = [0xA5; 16];
        let bytes = tx.to_bytes();
        assert_eq!(bytes.len(), COMPACT_TX_SIZE);
        let decoded = CompactTx::from_bytes(&bytes);
        assert_eq!(decoded, tx);

        // Distinct transactions map to distinct (w0, w1) canonical field word pairs.
        let tx2 = CompactTx::new(42, 999_999, 123_456_789_012_346, 77_777);
        let (w0_a, w1_a) = tx.to_field_words();
        let (w0_b, w1_b) = tx2.to_field_words();
        assert!(w0_a < PRIME_P && w1_a < PRIME_P);
        assert!(w0_b < PRIME_P && w1_b < PRIME_P);
        assert_ne!((w0_a, w1_a), (w0_b, w1_b));
    }

    #[test]
    fn test_compact_batch_relay_bandwidth_and_reconstruction() {
        let key = RoundShortIdKey::generate();
        let mut leader_mp = FastMempool::with_capacity(key.duplicate_for_round(), 1024);
        let mut follower_mp = FastMempool::with_capacity(key.duplicate_for_round(), 1024);

        let txs: Vec<CompactTx> = (0..1_000u32)
            .map(|i| CompactTx::new(i % 500, (i + 1) % 500, (i as u64) + 10, (i as u64) + 1))
            .collect();

        leader_mp.insert_batch(&txs).unwrap();
        // Follower has 998 of 1,000 txs (simulate 2 mempool misses for fallback testing).
        follower_mp.insert_batch(&txs[..998]).unwrap();

        let (seal_key, verify_key) = FastCwKey::generate_directed_pair();
        let (proposal, cw_seal) = leader_mp.build_compact_proposal(
            1,
            0,
            1,
            FAST_GENESIS_TAG,
            &txs,
            seal_key,
        );

        // Wire serialization roundtrip.
        let wire = proposal.to_bytes();
        let decoded_prop = CompactBatchProposal::from_bytes(&wire).unwrap();
        assert_eq!(decoded_prop, proposal);

        // Verify strong bandwidth savings (88B signed full txs -> 8B short IDs).
        let ratio = proposal.bandwidth_ratio();
        assert!(
            ratio > 2.95,
            "expected > 2.95x compact relay bandwidth savings, got {ratio:.2}x"
        );

        // Reconstruct with 2 misses -> exact missing indices reported -> patch -> exact match!
        let mut reconstructed = Vec::new();
        let missing = follower_mp
            .reconstruct_batch(&decoded_prop, &mut reconstructed)
            .expect_err("expected 2 missing txs");
        assert_eq!(missing, vec![998, 999]);

        follower_mp
            .patch_missing_txs(&mut reconstructed, &[(998, txs[998]), (999, txs[999])])
            .unwrap();
        assert_eq!(reconstructed, txs);

        // Verify both full 256-bit public block_tag (H-23) and single-use CW seal (binding leader_id=1).
        let expected_public =
            compute_fast_public_block_tag(&FAST_GENESIS_TAG, 1, 0, 1, &reconstructed);
        assert!(ct_eq_32(&expected_public, &decoded_prop.block_tag));
        let computed =
            verify_key.seal_batch_consume(&FAST_GENESIS_TAG, 1, 0, 1, &reconstructed);
        assert!(ct_eq_16(&computed, &cw_seal));

        // Now with 100% mempool hit, reconstruction succeeds immediately with zero misses.
        let mut hit_buf = Vec::new();
        follower_mp
            .reconstruct_batch(&decoded_prop, &mut hit_buf)
            .expect("100% mempool hit must succeed");
        assert_eq!(hit_buf, txs);
    }

    #[test]
    fn test_fast_express_cluster_10k_txs_and_rejection_invariants() {
        let num_accounts = 1_000usize;
        let initial = vec![10_000u64; num_accounts];
        let mut cluster = FastExpressCluster::new(initial, 20);

        // Commit 10,000 signed transactions across 4 validators (2 batches x 5,000 txs).
        let mut next_page = vec![1u64; num_accounts];
        let mut expected_bal = vec![10_000u64; num_accounts];

        for batch_num in 0..2 {
            let mut txs = Vec::with_capacity(5_000);
            for i in 0..5_000 {
                let s = (batch_num * 5_000 + i) % num_accounts;
                let r = (s + 7) % num_accounts;
                let amt = ((i % 13) + 1) as u64;
                let pid = next_page[s];
                next_page[s] += 1;
                expected_bal[s] -= amt;
                expected_bal[r] += amt;
                let mut tx = CompactTx::new(s as u32, r as u32, amt, pid);
                cluster.sign_tx(&mut tx).unwrap();
                txs.push(tx);
            }
            cluster.gossip_to_mempools(&txs).unwrap();
            let (cert, proposal) = cluster.commit_compact_batch(&txs).unwrap();
            assert_eq!(cert.height, (batch_num + 1) as u64);
            assert_eq!(cert.tx_count, 5_000);
            assert_eq!(cert.commit_quorum, 4);
            assert!(proposal.bandwidth_ratio() > 2.95);
        }

        // All 4 validators agree bit-for-bit on all 1,000 account balances and chain tip.
        let tip = cluster.tip_tag();
        for vid in 0..FAST_NUM_VALIDATORS {
            let ledger = cluster.validator_ledger(vid);
            assert_eq!(ledger.height, 2);
            assert_eq!(ledger.tip_tag, tip);
            assert_eq!(ledger.balances(), expected_bal.as_slice());
        }

        // Rejection 1: Overdraft attempt mid-batch must abort atomically with ZERO state mutation.
        let mut valid_first = CompactTx::new(0, 1, 5, next_page[0]);
        cluster.sign_tx(&mut valid_first).unwrap();
        let mut overdraft_second = CompactTx::new(1, 2, expected_bal[1] + 50_000, next_page[1]);
        cluster.sign_tx(&mut overdraft_second).unwrap();
        let err = cluster
            .commit_batch(&[valid_first, overdraft_second])
            .expect_err("overdraft batch must be rejected");
        assert!(matches!(
            err,
            FastEngineError::InvalidTx {
                index: 1,
                reason: "insufficient balance"
            }
        ));
        // Confirm tx 0 was rolled back on all 4 validators!
        for vid in 0..FAST_NUM_VALIDATORS {
            assert_eq!(cluster.validator_ledger(vid).height, 2);
            assert_eq!(cluster.validator_ledger(vid).balance_of(0), expected_bal[0]);
            assert_eq!(
                cluster.validator_ledger(vid).last_page_of(0),
                next_page[0] - 1
            );
        }

        // Rejection 2: Replayed page_id (equal to already-used page_id) must be rejected atomically.
        let mut replay_tx = CompactTx::new(0, 1, 5, next_page[0] - 1);
        cluster.sign_tx(&mut replay_tx).unwrap();
        let err = cluster
            .commit_batch(&[replay_tx])
            .expect_err("replayed page_id must be rejected");
        assert!(matches!(
            err,
            FastEngineError::InvalidTx {
                index: 0,
                reason: "non-monotonic or replayed page_id"
            }
        ));
        assert_eq!(cluster.height(), 2);
    }

    #[test]
    fn test_lagrange_3_of_4_identities_and_tamper_detection() {
        // Verify compile-time const coefficients match algebraic Lagrange identities.
        assert_eq!(Lagrange3Of4::ORIGIN_COEFFS, [3, PRIME_P - 3, 1]);
        assert_eq!(Lagrange3Of4::VERIFY_X4_COEFFS, [1, PRIME_P - 3, 3]);

        for secret in [0u128, 1, 42, 65_535, PRIME_P - 1] {
            let mut shares = Lagrange3Of4::split_secret(secret).unwrap();
            assert_eq!(Lagrange3Of4::reconstruct_and_verify(&shares).unwrap(), secret);

            // Cross-check against explicit dot product with ORIGIN_COEFFS and PARITY_COEFFS.
            let dot_origin = add_mod(
                add_mod(
                    mul_mod(Lagrange3Of4::ORIGIN_COEFFS[0], shares[0]),
                    mul_mod(Lagrange3Of4::ORIGIN_COEFFS[1], shares[1]),
                ),
                mul_mod(Lagrange3Of4::ORIGIN_COEFFS[2], shares[2]),
            );
            assert_eq!(dot_origin, secret);

            let dot_parity = add_mod(
                add_mod(
                    mul_mod(Lagrange3Of4::PARITY_COEFFS[0], shares[0]),
                    mul_mod(Lagrange3Of4::PARITY_COEFFS[1], shares[1]),
                ),
                add_mod(
                    mul_mod(Lagrange3Of4::PARITY_COEFFS[2], shares[2]),
                    mul_mod(Lagrange3Of4::PARITY_COEFFS[3], shares[3]),
                ),
            );
            assert_eq!(dot_parity, 0);

            // Corrupt any single validator's share -> degree-2 tamper check MUST reject!
            for idx in 0..4 {
                let mut tampered = shares;
                tampered[idx] = add_mod(tampered[idx], 1);
                assert_eq!(
                    Lagrange3Of4::reconstruct_and_verify(&tampered),
                    Err(FastEngineError::InconsistentShares)
                );
            }
            zeroize_share4(&mut shares);
        }
    }

    #[test]
    fn test_fast_shielded_cluster_parallel_and_security_invariants() {
        let num_buckets = 8usize;
        let mut cluster = FastShieldedCluster::new(num_buckets).unwrap();
        let mut expected = vec![[0u128; FAST_BUCKET_SIZE]; num_buckets];

        for b in 0..num_buckets {
            for s in 0..FAST_BUCKET_SIZE {
                let amt = 500 + (b as u128) * 10 + (s as u128);
                cluster.mint_balance(b, s, amt).unwrap();
                expected[b][s] = amt;
            }
        }

        // Snapshot pre-transfer shares for bucket 0 to verify < 3 validator blindness & re-randomization.
        let pre_shares_bucket0: Vec<Share4> = (0..FAST_BUCKET_SIZE)
            .map(|s| *cluster.balance_shares(0, s).unwrap())
            .collect();

        // Build 32 signed parallel confidential transfers across all 8 disjoint buckets (4 per bucket).
        let mut requests = Vec::new();
        let mut next_nonce = vec![[1u64; FAST_BUCKET_SIZE]; num_buckets];
        for b in 0..num_buckets {
            for i in 0..4 {
                let sender = i * 2;
                let recipient = (sender + 3) % FAST_BUCKET_SIZE;
                let amount = 25 + (i as u128) * 7;
                let mut req = FastTransferRequest::new(
                    b,
                    sender,
                    expected[b][sender],
                    recipient,
                    amount,
                )
                .unwrap();
                let nonce = next_nonce[b][sender];
                next_nonce[b][sender] += 1;
                cluster.sign_request(&mut req, nonce).unwrap();
                expected[b][sender] -= amount;
                expected[b][recipient] += amount;
                requests.push(req);
            }
        }

        let mut pool = FastBeaverPool::new(requests.len() * TRIPLES_PER_SHIELDED_TX + 512);
        let committed = cluster.execute_parallel_batch(&requests, &mut pool).unwrap();
        assert_eq!(committed, 32);

        // Verify exact reconstructed balances across all 128 accounts.
        for b in 0..num_buckets {
            for s in 0..FAST_BUCKET_SIZE {
                assert_eq!(cluster.reconstruct_balance(b, s).unwrap(), expected[b][s]);
            }
        }

        // Privacy check: EVERY slot in bucket 0 (including non-recipients!) has re-randomized shares
        // so any coalition of < 3 validators sees uniformly random changes on all 16 slots.
        for s in 0..FAST_BUCKET_SIZE {
            let post = *cluster.balance_shares(0, s).unwrap();
            assert_ne!(
                post, pre_shares_bucket0[s],
                "slot {s} share must be re-randomized even for non-recipients"
            );
            // Any 2 shares alone are strictly independent of the secret: verify 2-share subsystem
            // can explain ANY arbitrary target balance (perfect information-theoretic secrecy).
            let y1 = post[0];
            let y2 = post[1];
            for hypothetical_secret in [0u128, 999, 65_535] {
                // Unique degree-2 poly passing through (0, hypothetical_secret), (1, y1), (2, y2):
                // c0 = s, c1 + c2 = y1 - s, 2c1 + 4c2 = y2 - s => 2c2 = y2 - 2y1 + s.
                let inv2 = (PRIME_P + 1) / 2;
                let rhs = sub_mod(add_mod(y2, hypothetical_secret), add_mod(y1, y1));
                let c2 = mul_mod(rhs, inv2);
                let c1 = sub_mod(sub_mod(y1, hypothetical_secret), c2);
                let forged = Lagrange3Of4::eval_poly(hypothetical_secret, c1, c2);
                assert_eq!(forged[0], y1);
                assert_eq!(forged[1], y2);
                assert_eq!(
                    Lagrange3Of4::reconstruct_and_verify(&forged).unwrap(),
                    hypothetical_secret
                );
            }
        }

        // --------------------------------------------------------------------
        // Adversarial Attack 1: Overdraft (claim valid v=600, r=0 when balance < 600)
        // --------------------------------------------------------------------
        let b0_s0_bal = expected[0][0];
        let overdraft_amt = b0_s0_bal + 100;
        let mut v_bits = [[0u128; 4]; FAST_RANGE_BITS];
        let mut r_bits = [[0u128; 4]; FAST_RANGE_BITS];
        let mut sel = [[0u128; 4]; FAST_BUCKET_SIZE];
        for j in 0..FAST_RANGE_BITS {
            v_bits[j] = Lagrange3Of4::split_secret((overdraft_amt >> j) & 1).unwrap();
            r_bits[j] = Lagrange3Of4::split_secret(0).unwrap();
        }
        for k in 0..FAST_BUCKET_SIZE {
            sel[k] = Lagrange3Of4::split_secret(if k == 1 { 1 } else { 0 }).unwrap();
        }
        let mut overdraft_req = FastTransferRequest::new_raw(0, 0, v_bits, r_bits, sel);
        let n_ov = next_nonce[0][0];
        next_nonce[0][0] += 1;
        cluster.sign_request(&mut overdraft_req, n_ov).unwrap();
        assert_eq!(
            cluster.execute_single_transfer(&overdraft_req, &mut pool),
            Err(FastEngineError::BalanceCheckFailed)
        );
        assert_eq!(cluster.reconstruct_balance(0, 0).unwrap(), b0_s0_bal);

        // --------------------------------------------------------------------
        // Adversarial Attack 2: Negative bit (v_0 = PRIME_P - 1 == -1 mod P)
        // --------------------------------------------------------------------
        let mut neg_v_bits = [[0u128; 4]; FAST_RANGE_BITS];
        let mut neg_r_bits = [[0u128; 4]; FAST_RANGE_BITS];
        let mut neg_sel = [[0u128; 4]; FAST_BUCKET_SIZE];
        neg_v_bits[0] = Lagrange3Of4::split_secret(PRIME_P - 1).unwrap();
        for j in 1..FAST_RANGE_BITS {
            neg_v_bits[j] = Lagrange3Of4::split_secret(0).unwrap();
        }
        let inflated_rem = b0_s0_bal + 1;
        for j in 0..FAST_RANGE_BITS {
            neg_r_bits[j] = Lagrange3Of4::split_secret((inflated_rem >> j) & 1).unwrap();
        }
        for k in 0..FAST_BUCKET_SIZE {
            neg_sel[k] = Lagrange3Of4::split_secret(if k == 1 { 1 } else { 0 }).unwrap();
        }
        let mut neg_req = FastTransferRequest::new_raw(0, 0, neg_v_bits, neg_r_bits, neg_sel);
        let n_neg = next_nonce[0][0];
        next_nonce[0][0] += 1;
        cluster.sign_request(&mut neg_req, n_neg).unwrap();
        assert_eq!(
            cluster.execute_single_transfer(&neg_req, &mut pool),
            Err(FastEngineError::RangeProofFailed)
        );
        assert_eq!(cluster.reconstruct_balance(0, 0).unwrap(), b0_s0_bal);

        // --------------------------------------------------------------------
        // Adversarial Attack 3: Double-recipient inflation (two selector bits = 1)
        // --------------------------------------------------------------------
        let mut dup_req = FastTransferRequest::new(0, 0, b0_s0_bal, 1, 10).unwrap();
        dup_req.selector_shares[2] = Lagrange3Of4::split_secret(1).unwrap();
        let n_dup = next_nonce[0][0];
        next_nonce[0][0] += 1;
        cluster.sign_request(&mut dup_req, n_dup).unwrap();
        assert_eq!(
            cluster.execute_single_transfer(&dup_req, &mut pool),
            Err(FastEngineError::SelectorCheckFailed)
        );
        assert_eq!(cluster.reconstruct_balance(0, 0).unwrap(), b0_s0_bal);

        // --------------------------------------------------------------------
        // Adversarial Attack 4: Tampered degree-2 share in parallel batch -> failing bucket rolls
        // back while disjoint valid bucket commits independently (M-17: prevents replay drain!)
        // --------------------------------------------------------------------
        let mut valid_b1 = FastTransferRequest::new(1, 0, expected[1][0], 1, 5).unwrap();
        let n_b1 = next_nonce[1][0];
        next_nonce[1][0] += 1;
        cluster.sign_request(&mut valid_b1, n_b1).unwrap();
        let mut tampered_b0 = FastTransferRequest::new(0, 0, b0_s0_bal, 1, 5).unwrap();
        tampered_b0.v_bits[0][3] = add_mod(tampered_b0.v_bits[0][3], 1);
        let n_b0 = next_nonce[0][0];
        next_nonce[0][0] += 1;
        cluster.sign_request(&mut tampered_b0, n_b0).unwrap();
        assert_eq!(
            cluster.execute_parallel_batch(&[valid_b1, tampered_b0], &mut pool),
            Err(FastEngineError::InconsistentShares)
        );
        // M-17: Disjoint valid bucket 1 committed independently, while failing bucket 0 rolled back!
        assert_eq!(cluster.reconstruct_balance(1, 0).unwrap(), expected[1][0] - 5);
        assert_eq!(cluster.reconstruct_balance(1, 1).unwrap(), expected[1][1] + 5);
        assert_eq!(cluster.reconstruct_balance(0, 0).unwrap(), b0_s0_bal);
    }

    #[test]
    fn test_run_speed_benchmarks_smoke() {
        let report = run_speed_benchmarks();
        assert!(report.express_tps > 0.0);
        assert!(report.express_total_tps > 0.0 && report.express_total_tps <= report.express_tps);
        assert!(report.shielded_tps > 0.0);
        assert!(report.shielded_total_tps > 0.0 && report.shielded_total_tps <= report.shielded_tps);
        assert!(report.compact_relay_bandwidth_ratio > 2.9);
        assert!(report.cores_used >= 1);
        assert_eq!(report.express_txs_committed, 50_000);
        println!("{report}");
    }

    #[test]
    fn test_compact_proposal_prefilled_miss_patching_and_overflow_decoding() {
        // 1. Crafted overflowing header counts must fail cleanly without panic.
        let mut malformed = vec![0u8; COMPACT_HEADER_SIZE + 4];
        malformed[20..24].copy_from_slice(&u32::MAX.to_le_bytes()); // short_count
        malformed[COMPACT_HEADER_SIZE..COMPACT_HEADER_SIZE + 4]
            .copy_from_slice(&u32::MAX.to_le_bytes()); // prefilled_count
        assert!(matches!(
            CompactBatchProposal::from_bytes(&malformed),
            Err(FastEngineError::InvalidEncoding(_))
        ));

        // 2. Non-empty prefilled_txs + mempool miss populates `out` so patch_missing_txs works!
        let key = RoundShortIdKey::generate();
        let mut mp = FastMempool::new(key.duplicate_for_round());
        let tx0 = CompactTx::new(0, 1, 10, 1);
        let tx1 = CompactTx::new(1, 2, 20, 1);
        let tx2 = CompactTx::new(2, 3, 30, 1);
        // Only tx2 is in follower mempool; tx0 is prefilled; tx1 is a mempool miss.
        mp.insert(tx2).unwrap();

        let prop = CompactBatchProposal {
            height: 1,
            view: 0,
            leader_id: 0,
            prev_tag: FAST_GENESIS_TAG,
            block_tag: [0u8; 32],
            short_ids: vec![key.short_id(&tx1), key.short_id(&tx2)],
            prefilled_txs: vec![(0, tx0)],
        };
        let mut out = Vec::new();
        let missing = mp.reconstruct_batch(&prop, &mut out).unwrap_err();
        assert_eq!(missing, vec![1]);
        assert_eq!(out.len(), 3);
        assert_eq!(out[0], tx0);
        assert_eq!(out[2], tx2);
        mp.patch_missing_txs(&mut out, &[(1, tx1)]).unwrap();
        assert_eq!(out, vec![tx0, tx1, tx2]);
    }

    #[test]
    fn test_c01_c26_h07_m13_fast_engine_hardening_regressions() {
        // 1. C-01: Zero-key last-word forgery on block seals & encrypted BFT votes MUST fail!
        let (k_seal, k_verify) = FastCwKey::generate_directed_pair();
        let tx = CompactTx::new(1, 2, 100, 1);
        let orig_tag = k_seal.seal_batch_consume(&FAST_GENESIS_TAG, 1, 0, 1, &[tx]);
        let mut forged_tx = tx;
        forged_tx.auth_tags[3][15] ^= 1;
        let orig_last = tx.auth_field_words()[7];
        let new_last = forged_tx.auth_field_words()[7];
        let delta = sub_mod(new_last, orig_last);
        let forged_tag = add_mod(u128::from_le_bytes(orig_tag), delta).to_le_bytes();
        let recomputed = k_verify.seal_batch_consume(&FAST_GENESIS_TAG, 1, 0, 1, &[forged_tx]);
        assert!(
            !ct_eq_16(&recomputed, &forged_tag),
            "C-01: zero-key last-word block seal forgery MUST fail with trailing * r"
        );

        // C-01: leader_id binding in seal_batch_consume.
        let (ks2, kv2) = FastCwKey::generate_directed_pair();
        let tag_l0 = ks2.seal_batch_consume(&FAST_GENESIS_TAG, 1, 0, 0, &[tx]);
        let tag_l1 = kv2.seal_batch_consume(&FAST_GENESIS_TAG, 1, 0, 1, &[tx]);
        assert!(!ct_eq_16(&tag_l0, &tag_l1), "C-01: leader_id must be bound into block seal");

        // C-01: Zero-key OTP-malleable vote MAC forgery on last 8 bytes ct[48..56] MUST fail!
        let (mut out_d, mut in_d) = FastLinkDeck::create_pair(4);
        let vote_pt = encode_vote(FastVoteKind::Prepare, 0, 1, 0, &[0x11; 32]);
        let mut frame = out_d.seal_vote(0, 1, &vote_pt).unwrap();
        let w_last_old = u64::from_le_bytes(frame.ciphertext[48..56].try_into().unwrap()) as u128;
        frame.ciphertext[48] ^= 0x01;
        let w_last_new = u64::from_le_bytes(frame.ciphertext[48..56].try_into().unwrap()) as u128;
        let delta_v = sub_mod(w_last_new, w_last_old);
        frame.tag = add_mod(u128::from_le_bytes(frame.tag), delta_v).to_le_bytes();
        assert_eq!(
            in_d.open_vote(&frame, 0, 1),
            Err(FastEngineError::InvalidMac),
            "C-01: zero-key encrypted BFT vote forgery MUST fail"
        );

        // M-13: Reject r == 0 in CW & short-ID key constructors.
        assert_eq!(
            FastCwKey::from_raw(0, 123).err(),
            Some(FastEngineError::FieldElementOutOfRange)
        );
        assert_eq!(
            RoundShortIdKey::from_raw(0, 123).err(),
            Some(FastEngineError::FieldElementOutOfRange)
        );

        // 2. C-26: Unsigned tx rejected; directed seal keys prevent follower proposal forgery!
        let mut cluster = FastExpressCluster::new(vec![10_000; 8], 4);
        let unsigned_tx = CompactTx::new(0, 1, 50, 1);
        assert!(matches!(
            cluster.commit_batch(&[unsigned_tx]),
            Err(FastEngineError::InvalidTx {
                index: 0,
                reason: "invalid per-sender authorization"
            })
        ));
        // For (height=1, view=0), leader is validator 1; followers 0, 2, 3 hold ZERO outbound seal keys!
        assert!(cluster.follower_has_outbound_seal_key(1, 1, 0));
        assert!(!cluster.follower_has_outbound_seal_key(0, 1, 0));
        assert!(!cluster.follower_has_outbound_seal_key(2, 1, 0));
        assert!(!cluster.follower_has_outbound_seal_key(3, 1, 0));

        // 3. H-07: > 4 consecutive failed batches (forged seals + invalid txs) MUST NOT brick cluster!
        let mut good_tx = CompactTx::new(0, 1, 50, 1);
        cluster.sign_tx(&mut good_tx).unwrap();
        for _ in 0..8 {
            assert!(cluster.commit_batch_with_forged_seal(&[good_tx], [0xEE; 16]).is_err());
        }
        assert!(cluster.current_view() >= 8);
        let cert = cluster
            .commit_batch(&[good_tx])
            .expect("H-07: cluster MUST remain live after > 4 failed view changes");
        assert_eq!(cert.height, 1);
        assert_eq!(cluster.validator_ledger(0).balance_of(1), 10_050);

        // 4. C-26 Shielded: Unsigned & replayed requests rejected with ZERO Beaver triples consumed!
        let mut shielded = FastShieldedCluster::new(2).unwrap();
        shielded.mint_balance(0, 0, 500).unwrap();
        let mut pool = FastBeaverPool::new(TRIPLES_PER_SHIELDED_TX * 4);
        let triples_before = pool.triples.len();
        // Zero-amount rejected at construction.
        assert!(FastTransferRequest::new(0, 0, 500, 1, 0).is_err());
        // Unsigned request rejected BEFORE consuming triples.
        let mut req = FastTransferRequest::new(0, 0, 500, 1, 10).unwrap();
        assert!(shielded.execute_single_transfer(&req, &mut pool).is_err());
        assert_eq!(pool.triples.len(), triples_before);
        // Signed request succeeds once, then replay is rejected BEFORE consuming triples!
        shielded.sign_request(&mut req, 1).unwrap();
        shielded.execute_single_transfer(&req, &mut pool).unwrap();
        let triples_after_ok = pool.triples.len();
        assert!(shielded.execute_single_transfer(&req, &mut pool).is_err());
        assert_eq!(
            pool.triples.len(),
            triples_after_ok,
            "C-26: replayed shielded tx must consume ZERO Beaver triples"
        );

        // 4b. B-05: Crafted raw zero-amount shielded request (`v = 0, r = balance`) MUST be
        //     rejected inside the MPC circuit via blinded `[rho_nz * v] != 0`!
        let cur_bal = shielded.reconstruct_balance(0, 0).unwrap();
        let mut zero_v = [[0u128; 4]; FAST_RANGE_BITS];
        let mut full_r = [[0u128; 4]; FAST_RANGE_BITS];
        let mut sel_z = [[0u128; 4]; FAST_BUCKET_SIZE];
        for j in 0..FAST_RANGE_BITS {
            zero_v[j] = Lagrange3Of4::split_secret(0).unwrap();
            full_r[j] = Lagrange3Of4::split_secret((cur_bal >> j) & 1).unwrap();
        }
        for k in 0..FAST_BUCKET_SIZE {
            sel_z[k] = Lagrange3Of4::split_secret(if k == 1 { 1 } else { 0 }).unwrap();
        }
        let mut zero_raw_req = FastTransferRequest::new_raw(0, 0, zero_v, full_r, sel_z);
        shielded.sign_request(&mut zero_raw_req, 2).unwrap();
        assert_eq!(
            shielded.execute_single_transfer(&zero_raw_req, &mut pool),
            Err(FastEngineError::InvalidTx {
                index: 0,
                reason: "zero shielded transfer amount",
            }),
            "B-05: raw v=0 shielded request must be rejected in-circuit"
        );
        assert_eq!(shielded.reconstruct_balance(0, 0).unwrap(), cur_bal);

        // 5. M-13: Mempool cap & prefilled miss-index mapping + H-23 32-byte block_tag check.
        let rkey = RoundShortIdKey::generate();
        let mut capped = FastMempool::with_max_txs(rkey.duplicate_for_round(), 2);
        capped.insert(CompactTx::new(0, 1, 1, 1)).unwrap();
        capped.insert(CompactTx::new(1, 2, 1, 1)).unwrap();
        assert!(capped.insert(CompactTx::new(2, 3, 1, 1)).is_err());
        let prop = CompactBatchProposal {
            height: 1,
            view: 0,
            leader_id: 0,
            prev_tag: FAST_GENESIS_TAG,
            block_tag: [0u8; 32],
            short_ids: vec![111, 222],
            prefilled_txs: vec![(0, CompactTx::new(0, 1, 1, 1))],
        };
        assert_eq!(cert.block_tag.len(), 32);
        assert_ne!(cert.block_tag[16..32], [0u8; 16]);
        assert_eq!(FastMempool::short_id_for_missing_batch_index(&prop, 0), None);
        assert_eq!(FastMempool::short_id_for_missing_batch_index(&prop, 1), Some(111));
        assert_eq!(FastMempool::short_id_for_missing_batch_index(&prop, 2), Some(222));

        // 6. M-18: FastExpressCluster proceeds on >= FAST_QUORUM (3-of-4) across Phases 1-3 and
        //    catches up the 4th lagging validator without stalling or 3-vs-1 split commit!
        let mut m18_cluster = FastExpressCluster::new(vec![10_000; 16], 4);
        // Simulate 1 faulty/lagging validator (V3) missing its seal key for (height=1, view=0):
        m18_cluster.validators[3].in_seal_keys.remove(&(1, 0));
        let mut m18_txs = vec![CompactTx::new(0, 1, 100, 1)];
        m18_cluster.sign_txs(&mut m18_txs).unwrap();
        let m18_cert = m18_cluster
            .commit_batch(&m18_txs)
            .expect("M-18: 3-of-4 quorum must commit even if 1 validator fails Phase 1");
        assert_eq!(m18_cert.height, 1);
        for v in 0..FAST_NUM_VALIDATORS {
            assert_eq!(m18_cluster.validators[v].ledger.height, 1);
            assert_eq!(m18_cluster.validators[v].ledger.balances[1], 10_100);
        }

        // 7. M-17: `FastShieldedCluster::execute_parallel_batch` commits disjoint valid buckets
        //    independently (blocking replay Beaver-triple drain amplification!), rolls back only
        //    the failing bucket, and preserves unexecuted post-break triples & nonces!
        let mut m17_shielded = FastShieldedCluster::new(2).unwrap();
        m17_shielded.mint_balance(0, 0, 10_000).unwrap();
        m17_shielded.mint_balance(1, 0, 10_000).unwrap();
        m17_shielded.mint_balance(1, 2, 10_000).unwrap();
        let mut m17_pool = FastBeaverPool::new(10 * TRIPLES_PER_SHIELDED_TX);
        let triples_before = m17_pool.triples.len();
        // Bucket 0: valid transfer (sender 0 -> slot 1, amount 100, nonce 1).
        let mut req_b0 = FastTransferRequest::new(0, 0, 10_000, 1, 100).unwrap();
        m17_shielded.sign_request(&mut req_b0, 1).unwrap();
        let mut req_b0_replay = FastTransferRequest::new(0, 0, 10_000, 1, 100).unwrap();
        m17_shielded.sign_request(&mut req_b0_replay, 1).unwrap();
        // Bucket 1 tx 0: invalid raw zero-amount transfer (fails in-circuit MPC and breaks bucket 1).
        let mut zv = [[0u128; 4]; FAST_RANGE_BITS];
        let mut fr = [[0u128; 4]; FAST_RANGE_BITS];
        let mut sel1 = [[0u128; 4]; FAST_BUCKET_SIZE];
        for j in 0..FAST_RANGE_BITS {
            zv[j] = Lagrange3Of4::split_secret(0).unwrap();
            fr[j] = Lagrange3Of4::split_secret(((10_000u64 >> j) & 1) as u128).unwrap();
        }
        for k in 0..FAST_BUCKET_SIZE {
            sel1[k] = Lagrange3Of4::split_secret(if k == 1 { 1 } else { 0 }).unwrap();
        }
        let mut req_b1_bad = FastTransferRequest::new_raw(1, 0, zv, fr, sel1);
        m17_shielded.sign_request(&mut req_b1_bad, 1).unwrap();
        // Bucket 1 tx 1 (post-break unexecuted): valid transfer for innocent slot 2 -> slot 3.
        let mut req_b1_post = FastTransferRequest::new(1, 2, 10_000, 3, 50).unwrap();
        m17_shielded.sign_request(&mut req_b1_post, 1).unwrap();
        let mut req_b1_post_retry = FastTransferRequest::new(1, 2, 10_000, 3, 50).unwrap();
        m17_shielded.sign_request(&mut req_b1_post_retry, 1).unwrap();
        assert!(
            m17_shielded
                .execute_parallel_batch(&[req_b0, req_b1_bad, req_b1_post], &mut m17_pool)
                .is_err()
        );
        // Exactly 2 requests executed (`req_b0` + `req_b1_bad`); post-break `req_b1_post` triples MUST remain intact!
        assert_eq!(
            triples_before - m17_pool.triples.len(),
            2 * TRIPLES_PER_SHIELDED_TX,
            "M-17: unexecuted post-break Beaver triples must NOT be truncated"
        );
        // Valid disjoint bucket 0 committed immediately; replaying `req_b0_replay` MUST fail with 0 triple burn!
        assert_eq!(m17_shielded.reconstruct_balance(0, 0).unwrap(), 9_900);
        assert_eq!(m17_shielded.reconstruct_balance(0, 1).unwrap(), 100);
        let triples_before_replay = m17_pool.triples.len();
        assert!(
            m17_shielded
                .execute_single_transfer(&req_b0_replay, &mut m17_pool)
                .is_err(),
            "M-17: committed disjoint bucket nonce must NOT be replayable for Beaver drain"
        );
        assert_eq!(m17_pool.triples.len(), triples_before_replay);
        // Failing bucket 1 rolled back, AND unexecuted post-break slot 2 nonce 1 was restored so it succeeds cleanly!
        assert_eq!(m17_shielded.reconstruct_balance(1, 0).unwrap(), 10_000);
        assert_eq!(m17_shielded.reconstruct_balance(1, 2).unwrap(), 10_000);
        m17_shielded
            .execute_single_transfer(&req_b1_post_retry, &mut m17_pool)
            .expect("M-17: unexecuted post-break transfer nonce & preserved triples must succeed cleanly");
        assert_eq!(m17_shielded.reconstruct_balance(1, 2).unwrap(), 9_950);
        assert_eq!(m17_shielded.reconstruct_balance(1, 3).unwrap(), 50);
    }

    #[test]
    fn test_r11_m12_m13_m14_l12_shielded_report_auth_mempool_deck_drain_and_redaction() {
        // 1. M-12: Preceding valid honest tx in a failing bucket MUST checkpoint-commit alongside
        //    its nonce (never rolled back while burning its nonce!), and ParallelBatchReport
        //    reports exact committed vs rejected buckets!
        let mut sc = FastShieldedCluster::new(2).unwrap();
        sc.mint_balance(0, 0, 5_000).unwrap();
        sc.mint_balance(0, 2, 5_000).unwrap();
        sc.mint_balance(0, 4, 5_000).unwrap();
        let mut pool = FastBeaverPool::new(10 * TRIPLES_PER_SHIELDED_TX);

        // tx 0 in bucket 0: honest user 0 -> 1 for 200 (VALID)
        let mut honest_pre = FastTransferRequest::new(0, 0, 5_000, 1, 200).unwrap();
        sc.sign_request(&mut honest_pre, 1).unwrap();
        // tx 1 in bucket 0: malicious user 2 -> 3 with degree-2 consistent wrong balance witness
        // (claims balance 4_000 instead of 5_000 -> passes degree-2 check, fails MPC RLC!)
        let mut evil_mid = FastTransferRequest::new(0, 2, 4_000, 3, 50).unwrap();
        sc.sign_request(&mut evil_mid, 1).unwrap();
        // tx 2 in bucket 0: honest user 4 -> 5 (post-break UNEXECUTED)
        let mut honest_post = FastTransferRequest::new(0, 4, 5_000, 5, 100).unwrap();
        sc.sign_request(&mut honest_post, 1).unwrap();

        let report = sc
            .execute_parallel_batch_with_report(&[honest_pre, evil_mid, honest_post], &mut pool)
            .unwrap();
        assert_eq!(report.committed_txs, 1);
        assert_eq!(report.committed_buckets, vec![(0, 1)]);
        assert_eq!(report.rejected_buckets.len(), 1);
        assert_eq!(report.rejected_buckets[0].0, 0);
        assert_eq!(report.rejected_buckets[0].1, 1);
        // Honest tx 0 committed its balance (matches its burned nonce 1)!
        assert_eq!(sc.reconstruct_balance(0, 0).unwrap(), 4_800);
        assert_eq!(sc.reconstruct_balance(0, 1).unwrap(), 200);
        // Malicious tx 1 did not move funds, and post-break tx 2's nonce 1 is still usable!
        assert_eq!(sc.reconstruct_balance(0, 2).unwrap(), 5_000);
        let mut retry_post = FastTransferRequest::new(0, 4, 5_000, 5, 100).unwrap();
        sc.sign_request(&mut retry_post, 1).unwrap();
        sc.execute_single_transfer(&retry_post, &mut pool).unwrap();
        assert_eq!(sc.reconstruct_balance(0, 4).unwrap(), 4_900);
        assert_eq!(sc.reconstruct_balance(0, 5).unwrap(), 100);

        // 2. M-13: FastExpressCluster::gossip_to_mempools rejects unsigned/partially-invalid
        //    batches atomically across all 4 validators (zero desync!).
        let mut fc = FastExpressCluster::new(vec![10_000; 8], 4);
        let mut partially_bad = CompactTx::new(0, 1, 10, 1);
        fc.sign_tx(&mut partially_bad).unwrap();
        partially_bad.auth_tags[3][0] ^= 0xFF; // valid on V0..V2, invalid on V3!
        assert!(fc.gossip_to_mempools(&[partially_bad]).is_err());
        for vid in 0..FAST_NUM_VALIDATORS {
            assert_eq!(
                fc.validator_mempool(vid).len(),
                0,
                "M-13: partial-batch mempool error on V3 must not mutate V0..V2"
            );
        }

        // 3. M-14: FastLinkDeck drains leading None tombstones and finalized height seal keys are pruned.
        let (mut out_d, mut in_d) = FastLinkDeck::create_pair(4);
        let vp = [0xA5u8; FAST_VOTE_PAYLOAD_LEN];
        for _ in 0..4 {
            let f = out_d.seal_vote(0, 1, &vp).unwrap();
            assert_eq!(in_d.open_vote(&f, 0, 1).unwrap(), vp);
        }
        assert_eq!(out_d.slots.len(), 0);
        assert_eq!(in_d.slots.len(), 0);
        assert_eq!(out_d.base_slot_id, 4);

        let mut ok_tx = CompactTx::new(0, 1, 10, 1);
        fc.sign_tx(&mut ok_tx).unwrap();
        fc.commit_batch(&[ok_tx]).unwrap();
        for vid in 0..FAST_NUM_VALIDATORS {
            for vw in 0..INITIAL_VIEWS_PER_HEIGHT as u64 {
                assert!(!fc.follower_has_outbound_seal_key(vid, 1, vw));
                assert!(!fc.validators[vid].in_seal_keys.contains_key(&(1, vw)));
            }
        }

        // 4. L-12: Redacted Debug, bounds-checked validator_id, saturating full_block_wire_bytes.
        assert!(format!("{:?}", fc.validator_ledger(0)).contains("<REDACTED>"));
        assert!(format!("{sc:?}").contains("<REDACTED>"));
        assert!(format!("{pool:?}").contains("<REDACTED>"));
        assert!(fc.try_validator_ledger(99).is_none());
        assert!(fc.try_validator_mempool(99).is_none());
        assert!(!fc.follower_has_outbound_seal_key(99, 1, 0));
        assert!(
            compute_shielded_request_validator_auth(
                99,
                &[0u8; 32],
                0,
                0,
                1,
                &[[0u128; 4]; FAST_RANGE_BITS],
                &[[0u128; 4]; FAST_RANGE_BITS],
                &[[0u128; 4]; FAST_BUCKET_SIZE],
            )
            .is_err()
        );
        assert_eq!(
            CompactBatchProposal::full_block_wire_bytes(usize::MAX),
            usize::MAX
        );
    }

    #[test]
    fn test_r12_fast_engine_m07_l02_l03_l04_regressions() {
        // M-07: Skipped inbound vote slots must be zeroized/drained after an authenticated later
        // vote opens, while a forged frame at a higher slot must NOT wipe unconsumed prior slots.
        let (mut out_d, mut in_d) = FastLinkDeck::create_pair(6);
        let vp0 = [0x11u8; FAST_VOTE_PAYLOAD_LEN];
        let vp1 = [0x22u8; FAST_VOTE_PAYLOAD_LEN];
        let vp2 = [0x33u8; FAST_VOTE_PAYLOAD_LEN];
        let f0 = out_d.seal_vote(0, 1, &vp0).unwrap();
        let f1 = out_d.seal_vote(0, 1, &vp1).unwrap();
        let mut f2_forged = out_d.seal_vote(0, 1, &vp2).unwrap();
        f2_forged.tag[0] ^= 0xFF;
        // Forged frame at slot 2 fails MAC and MUST NOT wipe slots 0 or 1.
        assert_eq!(
            in_d.open_vote(&f2_forged, 0, 1),
            Err(FastEngineError::InvalidMac)
        );
        assert_eq!(in_d.base_slot_id, 0);
        // Skipping f0 and opening valid f1 drains both slot 0 and slot 1 cleanly.
        assert_eq!(in_d.open_vote(&f1, 0, 1).unwrap(), vp1);
        assert_eq!(in_d.base_slot_id, 3); // slot 2 was also already burned by forged attempt
        assert_eq!(in_d.slots.len(), 3);
        assert!(in_d.open_vote(&f0, 0, 1).is_err());

        // L-02: insert_batch_authenticated must be atomic on capacity overflow (zero partial insert).
        let auth_keys = vec![[0x44u8; 32]; 4];
        let mut mp = FastMempool::new_authenticated(
            RoundShortIdKey::generate(),
            2,
            0,
            auth_keys.clone(),
        )
        .unwrap();
        let mut txs = Vec::new();
        for i in 0..3u32 {
            let mut tx = CompactTx::new(i, (i + 1) % 4, 10, 1);
            tx.auth_tags[0] =
                compute_compact_tx_validator_auth(0, &auth_keys[i as usize], tx.sender_id, tx.recipient_id, tx.amount, tx.page_id);
            txs.push(tx);
        }
        assert!(mp.insert_batch_authenticated(&txs, 0, &auth_keys).is_err());
        assert_eq!(mp.len(), 0, "L-02: failed authenticated batch must not partially mutate mempool");

        // L-03: Stale fifo_order entries after evict_short_ids must never evict a re-inserted tx.
        let mut mp3 = FastMempool::with_max_txs(RoundShortIdKey::generate(), 2);
        mp3.set_evict_oldest_on_full(true);
        let tx_a = CompactTx::new(0, 1, 10, 1);
        let tx_b = CompactTx::new(1, 2, 10, 1);
        let tx_c = CompactTx::new(2, 3, 10, 1);
        let sid_a = mp3.insert(tx_a).unwrap();
        let sid_b = mp3.insert(tx_b).unwrap();
        // Evict tx_a via evict_short_ids (leaves stale entry in fifo_order), then re-insert tx_a.
        mp3.evict_short_ids(&[sid_a]);
        let sid_a2 = mp3.insert(tx_a).unwrap();
        assert_eq!(sid_a, sid_a2);
        // Now tx_b is older than re-inserted tx_a. Inserting tx_c must evict tx_b, NOT tx_a!
        let sid_c = mp3.insert(tx_c).unwrap();
        assert_eq!(mp3.len(), 2);
        assert!(mp3.get(sid_b).is_none(), "L-03: oldest tx_b must be evicted");
        assert_eq!(mp3.get(sid_a), Some(tx_a), "L-03: re-inserted tx_a must survive");
        assert_eq!(mp3.get(sid_c), Some(tx_c));

        // L-04: IndexedLedger must reject commit_staged without stage_batch, overlapping empty stage_batch,
        // and height regression/overflow.
        let mut ledger = IndexedLedger::new(vec![100, 100]);
        assert!(ledger.commit_staged(1, [0xAA; 32]).is_err());
        // Empty batch staging must set staged_height and block overlapping stage_batch.
        ledger.stage_batch(1, &FAST_GENESIS_TAG, &[]).unwrap();
        assert!(ledger.stage_batch(1, &FAST_GENESIS_TAG, &[]).is_err());
        assert!(ledger.commit_staged(2, [0xAA; 32]).is_err());
        ledger.commit_staged(1, [0xAA; 32]).unwrap();
        assert_eq!(ledger.height, 1);
        assert!(ledger.commit_staged(1, [0xBB; 32]).is_err());
        // Check u64::MAX height guard.
        ledger.height = u64::MAX;
        assert!(ledger.stage_batch(u64::MAX, &[0xAA; 32], &[]).is_err());
        assert!(ledger.commit_staged(u64::MAX, [0xCC; 32]).is_err());
    }

    /// MED-12 adversarial regression test:
    /// A single compromised validator (`vid = 3`, `f = 1`) corrupts its share in an honest user's
    /// in-flight `FastTransferRequest` and forges a valid symmetric `sender_auth_tags[3]`.
    /// Proves that BOTH `execute_single_transfer` and `execute_parallel_batch_with_report`:
    /// 1. Reject the tampered request via `Lagrange3Of4::verify_degree2` BEFORE burning the
    ///    honest user's nonce,
    /// 2. Consume 0 Beaver triples for the tampered request, AND
    /// 3. In `execute_parallel_batch_with_report`, do NOT abort honest sibling transfers in the
    ///    same bucket, allowing the honest sender's original request with the same nonce to succeed!
    #[test]
    fn test_med12_single_validator_auth_forgery_cannot_burn_nonce_drain_triples_or_abort_bucket() {
        let mut sc = FastShieldedCluster::new(1).unwrap();
        sc.mint_balance(0, 0, 5_000).unwrap();
        sc.mint_balance(0, 2, 5_000).unwrap();
        sc.mint_balance(0, 4, 5_000).unwrap();
        let mut pool = FastBeaverPool::new(10 * TRIPLES_PER_SHIELDED_TX);

        // Honest user 2 signs a valid transfer with nonce 1.
        let mut honest_u2 = FastTransferRequest::new(0, 2, 5_000, 3, 150).unwrap();
        sc.sign_request(&mut honest_u2, 1).unwrap();

        // Single Byzantine validator (vid = 3) corrupts share 3 and recomputes a valid
        // `sender_auth_tags[3]` using its own symmetric verifier key!
        let mut forged_u2 = FastTransferRequest {
            bucket_id: honest_u2.bucket_id,
            sender_slot: honest_u2.sender_slot,
            nonce: honest_u2.nonce,
            sender_auth_tags: honest_u2.sender_auth_tags,
            v_bits: honest_u2.v_bits,
            r_bits: honest_u2.r_bits,
            selector_shares: honest_u2.selector_shares,
        };
        forged_u2.v_bits[0][3] = add_mod(forged_u2.v_bits[0][3], 1);
        forged_u2.sender_auth_tags[3] = compute_shielded_request_validator_auth(
            3,
            &sc.sender_keys[0][3][2],
            forged_u2.bucket_id,
            forged_u2.sender_slot,
            forged_u2.nonce,
            &forged_u2.v_bits,
            &forged_u2.r_bits,
            &forged_u2.selector_shares,
        )
        .unwrap();

        // 1. `execute_single_transfer`: rejects with InconsistentShares, 0 triples drained, nonce 1 untouched!
        let triples_before = pool.len();
        assert_eq!(
            sc.execute_single_transfer(&forged_u2, &mut pool),
            Err(FastEngineError::InconsistentShares)
        );
        assert_eq!(
            pool.len(),
            triples_before,
            "MED-12: execute_single_transfer must consume 0 Beaver triples on degree-2 tamper"
        );
        assert_eq!(
            sc.last_seen_nonce[0][2], 0,
            "MED-12: execute_single_transfer must not burn honest sender's nonce"
        );

        // 2. `execute_parallel_batch_with_report`: sibling honest txs in SAME bucket commit,
        //    0 triples drained for `forged_u2`, and honest user 2's nonce 1 remains unburned!
        let mut honest_pre = FastTransferRequest::new(0, 0, 5_000, 1, 200).unwrap();
        sc.sign_request(&mut honest_pre, 1).unwrap();
        let mut honest_post = FastTransferRequest::new(0, 4, 5_000, 5, 100).unwrap();
        sc.sign_request(&mut honest_post, 1).unwrap();

        let triples_before_batch = pool.len();
        let report = sc
            .execute_parallel_batch_with_report(
                &[honest_pre, forged_u2, honest_post],
                &mut pool,
            )
            .unwrap();
        assert_eq!(
            report.committed_txs, 2,
            "MED-12: both honest_pre and honest_post in same bucket must commit without abort"
        );
        assert_eq!(report.rejected_buckets.len(), 1);
        assert_eq!(report.rejected_buckets[0].2, FastEngineError::InconsistentShares);
        assert_eq!(
            pool.len(),
            triples_before_batch - 2 * TRIPLES_PER_SHIELDED_TX,
            "MED-12: 0 Beaver triples consumed for forged_u2"
        );
        assert_eq!(sc.last_seen_nonce[0][2], 0);

        // Honest user 2's original untampered request with nonce 1 STILL succeeds!
        sc.execute_single_transfer(&honest_u2, &mut pool).unwrap();
        assert_eq!(sc.reconstruct_balance(0, 2).unwrap(), 4_850);
        assert_eq!(sc.reconstruct_balance(0, 3).unwrap(), 150);
    }
}
