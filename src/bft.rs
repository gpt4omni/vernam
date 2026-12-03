//! Byzantine Fault Tolerant (BFT) Batched Consensus, Compact Binary Transactions,
//! Offline Validator Quorum Catch-Up, and Proof-of-Personhood Web-of-Trust Registry
//! for Vernam (VRNM).
//!
//! Zero external crates, zero computational cryptography (no SHA-256/AES/RSA/ECDSA).
//! All link confidentiality and authenticity use strictly single-use One-Time Pads (OTP)
//! and Carter-Wegman polynomial universal MACs over the Mersenne prime field F_(2^127 - 1).

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt;

use crate::field::{
    PRIME_P, add_mod, ct_eq_16, fill_os_random, mul_mod, random_field_elem, zeroize_slice,
    zeroize_u128,
};
use crate::safety_finality::{
    Digest32, FinalityError, FinalityGuard, QuorumCertificate, TxAuthVerifier, VotePhase,
};

/// Fixed byte length of a serialized [`BinaryTx`].
pub const BINARY_TX_SIZE: usize = 32;

/// Fixed plaintext payload size for every BFT control/vote wire frame (96 B carrying full
/// 32-byte `locked_content_digest` on `ViewChange`, H-11).
pub const WIRE_PAYLOAD_LEN: usize = 96;

/// Fixed wire size of an OTP-encrypted, Carter-Wegman-authenticated [`WireFrame`]:
/// `slot_id (8) + from (4) + to (4) + ciphertext (96) + tag (16) = 128 bytes`.
pub const WIRE_FRAME_LEN: usize = 128;

/// Default maximum number of [`BinaryTx`] transactions packed into a single [`TxBatchBlock`].
pub const DEFAULT_MAX_BATCH_TXS: usize = 1_000;

/// Genesis chain integrity tag (height 0).
pub const GENESIS_TAG: [u8; 16] = [0u8; 16];

// ============================================================================
// Errors
// ============================================================================

/// Errors returned by BFT consensus, OTP link framing, state sync, and Web-of-Trust operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BftError {
    /// Invalid validator set size (must satisfy N = 3f + 1 with f >= 1).
    InvalidValidatorCount(usize),
    /// Validator ID is out of range.
    UnknownValidator(u32),
    /// Validator is currently offline.
    ValidatorOffline(u32),
    /// Expected a different leader for `(height, view)`.
    WrongLeader { expected: u32, got: u32 },
    /// Pairwise OTP key deck exhausted (requires in-person pad refill).
    OtpDeckExhausted { from: u32, to: u32 },
    /// Wire frame slot ID was already consumed (replay attempt) or does not exist.
    ReplayOrMissingKeySlot { from: u32, to: u32, slot_id: u64 },
    /// Frame routing metadata did not match expected link endpoints.
    FrameEndpointMismatch {
        expected_from: u32,
        expected_to: u32,
        got_from: u32,
        got_to: u32,
    },
    /// Constant-time Carter-Wegman MAC verification failed.
    InvalidMac,
    /// Dedicated single-use block sealing key for `(height, view)` is missing or already spent.
    MissingBlockSealKey { height: u64, view: u64 },
    /// Block failed single-use Carter-Wegman integrity seal verification.
    InvalidBlockSeal { height: u64, view: u64 },
    /// Batch exceeded maximum configured transaction count.
    BatchTooLarge { count: usize, max: usize },
    /// Block height or `prev_tag` does not extend the validator's current ledger tip.
    ChainLinkMismatch {
        expected_height: u64,
        got_height: u64,
    },
    /// Transaction validation failed (amount == 0, self-transfer, insufficient balance, replay).
    InvalidTransaction { index: usize, reason: &'static str },
    /// Validator received a conflicting PrePrepare for the same `(height, view)`.
    ConflictingPrePrepare { height: u64, view: u64 },
    /// Consensus phase failed to reach `2f + 1` equal validator votes.
    QuorumNotReached {
        phase: &'static str,
        height: u64,
        view: u64,
        max_votes: usize,
        quorum: usize,
    },
    /// Binary decoding failed due to malformed bytes or unknown discriminant.
    InvalidEncoding(&'static str),
    /// No online peers could supply a valid certified block matching the quorum certificate.
    SyncBlockUnavailable { height: u64 },
    /// Web-of-Trust error: sponsor is not a verified human.
    UnauthorizedSponsor(u32),
    /// Web-of-Trust error: invalid candidate or duplicate vouch.
    InvalidVouch(&'static str),
    /// Web-of-Trust error: candidate lacks quorum vouches.
    InsufficientVouches {
        candidate_id: u32,
        have: usize,
        need: usize,
    },
}

impl fmt::Display for BftError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for BftError {}

// ============================================================================
// Information-Theoretic Crypto Helpers (Carter-Wegman MAC & Pairwise OTP Links)
// ============================================================================

/// Dedicated single-use Carter-Wegman universal MAC key `(r, s)` in `F_(2^127 - 1)`.
///
/// Automatically zeroized with volatile writes on drop. Does not implement `Copy` or `Clone`
/// to prevent accidental key reuse.
pub struct CwKey {
    r: u128,
    s: u128,
}

impl CwKey {
    /// Sample a fresh OS-random one-time Carter-Wegman key `(r, s)` in `[0, PRIME_P)^2`.
    pub fn generate() -> Self {
        Self {
            r: random_field_elem(),
            s: random_field_elem(),
        }
    }

    /// Construct a key from raw field elements `r, s < PRIME_P`.
    pub fn from_raw(r: u128, s: u128) -> Self {
        assert!(r < PRIME_P && s < PRIME_P, "CwKey elements must be < PRIME_P");
        Self { r, s }
    }

    /// Explicit duplication strictly for trusted pre-sharing of identical key tapes
    /// across endpoints during setup/provisioning.
    pub(crate) fn duplicate_for_preshare(&self) -> Self {
        Self {
            r: self.r,
            s: self.s,
        }
    }

    /// Consume this one-time key to authenticate `msg`, zeroizing the key immediately.
    pub fn mac_consume(self, msg: &[u8]) -> [u8; 16] {
        let mut h = CwHasher::new(self.r);
        h.update(msg);
        h.finalize(self.s)
    }

    /// Verify `expected_tag` in constant time WITHOUT consuming this key (prevents pre-MAC
    /// slot-burning DoS in `OtpLinkDeck::open_frame`, H-24).
    pub(crate) fn verify_peek(&self, msg: &[u8], expected_tag: &[u8; 16]) -> bool {
        let mut h = CwHasher::new(self.r);
        h.update(msg);
        let computed = h.finalize(self.s);
        ct_eq_16(&computed, expected_tag)
    }

    /// Consume this one-time key to verify `expected_tag` in constant time, zeroizing the key.
    pub fn verify_consume(self, msg: &[u8], expected_tag: &[u8; 16]) -> bool {
        let computed = self.mac_consume(msg);
        ct_eq_16(&computed, expected_tag)
    }
}

impl Drop for CwKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.s);
    }
}

/// Zero-allocation streaming Carter-Wegman polynomial accumulator over `F_(2^127 - 1)`.
///
/// Processes arbitrary byte slices in 15-byte (120-bit) little-endian blocks (`< PRIME_P`),
/// appends the exact byte length to prevent padding/length-extension ambiguity, and adds the
/// one-time pad `s mod PRIME_P`.
struct CwHasher {
    r: u128,
    acc: u128,
    buf: [u8; 15],
    buf_len: usize,
    total_len: u64,
}

impl CwHasher {
    #[inline]
    fn new(r: u128) -> Self {
        Self {
            r,
            acc: 0,
            buf: [0u8; 15],
            buf_len: 0,
            total_len: 0,
        }
    }

    #[inline(always)]
    fn fold_chunk(&mut self, chunk: &[u8; 15]) {
        let mut padded = [0u8; 16];
        padded[..15].copy_from_slice(chunk);
        let elem = u128::from_le_bytes(padded);
        self.acc = add_mod(mul_mod(self.acc, self.r), elem);
    }

    fn update(&mut self, mut data: &[u8]) {
        self.total_len = self.total_len.wrapping_add(data.len() as u64);

        if self.buf_len > 0 {
            let take = (15 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];

            if self.buf_len == 15 {
                let chunk = self.buf;
                self.fold_chunk(&chunk);
                self.buf_len = 0;
            }
        }

        while data.len() >= 15 {
            let mut chunk = [0u8; 15];
            chunk.copy_from_slice(&data[..15]);
            self.fold_chunk(&chunk);
            data = &data[15..];
        }

        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    fn finalize(mut self, mut s: u128) -> [u8; 16] {
        if self.buf_len > 0 {
            for b in &mut self.buf[self.buf_len..15] {
                *b = 0;
            }
            let chunk = self.buf;
            self.fold_chunk(&chunk);
            self.buf_len = 0;
        }

        // Mix exact total byte length so differing lengths never collide even with trailing zeros.
        self.acc = add_mod(mul_mod(self.acc, self.r), self.total_len as u128);
        let tag = add_mod(self.acc, s);

        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.acc);
        zeroize_u128(&mut s);
        zeroize_slice(&mut self.buf);

        tag.to_le_bytes()
    }
}

/// Fixed-size OTP pad automatically zeroized with volatile writes on drop.
struct OtpPad([u8; WIRE_PAYLOAD_LEN]);

impl Drop for OtpPad {
    fn drop(&mut self) {
        zeroize_slice(&mut self.0);
    }
}

/// Single-use key material for one fixed-size pairwise [`WireFrame`].
/// Both `otp_pad` and `cw_key` zeroize themselves automatically on drop.
struct LinkKeySlot {
    otp_pad: OtpPad,
    cw_key: CwKey,
}

impl LinkKeySlot {
    fn generate_pair() -> (Self, Self) {
        let mut pad = [0u8; WIRE_PAYLOAD_LEN];
        fill_os_random(&mut pad);
        let cw_a = CwKey::generate();
        let cw_b = cw_a.duplicate_for_preshare();
        let a = Self {
            otp_pad: OtpPad(pad),
            cw_key: cw_a,
        };
        let b = Self {
            otp_pad: OtpPad(pad),
            cw_key: cw_b,
        };
        zeroize_slice(&mut pad);
        (a, b)
    }
}

/// Fixed-size (96-byte) OTP-encrypted and Carter-Wegman-authenticated peer wire frame.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WireFrame {
    pub slot_id: u64,
    pub from: u32,
    pub to: u32,
    pub ciphertext: [u8; WIRE_PAYLOAD_LEN],
    pub tag: [u8; 16],
}

impl WireFrame {
    /// Zero-allocation serialization into a fixed 128-byte wire buffer.
    #[inline]
    pub fn to_bytes(&self) -> [u8; WIRE_FRAME_LEN] {
        let mut out = [0u8; WIRE_FRAME_LEN];
        out[0..8].copy_from_slice(&self.slot_id.to_le_bytes());
        out[8..12].copy_from_slice(&self.from.to_le_bytes());
        out[12..16].copy_from_slice(&self.to.to_le_bytes());
        out[16..16 + WIRE_PAYLOAD_LEN].copy_from_slice(&self.ciphertext);
        out[16 + WIRE_PAYLOAD_LEN..WIRE_FRAME_LEN].copy_from_slice(&self.tag);
        out
    }

    /// Zero-allocation deserialization from a fixed 128-byte wire buffer.
    #[inline]
    pub fn from_bytes(bytes: &[u8; WIRE_FRAME_LEN]) -> Self {
        let mut slot_b = [0u8; 8];
        let mut from_b = [0u8; 4];
        let mut to_b = [0u8; 4];
        let mut ciphertext = [0u8; WIRE_PAYLOAD_LEN];
        let mut tag = [0u8; 16];

        slot_b.copy_from_slice(&bytes[0..8]);
        from_b.copy_from_slice(&bytes[8..12]);
        to_b.copy_from_slice(&bytes[12..16]);
        ciphertext.copy_from_slice(&bytes[16..16 + WIRE_PAYLOAD_LEN]);
        tag.copy_from_slice(&bytes[16 + WIRE_PAYLOAD_LEN..WIRE_FRAME_LEN]);

        Self {
            slot_id: u64::from_le_bytes(slot_b),
            from: u32::from_le_bytes(from_b),
            to: u32::from_le_bytes(to_b),
            ciphertext,
            tag,
        }
    }

    #[inline]
    fn authenticated_header_and_ct(&self) -> [u8; 16 + WIRE_PAYLOAD_LEN] {
        let mut buf = [0u8; 16 + WIRE_PAYLOAD_LEN];
        buf[0..8].copy_from_slice(&self.slot_id.to_le_bytes());
        buf[8..12].copy_from_slice(&self.from.to_le_bytes());
        buf[12..16].copy_from_slice(&self.to.to_le_bytes());
        buf[16..16 + WIRE_PAYLOAD_LEN].copy_from_slice(&self.ciphertext);
        buf
    }
}

/// Directed pairwise deck of single-use OTP + Carter-Wegman key slots.
///
/// Keyed by monotonic `slot_id` in a `BTreeMap` so dropped or reordered frames never
/// desynchronize the channel, while every slot is permanently removed and zeroized on use.
pub struct OtpLinkDeck {
    slots: BTreeMap<u64, LinkKeySlot>,
    next_alloc_id: u64,
    next_send_id: u64,
}

impl OtpLinkDeck {
    /// Create a matched `(outbound, inbound)` pair of decks pre-provisioned with `num_slots`
    /// single-use OS-random OTP+CW slots.
    pub fn create_pair(num_slots: usize) -> (Self, Self) {
        let mut outbound = Self {
            slots: BTreeMap::new(),
            next_alloc_id: 0,
            next_send_id: 0,
        };
        let mut inbound = Self {
            slots: BTreeMap::new(),
            next_alloc_id: 0,
            next_send_id: 0,
        };
        Self::provision_more(&mut outbound, &mut inbound, num_slots);
        (outbound, inbound)
    }

    /// Refill a matched `(outbound, inbound)` pair with `count` additional single-use slots.
    pub fn provision_more(outbound: &mut Self, inbound: &mut Self, count: usize) {
        assert_eq!(
            outbound.next_alloc_id, inbound.next_alloc_id,
            "pairwise decks out of sync"
        );
        for _ in 0..count {
            let id = outbound.next_alloc_id;
            let next_id = id
                .checked_add(1)
                .expect("OTP link deck slot_id space exhausted");
            let (slot_a, slot_b) = LinkKeySlot::generate_pair();
            outbound.slots.insert(id, slot_a);
            inbound.slots.insert(id, slot_b);
            outbound.next_alloc_id = next_id;
            inbound.next_alloc_id = next_id;
        }
    }

    /// Epoch-renewable deck replenishment: if the outbound deck has fewer than `min_slots`
    /// unused single-use slots remaining, provision `refill_batch` fresh OS-random OTP+CW slots
    /// across the matched `(outbound, inbound)` pair so consensus never halts on finite decks.
    pub fn ensure_min_slots(
        outbound: &mut Self,
        inbound: &mut Self,
        min_slots: usize,
        refill_batch: usize,
    ) {
        if outbound.remaining() < min_slots {
            Self::provision_more(outbound, inbound, refill_batch.max(min_slots));
        }
    }

    /// Number of remaining unused single-use slots in this deck.
    pub fn remaining(&self) -> usize {
        self.slots.len()
    }

    /// Encrypt and Carter-Wegman authenticate a fixed 64-byte plaintext payload (Encrypt-then-MAC),
    /// consuming and zeroizing one slot permanently.
    pub fn seal_frame(
        &mut self,
        from: u32,
        to: u32,
        plaintext: &[u8; WIRE_PAYLOAD_LEN],
    ) -> Result<WireFrame, BftError> {
        let slot_id = self.next_send_id;
        let next_id = slot_id
            .checked_add(1)
            .ok_or(BftError::OtpDeckExhausted { from, to })?;
        let slot = self
            .slots
            .remove(&slot_id)
            .ok_or(BftError::OtpDeckExhausted { from, to })?;
        self.next_send_id = next_id;

        let LinkKeySlot { otp_pad, cw_key } = slot;

        let mut ciphertext = [0u8; WIRE_PAYLOAD_LEN];
        for i in 0..WIRE_PAYLOAD_LEN {
            ciphertext[i] = plaintext[i] ^ otp_pad.0[i];
        }
        drop(otp_pad);

        let mut frame = WireFrame {
            slot_id,
            from,
            to,
            ciphertext,
            tag: [0u8; 16],
        };
        let auth_bytes = frame.authenticated_header_and_ct();
        frame.tag = cw_key.mac_consume(&auth_bytes);
        Ok(frame)
    }

    /// Authenticate (constant-time CW-MAC) and OTP-decrypt an inbound fixed-size [`WireFrame`].
    ///
    /// Verifies the Carter-Wegman MAC BEFORE removing/burning the slot so an unauthenticated
    /// attacker guessing `slot_id` cannot destroy validator OTP decks (H-24). Once MAC passes,
    /// the slot is permanently removed and zeroized immediately to prevent replay.
    pub fn open_frame(
        &mut self,
        frame: &WireFrame,
        expected_from: u32,
        expected_to: u32,
    ) -> Result<[u8; WIRE_PAYLOAD_LEN], BftError> {
        if frame.from != expected_from || frame.to != expected_to {
            return Err(BftError::FrameEndpointMismatch {
                expected_from,
                expected_to,
                got_from: frame.from,
                got_to: frame.to,
            });
        }

        let auth_bytes = frame.authenticated_header_and_ct();
        {
            let slot_ref = self.slots.get(&frame.slot_id).ok_or(
                BftError::ReplayOrMissingKeySlot {
                    from: frame.from,
                    to: frame.to,
                    slot_id: frame.slot_id,
                },
            )?;
            if !slot_ref.cw_key.verify_peek(&auth_bytes, &frame.tag) {
                return Err(BftError::InvalidMac);
            }
        }

        let slot = self.slots.remove(&frame.slot_id).ok_or(
            BftError::ReplayOrMissingKeySlot {
                from: frame.from,
                to: frame.to,
                slot_id: frame.slot_id,
            },
        )?;
        let LinkKeySlot { otp_pad, cw_key } = slot;
        drop(cw_key);

        let mut plaintext = [0u8; WIRE_PAYLOAD_LEN];
        for i in 0..WIRE_PAYLOAD_LEN {
            plaintext[i] = frame.ciphertext[i] ^ otp_pad.0[i];
        }
        drop(otp_pad);
        Ok(plaintext)
    }
}

/// Per-validator deck of dedicated single-use Carter-Wegman block sealing keys indexed by `(height, view)`.
///
/// Each `(height, view)` has its own independent one-time sealing key so view changes and
/// failed rounds never reuse key material.
pub struct BlockSealDeck {
    keys: BTreeMap<(u64, u64), CwKey>,
}

impl BlockSealDeck {
    /// Create an empty block sealing key deck.
    pub fn new() -> Self {
        Self {
            keys: BTreeMap::new(),
        }
    }

    /// Pre-share dedicated one-time sealing keys for heights `1..=max_height` and views `0..max_views`
    /// across `num_validators` independent decks.
    pub fn create_committee_decks(
        num_validators: usize,
        max_height: u64,
        max_views: u64,
    ) -> Vec<Self> {
        let mut decks: Vec<Self> = (0..num_validators).map(|_| Self::new()).collect();
        for h in 1..=max_height {
            for v in 0..max_views {
                let master = CwKey::generate();
                for deck in &mut decks {
                    deck.keys.insert((h, v), master.duplicate_for_preshare());
                }
            }
        }
        decks
    }

    /// Insert a single-use key for `(height, view)`.
    pub fn insert(&mut self, height: u64, view: u64, key: CwKey) {
        self.keys.insert((height, view), key);
    }

    /// Check whether a single-use sealing key is currently provisioned for `(height, view)`.
    pub fn contains(&self, height: u64, view: u64) -> bool {
        self.keys.contains_key(&(height, view))
    }

    /// Permanently consume the dedicated one-time sealing key for `(height, view)`.
    pub fn take_key(&mut self, height: u64, view: u64) -> Result<CwKey, BftError> {
        self.keys
            .remove(&(height, view))
            .ok_or(BftError::MissingBlockSealKey { height, view })
    }

    /// Peek-verify a block's seal for `(height, view)` WITHOUT consuming the key (M-19).
    pub fn peek_verify_block_seal(
        &self,
        height: u64,
        view: u64,
        block: &TxBatchBlock,
    ) -> Result<bool, BftError> {
        let key = self
            .keys
            .get(&(height, view))
            .ok_or(BftError::MissingBlockSealKey { height, view })?;
        Ok(block.verify_seal_ref(key))
    }

    /// Peek and verify a block's seal for `(height, view)` BEFORE burning the single-use key (H-23).
    /// Only consumes and zeroizes the key if the seal is valid; invalid seals leave the key intact
    /// so a Byzantine leader cannot brick honest validators with a corrupted proposal.
    pub fn verify_and_consume_block_seal(
        &mut self,
        height: u64,
        view: u64,
        block: &TxBatchBlock,
    ) -> Result<bool, BftError> {
        let valid = self.peek_verify_block_seal(height, view, block)?;
        if valid {
            let _ = self.keys.remove(&(height, view));
        }
        Ok(valid)
    }

    /// Peek-duplicate a sealing key ONLY for Byzantine fault testing (simulating a malicious
    /// leader violating single-use discipline to equivocate with two conflicting batches).
    #[cfg(test)]
    fn byzantine_duplicate_key(&self, height: u64, view: u64) -> Result<CwKey, BftError> {
        self.keys
            .get(&(height, view))
            .map(CwKey::duplicate_for_preshare)
            .ok_or(BftError::MissingBlockSealKey { height, view })
    }
}

impl Default for BlockSealDeck {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// 1. Compact Binary Transaction Format (32 bytes, zero allocation)
// ============================================================================

/// Fixed 32-byte compact binary transaction for high-throughput VRNM batches.
///
/// Wire layout (little-endian):
/// - `[0..4]`   `sender_id: u32`
/// - `[4..8]`   `recipient_id: u32`
/// - `[8..16]`  `amount: u64`
/// - `[16..24]` `page_id: u64`
/// - `[24..32]` `nonce: u64`
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct BinaryTx {
    pub sender_id: u32,
    pub recipient_id: u32,
    pub amount: u64,
    pub page_id: u64,
    pub nonce: u64,
}

impl BinaryTx {
    /// Construct a new compact binary transaction.
    #[inline]
    pub const fn new(
        sender_id: u32,
        recipient_id: u32,
        amount: u64,
        page_id: u64,
        nonce: u64,
    ) -> Self {
        Self {
            sender_id,
            recipient_id,
            amount,
            page_id,
            nonce,
        }
    }

    /// Zero-allocation serialization into a fixed 32-byte array.
    #[inline]
    pub const fn to_bytes(&self) -> [u8; BINARY_TX_SIZE] {
        let s = self.sender_id.to_le_bytes();
        let r = self.recipient_id.to_le_bytes();
        let a = self.amount.to_le_bytes();
        let p = self.page_id.to_le_bytes();
        let n = self.nonce.to_le_bytes();
        [
            s[0], s[1], s[2], s[3],
            r[0], r[1], r[2], r[3],
            a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7],
            p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7],
            n[0], n[1], n[2], n[3], n[4], n[5], n[6], n[7],
        ]
    }

    /// Zero-allocation deserialization from a fixed 32-byte array.
    #[inline]
    pub const fn from_bytes(b: &[u8; BINARY_TX_SIZE]) -> Self {
        Self {
            sender_id: u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
            recipient_id: u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
            amount: u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]),
            page_id: u64::from_le_bytes([b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]]),
            nonce: u64::from_le_bytes([b[24], b[25], b[26], b[27], b[28], b[29], b[30], b[31]]),
        }
    }
}

// ============================================================================
// 2. Batched Consensus Blocks with Single-Use Carter-Wegman Chaining
// ============================================================================

/// Batched BFT consensus block packing up to `N` [`BinaryTx`] entries into a single
/// consensus round, chained via a dedicated single-use Carter-Wegman block integrity seal
/// over `prev_tag || height || batch_bytes`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TxBatchBlock {
    pub height: u64,
    pub view: u64,
    pub leader_id: u32,
    pub prev_tag: [u8; 16],
    pub txs: Vec<BinaryTx>,
    pub block_tag: [u8; 16],
}

impl TxBatchBlock {
    /// Deterministic view-independent SHA3-256 content digest of `(height, prev_tag, txs)`
    /// used to enforce PBFT/HotStuff lock-safety across `ViewChange` view transitions (H-24).
    pub fn content_digest(&self) -> [u8; 32] {
        Self::compute_content_digest(self.height, &self.prev_tag, &self.txs)
    }

    /// Compute the canonical content digest for `(height, prev_tag, txs)`.
    pub fn compute_content_digest(height: u64, prev_tag: &[u8; 16], txs: &[BinaryTx]) -> [u8; 32] {
        let mut h = crate::keccak::Sha3_256::new();
        h.update(b"VRNM_BFT_BLOCK_CONTENT_V1");
        h.update(&height.to_le_bytes());
        h.update(prev_tag);
        h.update(&(txs.len() as u64).to_le_bytes());
        for tx in txs {
            h.update(&tx.to_bytes());
        }
        h.finalize()
    }

    /// Compute the single-use Carter-Wegman integrity tag chaining
    /// `prev_tag (16B) || height (8B LE) || batch_bytes (32B * len)` with zero heap allocation.
    pub fn compute_chain_tag(
        prev_tag: &[u8; 16],
        height: u64,
        txs: &[BinaryTx],
        seal_key: CwKey,
    ) -> [u8; 16] {
        let mut hasher = CwHasher::new(seal_key.r);
        hasher.update(prev_tag);
        hasher.update(&height.to_le_bytes());
        for tx in txs {
            let raw = tx.to_bytes();
            hasher.update(&raw);
        }
        let s = seal_key.s;
        drop(seal_key);
        hasher.finalize(s)
    }

    /// Seal a batch of binary transactions using a dedicated single-use Carter-Wegman key,
    /// enforcing `DEFAULT_MAX_BATCH_TXS`.
    pub fn seal(
        height: u64,
        view: u64,
        leader_id: u32,
        prev_tag: [u8; 16],
        txs: Vec<BinaryTx>,
        seal_key: CwKey,
    ) -> Result<Self, BftError> {
        Self::seal_with_limit(
            height,
            view,
            leader_id,
            prev_tag,
            txs,
            seal_key,
            DEFAULT_MAX_BATCH_TXS,
        )
    }

    /// Compute the single-use Carter-Wegman integrity tag binding `prev_tag`, `height`, `view`,
    /// `leader_id`, and `txs` (L-14: leader-bound seal prevents cross-leader/cross-view tag aliasing).
    pub fn compute_chain_tag_bound(
        prev_tag: &[u8; 16],
        height: u64,
        view: u64,
        leader_id: u32,
        txs: &[BinaryTx],
        seal_key: CwKey,
    ) -> [u8; 16] {
        let mut hasher = CwHasher::new(seal_key.r);
        hasher.update(prev_tag);
        hasher.update(&height.to_le_bytes());
        hasher.update(&view.to_le_bytes());
        hasher.update(&leader_id.to_le_bytes());
        for tx in txs {
            let raw = tx.to_bytes();
            hasher.update(&raw);
        }
        let s = seal_key.s;
        drop(seal_key);
        hasher.finalize(s)
    }

    /// Seal a batch with an explicit maximum transaction count.
    pub fn seal_with_limit(
        height: u64,
        view: u64,
        leader_id: u32,
        prev_tag: [u8; 16],
        txs: Vec<BinaryTx>,
        seal_key: CwKey,
        max_batch_txs: usize,
    ) -> Result<Self, BftError> {
        if txs.len() > max_batch_txs {
            drop(seal_key);
            return Err(BftError::BatchTooLarge {
                count: txs.len(),
                max: max_batch_txs,
            });
        }
        let block_tag = Self::compute_chain_tag_bound(&prev_tag, height, view, leader_id, &txs, seal_key);
        Ok(Self {
            height,
            view,
            leader_id,
            prev_tag,
            txs,
            block_tag,
        })
    }

    /// Verify the block's single-use leader-bound Carter-Wegman chain integrity seal in constant time,
    /// consuming and zeroizing `seal_key`.
    pub fn verify_seal(&self, seal_key: CwKey) -> bool {
        let ok = self.verify_seal_ref(&seal_key);
        drop(seal_key);
        ok
    }

    /// Verify the block's leader-bound Carter-Wegman seal against a borrowed `CwKey` without
    /// consuming it (used by `BlockSealDeck::verify_and_consume_block_seal`, H-23).
    pub(crate) fn verify_seal_ref(&self, seal_key: &CwKey) -> bool {
        let mut hasher = CwHasher::new(seal_key.r);
        hasher.update(&self.prev_tag);
        hasher.update(&self.height.to_le_bytes());
        hasher.update(&self.view.to_le_bytes());
        hasher.update(&self.leader_id.to_le_bytes());
        for tx in &self.txs {
            let raw = tx.to_bytes();
            hasher.update(&raw);
        }
        let computed = hasher.finalize(seal_key.s);
        ct_eq_16(&computed, &self.block_tag)
    }

    /// Return the contiguous binary batch payload (`txs.len() * 32` bytes).
    pub fn batch_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.txs.len() * BINARY_TX_SIZE);
        for tx in &self.txs {
            out.extend_from_slice(&tx.to_bytes());
        }
        out
    }

    /// Encode the full block into a compact binary buffer.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(56 + self.txs.len() * BINARY_TX_SIZE);
        out.extend_from_slice(&self.height.to_le_bytes());
        out.extend_from_slice(&self.view.to_le_bytes());
        out.extend_from_slice(&self.leader_id.to_le_bytes());
        out.extend_from_slice(&(self.txs.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.prev_tag);
        out.extend_from_slice(&self.block_tag);
        for tx in &self.txs {
            out.extend_from_slice(&tx.to_bytes());
        }
        out
    }

    /// Decode a compact binary block buffer.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, BftError> {
        if bytes.len() < 56 {
            return Err(BftError::InvalidEncoding("block header truncated"));
        }
        let height = u64::from_le_bytes(bytes[0..8].try_into().unwrap());
        let view = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
        let leader_id = u32::from_le_bytes(bytes[16..20].try_into().unwrap());
        let tx_count = u32::from_le_bytes(bytes[20..24].try_into().unwrap()) as usize;
        let mut prev_tag = [0u8; 16];
        prev_tag.copy_from_slice(&bytes[24..40]);
        let mut block_tag = [0u8; 16];
        block_tag.copy_from_slice(&bytes[40..56]);

        let expected_len = tx_count
            .checked_mul(BINARY_TX_SIZE)
            .and_then(|n| n.checked_add(56))
            .ok_or(BftError::InvalidEncoding("block tx payload length overflow"))?;
        if bytes.len() != expected_len {
            return Err(BftError::InvalidEncoding("block tx payload length mismatch"));
        }

        let mut txs = Vec::with_capacity(tx_count);
        for i in 0..tx_count {
            let offset = 56 + i * BINARY_TX_SIZE;
            let raw: &[u8; BINARY_TX_SIZE] = bytes[offset..offset + BINARY_TX_SIZE]
                .try_into()
                .unwrap();
            txs.push(BinaryTx::from_bytes(raw));
        }

        Ok(Self {
            height,
            view,
            leader_id,
            prev_tag,
            txs,
            block_tag,
        })
    }
}

// ============================================================================
// 3. Deterministic Ledger State (Atomic Batch Execution)
// ============================================================================

/// Replicated deterministic ledger state maintained identically by every honest validator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LedgerState {
    pub height: u64,
    pub tip_tag: [u8; 16],
    pub balances: BTreeMap<u32, u64>,
    /// Canonical mapping from `account_id` -> owner public key bytes (`H-15` sender binding).
    pub account_pubkeys: BTreeMap<u32, Vec<u8>>,
    pub used_pages: HashSet<(u32, u64)>,
    pub used_nonces: HashSet<(u32, u64)>,
}

impl LedgerState {
    /// Initialize a genesis ledger state with starting account balances.
    pub fn new(initial_balances: BTreeMap<u32, u64>) -> Self {
        Self {
            height: 0,
            tip_tag: GENESIS_TAG,
            balances: initial_balances,
            account_pubkeys: BTreeMap::new(),
            used_pages: HashSet::new(),
            used_nonces: HashSet::new(),
        }
    }

    /// Bind an `account_id` to its cryptographic public key bytes (`H-15`, `H-21`).
    /// Enforces bijective `account_id <-> pk` ownership so one key cannot bind multiple accounts
    /// or overwrite an existing owner.
    pub fn register_account_pubkey(&mut self, account_id: u32, pk: Vec<u8>) -> bool {
        if let Some(existing) = self.account_pubkeys.get(&account_id) {
            return crate::ct_hardening::ct_eq_bytes(existing, &pk);
        }
        if self.account_pubkeys.iter().any(|(&other_id, other_pk)| {
            other_id != account_id && crate::ct_hardening::ct_eq_bytes(other_pk, &pk)
        }) {
            return false;
        }
        self.account_pubkeys.insert(account_id, pk);
        true
    }

    /// Look up the registered cryptographic public key bytes for `account_id` (`H-15`).
    pub fn account_pubkey(&self, account_id: u32) -> Option<&[u8]> {
        self.account_pubkeys.get(&account_id).map(Vec::as_slice)
    }

    /// Return an account's current VRNM balance (0 if absent).
    pub fn balance_of(&self, account_id: u32) -> u64 {
        self.balances.get(&account_id).copied().unwrap_or(0)
    }

    /// Validate a proposed batch against current state without mutating `self`.
    pub fn validate_batch_readonly(&self, block: &TxBatchBlock) -> Result<(), BftError> {
        let expected_height = self
            .height
            .checked_add(1)
            .ok_or(BftError::ChainLinkMismatch {
                expected_height: u64::MAX,
                got_height: block.height,
            })?;
        if block.height != expected_height || !ct_eq_16(&block.prev_tag, &self.tip_tag) {
            return Err(BftError::ChainLinkMismatch {
                expected_height,
                got_height: block.height,
            });
        }

        let mut staged_balances: BTreeMap<u32, u64> = BTreeMap::new();
        let mut staged_pages: HashSet<(u32, u64)> = HashSet::with_capacity(block.txs.len());
        let mut staged_nonces: HashSet<(u32, u64)> = HashSet::with_capacity(block.txs.len());

        for (idx, tx) in block.txs.iter().enumerate() {
            if tx.amount == 0 {
                return Err(BftError::InvalidTransaction {
                    index: idx,
                    reason: "zero transfer amount",
                });
            }
            if tx.sender_id == tx.recipient_id {
                return Err(BftError::InvalidTransaction {
                    index: idx,
                    reason: "self-transfer forbidden",
                });
            }

            let page_key = (tx.sender_id, tx.page_id);
            if self.used_pages.contains(&page_key) || !staged_pages.insert(page_key) {
                return Err(BftError::InvalidTransaction {
                    index: idx,
                    reason: "duplicate OTP page_id (replay/double-spend)",
                });
            }

            let nonce_key = (tx.sender_id, tx.nonce);
            if self.used_nonces.contains(&nonce_key) || !staged_nonces.insert(nonce_key) {
                return Err(BftError::InvalidTransaction {
                    index: idx,
                    reason: "duplicate sender nonce",
                });
            }

            let sender_bal = *staged_balances
                .entry(tx.sender_id)
                .or_insert_with(|| self.balance_of(tx.sender_id));
            if sender_bal < tx.amount {
                return Err(BftError::InvalidTransaction {
                    index: idx,
                    reason: "insufficient balance",
                });
            }

            let recip_bal = *staged_balances
                .entry(tx.recipient_id)
                .or_insert_with(|| self.balance_of(tx.recipient_id));
            let new_recip_bal = recip_bal.checked_add(tx.amount).ok_or(
                BftError::InvalidTransaction {
                    index: idx,
                    reason: "recipient balance overflow",
                },
            )?;

            staged_balances.insert(tx.sender_id, sender_bal - tx.amount);
            staged_balances.insert(tx.recipient_id, new_recip_bal);
        }

        Ok(())
    }

    /// Atomically validate and apply a committed [`TxBatchBlock`] to the ledger.
    /// If any transaction fails validation, zero state is modified.
    pub fn apply_committed_block(&mut self, block: &TxBatchBlock) -> Result<(), BftError> {
        self.validate_batch_readonly(block)?;

        for (idx, tx) in block.txs.iter().enumerate() {
            let sender_bal = self.balance_of(tx.sender_id);
            let recip_bal = self.balance_of(tx.recipient_id);
            let new_sender = sender_bal
                .checked_sub(tx.amount)
                .ok_or(BftError::InvalidTransaction {
                    index: idx,
                    reason: "insufficient balance",
                })?;
            let new_recip = recip_bal
                .checked_add(tx.amount)
                .ok_or(BftError::InvalidTransaction {
                    index: idx,
                    reason: "recipient balance overflow",
                })?;
            self.balances.insert(tx.sender_id, new_sender);
            self.balances.insert(tx.recipient_id, new_recip);
            self.used_pages.insert((tx.sender_id, tx.page_id));
            self.used_nonces.insert((tx.sender_id, tx.nonce));
        }

        self.height = block.height;
        self.tip_tag = block.block_tag;
        Ok(())
    }
}

// ============================================================================
// 4. Full 2-Phase BFT Consensus (PrePrepare -> Prepare -> Commit + ViewChange)
// ============================================================================

/// BFT committee configuration for `N = 3f + 1` equal-vote validators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BftConfig {
    pub num_validators: usize,
    pub max_batch_txs: usize,
}

impl BftConfig {
    /// Create a BFT configuration for `num_validators = 3f + 1` (`4, 7, 10, ...`).
    pub fn new(num_validators: usize, max_batch_txs: usize) -> Result<Self, BftError> {
        if num_validators < 4
            || (num_validators - 1) % 3 != 0
            || num_validators > u32::MAX as usize
        {
            return Err(BftError::InvalidValidatorCount(num_validators));
        }
        Ok(Self {
            num_validators,
            max_batch_txs,
        })
    }

    /// Create a BFT configuration tolerating up to `f` Byzantine validators (`N = 3f + 1`).
    pub fn for_faults(f: usize) -> Result<Self, BftError> {
        if f == 0 {
            return Err(BftError::InvalidValidatorCount(1));
        }
        let num_validators = f
            .checked_mul(3)
            .and_then(|v| v.checked_add(1))
            .filter(|&n| n <= u32::MAX as usize)
            .ok_or(BftError::InvalidValidatorCount(usize::MAX))?;
        Ok(Self {
            num_validators,
            max_batch_txs: DEFAULT_MAX_BATCH_TXS,
        })
    }

    /// Maximum number of Byzantine faults tolerated (`f = (N - 1) / 3`), delegated strictly
    /// to Ring 0 `vernam_primitives::bft_sm::compute_bft_params`.
    #[inline]
    pub const fn max_faults(&self) -> usize {
        match vernam_primitives::bft_sm::compute_bft_params(self.num_validators) {
            Ok(p) => p.max_faults,
            Err(_) => self.num_validators.saturating_sub(1) / 3,
        }
    }

    /// Unweighted quorum threshold guaranteeing `2q - N >= f + 1` overlap for all `N >= 1` (C-07),
    /// delegated strictly to Ring 0 `vernam_primitives::bft_sm::compute_bft_params`.
    #[inline]
    pub const fn quorum(&self) -> usize {
        match vernam_primitives::bft_sm::compute_bft_params(self.num_validators) {
            Ok(p) => p.threshold,
            Err(_) => self.num_validators,
        }
    }

    /// Verify honest quorum intersection (`q1 + q2 >= N + f + 1`) via Ring 0
    /// `vernam_primitives::bft_sm::quorums_intersect_honestly`.
    #[inline]
    pub const fn quorums_intersect_honestly(&self, q1: usize, q2: usize) -> bool {
        match vernam_primitives::bft_sm::compute_bft_params(self.num_validators) {
            Ok(p) => vernam_primitives::bft_sm::quorums_intersect_honestly(p, q1, q2),
            Err(_) => false,
        }
    }

    /// Deterministic leader rotation: `leader = (height + view) % N`.
    /// Uses `u128` addition to avoid modular wrap discontinuity at `u64::MAX`.
    #[inline]
    pub const fn leader_for(&self, height: u64, view: u64) -> u32 {
        (((height as u128) + (view as u128)) % (self.num_validators as u128)) as u32
    }
}

impl Default for BftConfig {
    fn default() -> Self {
        Self {
            num_validators: 4,
            max_batch_txs: DEFAULT_MAX_BATCH_TXS,
        }
    }
}

/// Discriminant for fixed-size pairwise BFT control messages.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum MsgKind {
    PrePrepare = 1,
    Prepare = 2,
    Commit = 3,
    ViewChange = 4,
    SyncCert = 5,
}

impl MsgKind {
    fn from_u8(v: u8) -> Result<Self, BftError> {
        match v {
            1 => Ok(Self::PrePrepare),
            2 => Ok(Self::Prepare),
            3 => Ok(Self::Commit),
            4 => Ok(Self::ViewChange),
            5 => Ok(Self::SyncCert),
            _ => Err(BftError::InvalidEncoding("unknown BFT message kind")),
        }
    }
}

/// Fixed 96-byte consensus vote / certificate payload transmitted inside a 128-byte [`WireFrame`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConsensusVote {
    pub kind: MsgKind,
    pub voter_id: u32,
    pub height: u64,
    pub view: u64,
    pub block_tag: [u8; 16],
    pub prev_tag: [u8; 16],
    pub tx_count: u32,
    /// For `MsgKind::ViewChange`: optional highest locked view (`block_tag` holds locked tag).
    pub locked_view: Option<u64>,
    /// For `MsgKind::ViewChange`: view-independent SHA3-256 content digest of the locked block
    /// so `locked_content_digest` advances atomically with `locked_view` across ViewChanges (H-11).
    pub locked_content_digest: Option<[u8; 32]>,
}

impl ConsensusVote {
    /// Zero-allocation serialization into a fixed 96-byte wire payload.
    pub fn to_payload(&self) -> [u8; WIRE_PAYLOAD_LEN] {
        let mut buf = [0u8; WIRE_PAYLOAD_LEN];
        buf[0] = self.kind as u8;
        buf[1] = u8::from(self.locked_view.is_some());
        buf[2] = u8::from(self.locked_content_digest.is_some());
        // byte 3 reserved zero
        buf[4..8].copy_from_slice(&self.voter_id.to_le_bytes());
        buf[8..16].copy_from_slice(&self.height.to_le_bytes());
        buf[16..24].copy_from_slice(&self.view.to_le_bytes());
        buf[24..40].copy_from_slice(&self.block_tag);
        buf[40..56].copy_from_slice(&self.prev_tag);
        if let Some(lv) = self.locked_view {
            buf[56..64].copy_from_slice(&lv.to_le_bytes());
        } else {
            buf[56..60].copy_from_slice(&self.tx_count.to_le_bytes());
        }
        if let Some(digest) = self.locked_content_digest {
            buf[64..96].copy_from_slice(&digest);
        }
        buf
    }

    /// Zero-allocation deserialization from a fixed 96-byte wire payload.
    pub fn from_payload(buf: &[u8; WIRE_PAYLOAD_LEN]) -> Result<Self, BftError> {
        let kind = MsgKind::from_u8(buf[0])?;
        let has_lock = buf[1] != 0;
        let has_digest = buf[2] != 0;
        let voter_id = u32::from_le_bytes(buf[4..8].try_into().unwrap());
        let height = u64::from_le_bytes(buf[8..16].try_into().unwrap());
        let view = u64::from_le_bytes(buf[16..24].try_into().unwrap());
        let mut block_tag = [0u8; 16];
        block_tag.copy_from_slice(&buf[24..40]);
        let mut prev_tag = [0u8; 16];
        prev_tag.copy_from_slice(&buf[40..56]);
        let (tx_count, locked_view) = if has_lock {
            let lv = u64::from_le_bytes(buf[56..64].try_into().unwrap());
            (0u32, Some(lv))
        } else {
            (u32::from_le_bytes(buf[56..60].try_into().unwrap()), None)
        };
        let locked_content_digest = if has_digest {
            let mut d = [0u8; 32];
            d.copy_from_slice(&buf[64..96]);
            Some(d)
        } else {
            None
        };

        Ok(Self {
            kind,
            voter_id,
            height,
            view,
            block_tag,
            prev_tag,
            tx_count,
            locked_view,
            locked_content_digest,
        })
    }
}

/// Quorum-certified finalization record for a committed [`TxBatchBlock`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockCertificate {
    pub height: u64,
    pub view: u64,
    pub leader_id: u32,
    pub block_tag: [u8; 16],
    pub prev_tag: [u8; 16],
    pub tx_count: u32,
    /// Distinct equal-weight validator IDs (`len >= 2f + 1`) that committed this block.
    pub commit_voters: Vec<u32>,
    /// Optional third-party-verifiable [`QuorumCertificate`] carrying validator OTS / Hybrid-Dual
    /// signatures so light clients and external peers can verify finality without pairwise keys.
    pub qc: Option<QuorumCertificate>,
}

/// Cryptographic evidence record emitted whenever a BFT validator receives two conflicting
/// votes from the same `validator_id` for the same `(height, view, phase)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BftEquivocationRecord {
    pub validator_id: u32,
    pub height: u64,
    pub view: u64,
    pub phase: VotePhase,
    pub tag_a: [u8; 16],
    pub tag_b: [u8; 16],
}

type ViewChangeLock = (u64, [u8; 16], Option<[u8; 32]>);

/// Maximum future view lookahead accepted in `on_view_change_frame` / `on_certified_view_change_lock` (M-16).
pub const MAX_VIEW_CHANGE_LOOKAHEAD: u64 = 64;

/// Default WOTS+ Merkle tree height for `BftCluster` transferable Prepare QC keys (`2^9 = 512`
/// single-use leaves before seamless rotation at finalized height checkpoints, M-05).
const BFT_CONSENSUS_WOTS_HEIGHT: u8 = 9;

/// Minimum remaining WOTS+ signatures before `ensure_epoch_keys_provisioned` rotates a validator's
/// transferable Prepare QC consensus key at a finalized height checkpoint (M-05).
const MIN_CONSENSUS_OTS_REMAINING: u32 = 16;

/// Transient state held by a validator during a single `(height, view)` BFT round.
#[derive(Default)]
struct RoundState {
    proposed_block: Option<TxBatchBlock>,
    prepare_votes: BTreeMap<[u8; 16], BTreeSet<u32>>,
    prepare_voter_tag: BTreeMap<u32, [u8; 16]>,
    /// Verified transferable `VotePhase::Prepare` signatures collected per authenticated
    /// `BlockHeader::header_hash()` so standalone `BftValidator::try_enter_commit` mints a
    /// genuine `locked_prepare_qc` without allowing `block_tag` poisoning or OOM (MED-03, H-11).
    prepare_qc_sigs: BTreeMap<Digest32, BTreeMap<u32, crate::safety_finality::ValidatorVoteSig>>,
    /// Per-voter authenticated `header_hash` already accepted in `prepare_qc_sigs` (H-11).
    prepare_qc_voter_hdr: BTreeMap<u32, Digest32>,
    commit_votes: BTreeMap<[u8; 16], BTreeSet<u32>>,
    commit_voter_tag: BTreeMap<u32, [u8; 16]>,
    /// Verified transferable `VotePhase::Commit` signatures collected per authenticated
    /// `BlockHeader::header_hash()` so `try_finalize_commit` ALWAYS emits a non-repudiable
    /// Commit QC (`BlockCertificate::qc = Some(...)`) enabling single-peer catch-up (`R15-HIGH-07`).
    commit_qc_sigs: BTreeMap<Digest32, BTreeMap<u32, crate::safety_finality::ValidatorVoteSig>>,
    /// Per-voter authenticated `header_hash` already accepted in `commit_qc_sigs` (`R15-HIGH-07`).
    commit_qc_voter_hdr: BTreeMap<u32, Digest32>,
    prepared_tag: Option<[u8; 16]>,
    /// Highest `target_view` for which this validator has already broadcast a `ViewChange` vote at
    /// the current height; freezes `leader_propose`, `on_pre_prepare_inner`, and `try_enter_commit`
    /// in any view `< highest_vc_sent_view` so unlocked `ViewChange` votes can never be
    /// contradicted by later locking/committing in the abandoned view (M-03).
    highest_vc_sent_view: Option<u64>,
    view_change_votes: BTreeMap<u64, BTreeMap<u32, Option<ViewChangeLock>>>,
    /// Single highest-view cryptographically verified Prepare QC lock retained per `target_view`
    /// (keyed by authenticated `hdr_hash` with `len() <= 1`, eliminating cache saturation DoS, H-10).
    certified_view_change_locks: BTreeMap<
        u64,
        BTreeMap<
            Digest32,
            (
                ViewChangeLock,
                crate::safety_finality::BlockHeader,
                QuorumCertificate,
            ),
        >,
    >,
}

impl RoundState {
    /// Full reset on height advancement (clears all transient round state and ViewChange buffers).
    fn clear(&mut self) {
        self.proposed_block = None;
        self.prepare_votes.clear();
        self.prepare_voter_tag.clear();
        self.prepare_qc_sigs.clear();
        self.prepare_qc_voter_hdr.clear();
        self.commit_votes.clear();
        self.commit_voter_tag.clear();
        self.commit_qc_sigs.clear();
        self.commit_qc_voter_hdr.clear();
        self.prepared_tag = None;
        self.view_change_votes.clear();
        self.certified_view_change_locks.clear();
    }

    /// View-transition reset retaining buffered future-view (`v > active_view`) `ViewChange`
    /// votes and certified Prepare QCs whose single-use OTP slots were already consumed (M-01).
    fn clear_for_view(&mut self, active_view: u64) {
        self.proposed_block = None;
        self.prepare_votes.clear();
        self.prepare_voter_tag.clear();
        self.prepare_qc_sigs.clear();
        self.prepare_qc_voter_hdr.clear();
        self.commit_votes.clear();
        self.commit_voter_tag.clear();
        self.commit_qc_sigs.clear();
        self.commit_qc_voter_hdr.clear();
        self.prepared_tag = None;
        self.view_change_votes.retain(|&v, _| v > active_view);
        self.certified_view_change_locks
            .retain(|&v, _| v > active_view);
    }
}

/// Independent BFT validator node with isolated ledger state, pairwise OTP+CW peer decks,
/// and dedicated single-use block sealing keys.
pub struct BftValidator {
    pub id: u32,
    pub config: BftConfig,
    pub online: bool,
    pub current_view: u64,
    /// Highest view in which this validator achieved a `2f + 1` Prepare lock for `next_height()`.
    pub locked_view: Option<u64>,
    /// Block integrity tag locked at `locked_view` (preserved safely across `ViewChange`s).
    pub locked_block_tag: Option<[u8; 16]>,
    /// View-independent content digest of the locked prepared block (enforced on `view > lv`, H-11).
    pub locked_content_digest: Option<[u8; 32]>,
    /// Transferable `VotePhase::Prepare` `(BlockHeader, QuorumCertificate)` backing this
    /// validator's lock so a lone locked honest validator (`cnt = 1`) can transfer its lock
    /// across ViewChange without liveness deadlock under pairwise MACs (H-11).
    pub locked_prepare_qc: Option<(crate::safety_finality::BlockHeader, QuorumCertificate)>,
    pub ledger: LedgerState,
    pub committed_blocks: BTreeMap<u64, TxBatchBlock>,
    pub certificates: BTreeMap<u64, BlockCertificate>,
    /// Cryptographic equivocation records detected during Prepare/Commit rounds.
    pub detected_equivocations: Vec<BftEquivocationRecord>,
    /// Cache of `(height, view, block_tag)` seals already verified during `on_pre_prepare` so
    /// a validator that drops offline before Commit can still rejoin via `sync_validator_from_quorum`
    /// or `catch_up_block_with_commit_qc` after its single-use `seal_deck` key was consumed, without
    /// allowing an equivocating leader's stale `PrePrepare` to poison Commit QC catch-up (M-14, HIGH-01).
    verified_seals: BTreeSet<(u64, u64, [u8; 16])>,
    outbound_links: BTreeMap<u32, OtpLinkDeck>,
    inbound_links: BTreeMap<u32, OtpLinkDeck>,
    seal_deck: BlockSealDeck,
    round: RoundState,
}

impl BftValidator {
    /// Next height this validator expects to finalize.
    #[inline]
    pub fn next_height(&self) -> u64 {
        self.ledger.height.saturating_add(1)
    }

    /// Remaining outbound OTP slots toward `peer_id`.
    pub fn outbound_slots_remaining(&self, peer_id: u32) -> usize {
        self.outbound_links
            .get(&peer_id)
            .map(OtpLinkDeck::remaining)
            .unwrap_or(0)
    }

    /// Remaining inbound OTP slots from `peer_id`.
    pub fn inbound_slots_remaining(&self, peer_id: u32) -> usize {
        self.inbound_links
            .get(&peer_id)
            .map(OtpLinkDeck::remaining)
            .unwrap_or(0)
    }

    /// Send a fixed-size OTP-encrypted + Carter-Wegman-authenticated vote frame to `to`.
    pub fn send_vote_frame(
        &mut self,
        to: u32,
        vote: &ConsensusVote,
    ) -> Result<WireFrame, BftError> {
        let deck = self
            .outbound_links
            .get_mut(&to)
            .ok_or(BftError::UnknownValidator(to))?;
        let payload = vote.to_payload();
        deck.seal_frame(self.id, to, &payload)
    }

    /// Verify and decrypt an inbound fixed-size vote frame from `from`.
    pub fn recv_vote_frame(
        &mut self,
        from: u32,
        frame: &WireFrame,
    ) -> Result<ConsensusVote, BftError> {
        let deck = self
            .inbound_links
            .get_mut(&from)
            .ok_or(BftError::UnknownValidator(from))?;
        let payload = deck.open_frame(frame, from, self.id)?;
        ConsensusVote::from_payload(&payload)
    }

    /// Broadcast a vote to all `targets` (excluding self), returning fixed-size [`WireFrame`]s.
    fn broadcast_vote(
        &mut self,
        targets: &[u32],
        vote: &ConsensusVote,
    ) -> Result<Vec<WireFrame>, BftError> {
        let mut frames = Vec::with_capacity(targets.len());
        for &peer in targets {
            if peer == self.id {
                continue;
            }
            frames.push(self.send_vote_frame(peer, vote)?);
        }
        Ok(frames)
    }

    /// **Phase 0 (Leader):** Propose a batched block for `(next_height, current_view)`.
    ///
    /// Consumes this validator's single-use block sealing key for `(height, view)`, validates
    /// the batch, locks the proposal locally, and produces pairwise authenticated `PrePrepare`
    /// and `Prepare` wire frames for all online peers.
    pub fn leader_propose(
        &mut self,
        txs: Vec<BinaryTx>,
        online_peers: &[u32],
    ) -> Result<(TxBatchBlock, Vec<WireFrame>, Vec<WireFrame>), BftError> {
        if !self.online {
            return Err(BftError::ValidatorOffline(self.id));
        }
        let height = self
            .ledger
            .height
            .checked_add(1)
            .ok_or(BftError::ChainLinkMismatch {
                expected_height: u64::MAX,
                got_height: u64::MAX,
            })?;
        let view = self.current_view;
        // M-03: Once a ViewChange vote has been broadcast for a strictly higher view, freeze the
        // abandoned view so this validator can never propose after claiming an older lock state.
        if self
            .round
            .highest_vc_sent_view
            .is_some_and(|vc_view| vc_view > view)
        {
            return Err(BftError::ConflictingPrePrepare { height, view });
        }
        let expected_leader = self.config.leader_for(height, view);
        if self.id != expected_leader {
            return Err(BftError::WrongLeader {
                expected: expected_leader,
                got: self.id,
            });
        }

        if self.locked_view.is_some_and(|lv| view <= lv) {
            return Err(BftError::ConflictingPrePrepare { height, view });
        }
        // BFT lock-safety invariant (H-24): after ViewChange (`view > lv`), leader MUST propose
        // the exact locked batch content digest if locked!
        if let Some(locked_digest) = self.locked_content_digest {
            let candidate_digest =
                TxBatchBlock::compute_content_digest(height, &self.ledger.tip_tag, &txs);
            if !crate::keccak::ct_eq_32(&candidate_digest, &locked_digest) {
                return Err(BftError::ConflictingPrePrepare { height, view });
            }
        }

        if txs.len() > self.config.max_batch_txs {
            return Err(BftError::BatchTooLarge {
                count: txs.len(),
                max: self.config.max_batch_txs,
            });
        }

        // Validate batch BEFORE consuming the single-use block sealing key.
        let precheck_block = TxBatchBlock {
            height,
            view,
            leader_id: self.id,
            prev_tag: self.ledger.tip_tag,
            txs,
            block_tag: GENESIS_TAG,
        };
        self.ledger.validate_batch_readonly(&precheck_block)?;
        let TxBatchBlock { txs, .. } = precheck_block;

        let seal_key = self.seal_deck.take_key(height, view)?;
        let block = TxBatchBlock::seal_with_limit(
            height,
            view,
            self.id,
            self.ledger.tip_tag,
            txs,
            seal_key,
            self.config.max_batch_txs,
        )?;
        self.verified_seals.insert((height, view, block.block_tag));

        self.round.clear_for_view(view);
        self.round.proposed_block = Some(block.clone());
        self.round
            .prepare_votes
            .entry(block.block_tag)
            .or_default()
            .insert(self.id);
        self.round.prepare_voter_tag.insert(self.id, block.block_tag);

        let pre_prepare_vote = ConsensusVote {
            kind: MsgKind::PrePrepare,
            voter_id: self.id,
            height,
            view,
            block_tag: block.block_tag,
            prev_tag: block.prev_tag,
            tx_count: block.txs.len() as u32,
            locked_view: None,
            locked_content_digest: None,
        };
        let prepare_vote = ConsensusVote {
            kind: MsgKind::Prepare,
            ..pre_prepare_vote
        };

        let pre_prepare_frames = self.broadcast_vote(online_peers, &pre_prepare_vote)?;
        let prepare_frames = self.broadcast_vote(online_peers, &prepare_vote)?;
        Ok((block, pre_prepare_frames, prepare_frames))
    }

    /// Independently verify every transaction's cryptographic signature AND `tx.sender_id -> pk`
    /// ownership binding inside a validator before voting `Prepare` (H-15).
    pub fn verify_batch_tx_auth(
        &self,
        txs: &[BinaryTx],
        auth_proofs: &[(&[u8], &[u8])],
        verifier: &dyn TxAuthVerifier,
        spent_nullifiers: &BTreeSet<Digest32>,
    ) -> Result<Vec<Digest32>, BftError> {
        if txs.len() != auth_proofs.len() {
            return Err(BftError::InvalidEncoding(
                "auth_proofs length must match txs length",
            ));
        }
        let mut staged_nullifiers: Vec<Digest32> = Vec::with_capacity(txs.len());
        let mut batch_seen: BTreeSet<Digest32> = BTreeSet::new();

        for (idx, (tx, &(pk, sig))) in txs.iter().zip(auth_proofs.iter()).enumerate() {
            // H-15 & H-21: Fail closed on unregistered accounts (blocks FCFS account takeover
            // and single-key multi-account batch drain!).
            let Some(expected_pk) = self.ledger.account_pubkey(tx.sender_id) else {
                return Err(BftError::InvalidTransaction {
                    index: idx,
                    reason: "tx.sender_id has no registered owner public key",
                });
            };
            if !crate::ct_hardening::ct_eq_bytes(expected_pk, pk) {
                return Err(BftError::InvalidTransaction {
                    index: idx,
                    reason: "signer public key does not match registered tx.sender_id owner",
                });
            }

            let raw = tx.to_bytes();
            let nullifier = verifier.verify_tx_auth(&raw, pk, sig).map_err(|_| {
                BftError::InvalidTransaction {
                    index: idx,
                    reason: "sender cryptographic auth verification failed",
                }
            })?;
            if spent_nullifiers.contains(&nullifier) || !batch_seen.insert(nullifier) {
                return Err(BftError::InvalidTransaction {
                    index: idx,
                    reason: "duplicate transaction auth nullifier (replay)",
                });
            }
            staged_nullifiers.push(nullifier);
        }
        Ok(staged_nullifiers)
    }

    /// **Phase 0 (Follower, Authenticated):** Verify leader `WireFrame` MAC, bounds, and peek-verify
    /// block seal STRICTLY BEFORE verifying per-tx cryptographic sender auth (`H-15`, `M-19`) so
    /// unauthenticated forged frames can NEVER burn one-time USS shares or waste CPU!
    pub fn on_pre_prepare_authenticated(
        &mut self,
        frame: &WireFrame,
        block: TxBatchBlock,
        auth_proofs: &[(&[u8], &[u8])],
        verifier: &dyn TxAuthVerifier,
        spent_nullifiers: &BTreeSet<Digest32>,
        online_peers: &[u32],
    ) -> Result<Vec<WireFrame>, BftError> {
        self.on_pre_prepare_inner(
            frame,
            block,
            Some((auth_proofs, verifier, spent_nullifiers)),
            online_peers,
        )
    }

    /// **Phase 0 (Follower):** Verify an incoming `PrePrepare` frame + `TxBatchBlock` from the
    /// current leader, verify the single-use Carter-Wegman block seal and batch validity, and
    /// broadcast pairwise authenticated `Prepare` wire frames.
    pub fn on_pre_prepare(
        &mut self,
        frame: &WireFrame,
        block: TxBatchBlock,
        online_peers: &[u32],
    ) -> Result<Vec<WireFrame>, BftError> {
        self.on_pre_prepare_inner(frame, block, None, online_peers)
    }

    fn on_pre_prepare_inner(
        &mut self,
        frame: &WireFrame,
        block: TxBatchBlock,
        tx_auth: Option<(&[(&[u8], &[u8])], &dyn TxAuthVerifier, &BTreeSet<Digest32>)>,
        online_peers: &[u32],
    ) -> Result<Vec<WireFrame>, BftError> {
        if !self.online {
            return Err(BftError::ValidatorOffline(self.id));
        }

        let height = self
            .ledger
            .height
            .checked_add(1)
            .ok_or(BftError::ChainLinkMismatch {
                expected_height: u64::MAX,
                got_height: block.height,
            })?;
        let view = self.current_view;
        // M-03: Once a ViewChange vote has been broadcast for a strictly higher view, freeze the
        // abandoned view so this validator can never propose after claiming an older lock state.
        if self
            .round
            .highest_vc_sent_view
            .is_some_and(|vc_view| vc_view > view)
        {
            return Err(BftError::ConflictingPrePrepare { height, view });
        }
        let expected_leader = self.config.leader_for(height, view);

        let vote = self.recv_vote_frame(expected_leader, frame)?;
        if vote.kind != MsgKind::PrePrepare
            || vote.voter_id != expected_leader
            || vote.height != height
            || vote.view != view
        {
            return Err(BftError::InvalidEncoding("mismatched PrePrepare metadata"));
        }

        if block.height != height
            || block.view != view
            || block.leader_id != expected_leader
            || block.txs.len() > self.config.max_batch_txs
            || block.txs.len() as u32 != vote.tx_count
            || !ct_eq_16(&block.block_tag, &vote.block_tag)
            || !ct_eq_16(&block.prev_tag, &vote.prev_tag)
            || !ct_eq_16(&block.prev_tag, &self.ledger.tip_tag)
        {
            return Err(BftError::ChainLinkMismatch {
                expected_height: height,
                got_height: block.height,
            });
        }

        // BFT Safety lock rule (H-11 / H-24): never accept a PrePrepare at or below an already-locked
        // view, AND for `view > lv`, enforce exact content digest match against any locked block!
        if self.locked_view.is_some_and(|lv| view <= lv) {
            return Err(BftError::ConflictingPrePrepare { height, view });
        }
        if let Some(locked_digest) = self.locked_content_digest {
            if !crate::keccak::ct_eq_32(&block.content_digest(), &locked_digest) {
                return Err(BftError::ConflictingPrePrepare { height, view });
            }
        }

        if let Some(existing) = &self.round.proposed_block {
            if !ct_eq_16(&existing.block_tag, &block.block_tag) {
                return Err(BftError::ConflictingPrePrepare { height, view });
            }
            // Idempotent duplicate matching PrePrepare: already verified & voted in this round.
            return Ok(Vec::new());
        }

        // H-23 & M-19: Validate batch semantics and peek-verify the block seal strictly BEFORE
        // verifying per-tx auth (protecting one-time USS shares from unauthenticated frames) and
        // BEFORE consuming the single-use seal key.
        self.ledger.validate_batch_readonly(&block)?;
        if !self.seal_deck.peek_verify_block_seal(height, view, &block)? {
            return Err(BftError::InvalidBlockSeal { height, view });
        }
        if let Some((auth_proofs, verifier, spent_nullifiers)) = tx_auth {
            self.verify_batch_tx_auth(&block.txs, auth_proofs, verifier, spent_nullifiers)?;
        } else if !block.txs.is_empty() {
            // HIGH-14: Never execute non-empty unauthenticated BinaryTx batches on public
            // `on_pre_prepare`; callers MUST supply cryptographic sender proofs via
            // `on_pre_prepare_authenticated`!
            return Err(BftError::InvalidTransaction {
                index: 0,
                reason: "HIGH-14: unauthenticated BinaryTx batch rejected; use on_pre_prepare_authenticated",
            });
        }
        if !self.seal_deck.verify_and_consume_block_seal(height, view, &block)? {
            return Err(BftError::InvalidBlockSeal { height, view });
        }
        // M-14 / HIGH-01: Cache verified `(height, view, block_tag)` seal so offline-before-commit
        // rejoin succeeds without `MissingBlockSealKey` while never blocking Commit QC catch-up.
        self.verified_seals.insert((height, view, block.block_tag));

        let block_tag = block.block_tag;
        let prev_tag = block.prev_tag;
        let tx_count = block.txs.len() as u32;

        self.round.proposed_block = Some(block);
        self.round
            .prepare_votes
            .entry(block_tag)
            .or_default()
            .insert(self.id);
        self.round.prepare_voter_tag.insert(self.id, block_tag);

        let prepare_vote = ConsensusVote {
            kind: MsgKind::Prepare,
            voter_id: self.id,
            height,
            view,
            block_tag,
            prev_tag,
            tx_count,
            locked_view: None,
            locked_content_digest: None,
        };
        self.broadcast_vote(online_peers, &prepare_vote)
    }

    /// Record a detected equivocation with `(validator_id, height, view, phase)` deduplication
    /// and a hard FIFO capacity cap (`MAX_DETECTED_EQUIVOCATIONS = 1_024`, M-05).
    fn record_detected_equivocation(&mut self, rec: BftEquivocationRecord) {
        const MAX_DETECTED_EQUIVOCATIONS: usize = 1_024;
        if self.detected_equivocations.iter().any(|e| {
            e.validator_id == rec.validator_id
                && e.height == rec.height
                && e.view == rec.view
                && e.phase == rec.phase
        }) {
            return;
        }
        if self.detected_equivocations.len() >= MAX_DETECTED_EQUIVOCATIONS {
            let excess = self.detected_equivocations.len() + 1 - MAX_DETECTED_EQUIVOCATIONS;
            self.detected_equivocations.drain(..excess);
        }
        self.detected_equivocations.push(rec);
    }

    /// **Phase 1 (Prepare):** Ingest an inbound OTP+CW authenticated `Prepare` frame.
    /// Enforces flat 1-validator = 1-equal-vote deduplication and rejects equivocating votes
    /// for two different `block_tag`s in the same `(height, view, Prepare)`.
    pub fn on_prepare_frame(&mut self, frame: &WireFrame) -> Result<(), BftError> {
        self.on_prepare_frame_with_evidence(frame)
            .map_err(|(err, _)| err)
    }

    /// Variant of [`Self::on_prepare_frame`] that immediately returns the structured
    /// [`BftEquivocationRecord`] if a conflicting `Prepare` vote was detected.
    pub fn on_prepare_frame_with_evidence(
        &mut self,
        frame: &WireFrame,
    ) -> Result<(), (BftError, Option<BftEquivocationRecord>)> {
        if !self.online {
            return Err((BftError::ValidatorOffline(self.id), None));
        }
        let vote = self
            .recv_vote_frame(frame.from, frame)
            .map_err(|e| (e, None))?;
        if vote.kind != MsgKind::Prepare
            || vote.voter_id != frame.from
            || vote.height != self.next_height()
            || vote.view != self.current_view
            || !ct_eq_16(&vote.prev_tag, &self.ledger.tip_tag)
        {
            return Err((BftError::InvalidEncoding("mismatched Prepare vote"), None));
        }

        if let Some(prev_tag) = self.round.prepare_voter_tag.get(&vote.voter_id) {
            if !ct_eq_16(prev_tag, &vote.block_tag) {
                let rec = BftEquivocationRecord {
                    validator_id: vote.voter_id,
                    height: vote.height,
                    view: vote.view,
                    phase: VotePhase::Prepare,
                    tag_a: *prev_tag,
                    tag_b: vote.block_tag,
                };
                self.record_detected_equivocation(rec.clone());
                return Err((
                    BftError::InvalidEncoding(
                        "equivocating Prepare vote for conflicting block_tag",
                    ),
                    Some(rec),
                ));
            }
            return Ok(());
        }
        self.round
            .prepare_voter_tag
            .insert(vote.voter_id, vote.block_tag);
        self.round
            .prepare_votes
            .entry(vote.block_tag)
            .or_default()
            .insert(vote.voter_id);
        Ok(())
    }

    /// Construct the canonical `VotePhase::Prepare` / `VotePhase::Commit` [`BlockHeader`] for
    /// `block` used in transferable QCs (MED-03, R16-CRIT-03: binds `block.block_tag` into
    /// `state_root[..16]` so QCs authenticate `block_tag` even after `seal_deck` is consumed).
    pub fn build_prepare_qc_header(block: &TxBatchBlock) -> crate::safety_finality::BlockHeader {
        let mut prev_header_hash = [0u8; 32];
        prev_header_hash[..16].copy_from_slice(&block.prev_tag);
        let mut state_root = [0u8; 32];
        state_root[..16].copy_from_slice(&block.block_tag);
        crate::safety_finality::BlockHeader {
            shard_id: 0,
            height: block.height,
            epoch: 0,
            view: block.view,
            proposer_id: block.leader_id as u64,
            prev_header_hash,
            tx_root: block.content_digest(),
            state_root,
            validator_set_root: [0u8; 32],
            nullifier_root: [0u8; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: block.height,
        }
    }

    /// Sign a transferable `VotePhase::Prepare` vote for `block` using `key` (MED-03).
    pub fn sign_prepare_qc_vote(
        block: &TxBatchBlock,
        key: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Result<crate::safety_finality::ValidatorVoteSig, BftError> {
        let hdr = Self::build_prepare_qc_header(block);
        let msg = hdr.vote_sign_bytes(VotePhase::Prepare);
        key.try_sign_message(&msg)
            .map_err(|_| BftError::InvalidEncoding("Prepare QC OTS signing key exhausted"))
    }

    /// Verify and record a peer's transferable `VotePhase::Prepare` signature for `block` so
    /// standalone `BftValidator::try_enter_commit` automatically assembles `locked_prepare_qc`
    /// without needing an external test harness (MED-03).
    pub fn on_prepare_qc_signature(
        &mut self,
        block: &TxBatchBlock,
        sig: crate::safety_finality::ValidatorVoteSig,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<(), BftError> {
        if !self.online {
            return Err(BftError::ValidatorOffline(self.id));
        }
        if block.height != self.next_height() || block.view != self.current_view {
            return Err(BftError::InvalidEncoding(
                "Prepare QC signature height/view mismatch",
            ));
        }
        if !ct_eq_16(&block.prev_tag, &self.ledger.tip_tag) {
            return Err(BftError::InvalidEncoding(
                "Prepare QC signature prev_tag does not match local tip_tag",
            ));
        }
        let expected_leader = self.config.leader_for(block.height, block.view);
        if block.leader_id != expected_leader {
            return Err(BftError::WrongLeader {
                expected: expected_leader,
                got: block.leader_id,
            });
        }
        let voter_u32 = u32::try_from(sig.validator_id)
            .map_err(|_| BftError::UnknownValidator(u32::MAX))?;
        if (voter_u32 as usize) >= self.config.num_validators {
            return Err(BftError::UnknownValidator(voter_u32));
        }
        let hdr = Self::build_prepare_qc_header(block);
        let hdr_hash = hdr.header_hash();
        let msg = hdr.vote_sign_bytes(VotePhase::Prepare);
        // H-09: Transferable Prepare QC votes are pure WOTS+ signatures (`uss_tag: None`), so
        // verification must use `verify_validator_vote_non_repudiable` under Hybrid-Dual mode.
        if !verifier.verify_validator_vote_non_repudiable(sig.validator_id, &msg, &sig) {
            return Err(BftError::InvalidMac);
        }
        // H-11: Key strictly by authenticated `hdr_hash` and allow at most one Prepare QC
        // header per voter per (height, view) so untrusted `block.block_tag` can never poison
        // `locked_prepare_qc` or allocate unbounded buckets.
        if let Some(&prev_hdr) = self.round.prepare_qc_voter_hdr.get(&voter_u32) {
            if prev_hdr != hdr_hash {
                return Err(BftError::InvalidEncoding(
                    "equivocating Prepare QC signature for same (height, view)",
                ));
            }
            return Ok(());
        }
        self.round.prepare_qc_voter_hdr.insert(voter_u32, hdr_hash);
        self.round
            .prepare_qc_sigs
            .entry(hdr_hash)
            .or_default()
            .insert(voter_u32, sig);
        Ok(())
    }

    /// Check if this validator has collected `>= 2f + 1` equal `Prepare` votes for its locked
    /// proposal; if so, transition to Prepared, automatically assemble a transferable Prepare QC
    /// if `>= 2f + 1` Prepare signatures were received (MED-03), and broadcast `Commit` frames.
    pub fn try_enter_commit(&mut self, online_peers: &[u32]) -> Result<Vec<WireFrame>, BftError> {
        if !self.online {
            return Err(BftError::ValidatorOffline(self.id));
        }
        // M-03: Reject locking/entering Commit in an old view already abandoned via ViewChange.
        if self
            .round
            .highest_vc_sent_view
            .is_some_and(|vc_view| vc_view > self.current_view)
        {
            return Err(BftError::ConflictingPrePrepare {
                height: self.next_height(),
                view: self.current_view,
            });
        }
        let Some(block) = &self.round.proposed_block else {
            return Err(BftError::QuorumNotReached {
                phase: "Prepare",
                height: self.next_height(),
                view: self.current_view,
                max_votes: 0,
                quorum: self.config.quorum(),
            });
        };

        let tag = block.block_tag;
        let prev_tag = block.prev_tag;
        let tx_count = block.txs.len() as u32;
        let height = block.height;
        let view = block.view;

        let count = self
            .round
            .prepare_votes
            .get(&tag)
            .map(BTreeSet::len)
            .unwrap_or(0);
        if count < self.config.quorum() {
            return Err(BftError::QuorumNotReached {
                phase: "Prepare",
                height,
                view,
                max_votes: count,
                quorum: self.config.quorum(),
            });
        }

        // R15-HIGH-06: Require a genuine transferable non-repudiable `VotePhase::Prepare` QC
        // (`>= 2f + 1` verified WOTS+ signatures keyed by `prep_hdr.header_hash()`) BEFORE setting
        // `locked_*` or emitting `Commit` votes! This eliminates un-transferable pairwise locks
        // that allowed `f = 1` Byzantine validator to permanently deadlock consensus liveness.
        let prep_hdr = Self::build_prepare_qc_header(block);
        let prep_hash = prep_hdr.header_hash();
        let prep_qc_count = self
            .round
            .prepare_qc_sigs
            .get(&prep_hash)
            .map(BTreeMap::len)
            .unwrap_or(0);
        if prep_qc_count < self.config.quorum() {
            return Err(BftError::QuorumNotReached {
                phase: "PrepareQC",
                height,
                view,
                max_votes: prep_qc_count,
                quorum: self.config.quorum(),
            });
        }
        let prep_qc = QuorumCertificate {
            height: prep_hdr.height,
            view: prep_hdr.view,
            header_hash: prep_hash,
            phase: VotePhase::Prepare,
            signatures: self
                .round
                .prepare_qc_sigs
                .get(&prep_hash)
                .expect("checked quorum above")
                .values()
                .cloned()
                .collect(),
        };

        let content_digest = block.content_digest();
        self.round.prepared_tag = Some(tag);
        // Lock on this prepared block WITH its mandatory transferable Prepare QC so safety AND
        // liveness are preserved across any subsequent ViewChange.
        self.locked_view = Some(view);
        self.locked_block_tag = Some(tag);
        self.locked_content_digest = Some(content_digest);
        self.locked_prepare_qc = Some((prep_hdr, prep_qc));
        self.round
            .commit_votes
            .entry(tag)
            .or_default()
            .insert(self.id);
        self.round.commit_voter_tag.insert(self.id, tag);

        let commit_vote = ConsensusVote {
            kind: MsgKind::Commit,
            voter_id: self.id,
            height,
            view,
            block_tag: tag,
            prev_tag,
            tx_count,
            locked_view: None,
            locked_content_digest: None,
        };
        self.broadcast_vote(online_peers, &commit_vote)
    }

    /// Sign a transferable `VotePhase::Commit` vote for `block` using `key` (`R15-HIGH-07`).
    pub fn sign_commit_qc_vote(
        block: &TxBatchBlock,
        key: &crate::safety_finality::HashOtsValidatorKey,
    ) -> Result<crate::safety_finality::ValidatorVoteSig, BftError> {
        let hdr = Self::build_prepare_qc_header(block);
        let msg = hdr.vote_sign_bytes(VotePhase::Commit);
        key.try_sign_message(&msg)
            .map_err(|_| BftError::InvalidEncoding("Commit QC OTS signing key exhausted"))
    }

    /// Verify and record a peer's transferable `VotePhase::Commit` WOTS+ signature for `block` so
    /// [`Self::try_finalize_commit`] assembles a non-repudiable Commit `QuorumCertificate`
    /// enabling single-peer catch-up under asymmetric finalization (`R15-HIGH-07`).
    pub fn on_commit_qc_signature(
        &mut self,
        block: &TxBatchBlock,
        sig: crate::safety_finality::ValidatorVoteSig,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<(), BftError> {
        if !self.online {
            return Err(BftError::ValidatorOffline(self.id));
        }
        if block.height != self.next_height() || block.view != self.current_view {
            return Err(BftError::InvalidEncoding(
                "Commit QC signature height/view mismatch",
            ));
        }
        if !ct_eq_16(&block.prev_tag, &self.ledger.tip_tag) {
            return Err(BftError::InvalidEncoding(
                "Commit QC signature prev_tag does not match local tip_tag",
            ));
        }
        let expected_leader = self.config.leader_for(block.height, block.view);
        if block.leader_id != expected_leader {
            return Err(BftError::WrongLeader {
                expected: expected_leader,
                got: block.leader_id,
            });
        }
        let voter_u32 = u32::try_from(sig.validator_id)
            .map_err(|_| BftError::UnknownValidator(u32::MAX))?;
        if (voter_u32 as usize) >= self.config.num_validators {
            return Err(BftError::UnknownValidator(voter_u32));
        }
        let hdr = Self::build_prepare_qc_header(block);
        let hdr_hash = hdr.header_hash();
        let msg = hdr.vote_sign_bytes(VotePhase::Commit);
        if !verifier.verify_validator_vote_non_repudiable(sig.validator_id, &msg, &sig) {
            return Err(BftError::InvalidMac);
        }
        if let Some(&prev_hdr) = self.round.commit_qc_voter_hdr.get(&voter_u32) {
            if prev_hdr != hdr_hash {
                return Err(BftError::InvalidEncoding(
                    "equivocating Commit QC signature for same (height, view)",
                ));
            }
            return Ok(());
        }
        self.round.commit_qc_voter_hdr.insert(voter_u32, hdr_hash);
        self.round
            .commit_qc_sigs
            .entry(hdr_hash)
            .or_default()
            .insert(voter_u32, sig);
        Ok(())
    }

    /// **Phase 2 (Commit):** Ingest an inbound OTP+CW authenticated `Commit` frame, rejecting
    /// equivocating Commit votes for conflicting `block_tag`s in the same `(height, view)`.
    pub fn on_commit_frame(&mut self, frame: &WireFrame) -> Result<(), BftError> {
        self.on_commit_frame_with_evidence(frame)
            .map_err(|(err, _)| err)
    }

    /// Variant of [`Self::on_commit_frame`] that immediately returns the structured
    /// [`BftEquivocationRecord`] if a conflicting `Commit` vote was detected.
    pub fn on_commit_frame_with_evidence(
        &mut self,
        frame: &WireFrame,
    ) -> Result<(), (BftError, Option<BftEquivocationRecord>)> {
        if !self.online {
            return Err((BftError::ValidatorOffline(self.id), None));
        }
        let vote = self
            .recv_vote_frame(frame.from, frame)
            .map_err(|e| (e, None))?;
        if vote.kind != MsgKind::Commit
            || vote.voter_id != frame.from
            || vote.height != self.next_height()
            || vote.view != self.current_view
            || !ct_eq_16(&vote.prev_tag, &self.ledger.tip_tag)
        {
            return Err((BftError::InvalidEncoding("mismatched Commit vote"), None));
        }

        if let Some(prev_tag) = self.round.commit_voter_tag.get(&vote.voter_id) {
            if !ct_eq_16(prev_tag, &vote.block_tag) {
                let rec = BftEquivocationRecord {
                    validator_id: vote.voter_id,
                    height: vote.height,
                    view: vote.view,
                    phase: VotePhase::Commit,
                    tag_a: *prev_tag,
                    tag_b: vote.block_tag,
                };
                self.record_detected_equivocation(rec.clone());
                return Err((
                    BftError::InvalidEncoding(
                        "equivocating Commit vote for conflicting block_tag",
                    ),
                    Some(rec),
                ));
            }
            return Ok(());
        }
        self.round
            .commit_voter_tag
            .insert(vote.voter_id, vote.block_tag);
        self.round
            .commit_votes
            .entry(vote.block_tag)
            .or_default()
            .insert(vote.voter_id);
        Ok(())
    }

    /// Finalize the prepared block if `>= 2f + 1` equal `Commit` votes have been verified.
    /// Applies all transactions atomically, stores the [`BlockCertificate`], and resets view to `0`.
    pub fn try_finalize_commit(&mut self) -> Result<BlockCertificate, BftError> {
        if !self.online {
            return Err(BftError::ValidatorOffline(self.id));
        }
        let height = self.next_height();
        let view = self.current_view;

        let Some(prepared_tag) = self.round.prepared_tag else {
            return Err(BftError::QuorumNotReached {
                phase: "Commit",
                height,
                view,
                max_votes: 0,
                quorum: self.config.quorum(),
            });
        };

        let voters: Vec<u32> = self
            .round
            .commit_votes
            .get(&prepared_tag)
            .map(|s| s.iter().copied().collect())
            .unwrap_or_default();

        if voters.len() < self.config.quorum() {
            return Err(BftError::QuorumNotReached {
                phase: "Commit",
                height,
                view,
                max_votes: voters.len(),
                quorum: self.config.quorum(),
            });
        }

        let block = self
            .round
            .proposed_block
            .take()
            .ok_or(BftError::QuorumNotReached {
                phase: "Commit",
                height,
                view,
                max_votes: 0,
                quorum: self.config.quorum(),
            })?;

        if !ct_eq_16(&block.block_tag, &prepared_tag) {
            self.round.proposed_block = Some(block);
            return Err(BftError::ConflictingPrePrepare { height, view });
        }

        // R15-HIGH-07: Assemble a mandatory transferable non-repudiable `VotePhase::Commit` QC
        // BEFORE finalizing and advancing `next_height()` so asymmetric finalization by 1 honest
        // validator can ALWAYS catch up all remaining honest validators in a single hop!
        let commit_hdr = Self::build_prepare_qc_header(&block);
        let commit_hash = commit_hdr.header_hash();
        let commit_qc_count = self
            .round
            .commit_qc_sigs
            .get(&commit_hash)
            .map(BTreeMap::len)
            .unwrap_or(0);
        if commit_qc_count < self.config.quorum() {
            self.round.proposed_block = Some(block);
            return Err(BftError::QuorumNotReached {
                phase: "CommitQC",
                height,
                view,
                max_votes: commit_qc_count,
                quorum: self.config.quorum(),
            });
        }
        let commit_qc = QuorumCertificate {
            height: commit_hdr.height,
            view: commit_hdr.view,
            header_hash: commit_hash,
            phase: VotePhase::Commit,
            signatures: self
                .round
                .commit_qc_sigs
                .get(&commit_hash)
                .expect("checked CommitQC quorum above")
                .values()
                .cloned()
                .collect(),
        };

        if let Err(err) = self.ledger.apply_committed_block(&block) {
            self.round.proposed_block = Some(block);
            return Err(err);
        }

        let cert = BlockCertificate {
            height: block.height,
            view: block.view,
            leader_id: block.leader_id,
            block_tag: block.block_tag,
            prev_tag: block.prev_tag,
            tx_count: block.txs.len() as u32,
            commit_voters: voters,
            qc: Some(commit_qc),
        };
        self.committed_blocks.insert(block.height, block);
        self.certificates.insert(cert.height, cert.clone());
        self.verified_seals.retain(|&(h, _, _)| h > self.ledger.height);
        self.current_view = 0;
        self.locked_view = None;
        self.locked_block_tag = None;
        self.locked_content_digest = None;
        self.locked_prepare_qc = None;
        self.round.highest_vc_sent_view = None;
        self.round.clear();

        Ok(cert)
    }

    /// Catch up this validator by a single height using a transferable non-repudiable
    /// `VotePhase::Commit` [`QuorumCertificate`] and matching [`TxBatchBlock`] from ANY single
    /// honest peer (`R15-HIGH-07`), eliminating asymmetric-finalization liveness deadlocks!
    pub fn catch_up_block_with_commit_qc(
        &mut self,
        block: TxBatchBlock,
        commit_qc: QuorumCertificate,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<BlockCertificate, BftError> {
        let expected_h = self.next_height();
        if block.height != expected_h {
            return Err(BftError::ChainLinkMismatch {
                expected_height: expected_h,
                got_height: block.height,
            });
        }
        if !ct_eq_16(&block.prev_tag, &self.ledger.tip_tag) {
            return Err(BftError::InvalidEncoding(
                "Commit QC catch-up block prev_tag disagrees with local tip_tag",
            ));
        }
        let expected_leader = self.config.leader_for(block.height, block.view);
        if block.leader_id != expected_leader {
            return Err(BftError::WrongLeader {
                expected: expected_leader,
                got: block.leader_id,
            });
        }
        if commit_qc.phase != VotePhase::Commit
            || commit_qc.height != block.height
            || commit_qc.view != block.view
        {
            return Err(BftError::InvalidEncoding(
                "Commit QC phase/height/view disagrees with catch-up block",
            ));
        }
        let commit_hdr = Self::build_prepare_qc_header(&block);
        let commit_hash = commit_hdr.header_hash();
        if commit_qc.header_hash != commit_hash {
            return Err(BftError::InvalidEncoding(
                "Commit QC header_hash disagrees with catch-up block content digest",
            ));
        }
        let committee: BTreeSet<u64> = (0..self.config.num_validators as u64).collect();
        let empty_slashed = BTreeSet::new();
        // R16-HIGH-05 & R16-LOW-01: Use `verify_non_repudiable(..., false)` so Hybrid-Dual mode
        // never deadlocks asymmetric Commit QC catch-up, and retain only the verified `valid_signers`
        // for `BlockCertificate::commit_voters`.
        let valid_signers = commit_qc
            .verify_non_repudiable(
                &commit_hdr,
                self.config.quorum(),
                Some(&committee),
                &empty_slashed,
                verifier,
                false,
            )
            .map_err(|_| BftError::InvalidMac)?;

        // R16-CRIT-03 / R17-HIGH-01: `build_prepare_qc_header` cryptographically commits
        // `block.block_tag` into `commit_hdr.state_root[..16]` (verified above under >= 2f+1
        // non-repudiable WOTS+ signatures). Only verify local `seal_deck` when `(h, v)` is still
        // unconsumed and `(h, v, block_tag)` is not already in `verified_seals`; NEVER reject a
        // Commit-QC-certified block due to an equivocating leader's stale `PrePrepare` seal entry!
        let already_verified = self.verified_seals.iter().any(|&(sh, sv, ref tag)| {
            sh == block.height && sv == block.view && ct_eq_16(tag, &block.block_tag)
        });
        if !already_verified && self.seal_deck.contains(block.height, block.view) {
            if !self
                .seal_deck
                .verify_and_consume_block_seal(block.height, block.view, &block)?
            {
                return Err(BftError::InvalidBlockSeal {
                    height: block.height,
                    view: block.view,
                });
            }
        }

        self.ledger.apply_committed_block(&block)?;
        let commit_voters: Vec<u32> = valid_signers
            .into_iter()
            .filter_map(|vid| u32::try_from(vid).ok())
            .collect();
        let cert = BlockCertificate {
            height: block.height,
            view: block.view,
            leader_id: block.leader_id,
            block_tag: block.block_tag,
            prev_tag: block.prev_tag,
            tx_count: block.txs.len() as u32,
            commit_voters,
            qc: Some(commit_qc),
        };
        let h = block.height;
        self.committed_blocks.insert(h, block);
        self.certificates.insert(h, cert.clone());
        self.verified_seals.retain(|&(sh, _, _)| sh > h);
        self.current_view = 0;
        self.locked_view = None;
        self.locked_block_tag = None;
        self.locked_content_digest = None;
        self.locked_prepare_qc = None;
        self.round.highest_vc_sent_view = None;
        self.round.clear();
        Ok(cert)
    }

    /// Attach a transferable `VotePhase::Prepare` `(BlockHeader, QuorumCertificate)` to this
    /// validator's active lock so `ViewChange` propagates the lock even when only 1 honest
    /// locked validator participates in the new view (H-11).
    pub fn attach_locked_prepare_qc(
        &mut self,
        prepared_header: crate::safety_finality::BlockHeader,
        prepare_qc: QuorumCertificate,
    ) {
        self.locked_prepare_qc = Some((prepared_header, prepare_qc));
    }

    /// Retrieve this validator's transferable `VotePhase::Prepare` QC if currently locked (H-11).
    pub fn locked_prepare_qc(
        &self,
    ) -> Option<&(crate::safety_finality::BlockHeader, QuorumCertificate)> {
        self.locked_prepare_qc.as_ref()
    }

    /// Broadcast an authenticated `ViewChange` vote for `target_view` (`> self.current_view`)
    /// carrying any locked `(locked_view, locked_block_tag, locked_content_digest)` to all
    /// `online_peers` (H-11).
    pub fn start_view_change(
        &mut self,
        target_view: u64,
        online_peers: &[u32],
    ) -> Result<Vec<WireFrame>, BftError> {
        if !self.online {
            return Err(BftError::ValidatorOffline(self.id));
        }
        if target_view <= self.current_view {
            return Err(BftError::InvalidEncoding(
                "ViewChange target_view must be strictly greater than current_view",
            ));
        }
        let my_lock = match (self.locked_view, self.locked_block_tag) {
            (Some(lv), Some(lt)) => Some((lv, lt, self.locked_content_digest)),
            _ => None,
        };
        // M-03: Freeze the abandoned `self.current_view` as soon as we emit a ViewChange for
        // `target_view`, preventing any subsequent proposal, prepare, or commit in old views.
        self.round.highest_vc_sent_view = Some(
            self.round
                .highest_vc_sent_view
                .map_or(target_view, |cur| cur.max(target_view)),
        );
        self.round
            .view_change_votes
            .entry(target_view)
            .or_default()
            .insert(self.id, my_lock);

        let vote = ConsensusVote {
            kind: MsgKind::ViewChange,
            voter_id: self.id,
            height: self.next_height(),
            view: target_view,
            block_tag: my_lock.map(|(_, t, _)| t).unwrap_or(GENESIS_TAG),
            prev_tag: self.ledger.tip_tag,
            tx_count: 0,
            locked_view: my_lock.map(|(v, _, _)| v),
            locked_content_digest: my_lock.and_then(|(_, _, d)| d),
        };
        self.broadcast_vote(online_peers, &vote)
    }

    /// Ingest an inbound authenticated `ViewChange` vote frame carrying optional locked state.
    pub fn on_view_change_frame(&mut self, frame: &WireFrame) -> Result<(), BftError> {
        if !self.online {
            return Err(BftError::ValidatorOffline(self.id));
        }
        let vote = self.recv_vote_frame(frame.from, frame)?;
        if vote.kind != MsgKind::ViewChange
            || vote.voter_id != frame.from
            || vote.height != self.next_height()
            || vote.view <= self.current_view
            || vote.view > self.current_view.saturating_add(MAX_VIEW_CHANGE_LOOKAHEAD)
            || !ct_eq_16(&vote.prev_tag, &self.ledger.tip_tag)
            || vote.locked_view.is_some_and(|lv| lv >= vote.view)
        {
            return Err(BftError::InvalidEncoding("mismatched ViewChange vote"));
        }
        let lock = vote
            .locked_view
            .map(|lv| (lv, vote.block_tag, vote.locked_content_digest));
        let entry = self.round.view_change_votes.entry(vote.view).or_default();
        if let Some(existing) = entry.get(&vote.voter_id) {
            if *existing != lock {
                return Err(BftError::InvalidEncoding(
                    "equivocating ViewChange lock for same target_view",
                ));
            }
            return Ok(());
        }
        entry.insert(vote.voter_id, lock);
        Ok(())
    }

    /// Attach a cryptographically verified `VotePhase::Prepare` [`QuorumCertificate`] (`>= quorum`
    /// distinct active committee signatures) backing a lone validator's ViewChange lock claim for
    /// `target_view` (M-16, C-18).
    ///
    /// Strictly binds `(block_tag, content_digest)` to authenticated fields of `prepared_header`
    /// (`prev_header_hash[..16] == ledger.tip_tag`, `content_digest == Some(prepared_header.tx_root)`,
    /// and `block_tag == prepared_header.header_hash()[..16]`) so an adversary can never replay a
    /// valid Prepare QC with a forged or `None` content digest.
    pub fn on_certified_view_change_lock(
        &mut self,
        target_view: u64,
        block_tag: [u8; 16],
        content_digest: Option<[u8; 32]>,
        prepared_header: &crate::safety_finality::BlockHeader,
        prepare_qc: &QuorumCertificate,
        verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
    ) -> Result<(), BftError> {
        if !self.online {
            return Err(BftError::ValidatorOffline(self.id));
        }
        if target_view <= self.current_view
            || target_view > self.current_view.saturating_add(MAX_VIEW_CHANGE_LOOKAHEAD)
            || prepared_header.shard_id != 0
            || prepared_header.epoch != 0
            || prepared_header.height != self.next_height()
            || prepared_header.view >= target_view
            || prepared_header.proposer_id
                != self
                    .config
                    .leader_for(prepared_header.height, prepared_header.view) as u64
            || prepared_header.prev_header_hash[16..] != [0u8; 16]
            || prepare_qc.phase != VotePhase::Prepare
        {
            return Err(BftError::InvalidEncoding(
                "invalid Prepare QC metadata for ViewChange lock",
            ));
        }
        // C-18: Forbid content_digest == None and strictly bind prev_header_hash, block_tag,
        // and content_digest directly to authenticated fields of prepared_header.
        let Some(claimed_digest) = content_digest else {
            return Err(BftError::InvalidEncoding(
                "certified ViewChange lock requires non-empty content_digest",
            ));
        };
        let prev_prefix: [u8; 16] = prepared_header.prev_header_hash[..16]
            .try_into()
            .expect("16-byte prefix");
        if !ct_eq_16(&prev_prefix, &self.ledger.tip_tag) {
            return Err(BftError::InvalidEncoding(
                "prepared_header prev_header_hash does not match local ledger tip_tag",
            ));
        }
        if !crate::keccak::ct_eq_32(&claimed_digest, &prepared_header.tx_root) {
            return Err(BftError::InvalidEncoding(
                "certified ViewChange content_digest does not match prepared_header.tx_root",
            ));
        }
        let hdr_hash = prepared_header.header_hash();
        let mut derived_tag = [0u8; 16];
        derived_tag.copy_from_slice(&hdr_hash[..16]);
        if !ct_eq_16(&block_tag, &derived_tag) {
            return Err(BftError::InvalidEncoding(
                "certified ViewChange block_tag does not match prepared_header digest",
            ));
        }
        // H-10: Retain strictly the single highest-view verified Prepare QC per `target_view`.
        // Fast-ignore any duplicate or lower/equal-view QC BEFORE WOTS+ verification so stale
        // historical Prepare QCs can NEVER saturate a cache or block a strictly higher-view lock!
        if let Some(view_locks) = self.round.certified_view_change_locks.get(&target_view)
            && let Some(((existing_view, _, _), _, _)) = view_locks.values().next()
            && prepared_header.view <= *existing_view
        {
            return Ok(());
        }
        let committee: BTreeSet<u64> = (0..self.config.num_validators as u64).collect();
        // H-09: Transferable Prepare QC verification must use non-repudiable public WOTS+
        // verification so Hybrid-Dual mode does not deadlock single-locked-survivor ViewChange.
        prepare_qc
            .verify_non_repudiable(
                prepared_header,
                self.config.quorum(),
                Some(&committee),
                &BTreeSet::new(),
                verifier,
                false,
            )
            .map_err(|_| BftError::InvalidEncoding("ViewChange Prepare QC failed verification"))?;
        let view_locks = self
            .round
            .certified_view_change_locks
            .entry(target_view)
            .or_default();
        view_locks.clear();
        view_locks.insert(
            hdr_hash,
            (
                (prepared_header.view, derived_tag, Some(prepared_header.tx_root)),
                prepared_header.clone(),
                prepare_qc.clone(),
            ),
        );
        Ok(())
    }

    /// Advance to `target_view` (`> self.current_view`) if `>= quorum` equal `ViewChange` votes
    /// have been verified, preserving `(locked_view, locked_block_tag, locked_content_digest)`
    /// atomically across the view transition (H-11, M-16, C-18).
    pub fn try_complete_view_change(&mut self, target_view: u64) -> Result<(), BftError> {
        if target_view <= self.current_view {
            return Err(BftError::InvalidEncoding(
                "ViewChange target_view must be strictly greater than current_view",
            ));
        }
        let votes = self.round.view_change_votes.get(&target_view);
        let count = votes.map(BTreeMap::len).unwrap_or(0);
        if count < self.config.quorum() {
            return Err(BftError::QuorumNotReached {
                phase: "ViewChange",
                height: self.next_height(),
                view: target_view,
                max_votes: count,
                quorum: self.config.quorum(),
            });
        }
        // C-18 & M-04: Evaluate genuine >= f + 1 pairwise OTP+CW ViewChange locks FIRST so a
        // certified Prepare QC at the same view can never suppress or override an honest f + 1
        // lock. Key content-bound locks strictly by canonical `(locked_view, content_digest)` so
        // direct lockers (`block.block_tag`) and QC-inherited lockers (`header_hash[..16]`) ALWAYS
        // coalesce into the same tally bucket!
        let min_honest_attestations = self.config.max_faults() + 1;
        if let Some(map) = votes {
            let mut lock_counts: BTreeMap<
                (u64, Option<[u8; 32]>, Option<[u8; 16]>),
                (usize, [u8; 16]),
            > = BTreeMap::new();
            for lock in map.values().flatten() {
                if lock.0 < target_view {
                    let key = match lock.2 {
                        Some(digest) => (lock.0, Some(digest), None),
                        None => (lock.0, None, Some(lock.1)),
                    };
                    let entry = lock_counts.entry(key).or_insert((0, lock.1));
                    entry.0 += 1;
                }
            }
            for ((lv, digest_opt, _), (cnt, tag)) in lock_counts {
                if cnt >= min_honest_attestations && self.locked_view.is_none_or(|cur| lv > cur) {
                    self.locked_view = Some(lv);
                    self.locked_block_tag = Some(tag);
                    self.locked_content_digest = digest_opt;
                    if self
                        .locked_prepare_qc
                        .as_ref()
                        .is_some_and(|(h, _)| h.view < lv)
                    {
                        self.locked_prepare_qc = None;
                    }
                }
            }
        }
        // M-16 / C-18 / H-25: Adopt strictly higher-view cryptographically verified Prepare QCs
        // AND preserve `(prepared_header, prepare_qc)` in `self.locked_prepare_qc` so lock
        // transferability survives consecutive multi-view changes!
        if let Some(cert_locks) = self.round.certified_view_change_locks.get(&target_view) {
            for ((lv, tag, digest_opt), hdr, qc) in cert_locks.values() {
                if *lv < target_view && digest_opt.is_some() {
                    let strictly_higher = self.locked_view.is_none_or(|cur| *lv > cur);
                    let upgrades_same_lock_with_qc = self.locked_view == Some(*lv)
                        && self.locked_content_digest == *digest_opt
                        && self.locked_prepare_qc.is_none();
                    if strictly_higher || upgrades_same_lock_with_qc {
                        self.locked_view = Some(*lv);
                        self.locked_block_tag = Some(*tag);
                        self.locked_content_digest = *digest_opt;
                        self.locked_prepare_qc = Some((hdr.clone(), qc.clone()));
                    }
                }
            }
        }
        self.current_view = target_view;
        if self
            .round
            .highest_vc_sent_view
            .is_some_and(|vc_view| vc_view <= target_view)
        {
            self.round.highest_vc_sent_view = None;
        }
        self.round.clear_for_view(target_view);
        Ok(())
    }

    /// Discard uncommitted transient round state (e.g., after an aborted equivocation round),
    /// retaining buffered future-view `ViewChange` votes and locks (M-01).
    pub fn abort_round(&mut self) {
        self.round.clear_for_view(self.current_view);
    }

    /// Send an authenticated `SyncCert` wire frame attesting this validator's committed
    /// certificate at `height` to a rejoining peer `target_id`.
    pub fn send_sync_cert_frame(
        &mut self,
        target_id: u32,
        height: u64,
    ) -> Result<Option<WireFrame>, BftError> {
        if !self.online {
            return Ok(None);
        }
        let Some(cert) = self.certificates.get(&height) else {
            return Ok(None);
        };
        let vote = ConsensusVote {
            kind: MsgKind::SyncCert,
            voter_id: self.id,
            height: cert.height,
            view: cert.view,
            block_tag: cert.block_tag,
            prev_tag: cert.prev_tag,
            tx_count: cert.tx_count,
            locked_view: None,
            locked_content_digest: None,
        };
        let frame = self.send_vote_frame(target_id, &vote)?;
        Ok(Some(frame))
    }
}

// ============================================================================
// 5. Offline Validator Catch-Up & State Sync
// ============================================================================

/// Catch up a previously offline validator (`target_id`) by collecting and verifying a quorum
/// of `>= 2f + 1` matching authenticated block certificates (`SyncCert`) from peers over
/// pairwise OTP+CW links for every missed height, verifying each block's single-use
/// Carter-Wegman seal with `target_id`'s own local key deck, and replaying the ledger cleanly.
///
/// Returns the number of missed blocks synced.
pub fn sync_validator_from_quorum(
    target_id: u32,
    validators: &mut [BftValidator],
) -> Result<usize, BftError> {
    let idx = target_id as usize;
    if idx >= validators.len() {
        return Err(BftError::UnknownValidator(target_id));
    }

    let config = validators[idx].config;
    let quorum = config.quorum();

    // H-20: Bring validator online WITHOUT wiping BFT lock state! Locks are only cleared
    // strictly inside the sync loop AFTER a verified higher certified block advances height.
    validators[idx].online = true;

    // M-18: Use the (f + 1)-th highest online peer height so <= f Byzantine peers claiming
    // bogus heights (e.g. u64::MAX) can NEVER break quorum sync!
    let mut peer_heights: Vec<u64> = validators
        .iter()
        .filter(|v| v.id != target_id && v.online)
        .map(|v| v.ledger.height)
        .collect();
    peer_heights.sort_unstable_by(|a, b| b.cmp(a));
    let max_peer_height = peer_heights
        .get(config.max_faults())
        .copied()
        .unwrap_or(0);

    let mut synced = 0usize;

    while validators[idx].ledger.height < max_peer_height {
        let h = validators[idx]
            .ledger
            .height
            .checked_add(1)
            .ok_or(BftError::ChainLinkMismatch {
                expected_height: u64::MAX,
                got_height: max_peer_height,
            })?;

        // Step 1: Every online peer holding height `h` sends an OTP+CW authenticated SyncCert frame.
        // M-18: Ignore per-peer OtpDeckExhausted errors so 1 exhausted peer cannot abort quorum sync.
        let mut outbound_frames: Vec<WireFrame> = Vec::new();
        for peer in validators.iter_mut() {
            if peer.id == target_id || !peer.online {
                continue;
            }
            match peer.send_sync_cert_frame(target_id, h) {
                Ok(Some(frame)) => outbound_frames.push(frame),
                Ok(None) | Err(BftError::OtpDeckExhausted { .. }) => {}
                Err(e) => return Err(e),
            }
        }

        // Step 2: Target decrypts & verifies every SyncCert frame over its pairwise inbound decks
        // and tallies distinct equal-weight peer attestations.
        type CertKey = (u64, [u8; 16], [u8; 16], u32);
        let mut tally: BTreeMap<CertKey, BTreeSet<u32>> = BTreeMap::new();

        for frame in &outbound_frames {
            let vote = match validators[idx].recv_vote_frame(frame.from, frame) {
                Ok(v) => v,
                Err(_) => continue, // Ignore tampered/invalid frames from Byzantine peers.
            };
            if vote.kind != MsgKind::SyncCert
                || vote.voter_id != frame.from
                || vote.height != h
                || !ct_eq_16(&vote.prev_tag, &validators[idx].ledger.tip_tag)
            {
                continue;
            }
            let key: CertKey = (vote.view, vote.block_tag, vote.prev_tag, vote.tx_count);
            tally.entry(key).or_default().insert(vote.voter_id);
        }

        // Step 3: Require >= 2f + 1 matching authenticated peer certificates.
        let best = tally
            .into_iter()
            .max_by_key(|(_, voters)| voters.len());

        let Some(((cert_view, cert_tag, cert_prev, cert_tx_count), attesting_peers)) = best else {
            return Err(BftError::QuorumNotReached {
                phase: "SyncCert",
                height: h,
                view: 0,
                max_votes: 0,
                quorum,
            });
        };

        if attesting_peers.len() < quorum {
            return Err(BftError::QuorumNotReached {
                phase: "SyncCert",
                height: h,
                view: cert_view,
                max_votes: attesting_peers.len(),
                quorum,
            });
        }

        // Step 4: Require at least `f + 1` matching candidate block bodies (identical height, view,
        // leader, tags, AND full tx payload) from attesting peers BEFORE consuming target's
        // single-use Carter-Wegman seal key, so a single Byzantine peer cannot burn it on a fake body!
        let required_body_matches = config.max_faults() + 1;
        let mut body_tallies: Vec<(TxBatchBlock, usize)> = Vec::new();
        for &peer_id in &attesting_peers {
            let Some(b) = validators[peer_id as usize].committed_blocks.get(&h) else {
                continue;
            };
            if b.height == h
                && b.view == cert_view
                && b.txs.len() as u32 == cert_tx_count
                && ct_eq_16(&b.block_tag, &cert_tag)
                && ct_eq_16(&b.prev_tag, &cert_prev)
            {
                if let Some((_, count)) = body_tallies.iter_mut().find(|(cand, _)| cand == b) {
                    *count += 1;
                } else {
                    body_tallies.push((b.clone(), 1));
                }
            }
        }

        let candidate_block = body_tallies
            .into_iter()
            .find(|(_, count)| *count >= required_body_matches)
            .map(|(block, _)| block);

        let Some(block) = candidate_block else {
            return Err(BftError::SyncBlockUnavailable { height: h });
        };

        // M-14 / H-23: Verify the local seal key if still present; if already burned during an
        // equivocating PrePrepare at (h, cert_view), accept the quorum-certified block backed by
        // >= 2f + 1 pairwise-authenticated SyncCerts and >= f + 1 matching block bodies.
        let already_verified = validators[idx].verified_seals.iter().any(|&(sh, sv, ref tag)| {
            sh == h && sv == cert_view && ct_eq_16(tag, &block.block_tag)
        });
        if !already_verified && validators[idx].seal_deck.contains(h, cert_view) {
            if !validators[idx]
                .seal_deck
                .verify_and_consume_block_seal(h, cert_view, &block)?
            {
                return Err(BftError::InvalidBlockSeal {
                    height: h,
                    view: cert_view,
                });
            }
        }

        // Step 5: Atomically apply the verified block and store the quorum certificate.
        validators[idx].ledger.apply_committed_block(&block)?;
        // H-20 / H-25: Clear prior-height lock/view/round state (including locked_prepare_qc)
        // ONLY after advancing ledger height.
        validators[idx].current_view = 0;
        validators[idx].locked_view = None;
        validators[idx].locked_block_tag = None;
        validators[idx].locked_content_digest = None;
        validators[idx].locked_prepare_qc = None;
        validators[idx].round.highest_vc_sent_view = None;
        validators[idx].round.clear();
        validators[idx].verified_seals.retain(|&(sh, _, _)| sh > h);
        // H-21: Synchronize quorum-attested account_pubkeys (>= f + 1 attesting peers agree)
        // so rejoined validators never diverge from online peers on account ownership.
        let mut pk_tallies: BTreeMap<(u32, Vec<u8>), usize> = BTreeMap::new();
        for &peer_id in &attesting_peers {
            for (&acct_id, pk) in &validators[peer_id as usize].ledger.account_pubkeys {
                *pk_tallies.entry((acct_id, pk.clone())).or_insert(0) += 1;
            }
        }
        for ((acct_id, pk), cnt) in pk_tallies {
            if cnt >= required_body_matches {
                validators[idx].ledger.register_account_pubkey(acct_id, pk);
            }
        }
        let cert = BlockCertificate {
            height: block.height,
            view: block.view,
            leader_id: block.leader_id,
            block_tag: block.block_tag,
            prev_tag: block.prev_tag,
            tx_count: block.txs.len() as u32,
            commit_voters: attesting_peers.into_iter().collect(),
            qc: None,
        };
        validators[idx].committed_blocks.insert(h, block);
        validators[idx].certificates.insert(h, cert);
        synced += 1;
    }

    Ok(synced)
}

/// Catch up a validator (`target_id`) using transferable non-repudiable `VotePhase::Commit`
/// [`QuorumCertificate`]s from ANY single online honest peer (`R15-HIGH-07`), with automatic
/// fallback to the `>= 2f + 1` pairwise OTP+CW `SyncCert` quorum path when a peer's historical
/// Commit QC predates a consensus key rotation.
///
/// Crucially, this eliminates asymmetric-finalization liveness deadlocks where a Byzantine
/// validator delivers Commit votes to only 1 honest validator and goes silent: the other `2f`
/// honest validators verify the single honest peer's transferable Commit QC and catch up
/// immediately without needing `2f + 1` peers to already be at height `h`.
pub fn sync_validator_from_quorum_with_verifier(
    target_id: u32,
    validators: &mut [BftValidator],
    verifier: &dyn crate::safety_finality::ConsensusAuthVerifier,
) -> Result<usize, BftError> {
    let idx = target_id as usize;
    if idx >= validators.len() {
        return Err(BftError::UnknownValidator(target_id));
    }

    let config = validators[idx].config;
    let required_body_matches = config.max_faults() + 1;

    // H-20: Bring validator online WITHOUT wiping BFT lock state!
    validators[idx].online = true;

    let mut synced = 0usize;

    // Phase A (R15-HIGH-07): Catch up as many consecutive heights as possible from ANY single
    // online peer carrying a cryptographically verified transferable `VotePhase::Commit` QC.
    loop {
        let h = validators[idx].next_height();
        let candidates: Vec<(u32, TxBatchBlock, QuorumCertificate)> = validators
            .iter()
            .filter(|p| p.id != target_id && p.online)
            .filter_map(|p| {
                let blk = p.committed_blocks.get(&h)?;
                let cert = p.certificates.get(&h)?;
                let qc = cert.qc.as_ref()?;
                if qc.phase == VotePhase::Commit {
                    Some((p.id, blk.clone(), qc.clone()))
                } else {
                    None
                }
            })
            .collect();

        let mut advanced = false;
        for (_peer_id, blk, qc) in candidates {
            if validators[idx]
                .catch_up_block_with_commit_qc(blk, qc, verifier)
                .is_ok()
            {
                advanced = true;
                break;
            }
        }

        if !advanced {
            break;
        }

        // R16-HIGH-06: Never copy unauthenticated `account_pubkeys` from a single untrusted peer
        // (`< f + 1`) during asymmetric Commit QC catch-up. Require `>= f + 1` online peer
        // agreement so a single Byzantine peer cannot permanently poison immutable pubkey bindings.
        let mut pk_tallies: BTreeMap<(u32, Vec<u8>), usize> = BTreeMap::new();
        for peer in validators.iter().filter(|p| p.id != target_id && p.online) {
            for (&acct_id, pk) in &peer.ledger.account_pubkeys {
                *pk_tallies.entry((acct_id, pk.clone())).or_insert(0) += 1;
            }
        }
        for ((acct_id, pk), cnt) in pk_tallies {
            if cnt >= required_body_matches {
                validators[idx].ledger.register_account_pubkey(acct_id, pk);
            }
        }

        synced += 1;
    }

    // Phase B: Fall back to pairwise `>= 2f + 1` `SyncCert` quorum sync for any remaining heights
    // (for example after long offline periods spanning a consensus WOTS+ key rotation).
    let fallback_synced = sync_validator_from_quorum(target_id, validators)?;
    Ok(synced.saturating_add(fallback_synced))
}

// ============================================================================
// 6. BFT Cluster Orchestrator (In-Process Multi-Validator Network)
// ============================================================================

/// Multi-validator Vernam BFT cluster executing full 2-phase consensus (`PrePrepare -> Prepare -> Commit`),
/// automatic leader rotation / view changes, and offline validator catch-up.
pub struct BftCluster {
    pub config: BftConfig,
    pub validators: Vec<BftValidator>,
    /// Tracks every `(height, view)` seal slot ever provisioned across the cluster so
    /// `ensure_epoch_keys_provisioned` never re-provisions a slot already consumed by online
    /// validators and desynchronizes offline catch-up validators (M-15).
    provisioned_seals: BTreeSet<(u64, u64)>,
    /// Non-repudiable WOTS+ consensus keys & registry backing transferable Prepare QCs
    /// during ViewChange lock adoption (H-11).
    consensus_keys: Vec<crate::safety_finality::HashOtsValidatorKey>,
    consensus_auth: crate::safety_finality::ValidatorAuthRegistry,
}

impl BftCluster {
    /// Provision an `N = 3f + 1` BFT cluster with full pairwise OTP+CW peer link decks
    /// and dedicated single-use Carter-Wegman block sealing decks.
    pub fn new(
        config: BftConfig,
        initial_balances: BTreeMap<u32, u64>,
        slots_per_link: usize,
        max_heights: u64,
        max_views: u64,
    ) -> Self {
        let n = config.num_validators;
        let mut seal_decks = BlockSealDeck::create_committee_decks(n, max_heights, max_views);
        let mut provisioned_seals = BTreeSet::new();
        for h in 1..=max_heights {
            for v in 0..max_views {
                provisioned_seals.insert((h, v));
            }
        }

        // H-23: Generate fresh OS-CSPRNG seeds per validator (never public deterministic seeds)
        // and volatile-zeroize each seed immediately after key derivation.
        let mut consensus_keys = Vec::with_capacity(n);
        let mut consensus_auth = crate::safety_finality::ValidatorAuthRegistry::new();
        for i in 0..n {
            let mut seed = [0u8; 32];
            fill_os_random(&mut seed);
            let k = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                i as u64,
                seed,
                BFT_CONSENSUS_WOTS_HEIGHT,
            );
            zeroize_slice(&mut seed);
            consensus_auth.register_public_key(k.public_key());
            consensus_keys.push(k);
        }

        let mut outbound_all: Vec<BTreeMap<u32, OtpLinkDeck>> =
            (0..n).map(|_| BTreeMap::new()).collect();
        let mut inbound_all: Vec<BTreeMap<u32, OtpLinkDeck>> =
            (0..n).map(|_| BTreeMap::new()).collect();

        for i in 0..n {
            for j in 0..n {
                if i == j {
                    continue;
                }
                let (out_ij, in_ji) = OtpLinkDeck::create_pair(slots_per_link);
                outbound_all[i].insert(j as u32, out_ij);
                inbound_all[j].insert(i as u32, in_ji);
            }
        }

        let mut validators = Vec::with_capacity(n);
        for i in (0..n).rev() {
            let seal_deck = seal_decks.pop().unwrap();
            let outbound_links = outbound_all.pop().unwrap();
            let inbound_links = inbound_all.pop().unwrap();
            validators.push(BftValidator {
                id: i as u32,
                config,
                online: true,
                current_view: 0,
                locked_view: None,
                locked_block_tag: None,
                locked_content_digest: None,
                locked_prepare_qc: None,
                ledger: LedgerState::new(initial_balances.clone()),
                committed_blocks: BTreeMap::new(),
                certificates: BTreeMap::new(),
                detected_equivocations: Vec::new(),
                verified_seals: BTreeSet::new(),
                outbound_links,
                inbound_links,
                seal_deck,
                round: RoundState::default(),
            });
        }
        validators.reverse();

        Self {
            config,
            validators,
            provisioned_seals,
            consensus_keys,
            consensus_auth,
        }
    }

    /// Reference to the cluster's consensus auth registry for verifying transferable Prepare QCs (H-11).
    pub fn consensus_auth(&self) -> &crate::safety_finality::ValidatorAuthRegistry {
        &self.consensus_auth
    }

    /// Mint a transferable `VotePhase::Prepare` `(BlockHeader, QuorumCertificate)` signed by
    /// `voters` (`>= quorum`) for `block` so any lone locked honest validator can transfer its
    /// lock across ViewChange without liveness deadlock (H-11).
    pub fn build_transferable_prepare_qc(
        &self,
        block: &TxBatchBlock,
        voters: &[u32],
    ) -> Option<(crate::safety_finality::BlockHeader, QuorumCertificate)> {
        if voters.len() < self.config.quorum() {
            return None;
        }
        let mut prev_header_hash = [0u8; 32];
        prev_header_hash[..16].copy_from_slice(&block.prev_tag);
        let hdr = crate::safety_finality::BlockHeader {
            shard_id: 0,
            height: block.height,
            epoch: 0,
            view: block.view,
            proposer_id: block.leader_id as u64,
            prev_header_hash,
            tx_root: block.content_digest(),
            state_root: [0u8; 32],
            validator_set_root: [0u8; 32],
            nullifier_root: [0u8; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: block.height,
        };
        let msg = hdr.vote_sign_bytes(VotePhase::Prepare);
        let mut sigs = Vec::with_capacity(voters.len());
        for &vid in voters {
            if let Some(k) = self.consensus_keys.get(vid as usize) {
                if let Ok(sig) = k.try_sign_message(&msg) {
                    sigs.push(sig);
                }
            }
        }
        if sigs.len() < self.config.quorum() {
            return None;
        }
        let qc = QuorumCertificate {
            height: hdr.height,
            view: hdr.view,
            header_hash: hdr.header_hash(),
            phase: VotePhase::Prepare,
            signatures: sigs,
        };
        Some((hdr, qc))
    }

    /// Return the IDs of all currently online validators.
    pub fn online_ids(&self) -> Vec<u32> {
        self.validators
            .iter()
            .filter(|v| v.online)
            .map(|v| v.id)
            .collect()
    }

    /// Set a validator online or offline.
    pub fn set_online(&mut self, validator_id: u32, online: bool) -> Result<(), BftError> {
        let v = self
            .validators
            .get_mut(validator_id as usize)
            .ok_or(BftError::UnknownValidator(validator_id))?;
        v.online = online;
        Ok(())
    }

    /// Epoch-renewable key schedule: ensure every validator in the committee has a fresh,
    /// strictly single-use Carter-Wegman block sealing key for `(height, view..view+4)` and
    /// at least `16` unused single-use pairwise OTP+CW link slots per peer pair.
    ///
    /// This permanently eliminates the finite pre-shared deck ceiling (previously halting the
    /// chain at block 512) while preserving strict single-use discipline on every key and slot.
    pub fn ensure_epoch_keys_provisioned(&mut self, height: u64, min_view: u64) {
        let n = self.validators.len();
        let view_end = min_view.saturating_add(4);
        for v in min_view..view_end {
            // M-15: Never re-provision a `(height, view)` slot that was already provisioned and
            // consumed by online validators, or offline validators will hold a stale key!
            if self.provisioned_seals.insert((height, v)) {
                let master = CwKey::generate();
                for val in &mut self.validators {
                    if !val.seal_deck.contains(height, v) {
                        val.seal_deck.insert(height, v, master.duplicate_for_preshare());
                    }
                }
            }
        }

        // Replenish any directed pairwise OTP+CW link deck whose remaining slots dip below 16.
        for i in 0..n {
            for j in 0..n {
                if i == j {
                    continue;
                }
                let rem = self.validators[i].outbound_slots_remaining(j as u32);
                if rem < 16 {
                    // Use split_at_mut to safely borrow two distinct validators simultaneously.
                    if i < j {
                        let (left, right) = self.validators.split_at_mut(j);
                        let out_deck = left[i]
                            .outbound_links
                            .get_mut(&(j as u32))
                            .expect("pairwise outbound deck exists");
                        let in_deck = right[0]
                            .inbound_links
                            .get_mut(&(i as u32))
                            .expect("pairwise inbound deck exists");
                        OtpLinkDeck::ensure_min_slots(out_deck, in_deck, 16, 64);
                    } else {
                        let (left, right) = self.validators.split_at_mut(i);
                        let out_deck = right[0]
                            .outbound_links
                            .get_mut(&(j as u32))
                            .expect("pairwise outbound deck exists");
                        let in_deck = left[j]
                            .inbound_links
                            .get_mut(&(i as u32))
                            .expect("pairwise inbound deck exists");
                        OtpLinkDeck::ensure_min_slots(out_deck, in_deck, 16, 64);
                    }
                }
            }
        }

        // M-05 & R12 M-02: Seamlessly rotate transferable Prepare QC WOTS+ consensus keys whenever
        // NO validator holds an active `locked_prepare_qc` at or above `height`, so mid-height
        // locks stay valid while a single offline validator holding a stale lock from an already
        // finalized height (`hdr.height < height`) never halts key rotation!
        let safe_to_rotate_consensus_keys = self.validators.iter().all(|v| {
            v.locked_prepare_qc
                .as_ref()
                .is_none_or(|(hdr, _)| hdr.height < height)
        });
        if safe_to_rotate_consensus_keys {
            for (i, key) in self.consensus_keys.iter_mut().enumerate() {
                if key.remaining_signatures() < MIN_CONSENSUS_OTS_REMAINING {
                    let mut seed = [0u8; 32];
                    fill_os_random(&mut seed);
                    let fresh = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                        i as u64,
                        seed,
                        BFT_CONSENSUS_WOTS_HEIGHT,
                    );
                    zeroize_slice(&mut seed);
                    self.consensus_auth.register_public_key(fresh.public_key());
                    *key = fresh;
                }
            }
        }
    }

    /// Execute an authenticated `ViewChange` across all online validators, rotating to
    /// `target_view` once `>= 2f + 1` equal `ViewChange` wire frames are verified.
    pub fn execute_view_change(&mut self, target_view: u64) -> Result<(), BftError> {
        let online = self.online_ids();
        if online.is_empty() || online.len() < self.config.quorum() {
            let height = online
                .first()
                .map(|&id| self.validators[id as usize].next_height())
                .unwrap_or(0);
            return Err(BftError::QuorumNotReached {
                phase: "ViewChange",
                height,
                view: target_view,
                max_votes: online.len(),
                quorum: self.config.quorum(),
            });
        }

        let height = self.validators[online[0] as usize].next_height();
        self.ensure_epoch_keys_provisioned(height, target_view);

        let mut vc_frames = Vec::new();
        for &id in &online {
            let frames = self.validators[id as usize].start_view_change(target_view, &online)?;
            vc_frames.extend(frames);
        }
        for frame in &vc_frames {
            let Some(v) = self.validators.get_mut(frame.to as usize) else {
                return Err(BftError::UnknownValidator(frame.to));
            };
            match v.on_view_change_frame(frame) {
                Ok(()) | Err(BftError::InvalidMac | BftError::InvalidEncoding(_)) => {}
                Err(e) => return Err(e),
            }
        }
        // H-11: Propagate any transferable Prepare QC held by a locked validator to all online
        // peers so even a single locked honest validator (`cnt = 1`) safely transfers its lock
        // to unlocked leaders without liveness deadlock!
        let cert_locks: Vec<(crate::safety_finality::BlockHeader, QuorumCertificate)> = online
            .iter()
            .filter_map(|&id| self.validators[id as usize].locked_prepare_qc.clone())
            .collect();
        for (hdr, qc) in &cert_locks {
            let mut derived_tag = [0u8; 16];
            derived_tag.copy_from_slice(&hdr.header_hash()[..16]);
            for &id in &online {
                let _ = self.validators[id as usize].on_certified_view_change_lock(
                    target_view,
                    derived_tag,
                    Some(hdr.tx_root),
                    hdr,
                    qc,
                    &self.consensus_auth,
                );
            }
        }
        for &id in &online {
            self.validators[id as usize].try_complete_view_change(target_view)?;
        }
        Ok(())
    }

    /// Run a complete 2-phase BFT round (`PrePrepare -> Prepare -> Commit`) for an empty heartbeat
    /// batch across all online validators.
    ///
    /// **HIGH-14 Security Gate:** Non-empty `BinaryTx` batches MUST carry per-transaction
    /// cryptographic sender authentication via [`Self::propose_and_finalize_authenticated_batch`].
    /// Calling `propose_and_finalize_batch` with `!txs.is_empty()` fails closed with
    /// `BftError::InvalidTransaction`.
    pub fn propose_and_finalize_batch(
        &mut self,
        txs: Vec<BinaryTx>,
    ) -> Result<BlockCertificate, BftError> {
        if !txs.is_empty() {
            return Err(BftError::InvalidTransaction {
                index: 0,
                reason: "HIGH-14: unauthenticated propose_and_finalize_batch rejected for non-empty batches; use propose_and_finalize_authenticated_batch",
            });
        }
        let online = self.online_ids();
        if online.len() < self.config.quorum() {
            return Err(BftError::QuorumNotReached {
                phase: "PrePrepare",
                height: 0,
                view: 0,
                max_votes: online.len(),
                quorum: self.config.quorum(),
            });
        }

        let height = self.validators[online[0] as usize].next_height();
        let initial_view = self.validators[online[0] as usize].current_view;
        self.ensure_epoch_keys_provisioned(height, initial_view);

        // Automatically rotate past any offline leaders via authenticated ViewChange.
        let leader_id = loop {
            let view = self.validators[online[0] as usize].current_view;
            self.ensure_epoch_keys_provisioned(height, view);
            let candidate = self.config.leader_for(height, view);
            if self.validators[candidate as usize].online {
                break candidate;
            }
            let next_view = view
                .checked_add(1)
                .ok_or(BftError::InvalidEncoding("view number overflow"))?;
            self.execute_view_change(next_view)?;
        };

        // Phase 0: Leader PrePrepare + Leader Prepare
        let (block, pre_prepare_frames, mut prepare_frames) =
            self.validators[leader_id as usize].leader_propose(txs, &online)?;

        // Followers process PrePrepare and emit pairwise Prepare frames
        for frame in &pre_prepare_frames {
            let Some(v) = self.validators.get_mut(frame.to as usize) else {
                return Err(BftError::UnknownValidator(frame.to));
            };
            let follower_prepares = v.on_pre_prepare(frame, block.clone(), &online)?;
            prepare_frames.extend(follower_prepares);
        }

        // Phase 1: Deliver all Prepare frames over pairwise OTP+CW links (ignore individual
        // Byzantine InvalidMac/InvalidEncoding frames; fail only if quorum < 2f + 1).
        for frame in &prepare_frames {
            let Some(v) = self.validators.get_mut(frame.to as usize) else {
                return Err(BftError::UnknownValidator(frame.to));
            };
            match v.on_prepare_frame(frame) {
                Ok(()) | Err(BftError::InvalidMac | BftError::InvalidEncoding(_)) => {}
                Err(e) => return Err(e),
            }
        }

        // Phase 1b (R15-HIGH-06): Sign and exchange non-repudiable WOTS+ Prepare QC votes BEFORE
        // entering Commit so every validator atomically verifies and stores `locked_prepare_qc`
        // inside `try_enter_commit`.
        let mut prepare_qc_votes = Vec::with_capacity(online.len());
        for &id in &online {
            let sig = BftValidator::sign_prepare_qc_vote(&block, &self.consensus_keys[id as usize])
                .map_err(|_| BftError::InvalidMac)?;
            prepare_qc_votes.push(sig);
        }
        for &id in &online {
            for sig in &prepare_qc_votes {
                match self.validators[id as usize].on_prepare_qc_signature(
                    &block,
                    sig.clone(),
                    &self.consensus_auth,
                ) {
                    Ok(()) | Err(BftError::InvalidMac | BftError::InvalidEncoding(_)) => {}
                    Err(e) => return Err(e),
                }
            }
        }

        // Validators reaching >= 2f + 1 Prepares AND >= 2f + 1 verified Prepare QC votes lock
        // atomically with `locked_prepare_qc = Some(...)` and emit pairwise Commit frames.
        let mut commit_frames = Vec::new();
        for &id in &online {
            let frames = self.validators[id as usize].try_enter_commit(&online)?;
            commit_frames.extend(frames);
        }

        // Phase 2: Deliver all Commit frames over pairwise OTP+CW links (tolerate Byzantine frames).
        for frame in &commit_frames {
            let Some(v) = self.validators.get_mut(frame.to as usize) else {
                return Err(BftError::UnknownValidator(frame.to));
            };
            match v.on_commit_frame(frame) {
                Ok(()) | Err(BftError::InvalidMac | BftError::InvalidEncoding(_)) => {}
                Err(e) => return Err(e),
            }
        }

        // Phase 2b (R15-HIGH-07): Sign and exchange non-repudiable WOTS+ Commit QC votes so
        // `try_finalize_commit` ALWAYS emits a transferable `cert.qc = Some(commit_qc)`.
        let mut commit_qc_votes = Vec::with_capacity(online.len());
        for &id in &online {
            let sig = BftValidator::sign_commit_qc_vote(&block, &self.consensus_keys[id as usize])
                .map_err(|_| BftError::InvalidMac)?;
            commit_qc_votes.push(sig);
        }
        for &id in &online {
            for sig in &commit_qc_votes {
                match self.validators[id as usize].on_commit_qc_signature(
                    &block,
                    sig.clone(),
                    &self.consensus_auth,
                ) {
                    Ok(()) | Err(BftError::InvalidMac | BftError::InvalidEncoding(_)) => {}
                    Err(e) => return Err(e),
                }
            }
        }

        // Finalize commit on every online validator
        let mut last_cert = None;
        for &id in &online {
            let cert = self.validators[id as usize].try_finalize_commit()?;
            last_cert = Some(cert);
        }

        Ok(last_cert.expect("quorum >= 3 implies at least one online validator"))
    }

    /// Register an `account_id -> pk` cryptographic ownership binding across all validators (H-15).
    pub fn register_account_pubkey(&mut self, account_id: u32, pk: Vec<u8>) {
        for v in &mut self.validators {
            v.ledger.register_account_pubkey(account_id, pk.clone());
        }
    }

    /// Authenticate EVERY transaction in `txs` against a pluggable sender verifier
    /// (`TxAuthVerifier` - offline hash-OTS, split-verifier IT USS, or Hybrid-Dual), enforce
    /// `tx.sender_id -> pk` ownership binding AND per-follower verification inside
    /// `on_pre_prepare_authenticated`, and enforce nullifier anti-replay (H-15).
    pub fn propose_and_finalize_authenticated_batch(
        &mut self,
        txs: Vec<BinaryTx>,
        auth_proofs: &[(&[u8], &[u8])],
        verifier: &dyn TxAuthVerifier,
        spent_nullifiers: &mut BTreeSet<Digest32>,
    ) -> Result<BlockCertificate, BftError> {
        let online = self.online_ids();
        if online.len() < self.config.quorum() {
            return Err(BftError::QuorumNotReached {
                phase: "PrePrepare",
                height: self.validators.first().map_or(1, BftValidator::next_height),
                view: self.validators.first().map_or(0, |v| v.current_view),
                max_votes: online.len(),
                quorum: self.config.quorum(),
            });
        }
        let height = self.validators[online[0] as usize].next_height();
        let initial_view = self.validators[online[0] as usize].current_view;
        self.ensure_epoch_keys_provisioned(height, initial_view);

        // H-11: Automatically rotate past offline leaders via authenticated ViewChange (exact
        // parity with `propose_and_finalize_batch`)!
        let leader = loop {
            let view = self.validators[online[0] as usize].current_view;
            self.ensure_epoch_keys_provisioned(height, view);
            let candidate = self.config.leader_for(height, view);
            if self.validators[candidate as usize].online {
                break candidate;
            }
            let next_view = view
                .checked_add(1)
                .ok_or(BftError::InvalidEncoding("view number overflow"))?;
            self.execute_view_change(next_view)?;
        };

        // Leader verifies every tx signature & sender_id -> pk binding BEFORE proposing!
        let staged_nullifiers = self.validators[leader as usize].verify_batch_tx_auth(
            &txs,
            auth_proofs,
            verifier,
            spent_nullifiers,
        )?;

        // Phase 0: Leader seals and broadcasts PrePrepare + Prepare.
        let (block, pp_frames, mut prepare_frames) =
            self.validators[leader as usize].leader_propose(txs.clone(), &online)?;

        // Followers independently verify PrePrepare + block seal + EVERY tx signature inside
        // `on_pre_prepare_authenticated` (H-15)!
        for frame in &pp_frames {
            let follower_prepares = self.validators[frame.to as usize]
                .on_pre_prepare_authenticated(
                    frame,
                    block.clone(),
                    auth_proofs,
                    verifier,
                    spent_nullifiers,
                    &online,
                )?;
            prepare_frames.extend(follower_prepares);
        }

        // Phase 1: Deliver all pairwise Prepare frames across all online validators (H-11: tolerate
        // individual Byzantine InvalidMac/InvalidEncoding frames; fail only if quorum < 2f + 1!).
        for frame in &prepare_frames {
            match self.validators[frame.to as usize].on_prepare_frame(frame) {
                Ok(()) | Err(BftError::InvalidMac | BftError::InvalidEncoding(_)) => {}
                Err(e) => return Err(e),
            }
        }

        // Phase 1b (R15-HIGH-06): Sign and deliver transferable WOTS+ Prepare QC votes BEFORE
        // entering Commit so every validator atomically locks with a transferable Prepare QC.
        let mut prepare_qc_votes = Vec::with_capacity(online.len());
        for &id in &online {
            let sig = BftValidator::sign_prepare_qc_vote(&block, &self.consensus_keys[id as usize])
                .map_err(|_| BftError::InvalidMac)?;
            prepare_qc_votes.push(sig);
        }
        for &id in &online {
            for sig in &prepare_qc_votes {
                match self.validators[id as usize].on_prepare_qc_signature(
                    &block,
                    sig.clone(),
                    &self.consensus_auth,
                ) {
                    Ok(()) | Err(BftError::InvalidMac | BftError::InvalidEncoding(_)) => {}
                    Err(e) => return Err(e),
                }
            }
        }

        // Phase 2: Each online validator confirms >= 2f+1 Prepares AND >= 2f+1 verified Prepare QC
        // votes, locks atomically with `locked_prepare_qc`, and broadcasts Commit frames.
        let mut commit_frames = Vec::new();
        for &id in &online {
            let cf = self.validators[id as usize].try_enter_commit(&online)?;
            commit_frames.extend(cf);
        }

        // Deliver all pairwise Commit frames (H-11: tolerate individual Byzantine frames!).
        for frame in &commit_frames {
            match self.validators[frame.to as usize].on_commit_frame(frame) {
                Ok(()) | Err(BftError::InvalidMac | BftError::InvalidEncoding(_)) => {}
                Err(e) => return Err(e),
            }
        }

        // Phase 2b (R15-HIGH-07): Sign and deliver transferable WOTS+ Commit QC votes so
        // `try_finalize_commit` ALWAYS emits `cert.qc = Some(commit_qc)`.
        let mut commit_qc_votes = Vec::with_capacity(online.len());
        for &id in &online {
            let sig = BftValidator::sign_commit_qc_vote(&block, &self.consensus_keys[id as usize])
                .map_err(|_| BftError::InvalidMac)?;
            commit_qc_votes.push(sig);
        }
        for &id in &online {
            for sig in &commit_qc_votes {
                match self.validators[id as usize].on_commit_qc_signature(
                    &block,
                    sig.clone(),
                    &self.consensus_auth,
                ) {
                    Ok(()) | Err(BftError::InvalidMac | BftError::InvalidEncoding(_)) => {}
                    Err(e) => return Err(e),
                }
            }
        }

        // Phase 3: Each online validator confirms >= 2f+1 Commits AND >= 2f+1 Commit QC votes
        // and atomically commits the ledger with a transferable Commit QC!
        let mut last_cert = None;
        for &id in &online {
            let cert = self.validators[id as usize].try_finalize_commit()?;
            // Persist first-seen sender_id -> pk bindings across all online validators (H-15).
            for (tx, &(pk, _)) in txs.iter().zip(auth_proofs.iter()) {
                if self.validators[id as usize].ledger.account_pubkey(tx.sender_id).is_none() {
                    self.validators[id as usize]
                        .ledger
                        .register_account_pubkey(tx.sender_id, pk.to_vec());
                }
            }
            last_cert = Some(cert);
        }

        for n in staged_nullifiers {
            spent_nullifiers.insert(n);
        }
        Ok(last_cert.expect("quorum >= 3 implies at least one online validator"))
    }

    /// Guard a finalized [`BlockCertificate`] against a client-side [`FinalityGuard`]:
    /// rejects any block if the guard is already in Emergency Safety Freeze.
    pub fn check_finality_guard(&self, guard: &FinalityGuard) -> Result<(), FinalityError> {
        if guard.is_safety_frozen() {
            return Err(FinalityError::SafetyFrozen {
                reason: guard
                    .freeze_status()
                    .reason
                    .unwrap_or_else(|| "emergency safety freeze".to_string()),
            });
        }
        Ok(())
    }

    /// Catch up an offline or lagging validator using transferable Commit QCs (`R15-HIGH-07`)
    /// with automatic fallback to [`sync_validator_from_quorum`].
    pub fn sync_validator_from_quorum(&mut self, target_id: u32) -> Result<usize, BftError> {
        sync_validator_from_quorum_with_verifier(
            target_id,
            &mut self.validators,
            &self.consensus_auth,
        )
    }

    /// Simulate a Byzantine leader equivocation attack where the current leader sends conflicting
    /// sealed batches (`batch_a` to `group_a`, `batch_b` to `group_b`) at the same `(height, view)`.
    ///
    /// Executes the real follower `on_pre_prepare`, `Prepare`, and `Commit` state machine across
    /// all pairwise OTP+CW links. Returns `Err(BftError::QuorumNotReached)` whenever neither batch
    /// can reach `2f + 1` votes, leaving all honest validators' ledgers untouched.
    #[cfg(test)]
    pub fn simulate_byzantine_equivocation(
        &mut self,
        batch_a: Vec<BinaryTx>,
        group_a: &[u32],
        batch_b: Vec<BinaryTx>,
        group_b: &[u32],
    ) -> Result<BlockCertificate, BftError> {
        let online = self.online_ids();
        let height = self.validators[online[0] as usize].next_height();
        let view = self.validators[online[0] as usize].current_view;
        let leader_id = self.config.leader_for(height, view);
        let tip_tag = self.validators[leader_id as usize].ledger.tip_tag;

        // Byzantine leader violates single-use key discipline to seal two conflicting batches.
        let key_a = self.validators[leader_id as usize]
            .seal_deck
            .byzantine_duplicate_key(height, view)?;
        let key_b = self.validators[leader_id as usize]
            .seal_deck
            .take_key(height, view)?;

        let block_a = TxBatchBlock::seal_with_limit(
            height,
            view,
            leader_id,
            tip_tag,
            batch_a,
            key_a,
            self.config.max_batch_txs,
        )?;
        let block_b = TxBatchBlock::seal_with_limit(
            height,
            view,
            leader_id,
            tip_tag,
            batch_b,
            key_b,
            self.config.max_batch_txs,
        )?;

        let mut prepare_frames = Vec::new();

        // Byzantine leader records its own Prepare for A (if in group_a) or B (if in group_b)
        // and sends conflicting PrePrepares + Prepares to the two partitions.
        if group_a.contains(&leader_id) {
            self.validators[leader_id as usize].round.proposed_block = Some(block_a.clone());
            self.validators[leader_id as usize]
                .round
                .prepare_votes
                .entry(block_a.block_tag)
                .or_default()
                .insert(leader_id);
        }

        #[cfg(test)]
        struct EquivTestTxVerifier;
        #[cfg(test)]
        impl TxAuthVerifier for EquivTestTxVerifier {
            fn verify_tx_auth(
                &self,
                tx_bytes: &[u8],
                pk: &[u8],
                sig: &[u8],
            ) -> Result<Digest32, String> {
                let expected = crate::safety_finality::domain_digest_256(
                    b"VRNM_TEST_BFT_AUTH_V1",
                    &[pk, tx_bytes],
                );
                if sig.len() == 32 && crate::keccak::ct_eq_32(&expected, &sig.try_into().unwrap()) {
                    Ok(expected)
                } else {
                    Err("invalid test auth sig".to_string())
                }
            }
        }
        let sign_equiv_batch = |cluster: &mut BftCluster, txs: &[BinaryTx]| -> Vec<(Vec<u8>, Vec<u8>)> {
            let mut out = Vec::with_capacity(txs.len());
            for tx in txs {
                let pk = tx.sender_id.to_le_bytes().to_vec();
                cluster.register_account_pubkey(tx.sender_id, pk.clone());
                let raw = tx.to_bytes();
                let sig = crate::safety_finality::domain_digest_256(
                    b"VRNM_TEST_BFT_AUTH_V1",
                    &[&pk[..], &raw[..]],
                )
                .to_vec();
                out.push((pk, sig));
            }
            out
        };
        let owned_a = sign_equiv_batch(self, &block_a.txs);
        let owned_b = sign_equiv_batch(self, &block_b.txs);
        let proofs_a: Vec<(&[u8], &[u8])> = owned_a
            .iter()
            .map(|(p, s)| (p.as_slice(), s.as_slice()))
            .collect();
        let proofs_b: Vec<(&[u8], &[u8])> = owned_b
            .iter()
            .map(|(p, s)| (p.as_slice(), s.as_slice()))
            .collect();
        let empty_nulls = BTreeSet::new();

        for &target in group_a {
            if target == leader_id {
                continue;
            }
            let pp_vote = ConsensusVote {
                kind: MsgKind::PrePrepare,
                voter_id: leader_id,
                height,
                view,
                block_tag: block_a.block_tag,
                prev_tag: block_a.prev_tag,
                tx_count: block_a.txs.len() as u32,
                locked_view: None,
                locked_content_digest: None,
            };
            let pp_frame = self.validators[leader_id as usize].send_vote_frame(target, &pp_vote)?;
            let leader_prep = self.validators[leader_id as usize].send_vote_frame(
                target,
                &ConsensusVote {
                    kind: MsgKind::Prepare,
                    ..pp_vote
                },
            )?;
            prepare_frames.push(leader_prep);

            let follower_preps = self.validators[target as usize].on_pre_prepare_authenticated(
                &pp_frame,
                block_a.clone(),
                &proofs_a,
                &EquivTestTxVerifier,
                &empty_nulls,
                &online,
            )?;
            prepare_frames.extend(follower_preps);
        }

        for &target in group_b {
            if target == leader_id {
                continue;
            }
            let pp_vote = ConsensusVote {
                kind: MsgKind::PrePrepare,
                voter_id: leader_id,
                height,
                view,
                block_tag: block_b.block_tag,
                prev_tag: block_b.prev_tag,
                tx_count: block_b.txs.len() as u32,
                locked_view: None,
                locked_content_digest: None,
            };
            let pp_frame = self.validators[leader_id as usize].send_vote_frame(target, &pp_vote)?;
            let leader_prep = self.validators[leader_id as usize].send_vote_frame(
                target,
                &ConsensusVote {
                    kind: MsgKind::Prepare,
                    ..pp_vote
                },
            )?;
            prepare_frames.push(leader_prep);

            let follower_preps = self.validators[target as usize].on_pre_prepare_authenticated(
                &pp_frame,
                block_b.clone(),
                &proofs_b,
                &EquivTestTxVerifier,
                &empty_nulls,
                &online,
            )?;
            prepare_frames.extend(follower_preps);
        }

        // Deliver all Prepare frames across all online validators.
        for frame in &prepare_frames {
            let _ = self.validators[frame.to as usize].on_prepare_frame(frame);
        }

        // Deliver transferable WOTS+ Prepare QC votes matching each partition's PrePrepare
        // (with the Byzantine leader equivocating by signing both `block_a` and `block_b`).
        let mut prep_sigs_a = Vec::new();
        for &vid in group_a {
            if let Ok(sig) =
                BftValidator::sign_prepare_qc_vote(&block_a, &self.consensus_keys[vid as usize])
            {
                prep_sigs_a.push(sig);
            }
        }
        let mut prep_sigs_b = Vec::new();
        if let Ok(sig) =
            BftValidator::sign_prepare_qc_vote(&block_b, &self.consensus_keys[leader_id as usize])
        {
            prep_sigs_b.push(sig);
        }
        for &vid in group_b {
            if vid == leader_id {
                continue;
            }
            if let Ok(sig) =
                BftValidator::sign_prepare_qc_vote(&block_b, &self.consensus_keys[vid as usize])
            {
                prep_sigs_b.push(sig);
            }
        }
        for &id in group_a {
            for sig in &prep_sigs_a {
                let _ = self.validators[id as usize].on_prepare_qc_signature(
                    &block_a,
                    sig.clone(),
                    &self.consensus_auth,
                );
            }
        }
        for &id in group_b {
            for sig in &prep_sigs_b {
                let _ = self.validators[id as usize].on_prepare_qc_signature(
                    &block_b,
                    sig.clone(),
                    &self.consensus_auth,
                );
            }
        }

        // Attempt to enter Commit on every online validator.
        let mut commit_frames = Vec::new();
        let mut commit_qc_votes: Vec<(TxBatchBlock, crate::safety_finality::ValidatorVoteSig)> =
            Vec::new();
        let mut last_err = None;
        for &id in &online {
            match self.validators[id as usize].try_enter_commit(&online) {
                Ok(frames) => {
                    if let Some(blk) = self.validators[id as usize].round.proposed_block.clone() {
                        if let Ok(sig) = BftValidator::sign_commit_qc_vote(
                            &blk,
                            &self.consensus_keys[id as usize],
                        ) {
                            commit_qc_votes.push((blk, sig));
                        }
                    }
                    commit_frames.extend(frames);
                }
                Err(e) => last_err = Some(e),
            }
        }

        for frame in &commit_frames {
            let _ = self.validators[frame.to as usize].on_commit_frame(frame);
        }
        for (blk, sig) in &commit_qc_votes {
            for &id in &online {
                let _ = self.validators[id as usize].on_commit_qc_signature(
                    blk,
                    sig.clone(),
                    &self.consensus_auth,
                );
            }
        }

        let mut committed = None;
        for &id in &online {
            match self.validators[id as usize].try_finalize_commit() {
                Ok(cert) => committed = Some(cert),
                Err(e) => last_err = Some(e),
            }
        }

        match committed {
            Some(cert) => Ok(cert),
            None => {
                for &id in &online {
                    self.validators[id as usize].abort_round();
                }
                Err(last_err.unwrap_or(BftError::QuorumNotReached {
                    phase: "Prepare",
                    height,
                    view,
                    max_votes: 0,
                    quorum: self.config.quorum(),
                }))
            }
        }
    }
}

// ============================================================================
// 7. Proof-of-Personhood Web-of-Trust Validator Registry (1-Human = 1-Vote)
// ============================================================================

/// Carter-Wegman authenticated mutual in-person vouch between an existing verified human
/// (`sponsor_id`) and a candidate human (`candidate_id`). Zero biometrics, zero stake weight.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InPersonVouch {
    pub sponsor_id: u32,
    pub candidate_id: u32,
    pub meeting_epoch: u64,
    pub vouch_tag: [u8; 16],
}

impl InPersonVouch {
    fn encode_message(sponsor_id: u32, candidate_id: u32, meeting_epoch: u64) -> [u8; 16] {
        let mut msg = [0u8; 16];
        msg[0..4].copy_from_slice(&sponsor_id.to_le_bytes());
        msg[4..8].copy_from_slice(&candidate_id.to_le_bytes());
        msg[8..16].copy_from_slice(&meeting_epoch.to_le_bytes());
        msg
    }

    /// Create an authenticated in-person vouch by consuming a shared single-use [`CwKey`].
    pub fn create(
        sponsor_id: u32,
        candidate_id: u32,
        meeting_epoch: u64,
        key: CwKey,
    ) -> Self {
        let msg = Self::encode_message(sponsor_id, candidate_id, meeting_epoch);
        let vouch_tag = key.mac_consume(&msg);
        Self {
            sponsor_id,
            candidate_id,
            meeting_epoch,
            vouch_tag,
        }
    }
}

/// Outcome of submitting an [`InPersonVouch`] to [`WebOfTrustRegistry`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VouchStatus {
    /// Vouch recorded, but candidate still needs additional distinct verified-human vouches.
    Pending {
        current_vouches: usize,
        required: usize,
    },
    /// Candidate reached quorum and is now an admitted verified human (voting weight = 1).
    Admitted { total_vouches: usize },
}

/// Unweighted 1-human-1-vote Proof-of-Personhood Web-of-Trust validator registry.
///
/// A candidate joins ONLY after collecting at least `admission_quorum()` distinct Carter-Wegman
/// authenticated in-person mutual vouches from existing verified humans, where `admission_quorum()`
/// dynamically scales as `2f + 1` with current `verified_humans.len()` (H-11) and enforces
/// per-sponsor per-epoch rate limits to prevent Sybil escalation!
pub struct WebOfTrustRegistry {
    min_admission_quorum: usize,
    /// Authoritative current protocol epoch enforced on `submit_vouch` (H-24).
    current_epoch: u64,
    verified_humans: BTreeSet<u32>,
    pending_vouches: BTreeMap<u32, BTreeSet<u32>>,
    vouch_keys: BTreeMap<(u32, u32), CwKey>,
    /// Per-sponsor per-epoch vouch count cap preventing Sybil burst admission (H-11, H-24).
    max_vouches_per_sponsor_per_epoch: usize,
    sponsor_epoch_vouches: BTreeMap<(u32, u64), usize>,
}

impl WebOfTrustRegistry {
    /// Default per-sponsor vouch rate limit per epoch (H-11).
    pub const DEFAULT_MAX_VOUCHES_PER_SPONSOR_PER_EPOCH: usize = 4;

    /// Initialize the registry with a set of genesis verified humans and minimum admission quorum.
    pub fn new(genesis_humans: &[u32], admission_quorum: usize) -> Result<Self, BftError> {
        let verified_humans: BTreeSet<u32> = genesis_humans.iter().copied().collect();
        if admission_quorum == 0 || verified_humans.len() < admission_quorum {
            return Err(BftError::InvalidVouch(
                "admission quorum must be >= 1 and <= genesis human count",
            ));
        }
        Ok(Self {
            min_admission_quorum: admission_quorum,
            current_epoch: 1,
            verified_humans,
            pending_vouches: BTreeMap::new(),
            vouch_keys: BTreeMap::new(),
            max_vouches_per_sponsor_per_epoch: Self::DEFAULT_MAX_VOUCHES_PER_SPONSOR_PER_EPOCH,
            sponsor_epoch_vouches: BTreeMap::new(),
        })
    }

    /// Authoritative current epoch of the Web-of-Trust registry (H-24).
    #[inline]
    pub const fn current_epoch(&self) -> u64 {
        self.current_epoch
    }

    /// Advance the registry's authoritative epoch monotonically and prune expired per-epoch
    /// sponsor rate-limit counters so map memory stays bounded (H-24).
    pub fn advance_epoch(&mut self, next_epoch: u64) -> Result<(), BftError> {
        if next_epoch <= self.current_epoch {
            return Err(BftError::InvalidVouch(
                "next_epoch must be strictly greater than current_epoch",
            ));
        }
        self.current_epoch = next_epoch;
        self.sponsor_epoch_vouches
            .retain(|&(_, ep), _| ep >= next_epoch);
        Ok(())
    }

    /// Initialize a Web-of-Trust registry matching a [`BftConfig`] (`0..N`, quorum = `2f + 1`).
    pub fn for_bft_config(config: &BftConfig) -> Self {
        let genesis: Vec<u32> = (0..config.num_validators as u32).collect();
        Self::new(&genesis, config.quorum()).expect("valid BftConfig always satisfies quorum <= N")
    }

    /// Configure the per-sponsor per-epoch vouch rate limit (H-11).
    pub fn set_max_vouches_per_sponsor_per_epoch(&mut self, max_per_epoch: usize) -> Result<(), BftError> {
        if max_per_epoch == 0 {
            return Err(BftError::InvalidVouch(
                "max_vouches_per_sponsor_per_epoch must be >= 1",
            ));
        }
        self.max_vouches_per_sponsor_per_epoch = max_per_epoch;
        Ok(())
    }

    /// Required number of distinct verified-human vouches to admit a new validator, dynamically
    /// scaled as `2f + 1` with current `verified_humans.len()` whenever `len >= 4` (H-11).
    #[inline]
    pub fn admission_quorum(&self) -> usize {
        let n = self.verified_humans.len();
        if n >= 4 {
            self.min_admission_quorum
                .max(crate::safety_finality::bft_quorum_size(n))
        } else {
            self.min_admission_quorum
        }
    }

    /// True if `human_id` is a verified human in the registry.
    #[inline]
    pub fn is_verified(&self, human_id: u32) -> bool {
        self.verified_humans.contains(&human_id)
    }

    /// Total number of verified humans.
    #[inline]
    pub fn verified_count(&self) -> usize {
        self.verified_humans.len()
    }

    /// Flat, anti-plutocratic voting weight: `1` for every verified human, `0` for everyone else.
    #[inline]
    pub fn voting_weight(&self, human_id: u32) -> u64 {
        if self.is_verified(human_id) { 1 } else { 0 }
    }

    /// Number of verified-human vouches currently accumulated for `candidate_id`.
    pub fn vouch_count(&self, candidate_id: u32) -> usize {
        self.pending_vouches
            .get(&candidate_id)
            .map(BTreeSet::len)
            .unwrap_or(0)
    }

    /// Provision a single-use Carter-Wegman key for an in-person meeting between verified human
    /// `sponsor_id` and unverified `candidate_id`.
    pub fn provision_vouch_key(
        &mut self,
        sponsor_id: u32,
        candidate_id: u32,
    ) -> Result<CwKey, BftError> {
        if !self.is_verified(sponsor_id) {
            return Err(BftError::UnauthorizedSponsor(sponsor_id));
        }
        if sponsor_id == candidate_id {
            return Err(BftError::InvalidVouch("self-vouch forbidden"));
        }
        if self.is_verified(candidate_id) {
            return Err(BftError::InvalidVouch("candidate already verified"));
        }
        if self
            .pending_vouches
            .get(&candidate_id)
            .is_some_and(|s| s.contains(&sponsor_id))
        {
            return Err(BftError::InvalidVouch("sponsor already vouched for candidate"));
        }

        let reg_key = CwKey::generate();
        let peer_key = reg_key.duplicate_for_preshare();
        self.vouch_keys.insert((sponsor_id, candidate_id), reg_key);
        Ok(peer_key)
    }

    /// Verify and record an [`InPersonVouch`], admitting `candidate_id` automatically once
    /// `>= admission_quorum` distinct verified humans have vouched.
    pub fn submit_vouch(&mut self, vouch: InPersonVouch) -> Result<VouchStatus, BftError> {
        if !self.is_verified(vouch.sponsor_id) {
            return Err(BftError::UnauthorizedSponsor(vouch.sponsor_id));
        }
        if vouch.sponsor_id == vouch.candidate_id {
            return Err(BftError::InvalidVouch("self-vouch forbidden"));
        }
        if self.is_verified(vouch.candidate_id) {
            return Err(BftError::InvalidVouch("candidate already verified"));
        }

        // H-24: Reject vouches whose caller-supplied `meeting_epoch` mismatches the registry's
        // authoritative `self.current_epoch`, and index rate limits strictly by `self.current_epoch`
        // so sponsors can never enroll unlimited Sybils in 1 real epoch by bumping `meeting_epoch`!
        if vouch.meeting_epoch != self.current_epoch {
            return Err(BftError::InvalidVouch(
                "vouch meeting_epoch does not match registry current_epoch",
            ));
        }
        let active_epoch = self.current_epoch;

        // H-11 & H-24: Enforce per-sponsor per-epoch vouch rate limit BEFORE consuming key!
        let sponsor_epoch_count = self
            .sponsor_epoch_vouches
            .get(&(vouch.sponsor_id, active_epoch))
            .copied()
            .unwrap_or(0);
        if sponsor_epoch_count >= self.max_vouches_per_sponsor_per_epoch {
            return Err(BftError::InvalidVouch(
                "sponsor exceeded per-epoch vouch rate limit",
            ));
        }

        // M-15: Verify MAC with `verify_peek` BEFORE removing & burning the single-use vouch key,
        // preventing unauthenticated callers from destroying legitimate vouch keys!
        let msg = InPersonVouch::encode_message(
            vouch.sponsor_id,
            vouch.candidate_id,
            active_epoch,
        );
        let key_ref = self
            .vouch_keys
            .get(&(vouch.sponsor_id, vouch.candidate_id))
            .ok_or(BftError::InvalidVouch("missing or already spent vouch key"))?;
        if !key_ref.verify_peek(&msg, &vouch.vouch_tag) {
            return Err(BftError::InvalidMac);
        }
        // Only consume & zeroize the single-use key AFTER authentication succeeds.
        let burned = self
            .vouch_keys
            .remove(&(vouch.sponsor_id, vouch.candidate_id));
        drop(burned);

        let required = self.admission_quorum();
        let sponsors = self.pending_vouches.entry(vouch.candidate_id).or_default();
        if !sponsors.insert(vouch.sponsor_id) {
            return Err(BftError::InvalidVouch("duplicate sponsor vouch"));
        }
        *self
            .sponsor_epoch_vouches
            .entry((vouch.sponsor_id, active_epoch))
            .or_insert(0) += 1;
        let count = sponsors.len();

        if count >= required {
            self.pending_vouches.remove(&vouch.candidate_id);
            self.verified_humans.insert(vouch.candidate_id);
            Ok(VouchStatus::Admitted {
                total_vouches: count,
            })
        } else {
            Ok(VouchStatus::Pending {
                current_vouches: count,
                required,
            })
        }
    }

    /// Convenience helper performing an authenticated in-person mutual vouch in one step.
    pub fn vouch_in_person(
        &mut self,
        sponsor_id: u32,
        candidate_id: u32,
        meeting_epoch: u64,
    ) -> Result<VouchStatus, BftError> {
        let key = self.provision_vouch_key(sponsor_id, candidate_id)?;
        let vouch = InPersonVouch::create(sponsor_id, candidate_id, meeting_epoch, key);
        self.submit_vouch(vouch)
    }

    /// Explicitly check whether `candidate_id` qualifies as an admitted validator.
    /// Rejects unvouched Sybils with [`BftError::InsufficientVouches`].
    pub fn require_admitted(&self, candidate_id: u32) -> Result<(), BftError> {
        if self.is_verified(candidate_id) {
            return Ok(());
        }
        Err(BftError::InsufficientVouches {
            candidate_id,
            have: self.vouch_count(candidate_id),
            need: self.admission_quorum(),
        })
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn initial_test_balances() -> BTreeMap<u32, u64> {
        let mut balances = BTreeMap::new();
        for acct in 0..16u32 {
            balances.insert(acct, 1_000_000);
        }
        balances
    }

    struct DeterministicTestTxAuth;
    impl TxAuthVerifier for DeterministicTestTxAuth {
        fn verify_tx_auth(
            &self,
            tx_bytes: &[u8],
            pk: &[u8],
            sig: &[u8],
        ) -> Result<Digest32, String> {
            let expected = crate::safety_finality::domain_digest_256(
                b"VRNM_TEST_BFT_AUTH_V1",
                &[pk, tx_bytes],
            );
            if sig.len() == 32 && crate::keccak::ct_eq_32(&expected, &sig.try_into().unwrap()) {
                Ok(expected)
            } else {
                Err("invalid test tx auth".to_string())
            }
        }
    }

    fn sign_test_txs(cluster: &mut BftCluster, txs: &[BinaryTx]) -> Vec<(Vec<u8>, Vec<u8>)> {
        let mut out = Vec::with_capacity(txs.len());
        for tx in txs {
            let pk = tx.sender_id.to_le_bytes().to_vec();
            cluster.register_account_pubkey(tx.sender_id, pk.clone());
            let raw = tx.to_bytes();
            let sig = crate::safety_finality::domain_digest_256(
                b"VRNM_TEST_BFT_AUTH_V1",
                &[&pk[..], &raw[..]],
            )
            .to_vec();
            out.push((pk, sig));
        }
        out
    }

    fn propose_auth_test_batch(
        cluster: &mut BftCluster,
        txs: Vec<BinaryTx>,
    ) -> Result<BlockCertificate, BftError> {
        let owned = sign_test_txs(cluster, &txs);
        let refs: Vec<(&[u8], &[u8])> = owned
            .iter()
            .map(|(p, s)| (p.as_slice(), s.as_slice()))
            .collect();
        let mut spent = BTreeSet::new();
        cluster.propose_and_finalize_authenticated_batch(
            txs,
            &refs,
            &DeterministicTestTxAuth,
            &mut spent,
        )
    }

    fn on_pre_prepare_auth_test(
        cluster: &mut BftCluster,
        target: usize,
        frame: &WireFrame,
        block: TxBatchBlock,
        online: &[u32],
    ) -> Result<Vec<WireFrame>, BftError> {
        let owned = sign_test_txs(cluster, &block.txs);
        let refs: Vec<(&[u8], &[u8])> = owned
            .iter()
            .map(|(p, s)| (p.as_slice(), s.as_slice()))
            .collect();
        let spent = BTreeSet::new();
        cluster.validators[target].on_pre_prepare_authenticated(
            frame,
            block,
            &refs,
            &DeterministicTestTxAuth,
            &spent,
            online,
        )
    }

    #[test]
    fn test_binary_tx_roundtrip_and_cw_streaming_equivalence() {
        let tx = BinaryTx::new(7, 42, 123_456_789_012, 999, 55);
        let bytes = tx.to_bytes();
        assert_eq!(bytes.len(), BINARY_TX_SIZE);
        assert_eq!(BinaryTx::from_bytes(&bytes), tx);

        // Verify streaming CwHasher matches single-buffer cw_mac identically.
        let key1 = CwKey::generate();
        let key2 = key1.duplicate_for_preshare();
        let prev = [0xABu8; 16];
        let height = 17u64;
        let txs = vec![
            BinaryTx::new(1, 2, 100, 1, 1),
            BinaryTx::new(2, 3, 50, 2, 1),
            BinaryTx::new(3, 4, 25, 3, 1),
        ];

        let stream_tag = TxBatchBlock::compute_chain_tag(&prev, height, &txs, key1);

        let mut flat = Vec::new();
        flat.extend_from_slice(&prev);
        flat.extend_from_slice(&height.to_le_bytes());
        for t in &txs {
            flat.extend_from_slice(&t.to_bytes());
        }
        let flat_tag = key2.mac_consume(&flat);
        assert!(ct_eq_16(&stream_tag, &flat_tag));

        // Verify block binary roundtrip.
        let key3 = CwKey::generate();
        let key3_v = key3.duplicate_for_preshare();
        let block = TxBatchBlock::seal(height, 0, 1, prev, txs, key3).unwrap();
        let encoded = block.to_bytes();
        let decoded = TxBatchBlock::from_bytes(&encoded).unwrap();
        assert_eq!(decoded, block);
        assert!(decoded.verify_seal(key3_v));
    }

    #[test]
    fn test_pairwise_wire_frame_fixed_size_and_replay_rejection() {
        let (mut out_deck, mut in_deck) = OtpLinkDeck::create_pair(4);
        let vote = ConsensusVote {
            kind: MsgKind::Prepare,
            voter_id: 1,
            height: 5,
            view: 0,
            block_tag: [0x11u8; 16],
            prev_tag: [0x22u8; 16],
            tx_count: 500,
            locked_view: None,
            locked_content_digest: None,
        };
        let payload = vote.to_payload();
        let frame = out_deck.seal_frame(1, 2, &payload).unwrap();

        let wire_bytes = frame.to_bytes();
        assert_eq!(wire_bytes.len(), WIRE_FRAME_LEN);
        let parsed = WireFrame::from_bytes(&wire_bytes);
        assert_eq!(parsed, frame);

        // First open succeeds.
        let decrypted = in_deck.open_frame(&parsed, 1, 2).unwrap();
        assert_eq!(ConsensusVote::from_payload(&decrypted).unwrap(), vote);

        // Replay of the exact same frame is strictly rejected (slot consumed & zeroized).
        assert!(matches!(
            in_deck.open_frame(&parsed, 1, 2),
            Err(BftError::ReplayOrMissingKeySlot { .. })
        ));

        // Tampered ciphertext fails constant-time Carter-Wegman MAC and MUST NOT burn the slot (H-24).
        let mut tampered = out_deck.seal_frame(1, 2, &payload).unwrap();
        tampered.ciphertext[0] ^= 0x01;
        assert_eq!(
            in_deck.open_frame(&tampered, 1, 2),
            Err(BftError::InvalidMac)
        );
        assert_eq!(in_deck.remaining(), 3);
    }

    #[test]
    fn test_batched_bft_commits_500_txs_in_one_block_across_4_validators() {
        let config = BftConfig::default(); // N=4, f=1, quorum=3
        assert_eq!(config.num_validators, 4);
        assert_eq!(config.max_faults(), 1);
        assert_eq!(config.quorum(), 3);

        let mut cluster = BftCluster::new(config, initial_test_balances(), 64, 16, 4);

        // Build 500 compact binary transactions in a single batch.
        let mut batch = Vec::with_capacity(500);
        for i in 0..500u64 {
            let sender = (i % 8) as u32; // accounts 0..8
            let recipient = 8 + (i % 8) as u32; // accounts 8..16
            let amount = 10 + (i % 5);
            batch.push(BinaryTx::new(sender, recipient, amount, i + 1, i + 1));
        }
        let total_moved: u64 = batch.iter().map(|tx| tx.amount).sum();

        let cert = propose_auth_test_batch(&mut cluster, batch).unwrap();
        assert_eq!(cert.height, 1);
        assert_eq!(cert.view, 0);
        assert_eq!(cert.leader_id, 1); // leader = height % 4 = 1
        assert_eq!(cert.tx_count, 500);
        assert_eq!(cert.commit_voters.len(), 4);

        // All 4 validators have identical tip tag, height, and balances.
        let ref_ledger = &cluster.validators[0].ledger;
        assert_eq!(ref_ledger.height, 1);
        assert!(ct_eq_16(&ref_ledger.tip_tag, &cert.block_tag));

        let senders_sum: u64 = (0..8u32).map(|a| ref_ledger.balance_of(a)).sum();
        let recips_sum: u64 = (8..16u32).map(|a| ref_ledger.balance_of(a)).sum();
        assert_eq!(senders_sum, 8 * 1_000_000 - total_moved);
        assert_eq!(recips_sum, 8 * 1_000_000 + total_moved);

        for v in &cluster.validators[1..] {
            assert_eq!(v.ledger, *ref_ledger);
            assert_eq!(v.committed_blocks.get(&1).unwrap().txs.len(), 500);
        }
    }

    #[test]
    fn test_byzantine_leader_equivocation_rejected_zero_coins_moved() {
        let config = BftConfig::default(); // N=4, f=1, quorum=3
        let initial = initial_test_balances();
        let mut cluster = BftCluster::new(config, initial.clone(), 64, 16, 4);

        // At height 1, view 0, leader is 1 % 4 = 1.
        // Byzantine leader V1 sends conflicting Batch A to {V0, V1} and Batch B to {V2, V3}.
        let batch_a = vec![BinaryTx::new(0, 1, 50_000, 1, 1)];
        let batch_b = vec![BinaryTx::new(0, 2, 50_000, 1, 1)];

        let res = cluster.simulate_byzantine_equivocation(batch_a, &[0, 1], batch_b, &[2, 3]);
        assert!(
            matches!(res, Err(BftError::QuorumNotReached { .. })),
            "equivocation must fail to reach 2f+1 quorum, got: {res:?}"
        );

        // Zero coins moved and height remains 0 across all 4 validators!
        for v in &cluster.validators {
            assert_eq!(v.ledger.height, 0);
            assert_eq!(v.ledger.tip_tag, GENESIS_TAG);
            assert_eq!(v.ledger.balances, initial);
            assert!(v.committed_blocks.is_empty());
        }

        // Honest validators perform authenticated ViewChange (view 0 -> view 1, rotating leader
        // from Byzantine V1 to honest V2 = (1 + 1) % 4).
        // H-24 Lock-Safety Proof: because V2 and V3 validly collected 2f+1 Prepares for `batch_b`
        // in view 0, proposing a conflicting `honest_batch` at view 1 MUST be rejected!
        cluster.execute_view_change(1).unwrap();
        let conflicting_batch = vec![BinaryTx::new(0, 3, 25_000, 10, 10)];
        assert!(matches!(
            propose_auth_test_batch(&mut cluster, conflicting_batch),
            Err(BftError::ConflictingPrePrepare { height: 1, view: 1 })
        ));

        // Re-proposing the locked `batch_b` at view 1 finalizes cleanly with 100% safety!
        let locked_batch_b = vec![BinaryTx::new(0, 2, 50_000, 1, 1)];
        let cert = propose_auth_test_batch(&mut cluster, locked_batch_b).unwrap();
        assert_eq!(cert.height, 1);
        assert_eq!(cert.view, 1);
        assert_eq!(cert.leader_id, 2);
        for v in &cluster.validators {
            assert_eq!(v.ledger.balance_of(0), 950_000);
            assert_eq!(v.ledger.balance_of(2), 1_050_000);
        }
    }

    #[test]
    fn test_offline_validator_misses_3_blocks_and_catches_up_via_quorum_sync() {
        let config = BftConfig::default(); // N=4, f=1, quorum=3
        let mut cluster = BftCluster::new(config, initial_test_balances(), 128, 16, 4);

        // Take V3 offline before heights 1, 2, 3.
        // Note: At height 3, view 0, scheduled leader is 3 % 4 = V3 (offline!), so V0..V2
        // must also automatically perform a ViewChange to leader V0 = (3 + 1) % 4!
        cluster.set_online(3, false).unwrap();

        let b1 = vec![
            BinaryTx::new(0, 1, 1_000, 1, 1),
            BinaryTx::new(2, 3, 2_500, 1, 1),
        ];
        let c1 = propose_auth_test_batch(&mut cluster, b1).unwrap();
        assert_eq!(c1.height, 1);
        assert_eq!(c1.view, 0);
        assert_eq!(c1.commit_voters, vec![0, 1, 2]);

        let b2 = vec![
            BinaryTx::new(1, 4, 3_000, 2, 2),
            BinaryTx::new(5, 6, 4_000, 2, 2),
        ];
        let c2 = propose_auth_test_batch(&mut cluster, b2).unwrap();
        assert_eq!(c2.height, 2);
        assert_eq!(c2.view, 0);
        assert_eq!(c2.commit_voters, vec![0, 1, 2]);

        let b3 = vec![BinaryTx::new(4, 7, 500, 3, 3)];
        let c3 = propose_auth_test_batch(&mut cluster, b3).unwrap();
        assert_eq!(c3.height, 3);
        assert_eq!(c3.view, 1); // Rotated automatically past offline leader V3!
        assert_eq!(c3.leader_id, 0);
        assert_eq!(c3.commit_voters, vec![0, 1, 2]);

        // V3 is still stuck at height 0 while V0..V2 are at height 3.
        assert_eq!(cluster.validators[3].ledger.height, 0);
        assert_eq!(cluster.validators[0].ledger.height, 3);

        // V3 rejoins and catches up cleanly via >= 2f+1 authenticated SyncCert frames over OTP links.
        let synced = cluster.sync_validator_from_quorum(3).unwrap();
        assert_eq!(synced, 3);
        assert!(cluster.validators[3].online);
        assert_eq!(cluster.validators[3].ledger, cluster.validators[0].ledger);
        assert_eq!(cluster.validators[3].ledger.height, 3);
        assert_eq!(cluster.validators[3].ledger.balance_of(0), 999_000);
        assert_eq!(cluster.validators[3].ledger.balance_of(1), 998_000);
        assert_eq!(cluster.validators[3].ledger.balance_of(4), 1_002_500);
        assert_eq!(cluster.validators[3].ledger.balance_of(7), 1_000_500);

        // V3 can immediately participate in block 4 as a full equal validator!
        let b4 = vec![BinaryTx::new(7, 0, 500, 4, 4)];
        let c4 = propose_auth_test_batch(&mut cluster, b4).unwrap();
        assert_eq!(c4.height, 4);
        assert_eq!(c4.commit_voters, vec![0, 1, 2, 3]);
        assert_eq!(cluster.validators[3].ledger, cluster.validators[0].ledger);
    }

    #[test]
    fn test_configurable_7_validator_bft_cluster() {
        let config = BftConfig::for_faults(2).unwrap(); // N=7, f=2, quorum=5
        assert_eq!(config.num_validators, 7);
        assert_eq!(config.quorum(), 5);

        let mut cluster = BftCluster::new(config, initial_test_balances(), 64, 8, 4);
        // Take 2 validators offline (maximum tolerated f=2).
        cluster.set_online(5, false).unwrap();
        cluster.set_online(6, false).unwrap();

        let txs = vec![BinaryTx::new(0, 1, 7_777, 1, 1)];
        let cert = propose_auth_test_batch(&mut cluster, txs).unwrap();
        assert_eq!(cert.height, 1);
        assert_eq!(cert.commit_voters.len(), 5);

        // Both offline validators catch up cleanly from the 5-validator quorum.
        assert_eq!(cluster.sync_validator_from_quorum(5).unwrap(), 1);
        assert_eq!(cluster.sync_validator_from_quorum(6).unwrap(), 1);
        for v in &cluster.validators {
            assert_eq!(v.ledger.balance_of(1), 1_007_777);
        }
    }

    #[test]
    fn test_web_of_trust_quorum_admission_and_sybil_rejection() {
        let config = BftConfig::default(); // N=4, quorum=3
        let mut wot = WebOfTrustRegistry::for_bft_config(&config);

        // Genesis validators 0..4 are verified with flat 1-human-1-vote weight.
        for id in 0..4u32 {
            assert!(wot.is_verified(id));
            assert_eq!(wot.voting_weight(id), 1);
        }

        // Unvouched Sybil (id=99) is rejected and has zero voting weight.
        let sybil = 99u32;
        assert!(!wot.is_verified(sybil));
        assert_eq!(wot.voting_weight(sybil), 0);
        assert_eq!(
            wot.require_admitted(sybil),
            Err(BftError::InsufficientVouches {
                candidate_id: sybil,
                have: 0,
                need: 3,
            })
        );

        // Sybil cannot vouch for another Sybil (id=100).
        assert_eq!(
            wot.vouch_in_person(sybil, 100, 1),
            Err(BftError::UnauthorizedSponsor(sybil))
        );

        // Honest new human candidate (id=4) collects in-person mutual vouches.
        let candidate = 4u32;

        // Forged vouch tag is rejected in constant time.
        let key = wot.provision_vouch_key(0, candidate).unwrap();
        let mut forged = InPersonVouch::create(0, candidate, 1, key);
        forged.vouch_tag[0] ^= 0xFF;
        assert_eq!(wot.submit_vouch(forged), Err(BftError::InvalidMac));
        assert_eq!(wot.vouch_count(candidate), 0);

        // Vouch 1 from verified human 0 -> still pending (1/3).
        assert_eq!(
            wot.vouch_in_person(0, candidate, 1).unwrap(),
            VouchStatus::Pending {
                current_vouches: 1,
                required: 3,
            }
        );
        // Same human cannot vouch twice for the same candidate!
        assert!(matches!(
            wot.vouch_in_person(0, candidate, 2),
            Err(BftError::InvalidVouch(_))
        ));
        assert!(!wot.is_verified(candidate));

        // Vouch 2 from verified human 1 -> still pending (2/3).
        assert_eq!(
            wot.vouch_in_person(1, candidate, 1).unwrap(),
            VouchStatus::Pending {
                current_vouches: 2,
                required: 3,
            }
        );
        assert!(wot.require_admitted(candidate).is_err());

        // Vouch 3 from verified human 2 -> reaches quorum (3/3) and is admitted!
        assert_eq!(
            wot.vouch_in_person(2, candidate, 1).unwrap(),
            VouchStatus::Admitted { total_vouches: 3 }
        );
        assert!(wot.is_verified(candidate));
        assert_eq!(wot.voting_weight(candidate), 1);
        assert_eq!(wot.verified_count(), 5);
        assert!(wot.require_admitted(candidate).is_ok());
    }

    #[test]
    fn test_view_change_monotonic_lock_preservation_equivocation_and_empty_online_guard() {
        let config = BftConfig::default(); // N=4, f=1, quorum=3
        let mut cluster = BftCluster::new(config, initial_test_balances(), 64, 8, 4);

        // L-4: execute_view_change when all validators offline must not panic.
        for id in 0..4u32 {
            cluster.set_online(id, false).unwrap();
        }
        assert!(matches!(
            cluster.execute_view_change(1),
            Err(BftError::QuorumNotReached {
                phase: "ViewChange",
                ..
            })
        ));
        for id in 0..4u32 {
            cluster.set_online(id, true).unwrap();
        }

        // C-3: ViewChange cannot regress or stay on current_view.
        assert!(cluster.execute_view_change(0).is_err());
        cluster.execute_view_change(1).unwrap();
        assert!(cluster.execute_view_change(1).is_err());
        assert!(cluster.execute_view_change(0).is_err());

        // H-24: A single validator (<= f) claiming a lock MUST NOT overwrite honest validators;
        // once >= f + 1 (2 of 4) validators attest the lock, it IS safely preserved across ViewChange!
        let lock_tag = [0x77u8; 16];
        cluster.validators[0].locked_view = Some(1);
        cluster.validators[0].locked_block_tag = Some(lock_tag);
        cluster.validators[1].locked_view = Some(1);
        cluster.validators[1].locked_block_tag = Some(lock_tag);
        cluster.execute_view_change(2).unwrap();
        for v in &cluster.validators {
            assert_eq!(v.current_view, 2);
            assert_eq!(v.locked_view, Some(1));
            assert_eq!(v.locked_block_tag, Some(lock_tag));
        }

        // H-3: Equivocating Prepare votes from same validator for two different tags are rejected.
        let v1_vote_a = ConsensusVote {
            kind: MsgKind::Prepare,
            voter_id: 1,
            height: 1,
            view: 2,
            block_tag: [0xAAu8; 16],
            prev_tag: GENESIS_TAG,
            tx_count: 1,
            locked_view: None,
            locked_content_digest: None,
        };
        let v1_vote_b = ConsensusVote {
            block_tag: [0xBBu8; 16],
            ..v1_vote_a
        };
        let f_a = cluster.validators[1].send_vote_frame(0, &v1_vote_a).unwrap();
        let f_b = cluster.validators[1].send_vote_frame(0, &v1_vote_b).unwrap();
        cluster.validators[0].on_prepare_frame(&f_a).unwrap();
        assert!(matches!(
            cluster.validators[0].on_prepare_frame(&f_b),
            Err(BftError::InvalidEncoding(_))
        ));

        // M-7: leader_propose validates batch BEFORE burning seal key.
        // At height 1, view 2, leader is (1 + 2) % 4 = 3.
        let bad_txs = vec![BinaryTx::new(0, 0, 100, 1, 1)]; // self-transfer
        let online = cluster.online_ids();
        assert!(cluster.validators[3].leader_propose(bad_txs, &online).is_err());
        // Seal key for (1, 2) must still be available for a valid proposal!
        let good_txs = vec![BinaryTx::new(0, 1, 100, 1, 1)];
        assert!(cluster.validators[3].leader_propose(good_txs, &online).is_ok());
    }

    #[test]
    fn test_bft_locked_block_preserved_across_multiple_view_changes_and_rejects_conflicting_proposal()
    {
        let config = BftConfig::default(); // N=4, f=1, quorum=3
        let mut cluster = BftCluster::new(config, initial_test_balances(), 128, 8, 8);
        let online = cluster.online_ids();

        // View 0, Height 1 (leader = 1): propose batch_locked, reach 2f+1 Prepares so all 4
        // validators enter Commit and lock on batch_locked at locked_view = 0, then abort before Commit!
        let batch_locked = vec![BinaryTx::new(0, 1, 12_345, 1, 1)];
        let (block0, pp_frames, mut prep_frames) = cluster.validators[1]
            .leader_propose(batch_locked.clone(), &online)
            .unwrap();
        for f in &pp_frames {
            let fp = on_pre_prepare_auth_test(&mut cluster, f.to as usize, f, block0.clone(), &online)
                .unwrap();
            prep_frames.extend(fp);
        }
        for f in &prep_frames {
            cluster.validators[f.to as usize].on_prepare_frame(f).unwrap();
        }
        let prep_qc_sigs: Vec<_> = online
            .iter()
            .map(|&id| {
                BftValidator::sign_prepare_qc_vote(&block0, &cluster.consensus_keys[id as usize])
                    .unwrap()
            })
            .collect();
        for &id in &online {
            for sig in &prep_qc_sigs {
                cluster.validators[id as usize]
                    .on_prepare_qc_signature(&block0, sig.clone(), &cluster.consensus_auth)
                    .unwrap();
            }
            let _ = cluster.validators[id as usize].try_enter_commit(&online).unwrap();
            assert_eq!(cluster.validators[id as usize].locked_view, Some(0));
            assert_eq!(
                cluster.validators[id as usize].locked_block_tag,
                Some(block0.block_tag)
            );
            // Simulate network partition aborting Commit phase (clearing transient round state,
            // while preserving locked_view, locked_block_tag, locked_txs).
            cluster.validators[id as usize].abort_round();
        }

        // Byzantine validator tries to spoof a future locked_view >= target_view in ViewChange.
        let spoof_vc = ConsensusVote {
            kind: MsgKind::ViewChange,
            voter_id: 2,
            height: 1,
            view: 1,
            block_tag: [0xEEu8; 16],
            prev_tag: GENESIS_TAG,
            tx_count: 0,
            locked_view: Some(1), // Invalid: locked_view == target_view!
            locked_content_digest: Some([0xEEu8; 32]),
        };
        let spoof_frame = cluster.validators[2].send_vote_frame(0, &spoof_vc).unwrap();
        assert!(matches!(
            cluster.validators[0].on_view_change_frame(&spoof_frame),
            Err(BftError::InvalidEncoding(_))
        ));

        // Before view change, attempting to propose or accept another PrePrepare at the already-locked
        // view 0 must be rejected with ConflictingPrePrepare!
        let conflicting_same_view = vec![BinaryTx::new(0, 2, 99_999, 2, 2)];
        assert!(matches!(
            cluster.validators[1].leader_propose(conflicting_same_view.clone(), &online),
            Err(BftError::ConflictingPrePrepare { height: 1, view: 0 })
        ));

        // Run a sequence of 3 consecutive ViewChanges (0 -> 1 -> 2 -> 3) and assert strict lock preservation!
        for target_view in 1..=3u64 {
            cluster.execute_view_change(target_view).unwrap();
            for v in &cluster.validators {
                assert_eq!(v.current_view, target_view);
                assert_eq!(v.locked_view, Some(0));
                assert_eq!(v.locked_block_tag, Some(block0.block_tag));
            }
        }

        // Byzantine validator attempting to inject an equal-view conflicting lock (view 0, fake tag)
        // during ViewChange 3 -> 4 must NOT overwrite honest validators' genuine lock from view 0!
        let fake_equal_vc = ConsensusVote {
            kind: MsgKind::ViewChange,
            voter_id: 3,
            height: 1,
            view: 4,
            block_tag: [0x99u8; 16],
            prev_tag: GENESIS_TAG,
            tx_count: 0,
            locked_view: Some(0),
            locked_content_digest: Some([0x99u8; 32]),
        };
        let fake_vc_frame = cluster.validators[3].send_vote_frame(0, &fake_equal_vc).unwrap();
        cluster.validators[0].on_view_change_frame(&fake_vc_frame).unwrap();
        // Complete view change to view 4 across all honest validators (V3 already voted via fake frame to V0,
        // so use validators 0, 1, 2 to form a 3-of-4 quorum for view 4 on V0).
        for &voter in &[0u32, 1, 2] {
            let frames = cluster.validators[voter as usize]
                .start_view_change(4, &[0, 1, 2])
                .unwrap();
            for f in &frames {
                let _ = cluster.validators[f.to as usize].on_view_change_frame(f);
            }
        }
        for &id in &[0u32, 1, 2] {
            cluster.validators[id as usize].try_complete_view_change(4).unwrap();
            assert_eq!(cluster.validators[id as usize].current_view, 4);
            assert_eq!(cluster.validators[id as usize].locked_view, Some(0));
            assert_eq!(
                cluster.validators[id as usize].locked_block_tag,
                Some(block0.block_tag),
                "equal-view Byzantine lock claim must never overwrite honest validator's lock"
            );
        }

        // Bring V3 offline for view 4 commit: proposing a DIFFERENT batch while locked MUST fail (H-24)!
        cluster.set_online(3, false).unwrap();
        let conflicting_batch = vec![BinaryTx {
            sender_id: 0,
            recipient_id: 2,
            amount: 99_999,
            nonce: 0,
            page_id: 0,
        }];
        assert!(matches!(
            propose_auth_test_batch(&mut cluster, conflicting_batch),
            Err(BftError::ConflictingPrePrepare { height: 1, view: 4 })
        ));

        // Proposing the EXACT locked batch at view 4 commits cleanly!
        let cert = propose_auth_test_batch(&mut cluster, batch_locked).unwrap();
        assert_eq!(cert.height, 1);
        assert_eq!(cert.view, 4);
        cluster.sync_validator_from_quorum(3).unwrap();
        for v in &cluster.validators {
            assert_eq!(v.ledger.balance_of(0), 1_000_000 - 12_345);
            assert_eq!(v.ledger.balance_of(1), 1_000_000 + 12_345);
            assert_eq!(v.locked_view, None);
            assert_eq!(v.locked_block_tag, None);
        }
    }

    #[test]
    fn test_adversarial_bft_byzantine_fuzz_64_rounds() {
        // Deterministic xorshift64* PRNG (zero external crates).
        let mut rng_state: u64 = 0x5652_4E4D_BFA0_2026;
        let mut next_u64 = || -> u64 {
            let mut x = rng_state;
            x ^= x >> 12;
            x ^= x << 25;
            x ^= x >> 27;
            rng_state = x;
            x.wrapping_mul(0x2545_F491_4F6C_DD1D)
        };

        let config = BftConfig::for_faults(2).unwrap(); // N=7, f=2, quorum=5
        let initial = initial_test_balances();
        let initial_total_supply: u64 = initial.values().sum();
        let mut cluster = BftCluster::new(config, initial, 2_048, 128, 12);

        let mut next_page_nonce = [1u64; 16];
        let mut expected_height = 0u64;
        let mut offline_set: BTreeSet<u32> = BTreeSet::new();
        let mut equivocations_blocked = 0usize;
        let mut forged_macs_rejected = 0usize;
        let mut duplicate_votes_ignored = 0usize;
        let mut view_changes_triggered = 0usize;
        let mut catchup_syncs_completed = 0usize;

        for round in 0..64u64 {
            let action = next_u64() % 10;

            // 1. Periodically take up to f=2 validators offline (including crashing the next leader!)
            //    or bring offline validators back online via quorum catch-up sync.
            if action == 0 && offline_set.len() < config.max_faults() {
                let next_h = expected_height + 1;
                let victim = config.leader_for(next_h, 0);
                if offline_set.insert(victim) {
                    cluster.set_online(victim, false).unwrap();
                }
            } else if action == 1 && !offline_set.is_empty() {
                let rejoin_id = *offline_set.iter().next().unwrap();
                let prev_h = cluster.validators[rejoin_id as usize].ledger.height;
                let synced = cluster.sync_validator_from_quorum(rejoin_id).unwrap();
                assert_eq!(
                    prev_h + synced as u64,
                    expected_height,
                    "rejoining validator must catch up to exact tip height"
                );
                offline_set.remove(&rejoin_id);
                catchup_syncs_completed += 1;
            } else if action == 2 && offline_set.len() < config.max_faults() {
                let victim = (next_u64() % config.num_validators as u64) as u32;
                if offline_set.insert(victim) {
                    cluster.set_online(victim, false).unwrap();
                }
            }

            // 2. Inject Byzantine leader equivocation periodically (catching up any offline peers first
            //    so the full 7-validator committee exercises the split-partition equivocation attack).
            if round % 10 == 3 {
                let to_sync: Vec<u32> = offline_set.iter().copied().collect();
                for id in to_sync {
                    cluster.sync_validator_from_quorum(id).unwrap();
                    offline_set.remove(&id);
                    catchup_syncs_completed += 1;
                }
                let pre_balances = cluster.validators[0].ledger.balances.clone();
                let pre_tip = cluster.validators[0].ledger.tip_tag;
                let cur_view = cluster.validators[0].current_view;
                let leader = config.leader_for(expected_height + 1, cur_view);
                let mut group_a = vec![leader];
                let mut group_b = Vec::new();
                for id in 0..config.num_validators as u32 {
                    if id == leader {
                        continue;
                    }
                    if group_a.len() < 3 {
                        group_a.push(id);
                    } else {
                        group_b.push(id);
                    }
                }
                let tx_a = vec![BinaryTx::new(0, 1, 500, next_page_nonce[0], next_page_nonce[0])];
                let tx_b = vec![BinaryTx::new(0, 2, 500, next_page_nonce[0], next_page_nonce[0])];
                let eq_res =
                    cluster.simulate_byzantine_equivocation(tx_a.clone(), &group_a, tx_b.clone(), &group_b);
                assert!(
                    matches!(eq_res, Err(BftError::QuorumNotReached { .. })),
                    "Byzantine equivocation at round {round} must never reach quorum"
                );
                for v in &cluster.validators {
                    assert_eq!(v.ledger.height, expected_height);
                    assert_eq!(v.ledger.tip_tag, pre_tip);
                    assert_eq!(v.ledger.balances, pre_balances);
                }
                // Advance view strictly monotonically past the equivocating leader.
                cluster.execute_view_change(cur_view + 1).unwrap();
                equivocations_blocked += 1;
                view_changes_triggered += 1;

                // H-24 Lock-Safety: if >= 1 honest validator prepared tx_a or tx_b during the
                // equivocation round, finalize that locked batch cleanly on the new view!
                let any_locked = cluster
                    .validators
                    .iter()
                    .find_map(|v| v.locked_content_digest);
                if let Some(locked_d) = any_locked {
                    let next_h = expected_height + 1;
                    let locked_txs = if TxBatchBlock::compute_content_digest(next_h, &pre_tip, &tx_a)
                        == locked_d
                    {
                        tx_a
                    } else {
                        tx_b
                    };
                    let locked_cert = propose_auth_test_batch(&mut cluster, locked_txs)
                        .expect("locked batch from equivocation round must finalize safely");
                    expected_height += 1;
                    next_page_nonce[0] += 1;
                    assert_eq!(locked_cert.height, expected_height);
                }
            }
            let online_before = cluster.online_ids();
            assert!(online_before.len() >= config.quorum());
            let ref_id = online_before[0] as usize;

            // 3. Inject forged Carter-Wegman MACs and duplicate votes directly against honest validators.
            if action == 4 || action == 5 {
                let sender = online_before[0];
                let receiver = online_before[1];
                let cur_view = cluster.validators[receiver as usize].current_view;
                let tip = cluster.validators[receiver as usize].ledger.tip_tag;
                let probe_vote = ConsensusVote {
                    kind: MsgKind::Prepare,
                    voter_id: sender,
                    height: expected_height + 1,
                    view: cur_view,
                    block_tag: [0x5Au8; 16],
                    prev_tag: tip,
                    tx_count: 1,
                    locked_view: None,
                    locked_content_digest: None,
                };
                // Forged MAC: flip 1 bit in tag -> must reject with InvalidMac without mutating state.
                let mut forged = cluster.validators[sender as usize]
                    .send_vote_frame(receiver, &probe_vote)
                    .unwrap();
                forged.tag[(round as usize) % 16] ^= 0x80;
                assert_eq!(
                    cluster.validators[receiver as usize].on_prepare_frame(&forged),
                    Err(BftError::InvalidMac)
                );
                forged_macs_rejected += 1;

                // Duplicate valid Prepare votes from the SAME validator must never double-count!
                let valid1 = cluster.validators[sender as usize]
                    .send_vote_frame(receiver, &probe_vote)
                    .unwrap();
                let valid2 = cluster.validators[sender as usize]
                    .send_vote_frame(receiver, &probe_vote)
                    .unwrap();
                cluster.validators[receiver as usize]
                    .on_prepare_frame(&valid1)
                    .unwrap();
                cluster.validators[receiver as usize]
                    .on_prepare_frame(&valid2)
                    .unwrap();
                assert_eq!(
                    cluster.validators[receiver as usize]
                        .round
                        .prepare_votes
                        .get(&[0x5Au8; 16])
                        .map(BTreeSet::len),
                    Some(1),
                    "duplicate Prepare votes from same validator must never double-count"
                );
                cluster.validators[receiver as usize].abort_round();
                duplicate_votes_ignored += 1;
            }

            // 4. Build a randomized valid batch of 1..=8 transfers from live balances.
            let batch_len = ((next_u64() % 8) + 1) as usize;
            let mut batch = Vec::with_capacity(batch_len);
            let mut staged_bal = cluster.validators[ref_id].ledger.balances.clone();
            for _ in 0..batch_len {
                let s = (next_u64() % 16) as u32;
                let mut r = (next_u64() % 16) as u32;
                if r == s {
                    r = (r + 1) % 16;
                }
                let avail = staged_bal.get(&s).copied().unwrap_or(0);
                if avail == 0 {
                    continue;
                }
                let amt = ((next_u64() % 250) + 1).min(avail);
                let pn = next_page_nonce[s as usize];
                next_page_nonce[s as usize] += 1;
                *staged_bal.get_mut(&s).unwrap() -= amt;
                *staged_bal.entry(r).or_insert(0) += amt;
                batch.push(BinaryTx::new(s, r, amt, pn, pn));
            }

            let view_before = cluster.validators[ref_id].current_view;
            let cert = propose_auth_test_batch(&mut cluster, batch)
                .expect("honest quorum must finalize batch even under leader crashes/attacks");

            // Invariant (c): strictly monotonic height, valid view progression.
            expected_height += 1;
            assert_eq!(cert.height, expected_height);
            assert!(cert.view >= view_before);
            if cert.view > view_before {
                view_changes_triggered += 1;
            }
            assert!(cert.commit_voters.len() >= config.quorum());

            // Invariant (a) & (b): identical ledger state & exact coin conservation across ALL online honest validators!
            let ref_ledger = cluster.validators[ref_id].ledger.clone();
            assert_eq!(ref_ledger.height, expected_height);
            assert!(ct_eq_16(&ref_ledger.tip_tag, &cert.block_tag));
            let total_supply: u64 = ref_ledger.balances.values().sum();
            assert_eq!(
                total_supply, initial_total_supply,
                "coin conservation violated at height {expected_height}"
            );
            for &id in &online_before {
                assert_eq!(
                    cluster.validators[id as usize].ledger, ref_ledger,
                    "Safety violation: validator {id} diverged at height {expected_height}"
                );
            }
        }

        // Catch up any remaining offline validators and verify ALL 7 validators match bit-for-bit!
        for id in offline_set {
            cluster.sync_validator_from_quorum(id).unwrap();
            catchup_syncs_completed += 1;
        }
        let final_ref = &cluster.validators[0].ledger;
        assert_eq!(final_ref.height, expected_height);
        assert!(final_ref.height >= 64);
        assert_eq!(
            final_ref.balances.values().sum::<u64>(),
            initial_total_supply
        );
        for v in &cluster.validators[1..] {
            assert_eq!(v.ledger, *final_ref);
        }
        assert!(equivocations_blocked > 0);
        assert!(forged_macs_rejected > 0);
        assert!(duplicate_votes_ignored > 0);
        assert!(view_changes_triggered > 0);
        assert!(catchup_syncs_completed > 0);
    }

    #[test]
    fn test_epoch_renewable_bft_finalizes_past_block_512_without_halt() {
        // Provision a deliberately tiny initial deck (16 heights, 32 link slots) and prove
        // epoch-renewable key scheduling seamlessly finalizes 550 blocks past the old 512 wall!
        let config = BftConfig::for_faults(1).unwrap(); // N = 4
        let mut balances = BTreeMap::new();
        balances.insert(1u32, 10_000_000u64);
        balances.insert(2u32, 10_000_000u64);

        let mut cluster = BftCluster::new(config, balances, 32, 16, 4);
        for h in 1..=550u64 {
            let tx = BinaryTx::new(1, 2, 10, h, h);
            let cert = propose_auth_test_batch(&mut cluster, vec![tx])
                .expect("epoch-renewable BFT must never halt past block 512");
            assert_eq!(cert.height, h);
        }
        assert_eq!(cluster.validators[0].ledger.height, 550);
        assert_eq!(cluster.validators[0].ledger.balance_of(2), 10_005_500);
        for v in &cluster.validators[1..] {
            assert_eq!(v.ledger, cluster.validators[0].ledger);
        }
    }

    #[test]
    fn test_authenticated_batch_rejects_forged_and_replayed_sender_tx() {
        use crate::safety_finality::{
            HashOtsPublicKey, HashOtsValidatorKey, ValidatorVoteSig, domain_digest_256,
        };

        struct SimpleOtsTxVerifier {
            keys: BTreeMap<[u8; 32], HashOtsPublicKey>,
        }
        impl TxAuthVerifier for SimpleOtsTxVerifier {
            fn verify_tx_auth(
                &self,
                tx_bytes: &[u8],
                sender: &[u8],
                auth_proof: &[u8],
            ) -> Result<Digest32, String> {
                let root: [u8; 32] = sender
                    .try_into()
                    .map_err(|_| "sender key root must be 32 bytes".to_string())?;
                let pk = self
                    .keys
                    .get(&root)
                    .ok_or_else(|| "unknown sender key root".to_string())?;
                let sig = ValidatorVoteSig {
                    validator_id: pk.validator_id,
                    ots_sig_bytes: auth_proof.to_vec(),
                    uss_tag: None,
                };
                if !pk.verify(tx_bytes, &sig) {
                    return Err("invalid OTS signature".to_string());
                }
                Ok(domain_digest_256(
                    b"VRNM_TX_NULLIFIER_V1",
                    &[&root, tx_bytes],
                ))
            }
        }

        let config = BftConfig::for_faults(1).unwrap();
        let mut cluster = BftCluster::new(config, initial_test_balances(), 64, 16, 4);

        let sk1 = HashOtsValidatorKey::from_seed(1, [0x11; 32]);
        let pk1 = sk1.public_key();
        let pk1_root = pk1.key_root();
        cluster.register_account_pubkey(1, pk1_root.to_vec());
        let mut keys = BTreeMap::new();
        keys.insert(pk1_root, pk1);
        let verifier = SimpleOtsTxVerifier { keys };
        let mut spent_nullifiers = BTreeSet::new();

        // 1. Forged signature MUST be rejected before BFT consensus!
        let tx_forged = BinaryTx::new(1, 2, 100, 1, 1);
        let bad_sig = vec![0xAAu8; 64];
        let err = cluster
            .propose_and_finalize_authenticated_batch(
                vec![tx_forged],
                &[(&pk1_root, &bad_sig)],
                &verifier,
                &mut spent_nullifiers,
            )
            .unwrap_err();
        assert!(matches!(err, BftError::InvalidTransaction { index: 0, .. }));
        assert_eq!(cluster.validators[0].ledger.height, 0);

        // 2. Valid signed tx commits cleanly and records its nullifier.
        let tx_ok = BinaryTx::new(1, 2, 100, 1, 1);
        let sig_ok = sk1.sign_message(&tx_ok.to_bytes()).ots_sig_bytes;
        let cert = cluster
            .propose_and_finalize_authenticated_batch(
                vec![tx_ok],
                &[(&pk1_root, &sig_ok)],
                &verifier,
                &mut spent_nullifiers,
            )
            .expect("valid signed tx must finalize");
        assert_eq!(cert.height, 1);
        assert_eq!(spent_nullifiers.len(), 1);

        // 3. Replaying the same tx/nullifier MUST be rejected!
        let err_replay = cluster
            .propose_and_finalize_authenticated_batch(
                vec![tx_ok],
                &[(&pk1_root, &sig_ok)],
                &verifier,
                &mut spent_nullifiers,
            )
            .unwrap_err();
        assert!(matches!(
            err_replay,
            BftError::InvalidTransaction { index: 0, .. }
        ));
    }

    #[test]
    fn test_bft_equivocation_evidence_recorded() {
        let config = BftConfig::for_faults(1).unwrap();
        let mut cluster = BftCluster::new(config, initial_test_balances(), 64, 16, 4);
        let height = 1u64;
        let view = 0u64;
        let vote_a = ConsensusVote {
            kind: MsgKind::Prepare,
            voter_id: 2,
            height,
            view,
            block_tag: [0x11; 16],
            prev_tag: GENESIS_TAG,
            tx_count: 1,
            locked_view: None,
            locked_content_digest: None,
        };
        let vote_b = ConsensusVote {
            block_tag: [0x22; 16],
            ..vote_a
        };
        let frame_a = cluster.validators[2].send_vote_frame(0, &vote_a).unwrap();
        let frame_b = cluster.validators[2].send_vote_frame(0, &vote_b).unwrap();

        cluster.validators[0].on_prepare_frame(&frame_a).unwrap();
        let (err, ev) = cluster.validators[0]
            .on_prepare_frame_with_evidence(&frame_b)
            .unwrap_err();
        assert!(matches!(err, BftError::InvalidEncoding(_)));
        let record = ev.expect("equivocation evidence must be emitted");
        assert_eq!(record.validator_id, 2);
        assert_eq!(record.phase, VotePhase::Prepare);
        assert_eq!(record.tag_a, [0x11; 16]);
        assert_eq!(record.tag_b, [0x22; 16]);
        assert_eq!(cluster.validators[0].detected_equivocations.len(), 1);
    }

    #[test]
    fn test_h11_h15_m14_m15_bft_security_regressions() {
        use crate::safety_finality::{
            Digest32, HashOtsPublicKey, HashOtsValidatorKey, ValidatorVoteSig, domain_digest_256,
        };

        struct MapTxVerifier {
            keys: BTreeMap<[u8; 32], HashOtsPublicKey>,
        }
        impl TxAuthVerifier for MapTxVerifier {
            fn verify_tx_auth(
                &self,
                tx_bytes: &[u8],
                sender: &[u8],
                auth_proof: &[u8],
            ) -> Result<Digest32, String> {
                let root: [u8; 32] = sender.try_into().map_err(|_| "bad root".to_string())?;
                let pk = self.keys.get(&root).ok_or_else(|| "unknown pk".to_string())?;
                let sig = ValidatorVoteSig {
                    validator_id: pk.validator_id,
                    ots_sig_bytes: auth_proof.to_vec(),
                    uss_tag: None,
                };
                if !pk.verify(tx_bytes, &sig) {
                    return Err("bad sig".into());
                }
                Ok(domain_digest_256(b"VRNM_TX_NULL_V2", &[&root, tx_bytes]))
            }
        }

        // H-15: Attacker owning key for account 2 MUST NOT spend victim account 1!
        let config = BftConfig::for_faults(1).unwrap();
        let mut cluster = BftCluster::new(config, initial_test_balances(), 64, 16, 4);
        let sk_victim = HashOtsValidatorKey::from_seed(1, [0x11; 32]);
        let sk_attacker = HashOtsValidatorKey::from_seed(2, [0x22; 32]);
        let pk_victim = sk_victim.public_key();
        let pk_attacker = sk_attacker.public_key();
        let root_v = pk_victim.key_root();
        let root_a = pk_attacker.key_root();
        cluster.register_account_pubkey(1, root_v.to_vec());
        cluster.register_account_pubkey(2, root_a.to_vec());
        let mut keys = BTreeMap::new();
        keys.insert(root_v, pk_victim);
        keys.insert(root_a, pk_attacker);
        let verifier = MapTxVerifier { keys };
        let mut spent = BTreeSet::new();

        let theft_tx = BinaryTx::new(1, 2, 500, 1, 1);
        let attacker_sig = sk_attacker.sign_message(&theft_tx.to_bytes()).ots_sig_bytes;
        assert!(
            cluster
                .propose_and_finalize_authenticated_batch(
                    vec![theft_tx],
                    &[(&root_a, &attacker_sig)],
                    &verifier,
                    &mut spent,
                )
                .is_err(),
            "H-15: attacker key must NEVER authorize spend from victim account_id"
        );

        // H-11: Unlocked validator V0 adopting higher lock during ViewChange MUST also adopt
        // `locked_content_digest` atomically!
        let lock_digest = [0xABu8; 32];
        let lock_tag = [0xCDu8; 16];
        for &vid in &[1u32, 2, 3] {
            cluster.validators[vid as usize].locked_view = Some(1);
            cluster.validators[vid as usize].locked_block_tag = Some(lock_tag);
            cluster.validators[vid as usize].locked_content_digest = Some(lock_digest);
        }
        cluster.validators[0].locked_view = None;
        cluster.validators[0].locked_content_digest = None;
        cluster.execute_view_change(2).unwrap();
        assert_eq!(cluster.validators[0].locked_view, Some(1));
        assert_eq!(cluster.validators[0].locked_block_tag, Some(lock_tag));
        assert_eq!(
            cluster.validators[0].locked_content_digest,
            Some(lock_digest),
            "H-11: ViewChange MUST adopt locked_content_digest atomically with locked_view"
        );

        // M-15: Bad MAC on WebOfTrustRegistry::submit_vouch MUST NOT destroy the legitimate vouch key!
        let mut wot = WebOfTrustRegistry::new(&[1, 2], 1).unwrap();
        let real_key = wot.provision_vouch_key(1, 99).unwrap();
        let bad_vouch = InPersonVouch {
            sponsor_id: 1,
            candidate_id: 99,
            meeting_epoch: 1,
            vouch_tag: [0xFFu8; 16],
        };
        assert_eq!(wot.submit_vouch(bad_vouch), Err(BftError::InvalidMac));
        // Real sponsor vouch MUST still succeed after attacker's forged attempt!
        let good_vouch = InPersonVouch::create(1, 99, 1, real_key);
        assert!(matches!(
            wot.submit_vouch(good_vouch),
            Ok(VouchStatus::Admitted { .. })
        ));
    }

    #[test]
    fn test_c18_certified_view_change_lock_strictly_binds_prepared_header_and_h23_seal_key_safe() {
        use crate::safety_finality::{
            BlockHeader, HashOtsValidatorKey, QuorumCertificate, ValidatorAuthRegistry,
        };

        let mut init = BTreeMap::new();
        init.insert(1u32, 10_000u64);
        init.insert(2u32, 10_000u64);
        let mut cluster = BftCluster::new(BftConfig::for_faults(1).unwrap(), init, 256, 16, 4);

        // Build a valid Prepare QC for height 1, view 0 anchored at genesis tip_tag.
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for id in 0..4u64 {
            let mut seed = [0u8; 32];
            seed[0] = (id + 11) as u8;
            let k = HashOtsValidatorKey::from_seed(id, seed);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }
        let mut prev_hash = [0u8; 32];
        prev_hash[..16].copy_from_slice(&cluster.validators[0].ledger.tip_tag);
        let prepared_hdr = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 0,
            view: 0,
            proposer_id: 1,
            prev_header_hash: prev_hash,
            tx_root: [0x42u8; 32],
            state_root: [0x43u8; 32],
            validator_set_root: [0x44u8; 32],
            nullifier_root: [0x45u8; 32],
            total_minted: 1_000,
            total_burned: 0,
            circulating_supply: 1_000,
            timestamp_secs: 1_700_000_001,
        };
        let sign_msg = prepared_hdr.vote_sign_bytes(VotePhase::Prepare);
        let sigs: Vec<_> = (0..3usize).map(|i| keys[i].sign_message(&sign_msg)).collect();
        let prepare_qc = QuorumCertificate {
            height: 1,
            view: 0,
            phase: VotePhase::Prepare,
            header_hash: prepared_hdr.header_hash(),
            signatures: sigs,
        };
        let mut valid_tag = [0u8; 16];
        valid_tag.copy_from_slice(&prepared_hdr.header_hash()[..16]);

        // C-18: Reject None content_digest, mismatched content_digest, and mismatched block_tag!
        assert!(
            cluster.validators[0]
                .on_certified_view_change_lock(1, valid_tag, None, &prepared_hdr, &prepare_qc, &auth)
                .is_err()
        );
        assert!(
            cluster.validators[0]
                .on_certified_view_change_lock(
                    1,
                    valid_tag,
                    Some([0xFF; 32]),
                    &prepared_hdr,
                    &prepare_qc,
                    &auth,
                )
                .is_err()
        );
        assert!(
            cluster.validators[0]
                .on_certified_view_change_lock(
                    1,
                    [0x99; 16],
                    Some(prepared_hdr.tx_root),
                    &prepared_hdr,
                    &prepare_qc,
                    &auth,
                )
                .is_err()
        );
        // Properly bound Prepare QC succeeds.
        cluster.validators[0]
            .on_certified_view_change_lock(
                1,
                valid_tag,
                Some(prepared_hdr.tx_root),
                &prepared_hdr,
                &prepare_qc,
                &auth,
            )
            .unwrap();

        // H-23: Corrupted block seal in on_pre_prepare MUST NOT burn the validator's (h, view) key!
        let leader_id = cluster.config.leader_for(1, 0);
        let follower_id = (leader_id + 1) % 4;
        let txs = vec![BinaryTx::new(1, 2, 100, 1, 1)];
        let bad_block = TxBatchBlock {
            height: 1,
            view: 0,
            leader_id,
            prev_tag: cluster.validators[follower_id as usize].ledger.tip_tag,
            txs: txs.clone(),
            block_tag: [0xEEu8; 16],
        };
        let pre_vote = ConsensusVote {
            kind: MsgKind::PrePrepare,
            voter_id: leader_id,
            height: 1,
            view: 0,
            block_tag: bad_block.block_tag,
            prev_tag: bad_block.prev_tag,
            tx_count: 1,
            locked_view: None,
            locked_content_digest: None,
        };
        let bad_frame = cluster.validators[leader_id as usize]
            .send_vote_frame(follower_id, &pre_vote)
            .unwrap();
        let err = cluster.validators[follower_id as usize]
            .on_pre_prepare(&bad_frame, bad_block, &[0, 1, 2, 3])
            .unwrap_err();
        assert_eq!(err, BftError::InvalidBlockSeal { height: 1, view: 0 });
        assert!(
            cluster.validators[follower_id as usize]
                .seal_deck
                .contains(1, 0),
            "H-23: invalid PrePrepare seal must NEVER burn single-use seal key"
        );
    }

    #[test]
    fn test_h11_view_change_transferable_qc_lock_adoption_and_dynamic_wot_quorum() {
        // 1. H-11: Under N=4, f=1, V0 commits B and is partitioned offline, V1 is the lone
        // locked honest validator holding a transferable Prepare QC, V2 is unlocked, and V3
        // claims None. ViewChange MUST transfer V1's lock to V2 (preventing liveness deadlock!).
        let mut init = BTreeMap::new();
        init.insert(1u32, 10_000u64);
        init.insert(2u32, 10_000u64);
        let mut cluster = BftCluster::new(BftConfig::for_faults(1).unwrap(), init, 256, 16, 8);
        let tx_b = BinaryTx {
            sender_id: 1,
            recipient_id: 2,
            amount: 500,
            nonce: 1,
            page_id: 1,
        };
        let online_init = vec![0u32, 1, 2, 3];
        let leader = cluster.config.leader_for(1, 0);
        let (block_b, pp_frames, mut prep_frames) = cluster.validators[leader as usize]
            .leader_propose(vec![tx_b], &online_init)
            .unwrap();
        for f in &pp_frames {
            if f.to == 1 {
                prep_frames.extend(
                    on_pre_prepare_auth_test(&mut cluster, 1, f, block_b.clone(), &online_init)
                        .unwrap(),
                );
            } else if f.to == 0 {
                prep_frames.extend(
                    on_pre_prepare_auth_test(&mut cluster, 0, f, block_b.clone(), &online_init)
                        .unwrap(),
                );
            }
        }
        // Deliver prepares to V1 so V1 locks on B in view 0 and attaches transferable Prepare QC!
        for f in &prep_frames {
            if f.to == 1 {
                let _ = cluster.validators[1].on_prepare_frame(f);
            }
        }
        // Ensure V1 reaches Prepare quorum and attaches its transferable Prepare QC.
        let (prep_hdr, prep_qc) = cluster
            .build_transferable_prepare_qc(&block_b, &[0, 1, 2])
            .unwrap();
        cluster.validators[1].locked_view = Some(0);
        cluster.validators[1].locked_block_tag = Some(block_b.block_tag);
        cluster.validators[1].locked_content_digest = Some(block_b.content_digest());
        cluster.validators[1].attach_locked_prepare_qc(prep_hdr, prep_qc);
        // Partition V0 offline; V2 and V3 remain unlocked (locked_view = None)!
        cluster.validators[0].online = false;
        assert!(cluster.validators[2].locked_view.is_none());
        assert!(cluster.validators[3].locked_view.is_none());

        cluster.execute_view_change(1).unwrap();
        assert_eq!(
            cluster.validators[2].locked_content_digest,
            Some(block_b.content_digest()),
            "H-11: unlocked leader V2 MUST adopt V1's lock via transferable Prepare QC"
        );
        // Now cluster finalizes B cleanly in view 1 without deadlock!
        let cert = propose_auth_test_batch(&mut cluster, vec![tx_b]).unwrap();
        assert_eq!(cert.height, 1);

        // 2. H-11: WebOfTrustRegistry admission_quorum MUST scale dynamically with verified_humans.len()
        // and enforce per-sponsor per-epoch rate limits!
        let mut wot = WebOfTrustRegistry::new(&[0, 1, 2, 3], 3).unwrap();
        assert_eq!(wot.admission_quorum(), 3);
        // Admit 3 new humans (4 -> 7): quorum MUST dynamically scale from 3 to 5!
        for (idx, cand) in [10u32, 11, 12].into_iter().enumerate() {
            let ep = (idx + 1) as u64;
            if ep > wot.current_epoch() {
                wot.advance_epoch(ep).unwrap();
            }
            let need = wot.admission_quorum();
            for s in 0..need {
                let st = wot.vouch_in_person(s as u32, cand, ep).unwrap();
                if s + 1 == need {
                    assert!(matches!(st, VouchStatus::Admitted { .. }));
                }
            }
        }
        assert_eq!(wot.verified_count(), 7);
        assert_eq!(
            wot.admission_quorum(),
            5,
            "H-11: 7-human registry MUST require 5 vouches (2f+1), NOT frozen genesis quorum 3"
        );
        // 3 colluding genesis humans MUST NOT be able to admit a Sybil into a 7-human registry!
        wot.advance_epoch(10).unwrap();
        for s in 0..3u32 {
            let st = wot.vouch_in_person(s, 999, 10).unwrap();
            assert!(
                matches!(st, VouchStatus::Pending { required: 5, .. }),
                "H-11: 3 colluding humans must not admit Sybil when dynamic quorum is 5"
            );
        }
        assert!(!wot.is_verified(999));

        // Per-sponsor per-epoch rate limit blocks Sybil burst in one epoch!
        wot.advance_epoch(50).unwrap();
        wot.set_max_vouches_per_sponsor_per_epoch(2).unwrap();
        assert!(wot.vouch_in_person(0, 200, 50).is_ok());
        assert!(wot.vouch_in_person(0, 201, 50).is_ok());
        assert!(
            matches!(
                wot.vouch_in_person(0, 202, 50),
                Err(BftError::InvalidVouch(_))
            ),
            "H-11: sponsor exceeding per-epoch vouch limit must be rejected"
        );
        // H-24: Attempting to bypass the per-epoch cap by supplying a different meeting_epoch
        // (e.g. 51, 52, ...) while registry is still at epoch 50 MUST be strictly rejected!
        assert!(
            matches!(
                wot.vouch_in_person(0, 203, 51),
                Err(BftError::InvalidVouch(_))
            ),
            "H-24: forging future meeting_epoch MUST NOT bypass per-epoch sponsor rate limit"
        );
        assert!(
            matches!(
                wot.vouch_in_person(0, 204, 49),
                Err(BftError::InvalidVouch(_))
            ),
            "H-24: forging past meeting_epoch MUST be rejected"
        );
    }

    #[test]
    fn test_h23_h25_random_consensus_keys_and_multi_view_locked_prepare_qc_preservation() {
        // H-23: Two independently created BftCluster instances MUST NOT share public deterministic
        // validator consensus keys (each uses fresh OS-CSPRNG seeds).
        let c1 = BftCluster::new(BftConfig::for_faults(1).unwrap(), initial_test_balances(), 64, 8, 8);
        let c2 = BftCluster::new(BftConfig::for_faults(1).unwrap(), initial_test_balances(), 64, 8, 8);
        assert_ne!(
            c1.consensus_keys[0].public_key().merkle_root,
            c2.consensus_keys[0].public_key().merkle_root,
            "H-23: BftCluster::new MUST derive unique OS-CSPRNG consensus keys, never hardcoded seeds"
        );

        // H-25(1): Multi-view change MUST preserve `locked_prepare_qc` across consecutive view changes
        // (view 0 -> view 1 -> view 2) so a lone locked validator transfers its lock to unlocked peers
        // even across multiple consecutive offline leaders!
        let mut cluster = c1;
        let tx = BinaryTx {
            sender_id: 1,
            recipient_id: 2,
            amount: 250,
            nonce: 1,
            page_id: 1,
        };
        let online_all = vec![0u32, 1, 2, 3];
        let leader = cluster.config.leader_for(1, 0);
        let (block_b, pp_frames, mut prep_frames) = cluster.validators[leader as usize]
            .leader_propose(vec![tx], &online_all)
            .unwrap();
        for f in &pp_frames {
            if f.to == 1 {
                prep_frames.extend(
                    on_pre_prepare_auth_test(&mut cluster, 1, f, block_b.clone(), &online_all)
                        .unwrap(),
                );
            }
        }
        let (prep_hdr, prep_qc) = cluster
            .build_transferable_prepare_qc(&block_b, &[0, 1, 2])
            .unwrap();
        cluster.validators[1].locked_view = Some(0);
        cluster.validators[1].locked_block_tag = Some(block_b.block_tag);
        cluster.validators[1].locked_content_digest = Some(block_b.content_digest());
        cluster.validators[1].attach_locked_prepare_qc(prep_hdr, prep_qc);
        cluster.validators[0].online = false;

        // First view change (0 -> 1): V2 adopts lock AND preserves `locked_prepare_qc`!
        cluster.execute_view_change(1).unwrap();
        assert!(
            cluster.validators[2].locked_prepare_qc().is_some(),
            "H-25: try_complete_view_change MUST preserve verified locked_prepare_qc on adopters"
        );
        // Now V1 goes offline too, V0 comes back online unlocked; second view change (1 -> 2)
        // MUST transfer the preserved `locked_prepare_qc` from V2 to V0!
        cluster.validators[1].online = false;
        cluster.validators[0].online = true;
        cluster.validators[0].current_view = 1;
        cluster.validators[0].locked_view = None;
        cluster.validators[0].locked_block_tag = None;
        cluster.validators[0].locked_content_digest = None;
        cluster.validators[0].locked_prepare_qc = None;
        cluster.validators[3].locked_prepare_qc = None;
        cluster.execute_view_change(2).unwrap();
        assert_eq!(
            cluster.validators[0].locked_content_digest,
            Some(block_b.content_digest()),
            "H-25: multi-view change MUST transfer preserved locked_prepare_qc across view 1 -> 2"
        );
        assert!(cluster.validators[0].locked_prepare_qc().is_some());

        // Finalize block 1 on {0, 2, 3} while V1 is offline, then sync V1 from quorum and verify
        // V1's stale height-1 `locked_prepare_qc` is cleared on sync!
        propose_auth_test_batch(&mut cluster, vec![tx]).unwrap();
        assert!(cluster.validators[1].locked_prepare_qc().is_some());
        cluster.validators[1].online = true;
        let synced = cluster.sync_validator_from_quorum(1).unwrap();
        assert_eq!(synced, 1);
        assert!(
            cluster.validators[1].locked_prepare_qc().is_none(),
            "H-25: sync_validator_from_quorum MUST clear stale locked_prepare_qc"
        );
    }

    #[test]
    fn test_m18_m19_byzantine_sync_height_and_unauth_pre_prepare_zero_tx_auth_burn() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        // M-18: On N = 7 (f = 2, quorum = 5), 1 Byzantine peer claiming height = u64::MAX AND
        // 1 peer with an exhausted OTP deck MUST NOT break sync_validator_from_quorum!
        let mut balances = BTreeMap::new();
        balances.insert(1, 10_000);
        balances.insert(2, 0);
        let mut cluster = BftCluster::new(BftConfig::for_faults(2).unwrap(), balances, 64, 8, 4);
        cluster.set_online(6, false).unwrap();
        let tx = BinaryTx {
            sender_id: 1,
            recipient_id: 2,
            amount: 50,
            nonce: 1,
            page_id: 1,
        };
        propose_auth_test_batch(&mut cluster, vec![tx]).unwrap();
        // Byzantine peer V0 lies about its height (u64::MAX), and V5 has exhausted outbound deck to V6.
        cluster.validators[0].ledger.height = u64::MAX;
        if let Some(deck) = cluster.validators[5].outbound_links.get_mut(&6) {
            deck.slots.clear();
        }
        // V1..V4 (4 peers) + V0 (still has committed_blocks[1]) = 5 >= quorum(5) healthy attestations!
        let synced = cluster.sync_validator_from_quorum(6).unwrap();
        assert_eq!(synced, 1, "M-18: quorum sync must ignore <= f bogus heights and exhausted decks");
        assert_eq!(cluster.validators[6].ledger.height, 1);

        // M-19: Unauthenticated forged WireFrame into on_pre_prepare_authenticated MUST reject
        // BEFORE invoking TxAuthVerifier (zero one-time USS share burn!).
        struct CountingVerifier(AtomicUsize);
        impl TxAuthVerifier for CountingVerifier {
            fn verify_tx_auth(
                &self,
                _tx_bytes: &[u8],
                _sender_pk: &[u8],
                _sig_proof: &[u8],
            ) -> Result<Digest32, String> {
                self.0.fetch_add(1, Ordering::SeqCst);
                Ok([0xAA; 32])
            }
        }
        let mut b2 = BTreeMap::new();
        b2.insert(1, 10_000);
        b2.insert(2, 0);
        let mut c4 = BftCluster::new(BftConfig::for_faults(1).unwrap(), b2, 32, 4, 4);
        for v in &mut c4.validators {
            v.ledger.register_account_pubkey(1, vec![0x01; 32]);
        }
        let online_all = vec![0u32, 1, 2, 3];
        let leader = c4.config.leader_for(1, 0);
        let (block, pp_frames, _) = c4.validators[leader as usize]
            .leader_propose(vec![tx], &online_all)
            .unwrap();
        let target = (leader + 1) % 4;
        let mut forged_frame = pp_frames.into_iter().find(|f| f.to == target).unwrap();
        forged_frame.tag[0] ^= 0xFF; // Tamper pairwise leader WireFrame MAC!
        let counter = CountingVerifier(AtomicUsize::new(0));
        let pk = [0x01u8; 32];
        let sig = [0x02u8; 32];
        let res = c4.validators[target as usize].on_pre_prepare_authenticated(
            &forged_frame,
            block,
            &[(&pk[..], &sig[..])],
            &counter,
            &BTreeSet::new(),
            &online_all,
        );
        assert!(res.is_err());
        assert_eq!(
            counter.0.load(Ordering::SeqCst),
            0,
            "M-19: forged leader WireFrame MUST NOT invoke TxAuthVerifier or burn USS shares"
        );
    }

    #[test]
    fn test_high14_and_med03_unauthenticated_entrypoints_rejected_and_standalone_prepare_qc() {
        // HIGH-14: Public `propose_and_finalize_batch` and `on_pre_prepare` MUST fail closed on
        // non-empty unauthenticated BinaryTx batches!
        let mut cluster = BftCluster::new(BftConfig::default(), initial_test_balances(), 64, 8, 8);
        let tx = BinaryTx::new(0, 1, 5_000, 1, 1);
        assert!(matches!(
            cluster.propose_and_finalize_batch(vec![tx]),
            Err(BftError::InvalidTransaction { index: 0, .. })
        ));
        let online = vec![0u32, 1, 2, 3];
        let leader = cluster.config.leader_for(1, 0);
        let (block, pp_frames, _) = cluster.validators[leader as usize]
            .leader_propose(vec![tx], &online)
            .unwrap();
        let f_target = pp_frames.iter().find(|f| f.to != leader).unwrap();
        assert!(matches!(
            cluster.validators[f_target.to as usize].on_pre_prepare(f_target, block.clone(), &online),
            Err(BftError::InvalidTransaction { index: 0, .. })
        ));

        // MED-03: Standalone `BftValidator::try_enter_commit` MUST automatically mint and attach
        // `locked_prepare_qc` once >= 2f + 1 Prepare signatures are received via
        // `on_prepare_qc_signature`, preventing ViewChange lock-transfer deadlock under f faults!
        let mut cluster2 = BftCluster::new(BftConfig::default(), initial_test_balances(), 64, 8, 8);
        let leader2 = cluster2.config.leader_for(1, 0);
        let (block2, pp2, mut prep2) = cluster2.validators[leader2 as usize]
            .leader_propose(vec![tx], &online)
            .unwrap();
        for f in &pp2 {
            prep2.extend(
                on_pre_prepare_auth_test(&mut cluster2, f.to as usize, f, block2.clone(), &online)
                    .unwrap(),
            );
        }
        for f in &prep2 {
            let _ = cluster2.validators[f.to as usize].on_prepare_frame(f);
        }
        // Distribute 3 (= 2f + 1) genuine Prepare QC signatures to standalone V0.
        let sigs: Vec<_> = [0usize, 1, 2]
            .iter()
            .map(|&i| BftValidator::sign_prepare_qc_vote(&block2, &cluster2.consensus_keys[i]).unwrap())
            .collect();
        for sig in sigs {
            cluster2.validators[0]
                .on_prepare_qc_signature(&block2, sig, &cluster2.consensus_auth)
                .unwrap();
        }
        assert!(cluster2.validators[0].locked_prepare_qc().is_none());
        let _ = cluster2.validators[0].try_enter_commit(&online).unwrap();
        assert!(
            cluster2.validators[0].locked_prepare_qc().is_some(),
            "MED-03: standalone try_enter_commit MUST automatically build locked_prepare_qc"
        );
    }

    #[test]
    fn test_r9_h11_m16_prepare_qc_auth_and_view_change_bounds() {
        let mut cluster = BftCluster::new(BftConfig::default(), initial_test_balances(), 64, 8, 8);
        let online = vec![0u32, 1, 2, 3];
        let leader = cluster.config.leader_for(1, 0);
        let (block, pp, mut prep) = cluster.validators[leader as usize]
            .leader_propose(Vec::new(), &online)
            .unwrap();
        for f in &pp {
            prep.extend(
                cluster.validators[f.to as usize]
                    .on_pre_prepare(f, block.clone(), &online)
                    .unwrap(),
            );
        }
        for f in &prep {
            let _ = cluster.validators[f.to as usize].on_prepare_frame(f);
        }

        // H-11: Byzantine peer spoofs a fake block with identical `block_tag` & `prev_tag`
        // but different `txs` (different `header_hash`), signed with its own key, and submits it
        // BEFORE honest sigs. It MUST NOT poison the honest block's Prepare QC bucket!
        let mut spoofed_block = block.clone();
        spoofed_block.txs.push(BinaryTx {
            sender_id: 1,
            recipient_id: 2,
            amount: 1,
            page_id: 0,
            nonce: 0,
        });
        let spoof_sig = BftValidator::sign_prepare_qc_vote(
            &spoofed_block,
            &cluster.consensus_keys[3],
        )
        .unwrap();
        cluster.validators[0]
            .on_prepare_qc_signature(&spoofed_block, spoof_sig, &cluster.consensus_auth)
            .unwrap();

        // Wrong prev_tag MUST be rejected immediately before keying.
        let mut bad_prev_block = block.clone();
        bad_prev_block.prev_tag[0] ^= 0xFF;
        let bad_prev_sig = BftValidator::sign_prepare_qc_vote(
            &bad_prev_block,
            &cluster.consensus_keys[2],
        )
        .unwrap();
        assert!(cluster.validators[0]
            .on_prepare_qc_signature(&bad_prev_block, bad_prev_sig, &cluster.consensus_auth)
            .is_err());

        // Equivocating voter 3 attempting to ALSO sign the honest block MUST be rejected.
        let equiv_sig3 = BftValidator::sign_prepare_qc_vote(
            &block,
            &cluster.consensus_keys[3],
        )
        .unwrap();
        assert!(cluster.validators[0]
            .on_prepare_qc_signature(&block, equiv_sig3, &cluster.consensus_auth)
            .is_err());

        // Honest quorum {0, 1, 2} signing the genuine `block` still succeeds cleanly!
        for i in [0usize, 1, 2] {
            let sig = BftValidator::sign_prepare_qc_vote(&block, &cluster.consensus_keys[i])
                .unwrap();
            cluster.validators[0]
                .on_prepare_qc_signature(&block, sig, &cluster.consensus_auth)
                .unwrap();
        }
        let _ = cluster.validators[0].try_enter_commit(&online).unwrap();
        let (locked_hdr, locked_qc) = cluster.validators[0]
            .locked_prepare_qc()
            .expect("H-11: honest Prepare QC must not be poisoned by spoofed block_tag")
            .clone();
        assert_eq!(locked_hdr.tx_root, block.content_digest());

        // M-16: ViewChange lookahead beyond MAX_VIEW_CHANGE_LOOKAHEAD MUST be rejected,
        // and replaying the exact same certified lock MUST deduplicate (not push duplicates)!
        let far_view = cluster.validators[1].current_view + MAX_VIEW_CHANGE_LOOKAHEAD + 1;
        let mut derived_tag = [0u8; 16];
        derived_tag.copy_from_slice(&locked_hdr.header_hash()[..16]);
        assert!(cluster.validators[1]
            .on_certified_view_change_lock(
                far_view,
                derived_tag,
                Some(locked_hdr.tx_root),
                &locked_hdr,
                &locked_qc,
                &cluster.consensus_auth,
            )
            .is_err());
        let valid_target = cluster.validators[1].current_view + 1;
        for _ in 0..32 {
            cluster.validators[1]
                .on_certified_view_change_lock(
                    valid_target,
                    derived_tag,
                    Some(locked_hdr.tx_root),
                    &locked_hdr,
                    &locked_qc,
                    &cluster.consensus_auth,
                )
                .unwrap();
        }
        assert_eq!(
            cluster.validators[1]
                .round
                .certified_view_change_locks
                .get(&valid_target)
                .map(|m| m.len()),
            Some(1),
            "M-16: duplicate Prepare QC replays must deduplicate by header_hash"
        );
    }

    #[test]
    fn test_h10_m03_m04_m05_bft_view_change_and_key_rotation_hardening() {
        // 1. H-10: Flooding 10 stale historical Prepare QCs (views 0..9) into target_view = 11
        // MUST NOT saturate the cache or reject the strictly higher-view QC_10!
        let make_cluster = |max_h: u64, max_v: u64| {
            let mut init = BTreeMap::new();
            for i in 0..4u32 {
                init.insert(i, 10_000u64);
            }
            BftCluster::new(BftConfig::new(4, 64).unwrap(), init, 128, max_h, max_v)
        };
        let mut cluster = make_cluster(16, 16);
        cluster.ensure_epoch_keys_provisioned(1, 0);
        cluster.ensure_epoch_keys_provisioned(1, 4);
        cluster.ensure_epoch_keys_provisioned(1, 8);
        let target_view = 11u64;
        for v in 0..=10u64 {
            let leader = cluster.config.leader_for(1, v);
            let dummy_block = TxBatchBlock {
                height: 1,
                view: v,
                leader_id: leader,
                prev_tag: GENESIS_TAG,
                txs: Vec::new(),
                block_tag: [v as u8 + 1; 16],
            };
            let (hdr, qc) = cluster
                .build_transferable_prepare_qc(&dummy_block, &[0, 1, 2])
                .expect("build Prepare QC");
            let mut derived_tag = [0u8; 16];
            derived_tag.copy_from_slice(&hdr.header_hash()[..16]);
            cluster.validators[2]
                .on_certified_view_change_lock(
                    target_view,
                    derived_tag,
                    Some(hdr.tx_root),
                    &hdr,
                    &qc,
                    &cluster.consensus_auth,
                )
                .expect("H-10: higher-view Prepare QC must NEVER be rejected by stale QC flood");
        }
        // Cache retains strictly 1 entry (the highest-view QC_10)!
        let retained = cluster.validators[2]
            .round
            .certified_view_change_locks
            .get(&target_view)
            .expect("retained QC");
        assert_eq!(retained.len(), 1);
        assert_eq!(retained.values().next().unwrap().1.view, 10);

        // Replaying stale QC_0 after QC_10 is ignored without overwriting QC_10.
        let stale_block = TxBatchBlock {
            height: 1,
            view: 0,
            leader_id: cluster.config.leader_for(1, 0),
            prev_tag: GENESIS_TAG,
            txs: Vec::new(),
            block_tag: [0x01; 16],
        };
        let (stale_hdr, stale_qc) = cluster
            .build_transferable_prepare_qc(&stale_block, &[0, 1, 2])
            .unwrap();
        let mut stale_tag = [0u8; 16];
        stale_tag.copy_from_slice(&stale_hdr.header_hash()[..16]);
        cluster.validators[2]
            .on_certified_view_change_lock(
                target_view,
                stale_tag,
                Some(stale_hdr.tx_root),
                &stale_hdr,
                &stale_qc,
                &cluster.consensus_auth,
            )
            .unwrap();
        assert_eq!(
            cluster.validators[2]
                .round
                .certified_view_change_locks
                .get(&target_view)
                .unwrap()
                .values()
                .next()
                .unwrap()
                .1
                .view,
            10
        );

        // 2. M-03: Once `start_view_change(1)` is called in view 0, `leader_propose`,
        // `on_pre_prepare`, and `try_enter_commit` in frozen view 0 MUST be rejected!
        let mut c_m03 = make_cluster(8, 8);
        let online = vec![0u32, 1, 2, 3];
        let leader0 = c_m03.config.leader_for(1, 0);
        let _ = c_m03.validators[leader0 as usize]
            .start_view_change(1, &online)
            .unwrap();
        assert!(
            c_m03.validators[leader0 as usize]
                .leader_propose(Vec::new(), &online)
                .is_err(),
            "M-03: leader_propose MUST fail in old view after start_view_change"
        );
        // After completing ViewChange to view 1, the new view is active again.
        let mut c_m03_b = make_cluster(8, 8);
        let leader_b = c_m03_b.config.leader_for(1, 0);
        let follower_b = (leader_b + 1) % 4;
        let (blk0, pp_frames, prep_frames) = c_m03_b.validators[leader_b as usize]
            .leader_propose(Vec::new(), &online)
            .unwrap();
        let pp_for_f = pp_frames.iter().find(|f| f.to == follower_b).unwrap();
        let _ = c_m03_b.validators[follower_b as usize]
            .start_view_change(1, &online)
            .unwrap();
        assert!(
            c_m03_b.validators[follower_b as usize]
                .on_pre_prepare(pp_for_f, blk0.clone(), &online)
                .is_err(),
            "M-03: on_pre_prepare MUST fail in old view after start_view_change"
        );
        // Also verify try_enter_commit fails if Prepare quorum existed before start_view_change.
        for f in &prep_frames {
            if f.to == leader_b {
                let _ = c_m03_b.validators[leader_b as usize].on_prepare_frame(f);
            }
        }
        let _ = c_m03_b.validators[leader_b as usize]
            .start_view_change(1, &online)
            .unwrap();
        assert!(
            c_m03_b.validators[leader_b as usize]
                .try_enter_commit(&online)
                .is_err(),
            "M-03: try_enter_commit MUST fail in old view after start_view_change"
        );

        // 3. M-04: Direct locker (locked_block_tag = CW block_tag) + QC-inherited locker
        // (locked_block_tag = header_hash[..16]) sharing the same (locked_view, content_digest)
        // MUST coalesce into a single >= f + 1 (2) pairwise ViewChange tally!
        let mut c_m04 = make_cluster(8, 8);
        let shared_digest = [0x42u8; 32];
        c_m04.validators[0].locked_view = Some(0);
        c_m04.validators[0].locked_block_tag = Some([0xAAu8; 16]); // direct CW seal tag
        c_m04.validators[0].locked_content_digest = Some(shared_digest);
        c_m04.validators[1].locked_view = Some(0);
        c_m04.validators[1].locked_block_tag = Some([0xBBu8; 16]); // QC header_hash[..16]
        c_m04.validators[1].locked_content_digest = Some(shared_digest);
        c_m04.validators[2].locked_view = None;
        c_m04.validators[2].locked_block_tag = None;
        c_m04.validators[2].locked_content_digest = None;
        c_m04.execute_view_change(1).unwrap();
        assert_eq!(c_m04.validators[2].locked_view, Some(0));
        assert_eq!(
            c_m04.validators[2].locked_content_digest,
            Some(shared_digest),
            "M-04: direct locker and QC-inherited locker MUST tally together by (view, content_digest)"
        );

        // 4. M-05: Rotating consensus_keys before exhaustion keeps build_transferable_prepare_qc
        // alive indefinitely across > 256 blocks!
        let mut c_m05 = make_cluster(8, 8);
        let old_root_0 = c_m05.consensus_keys[0].public_key().merkle_root;
        // Fast-forward leaf index to within 5 signatures of exhaustion (well below MIN_CONSENSUS_OTS_REMAINING).
        let near_end = (1u32 << BFT_CONSENSUS_WOTS_HEIGHT) - 5;
        for k in &mut c_m05.consensus_keys {
            k.advance_next_leaf_to(near_end);
        }
        c_m05.ensure_epoch_keys_provisioned(1, 0);
        assert_ne!(
            c_m05.consensus_keys[0].public_key().merkle_root, old_root_0,
            "M-05: ensure_epoch_keys_provisioned MUST rotate near-exhausted consensus_keys"
        );
        assert!(
            c_m05.consensus_keys[0].remaining_signatures() >= (1u32 << BFT_CONSENSUS_WOTS_HEIGHT),
            "M-05: rotated consensus key must have full fresh leaf budget"
        );
        // Verify rotated keys produce valid transferable Prepare QCs against updated consensus_auth!
        let blk = TxBatchBlock {
            height: 1,
            view: 0,
            leader_id: c_m05.config.leader_for(1, 0),
            prev_tag: GENESIS_TAG,
            txs: Vec::new(),
            block_tag: [0x55; 16],
        };
        let (hdr, qc) = c_m05
            .build_transferable_prepare_qc(&blk, &[0, 1, 2])
            .expect("M-05: rotated consensus_keys must mint transferable Prepare QC");
        let comm: BTreeSet<u64> = (0..4u64).collect();
        qc.verify(&hdr, 3, Some(&comm), &BTreeSet::new(), c_m05.consensus_auth())
            .expect("M-05: Prepare QC from rotated keys must verify against consensus_auth");
    }

    #[test]
    fn test_r11_m01_m02_l01_future_vc_preserved_offline_lock_key_rotation_and_qc_binding() {
        let mut init = BTreeMap::new();
        for i in 0..4u32 {
            init.insert(i, 10_000u64);
        }
        let mut cluster = BftCluster::new(BftConfig::new(4, 64).unwrap(), init, 128, 16, 16);
        let all = [0u32, 1, 2, 3];

        // M-01: Validator 0 times out to view 2 and buffers view-2 ViewChange frames from peers 1 & 2,
        // then completes view 1. Buffered view-2 ViewChange votes MUST survive clear_for_view(1)
        // so try_complete_view_change(2) succeeds without needing to replay consumed OTP slots!
        let vc1_frames_1 = cluster.validators[1].start_view_change(1, &all).unwrap();
        let vc1_frames_2 = cluster.validators[2].start_view_change(1, &all).unwrap();
        let vc1_frames_0 = cluster.validators[0].start_view_change(1, &all).unwrap();
        let _ = vc1_frames_0;
        let _ = cluster.validators[0].start_view_change(2, &all).unwrap();
        let vc2_frames_1 = cluster.validators[1].start_view_change(2, &all).unwrap();
        let vc2_frames_2 = cluster.validators[2].start_view_change(2, &all).unwrap();
        for f in vc1_frames_1
            .iter()
            .chain(vc1_frames_2.iter())
            .chain(vc2_frames_1.iter())
            .chain(vc2_frames_2.iter())
        {
            if f.to == 0 {
                cluster.validators[0].on_view_change_frame(f).unwrap();
            }
        }
        cluster.validators[0]
            .try_complete_view_change(1)
            .expect("view 1 completes");
        cluster.validators[0]
            .try_complete_view_change(2)
            .expect("M-01: buffered future-view (v=2) ViewChange votes MUST survive view-1 transition");
        assert_eq!(cluster.validators[0].current_view, 2);

        // M-02: Offline validator holding an active locked_prepare_qc MUST block consensus key
        // rotation in ensure_epoch_keys_provisioned so its Prepare QC stays verifiable on rejoin!
        let mut c2 = BftCluster::new(BftConfig::new(4, 64).unwrap(), BTreeMap::new(), 128, 16, 16);
        let blk = TxBatchBlock {
            height: 1,
            view: 0,
            leader_id: c2.config.leader_for(1, 0),
            prev_tag: GENESIS_TAG,
            txs: Vec::new(),
            block_tag: [0x33; 16],
        };
        let (locked_hdr, locked_qc) = c2.build_transferable_prepare_qc(&blk, &[0, 1, 2]).unwrap();
        c2.validators[3].attach_locked_prepare_qc(locked_hdr.clone(), locked_qc.clone());
        c2.validators[3].online = false;

        let old_root_0 = c2.consensus_keys[0].public_key().merkle_root;
        let near_end = (1u32 << BFT_CONSENSUS_WOTS_HEIGHT) - 5;
        for k in &mut c2.consensus_keys {
            k.advance_next_leaf_to(near_end);
        }
        c2.ensure_epoch_keys_provisioned(1, 1);
        assert_eq!(
            c2.consensus_keys[0].public_key().merkle_root, old_root_0,
            "M-02: MUST NOT rotate consensus_keys while offline validator holds locked_prepare_qc"
        );
        // When validator 3 comes back online, its Prepare QC still verifies!
        c2.validators[3].online = true;
        let mut derived_tag = [0u8; 16];
        derived_tag.copy_from_slice(&locked_hdr.header_hash()[..16]);
        c2.validators[0]
            .on_certified_view_change_lock(
                1,
                derived_tag,
                Some(locked_hdr.tx_root),
                &locked_hdr,
                &locked_qc,
                &c2.consensus_auth,
            )
            .expect("M-02: returning offline validator's locked_prepare_qc MUST still verify");

        // L-01: on_certified_view_change_lock MUST reject non-zero shard_id, non-zero epoch,
        // wrong proposer_id, and non-zero prev_header_hash[16..]!
        let sign_bad = |hdr: &crate::safety_finality::BlockHeader, cl: &BftCluster| {
            let msg = hdr.vote_sign_bytes(VotePhase::Prepare);
            let sigs = (0..3usize)
                .map(|i| cl.consensus_keys[i].sign_message(&msg))
                .collect();
            let qc = QuorumCertificate {
                height: hdr.height,
                view: hdr.view,
                phase: VotePhase::Prepare,
                header_hash: hdr.header_hash(),
                signatures: sigs,
            };
            let mut tag = [0u8; 16];
            tag.copy_from_slice(&hdr.header_hash()[..16]);
            (tag, qc)
        };
        let mut bad_shard = locked_hdr.clone();
        bad_shard.shard_id = 1;
        let (t1, q1) = sign_bad(&bad_shard, &c2);
        assert!(c2.validators[1]
            .on_certified_view_change_lock(1, t1, Some(bad_shard.tx_root), &bad_shard, &q1, &c2.consensus_auth)
            .is_err());

        let mut bad_epoch = locked_hdr.clone();
        bad_epoch.epoch = 1;
        let (t2, q2) = sign_bad(&bad_epoch, &c2);
        assert!(c2.validators[1]
            .on_certified_view_change_lock(1, t2, Some(bad_epoch.tx_root), &bad_epoch, &q2, &c2.consensus_auth)
            .is_err());

        let mut bad_proposer = locked_hdr.clone();
        bad_proposer.proposer_id = (bad_proposer.proposer_id + 1) % 4;
        let (t3, q3) = sign_bad(&bad_proposer, &c2);
        assert!(c2.validators[1]
            .on_certified_view_change_lock(1, t3, Some(bad_proposer.tx_root), &bad_proposer, &q3, &c2.consensus_auth)
            .is_err());

        let mut bad_prev_tail = locked_hdr;
        bad_prev_tail.prev_header_hash[16] = 0xAA;
        let (t4, q4) = sign_bad(&bad_prev_tail, &c2);
        assert!(c2.validators[1]
            .on_certified_view_change_lock(1, t4, Some(bad_prev_tail.tx_root), &bad_prev_tail, &q4, &c2.consensus_auth)
            .is_err());
    }

    #[test]
    fn test_r12_m02_offline_locked_validator_does_not_halt_wots_key_rotation() {
        let mut init = BTreeMap::new();
        for i in 0..4u32 {
            init.insert(i, 10_000u64);
        }
        let mut cluster = BftCluster::new(BftConfig::new(4, 64).unwrap(), init, 128, 16, 16);
        let blk1 = TxBatchBlock {
            height: 1,
            view: 0,
            leader_id: 0,
            prev_tag: [0u8; 16],
            txs: Vec::new(),
            block_tag: [0x11u8; 16],
        };
        let (prep_hdr, prep_qc) = cluster
            .build_transferable_prepare_qc(&blk1, &[0, 1, 2, 3])
            .expect("initial Prepare QC must build");
        // Validator 3 acquires locked_prepare_qc at height 1 and goes permanently offline!
        cluster.validators[3].attach_locked_prepare_qc(prep_hdr, prep_qc);
        cluster.set_online(3, false).unwrap();

        // Burn online validators' consensus WOTS+ keys below MIN_CONSENSUS_OTS_REMAINING.
        let dummy_msg = b"burn-leaf";
        for vid in 0..3usize {
            while cluster.consensus_keys[vid].remaining_signatures() >= MIN_CONSENSUS_OTS_REMAINING {
                let _ = cluster.consensus_keys[vid].try_sign_message(dummy_msg).unwrap();
            }
        }
        assert!(cluster.consensus_keys[0].remaining_signatures() < MIN_CONSENSUS_OTS_REMAINING);

        // At height 1 (mid-height, hdr.height == height), rotation MUST still defer so active lock
        // at height 1 stays verifiable!
        cluster.ensure_epoch_keys_provisioned(1, 1);
        assert!(
            cluster.consensus_keys[0].remaining_signatures() < MIN_CONSENSUS_OTS_REMAINING,
            "mid-height active lock at height 1 must defer rotation"
        );

        // Once finalized past height 1 (height = 2 > hdr.height = 1), stale offline lock MUST NOT
        // block WOTS+ consensus key rotation!
        cluster.ensure_epoch_keys_provisioned(2, 0);
        for vid in 0..3usize {
            assert!(
                cluster.consensus_keys[vid].remaining_signatures() >= MIN_CONSENSUS_OTS_REMAINING,
                "R12 M-02: online validator {vid} WOTS+ key must rotate despite stale offline lock at height 1"
            );
        }
        let blk2 = TxBatchBlock {
            height: 2,
            view: 0,
            leader_id: 1,
            prev_tag: [1u8; 16],
            txs: Vec::new(),
            block_tag: [0x22u8; 16],
        };
        assert!(
            cluster.build_transferable_prepare_qc(&blk2, &[0, 1, 2]).is_some(),
            "R12 M-02: transferable Prepare QC must remain available after rotation"
        );
    }

    #[test]
    fn test_r14_h09_m05_hybrid_dual_prepare_qc_view_change_and_bounded_equivocation_log() {
        // 1. H-09: Under Hybrid-Dual mode (`require_hybrid_dual = true`, ZERO local IT shares),
        //    `on_prepare_qc_signature` and `on_certified_view_change_lock` MUST verify transferable
        //    pure-WOTS+ Prepare QC signatures (`uss_tag: None`) without deadlocking ViewChange!
        let mut init = BTreeMap::new();
        for i in 0..4u32 {
            init.insert(i, 1_000);
        }
        let mut cluster = BftCluster::new(BftConfig::new(4, 32).unwrap(), init, 128, 32, 8);
        cluster.consensus_auth.require_hybrid_dual = true;

        let blk = TxBatchBlock {
            height: 1,
            view: 0,
            leader_id: cluster.validators[0].config.leader_for(1, 0),
            prev_tag: cluster.validators[0].ledger.tip_tag,
            txs: Vec::new(),
            block_tag: [0x55; 16],
        };
        for voter in 0..3usize {
            let sig = BftValidator::sign_prepare_qc_vote(&blk, &cluster.consensus_keys[voter])
                .expect("sign transferable Prepare QC vote");
            assert!(sig.uss_tag.is_none());
            cluster.validators[0]
                .on_prepare_qc_signature(&blk, sig, &cluster.consensus_auth)
                .expect("H-09: on_prepare_qc_signature MUST succeed in Hybrid-Dual mode");
        }
        let (prep_hdr, prep_qc) = cluster
            .build_transferable_prepare_qc(&blk, &[0, 1, 2])
            .expect("H-09: build_transferable_prepare_qc must succeed");
        let mut derived_tag = [0u8; 16];
        derived_tag.copy_from_slice(&prep_hdr.header_hash()[..16]);
        cluster.validators[3]
            .on_certified_view_change_lock(
                1,
                derived_tag,
                Some(prep_hdr.tx_root),
                &prep_hdr,
                &prep_qc,
                &cluster.consensus_auth,
            )
            .expect("H-09: on_certified_view_change_lock MUST succeed in Hybrid-Dual mode");

        // 2. M-05: detected_equivocations MUST deduplicate by `(validator_id, height, view, phase)`
        //    AND stay strictly bounded to `<= 1_024` across unbounded rounds/views!
        let v = &mut cluster.validators[0];
        for i in 0..5u8 {
            v.record_detected_equivocation(BftEquivocationRecord {
                validator_id: 1,
                height: 1,
                view: 0,
                phase: VotePhase::Prepare,
                tag_a: [0x11; 16],
                tag_b: [0x20 + i; 16],
            });
        }
        assert_eq!(
            v.detected_equivocations.len(),
            1,
            "M-05: duplicate (validator_id, height, view, phase) equivocations MUST be deduplicated"
        );
        for h in 2..1_200u64 {
            v.record_detected_equivocation(BftEquivocationRecord {
                validator_id: 1,
                height: h,
                view: 0,
                phase: VotePhase::Commit,
                tag_a: [0xAA; 16],
                tag_b: [0xBB; 16],
            });
        }
        assert_eq!(
            v.detected_equivocations.len(),
            1_024,
            "M-05: detected_equivocations MUST be FIFO-capped at 1,024 entries"
        );
        assert_eq!(
            v.detected_equivocations.last().unwrap().height,
            1_199,
            "M-05: FIFO eviction MUST retain newest equivocation records"
        );
    }

    #[test]
    fn test_r15_high06_high07_mandatory_transferable_prepare_and_commit_qcs_prevent_liveness_deadlock()
    {
        // =========================================================================
        // R15-HIGH-06: Byzantine validator V0 delivers pairwise OTP Prepare frames
        // ONLY to honest V1 and WITHHOLDS its WOTS+ Prepare QC signature, then goes
        // silent. V1 MUST NOT enter Commit or acquire a non-transferable lock!
        // =========================================================================
        let config = BftConfig::default(); // N=4, f=1, quorum=3
        let mut cluster = BftCluster::new(config, initial_test_balances(), 128, 16, 8);
        let online = cluster.online_ids();

        // Height 1, View 0: leader = 1 (honest V1).
        let batch_a = vec![BinaryTx::new(0, 1, 7_000, 1, 1)];
        let (block_a, pp_frames, mut prep_frames) = cluster.validators[1]
            .leader_propose(batch_a.clone(), &online)
            .unwrap();
        for f in &pp_frames {
            let fp =
                on_pre_prepare_auth_test(&mut cluster, f.to as usize, f, block_a.clone(), &online)
                    .unwrap();
            prep_frames.extend(fp);
        }
        // Deliver pairwise Prepare frames from {V0, V1, V2} ONLY to V1 (3 >= quorum),
        // while withholding V0's WOTS+ Prepare QC signature from V1 (only V1 and V2 sign).
        for f in &prep_frames {
            if f.to == 1 && (f.from == 0 || f.from == 2) {
                cluster.validators[1].on_prepare_frame(f).unwrap();
            }
        }
        for &voter in &[1usize, 2usize] {
            let sig = BftValidator::sign_prepare_qc_vote(&block_a, &cluster.consensus_keys[voter])
                .unwrap();
            cluster.validators[1]
                .on_prepare_qc_signature(&block_a, sig, &cluster.consensus_auth)
                .unwrap();
        }

        // R15-HIGH-06: V1 has 3 pairwise Prepares but only 2 Prepare QC signatures (< 3).
        // `try_enter_commit` MUST fail closed and leave V1 completely UNLOCKED!
        let err = cluster.validators[1]
            .try_enter_commit(&online)
            .expect_err("HIGH-06: must refuse to lock without >= 2f+1 transferable Prepare QC sigs");
        assert!(matches!(
            err,
            BftError::QuorumNotReached {
                phase: "PrepareQC",
                max_votes: 2,
                quorum: 3,
                ..
            }
        ));
        assert_eq!(cluster.validators[1].locked_view, None);
        assert_eq!(cluster.validators[1].locked_block_tag, None);
        assert!(cluster.validators[1].locked_prepare_qc.is_none());

        // Now Byzantine V0 goes offline permanently. Because V1 never acquired an un-transferable
        // lock, honest survivors {V1, V2, V3} cleanly view-change to view 1 and finalize!
        cluster.set_online(0, false).unwrap();
        cluster.execute_view_change(1).unwrap();
        let batch_honest = vec![BinaryTx::new(0, 2, 9_000, 2, 2)];
        let cert1 = propose_auth_test_batch(&mut cluster, batch_honest).unwrap();
        assert_eq!(cert1.height, 1);
        assert_eq!(cert1.view, 1);
        assert!(
            cert1.qc.is_some(),
            "HIGH-07: finalized BlockCertificate MUST embed a transferable Commit QC"
        );
        assert_eq!(cert1.qc.as_ref().unwrap().phase, VotePhase::Commit);

        // =========================================================================
        // R15-HIGH-07: Asymmetric Commit Finalization Attack.
        // Byzantine V0 participates through Prepare + Commit QC ONLY toward honest V1,
        // so ONLY V1 finalizes height 1 (while V2 and V3 remain at height 0), and then
        // V0 goes permanently offline!
        // Because V1's certificate embeds a transferable WOTS+ Commit QC, V2 and V3 catch
        // up directly from V1 alone via `sync_validator_from_quorum` and continue to height 2!
        // =========================================================================
        let mut cluster2 = BftCluster::new(config, initial_test_balances(), 128, 16, 8);
        let online2 = cluster2.online_ids();
        let tx_h1 = vec![BinaryTx::new(0, 3, 15_000, 1, 1)];
        let (blk1, pp1, mut prep1) = cluster2.validators[1]
            .leader_propose(tx_h1.clone(), &online2)
            .unwrap();
        for f in &pp1 {
            let fp =
                on_pre_prepare_auth_test(&mut cluster2, f.to as usize, f, blk1.clone(), &online2)
                    .unwrap();
            prep1.extend(fp);
        }
        for f in &prep1 {
            cluster2.validators[f.to as usize]
                .on_prepare_frame(f)
                .unwrap();
        }
        // Deliver Prepare QC votes from {V0, V1, V2} to {V0, V1, V2} so V0, V1, V2 enter Commit.
        let prep_sigs_012: Vec<_> = [0usize, 1, 2]
            .iter()
            .map(|&v| BftValidator::sign_prepare_qc_vote(&blk1, &cluster2.consensus_keys[v]).unwrap())
            .collect();
        for &target in &[0usize, 1, 2] {
            for sig in &prep_sigs_012 {
                cluster2.validators[target]
                    .on_prepare_qc_signature(&blk1, sig.clone(), &cluster2.consensus_auth)
                    .unwrap();
            }
        }
        let mut commit_frames = Vec::new();
        for &vid in &[0u32, 1, 2] {
            commit_frames.extend(
                cluster2.validators[vid as usize]
                    .try_enter_commit(&online2)
                    .unwrap(),
            );
        }
        // Deliver pairwise Commit frames from {V0, V2} ONLY to V1 (V1 already has its own self-vote).
        for f in &commit_frames {
            if f.to == 1 {
                cluster2.validators[1].on_commit_frame(f).unwrap();
            }
        }
        // Deliver Commit QC sigs from {V1, V2} first -> V1 still cannot finalize (2 < 3).
        let c_sig0 = BftValidator::sign_commit_qc_vote(&blk1, &cluster2.consensus_keys[0]).unwrap();
        let c_sig1 = BftValidator::sign_commit_qc_vote(&blk1, &cluster2.consensus_keys[1]).unwrap();
        let c_sig2 = BftValidator::sign_commit_qc_vote(&blk1, &cluster2.consensus_keys[2]).unwrap();
        cluster2.validators[1]
            .on_commit_qc_signature(&blk1, c_sig1, &cluster2.consensus_auth)
            .unwrap();
        cluster2.validators[1]
            .on_commit_qc_signature(&blk1, c_sig2, &cluster2.consensus_auth)
            .unwrap();
        assert!(matches!(
            cluster2.validators[1].try_finalize_commit(),
            Err(BftError::QuorumNotReached {
                phase: "CommitQC",
                max_votes: 2,
                quorum: 3,
                ..
            })
        ));
        // Now V0 delivers its Commit QC sig ONLY to V1 and disappears offline!
        cluster2.validators[1]
            .on_commit_qc_signature(&blk1, c_sig0, &cluster2.consensus_auth)
            .unwrap();
        let v1_cert = cluster2.validators[1].try_finalize_commit().unwrap();
        assert_eq!(v1_cert.height, 1);
        assert!(v1_cert.qc.is_some());
        cluster2.set_online(0, false).unwrap();

        // V1 is at height 1, while V2 and V3 are still at height 0!
        assert_eq!(cluster2.validators[1].ledger.height, 1);
        assert_eq!(cluster2.validators[2].ledger.height, 0);
        assert_eq!(cluster2.validators[3].ledger.height, 0);

        // V2 and V3 catch up cleanly from V1's single transferable Commit QC!
        assert_eq!(cluster2.sync_validator_from_quorum(2).unwrap(), 1);
        assert_eq!(cluster2.sync_validator_from_quorum(3).unwrap(), 1);
        for &vid in &[1usize, 2, 3] {
            assert_eq!(cluster2.validators[vid].ledger.height, 1);
            assert_eq!(cluster2.validators[vid].ledger.balance_of(3), 1_015_000);
        }

        // All 3 honest survivors {V1, V2, V3} immediately produce height 2 with zero deadlock!
        let tx_h2 = vec![BinaryTx::new(3, 4, 5_000, 2, 2)];
        let cert2 = propose_auth_test_batch(&mut cluster2, tx_h2).unwrap();
        assert_eq!(cert2.height, 2);
        assert!(cert2.qc.is_some());
        for &vid in &[1usize, 2, 3] {
            assert_eq!(cluster2.validators[vid].ledger.height, 2);
            assert_eq!(cluster2.validators[vid].ledger.balance_of(4), 1_005_000);
        }
    }

    #[test]
    fn test_r16_crit03_high05_high06_low01_commit_qc_tag_binding_hybrid_dual_and_pubkey_poison() {
        // 1. CRIT-03: After V1 consumes seal_deck[(1, 0)] during leader_propose (and V2 during
        //    on_pre_prepare), a network attacker flipping 1 bit in block.block_tag MUST be
        //    rejected by catch_up_block_with_commit_qc (never corrupting ledger.tip_tag)!
        let config = BftConfig::default();
        let mut cluster = BftCluster::new(config, initial_test_balances(), 128, 16, 8);
        let online = cluster.online_ids();
        let batch = vec![BinaryTx::new(0, 1, 5_000, 1, 1)];
        let (blk1, pp_frames, mut prep_frames) = cluster.validators[1]
            .leader_propose(batch, &online)
            .unwrap();
        for f in &pp_frames {
            let fp =
                on_pre_prepare_auth_test(&mut cluster, f.to as usize, f, blk1.clone(), &online)
                    .unwrap();
            prep_frames.extend(fp);
        }
        // Build a valid transferable Commit QC over blk1.
        let hdr1 = BftValidator::build_prepare_qc_header(&blk1);
        assert_eq!(
            &hdr1.state_root[..16],
            &blk1.block_tag,
            "R16-CRIT-03: build_prepare_qc_header MUST bind block.block_tag"
        );
        let c_sigs: Vec<_> = [0usize, 1, 2]
            .iter()
            .map(|&v| BftValidator::sign_commit_qc_vote(&blk1, &cluster.consensus_keys[v]).unwrap())
            .collect();
        let commit_qc = QuorumCertificate {
            height: 1,
            view: 0,
            phase: VotePhase::Commit,
            header_hash: hdr1.header_hash(),
            signatures: c_sigs,
        };
        let mut fake_blk1 = blk1.clone();
        fake_blk1.block_tag[0] ^= 0x01; // Flip 1 bit in block_tag!
        assert!(
            cluster.validators[1]
                .catch_up_block_with_commit_qc(
                    fake_blk1.clone(),
                    commit_qc.clone(),
                    &cluster.consensus_auth
                )
                .is_err(),
            "R16-CRIT-03: mutated block_tag MUST be rejected even after leader seal_deck is consumed!"
        );
        assert!(
            cluster.validators[2]
                .catch_up_block_with_commit_qc(
                    fake_blk1,
                    commit_qc.clone(),
                    &cluster.consensus_auth
                )
                .is_err(),
            "R16-CRIT-03: mutated block_tag MUST be rejected even after follower seal_deck is consumed!"
        );

        // 2. HIGH-05 & LOW-01: Under Hybrid-Dual mode (require_hybrid_dual = true, NO local IT
        //    shares), catch_up_block_with_commit_qc MUST succeed with pure WOTS+ Commit QC!
        cluster.consensus_auth.require_hybrid_dual = true;
        let cert_v1 = cluster.validators[1]
            .catch_up_block_with_commit_qc(blk1.clone(), commit_qc.clone(), &cluster.consensus_auth)
            .expect("R16-HIGH-05: Hybrid-Dual mode MUST NOT deadlock Commit QC catch-up!");
        assert_eq!(cert_v1.commit_voters, vec![0, 1, 2]);
        assert_eq!(cluster.validators[1].ledger.tip_tag, blk1.block_tag);

        // 3. HIGH-06: Single Byzantine peer V1 at height 1 holding a valid Commit QC injects
        //    (victim_acct = 99, attacker_pk) into its local account_pubkeys. Catching-up honest
        //    V2 MUST NOT adopt V1's unauthenticated pubkey binding!
        cluster.validators[1]
            .ledger
            .register_account_pubkey(99, vec![0xDE; 32]);
        let synced = sync_validator_from_quorum_with_verifier(
            2,
            &mut cluster.validators,
            &cluster.consensus_auth,
        )
        .unwrap();
        assert_eq!(synced, 1);
        assert_eq!(cluster.validators[2].ledger.height, 1);
        assert_eq!(
            cluster.validators[2].ledger.account_pubkey(99),
            None,
            "R16-HIGH-06: single Byzantine peer MUST NOT poison immutable account_pubkeys during catch-up!"
        );
    }

    #[test]
    fn test_r17_high01_equivocating_leader_cannot_brick_commit_qc_catch_up() {
        // Exact R17 HIGH-01 trace (N = 4, f = 1, quorum = 3):
        // 1. Byzantine leader V1 at (height = 1, view = 0) seals TWO conflicting valid blocks:
        //    block_A (sent ONLY to victim honest follower V3) and block_B (finalized with a
        //    non-repudiable 3-of-4 Commit QC by {V1, V0, V2}).
        // 2. V3 runs on_pre_prepare(block_A), consuming seal_deck[(1, 0)] and caching
        //    (1, 0, block_A.block_tag) in verified_seals.
        // 3. V1 goes offline (so sync_validator_from_quorum only sees 2 online peers at h=1).
        // 4. V3 calls catch_up_block_with_commit_qc(block_B, commit_qc_B): MUST SUCCEED cleanly
        //    instead of failing with InvalidBlockSeal, and honest trio {V0, V2, V3} immediately
        //    produces height 2 with zero liveness halt!
        let config = BftConfig::default();
        let mut cluster = BftCluster::new(config, initial_test_balances(), 128, 16, 8);
        let online = cluster.online_ids();

        // Duplicate V1's single-use seal key before proposing so Byzantine V1 can validly seal
        // a second conflicting block_B at the exact same (height = 1, view = 0).
        let seal_key_b = cluster.validators[1]
            .seal_deck
            .byzantine_duplicate_key(1, 0)
            .unwrap();
        let saved_v1_prev_tag = cluster.validators[1].ledger.tip_tag;

        // V1 proposes block_A (tx 0 -> 1 for 5,000) and sends PrePrepare(block_A) ONLY to V3.
        let batch_a = vec![BinaryTx::new(0, 1, 5_000, 1, 1)];
        let (block_a, pp_frames_a, _prep_a) = cluster.validators[1]
            .leader_propose(batch_a, &online)
            .unwrap();
        let frame_for_v3 = pp_frames_a.into_iter().find(|f| f.to == 3).unwrap();
        let _ = on_pre_prepare_auth_test(&mut cluster, 3, &frame_for_v3, block_a.clone(), &online)
            .unwrap();
        assert!(
            !cluster.validators[3].seal_deck.contains(1, 0),
            "V3's seal_deck[(1, 0)] was consumed by equivocating PrePrepare(block_A)"
        );

        // Byzantine V1 constructs conflicting valid block_B (tx 2 -> 3 for 7,000) using the same
        // (1, 0) seal key, and {V1, V0, V2} finalize block_B with a transferable Commit QC.
        let batch_b = vec![BinaryTx::new(2, 3, 7_000, 1, 1)];
        let block_b = TxBatchBlock::seal_with_limit(
            1,
            0,
            1,
            saved_v1_prev_tag,
            batch_b,
            seal_key_b,
            config.max_batch_txs,
        )
        .unwrap();
        assert_ne!(block_a.block_tag, block_b.block_tag);

        let hdr_b = BftValidator::build_prepare_qc_header(&block_b);
        let commit_sigs_b: Vec<_> = [0usize, 1, 2]
            .iter()
            .map(|&v| BftValidator::sign_commit_qc_vote(&block_b, &cluster.consensus_keys[v]).unwrap())
            .collect();
        let commit_qc_b = QuorumCertificate {
            height: 1,
            view: 0,
            phase: VotePhase::Commit,
            header_hash: hdr_b.header_hash(),
            signatures: commit_sigs_b,
        };

        // Honest V0 and V2 finalize block_B.
        cluster.validators[0]
            .catch_up_block_with_commit_qc(block_b.clone(), commit_qc_b.clone(), &cluster.consensus_auth)
            .unwrap();
        cluster.validators[2]
            .catch_up_block_with_commit_qc(block_b.clone(), commit_qc_b.clone(), &cluster.consensus_auth)
            .unwrap();

        // Byzantine leader V1 goes offline!
        cluster.set_online(1, false).unwrap();

        // Victim honest follower V3 catches up via transferable Commit QC despite having cached
        // equivocating block_A in verified_seals!
        let cert_v3 = cluster.validators[3]
            .catch_up_block_with_commit_qc(block_b.clone(), commit_qc_b, &cluster.consensus_auth)
            .expect("R17-HIGH-01: equivocating leader PrePrepare MUST NOT brick Commit QC catch-up!");
        assert_eq!(cert_v3.height, 1);
        assert_eq!(cert_v3.block_tag, block_b.block_tag);
        assert_eq!(cluster.validators[3].ledger.height, 1);
        assert_eq!(cluster.validators[3].ledger.tip_tag, block_b.block_tag);
        assert_eq!(cluster.validators[3].ledger.balance_of(3), 1_007_000);

        // Honest trio {V0, V2, V3} immediately advances to height 2 (liveness intact!).
        let cert_h2 = propose_auth_test_batch(
            &mut cluster,
            vec![BinaryTx::new(3, 0, 2_000, 2, 2)],
        )
        .expect("R17-HIGH-01: honest trio {V0, V2, V3} MUST retain liveness after catch-up!");
        assert_eq!(cert_h2.height, 2);
        for &vid in &[0usize, 2, 3] {
            assert_eq!(cluster.validators[vid].ledger.height, 2);
            assert_eq!(cluster.validators[vid].ledger.balance_of(0), 1_002_000);
        }
    }
}
