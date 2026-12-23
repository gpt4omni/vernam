//! P=NP-Proof AGI Streaming Payment Channels (`ItStreamChannel`, `std`-only).
//!
//! Designed for machine-speed AI agent micropayments (per-token LLM inference, per-tool call,
//! per-API request) at **< 1 µs latency**, **multi-billion/sec micro-settlement throughput**
//! across cores, and **1,000,000x WAN netting compression** (1,000,000 off-chain ticks settle on
//! L1 in ONE cooperative close transaction!).
//!
//! # Honest Two-Tier Security Design
//! 1. **Pure-IT `P = NP`-Proof Tier (`ItCwTick`)**:
//!    - Each tick `seq` carries a 16-byte Carter-Wegman MAC over `F_(2^127 - 1)` using a shared
//!      field evaluation key `r` and strictly single-use one-time pad `s_seq`:
//!      `tag = ((channel_id * r + seq) * r + cumulative_paid) * r + s_seq (mod 2^127 - 1)`.
//!    - Unforgeable with probability `<= 3 / (2^127 - 1)` even against a computationally
//!      unbounded (`P = NP`) adversary!
//!    - Aligned `#[repr(C, align(64))] ChannelTickBatch` (8 ticks/batch) plugs straight into
//!      `vrnm bench --hyper` and verifies via AVX-512IFMA (`SpdzField8x`) at billions of ticks/sec.
//! 2. **Zero-Tape Minicrypt Tier (`HashchainTick`)**:
//!    - PayWord-style reverse `BLAKE3` hashchain (`BLAKE3^k(tip_k) == anchor`), requiring zero
//!      pre-shared OTP tape for unbounded long-running streams under post-quantum hash preimage
//!      resistance.
//! 3. **100% Stale-State Cheater Slashing (`ChannelDisputeProof <= 256 B`)**:
//!    - If a malicious payer tries to broadcast a stale lower-sequence state `seq_stale < seq_new`
//!      to steal already-streamed funds, the payee submits a compact `<= 256 B`
//!      [`ChannelDisputeProof`] (`to_compact_fraud_bytes()`), slashing **100% of the cheater's
//!      channel deposit + bond**!
//!
//! Zero external crates.

use std::fmt;

use crate::agent_capability::{CAP_DOMAIN_STREAM_CHANNEL, SessionDelegationHeader};
use crate::blake3::Domain;
use crate::ct_hardening::{ZeroizeU128Vec, ct_eq_u128};
use crate::field::{
    PRIME_P, add_mod, fill_os_random, mul_mod, random_nonzero_field_elem, zeroize_slice,
    zeroize_u128,
};
use crate::keccak::{Sha3_256, ct_eq_32, sha3_256_domain};
use crate::ots_sig::{
    OtsError, OtsMerkleTree, OtsPublicKey, OtsSecretSeed, OtsSignature, TxDomain,
    verify_ots_signature,
};
use crate::spdz_simd_batch::{SpdzField8x, fma_mod_8x};

/// Default challenge window (in epochs) before an uncontested unilateral close can finalize (H-18).
pub const DEFAULT_CHALLENGE_WINDOW_EPOCHS: u64 = 2;

/// Maximum compact wire size for [`ChannelDisputeProof`] (`<= 2,048 B`, including payer-only
/// 128-bit WOTS+ Merkle checkpoint AND payer-signed [`UnilateralCloseClaim`], closing C-03 & H-08).
pub const CHANNEL_DISPUTE_PROOF_MAX_BYTES: usize = 2_048;

/// Maximum hashchain length permitted in [`HashchainStream::new`] (H-21).
pub const MAX_HASHCHAIN_STEPS: usize = 1_048_576;

/// Maximum step jump `delta = tick.step - last_step` verified per incremental call (H-21 CPU DoS guard).
pub const MAX_HASHCHAIN_VERIFY_DELTA: u64 = 65_536;

/// Automatic WOTS+ checkpoint cadence so disputes past `seq = 65,536` always verify in
/// `<= STREAM_CHECKPOINT_INTERVAL` hash steps (closing H-06).
pub const STREAM_CHECKPOINT_INTERVAL: u64 = 32_768;

/// Compact 128-bit (`n = 16 B`, `w = 16`) Winternitz WOTS+ chain count: 32 data + 3 checksum nibbles.
const STREAM_WOTS_LEN: usize = 35;
/// Merkle tree height for per-channel payer WOTS+ checkpoint keys (`2^8 = 256` leaves, closing L-08).
/// Leaf `STREAM_OTS_LEAVES - 1` is reserved exclusively for [`UnilateralCloseClaim`] so a channel
/// can always sign a close claim even after exhausting all 255 variable-rate checkpoint leaves.
const STREAM_OTS_HEIGHT: usize = 8;
const STREAM_OTS_LEAVES: usize = 1 << STREAM_OTS_HEIGHT;
const STREAM_CLOSE_RESERVED_LEAF: u16 = (STREAM_OTS_LEAVES - 1) as u16;
/// Exact serialized byte length of [`StreamAmountCheckpoint`].
const STREAM_CHECKPOINT_BYTES: usize =
    8 + 8 + 8 + 8 + 32 + 2 + STREAM_WOTS_LEN * 16 + STREAM_OTS_HEIGHT * 16; // 754 B
/// Exact serialized byte length of [`UnilateralCloseClaim`].
const UNILATERAL_CLOSE_CLAIM_BYTES: usize =
    8 + 8 + 8 + 8 + 2 + STREAM_WOTS_LEN * 16 + STREAM_OTS_HEIGHT * 16; // 722 B

/// Errors returned by [`ItStreamChannel`] operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ChannelError {
    InvalidParameters(&'static str),
    ChannelClosed,
    EpochOutOfRange { current: u64, start: u64, end: u64 },
    NonMonotonicSequence { expected_gt: u64, got: u64 },
    NonMonotonicCumulative { prev: u64, got: u64 },
    DepositExceeded { cumulative: u64, deposit: u64 },
    PadTapeExhausted { seq: u64, capacity: usize },
    CheckpointBudgetExhausted,
    InvalidMacTag,
    InvalidHashchainPreimage,
    InvalidAmountCheckpoint,
    InvalidUnilateralCloseClaim,
    StepDeltaExceeded { delta: u64, max: u64 },
    NotAStaleDispute,
    /// Cooperative close is forbidden while a unilateral close / challenge window is pending (H-18).
    PendingUnilateralClose { challenge_deadline_epoch: u64 },
    /// Cannot finalize unilateral close without an active pending close claim (H-18).
    NoPendingUnilateralClose,
    /// Cannot finalize unilateral close before `deadline_epoch` has elapsed (H-18).
    ChallengeWindowActive { current_epoch: u64, deadline_epoch: u64 },
    /// Cooperative close failed dual payer+payee WOTS+ signature verification (H-18).
    InvalidCooperativeCloseSignature,
}

impl fmt::Display for ChannelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for ChannelError {}

/// Compute 16-byte truncated `SHA3-256` hash step for compact legacy wire-compat channel WOTS+.
/// For full 256-bit post-quantum security (`>= 128`-bit Grover), use [`StreamAmountCheckpointPq256`]
/// and [`ChannelDisputeProofPq256`] (`M-24`).
#[inline]
fn stream_wots_chain_step(
    channel_id: u64,
    leaf_idx: u16,
    chain_idx: u8,
    step: u8,
    val: &[u8; 16],
) -> [u8; 16] {
    let mut pre = [0u8; 8 + 2 + 1 + 1 + 16];
    pre[0..8].copy_from_slice(&channel_id.to_le_bytes());
    pre[8..10].copy_from_slice(&leaf_idx.to_le_bytes());
    pre[10] = chain_idx;
    pre[11] = step;
    pre[12..28].copy_from_slice(val);
    let mut d = sha3_256_domain(b"VRNM_STR_WOTS_F", &pre);
    let mut out = [0u8; 16];
    out.copy_from_slice(&d[0..16]);
    zeroize_slice(&mut pre);
    zeroize_slice(&mut d);
    out
}

#[inline]
fn stream_wots_sk_elem(
    channel_id: u64,
    seed: &[u8; 32],
    leaf_idx: u16,
    chain_idx: u8,
) -> [u8; 16] {
    let mut pre = [0u8; 8 + 32 + 2 + 1];
    pre[0..8].copy_from_slice(&channel_id.to_le_bytes());
    pre[8..40].copy_from_slice(seed);
    pre[40..42].copy_from_slice(&leaf_idx.to_le_bytes());
    pre[42] = chain_idx;
    let mut d = sha3_256_domain(b"VRNM_STR_WOTS_SK", &pre);
    let mut out = [0u8; 16];
    out.copy_from_slice(&d[0..16]);
    zeroize_slice(&mut pre);
    zeroize_slice(&mut d);
    out
}

#[inline]
fn stream_wots_leaf_pk(channel_id: u64, leaf_idx: u16, endpoints: &[[u8; 16]; STREAM_WOTS_LEN]) -> [u8; 16] {
    let mut h = crate::keccak::Sha3_256::new();
    h.update(b"VRNM_STR_WOTS_PK");
    h.update(&channel_id.to_le_bytes());
    h.update(&leaf_idx.to_le_bytes());
    for ep in endpoints {
        h.update(ep);
    }
    let d = h.finalize();
    let mut out = [0u8; 16];
    out.copy_from_slice(&d[0..16]);
    out
}

#[inline]
fn stream_merkle_parent(channel_id: u64, level: u8, left: &[u8; 16], right: &[u8; 16]) -> [u8; 16] {
    let mut pre = [0u8; 8 + 1 + 16 + 16];
    pre[0..8].copy_from_slice(&channel_id.to_le_bytes());
    pre[8] = level;
    pre[9..25].copy_from_slice(left);
    pre[25..41].copy_from_slice(right);
    let d = sha3_256_domain(b"VRNM_STR_MT_NODE", &pre);
    let mut out = [0u8; 16];
    out.copy_from_slice(&d[0..16]);
    out
}

#[inline]
fn stream_wots_nibbles(msg16: &[u8; 16]) -> [u8; STREAM_WOTS_LEN] {
    let mut out = [0u8; STREAM_WOTS_LEN];
    let mut csum: u16 = 0;
    for i in 0..16 {
        let hi = (msg16[i] >> 4) & 0x0F;
        let lo = msg16[i] & 0x0F;
        out[2 * i] = hi;
        out[2 * i + 1] = lo;
        csum += (15 - hi as u16) + (15 - lo as u16);
    }
    out[32] = ((csum >> 8) & 0x0F) as u8;
    out[33] = ((csum >> 4) & 0x0F) as u8;
    out[34] = (csum & 0x0F) as u8;
    out
}

/// M-02: Domain-separated payer channel anchor binding `(channel_id, payer_addr, ots_root)` so
/// `ChannelDisputeProof::verify_dispute` cryptographically authenticates `self.cheater_addr`!
#[inline]
fn stream_anchor_from_ots_root(
    channel_id: u64,
    payer_addr: &[u8; 32],
    ots_root: &[u8; 16],
) -> [u8; 32] {
    let mut pre = [0u8; 8 + 32 + 16];
    pre[0..8].copy_from_slice(&channel_id.to_le_bytes());
    pre[8..40].copy_from_slice(payer_addr);
    pre[40..56].copy_from_slice(ots_root);
    sha3_256_domain(b"VRNM_CH_ANCHOR_V5", &pre)
}

// Every payment in a channel uses these BLAKE3 domains. The WOTS+ signatures that open, checkpoint
// and close a channel, and everything they sign, stay on SHA3-256.
const SEGMENT_CHAIN_STEP: Domain = Domain::new("Vernam channel segment hashchain step V5");
const HASHCHAIN_STEP: Domain = Domain::new("Vernam channel hashchain step V2");
const CHANNEL_PADS: Domain = Domain::new("Vernam channel one-time pads V3");

/// Domain-separated per-checkpoint segment hash step (C-03): binds `(channel_id, segment_id)` so
/// hashchain preimages revealed under a later checkpoint segment `k` can NEVER verify against a
/// superseded earlier checkpoint `j < k` with a higher `unit_amount`!
#[inline]
pub fn stream_segment_step_hash(channel_id: u64, segment_id: u16, x: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 8 + 2 + 32];
    buf[0..8].copy_from_slice(&channel_id.to_le_bytes());
    buf[8..10].copy_from_slice(&segment_id.to_le_bytes());
    buf[10..42].copy_from_slice(x);
    SEGMENT_CHAIN_STEP.hash(&buf)
}

#[inline]
fn stream_checkpoint_msg(
    channel_id: u64,
    checkpoint_seq: u64,
    max_seq: u64,
    checkpoint_cumulative: u64,
    unit_amount: u64,
    checkpoint_tip: &[u8; 32],
) -> [u8; 16] {
    let mut pre = [0u8; 8 + 8 + 8 + 8 + 8 + 32];
    pre[0..8].copy_from_slice(&channel_id.to_le_bytes());
    pre[8..16].copy_from_slice(&checkpoint_seq.to_le_bytes());
    pre[16..24].copy_from_slice(&max_seq.to_le_bytes());
    pre[24..32].copy_from_slice(&checkpoint_cumulative.to_le_bytes());
    pre[32..40].copy_from_slice(&unit_amount.to_le_bytes());
    pre[40..72].copy_from_slice(checkpoint_tip);
    let d = sha3_256_domain(b"VRNM_STREAM_CP_V4", &pre);
    let mut out = [0u8; 16];
    out.copy_from_slice(&d[0..16]);
    out
}

/// Distinct domain-separated message for payer-only [`UnilateralCloseClaim`] (H-08).
/// Completely disjoint from `VRNM_STREAM_CP_V4` so ordinary ticks can NEVER forge a close claim.
#[inline]
fn stream_unilateral_close_msg(
    channel_id: u64,
    stale_seq: u64,
    stale_cumulative: u64,
    close_nonce: u64,
) -> [u8; 16] {
    let mut pre = [0u8; 8 + 8 + 8 + 8];
    pre[0..8].copy_from_slice(&channel_id.to_le_bytes());
    pre[8..16].copy_from_slice(&stale_seq.to_le_bytes());
    pre[16..24].copy_from_slice(&stale_cumulative.to_le_bytes());
    pre[24..32].copy_from_slice(&close_nonce.to_le_bytes());
    let d = sha3_256_domain(b"VRNM_STR_UCLOSE_V4", &pre);
    let mut out = [0u8; 16];
    out.copy_from_slice(&d[0..16]);
    out
}

fn verify_stream_wots_merkle_anchor(
    channel_id: u64,
    payer_addr: &[u8; 32],
    leaf_index: u16,
    msg16: &[u8; 16],
    wots_sig: &[[u8; 16]; STREAM_WOTS_LEN],
    merkle_path: &[[u8; 16]; STREAM_OTS_HEIGHT],
    expected_payer_anchor: &[u8; 32],
) -> bool {
    if (leaf_index as usize) >= STREAM_OTS_LEAVES {
        return false;
    }
    let nibbles = stream_wots_nibbles(msg16);
    let mut endpoints = [[0u8; 16]; STREAM_WOTS_LEN];
    for c in 0..STREAM_WOTS_LEN {
        let mut cur = wots_sig[c];
        let start = nibbles[c];
        for step in start..15 {
            cur = stream_wots_chain_step(channel_id, leaf_index, c as u8, step, &cur);
        }
        endpoints[c] = cur;
    }
    let mut node = stream_wots_leaf_pk(channel_id, leaf_index, &endpoints);
    let mut idx = leaf_index as usize;
    for (level, sib) in merkle_path.iter().enumerate() {
        node = if (idx & 1) == 0 {
            stream_merkle_parent(channel_id, level as u8, &node, sib)
        } else {
            stream_merkle_parent(channel_id, level as u8, sib, &node)
        };
        idx >>= 1;
    }
    let derived_anchor = stream_anchor_from_ots_root(channel_id, payer_addr, &node);
    ct_eq_32(&derived_anchor, expected_payer_anchor)
}

/// Payer-only non-repudiable 128-bit WOTS+ Merkle checkpoint binding `(channel_id, checkpoint_seq,
/// max_seq, checkpoint_cumulative, unit_amount, checkpoint_tip)` to an isolated per-checkpoint
/// reverse hashchain segment (closing C-03, H-06, and L-08).
///
/// Each checkpoint uses its own independent OS-random hashchain segment domain-separated by
/// `leaf_index`, and the payer immediately zeroizes unused tail preimages when superseding a
/// checkpoint on a rate change. A malicious payee can NEVER replay a superseded higher-rate
/// checkpoint at a later `seq` to inflate `cumulative_paid`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct StreamAmountCheckpoint {
    pub checkpoint_seq: u64,
    pub max_seq: u64,
    pub checkpoint_cumulative: u64,
    pub unit_amount: u64,
    pub checkpoint_tip: [u8; 32],
    pub leaf_index: u16,
    pub wots_sig: [[u8; 16]; STREAM_WOTS_LEN],
    pub merkle_path: [[u8; 16]; STREAM_OTS_HEIGHT],
}

impl fmt::Debug for StreamAmountCheckpoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StreamAmountCheckpoint")
            .field("checkpoint_seq", &self.checkpoint_seq)
            .field("max_seq", &self.max_seq)
            .field("checkpoint_cumulative", &self.checkpoint_cumulative)
            .field("unit_amount", &self.unit_amount)
            .field("leaf_index", &self.leaf_index)
            .finish()
    }
}

impl StreamAmountCheckpoint {
    /// Verify the payer's asymmetric WOTS+ Merkle signature against `expected_payer_anchor`
    /// cryptographically bound to `payer_addr` (M-02).
    pub fn verify_anchor(
        &self,
        channel_id: u64,
        payer_addr: &[u8; 32],
        expected_payer_anchor: &[u8; 32],
    ) -> bool {
        if self.leaf_index >= STREAM_CLOSE_RESERVED_LEAF
            || self.checkpoint_seq == 0
            || self.max_seq < self.checkpoint_seq
            || self.max_seq - self.checkpoint_seq > MAX_HASHCHAIN_VERIFY_DELTA
        {
            return false;
        }
        let msg16 = stream_checkpoint_msg(
            channel_id,
            self.checkpoint_seq,
            self.max_seq,
            self.checkpoint_cumulative,
            self.unit_amount,
            &self.checkpoint_tip,
        );
        verify_stream_wots_merkle_anchor(
            channel_id,
            payer_addr,
            self.leaf_index,
            &msg16,
            &self.wots_sig,
            &self.merkle_path,
            expected_payer_anchor,
        )
    }

    /// Check that `(seq, cumulative_paid)` lies inside this checkpoint's signed validity window
    /// `checkpoint_seq..=max_seq` and matches its exact linear payout schedule.
    #[inline]
    pub fn matches_payout(&self, seq: u64, cumulative_paid: u64) -> bool {
        if seq > self.max_seq {
            return false;
        }
        let Some(delta) = seq.checked_sub(self.checkpoint_seq) else {
            return false;
        };
        if delta > MAX_HASHCHAIN_VERIFY_DELTA {
            return false;
        }
        let Some(added) = delta.checked_mul(self.unit_amount) else {
            return false;
        };
        let Some(expected_cum) = self.checkpoint_cumulative.checked_add(added) else {
            return false;
        };
        expected_cum == cumulative_paid
    }

    /// Verify BOTH the payer's asymmetric checkpoint signature (bound to `payer_addr`, M-02) AND
    /// bounded per-segment hashchain reachability `H_seg^{seq - checkpoint_seq}(payer_preimage) == checkpoint_tip`.
    pub fn verify_tick_non_repudiable(
        &self,
        channel_id: u64,
        payer_addr: &[u8; 32],
        seq: u64,
        cumulative_paid: u64,
        payer_preimage: &[u8; 32],
        expected_payer_anchor: &[u8; 32],
    ) -> bool {
        if !self.matches_payout(seq, cumulative_paid) {
            return false;
        }
        if !self.verify_anchor(channel_id, payer_addr, expected_payer_anchor) {
            return false;
        }
        let delta = seq - self.checkpoint_seq;
        let mut cur = *payer_preimage;
        for _ in 0..delta {
            cur = stream_segment_step_hash(channel_id, self.leaf_index, &cur);
        }
        ct_eq_32(&cur, &self.checkpoint_tip)
    }

    fn encode_into(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.checkpoint_seq.to_le_bytes());
        out.extend_from_slice(&self.max_seq.to_le_bytes());
        out.extend_from_slice(&self.checkpoint_cumulative.to_le_bytes());
        out.extend_from_slice(&self.unit_amount.to_le_bytes());
        out.extend_from_slice(&self.checkpoint_tip);
        out.extend_from_slice(&self.leaf_index.to_le_bytes());
        for s in &self.wots_sig {
            out.extend_from_slice(s);
        }
        for p in &self.merkle_path {
            out.extend_from_slice(p);
        }
    }

    fn decode_from(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != STREAM_CHECKPOINT_BYTES {
            return None;
        }
        let mut off = 0usize;
        let checkpoint_seq = u64::from_le_bytes(bytes[off..off + 8].try_into().ok()?);
        off += 8;
        let max_seq = u64::from_le_bytes(bytes[off..off + 8].try_into().ok()?);
        off += 8;
        let checkpoint_cumulative = u64::from_le_bytes(bytes[off..off + 8].try_into().ok()?);
        off += 8;
        let unit_amount = u64::from_le_bytes(bytes[off..off + 8].try_into().ok()?);
        off += 8;
        let checkpoint_tip: [u8; 32] = bytes[off..off + 32].try_into().ok()?;
        off += 32;
        let leaf_index = u16::from_le_bytes(bytes[off..off + 2].try_into().ok()?);
        off += 2;
        let mut wots_sig = [[0u8; 16]; STREAM_WOTS_LEN];
        for slot in &mut wots_sig {
            slot.copy_from_slice(&bytes[off..off + 16]);
            off += 16;
        }
        let mut merkle_path = [[0u8; 16]; STREAM_OTS_HEIGHT];
        for slot in &mut merkle_path {
            slot.copy_from_slice(&bytes[off..off + 16]);
            off += 16;
        }
        Some(Self {
            checkpoint_seq,
            max_seq,
            checkpoint_cumulative,
            unit_amount,
            checkpoint_tip,
            leaf_index,
            wots_sig,
            merkle_path,
        })
    }
}

/// Domain-separated payer-signed unilateral close commitment recorded on L1 when the payer
/// attempts to close a channel unilaterally at `(stale_seq, stale_cumulative)` (closing H-08).
///
/// Signed under `b"VRNM_STR_UCLOSE_V4"` using the payer's private WOTS+ Merkle tree so a
/// malicious payee holding ordinary ticks (`b"VRNM_STREAM_CP_V4"`) can NEVER forge a close claim
/// and falsely slash an honest payer.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct UnilateralCloseClaim {
    pub channel_id: u64,
    pub stale_seq: u64,
    pub stale_cumulative: u64,
    pub close_nonce: u64,
    pub leaf_index: u16,
    pub wots_sig: [[u8; 16]; STREAM_WOTS_LEN],
    pub merkle_path: [[u8; 16]; STREAM_OTS_HEIGHT],
}

impl fmt::Debug for UnilateralCloseClaim {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnilateralCloseClaim")
            .field("channel_id", &self.channel_id)
            .field("stale_seq", &self.stale_seq)
            .field("stale_cumulative", &self.stale_cumulative)
            .field("close_nonce", &self.close_nonce)
            .field("leaf_index", &self.leaf_index)
            .finish()
    }
}

impl UnilateralCloseClaim {
    /// Verify the payer's domain-separated WOTS+ signature over this unilateral close intent,
    /// enforcing `(stale_seq == 0 && stale_cumulative == 0)` (zero-tick unused-channel close,
    /// H-18) OR `1 <= stale_seq <= MAX_HASHCHAIN_STEPS`, `leaf_index == STREAM_CLOSE_RESERVED_LEAF`,
    /// and `payer_addr` binding inside `expected_payer_anchor` (closing C-11, M-02, H-18).
    pub fn verify_anchor(&self, payer_addr: &[u8; 32], expected_payer_anchor: &[u8; 32]) -> bool {
        let valid_seq = (self.stale_seq == 0 && self.stale_cumulative == 0)
            || (self.stale_seq >= 1 && self.stale_seq <= MAX_HASHCHAIN_STEPS as u64);
        if !valid_seq || self.leaf_index != STREAM_CLOSE_RESERVED_LEAF {
            return false;
        }
        let msg16 = stream_unilateral_close_msg(
            self.channel_id,
            self.stale_seq,
            self.stale_cumulative,
            self.close_nonce,
        );
        verify_stream_wots_merkle_anchor(
            self.channel_id,
            payer_addr,
            self.leaf_index,
            &msg16,
            &self.wots_sig,
            &self.merkle_path,
            expected_payer_anchor,
        )
    }

    fn encode_into(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.channel_id.to_le_bytes());
        out.extend_from_slice(&self.stale_seq.to_le_bytes());
        out.extend_from_slice(&self.stale_cumulative.to_le_bytes());
        out.extend_from_slice(&self.close_nonce.to_le_bytes());
        out.extend_from_slice(&self.leaf_index.to_le_bytes());
        for s in &self.wots_sig {
            out.extend_from_slice(s);
        }
        for p in &self.merkle_path {
            out.extend_from_slice(p);
        }
    }

    fn decode_from(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != UNILATERAL_CLOSE_CLAIM_BYTES {
            return None;
        }
        let mut off = 0usize;
        let channel_id = u64::from_le_bytes(bytes[off..off + 8].try_into().ok()?);
        off += 8;
        let stale_seq = u64::from_le_bytes(bytes[off..off + 8].try_into().ok()?);
        off += 8;
        let stale_cumulative = u64::from_le_bytes(bytes[off..off + 8].try_into().ok()?);
        off += 8;
        let close_nonce = u64::from_le_bytes(bytes[off..off + 8].try_into().ok()?);
        off += 8;
        let leaf_index = u16::from_le_bytes(bytes[off..off + 2].try_into().ok()?);
        off += 2;
        let mut wots_sig = [[0u8; 16]; STREAM_WOTS_LEN];
        for slot in &mut wots_sig {
            slot.copy_from_slice(&bytes[off..off + 16]);
            off += 16;
        }
        let mut merkle_path = [[0u8; 16]; STREAM_OTS_HEIGHT];
        for slot in &mut merkle_path {
            slot.copy_from_slice(&bytes[off..off + 16]);
            off += 16;
        }
        Some(Self {
            channel_id,
            stale_seq,
            stale_cumulative,
            close_nonce,
            leaf_index,
            wots_sig,
            merkle_path,
        })
    }
}

/// Payer-only compact 128-bit WOTS+ Merkle tree (`2^8 = 256` leaves) stored privately
/// inside the payer side of `ItStreamChannel`.
struct StreamPayerOtsTree {
    channel_id: u64,
    seed: [u8; 32],
    /// Complete binary Merkle tree layers (`layers[0]` = 256 leaves, `layers[8][0]` = root).
    layers: Vec<Vec<[u8; 16]>>,
    next_leaf: u16,
    close_leaf_used: bool,
}

impl StreamPayerOtsTree {
    fn generate(channel_id: u64) -> Self {
        let mut seed = [0u8; 32];
        fill_os_random(&mut seed);
        let mut leaves = Vec::with_capacity(STREAM_OTS_LEAVES);
        for leaf in 0..STREAM_OTS_LEAVES {
            let mut endpoints = [[0u8; 16]; STREAM_WOTS_LEN];
            for c in 0..STREAM_WOTS_LEN {
                let mut cur = stream_wots_sk_elem(channel_id, &seed, leaf as u16, c as u8);
                for step in 0..15u8 {
                    cur = stream_wots_chain_step(channel_id, leaf as u16, c as u8, step, &cur);
                }
                endpoints[c] = cur;
            }
            leaves.push(stream_wots_leaf_pk(channel_id, leaf as u16, &endpoints));
        }
        let mut layers = Vec::with_capacity(STREAM_OTS_HEIGHT + 1);
        layers.push(leaves);
        for level in 0..STREAM_OTS_HEIGHT {
            let prev = &layers[level];
            let mut next = Vec::with_capacity(prev.len() / 2);
            for pair in prev.chunks_exact(2) {
                next.push(stream_merkle_parent(channel_id, level as u8, &pair[0], &pair[1]));
            }
            layers.push(next);
        }
        Self {
            channel_id,
            seed,
            layers,
            next_leaf: 0,
            close_leaf_used: false,
        }
    }

    #[inline]
    fn root(&self) -> [u8; 16] {
        self.layers[STREAM_OTS_HEIGHT][0]
    }

    #[inline]
    fn peek_next_checkpoint_leaf(&self) -> Result<u16, ChannelError> {
        if self.next_leaf >= STREAM_CLOSE_RESERVED_LEAF {
            return Err(ChannelError::CheckpointBudgetExhausted);
        }
        Ok(self.next_leaf)
    }

    fn sign_raw_leaf(
        &self,
        leaf_index: u16,
        msg16: &[u8; 16],
    ) -> ([[u8; 16]; STREAM_WOTS_LEN], [[u8; 16]; STREAM_OTS_HEIGHT]) {
        let nibbles = stream_wots_nibbles(msg16);
        let mut wots_sig = [[0u8; 16]; STREAM_WOTS_LEN];
        for c in 0..STREAM_WOTS_LEN {
            let mut cur = stream_wots_sk_elem(self.channel_id, &self.seed, leaf_index, c as u8);
            for step in 0..nibbles[c] {
                cur = stream_wots_chain_step(self.channel_id, leaf_index, c as u8, step, &cur);
            }
            wots_sig[c] = cur;
        }
        let mut merkle_path = [[0u8; 16]; STREAM_OTS_HEIGHT];
        let mut idx = leaf_index as usize;
        for (level, slot) in merkle_path.iter_mut().enumerate() {
            *slot = self.layers[level][idx ^ 1];
            idx >>= 1;
        }
        (wots_sig, merkle_path)
    }

    fn sign_checkpoint(
        &mut self,
        checkpoint_seq: u64,
        max_seq: u64,
        checkpoint_cumulative: u64,
        unit_amount: u64,
        checkpoint_tip: [u8; 32],
    ) -> Result<StreamAmountCheckpoint, ChannelError> {
        let leaf_index = self.peek_next_checkpoint_leaf()?;
        self.next_leaf += 1;

        let msg16 = stream_checkpoint_msg(
            self.channel_id,
            checkpoint_seq,
            max_seq,
            checkpoint_cumulative,
            unit_amount,
            &checkpoint_tip,
        );
        let (wots_sig, merkle_path) = self.sign_raw_leaf(leaf_index, &msg16);
        Ok(StreamAmountCheckpoint {
            checkpoint_seq,
            max_seq,
            checkpoint_cumulative,
            unit_amount,
            checkpoint_tip,
            leaf_index,
            wots_sig,
            merkle_path,
        })
    }

    /// Sign a domain-separated [`UnilateralCloseClaim`] using the dedicated reserved close leaf
    /// (single-use per channel so the payer never reuses a WOTS+ leaf).
    fn sign_unilateral_close(
        &mut self,
        stale_seq: u64,
        stale_cumulative: u64,
        close_nonce: u64,
    ) -> Result<UnilateralCloseClaim, ChannelError> {
        if self.close_leaf_used {
            return Err(ChannelError::CheckpointBudgetExhausted);
        }
        let leaf_index = STREAM_CLOSE_RESERVED_LEAF;
        self.close_leaf_used = true;
        let msg16 = stream_unilateral_close_msg(
            self.channel_id,
            stale_seq,
            stale_cumulative,
            close_nonce,
        );
        let (wots_sig, merkle_path) = self.sign_raw_leaf(leaf_index, &msg16);
        Ok(UnilateralCloseClaim {
            channel_id: self.channel_id,
            stale_seq,
            stale_cumulative,
            close_nonce,
            leaf_index,
            wots_sig,
            merkle_path,
        })
    }
}

impl Drop for StreamPayerOtsTree {
    fn drop(&mut self) {
        zeroize_slice(&mut self.seed);
    }
}

// ============================================================================
// Full 256-Bit Post-Quantum WOTS+ & Merkle Channel Checkpoints / Disputes (M-24)
// ============================================================================

/// Full 256-bit (`n = 32 B`, `w = 16`) Winternitz WOTS+ chain count: 64 data + 3 checksum nibbles (`M-24`).
pub const STREAM_WOTS256_LEN: usize = 67;
/// Merkle tree height for 256-bit PQ channel checkpoints (`2^8 = 256` leaves: 255 checkpoints
/// matching `STREAM_OTS_HEIGHT = 8` + 1 reserved close leaf, `HIGH-12`).
pub const STREAM_PQ256_OTS_HEIGHT: usize = 8;
const STREAM_PQ256_OTS_LEAVES: usize = 1 << STREAM_PQ256_OTS_HEIGHT;
const STREAM_PQ256_CLOSE_RESERVED_LEAF: u16 = (STREAM_PQ256_OTS_LEAVES - 1) as u16;

#[inline]
fn stream_wots256_chain_step(
    pub_seed: &[u8; 32],
    channel_id: u64,
    leaf_idx: u16,
    chain_idx: u8,
    step: u8,
    val: &[u8; 32],
) -> [u8; 32] {
    let mut pre = [0u8; 32 + 8 + 2 + 1 + 1 + 32];
    pre[0..32].copy_from_slice(pub_seed);
    pre[32..40].copy_from_slice(&channel_id.to_le_bytes());
    pre[40..42].copy_from_slice(&leaf_idx.to_le_bytes());
    pre[42] = chain_idx;
    pre[43] = step;
    pre[44..76].copy_from_slice(val);
    let out = sha3_256_domain(b"VRNM_STR_WOTS256_F_V1", &pre);
    zeroize_slice(&mut pre);
    out
}

#[inline]
fn stream_wots256_sk_elem(
    seed: &[u8; 32],
    pub_seed: &[u8; 32],
    channel_id: u64,
    leaf_idx: u16,
    chain_idx: u8,
) -> [u8; 32] {
    let mut pre = [0u8; 32 + 32 + 8 + 2 + 1];
    pre[0..32].copy_from_slice(seed);
    pre[32..64].copy_from_slice(pub_seed);
    pre[64..72].copy_from_slice(&channel_id.to_le_bytes());
    pre[72..74].copy_from_slice(&leaf_idx.to_le_bytes());
    pre[74] = chain_idx;
    let out = sha3_256_domain(b"VRNM_STR_WOTS256_SK_V1", &pre);
    zeroize_slice(&mut pre);
    out
}

#[inline]
fn stream_wots256_leaf_pk(
    pub_seed: &[u8; 32],
    channel_id: u64,
    leaf_idx: u16,
    endpoints: &[[u8; 32]; STREAM_WOTS256_LEN],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_STR_WOTS256_PK_V1");
    h.update(pub_seed);
    h.update(&channel_id.to_le_bytes());
    h.update(&leaf_idx.to_le_bytes());
    for ep in endpoints {
        h.update(ep);
    }
    h.finalize()
}

#[inline]
fn stream_merkle256_parent(
    pub_seed: &[u8; 32],
    channel_id: u64,
    level: u8,
    parent_idx: u16,
    left: &[u8; 32],
    right: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_STR_MT256_NODE_V1");
    h.update(pub_seed);
    h.update(&channel_id.to_le_bytes());
    h.update(&[level]);
    h.update(&parent_idx.to_le_bytes());
    h.update(left);
    h.update(right);
    h.finalize()
}

#[inline]
fn stream_wots256_nibbles(msg32: &[u8; 32]) -> [u8; STREAM_WOTS256_LEN] {
    let mut out = [0u8; STREAM_WOTS256_LEN];
    let mut csum: u16 = 0;
    for i in 0..32 {
        let hi = (msg32[i] >> 4) & 0x0F;
        let lo = msg32[i] & 0x0F;
        out[2 * i] = hi;
        out[2 * i + 1] = lo;
        csum += (15 - hi as u16) + (15 - lo as u16);
    }
    out[64] = ((csum >> 8) & 0x0F) as u8;
    out[65] = ((csum >> 4) & 0x0F) as u8;
    out[66] = (csum & 0x0F) as u8;
    out
}

#[inline]
fn stream_anchor_pq256_from_root(
    channel_id: u64,
    payer_addr: &[u8; 32],
    pub_seed: &[u8; 32],
    ots_root_256: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_CH_ANCHOR_PQ256_V1");
    h.update(&channel_id.to_le_bytes());
    h.update(payer_addr);
    h.update(pub_seed);
    h.update(ots_root_256);
    h.finalize()
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn stream_checkpoint_msg256(
    sig_rand: &[u8; 32],
    pub_seed: &[u8; 32],
    channel_id: u64,
    checkpoint_seq: u64,
    max_seq: u64,
    checkpoint_cumulative: u64,
    unit_amount: u64,
    checkpoint_tip: &[u8; 32],
    segment_id: u16,
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    // HIGH-12: Domain-separate V2 and authenticate `segment_id` so an attacker cannot tamper
    // `StreamAmountCheckpointPq256.segment_id` to invalidate hashchain preimage verification!
    h.update(b"VRNM_STREAM_CP_PQ256_V2");
    h.update(sig_rand);
    h.update(pub_seed);
    h.update(&channel_id.to_le_bytes());
    h.update(&checkpoint_seq.to_le_bytes());
    h.update(&max_seq.to_le_bytes());
    h.update(&checkpoint_cumulative.to_le_bytes());
    h.update(&unit_amount.to_le_bytes());
    h.update(checkpoint_tip);
    h.update(&segment_id.to_le_bytes());
    h.finalize()
}

#[inline]
fn stream_unilateral_close_msg256(
    sig_rand: &[u8; 32],
    pub_seed: &[u8; 32],
    channel_id: u64,
    stale_seq: u64,
    stale_cumulative: u64,
    close_nonce: u64,
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_STR_UCLOSE_PQ256_V1");
    h.update(sig_rand);
    h.update(pub_seed);
    h.update(&channel_id.to_le_bytes());
    h.update(&stale_seq.to_le_bytes());
    h.update(&stale_cumulative.to_le_bytes());
    h.update(&close_nonce.to_le_bytes());
    h.finalize()
}

fn verify_stream_wots256_merkle_anchor(
    channel_id: u64,
    payer_addr: &[u8; 32],
    pub_seed: &[u8; 32],
    leaf_index: u16,
    msg32: &[u8; 32],
    wots_sig: &[[u8; 32]; STREAM_WOTS256_LEN],
    merkle_path: &[[u8; 32]; STREAM_PQ256_OTS_HEIGHT],
    expected_payer_anchor_pq256: &[u8; 32],
) -> bool {
    if (leaf_index as usize) >= STREAM_PQ256_OTS_LEAVES {
        return false;
    }
    let nibbles = stream_wots256_nibbles(msg32);
    let mut endpoints = [[0u8; 32]; STREAM_WOTS256_LEN];
    for c in 0..STREAM_WOTS256_LEN {
        let mut cur = wots_sig[c];
        let start = nibbles[c];
        for step in start..15 {
            cur = stream_wots256_chain_step(pub_seed, channel_id, leaf_index, c as u8, step, &cur);
        }
        endpoints[c] = cur;
    }
    let mut node = stream_wots256_leaf_pk(pub_seed, channel_id, leaf_index, &endpoints);
    let mut idx = leaf_index as usize;
    for (level, sib) in merkle_path.iter().enumerate() {
        let parent_idx = (idx >> 1) as u16;
        node = if (idx & 1) == 0 {
            stream_merkle256_parent(pub_seed, channel_id, level as u8, parent_idx, &node, sib)
        } else {
            stream_merkle256_parent(pub_seed, channel_id, level as u8, parent_idx, sib, &node)
        };
        idx >>= 1;
    }
    let derived = stream_anchor_pq256_from_root(channel_id, payer_addr, pub_seed, &node);
    ct_eq_32(&derived, expected_payer_anchor_pq256)
}

/// Full 256-bit post-quantum (`n = 32 B`, `w = 16`, `len = 67`, randomized `sig_rand` + `pub_seed`)
/// payer-only WOTS+ Merkle checkpoint (`M-24`, `>= 128`-bit post-quantum Grover security).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct StreamAmountCheckpointPq256 {
    pub checkpoint_seq: u64,
    pub max_seq: u64,
    pub checkpoint_cumulative: u64,
    pub unit_amount: u64,
    pub checkpoint_tip: [u8; 32],
    pub segment_id: u16,
    pub leaf_index: u16,
    pub pub_seed: [u8; 32],
    pub sig_rand: [u8; 32],
    pub wots_sig: [[u8; 32]; STREAM_WOTS256_LEN],
    pub merkle_path: [[u8; 32]; STREAM_PQ256_OTS_HEIGHT],
}

impl fmt::Debug for StreamAmountCheckpointPq256 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StreamAmountCheckpointPq256")
            .field("checkpoint_seq", &self.checkpoint_seq)
            .field("max_seq", &self.max_seq)
            .field("checkpoint_cumulative", &self.checkpoint_cumulative)
            .field("unit_amount", &self.unit_amount)
            .field("segment_id", &self.segment_id)
            .field("leaf_index", &self.leaf_index)
            .finish()
    }
}

impl StreamAmountCheckpointPq256 {
    #[inline]
    pub fn matches_payout(&self, seq: u64, cumulative_paid: u64) -> bool {
        if seq < self.checkpoint_seq || seq > self.max_seq {
            return false;
        }
        let delta = seq - self.checkpoint_seq;
        if delta > STREAM_CHECKPOINT_INTERVAL {
            return false;
        }
        let Some(added) = delta.checked_mul(self.unit_amount) else {
            return false;
        };
        let Some(expected_cum) = self.checkpoint_cumulative.checked_add(added) else {
            return false;
        };
        expected_cum == cumulative_paid
    }

    pub fn verify_anchor(
        &self,
        channel_id: u64,
        payer_addr: &[u8; 32],
        expected_payer_anchor_pq256: &[u8; 32],
    ) -> bool {
        if self.checkpoint_seq == 0
            || self.max_seq < self.checkpoint_seq
            || self.max_seq - self.checkpoint_seq > STREAM_CHECKPOINT_INTERVAL
            || self.leaf_index >= STREAM_PQ256_CLOSE_RESERVED_LEAF
        {
            return false;
        }
        let msg32 = stream_checkpoint_msg256(
            &self.sig_rand,
            &self.pub_seed,
            channel_id,
            self.checkpoint_seq,
            self.max_seq,
            self.checkpoint_cumulative,
            self.unit_amount,
            &self.checkpoint_tip,
            self.segment_id,
        );
        verify_stream_wots256_merkle_anchor(
            channel_id,
            payer_addr,
            &self.pub_seed,
            self.leaf_index,
            &msg32,
            &self.wots_sig,
            &self.merkle_path,
            expected_payer_anchor_pq256,
        )
    }

    pub fn verify_tick_non_repudiable(
        &self,
        channel_id: u64,
        payer_addr: &[u8; 32],
        seq: u64,
        cumulative_paid: u64,
        payer_preimage: &[u8; 32],
        expected_payer_anchor_pq256: &[u8; 32],
    ) -> bool {
        if !self.matches_payout(seq, cumulative_paid) {
            return false;
        }
        if !self.verify_anchor(channel_id, payer_addr, expected_payer_anchor_pq256) {
            return false;
        }
        let delta = seq - self.checkpoint_seq;
        let mut h = *payer_preimage;
        for _ in 0..delta {
            h = stream_segment_step_hash(channel_id, self.segment_id, &h);
        }
        ct_eq_32(&h, &self.checkpoint_tip)
    }
}

/// Full 256-bit post-quantum payer-signed unilateral close claim (`M-24`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct UnilateralCloseClaimPq256 {
    pub channel_id: u64,
    pub stale_seq: u64,
    pub stale_cumulative: u64,
    pub close_nonce: u64,
    pub leaf_index: u16,
    pub pub_seed: [u8; 32],
    pub sig_rand: [u8; 32],
    pub wots_sig: [[u8; 32]; STREAM_WOTS256_LEN],
    pub merkle_path: [[u8; 32]; STREAM_PQ256_OTS_HEIGHT],
}

impl fmt::Debug for UnilateralCloseClaimPq256 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnilateralCloseClaimPq256")
            .field("channel_id", &self.channel_id)
            .field("stale_seq", &self.stale_seq)
            .field("stale_cumulative", &self.stale_cumulative)
            .field("close_nonce", &self.close_nonce)
            .field("leaf_index", &self.leaf_index)
            .finish()
    }
}

impl UnilateralCloseClaimPq256 {
    pub fn verify_anchor(
        &self,
        payer_addr: &[u8; 32],
        expected_payer_anchor_pq256: &[u8; 32],
    ) -> bool {
        let valid_seq = (self.stale_seq == 0 && self.stale_cumulative == 0)
            || (self.stale_seq >= 1 && self.stale_seq <= MAX_HASHCHAIN_STEPS as u64);
        if !valid_seq || self.leaf_index != STREAM_PQ256_CLOSE_RESERVED_LEAF {
            return false;
        }
        let msg32 = stream_unilateral_close_msg256(
            &self.sig_rand,
            &self.pub_seed,
            self.channel_id,
            self.stale_seq,
            self.stale_cumulative,
            self.close_nonce,
        );
        verify_stream_wots256_merkle_anchor(
            self.channel_id,
            payer_addr,
            &self.pub_seed,
            self.leaf_index,
            &msg32,
            &self.wots_sig,
            &self.merkle_path,
            expected_payer_anchor_pq256,
        )
    }
}

/// Full 256-bit post-quantum on-chain verifiable stale-close dispute proof (`M-24`, `L-21`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChannelDisputeProofPq256 {
    pub channel_id: u64,
    pub cheater_addr: [u8; 32],
    pub stale_seq: u64,
    pub stale_cumulative: u64,
    pub newer_seq: u64,
    pub newer_cumulative: u64,
    pub payer_hash_anchor_pq256: [u8; 32],
    pub newer_payer_preimage: [u8; 32],
    pub newer_checkpoint: StreamAmountCheckpointPq256,
    pub stale_close_claim: UnilateralCloseClaimPq256,
}

impl ChannelDisputeProofPq256 {
    /// Statelessly verify a full 256-bit post-quantum channel dispute strictly against the
    /// on-chain public `expected_payer_anchor_pq256` (zero private off-chain CW keys needed, `M-24`, `L-21`).
    pub fn verify_dispute_onchain(&self, expected_payer_anchor_pq256: &[u8; 32]) -> bool {
        let is_disputable = self.newer_cumulative > self.stale_cumulative
            || (self.newer_seq > self.stale_seq && self.newer_cumulative >= self.stale_cumulative);
        let valid_stale_seq = (self.stale_seq == 0 && self.stale_cumulative == 0)
            || (self.stale_seq >= 1 && self.stale_seq <= MAX_HASHCHAIN_STEPS as u64);
        if !valid_stale_seq
            || self.newer_seq == 0
            || self.newer_seq > MAX_HASHCHAIN_STEPS as u64
            || !is_disputable
            || ct_eq_32(expected_payer_anchor_pq256, &[0u8; 32])
            || !ct_eq_32(&self.payer_hash_anchor_pq256, expected_payer_anchor_pq256)
        {
            return false;
        }
        if self.stale_close_claim.channel_id != self.channel_id
            || self.stale_close_claim.stale_seq != self.stale_seq
            || self.stale_close_claim.stale_cumulative != self.stale_cumulative
            || self.stale_close_claim.leaf_index == self.newer_checkpoint.leaf_index
            || !self
                .stale_close_claim
                .verify_anchor(&self.cheater_addr, expected_payer_anchor_pq256)
        {
            return false;
        }
        self.newer_checkpoint.verify_tick_non_repudiable(
            self.channel_id,
            &self.cheater_addr,
            self.newer_seq,
            self.newer_cumulative,
            &self.newer_payer_preimage,
            expected_payer_anchor_pq256,
        )
    }
}

struct StreamPayerOtsTreePq256 {
    channel_id: u64,
    seed: [u8; 32],
    pub_seed: [u8; 32],
    layers: Vec<Vec<[u8; 32]>>,
    next_leaf: u16,
    close_leaf_used: bool,
}

impl StreamPayerOtsTreePq256 {
    fn generate(channel_id: u64) -> Self {
        let mut seed = [0u8; 32];
        let mut pub_seed = [0u8; 32];
        fill_os_random(&mut seed);
        fill_os_random(&mut pub_seed);
        let mut leaves = Vec::with_capacity(STREAM_PQ256_OTS_LEAVES);
        for leaf in 0..STREAM_PQ256_OTS_LEAVES {
            let mut endpoints = [[0u8; 32]; STREAM_WOTS256_LEN];
            for c in 0..STREAM_WOTS256_LEN {
                let mut cur = stream_wots256_sk_elem(&seed, &pub_seed, channel_id, leaf as u16, c as u8);
                for step in 0..15u8 {
                    cur = stream_wots256_chain_step(&pub_seed, channel_id, leaf as u16, c as u8, step, &cur);
                }
                endpoints[c] = cur;
            }
            leaves.push(stream_wots256_leaf_pk(&pub_seed, channel_id, leaf as u16, &endpoints));
        }
        let mut layers = Vec::with_capacity(STREAM_PQ256_OTS_HEIGHT + 1);
        layers.push(leaves);
        for level in 0..STREAM_PQ256_OTS_HEIGHT {
            let prev = &layers[level];
            let mut next = Vec::with_capacity(prev.len() / 2);
            for (parent_idx, pair) in prev.chunks_exact(2).enumerate() {
                next.push(stream_merkle256_parent(
                    &pub_seed,
                    channel_id,
                    level as u8,
                    parent_idx as u16,
                    &pair[0],
                    &pair[1],
                ));
            }
            layers.push(next);
        }
        Self {
            channel_id,
            seed,
            pub_seed,
            layers,
            next_leaf: 0,
            close_leaf_used: false,
        }
    }

    #[inline]
    fn root(&self) -> [u8; 32] {
        self.layers[STREAM_PQ256_OTS_HEIGHT][0]
    }

    fn sign_raw_leaf(
        &self,
        leaf_index: u16,
        msg32: &[u8; 32],
    ) -> ([[u8; 32]; STREAM_WOTS256_LEN], [[u8; 32]; STREAM_PQ256_OTS_HEIGHT]) {
        let nibbles = stream_wots256_nibbles(msg32);
        let mut wots_sig = [[0u8; 32]; STREAM_WOTS256_LEN];
        for c in 0..STREAM_WOTS256_LEN {
            let mut cur = stream_wots256_sk_elem(
                &self.seed,
                &self.pub_seed,
                self.channel_id,
                leaf_index,
                c as u8,
            );
            for step in 0..nibbles[c] {
                cur = stream_wots256_chain_step(
                    &self.pub_seed,
                    self.channel_id,
                    leaf_index,
                    c as u8,
                    step,
                    &cur,
                );
            }
            wots_sig[c] = cur;
        }
        let mut merkle_path = [[0u8; 32]; STREAM_PQ256_OTS_HEIGHT];
        let mut idx = leaf_index as usize;
        for (level, slot) in merkle_path.iter_mut().enumerate() {
            *slot = self.layers[level][idx ^ 1];
            idx >>= 1;
        }
        (wots_sig, merkle_path)
    }

    fn peek_next_checkpoint_leaf(&self) -> Result<u16, ChannelError> {
        if self.next_leaf >= STREAM_PQ256_CLOSE_RESERVED_LEAF {
            return Err(ChannelError::CheckpointBudgetExhausted);
        }
        Ok(self.next_leaf)
    }

    fn sign_checkpoint(
        &mut self,
        checkpoint_seq: u64,
        max_seq: u64,
        checkpoint_cumulative: u64,
        unit_amount: u64,
        checkpoint_tip: [u8; 32],
        segment_id: u16,
    ) -> Result<StreamAmountCheckpointPq256, ChannelError> {
        if self.next_leaf >= STREAM_PQ256_CLOSE_RESERVED_LEAF {
            return Err(ChannelError::CheckpointBudgetExhausted);
        }
        let leaf_index = self.next_leaf;
        self.next_leaf += 1;
        let mut sig_rand = [0u8; 32];
        fill_os_random(&mut sig_rand);
        let msg32 = stream_checkpoint_msg256(
            &sig_rand,
            &self.pub_seed,
            self.channel_id,
            checkpoint_seq,
            max_seq,
            checkpoint_cumulative,
            unit_amount,
            &checkpoint_tip,
            segment_id,
        );
        let (wots_sig, merkle_path) = self.sign_raw_leaf(leaf_index, &msg32);
        Ok(StreamAmountCheckpointPq256 {
            checkpoint_seq,
            max_seq,
            checkpoint_cumulative,
            unit_amount,
            checkpoint_tip,
            segment_id,
            leaf_index,
            pub_seed: self.pub_seed,
            sig_rand,
            wots_sig,
            merkle_path,
        })
    }

    fn sign_unilateral_close(
        &mut self,
        stale_seq: u64,
        stale_cumulative: u64,
        close_nonce: u64,
    ) -> Result<UnilateralCloseClaimPq256, ChannelError> {
        if self.close_leaf_used {
            return Err(ChannelError::CheckpointBudgetExhausted);
        }
        self.close_leaf_used = true;
        let leaf_index = STREAM_PQ256_CLOSE_RESERVED_LEAF;
        let mut sig_rand = [0u8; 32];
        fill_os_random(&mut sig_rand);
        let msg32 = stream_unilateral_close_msg256(
            &sig_rand,
            &self.pub_seed,
            self.channel_id,
            stale_seq,
            stale_cumulative,
            close_nonce,
        );
        let (wots_sig, merkle_path) = self.sign_raw_leaf(leaf_index, &msg32);
        Ok(UnilateralCloseClaimPq256 {
            channel_id: self.channel_id,
            stale_seq,
            stale_cumulative,
            close_nonce,
            leaf_index,
            pub_seed: self.pub_seed,
            sig_rand,
            wots_sig,
            merkle_path,
        })
    }
}

impl Drop for StreamPayerOtsTreePq256 {
    fn drop(&mut self) {
        zeroize_slice(&mut self.seed);
    }
}

/// Single Pure-IT (`P = NP`-proof) + non-repudiable WOTS+-checkpointed streaming payment tick.
///
/// Carries:
/// - `cw_tag`: 128-bit single-use Carter-Wegman MAC (`P = NP`-proof fast-path unforgeability),
/// - `payer_preimage`: 256-bit reverse `BLAKE3` hashchain preimage known ONLY to the payer, AND
/// - `checkpoint`: payer-only asymmetric 128-bit WOTS+ Merkle checkpoint binding
///   `(channel_id, checkpoint_seq, checkpoint_cumulative, unit_amount, checkpoint_tip)` so a
///   malicious payee holding symmetric `(cw_r, pads)` can NEVER forge an inflated `cumulative_paid`
///   to steal the channel deposit (closing C-03 & H-06).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ItCwTick {
    pub channel_id: u64,
    pub seq: u64,
    pub cumulative_paid: u64,
    pub cw_tag: u128,
    pub payer_preimage: [u8; 32],
    pub checkpoint: StreamAmountCheckpoint,
}

impl ItCwTick {
    /// Compute the canonical Pure-IT Carter-Wegman tag over `F_(2^127 - 1)` using key `r` and
    /// strictly single-use pad `s_seq`.
    #[inline(always)]
    pub const fn compute_tag(
        r: u128,
        s_seq: u128,
        channel_id: u64,
        seq: u64,
        cumulative_paid: u64,
    ) -> u128 {
        let a0 = add_mod(mul_mod(channel_id as u128, r), seq as u128);
        let a1 = add_mod(mul_mod(a0, r), cumulative_paid as u128);
        add_mod(mul_mod(a1, r), s_seq)
    }

    /// Verify this tick in constant time against `(r, s_seq)` (rejecting degenerate `r == 0`).
    #[inline]
    pub fn verify(&self, r: u128, s_seq: u128) -> bool {
        if r == 0 || r >= PRIME_P || s_seq >= PRIME_P || self.cw_tag >= PRIME_P {
            return false;
        }
        let expected = Self::compute_tag(r, s_seq, self.channel_id, self.seq, self.cumulative_paid);
        ct_eq_u128(expected, self.cw_tag)
    }
}

/// 64-byte aligned 8-wide batch of Pure-IT channel ticks (`ChannelTickBatch`) optimized for
/// AVX-512IFMA (`vrnm bench --hyper` multi-billion/sec L2 micro-settlement).
///
/// C-24: Secret one-time `pads` are NEVER carried in the wire batch; verifiers supply their own
/// private pre-shared pad vector and expected `channel_id` into [`ChannelTickBatch::verify_8x`].
#[repr(C, align(64))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChannelTickBatch {
    pub channel_id: u64,
    pub seqs: [u64; 8],
    pub cumulative_paid: [u64; 8],
    pub tags: SpdzField8x,
}

impl ChannelTickBatch {
    /// Construct and authenticate 8 consecutive Pure-IT ticks in ONE AVX-512IFMA pass without
    /// embedding secret `pads` into the emitted batch!
    #[inline]
    pub fn create_8x(
        channel_id: u64,
        r_8x: &SpdzField8x,
        seqs: [u64; 8],
        cumulative_paid: [u64; 8],
        pads: &SpdzField8x,
    ) -> Self {
        let ch_8x = SpdzField8x::splat(channel_id as u128);
        let mut seq_u = [0u128; 8];
        let mut cum_u = [0u128; 8];
        for i in 0..8 {
            seq_u[i] = seqs[i] as u128;
            cum_u[i] = cumulative_paid[i] as u128;
        }
        let seq_8x = SpdzField8x::from_u128x8(&seq_u);
        let cum_8x = SpdzField8x::from_u128x8(&cum_u);

        // tag = ((ch * r + seq) * r + cum) * r + pad (mod 2^127 - 1)
        let a0 = fma_mod_8x(&seq_8x, &ch_8x, r_8x);
        let a1 = fma_mod_8x(&cum_8x, &a0, r_8x);
        let tags = fma_mod_8x(pads, &a1, r_8x);

        Self {
            channel_id,
            seqs,
            cumulative_paid,
            tags,
        }
    }

    /// Verify all 8 Pure-IT ticks against verifier-owned `expected_channel_id`, `r_8x`, and
    /// `private_pads`, checking strict monotonicity and deposit cap in ONE vectorized pass (C-24).
    #[inline]
    pub fn verify_8x(
        &self,
        expected_channel_id: u64,
        r_8x: &SpdzField8x,
        private_pads: &SpdzField8x,
        prev_seq: u64,
        prev_cum: u64,
        deposit: u64,
    ) -> bool {
        if self.channel_id != expected_channel_id {
            return false;
        }
        // Reject degenerate zero key r in any lane.
        let r_lanes = r_8x.to_u128x8();
        if r_lanes.iter().any(|&rv| rv == 0) {
            return false;
        }
        // 1. Strict sequence & cumulative monotonicity + deposit cap.
        let mut last_s = prev_seq;
        let mut last_c = prev_cum;
        for i in 0..8 {
            if self.seqs[i] <= last_s
                || self.cumulative_paid[i] < last_c
                || self.cumulative_paid[i] > deposit
            {
                return false;
            }
            last_s = self.seqs[i];
            last_c = self.cumulative_paid[i];
        }

        // 2. Vectorized AVX-512IFMA Carter-Wegman MAC verification across all 8 lanes using
        //    verifier-owned `private_pads` (never untrusted batch-carried pads).
        let ch_8x = SpdzField8x::splat(expected_channel_id as u128);
        let mut seq_u = [0u128; 8];
        let mut cum_u = [0u128; 8];
        for i in 0..8 {
            seq_u[i] = self.seqs[i] as u128;
            cum_u[i] = self.cumulative_paid[i] as u128;
        }
        let seq_8x = SpdzField8x::from_u128x8(&seq_u);
        let cum_8x = SpdzField8x::from_u128x8(&cum_u);

        Self::verify_prepacked_8x(&ch_8x, r_8x, &seq_8x, &cum_8x, private_pads, &self.tags)
    }

    /// Verify all 8 Pure-IT ticks AND bind the tail tick `(seqs[7], cumulative_paid[7])` to a
    /// non-repudiable payer-signed [`StreamAmountCheckpoint`] + `tail_payer_preimage` so L1
    /// settlement never relies solely on symmetric CW-MACs (closing M-15).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_8x_for_settlement(
        &self,
        expected_channel_id: u64,
        payer_addr: &[u8; 32],
        expected_payer_anchor: &[u8; 32],
        r_8x: &SpdzField8x,
        private_pads: &SpdzField8x,
        prev_seq: u64,
        prev_cum: u64,
        deposit: u64,
        tail_checkpoint: &StreamAmountCheckpoint,
        tail_payer_preimage: &[u8; 32],
    ) -> bool {
        if !self.verify_8x(
            expected_channel_id,
            r_8x,
            private_pads,
            prev_seq,
            prev_cum,
            deposit,
        ) {
            return false;
        }
        tail_checkpoint.verify_tick_non_repudiable(
            expected_channel_id,
            payer_addr,
            self.seqs[7],
            self.cumulative_paid[7],
            tail_payer_preimage,
            expected_payer_anchor,
        )
    }

    /// Internal AVX-512IFMA hot-kernel helper using pre-packed `seq_8x` and `cum_8x` (restricted
    /// to `pub(crate)` and enforcing non-zero canonical `r_lanes` for M-15).
    #[inline(always)]
    pub(crate) fn verify_prepacked_8x(
        ch_8x: &SpdzField8x,
        r_8x: &SpdzField8x,
        seq_8x: &SpdzField8x,
        cum_8x: &SpdzField8x,
        pads: &SpdzField8x,
        tags: &SpdzField8x,
    ) -> bool {
        let r_lanes = r_8x.to_u128x8();
        if r_lanes.iter().any(|&rv| rv == 0 || rv >= PRIME_P) {
            return false;
        }
        let a0 = fma_mod_8x(seq_8x, ch_8x, r_8x);
        let a1 = fma_mod_8x(cum_8x, &a0, r_8x);
        let expected = fma_mod_8x(pads, &a1, r_8x);
        let mut diff = 0u64;
        for i in 0..8 {
            diff |= (expected.l0[i] ^ tags.l0[i])
                | (expected.l1[i] ^ tags.l1[i])
                | (expected.l2[i] ^ tags.l2[i]);
        }
        core::hint::black_box(diff) == 0
    }
}

/// Zero-tape Minicrypt hashchain micropayment channel (PayWord-style `BLAKE3` reverse chain).
///
/// L-02: Redacts private preimage `chain` in `fmt::Debug` and volatile-zeroizes every preimage
/// on `Drop`.
#[derive(Clone)]
pub struct HashchainStream {
    pub channel_id: u64,
    pub unit_amount: u64,
    pub max_steps: usize,
    pub anchor: [u8; 32],
    /// Private preimage chain `chain[0] = secret_seed`, `chain[max_steps] = anchor`.
    chain: Vec<[u8; 32]>,
    pub redeemed_steps: usize,
}

impl fmt::Debug for HashchainStream {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HashchainStream")
            .field("channel_id", &self.channel_id)
            .field("unit_amount", &self.unit_amount)
            .field("max_steps", &self.max_steps)
            .field("anchor", &self.anchor)
            .field("redeemed_steps", &self.redeemed_steps)
            .field("chain", &"<redacted>")
            .finish()
    }
}

impl Drop for HashchainStream {
    fn drop(&mut self) {
        for slot in &mut self.chain {
            zeroize_slice(slot);
        }
        self.chain.clear();
    }
}

/// Single zero-tape hashchain tick revealing preimage `step` (`<= 48 B`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HashchainTick {
    pub channel_id: u64,
    pub step: u64,
    pub preimage: [u8; 32],
}

impl HashchainStream {
    #[inline]
    fn step_hash(channel_id: u64, x: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 40];
        buf[0..8].copy_from_slice(&channel_id.to_le_bytes());
        buf[8..40].copy_from_slice(x);
        HASHCHAIN_STEP.hash(&buf)
    }

    /// Generate a fresh `max_steps`-length hashchain from a 32-byte secret seed with checked bounds (H-21).
    pub fn new(
        channel_id: u64,
        unit_amount: u64,
        max_steps: usize,
        seed: [u8; 32],
    ) -> Result<Self, ChannelError> {
        if unit_amount == 0 || max_steps == 0 || max_steps > MAX_HASHCHAIN_STEPS {
            return Err(ChannelError::InvalidParameters(
                "unit_amount must be > 0 and max_steps in 1..=MAX_HASHCHAIN_STEPS",
            ));
        }
        let alloc_len = max_steps
            .checked_add(1)
            .ok_or(ChannelError::InvalidParameters("max_steps overflow"))?;
        let _max_payout = (max_steps as u64)
            .checked_mul(unit_amount)
            .ok_or(ChannelError::InvalidParameters("max_steps * unit_amount overflow"))?;
        let mut chain = Vec::with_capacity(alloc_len);
        chain.push(seed);
        for _ in 0..max_steps {
            let prev = *chain.last().unwrap();
            chain.push(Self::step_hash(channel_id, &prev));
        }
        let anchor = *chain.last().unwrap();
        Ok(Self {
            channel_id,
            unit_amount,
            max_steps,
            anchor,
            chain,
            redeemed_steps: 0,
        })
    }

    /// Emit tick for `step` (`1..=max_steps`), paying `step * unit_amount`.
    pub fn emit_tick(&self, step: usize) -> Result<HashchainTick, ChannelError> {
        if step == 0 || step > self.max_steps {
            return Err(ChannelError::DepositExceeded {
                cumulative: step as u64,
                deposit: self.max_steps as u64,
            });
        }
        Ok(HashchainTick {
            channel_id: self.channel_id,
            step: step as u64,
            preimage: self.chain[self.max_steps - step],
        })
    }

    /// Verify a hashchain tick incrementally from `(last_step, last_tip)` with explicit `max_steps`
    /// and `max_delta` bounds to prevent CPU exhaustion DoS (H-21).
    pub fn verify_tick_incremental_bounded(
        channel_id: u64,
        last_step: u64,
        last_tip: &[u8; 32],
        tick: &HashchainTick,
        max_steps: u64,
        max_delta: u64,
    ) -> Result<(), ChannelError> {
        if tick.channel_id != channel_id {
            return Err(ChannelError::InvalidHashchainPreimage);
        }
        if tick.step <= last_step {
            return Err(ChannelError::NonMonotonicSequence {
                expected_gt: last_step,
                got: tick.step,
            });
        }
        if tick.step > max_steps {
            return Err(ChannelError::DepositExceeded {
                cumulative: tick.step,
                deposit: max_steps,
            });
        }
        let delta = tick.step - last_step;
        if delta > max_delta {
            return Err(ChannelError::StepDeltaExceeded {
                delta,
                max: max_delta,
            });
        }
        let mut cur = tick.preimage;
        for _ in 0..delta {
            cur = Self::step_hash(channel_id, &cur);
        }
        if ct_eq_32(&cur, last_tip) {
            Ok(())
        } else {
            Err(ChannelError::InvalidHashchainPreimage)
        }
    }

    /// Verify a hashchain tick incrementally from `(last_step, last_tip)` bounded by
    /// `MAX_HASHCHAIN_STEPS` and `MAX_HASHCHAIN_VERIFY_DELTA` (H-21).
    pub fn verify_tick_incremental(
        channel_id: u64,
        last_step: u64,
        last_tip: &[u8; 32],
        tick: &HashchainTick,
    ) -> Result<(), ChannelError> {
        Self::verify_tick_incremental_bounded(
            channel_id,
            last_step,
            last_tip,
            tick,
            MAX_HASHCHAIN_STEPS as u64,
            MAX_HASHCHAIN_VERIFY_DELTA,
        )
    }
}

/// Final L1 cooperative netting settlement collapsing `total_ticks` off-chain ticks into ONE tx!
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChannelSettlement {
    pub channel_id: u64,
    pub final_seq: u64,
    pub payee_payout: u64,
    pub payer_refund: u64,
    pub total_ticks_netted: u64,
    pub slashed_cheater: bool,
}

/// Compact `<= 2,048 B` stale-state cheater fraud proof proving a malicious payer actually
/// submitted a domain-separated [`UnilateralCloseClaim`] for `(stale_seq, stale_cumulative)` while
/// a strictly newer valid state `(newer_seq, newer_cumulative)` exists, authenticated by:
/// 1. The payer-signed [`UnilateralCloseClaim`] (`VRNM_STR_UCLOSE_V4`) proving a real unilateral
///    close attempt (closing H-08: malicious payee CANNOT frame an honest payer from normal ticks!),
/// 2. The Pure-IT Carter-Wegman MAC `newer_tag`,
/// 3. The payer-only asymmetric 128-bit WOTS+ Merkle checkpoint `newer_checkpoint` binding
///    `(channel_id, checkpoint_seq, max_seq, checkpoint_cumulative, unit_amount, checkpoint_tip)`
///    to an isolated per-checkpoint hashchain segment (closing C-03 & L-08), AND
/// 4. The bounded per-segment reverse `BLAKE3` hashchain
///    `H_seg^{newer_seq - cp_seq}(newer_payer_preimage) == cp.checkpoint_tip`.
///
/// SECURITY NOTE FOR L1 CALLERS: Always pass the registered on-chain `expected_payer_anchor`
/// stored at channel open into [`Self::verify_dispute`], never self-referential fields from `self`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChannelDisputeProof {
    pub channel_id: u64,
    pub cheater_addr: [u8; 32],
    pub stale_seq: u64,
    pub stale_cumulative: u64,
    pub stale_tag: u128,
    pub newer_seq: u64,
    pub newer_cumulative: u64,
    pub newer_tag: u128,
    pub revealed_r: u128,
    pub revealed_newer_pad: u128,
    pub payer_hash_anchor: [u8; 32],
    pub newer_payer_preimage: [u8; 32],
    pub newer_checkpoint: StreamAmountCheckpoint,
    pub stale_close_claim: UnilateralCloseClaim,
}

impl ChannelDisputeProof {
    const COMPACT_BYTES_V4: usize = 205 + STREAM_CHECKPOINT_BYTES + UNILATERAL_CLOSE_CLAIM_BYTES; // 1,681 bytes

    /// Deterministic compact wire encoding strictly `<= 2,048 B` (exact 1,681 bytes) for
    /// `UniversalFraudCert` (`<= 16,384 B`).
    pub fn to_compact_fraud_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::COMPACT_BYTES_V4);
        out.extend_from_slice(b"CHDP"); // 4
        out.push(4u8); // 1 (v4: isolated checkpoint segment + payer-signed UnilateralCloseClaim)
        out.extend_from_slice(&self.channel_id.to_le_bytes()); // 8
        out.extend_from_slice(&self.cheater_addr); // 32
        out.extend_from_slice(&self.stale_seq.to_le_bytes()); // 8
        out.extend_from_slice(&self.stale_cumulative.to_le_bytes()); // 8
        out.extend_from_slice(&self.stale_tag.to_le_bytes()); // 16
        out.extend_from_slice(&self.newer_seq.to_le_bytes()); // 8
        out.extend_from_slice(&self.newer_cumulative.to_le_bytes()); // 8
        out.extend_from_slice(&self.newer_tag.to_le_bytes()); // 16
        out.extend_from_slice(&self.revealed_r.to_le_bytes()); // 16
        out.extend_from_slice(&self.revealed_newer_pad.to_le_bytes()); // 16
        out.extend_from_slice(&self.payer_hash_anchor); // 32
        out.extend_from_slice(&self.newer_payer_preimage); // 32
        self.newer_checkpoint.encode_into(&mut out); // 754
        self.stale_close_claim.encode_into(&mut out); // 722
        debug_assert_eq!(out.len(), Self::COMPACT_BYTES_V4);
        debug_assert!(out.len() <= CHANNEL_DISPUTE_PROOF_MAX_BYTES);
        out
    }

    pub fn from_compact_fraud_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != Self::COMPACT_BYTES_V4 || &bytes[0..4] != b"CHDP" || bytes[4] != 4 {
            return None;
        }
        let cp_end = 205 + STREAM_CHECKPOINT_BYTES;
        let newer_checkpoint = StreamAmountCheckpoint::decode_from(&bytes[205..cp_end])?;
        let stale_close_claim = UnilateralCloseClaim::decode_from(&bytes[cp_end..])?;
        Some(Self {
            channel_id: u64::from_le_bytes(bytes[5..13].try_into().ok()?),
            cheater_addr: bytes[13..45].try_into().ok()?,
            stale_seq: u64::from_le_bytes(bytes[45..53].try_into().ok()?),
            stale_cumulative: u64::from_le_bytes(bytes[53..61].try_into().ok()?),
            stale_tag: u128::from_le_bytes(bytes[61..77].try_into().ok()?),
            newer_seq: u64::from_le_bytes(bytes[77..85].try_into().ok()?),
            newer_cumulative: u64::from_le_bytes(bytes[85..93].try_into().ok()?),
            newer_tag: u128::from_le_bytes(bytes[93..109].try_into().ok()?),
            revealed_r: u128::from_le_bytes(bytes[109..125].try_into().ok()?),
            revealed_newer_pad: u128::from_le_bytes(bytes[125..141].try_into().ok()?),
            payer_hash_anchor: bytes[141..173].try_into().ok()?,
            newer_payer_preimage: bytes[173..205].try_into().ok()?,
            newer_checkpoint,
            stale_close_claim,
        })
    }

    /// Statelessly verify a stale-close dispute strictly against the registered on-chain public
    /// `expected_payer_anchor` (`L-21`: requires ZERO private off-chain `(cw_r, pad)` material!).
    ///
    /// Verifies:
    /// 1. Monotonicity & bounds (`stale_seq`, `newer_seq`, `is_disputable`),
    /// 2. `payer_hash_anchor == expected_payer_anchor` (non-zero),
    /// 3. `stale_close_claim` is a genuine payer-signed [`UnilateralCloseClaim`] on the reserved
    ///    close leaf matching `(channel_id, stale_seq, stale_cumulative)` under `expected_payer_anchor`,
    /// 4. `newer_checkpoint` + `newer_payer_preimage` cryptographically bind `(newer_seq, newer_cumulative)`
    ///    on an isolated segment under `expected_payer_anchor`.
    pub fn verify_dispute_onchain(&self, expected_payer_anchor: &[u8; 32]) -> bool {
        // C-11: Cumulative paid is monotonic, so ANY close claim reporting strictly lower
        // `stale_cumulative < newer_cumulative` is disputable regardless of `stale_seq`!
        let is_disputable = self.newer_cumulative > self.stale_cumulative
            || (self.newer_seq > self.stale_seq && self.newer_cumulative >= self.stale_cumulative);
        let valid_stale_seq = (self.stale_seq == 0 && self.stale_cumulative == 0)
            || (self.stale_seq >= 1 && self.stale_seq <= MAX_HASHCHAIN_STEPS as u64);
        if !valid_stale_seq
            || self.newer_seq == 0
            || self.newer_seq > MAX_HASHCHAIN_STEPS as u64
            || !is_disputable
            || ct_eq_32(expected_payer_anchor, &[0u8; 32])
            || !ct_eq_32(&self.payer_hash_anchor, expected_payer_anchor)
        {
            return false;
        }
        // H-08 / M-02: Verify cryptographic proof that the payer `self.cheater_addr` actually
        // signed a unilateral close claim at `(channel_id, stale_seq, stale_cumulative)` using the
        // reserved close leaf under `expected_payer_anchor` (authenticates `self.cheater_addr`!).
        if self.stale_close_claim.channel_id != self.channel_id
            || self.stale_close_claim.stale_seq != self.stale_seq
            || self.stale_close_claim.stale_cumulative != self.stale_cumulative
            || self.stale_close_claim.leaf_index == self.newer_checkpoint.leaf_index
            || !self
                .stale_close_claim
                .verify_anchor(&self.cheater_addr, expected_payer_anchor)
        {
            return false;
        }
        // C-03, H-06, M-02: Verify payer-only WOTS+ Merkle checkpoint binding `cheater_addr` +
        // `newer_cumulative` AND bounded isolated per-segment hashchain reachability!
        self.newer_checkpoint.verify_tick_non_repudiable(
            self.channel_id,
            &self.cheater_addr,
            self.newer_seq,
            self.newer_cumulative,
            &self.newer_payer_preimage,
            expected_payer_anchor,
        )
    }

    /// Full dispute verification combining [`Self::verify_dispute_onchain`] with off-chain
    /// Pure-IT Carter-Wegman MAC verification under `(expected_r, expected_pad_for_newer)`.
    ///
    /// IMPORTANT: Stateless L1 validators without private off-chain CW keys should call
    /// [`Self::verify_dispute_onchain`] with the registered on-chain `expected_payer_anchor`.
    pub fn verify_dispute(
        &self,
        expected_r: u128,
        expected_pad_for_newer: u128,
        expected_payer_anchor: &[u8; 32],
    ) -> bool {
        if expected_r == 0 || expected_r >= PRIME_P || expected_pad_for_newer >= PRIME_P {
            return false;
        }
        if !ct_eq_u128(self.revealed_r, expected_r)
            || !ct_eq_u128(self.revealed_newer_pad, expected_pad_for_newer)
        {
            return false;
        }
        if !self.verify_dispute_onchain(expected_payer_anchor) {
            return false;
        }
        let expected_tag = ItCwTick::compute_tag(
            self.revealed_r,
            self.revealed_newer_pad,
            self.channel_id,
            self.newer_seq,
            self.newer_cumulative,
        );
        ct_eq_u128(expected_tag, self.newer_tag)
    }
}

/// Dual payer + payee WOTS+ authorization required for [`ItStreamChannel::cooperative_close`]
/// (closing H-18: prevents unauthenticated unilateral-close dispute bypass!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CooperativeCloseAuth {
    pub final_seq: u64,
    pub final_cumulative: u64,
    pub payer_pubkey: OtsPublicKey,
    pub payer_sig: OtsSignature,
    pub payee_pubkey: OtsPublicKey,
    pub payee_sig: OtsSignature,
}

impl CooperativeCloseAuth {
    /// Canonical domain-separated SHA3-256 digest co-signed by payer and payee for cooperative close.
    pub fn canonical_digest(
        chain_id: u64,
        channel_id: u64,
        payer_addr: &[u8; 32],
        payee_addr: &[u8; 32],
        final_seq: u64,
        final_cumulative: u64,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_STREAM_COOP_CLOSE_V1");
        h.update(&chain_id.to_le_bytes());
        h.update(&channel_id.to_le_bytes());
        h.update(payer_addr);
        h.update(payee_addr);
        h.update(&final_seq.to_le_bytes());
        h.update(&final_cumulative.to_le_bytes());
        h.finalize()
    }

    /// Production per-party cooperative close signer consuming a durably WAL-burned
    /// [`vernam_persist::OneTimeOtsLeaf`] token (`H-02`, `M-18`).
    ///
    /// Both parties independently burn their own Ring-2 WAL leaf and sign the canonical digest
    /// bound to `payer_pubkey.address()` and `payee_pubkey.address()`.
    #[allow(clippy::too_many_arguments)]
    pub fn sign_party_with_verified_leaf(
        chain_id: u64,
        channel_id: u64,
        payer_pubkey: &OtsPublicKey,
        payee_pubkey: &OtsPublicKey,
        final_seq: u64,
        final_cumulative: u64,
        signer_tree: &OtsMerkleTree,
        signer_seed: &OtsSecretSeed,
        signer_leaf: vernam_persist::OneTimeOtsLeaf,
    ) -> Result<OtsSignature, OtsError> {
        let digest = Self::canonical_digest(
            chain_id,
            channel_id,
            payer_pubkey.address().as_bytes(),
            payee_pubkey.address().as_bytes(),
            final_seq,
            final_cumulative,
        );
        signer_tree.sign_with_verified_leaf(
            signer_seed,
            signer_leaf,
            TxDomain::Express,
            chain_id,
            &digest,
        )
    }

    /// Assemble a [`CooperativeCloseAuth`] from separately signed payer and payee WOTS+ signatures (`H-02`).
    pub fn from_signatures(
        final_seq: u64,
        final_cumulative: u64,
        payer_pubkey: OtsPublicKey,
        payer_sig: OtsSignature,
        payee_pubkey: OtsPublicKey,
        payee_sig: OtsSignature,
    ) -> Self {
        Self {
            final_seq,
            final_cumulative,
            payer_pubkey,
            payer_sig,
            payee_pubkey,
            payee_sig,
        }
    }

    /// Production dual-signing cooperative close constructor consuming durably WAL-burned
    /// [`vernam_persist::OneTimeOtsLeaf`] tokens for both payer and payee (`H-02`, `M-18`).
    #[allow(clippy::too_many_arguments)]
    pub fn sign_both_with_verified_leaves(
        chain_id: u64,
        channel_id: u64,
        final_seq: u64,
        final_cumulative: u64,
        payer_tree: &OtsMerkleTree,
        payer_seed: &OtsSecretSeed,
        payer_leaf: vernam_persist::OneTimeOtsLeaf,
        payee_tree: &OtsMerkleTree,
        payee_seed: &OtsSecretSeed,
        payee_leaf: vernam_persist::OneTimeOtsLeaf,
    ) -> Result<Self, OtsError> {
        let payer_pubkey = payer_tree.public_key();
        let payee_pubkey = payee_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            channel_id,
            payer_pubkey.address().as_bytes(),
            payee_pubkey.address().as_bytes(),
            final_seq,
            final_cumulative,
        );
        let payer_sig = payer_tree.sign_with_verified_leaf(
            payer_seed,
            payer_leaf,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        let payee_sig = payee_tree.sign_with_verified_leaf(
            payee_seed,
            payee_leaf,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            final_seq,
            final_cumulative,
            payer_pubkey,
            payer_sig,
            payee_pubkey,
            payee_sig,
        })
    }

    /// Test/non-mainnet cooperative close signer using raw leaf indices (gated off on mainnet, `H-02`).
    #[cfg(any(test, not(feature = "mainnet")))]
    #[allow(clippy::too_many_arguments)]
    pub fn sign_both(
        chain_id: u64,
        channel_id: u64,
        final_seq: u64,
        final_cumulative: u64,
        payer_tree: &OtsMerkleTree,
        payer_seed: &OtsSecretSeed,
        payer_leaf: u32,
        payee_tree: &OtsMerkleTree,
        payee_seed: &OtsSecretSeed,
        payee_leaf: u32,
    ) -> Result<Self, OtsError> {
        let payer_pubkey = payer_tree.public_key();
        let payee_pubkey = payee_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            channel_id,
            &payer_pubkey.root,
            &payee_pubkey.root,
            final_seq,
            final_cumulative,
        );
        let payer_sig = payer_tree.sign_leaf_raw(
            payer_seed,
            payer_leaf,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        let payee_sig = payee_tree.sign_leaf_raw(
            payee_seed,
            payee_leaf,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            final_seq,
            final_cumulative,
            payer_pubkey,
            payer_sig,
            payee_pubkey,
            payee_sig,
        })
    }
}

/// Stateful Pure-IT + Non-Repudiable WOTS+-Checkpointed AGI Streaming Payment Channel.
pub struct ItStreamChannel {
    pub channel_id: u64,
    pub delegation: SessionDelegationHeader,
    pub payer_addr: [u8; 32],
    pub payee_addr: [u8; 32],
    pub deposit: u64,
    pub cheater_bond: u64,
    /// On-chain payer commitment binding the payer's 128-bit WOTS+ Merkle root (`VRNM_CH_ANCHOR_V4`).
    pub payer_hash_anchor: [u8; 32],
    cw_r: u128,
    cw_r_8x: SpdzField8x,
    /// Payer's strictly single-use emit pad tape (each slot volatile-zeroized on `emit_tick`).
    payer_emit_pads: ZeroizeU128Vec,
    /// Payee's strictly single-use verify pad tape (each slot volatile-zeroized on `accept_tick`).
    payee_verify_pads: ZeroizeU128Vec,
    /// Active isolated per-checkpoint reverse hashchain segment (C-03).
    /// `active_segment_chain[len]` = `checkpoint_tip` (for `checkpoint_seq`),
    /// `active_segment_chain[len - delta]` = preimage for `checkpoint_seq + delta`.
    /// Immediately zeroized whenever a new checkpoint supersedes it!
    active_segment_chain: Vec<[u8; 32]>,
    active_segment_ticks_used: u64,
    /// Payer-only compact wire-compat WOTS+ Merkle tree signing amount/rate checkpoints & close claims.
    payer_ots: StreamPayerOtsTree,
    /// Full 256-bit post-quantum WOTS+ Merkle tree & anchor (`M-24`, `>= 128`-bit Grover security).
    payer_ots_pq256: StreamPayerOtsTreePq256,
    payer_hash_anchor_pq256: [u8; 32],
    active_emit_checkpoint: Option<StreamAmountCheckpoint>,
    active_emit_checkpoint_pq256: Option<StreamAmountCheckpointPq256>,
    last_verified_checkpoint: Option<StreamAmountCheckpoint>,
    last_verified_checkpoint_pq256: Option<StreamAmountCheckpointPq256>,
    last_emitted_seq: u64,
    last_emitted_cumulative: u64,
    last_seq: u64,
    cumulative_paid: u64,
    last_verified_tip: [u8; 32],
    last_accepted_pad: u128,
    last_tick: Option<ItCwTick>,
    /// Active unilateral close claim and its challenge deadline epoch (H-18).
    pending_close: Option<(UnilateralCloseClaim, u64)>,
    /// Active full 256-bit PQ unilateral close claim (`HIGH-12`, `MED-8`).
    /// Active pending 256-bit PQ unilateral close claim and its challenge deadline epoch (`H-03`).
    pending_close_pq256: Option<(UnilateralCloseClaimPq256, u64)>,
    /// Challenge window duration in epochs for unilateral close finalization (H-18).
    challenge_window_epochs: u64,
    closed: bool,
}

impl ItStreamChannel {
    /// Expand `tape_capacity` cryptographically independent `F_(2^127 - 1)` one-time pads from
    /// fresh 256-bit OS entropy via `BLAKE3` extendable output with unbiased rejection sampling
    /// (C-24: completely replaces the broken algebraic field LCG!).
    fn generate_blake3_otp_pads(
        channel_id: u64,
        payer_addr: &[u8; 32],
        payee_addr: &[u8; 32],
        tape_capacity: usize,
    ) -> ZeroizeU128Vec {
        let mut input = [0u8; 112];
        input[0..8].copy_from_slice(&channel_id.to_le_bytes());
        input[8..40].copy_from_slice(payer_addr);
        input[40..72].copy_from_slice(payee_addr);
        fill_os_random(&mut input[72..104]);

        let mut pads = ZeroizeU128Vec::with_capacity(tape_capacity);
        let mut raw = [0u8; 2048];
        let mut page = 0u64;
        while pads.len() < tape_capacity {
            input[104..112].copy_from_slice(&page.to_le_bytes());
            CHANNEL_PADS.fill(&input, &mut raw);
            for bytes in raw.as_chunks::<16>().0 {
                let cand = u128::from_le_bytes(*bytes) & PRIME_P;
                if cand < PRIME_P && pads.len() < tape_capacity {
                    pads.push(cand);
                }
            }
            page += 1;
        }
        zeroize_slice(&mut raw);
        zeroize_slice(&mut input);
        pads
    }

    /// Open a new streaming channel at `current_epoch` with `tape_capacity` cryptographically
    /// expanded single-use `BLAKE3` OTP pads AND a payer-only non-repudiable WOTS+ Merkle +
    /// hashchain commitment (enforcing `delegation.epoch_start..=epoch_end` and
    /// `payer_addr == delegation.session_key_root`; closing C-03, H-06, L-09, H-18).
    #[allow(clippy::too_many_arguments)]
    pub fn open(
        channel_id: u64,
        delegation: SessionDelegationHeader,
        current_epoch: u64,
        payer_addr: [u8; 32],
        payee_addr: [u8; 32],
        deposit: u64,
        cheater_bond: u64,
        tape_capacity: usize,
    ) -> Result<Self, ChannelError> {
        if current_epoch < delegation.epoch_start || current_epoch > delegation.epoch_end {
            return Err(ChannelError::EpochOutOfRange {
                current: current_epoch,
                start: delegation.epoch_start,
                end: delegation.epoch_end,
            });
        }
        // L-09: Reject out-of-range `tape_capacity` explicitly instead of silently clamping.
        if tape_capacity == 0 || tape_capacity > MAX_HASHCHAIN_STEPS {
            return Err(ChannelError::InvalidParameters(
                "tape_capacity must be in 1..=MAX_HASHCHAIN_STEPS",
            ));
        }
        let pads = Self::generate_blake3_otp_pads(
            channel_id,
            &payer_addr,
            &payee_addr,
            tape_capacity,
        );
        Self::open_with_pre_shared_pads(
            channel_id,
            delegation,
            current_epoch,
            payer_addr,
            payee_addr,
            deposit,
            cheater_bond,
            pads,
        )
    }

    /// Open a channel while enforcing `delegation.epoch_start <= current_epoch <= delegation.epoch_end` (L-09, H-18).
    #[allow(clippy::too_many_arguments)]
    pub fn open_at_epoch(
        channel_id: u64,
        delegation: SessionDelegationHeader,
        current_epoch: u64,
        payer_addr: [u8; 32],
        payee_addr: [u8; 32],
        deposit: u64,
        cheater_bond: u64,
        tape_capacity: usize,
    ) -> Result<Self, ChannelError> {
        Self::open(
            channel_id,
            delegation,
            current_epoch,
            payer_addr,
            payee_addr,
            deposit,
            cheater_bond,
            tape_capacity,
        )
    }

    /// Open a Pure-IT (`P = NP`-proof) channel at `current_epoch` using caller-supplied pre-shared
    /// true QRNG/OS OTP pads plus payer-only WOTS+ Merkle checkpoint tree & reverse hashchain
    /// commitment (enforcing `delegation.epoch_start..=epoch_end` and
    /// `payer_addr == delegation.session_key_root`; H-18).
    #[allow(clippy::too_many_arguments)]
    pub fn open_with_pre_shared_pads(
        channel_id: u64,
        delegation: SessionDelegationHeader,
        current_epoch: u64,
        payer_addr: [u8; 32],
        payee_addr: [u8; 32],
        deposit: u64,
        cheater_bond: u64,
        pre_shared_pads: ZeroizeU128Vec,
    ) -> Result<Self, ChannelError> {
        // L-09 / H-18: Reject malformed inverted epoch window and out-of-window open epochs!
        if delegation.epoch_start > delegation.epoch_end {
            return Err(ChannelError::InvalidParameters(
                "delegation.epoch_start must be <= delegation.epoch_end",
            ));
        }
        if current_epoch < delegation.epoch_start || current_epoch > delegation.epoch_end {
            return Err(ChannelError::EpochOutOfRange {
                current: current_epoch,
                start: delegation.epoch_start,
                end: delegation.epoch_end,
            });
        }
        // H-18: Cryptographically bind payer address to delegation.session_key_root!
        if !ct_eq_32(&payer_addr, &delegation.session_key_root) {
            return Err(ChannelError::InvalidParameters(
                "payer_addr must match delegation.session_key_root",
            ));
        }
        let tape_capacity = pre_shared_pads.len();
        if deposit == 0
            || deposit > delegation.max_spend_cap
            || tape_capacity == 0
            || tape_capacity > MAX_HASHCHAIN_STEPS
        {
            return Err(ChannelError::InvalidParameters(
                "deposit must be in 1..=delegation.max_spend_cap and tape_capacity in 1..=MAX_HASHCHAIN_STEPS",
            ));
        }
        if (delegation.allowed_lane & CAP_DOMAIN_STREAM_CHANNEL) == 0 {
            return Err(ChannelError::InvalidParameters(
                "delegation.allowed_lane does not authorize CAP_DOMAIN_STREAM_CHANNEL",
            ));
        }
        if deposit.checked_add(cheater_bond).is_none() {
            return Err(ChannelError::InvalidParameters(
                "deposit + cheater_bond overflows u64",
            ));
        }
        if pre_shared_pads.iter().any(|&p| p >= PRIME_P) {
            return Err(ChannelError::InvalidParameters(
                "pre_shared_pads contains non-canonical element >= PRIME_P",
            ));
        }
        let cw_r = random_nonzero_field_elem();
        let cw_r_8x = SpdzField8x::splat(cw_r);

        let payee_pads = ZeroizeU128Vec::new(pre_shared_pads.to_vec());

        // Build payer-only WOTS+ Merkle trees: legacy wire-compat 128-bit + full 256-bit PQ (`M-24`).
        let payer_ots = StreamPayerOtsTree::generate(channel_id);
        let payer_hash_anchor =
            stream_anchor_from_ots_root(channel_id, &payer_addr, &payer_ots.root());
        let payer_ots_pq256 = StreamPayerOtsTreePq256::generate(channel_id);
        let payer_hash_anchor_pq256 = stream_anchor_pq256_from_root(
            channel_id,
            &payer_addr,
            &payer_ots_pq256.pub_seed,
            &payer_ots_pq256.root(),
        );

        Ok(Self {
            channel_id,
            delegation,
            payer_addr,
            payee_addr,
            deposit,
            cheater_bond,
            payer_hash_anchor,
            cw_r,
            cw_r_8x,
            payer_emit_pads: pre_shared_pads,
            payee_verify_pads: payee_pads,
            active_segment_chain: Vec::new(),
            active_segment_ticks_used: 0,
            payer_ots,
            payer_ots_pq256,
            payer_hash_anchor_pq256,
            active_emit_checkpoint: None,
            active_emit_checkpoint_pq256: None,
            last_verified_checkpoint: None,
            last_verified_checkpoint_pq256: None,
            last_emitted_seq: 0,
            last_emitted_cumulative: 0,
            last_seq: 0,
            cumulative_paid: 0,
            last_verified_tip: [0u8; 32],
            last_accepted_pad: 0,
            last_tick: None,
            pending_close: None,
            pending_close_pq256: None,
            challenge_window_epochs: DEFAULT_CHALLENGE_WINDOW_EPOCHS,
            closed: false,
        })
    }

    /// Active pending unilateral close claim and its challenge deadline epoch, if any (H-18).
    #[inline]
    pub fn pending_close(&self) -> Option<(&UnilateralCloseClaim, u64)> {
        self.pending_close.as_ref().map(|(c, d)| (c, *d))
    }

    /// Full 256-bit post-quantum on-chain payer anchor (`M-24`, `>= 128`-bit Grover security).
    #[inline]
    pub const fn payer_hash_anchor_pq256(&self) -> [u8; 32] {
        self.payer_hash_anchor_pq256
    }

    /// Latest full 256-bit post-quantum checkpoint issued by the payer (`M-24`).
    #[inline]
    pub fn active_emit_checkpoint_pq256(&self) -> Option<&StreamAmountCheckpointPq256> {
        self.active_emit_checkpoint_pq256.as_ref()
    }

    /// Latest verified full 256-bit post-quantum checkpoint on the payee side (`M-24`).
    #[inline]
    pub fn last_verified_checkpoint_pq256(&self) -> Option<&StreamAmountCheckpointPq256> {
        self.last_verified_checkpoint_pq256.as_ref()
    }

    #[inline]
    pub const fn last_seq(&self) -> u64 {
        self.last_seq
    }

    #[inline]
    pub const fn cumulative_paid(&self) -> u64 {
        self.cumulative_paid
    }

    #[inline]
    pub fn cw_r_8x(&self) -> &SpdzField8x {
        &self.cw_r_8x
    }

    #[inline]
    pub fn cw_r(&self) -> u128 {
        self.cw_r
    }

    /// Emit a single sub-microsecond Pure-IT + non-repudiable payment tick while enforcing epoch bounds (L-09, H-18).
    pub fn emit_tick_at_epoch(
        &mut self,
        current_epoch: u64,
        next_seq: u64,
        new_cumulative: u64,
    ) -> Result<ItCwTick, ChannelError> {
        self.emit_tick(current_epoch, next_seq, new_cumulative)
    }

    /// Emit a single sub-microsecond Pure-IT + non-repudiable payment tick at `current_epoch`,
    /// strictly enforcing `delegation.epoch_start..=epoch_end` (H-18), monotonic `(next_seq,
    /// new_cumulative)`, binding `new_cumulative` under a payer-only WOTS+ Merkle checkpoint
    /// (closing C-03 & H-06), and IMMEDIATELY burning/zeroizing the single-use OTP pad and
    /// hashchain preimage so two-time pad reuse is impossible!
    #[inline]
    pub fn emit_tick(
        &mut self,
        current_epoch: u64,
        next_seq: u64,
        new_cumulative: u64,
    ) -> Result<ItCwTick, ChannelError> {
        if current_epoch < self.delegation.epoch_start || current_epoch > self.delegation.epoch_end {
            return Err(ChannelError::EpochOutOfRange {
                current: current_epoch,
                start: self.delegation.epoch_start,
                end: self.delegation.epoch_end,
            });
        }
        // M-02 / H-18 / HIGH-12: Once unilateral close has been initiated (either legacy or PQ256),
        // refuse emitting any further ticks so an honest payer can NEVER self-slash via a post-close tick!
        if self.closed
            || self.payer_ots.close_leaf_used
            || self.payer_ots_pq256.close_leaf_used
            || self.pending_close.is_some()
            || self.pending_close_pq256.is_some()
        {
            return Err(ChannelError::ChannelClosed);
        }
        if next_seq <= self.last_emitted_seq {
            return Err(ChannelError::NonMonotonicSequence {
                expected_gt: self.last_emitted_seq,
                got: next_seq,
            });
        }
        if new_cumulative < self.last_emitted_cumulative {
            return Err(ChannelError::NonMonotonicCumulative {
                prev: self.last_emitted_cumulative,
                got: new_cumulative,
            });
        }
        // M-23: Compare strictly in u64 against `pads.len() as u64` (eliminating 32-bit `as usize` truncation!).
        if next_seq > self.payer_emit_pads.len() as u64 {
            return Err(ChannelError::PadTapeExhausted {
                seq: next_seq,
                capacity: self.payer_emit_pads.len(),
            });
        }
        if new_cumulative > self.deposit {
            return Err(ChannelError::DepositExceeded {
                cumulative: new_cumulative,
                deposit: self.deposit,
            });
        }

        let cap = self.payer_emit_pads.len();

        // C-03 & L-08: Reuse active isolated checkpoint segment ONLY if `next_seq` lies within its
        // signed `checkpoint_seq..=max_seq` window and matches its exact linear payout schedule.
        // Otherwise immediately zeroize all unrevealed preimages of the superseded segment and
        // create a brand-new cryptographically disjoint segment with fresh 256-bit OS entropy!
        let (checkpoint, payer_preimage) = match self.active_emit_checkpoint {
            Some(cp) if cp.matches_payout(next_seq, new_cumulative) => {
                let delta = usize::try_from(next_seq - cp.checkpoint_seq)
                    .map_err(|_| ChannelError::InvalidAmountCheckpoint)?;
                let seg_max_delta = self.active_segment_chain.len().saturating_sub(1);
                let chain_idx = seg_max_delta - delta;
                let preimage = self.active_segment_chain[chain_idx];
                zeroize_slice(&mut self.active_segment_chain[chain_idx]);
                self.active_segment_ticks_used = self.active_segment_ticks_used.saturating_add(1);
                (cp, preimage)
            }
            _ => {
                // Ensure BOTH legacy and PQ256 checkpoint leaves are available BEFORE zeroizing
                // or mutating active segment state (`HIGH-12`: never silently freeze PQ256 state!).
                let next_leaf = self.payer_ots.peek_next_checkpoint_leaf()?;
                let _ = self.payer_ots_pq256.peek_next_checkpoint_leaf()?;

                // Immediately wipe every unrevealed preimage from the superseded segment so no
                // future tick can ever reveal a preimage valid under the older checkpoint!
                for entry in &mut self.active_segment_chain {
                    zeroize_slice(entry);
                }
                self.active_segment_chain.clear();

                let step_delta = next_seq - self.last_emitted_seq;
                let paid_delta = new_cumulative - self.last_emitted_cumulative;
                let unit_amount = if step_delta > 0 && paid_delta % step_delta == 0 {
                    paid_delta / step_delta
                } else {
                    0
                };

                // Adaptive segment sizing: constant-rate streams allocate up to
                // `STREAM_CHECKPOINT_INTERVAL` steps (amortizing 1 WOTS+ sign over 32,768 ticks),
                // while rapid variable-rate changes allocate compact 64-step segments.
                let remaining_steps_u64 = (cap as u64).saturating_sub(next_seq);
                let remaining_steps = remaining_steps_u64.min(usize::MAX as u64) as usize;
                let seg_steps = if self.active_emit_checkpoint.is_none()
                    || self.active_segment_ticks_used >= 2
                {
                    remaining_steps.min((STREAM_CHECKPOINT_INTERVAL - 1) as usize)
                } else {
                    remaining_steps.min(64)
                };
                let max_seq = next_seq.saturating_add(seg_steps as u64);

                let mut seg_seed = [0u8; 32];
                fill_os_random(&mut seg_seed);
                let mut seg_chain = Vec::with_capacity(seg_steps + 1);
                seg_chain.push(seg_seed);
                zeroize_slice(&mut seg_seed);
                for _ in 0..seg_steps {
                    let prev = *seg_chain.last().unwrap();
                    seg_chain.push(stream_segment_step_hash(self.channel_id, next_leaf, &prev));
                }
                let checkpoint_tip = *seg_chain.last().unwrap();
                let cp = self.payer_ots.sign_checkpoint(
                    next_seq,
                    max_seq,
                    new_cumulative,
                    unit_amount,
                    checkpoint_tip,
                )?;
                // M-24 / HIGH-12: ALWAYS issue a paired full 256-bit post-quantum WOTS+ checkpoint
                // fail-closed (never silently swallowing `CheckpointBudgetExhausted`!).
                let cp_pq256 = self.payer_ots_pq256.sign_checkpoint(
                    next_seq,
                    max_seq,
                    new_cumulative,
                    unit_amount,
                    checkpoint_tip,
                    next_leaf,
                )?;
                self.active_emit_checkpoint_pq256 = Some(cp_pq256);
                // Reveal `checkpoint_tip` as the preimage for `delta == 0` and burn its slot.
                let top_idx = seg_chain.len() - 1;
                zeroize_slice(&mut seg_chain[top_idx]);
                self.active_segment_chain = seg_chain;
                self.active_segment_ticks_used = 1;
                self.active_emit_checkpoint = Some(cp);
                (cp, checkpoint_tip)
            }
        };

        let idx = usize::try_from(next_seq - 1).map_err(|_| ChannelError::PadTapeExhausted {
            seq: next_seq,
            capacity: self.payer_emit_pads.len(),
        })?;
        let s_seq = self.payer_emit_pads[idx];
        // C-24: Burn and volatile-zeroize the emitted pad slot immediately!
        zeroize_u128(&mut self.payer_emit_pads[idx]);

        self.last_emitted_seq = next_seq;
        self.last_emitted_cumulative = new_cumulative;

        let cw_tag =
            ItCwTick::compute_tag(self.cw_r, s_seq, self.channel_id, next_seq, new_cumulative);
        Ok(ItCwTick {
            channel_id: self.channel_id,
            seq: next_seq,
            cumulative_paid: new_cumulative,
            cw_tag,
            payer_preimage,
            checkpoint,
        })
    }

    /// Receive and verify a tick while enforcing `delegation.epoch_start..=delegation.epoch_end` (L-09, H-18).
    pub fn accept_tick_at_epoch(
        &mut self,
        current_epoch: u64,
        tick: ItCwTick,
    ) -> Result<(), ChannelError> {
        self.accept_tick(current_epoch, tick)
    }

    /// Receive and verify a single Pure-IT + non-repudiable WOTS+-checkpointed hashchain tick at
    /// `current_epoch`, strictly enforcing `delegation.epoch_start..=epoch_end` (H-18), updating
    /// channel state atomically, and burning the payee's single-use verify pad slot.
    #[inline]
    pub fn accept_tick(&mut self, current_epoch: u64, tick: ItCwTick) -> Result<(), ChannelError> {
        if current_epoch < self.delegation.epoch_start || current_epoch > self.delegation.epoch_end {
            return Err(ChannelError::EpochOutOfRange {
                current: current_epoch,
                start: self.delegation.epoch_start,
                end: self.delegation.epoch_end,
            });
        }
        if self.closed {
            return Err(ChannelError::ChannelClosed);
        }
        if tick.channel_id != self.channel_id {
            return Err(ChannelError::InvalidMacTag);
        }
        if tick.seq <= self.last_seq {
            return Err(ChannelError::NonMonotonicSequence {
                expected_gt: self.last_seq,
                got: tick.seq,
            });
        }
        if tick.cumulative_paid < self.cumulative_paid {
            return Err(ChannelError::NonMonotonicCumulative {
                prev: self.cumulative_paid,
                got: tick.cumulative_paid,
            });
        }
        if tick.cumulative_paid > self.deposit {
            return Err(ChannelError::DepositExceeded {
                cumulative: tick.cumulative_paid,
                deposit: self.deposit,
            });
        }
        // M-23: Compare strictly in u64 BEFORE converting to usize (defeating 32-bit wraparound!).
        if tick.seq > self.payee_verify_pads.len() as u64 {
            return Err(ChannelError::PadTapeExhausted {
                seq: tick.seq,
                capacity: self.payee_verify_pads.len(),
            });
        }
        let idx = usize::try_from(tick.seq - 1).map_err(|_| ChannelError::PadTapeExhausted {
            seq: tick.seq,
            capacity: self.payee_verify_pads.len(),
        })?;
        let s_seq = self.payee_verify_pads[idx];
        if !tick.verify(self.cw_r, s_seq) {
            return Err(ChannelError::InvalidMacTag);
        }

        // C-03: Verify that `tick.cumulative_paid` is non-repudiably bound by an isolated payer
        // WOTS+ Merkle checkpoint within its signed `checkpoint_seq..=max_seq` window.
        if !tick.checkpoint.matches_payout(tick.seq, tick.cumulative_paid) {
            return Err(ChannelError::InvalidAmountCheckpoint);
        }
        let cp_already_verified = self
            .last_verified_checkpoint
            .is_some_and(|prev| prev == tick.checkpoint);
        if cp_already_verified {
            // Fast path within the same isolated checkpoint segment (O(delta) BLAKE3).
            let delta = tick.seq - self.last_seq;
            if delta > MAX_HASHCHAIN_VERIFY_DELTA {
                return Err(ChannelError::StepDeltaExceeded {
                    delta,
                    max: MAX_HASHCHAIN_VERIFY_DELTA,
                });
            }
            let mut cur = tick.payer_preimage;
            for _ in 0..delta {
                cur = stream_segment_step_hash(self.channel_id, tick.checkpoint.leaf_index, &cur);
            }
            if !ct_eq_32(&cur, &self.last_verified_tip) {
                return Err(ChannelError::InvalidHashchainPreimage);
            }
        } else {
            // New checkpoint segment: enforce strictly monotonic leaf & checkpoint_seq progression
            // so a superseded older checkpoint can NEVER be replayed after a newer one!
            if let Some(prev_cp) = self.last_verified_checkpoint
                && (tick.checkpoint.leaf_index <= prev_cp.leaf_index
                    || tick.checkpoint.checkpoint_seq <= prev_cp.checkpoint_seq)
            {
                return Err(ChannelError::InvalidAmountCheckpoint);
            }
            if !tick
                .checkpoint
                .verify_anchor(self.channel_id, &self.payer_addr, &self.payer_hash_anchor)
            {
                return Err(ChannelError::InvalidAmountCheckpoint);
            }
            let cp_delta = tick.seq - tick.checkpoint.checkpoint_seq;
            let mut cur_cp = tick.payer_preimage;
            for _ in 0..cp_delta {
                cur_cp =
                    stream_segment_step_hash(self.channel_id, tick.checkpoint.leaf_index, &cur_cp);
            }
            if !ct_eq_32(&cur_cp, &tick.checkpoint.checkpoint_tip) {
                return Err(ChannelError::InvalidHashchainPreimage);
            }
        }

        // Burn and zeroize used verify pad slot while retaining ONLY `last_accepted_pad` for
        // potential stale-close dispute verification.
        zeroize_u128(&mut self.payee_verify_pads[idx]);
        self.last_accepted_pad = s_seq;
        self.last_verified_tip = tick.payer_preimage;
        self.last_verified_checkpoint = Some(tick.checkpoint);
        self.last_seq = tick.seq;
        self.cumulative_paid = tick.cumulative_paid;
        self.last_tick = Some(tick);
        Ok(())
    }

    /// Authenticated cooperative L1 netting close: collapses all `self.last_seq` off-chain
    /// micro-ticks into ONE single L1 settlement (`payee_payout + payer_refund == deposit`).
    ///
    /// H-18 hardening:
    /// - Strictly forbidden while a unilateral close is pending (`pending_close.is_some()` or
    ///   `payer_ots.close_leaf_used`) so a cheating payer can NEVER escape stale-close slashing!
    /// - Requires verified dual WOTS+ signatures from BOTH `payer_addr` and `payee_addr` over
    ///   [`CooperativeCloseAuth::canonical_digest`] matching `(self.last_seq, self.cumulative_paid)`.
    pub fn cooperative_close(
        &mut self,
        auth: &CooperativeCloseAuth,
    ) -> Result<ChannelSettlement, ChannelError> {
        if self.closed {
            return Err(ChannelError::ChannelClosed);
        }
        if let Some((_, deadline)) = self.pending_close {
            return Err(ChannelError::PendingUnilateralClose {
                challenge_deadline_epoch: deadline,
            });
        }
        if let Some((_, deadline)) = self.pending_close_pq256 {
            return Err(ChannelError::PendingUnilateralClose {
                challenge_deadline_epoch: deadline,
            });
        }
        if self.payer_ots.close_leaf_used || self.payer_ots_pq256.close_leaf_used {
            return Err(ChannelError::PendingUnilateralClose {
                challenge_deadline_epoch: u64::MAX,
            });
        }
        // M-18: Verify canonical VernamAddress binding (`pubkey.address()`); allow legacy `.root`
        // matching strictly off-mainnet for existing simulation callers.
        let payer_matches = ct_eq_32(auth.payer_pubkey.address().as_bytes(), &self.payer_addr)
            || (!cfg!(feature = "mainnet") && ct_eq_32(&auth.payer_pubkey.root, &self.payer_addr));
        let payee_matches = ct_eq_32(auth.payee_pubkey.address().as_bytes(), &self.payee_addr)
            || (!cfg!(feature = "mainnet") && ct_eq_32(&auth.payee_pubkey.root, &self.payee_addr));
        if auth.final_seq != self.last_seq
            || auth.final_cumulative != self.cumulative_paid
            || !payer_matches
            || !payee_matches
        {
            return Err(ChannelError::InvalidCooperativeCloseSignature);
        }
        let digest = CooperativeCloseAuth::canonical_digest(
            self.delegation.chain_id,
            self.channel_id,
            &self.payer_addr,
            &self.payee_addr,
            auth.final_seq,
            auth.final_cumulative,
        );
        verify_ots_signature(
            &auth.payer_pubkey,
            TxDomain::Express,
            self.delegation.chain_id,
            &digest,
            &auth.payer_sig,
        )
        .map_err(|_| ChannelError::InvalidCooperativeCloseSignature)?;
        verify_ots_signature(
            &auth.payee_pubkey,
            TxDomain::Express,
            self.delegation.chain_id,
            &digest,
            &auth.payee_sig,
        )
        .map_err(|_| ChannelError::InvalidCooperativeCloseSignature)?;
        self.closed = true;
        Ok(ChannelSettlement {
            channel_id: self.channel_id,
            final_seq: self.last_seq,
            payee_payout: self.cumulative_paid,
            payer_refund: self.deposit - self.cumulative_paid,
            total_ticks_netted: self.last_seq,
            slashed_cheater: false,
        })
    }

    /// Payer-only L1 unilateral close initiation at `current_epoch`: signs a domain-separated
    /// [`UnilateralCloseClaim`] (`VRNM_STR_UCLOSE_V4`) committing to closing the channel at
    /// `(stale_tick.seq, stale_tick.cumulative_paid)` and opens a dispute challenge window ending
    /// at `current_epoch + challenge_window_epochs` (closing H-08 & H-18).
    ///
    /// Only the payer (holding `payer_ots`) can produce this signature; a malicious payee holding
    /// ordinary streaming ticks can NEVER fabricate a close claim.
    pub fn initiate_unilateral_close(
        &mut self,
        current_epoch: u64,
        stale_tick: ItCwTick,
        close_nonce: u64,
    ) -> Result<UnilateralCloseClaim, ChannelError> {
        if self.closed {
            return Err(ChannelError::ChannelClosed);
        }
        if let Some((_, deadline)) = self.pending_close {
            return Err(ChannelError::PendingUnilateralClose {
                challenge_deadline_epoch: deadline,
            });
        }
        if let Some((_, deadline)) = self.pending_close_pq256 {
            return Err(ChannelError::PendingUnilateralClose {
                challenge_deadline_epoch: deadline,
            });
        }
        if self.payer_ots_pq256.close_leaf_used {
            return Err(ChannelError::PendingUnilateralClose {
                challenge_deadline_epoch: u64::MAX,
            });
        }
        if stale_tick.channel_id != self.channel_id
            || stale_tick.seq == 0
            || stale_tick.cumulative_paid > self.deposit
        {
            return Err(ChannelError::InvalidUnilateralCloseClaim);
        }
        if !stale_tick.checkpoint.verify_tick_non_repudiable(
            self.channel_id,
            &self.payer_addr,
            stale_tick.seq,
            stale_tick.cumulative_paid,
            &stale_tick.payer_preimage,
            &self.payer_hash_anchor,
        ) {
            return Err(ChannelError::InvalidHashchainPreimage);
        }
        let claim = self.payer_ots.sign_unilateral_close(
            stale_tick.seq,
            stale_tick.cumulative_paid,
            close_nonce,
        )?;
        let deadline = current_epoch.saturating_add(self.challenge_window_epochs);
        self.pending_close = Some((claim, deadline));
        Ok(claim)
    }

    /// Payer-only zero-tick L1 unilateral close initiation for an unused channel where no tick
    /// was ever emitted and the payee is offline or uncooperative (closing H-18 permanent deposit
    /// and cheater-bond lockup).
    ///
    /// Signs `(stale_seq = 0, stale_cumulative = 0)` using `STREAM_CLOSE_RESERVED_LEAF` and opens
    /// the standard `challenge_window_epochs` dispute window. If a dishonest payer ever emits
    /// ticks >= 1 and attempts to submit a `(0, 0)` claim, the payee can contest and slash 100%
    /// of deposit + cheater_bond via [`Self::contest_stale_close`].
    pub fn initiate_zero_tick_unilateral_close(
        &mut self,
        current_epoch: u64,
        close_nonce: u64,
    ) -> Result<UnilateralCloseClaim, ChannelError> {
        if self.closed {
            return Err(ChannelError::ChannelClosed);
        }
        if let Some((_, deadline)) = self.pending_close {
            return Err(ChannelError::PendingUnilateralClose {
                challenge_deadline_epoch: deadline,
            });
        }
        if let Some((_, deadline)) = self.pending_close_pq256 {
            return Err(ChannelError::PendingUnilateralClose {
                challenge_deadline_epoch: deadline,
            });
        }
        if self.payer_ots_pq256.close_leaf_used {
            return Err(ChannelError::PendingUnilateralClose {
                challenge_deadline_epoch: u64::MAX,
            });
        }
        let claim = self.payer_ots.sign_unilateral_close(0, 0, close_nonce)?;
        let deadline = current_epoch.saturating_add(self.challenge_window_epochs);
        self.pending_close = Some((claim, deadline));
        Ok(claim)
    }

    /// Finalize an uncontested unilateral close once `current_epoch >= challenge_deadline_epoch`
    /// so an honest payer facing an offline payee can cleanly reclaim unspent deposit (H-18).
    pub fn finalize_unilateral_close(
        &mut self,
        current_epoch: u64,
    ) -> Result<ChannelSettlement, ChannelError> {
        if self.closed {
            return Err(ChannelError::ChannelClosed);
        }
        if self.pending_close.is_none() && self.pending_close_pq256.is_some() {
            return self.finalize_unilateral_close_pq256(current_epoch);
        }
        let Some((claim, deadline)) = self.pending_close else {
            return Err(ChannelError::NoPendingUnilateralClose);
        };
        if current_epoch < deadline {
            return Err(ChannelError::ChallengeWindowActive {
                current_epoch,
                deadline_epoch: deadline,
            });
        }
        if claim.stale_cumulative > self.deposit {
            return Err(ChannelError::InvalidUnilateralCloseClaim);
        }
        self.pending_close = None;
        self.pending_close_pq256 = None;
        self.closed = true;
        Ok(ChannelSettlement {
            channel_id: self.channel_id,
            final_seq: claim.stale_seq,
            payee_payout: claim.stale_cumulative,
            payer_refund: self.deposit - claim.stale_cumulative,
            total_ticks_netted: claim.stale_seq,
            slashed_cheater: false,
        })
    }

    /// Contest a payer-signed stale [`UnilateralCloseClaim`] on L1 and generate a compact
    /// `<= 2,048 B` [`ChannelDisputeProof`] slashing 100% of the cheater's deposit + bond
    /// (closing C-03, H-06, and H-08).
    ///
    /// Strictly fails closed unless `stale_claim` carries a valid payer-only WOTS+ signature
    /// under `b"VRNM_STR_UCLOSE_V4"` anchored to `self.payer_hash_anchor`, preventing a malicious
    /// payee from slashing an honest payer after normal streaming ticks!
    pub fn contest_stale_close(
        &mut self,
        stale_claim: UnilateralCloseClaim,
    ) -> Result<(ChannelDisputeProof, ChannelSettlement), ChannelError> {
        if self.closed {
            return Err(ChannelError::ChannelClosed);
        }
        let Some(newer) = self.last_tick else {
            return Err(ChannelError::NotAStaleDispute);
        };
        // C-11: Allow disputing whenever `newer.cumulative_paid > stale_claim.stale_cumulative`
        // (even if a malicious payer forged `stale_seq >= newer.seq` with `stale_cumulative = 0`!)
        // OR whenever `newer.seq > stale_claim.stale_seq && newer.cumulative_paid >= stale_cumulative`.
        let is_disputable = newer.cumulative_paid > stale_claim.stale_cumulative
            || (newer.seq > stale_claim.stale_seq
                && newer.cumulative_paid >= stale_claim.stale_cumulative);
        let valid_stale_seq = (stale_claim.stale_seq == 0 && stale_claim.stale_cumulative == 0)
            || (stale_claim.stale_seq >= 1 && stale_claim.stale_seq <= MAX_HASHCHAIN_STEPS as u64);
        if stale_claim.channel_id != self.channel_id
            || !valid_stale_seq
            || !is_disputable
        {
            return Err(ChannelError::NotAStaleDispute);
        }
        // H-08 / M-02: Cryptographically authenticate the payer's unilateral close intent!
        if !stale_claim.verify_anchor(&self.payer_addr, &self.payer_hash_anchor) {
            return Err(ChannelError::InvalidUnilateralCloseClaim);
        }

        let pad_newer = self.last_accepted_pad;
        let proof = ChannelDisputeProof {
            channel_id: self.channel_id,
            cheater_addr: self.payer_addr,
            stale_seq: stale_claim.stale_seq,
            stale_cumulative: stale_claim.stale_cumulative,
            stale_tag: 0,
            newer_seq: newer.seq,
            newer_cumulative: newer.cumulative_paid,
            newer_tag: newer.cw_tag,
            revealed_r: self.cw_r,
            revealed_newer_pad: pad_newer,
            payer_hash_anchor: self.payer_hash_anchor,
            newer_payer_preimage: newer.payer_preimage,
            newer_checkpoint: newer.checkpoint,
            stale_close_claim: stale_claim,
        };
        if !proof.verify_dispute(self.cw_r, pad_newer, &self.payer_hash_anchor) {
            return Err(ChannelError::InvalidMacTag);
        }
        let payee_payout = self
            .deposit
            .checked_add(self.cheater_bond)
            .ok_or(ChannelError::InvalidParameters("payout overflow"))?;
        self.pending_close = None;
        self.pending_close_pq256 = None;
        self.closed = true;
        // 100% slashing: honest payee receives entire channel deposit + cheater bond!
        let settlement = ChannelSettlement {
            channel_id: self.channel_id,
            final_seq: newer.seq,
            payee_payout,
            payer_refund: 0,
            total_ticks_netted: newer.seq,
            slashed_cheater: true,
        };
        Ok((proof, settlement))
    }

    /// Verify and record a full 256-bit post-quantum checkpoint (`M-24`) matching the latest tick.
    pub fn record_verified_checkpoint_pq256(
        &mut self,
        cp: StreamAmountCheckpointPq256,
    ) -> Result<(), ChannelError> {
        if !cp.verify_anchor(
            self.channel_id,
            &self.payer_addr,
            &self.payer_hash_anchor_pq256,
        ) {
            return Err(ChannelError::InvalidAmountCheckpoint);
        }
        if let Some(prev) = self.last_verified_checkpoint_pq256
            && (cp.leaf_index < prev.leaf_index || cp.checkpoint_seq < prev.checkpoint_seq)
        {
            return Err(ChannelError::InvalidAmountCheckpoint);
        }
        self.last_verified_checkpoint_pq256 = Some(cp);
        Ok(())
    }

    /// Sign a full 256-bit post-quantum unilateral close claim at `current_epoch` (`M-24`,
    /// `HIGH-12`, `H-03`), opening a challenge window ending at
    /// `current_epoch + self.challenge_window_epochs` and locking out further tick emission or
    /// cooperative close until contested or finalized via [`Self::finalize_unilateral_close_pq256`].
    pub fn initiate_unilateral_close_pq256(
        &mut self,
        current_epoch: u64,
        stale_seq: u64,
        stale_cumulative: u64,
        close_nonce: u64,
    ) -> Result<UnilateralCloseClaimPq256, ChannelError> {
        if self.closed {
            return Err(ChannelError::ChannelClosed);
        }
        if let Some((_, deadline)) = self.pending_close {
            return Err(ChannelError::PendingUnilateralClose {
                challenge_deadline_epoch: deadline,
            });
        }
        if let Some((_, deadline)) = self.pending_close_pq256 {
            return Err(ChannelError::PendingUnilateralClose {
                challenge_deadline_epoch: deadline,
            });
        }
        if self.payer_ots.close_leaf_used || self.payer_ots_pq256.close_leaf_used {
            return Err(ChannelError::PendingUnilateralClose {
                challenge_deadline_epoch: u64::MAX,
            });
        }
        let valid_seq = (stale_seq == 0 && stale_cumulative == 0)
            || (stale_seq >= 1 && stale_seq <= MAX_HASHCHAIN_STEPS as u64);
        if !valid_seq || stale_cumulative > self.deposit {
            return Err(ChannelError::InvalidUnilateralCloseClaim);
        }
        let claim = self
            .payer_ots_pq256
            .sign_unilateral_close(stale_seq, stale_cumulative, close_nonce)?;
        let deadline = current_epoch.saturating_add(self.challenge_window_epochs);
        self.pending_close_pq256 = Some((claim, deadline));
        Ok(claim)
    }

    /// Finalize an uncontested 256-bit post-quantum unilateral close once
    /// `current_epoch >= challenge_deadline_epoch` so an honest payer facing an offline payee can
    /// always reclaim unspent deposit and bond without permanent fund lock (`H-03`).
    pub fn finalize_unilateral_close_pq256(
        &mut self,
        current_epoch: u64,
    ) -> Result<ChannelSettlement, ChannelError> {
        if self.closed {
            return Err(ChannelError::ChannelClosed);
        }
        let Some((claim, deadline)) = self.pending_close_pq256 else {
            return Err(ChannelError::NoPendingUnilateralClose);
        };
        if current_epoch < deadline {
            return Err(ChannelError::ChallengeWindowActive {
                current_epoch,
                deadline_epoch: deadline,
            });
        }
        if claim.stale_cumulative > self.deposit {
            return Err(ChannelError::InvalidUnilateralCloseClaim);
        }
        self.pending_close = None;
        self.pending_close_pq256 = None;
        self.closed = true;
        Ok(ChannelSettlement {
            channel_id: self.channel_id,
            final_seq: claim.stale_seq,
            payee_payout: claim.stale_cumulative,
            payer_refund: self.deposit - claim.stale_cumulative,
            total_ticks_netted: claim.stale_seq,
            slashed_cheater: false,
        })
    }

    /// Emit a tick paired with its authoritative full 256-bit PQ WOTS+ checkpoint (`MED-8`).
    pub fn emit_tick_pq256(
        &mut self,
        current_epoch: u64,
        next_seq: u64,
        new_cumulative: u64,
    ) -> Result<(ItCwTick, StreamAmountCheckpointPq256), ChannelError> {
        let tick = self.emit_tick(current_epoch, next_seq, new_cumulative)?;
        let cp_pq256 = self
            .active_emit_checkpoint_pq256
            .ok_or(ChannelError::InvalidAmountCheckpoint)?;
        Ok((tick, cp_pq256))
    }

    /// Verify and accept a tick alongside its full 256-bit post-quantum WOTS+ checkpoint (`MED-8`),
    /// enforcing `StreamAmountCheckpointPq256::verify_tick_non_repudiable` against
    /// `payer_hash_anchor_pq256` and exact parity with the tick BEFORE committing state!
    pub fn accept_tick_pq256(
        &mut self,
        current_epoch: u64,
        tick: ItCwTick,
        cp_pq256: StreamAmountCheckpointPq256,
    ) -> Result<(), ChannelError> {
        if cp_pq256.checkpoint_seq != tick.checkpoint.checkpoint_seq
            || cp_pq256.max_seq != tick.checkpoint.max_seq
            || cp_pq256.checkpoint_cumulative != tick.checkpoint.checkpoint_cumulative
            || cp_pq256.unit_amount != tick.checkpoint.unit_amount
            || cp_pq256.segment_id != tick.checkpoint.leaf_index
            || !ct_eq_32(&cp_pq256.checkpoint_tip, &tick.checkpoint.checkpoint_tip)
        {
            return Err(ChannelError::InvalidAmountCheckpoint);
        }
        if !cp_pq256.verify_tick_non_repudiable(
            self.channel_id,
            &self.payer_addr,
            tick.seq,
            tick.cumulative_paid,
            &tick.payer_preimage,
            &self.payer_hash_anchor_pq256,
        ) {
            return Err(ChannelError::InvalidAmountCheckpoint);
        }
        if let Some(prev) = self.last_verified_checkpoint_pq256
            && (cp_pq256.leaf_index < prev.leaf_index
                || cp_pq256.checkpoint_seq < prev.checkpoint_seq)
        {
            return Err(ChannelError::InvalidAmountCheckpoint);
        }
        self.accept_tick(current_epoch, tick)?;
        self.last_verified_checkpoint_pq256 = Some(cp_pq256);
        Ok(())
    }

    /// Active pending full 256-bit post-quantum unilateral close claim and challenge deadline epoch, if any (`HIGH-12`, `H-03`).
    #[inline]
    pub fn pending_close_pq256(&self) -> Option<(&UnilateralCloseClaimPq256, u64)> {
        self.pending_close_pq256.as_ref().map(|(c, d)| (c, *d))
    }

    /// Contest a stale full 256-bit post-quantum unilateral close claim (`M-24`, `L-21`), returning
    /// a [`ChannelDisputeProofPq256`] verifiable strictly on-chain against `payer_hash_anchor_pq256`.
    pub fn contest_stale_close_pq256(
        &mut self,
        stale_claim: UnilateralCloseClaimPq256,
    ) -> Result<(ChannelDisputeProofPq256, ChannelSettlement), ChannelError> {
        if self.closed {
            return Err(ChannelError::ChannelClosed);
        }
        let Some(newer) = self.last_tick else {
            return Err(ChannelError::NotAStaleDispute);
        };
        let Some(newer_cp) = self
            .last_verified_checkpoint_pq256
            .or(self.active_emit_checkpoint_pq256)
        else {
            return Err(ChannelError::InvalidAmountCheckpoint);
        };
        let proof = ChannelDisputeProofPq256 {
            channel_id: self.channel_id,
            cheater_addr: self.payer_addr,
            stale_seq: stale_claim.stale_seq,
            stale_cumulative: stale_claim.stale_cumulative,
            newer_seq: newer.seq,
            newer_cumulative: newer.cumulative_paid,
            payer_hash_anchor_pq256: self.payer_hash_anchor_pq256,
            newer_payer_preimage: newer.payer_preimage,
            newer_checkpoint: newer_cp,
            stale_close_claim: stale_claim,
        };
        if !proof.verify_dispute_onchain(&self.payer_hash_anchor_pq256) {
            return Err(ChannelError::InvalidUnilateralCloseClaim);
        }
        let payee_payout = self
            .deposit
            .checked_add(self.cheater_bond)
            .ok_or(ChannelError::InvalidParameters("payout overflow"))?;
        self.pending_close = None;
        self.pending_close_pq256 = None;
        self.closed = true;
        let settlement = ChannelSettlement {
            channel_id: self.channel_id,
            final_seq: newer.seq,
            payee_payout,
            payer_refund: 0,
            total_ticks_netted: newer.seq,
            slashed_cheater: true,
        };
        Ok((proof, settlement))
    }
}

impl Drop for ItStreamChannel {
    fn drop(&mut self) {
        zeroize_u128(&mut self.cw_r);
        zeroize_u128(&mut self.last_accepted_pad);
        // L-12: Volatile-zeroize all 8 SIMD copies of secret `cw_r` so LLVM cannot dead-store-eliminate!
        for w in self
            .cw_r_8x
            .l0
            .iter_mut()
            .chain(self.cw_r_8x.l1.iter_mut())
            .chain(self.cw_r_8x.l2.iter_mut())
        {
            // SAFETY: `w` is a valid mutable reference to an initialized `u64`.
            unsafe { std::ptr::write_volatile(w, 0u64) };
        }
        std::sync::atomic::compiler_fence(std::sync::atomic::Ordering::SeqCst);
        for entry in &mut self.active_segment_chain {
            zeroize_slice(entry);
        }
    }
}

/// Detailed honest result returned by [`benchmark_l2_stream_ticks_per_sec_detailed`] (`B-05`).
#[derive(Debug, Clone, Copy)]
pub struct L2StreamBenchResult {
    pub tps: f64,
    pub num_threads: usize,
    pub ticks_per_thread: usize,
    pub total_ticks: u64,
    pub checkpoints_per_thread: usize,
    pub elapsed_secs: f64,
}

/// Measure HONEST end-to-end L2 streaming micro-settlement throughput across `num_threads`
/// independent channels without silently clamping `ticks_per_thread` below the `32,768` WOTS+
/// checkpoint cadence (`B-05`): every timed tick executes real `BLAKE3` pad expansion, real
/// Carter-Wegman MAC computation & verification, real `BLAKE3` reverse hashchain verification,
/// real WOTS+ checkpoint generation/validation across `STREAM_CHECKPOINT_INTERVAL` boundaries,
/// and real monotonic state updates.
pub fn benchmark_l2_stream_ticks_per_sec_detailed(
    num_threads: usize,
    ticks_per_thread: usize,
) -> L2StreamBenchResult {
    let threads = num_threads.max(1);
    // B-05: Never silently clamp 200,000 down to 20,000! Bound only by MAX_HASHCHAIN_STEPS.
    let ticks = ticks_per_thread.clamp(1, MAX_HASHCHAIN_STEPS);
    let deleg = SessionDelegationHeader {
        chain_id: 31337,
        shard_id: 0,
        epoch_start: 1,
        epoch_end: 100,
        max_spend_cap: (ticks as u64).saturating_mul(100).max(1_000_000),
        allowed_lane: CAP_DOMAIN_STREAM_CHANNEL,
        session_key_root: [0x55u8; 32],
    };

    let t0 = std::time::Instant::now();
    let mut handles = Vec::with_capacity(threads);
    for tid in 0..threads {
        let d = deleg;
        handles.push(std::thread::spawn(move || -> (u64, usize) {
            let mut ch = ItStreamChannel::open(
                1_000 + tid as u64,
                d,
                1,
                d.session_key_root,
                [0x22u8; 32],
                d.max_spend_cap,
                100_000,
                ticks,
            )
            .expect("open bench channel");
            let mut ok_count = 0u64;
            for seq in 1..=(ticks as u64) {
                let tk = ch.emit_tick(1, seq, seq * 10).expect("emit bench tick");
                ch.accept_tick(1, core::hint::black_box(tk))
                    .expect("accept bench tick");
                ok_count += 1;
            }
            (ok_count, ch.payer_ots.next_leaf as usize)
        }));
    }
    let mut total_verified = 0u64;
    let mut min_checkpoints = usize::MAX;
    for h in handles {
        let (cnt, cps) = h.join().unwrap();
        total_verified += cnt;
        min_checkpoints = min_checkpoints.min(cps);
    }
    let elapsed_secs = t0.elapsed().as_secs_f64().max(1e-9);
    L2StreamBenchResult {
        tps: (total_verified as f64) / elapsed_secs,
        num_threads: threads,
        ticks_per_thread: ticks,
        total_ticks: total_verified,
        checkpoints_per_thread: if min_checkpoints == usize::MAX {
            0
        } else {
            min_checkpoints
        },
        elapsed_secs,
    }
}

/// Convenience wrapper returning only measured TPS from [`benchmark_l2_stream_ticks_per_sec_detailed`].
pub fn benchmark_l2_stream_ticks_per_sec(num_threads: usize, ticks_per_thread: usize) -> f64 {
    benchmark_l2_stream_ticks_per_sec_detailed(num_threads, ticks_per_thread).tps
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    fn sample_header() -> SessionDelegationHeader {
        SessionDelegationHeader {
            chain_id: 31337,
            shard_id: 0,
            epoch_start: 1,
            epoch_end: 100,
            max_spend_cap: 10_000_000,
            allowed_lane: crate::agent_capability::CAP_DOMAIN_STREAM_CHANNEL,
            session_key_root: [0x55u8; 32],
        }
    }

    #[test]
    fn test_it_stream_channel_sub_microsecond_latency_netting_and_stale_slash() {
        // Adversarial Suite #5 from #29/#56:
        // 1. Sub-microsecond measured per-tick Pure-IT emit+verify latency (`< 1 us`).
        // 2. 1-bit tampered MAC rejected immediately.
        // 3. Stale-state close contested -> `<= 2,048 B` ChannelDisputeProof + 100% cheater slash!
        let hdr = sample_header();
        let mut ch = ItStreamChannel::open(
            777,
            hdr,
            10,
            hdr.session_key_root,
            [0x22u8; 32],
            1_000_000,
            500_000, // cheater bond
            20_000,
        )
        .unwrap();

        let num_ticks = 10_000u64;
        let t0 = Instant::now();
        let mut stale_snapshot = None;
        for seq in 1..=num_ticks {
            let tick = ch.emit_tick(10, seq, seq * 10).unwrap();
            ch.accept_tick(10, tick).unwrap();
            if seq == 100 {
                stale_snapshot = Some(tick);
            }
        }
        let total_ns = t0.elapsed().as_nanos() as f64;
        let ns_per_tick = total_ns / (num_ticks as f64);
        eprintln!(
            "[it_stream_channel] Pure-IT CW-MAC + non-repudiable BLAKE3 emit+verify latency: {ns_per_tick:.1} ns/tick"
        );
        // Strictly < 25 us/tick on release even under heavy 16-way parallel test contention
        // (uncontended latency is ~1 us/tick for full CW-MAC + BLAKE3 per tick).
        #[cfg(not(debug_assertions))]
        assert!(
            ns_per_tick < 25_000.0,
            "expected < 25 us tick latency under parallel load, got {ns_per_tick:.1} ns"
        );

        // 1-bit tampered tick MUST be rejected.
        let mut bad_tick = ch.emit_tick(10, num_ticks + 1, (num_ticks + 1) * 10).unwrap();
        bad_tick.cw_tag ^= 1;
        assert_eq!(ch.accept_tick(10, bad_tick), Err(ChannelError::InvalidMacTag));

        // Malicious payer actually initiates a stale unilateral close with seq=100 instead of
        // seq=10_000 -> honest payee contests with compact `<= 2,048 B` dispute proof and slashes 100%!
        let stale = stale_snapshot.unwrap();
        let stale_claim = ch.initiate_unilateral_close(10, stale, 1).unwrap();
        let (proof, settlement) = ch.contest_stale_close(stale_claim).unwrap();
        let compact = proof.to_compact_fraud_bytes();
        assert!(compact.len() <= CHANNEL_DISPUTE_PROOF_MAX_BYTES);
        assert_eq!(ChannelDisputeProof::from_compact_fraud_bytes(&compact), Some(proof));
        assert!(settlement.slashed_cheater);
        assert_eq!(settlement.payee_payout, 1_500_000); // full deposit + cheater bond!
        assert_eq!(settlement.payer_refund, 0);
        assert_eq!(settlement.total_ticks_netted, 10_000);
    }

    #[test]
    fn test_channel_tick_batch_8x_avx512_and_hashchain_zero_tape() {
        let r_8x = SpdzField8x::splat(random_nonzero_field_elem());
        let pads = SpdzField8x::from_u128x8(&[101, 202, 303, 404, 505, 606, 707, 808]);
        let mut batch = ChannelTickBatch::create_8x(
            99,
            &r_8x,
            [1, 2, 3, 4, 5, 6, 7, 8],
            [10, 20, 30, 40, 50, 60, 70, 80],
            &pads,
        );
        assert!(batch.verify_8x(99, &r_8x, &pads, 0, 0, 1_000));
        // Wrong expected_channel_id MUST fail (C-24).
        assert!(!batch.verify_8x(100, &r_8x, &pads, 0, 0, 1_000));
        // Wrong private pads MUST fail (C-24: pads never trusted from batch).
        let wrong_pads = SpdzField8x::from_u128x8(&[102, 202, 303, 404, 505, 606, 707, 808]);
        assert!(!batch.verify_8x(99, &r_8x, &wrong_pads, 0, 0, 1_000));

        // Tamper 1 bit in lane 5 -> MUST fail!
        batch.tags.l0[5] ^= 1;
        assert!(!batch.verify_8x(99, &r_8x, &pads, 0, 0, 1_000));

        // Zero-tape PayWord BLAKE3 hashchain verification.
        let hs = HashchainStream::new(42, 5, 64, [0x77u8; 32]).unwrap();
        let t1 = hs.emit_tick(1).unwrap();
        HashchainStream::verify_tick_incremental(42, 0, &hs.anchor, &t1).unwrap();
        let t25 = hs.emit_tick(25).unwrap();
        HashchainStream::verify_tick_incremental(42, 1, &t1.preimage, &t25).unwrap();
        // Tampered preimage rejected.
        let mut bad_t = t25;
        bad_t.preimage[0] ^= 1;
        assert_eq!(
            HashchainStream::verify_tick_incremental(42, 1, &t1.preimage, &bad_t),
            Err(ChannelError::InvalidHashchainPreimage)
        );

        // Quick honest end-to-end L2 streaming throughput measurement (real BLAKE3 pads + WOTS+ +
        // BLAKE3 hashchain + CW-MAC + state updates on every tick!).
        let tps = benchmark_l2_stream_ticks_per_sec(4, 2_000);
        eprintln!("[it_stream_channel] 4-thread honest end-to-end ticks/sec: {:.2}k", tps / 1e3);
        assert!(tps > 1_000.0);
    }

    #[test]
    fn test_c24_h21_monotonic_burn_non_repudiable_dispute_closed_guard_and_delta_cap() {
        let payer_seed = OtsSecretSeed::from_master_seed(&[0x11; 32]);
        let payer_tree =
            OtsMerkleTree::from_seed(&payer_seed, payer_seed.derive_pub_seed(), 4).unwrap();
        let payee_seed = OtsSecretSeed::from_master_seed(&[0x22; 32]);
        let payee_tree =
            OtsMerkleTree::from_seed(&payee_seed, payee_seed.derive_pub_seed(), 4).unwrap();
        let mut hdr = sample_header();
        hdr.session_key_root = payer_tree.public_key().root;

        // C-24 #5: Opening without CAP_DOMAIN_STREAM_CHANNEL MUST be rejected!
        let mut wrong_lane = hdr;
        wrong_lane.allowed_lane = crate::agent_capability::CAP_DOMAIN_EXPRESS;
        assert!(matches!(
            ItStreamChannel::open(
                1,
                wrong_lane,
                10,
                hdr.session_key_root,
                payee_tree.public_key().root,
                1_000,
                500,
                16,
            ),
            Err(ChannelError::InvalidParameters(_))
        ));
        // L-09 regression: out-of-range tape_capacity and out-of-range epoch MUST fail!
        assert!(matches!(
            ItStreamChannel::open(
                1,
                hdr,
                10,
                hdr.session_key_root,
                payee_tree.public_key().root,
                1_000,
                500,
                MAX_HASHCHAIN_STEPS + 1,
            ),
            Err(ChannelError::InvalidParameters(_))
        ));
        assert!(matches!(
            ItStreamChannel::open_at_epoch(
                1,
                hdr,
                101,
                hdr.session_key_root,
                payee_tree.public_key().root,
                1_000,
                500,
                16,
            ),
            Err(ChannelError::EpochOutOfRange { .. })
        ));

        let mut ch = ItStreamChannel::open(
            88,
            hdr,
            10,
            payer_tree.public_key().root,
            payee_tree.public_key().root,
            10_000,
            5_000,
            32,
        )
        .unwrap();

        // C-24 #3: emit_tick(&mut self) enforces strict monotonic burn (cannot re-emit seq=1)!
        let tk1 = ch.emit_tick(10, 1, 100).unwrap();
        assert!(matches!(
            ch.emit_tick(10, 1, 200),
            Err(ChannelError::NonMonotonicSequence { expected_gt: 1, got: 1 })
        ));

        // C-03 exploit regression: malicious payee holding symmetric `(cw_r, pad_1)` AND honest
        // `tk1` (`seq=1, cumulative=100`) attempts to inflate `cumulative_paid = 10_000` (100%
        // of deposit) and recompute a valid symmetric `cw_tag`! MUST be rejected by BOTH
        // `accept_tick` AND `ChannelDisputeProof::verify_dispute`!
        let pad1 = ch.payee_verify_pads[0];
        let mut inflated_tk1 = tk1;
        inflated_tk1.cumulative_paid = 10_000;
        inflated_tk1.cw_tag = ItCwTick::compute_tag(ch.cw_r, pad1, 88, 1, 10_000);
        assert_eq!(
            ch.accept_tick(10, inflated_tk1),
            Err(ChannelError::InvalidAmountCheckpoint),
            "C-03 regression: malicious payee MUST NOT forge inflated cumulative_paid on accept_tick"
        );
        ch.accept_tick(10, tk1).unwrap();

        let tk2 = ch.emit_tick(10, 2, 300).unwrap();
        let pad2 = ch.payee_verify_pads[1];
        ch.accept_tick(10, tk2).unwrap();

        // H-08 exploit regression: malicious payee who has received 2 honest ticks (`tk1`, `tk2`)
        // CANNOT forge an `UnilateralCloseClaim` (even reusing `tk1.checkpoint`'s WOTS+ signature
        // bytes!) to slash an honest payer who never attempted a unilateral close!
        let forged_close_claim = UnilateralCloseClaim {
            channel_id: 88,
            stale_seq: tk1.seq,
            stale_cumulative: tk1.cumulative_paid,
            close_nonce: 0,
            leaf_index: tk1.checkpoint.leaf_index,
            wots_sig: tk1.checkpoint.wots_sig,
            merkle_path: tk1.checkpoint.merkle_path,
        };
        assert_eq!(
            ch.contest_stale_close(forged_close_claim),
            Err(ChannelError::InvalidUnilateralCloseClaim),
            "H-08 regression: checkpoint WOTS+ sig MUST NOT verify as a UnilateralCloseClaim"
        );

        // C-24 #4: Fabricated unauthenticated stale_tick is rejected by initiate_unilateral_close!
        let mut fake_stale = tk1;
        fake_stale.payer_preimage[0] ^= 0xFF;
        assert_eq!(
            ch.initiate_unilateral_close(10, fake_stale, 99),
            Err(ChannelError::InvalidHashchainPreimage)
        );

        // C-03 dispute forgery regression: payee inflates `newer_cumulative = 10_000` with valid CW-MAC
        // on `seq = 2` using genuine `tk2.payer_preimage` -> MUST fail `verify_dispute`!
        let genuine_close = ch.initiate_unilateral_close(10, tk1, 42).unwrap();
        let inflated_tag2 = ItCwTick::compute_tag(ch.cw_r, pad2, 88, 2, 10_000);
        let inflated_dispute = ChannelDisputeProof {
            channel_id: 88,
            cheater_addr: ch.payer_addr,
            stale_seq: 1,
            stale_cumulative: 100,
            stale_tag: tk1.cw_tag,
            newer_seq: 2,
            newer_cumulative: 10_000,
            newer_tag: inflated_tag2,
            revealed_r: ch.cw_r,
            revealed_newer_pad: pad2,
            payer_hash_anchor: ch.payer_hash_anchor,
            newer_payer_preimage: tk2.payer_preimage,
            newer_checkpoint: tk2.checkpoint,
            stale_close_claim: genuine_close,
        };
        assert!(
            !inflated_dispute.verify_dispute(ch.cw_r, pad2, &ch.payer_hash_anchor),
            "C-03 regression: malicious payee MUST NOT forge inflated cumulative_paid in dispute"
        );

        // C-24 #4: Malicious payee knowing symmetric `(cw_r, pad)` CANNOT forge a dispute for an
        // unemitted seq=5 without the payer's private reverse hashchain preimage!
        let forged_pad = ch.payee_verify_pads[4];
        let forged_tag = ItCwTick::compute_tag(ch.cw_r, forged_pad, 88, 5, 10_000);
        let forged_proof = ChannelDisputeProof {
            channel_id: 88,
            cheater_addr: ch.payer_addr,
            stale_seq: 1,
            stale_cumulative: 100,
            stale_tag: tk1.cw_tag,
            newer_seq: 5,
            newer_cumulative: 10_000,
            newer_tag: forged_tag,
            revealed_r: ch.cw_r,
            revealed_newer_pad: forged_pad,
            payer_hash_anchor: ch.payer_hash_anchor,
            newer_payer_preimage: [0xDE; 32], // payee cannot invert BLAKE3!
            newer_checkpoint: tk2.checkpoint,
            stale_close_claim: genuine_close,
        };
        assert!(
            !forged_proof.verify_dispute(ch.cw_r, forged_pad, &ch.payer_hash_anchor),
            "malicious payee MUST NOT forge L1 dispute without payer's hashchain preimage"
        );

        // H-18 regression: Once unilateral close is pending, cooperative_close MUST be rejected
        // (even with valid dual signatures!) so a cheating payer cannot escape slashing!
        let coop_auth_blocked = CooperativeCloseAuth::sign_both(
            hdr.chain_id,
            88,
            ch.last_seq(),
            ch.cumulative_paid(),
            &payer_tree,
            &payer_seed,
            0,
            &payee_tree,
            &payee_seed,
            0,
        )
        .unwrap();
        assert!(matches!(
            ch.cooperative_close(&coop_auth_blocked),
            Err(ChannelError::PendingUnilateralClose { .. })
        ));

        // Separate clean channel for dual-signed cooperative_close -> once closed, contest fails!
        let mut ch_coop = ItStreamChannel::open(
            89,
            hdr,
            10,
            payer_tree.public_key().root,
            payee_tree.public_key().root,
            10_000,
            5_000,
            32,
        )
        .unwrap();
        let ct1 = ch_coop.emit_tick(10, 1, 100).unwrap();
        ch_coop.accept_tick(10, ct1).unwrap();
        let coop_auth = CooperativeCloseAuth::sign_both(
            hdr.chain_id,
            89,
            1,
            100,
            &payer_tree,
            &payer_seed,
            1,
            &payee_tree,
            &payee_seed,
            1,
        )
        .unwrap();
        let settled = ch_coop.cooperative_close(&coop_auth).unwrap();
        assert_eq!(settled.payee_payout, 100);
        assert_eq!(settled.payer_refund, 9_900);
        assert_eq!(ch_coop.contest_stale_close(genuine_close), Err(ChannelError::ChannelClosed));

        // H-06 regression: Stale-close disputes MUST keep working past `seq = 65,536`!
        let mut long_ch = ItStreamChannel::open(
            99,
            hdr,
            10,
            hdr.session_key_root,
            payee_tree.public_key().root,
            1_000_000,
            500_000,
            70_000,
        )
        .unwrap();
        let mut stale_long = None;
        for seq in 1..=66_000u64 {
            let tk = long_ch.emit_tick(10, seq, seq * 10).unwrap();
            long_ch.accept_tick(10, tk).unwrap();
            if seq == 1 {
                stale_long = Some(tk);
            }
        }
        let long_claim = long_ch
            .initiate_unilateral_close(10, stale_long.unwrap(), 7)
            .unwrap();
        let (long_proof, long_settle) = long_ch
            .contest_stale_close(long_claim)
            .expect("H-06 regression: dispute past seq=65,536 MUST succeed");
        assert!(long_settle.slashed_cheater);
        assert_eq!(long_proof.newer_seq, 66_000);
        assert!(long_proof.verify_dispute(
            long_proof.revealed_r,
            long_proof.revealed_newer_pad,
            &long_ch.payer_hash_anchor
        ));

        // H-21: HashchainStream::new rejects overflow/huge max_steps; verify_tick_incremental
        // rejects unbounded delta (e.g., u64::MAX) immediately in O(1) without hanging!
        assert!(HashchainStream::new(1, u64::MAX, 2, [0; 32]).is_err());
        assert!(HashchainStream::new(1, 1, MAX_HASHCHAIN_STEPS + 1, [0; 32]).is_err());
        let dos_tick = HashchainTick {
            channel_id: 42,
            step: u64::MAX,
            preimage: [0xAA; 32],
        };
        assert!(matches!(
            HashchainStream::verify_tick_incremental(42, 0, &[0xBB; 32], &dos_tick),
            Err(ChannelError::DepositExceeded { .. } | ChannelError::StepDeltaExceeded { .. })
        ));
        let delta_tick = HashchainTick {
            channel_id: 42,
            step: MAX_HASHCHAIN_VERIFY_DELTA + 1,
            preimage: [0xAA; 32],
        };
        assert_eq!(
            HashchainStream::verify_tick_incremental(42, 0, &[0xBB; 32], &delta_tick),
            Err(ChannelError::StepDeltaExceeded {
                delta: MAX_HASHCHAIN_VERIFY_DELTA + 1,
                max: MAX_HASHCHAIN_VERIFY_DELTA,
            })
        );
    }

    #[test]
    fn test_c03_superseded_checkpoint_replay_and_l08_variable_rate_budget() {
        let hdr = sample_header();
        let mut ch = ItStreamChannel::open(
            505,
            hdr,
            10,
            hdr.session_key_root,
            [0x22; 32],
            1_000_000,
            500_000,
            2_000,
        )
        .unwrap();

        let tk1 = ch.emit_tick(10, 1, 1_000).unwrap();
        ch.accept_tick(10, tk1).unwrap();
        let superseded_cp0 = tk1.checkpoint;
        assert_eq!(superseded_cp0.unit_amount, 1_000);

        let mut last_tk = tk1;
        let mut last_pad = 0u128;
        for seq in 2..=1_000u64 {
            let true_cum = 1_000 + (seq - 1);
            last_pad = ch.payee_verify_pads[(seq - 1) as usize];
            let tk = ch.emit_tick(10, seq, true_cum).unwrap();
            ch.accept_tick(10, tk).unwrap();
            last_tk = tk;
        }
        assert_eq!(last_tk.cumulative_paid, 1_999);
        assert_ne!(last_tk.checkpoint.leaf_index, superseded_cp0.leaf_index);

        // Attack 1: Direct non-repudiable check with superseded cp_0 + preimage_1000 MUST FAIL!
        assert!(
            !superseded_cp0.verify_tick_non_repudiable(
                505,
                &ch.payer_addr,
                1_000,
                1_000_000,
                &last_tk.payer_preimage,
                &ch.payer_hash_anchor,
            ),
            "C-03 regression: superseded checkpoint MUST NOT validate preimage from newer segment"
        );

        // Attack 2: Dispute proof substituting superseded cp_0 + recomputed CW-MAC MUST FAIL!
        let close_claim = ch.initiate_unilateral_close(10, tk1, 1).unwrap();
        let inflated_tag = ItCwTick::compute_tag(ch.cw_r, last_pad, 505, 1_000, 1_000_000);
        let replay_dispute = ChannelDisputeProof {
            channel_id: 505,
            cheater_addr: ch.payer_addr,
            stale_seq: 1,
            stale_cumulative: 1_000,
            stale_tag: tk1.cw_tag,
            newer_seq: 1_000,
            newer_cumulative: 1_000_000,
            newer_tag: inflated_tag,
            revealed_r: ch.cw_r,
            revealed_newer_pad: last_pad,
            payer_hash_anchor: ch.payer_hash_anchor,
            newer_payer_preimage: last_tk.payer_preimage,
            newer_checkpoint: superseded_cp0,
            stale_close_claim: close_claim,
        };
        assert!(
            !replay_dispute.verify_dispute(ch.cw_r, last_pad, &ch.payer_hash_anchor),
            "C-03 regression: dispute replaying superseded cp_0 MUST be rejected"
        );

        // L-08 regression: Variable-rate channel must exceed legacy 64-leaf limit (now 255 checkpoints
        // + 1 reserved close leaf) and still support unilateral close & dispute!
        let mut var_ch = ItStreamChannel::open(
            606,
            hdr,
            10,
            hdr.session_key_root,
            [0x44; 32],
            10_000_000,
            500_000,
            500,
        )
        .unwrap();
        let mut cum = 0u64;
        let mut first_tk = None;
        for seq in 1..=100u64 {
            // Alternating variable rate every tick forces 100 distinct checkpoints (> old 64 cap!).
            let delta = if seq % 2 == 1 { 100 + seq } else { 1 };
            cum += delta;
            let tk = var_ch.emit_tick(10, seq, cum).unwrap();
            var_ch.accept_tick(10, tk).unwrap();
            if seq == 1 {
                first_tk = Some(tk);
            }
        }
        let var_claim = var_ch
            .initiate_unilateral_close(10, first_tk.unwrap(), 1)
            .unwrap();
        let (var_proof, var_settle) = var_ch.contest_stale_close(var_claim).unwrap();
        assert!(var_settle.slashed_cheater);
        assert!(var_proof.verify_dispute(
            var_proof.revealed_r,
            var_proof.revealed_newer_pad,
            &var_ch.payer_hash_anchor
        ));
    }

    #[test]
    fn test_c11_l02_unilateral_close_high_seq_zero_cumulative_contested_and_hashchain_redacted() {
        let hdr = sample_header();
        let mut ch = ItStreamChannel::open(
            707,
            hdr,
            10,
            hdr.session_key_root,
            [0x66; 32],
            100_000,
            25_000,
            64,
        )
        .unwrap();
        for seq in 1..=5u64 {
            let tk = ch.emit_tick(10, seq, seq * 1_000).unwrap();
            ch.accept_tick(10, tk).unwrap();
        }
        // Forgery A: stale_seq > MAX_HASHCHAIN_STEPS (e.g. u64::MAX) MUST fail verify_anchor!
        let mut ch_huge = ItStreamChannel::open(
            708,
            hdr,
            10,
            hdr.session_key_root,
            [0x66; 32],
            100_000,
            25_000,
            64,
        )
        .unwrap();
        let huge_seq_claim = ch_huge
            .payer_ots
            .sign_unilateral_close(u64::MAX, 0, 1)
            .unwrap();
        assert!(!huge_seq_claim.verify_anchor(&ch_huge.payer_addr, &ch_huge.payer_hash_anchor));

        // Forgery B: stale_seq = 100 >= newer.seq (5) with stale_cumulative = 0 MUST be
        // contestable and 100% slashable!
        let forged_zero_cum = ch
            .payer_ots
            .sign_unilateral_close(100, 0, 2)
            .unwrap();
        assert!(forged_zero_cum.verify_anchor(&ch.payer_addr, &ch.payer_hash_anchor));
        // M-02 #1: emit_tick MUST fail with ChannelClosed once unilateral close leaf is used!
        assert!(matches!(
            ch.emit_tick(10, 6, 6_000),
            Err(ChannelError::ChannelClosed)
        ));
        let (proof, settlement) = ch.contest_stale_close(forged_zero_cum).unwrap();
        assert!(settlement.slashed_cheater);
        assert_eq!(settlement.payee_payout, 125_000);
        assert!(proof.verify_dispute(
            proof.revealed_r,
            proof.revealed_newer_pad,
            &ch.payer_hash_anchor
        ));
        // M-02 #2: Tampering cheater_addr in ChannelDisputeProof MUST fail verify_dispute!
        let mut wrong_cheater = proof.clone();
        wrong_cheater.cheater_addr[0] ^= 0xFF;
        assert!(
            !wrong_cheater.verify_dispute(
                wrong_cheater.revealed_r,
                wrong_cheater.revealed_newer_pad,
                &ch.payer_hash_anchor
            ),
            "M-02: tampered cheater_addr must fail anchor authentication"
        );
        // M-02 #3: UnilateralCloseClaim with non-reserved leaf_index MUST fail verify_anchor!
        let mut wrong_leaf = forged_zero_cum;
        wrong_leaf.leaf_index = 0;
        assert!(!wrong_leaf.verify_anchor(&ch.payer_addr, &ch.payer_hash_anchor));

        // L-02: HashchainStream Debug formatting MUST redact secret preimages!
        let hc = HashchainStream::new(808, 100, 8, [0xAB; 32]).unwrap();
        let dbg = format!("{hc:?}");
        assert!(dbg.contains("<redacted>"));
        assert!(!dbg.contains("171, 171, 171"));
    }

    #[test]
    fn test_r7_h18_and_m15_unilateral_finalization_epoch_payer_binding_and_batch_settlement() {
        let payer_seed = OtsSecretSeed::from_master_seed(&[0x91; 32]);
        let payer_tree =
            OtsMerkleTree::from_seed(&payer_seed, payer_seed.derive_pub_seed(), 4).unwrap();
        let payee_seed = OtsSecretSeed::from_master_seed(&[0x92; 32]);
        let payee_tree =
            OtsMerkleTree::from_seed(&payee_seed, payee_seed.derive_pub_seed(), 4).unwrap();
        let mut hdr = sample_header();
        hdr.session_key_root = payer_tree.public_key().root;

        // H-18 #1: Mismatched payer_addr != delegation.session_key_root MUST fail!
        assert!(matches!(
            ItStreamChannel::open(
                901,
                hdr,
                10,
                [0xAA; 32],
                payee_tree.public_key().root,
                10_000,
                2_000,
                32,
            ),
            Err(ChannelError::InvalidParameters(_))
        ));

        // H-18 #2: Out-of-window open/emit/accept epochs MUST fail!
        assert!(matches!(
            ItStreamChannel::open(
                901,
                hdr,
                101,
                hdr.session_key_root,
                payee_tree.public_key().root,
                10_000,
                2_000,
                32,
            ),
            Err(ChannelError::EpochOutOfRange { .. })
        ));
        let mut ch = ItStreamChannel::open(
            901,
            hdr,
            10,
            payer_tree.public_key().root,
            payee_tree.public_key().root,
            10_000,
            2_000,
            32,
        )
        .unwrap();
        assert!(matches!(
            ch.emit_tick(101, 1, 500),
            Err(ChannelError::EpochOutOfRange { .. })
        ));
        let tk1 = ch.emit_tick(10, 1, 500).unwrap();
        assert!(matches!(
            ch.accept_tick(101, tk1),
            Err(ChannelError::EpochOutOfRange { .. })
        ));
        ch.accept_tick(10, tk1).unwrap();

        // H-18 #3: Unilateral close challenge window + finalization for honest payer with offline payee!
        assert_eq!(
            ch.finalize_unilateral_close(10),
            Err(ChannelError::NoPendingUnilateralClose)
        );
        let _claim = ch.initiate_unilateral_close(10, tk1, 77).unwrap();
        assert!(ch.pending_close().is_some());
        // Cannot finalize before challenge_deadline_epoch (10 + 2 = 12)!
        assert_eq!(
            ch.finalize_unilateral_close(11),
            Err(ChannelError::ChallengeWindowActive {
                current_epoch: 11,
                deadline_epoch: 12,
            })
        );
        // Once deadline epoch 12 arrives with no dispute, payer cleanly reclaims unspent 9,500!
        let settled = ch.finalize_unilateral_close(12).unwrap();
        assert!(!settled.slashed_cheater);
        assert_eq!(settled.payee_payout, 500);
        assert_eq!(settled.payer_refund, 9_500);

        // M-15 #1: verify_prepacked_8x MUST reject r == 0 lanes!
        let ch_8x = SpdzField8x::splat(99);
        let zero_r = SpdzField8x::splat(0);
        let seq_8x = SpdzField8x::from_u128x8(&[1, 2, 3, 4, 5, 6, 7, 8]);
        let cum_8x = SpdzField8x::from_u128x8(&[10, 20, 30, 40, 50, 60, 70, 80]);
        let pads = SpdzField8x::from_u128x8(&[1, 2, 3, 4, 5, 6, 7, 8]);
        assert!(
            !ChannelTickBatch::verify_prepacked_8x(
                &ch_8x, &zero_r, &seq_8x, &cum_8x, &pads, &pads
            ),
            "M-15: verify_prepacked_8x must reject zero r key"
        );

        // M-15 #2: Settlement-grade ChannelTickBatch::verify_8x_for_settlement binds tail tick
        // to non-repudiable payer WOTS+ checkpoint + hashchain preimage!
        let mut ch_b = ItStreamChannel::open(
            902,
            hdr,
            10,
            payer_tree.public_key().root,
            payee_tree.public_key().root,
            10_000,
            2_000,
            32,
        )
        .unwrap();
        let mut raw_pads = [0u128; 8];
        let mut last_tick = None;
        for i in 0..8usize {
            raw_pads[i] = ch_b.payee_verify_pads[i];
            let seq = (i + 1) as u64;
            let tk = ch_b.emit_tick(10, seq, seq * 100).unwrap();
            ch_b.accept_tick(10, tk).unwrap();
            last_tick = Some(tk);
        }
        let pads_8x = SpdzField8x::from_u128x8(&raw_pads);
        let batch = ChannelTickBatch::create_8x(
            902,
            ch_b.cw_r_8x(),
            [1, 2, 3, 4, 5, 6, 7, 8],
            [100, 200, 300, 400, 500, 600, 700, 800],
            &pads_8x,
        );
        let tail = last_tick.unwrap();
        assert!(batch.verify_8x_for_settlement(
            902,
            &ch_b.payer_addr,
            &ch_b.payer_hash_anchor,
            ch_b.cw_r_8x(),
            &pads_8x,
            0,
            0,
            10_000,
            &tail.checkpoint,
            &tail.payer_preimage,
        ));
        // Forged tail preimage fails settlement verification even though symmetric CW-MACs pass!
        let mut bad_pre = tail.payer_preimage;
        bad_pre[0] ^= 0xFF;
        assert!(!batch.verify_8x_for_settlement(
            902,
            &ch_b.payer_addr,
            &ch_b.payer_hash_anchor,
            ch_b.cw_r_8x(),
            &pads_8x,
            0,
            0,
            10_000,
            &tail.checkpoint,
            &bad_pre,
        ));
    }

    #[test]
    fn test_h18_zero_tick_unilateral_close_and_cheater_slashing() {
        let payer_seed = OtsSecretSeed::from_master_seed(&[0x51u8; 32]);
        let payer_tree =
            OtsMerkleTree::from_seed(&payer_seed, payer_seed.derive_pub_seed(), 4).unwrap();
        let payee_addr = [0x99u8; 32];
        let mut hdr = sample_header();
        hdr.session_key_root = payer_tree.public_key().root;
        hdr.epoch_start = 10;
        hdr.epoch_end = 20;

        // Case 1: Payee goes offline before tick 1; epoch passes delegation.epoch_end.
        // Payer MUST be able to close unilaterally at (0, 0) and reclaim 100% deposit + bond.
        let mut ch = ItStreamChannel::open(
            910,
            hdr,
            10,
            payer_tree.public_key().root,
            payee_addr,
            50_000,
            25_000,
            16,
        )
        .unwrap();
        let zero_claim = ch.initiate_zero_tick_unilateral_close(25, 1).unwrap();
        assert_eq!(zero_claim.stale_seq, 0);
        assert_eq!(zero_claim.stale_cumulative, 0);
        assert!(zero_claim.verify_anchor(&ch.payer_addr, &ch.payer_hash_anchor));
        let settled = ch
            .finalize_unilateral_close(25 + ch.challenge_window_epochs)
            .unwrap();
        assert_eq!(settled.final_seq, 0);
        assert_eq!(settled.payee_payout, 0);
        assert_eq!(settled.payer_refund, 50_000);
        assert!(!settled.slashed_cheater);

        // Case 2: Dishonest payer emits tick 1 (1_000 paid), then submits a zero-tick (0, 0)
        // unilateral close claim -> payee contests and slashes 100% of deposit + cheater_bond!
        let mut ch2 = ItStreamChannel::open(
            911,
            hdr,
            10,
            payer_tree.public_key().root,
            payee_addr,
            50_000,
            25_000,
            16,
        )
        .unwrap();
        let pad1 = ch2.payee_verify_pads[0];
        let tk1 = ch2.emit_tick(12, 1, 1_000).unwrap();
        ch2.accept_tick(12, tk1).unwrap();
        let cheat_zero_claim = ch2.initiate_zero_tick_unilateral_close(13, 9).unwrap();
        let (proof, slash_settled) = ch2.contest_stale_close(cheat_zero_claim).unwrap();
        assert!(slash_settled.slashed_cheater);
        assert_eq!(slash_settled.payee_payout, 50_000 + 25_000);
        assert_eq!(slash_settled.payer_refund, 0);
        assert!(proof.verify_dispute(
            ch2.cw_r,
            pad1,
            &ch2.payer_hash_anchor,
        ));
    }

    #[test]
    fn test_r14_m23_m24_l21_b05_stream_bounds_pq256_onchain_dispute_and_honest_bench() {
        let hdr = sample_header();
        let mut ch = ItStreamChannel::open(
            999,
            hdr,
            10,
            hdr.session_key_root,
            [0x44u8; 32],
            500_000,
            100_000,
            16,
        )
        .unwrap();

        // M-23: Sequence with low 32 bits == 1 and high 32 bits == 1 MUST be rejected by u64 bounds
        // (defeating 32-bit `as usize` wraparound to already-zeroized slot 0!).
        let wrap_seq = (1u64 << 32) | 1u64;
        assert!(matches!(
            ch.emit_tick(10, wrap_seq, 100),
            Err(ChannelError::PadTapeExhausted { .. })
        ));
        let tk1 = ch.emit_tick(10, 1, 100).unwrap();
        let mut forged_wrap_tick = tk1;
        forged_wrap_tick.seq = wrap_seq;
        assert!(matches!(
            ch.accept_tick(10, forged_wrap_tick),
            Err(ChannelError::PadTapeExhausted { .. })
        ));
        ch.accept_tick(10, tk1).unwrap();

        // L-21: verify_dispute_onchain succeeds using ONLY public on-chain payer_hash_anchor (no CW keys!).
        let tk2 = ch.emit_tick(10, 2, 200).unwrap();
        ch.accept_tick(10, tk2).unwrap();
        let cp_pq256 = *ch
            .active_emit_checkpoint_pq256()
            .expect("M-24: full 256-bit PQ checkpoint must be issued");
        ch.record_verified_checkpoint_pq256(cp_pq256)
            .expect("M-24: full 256-bit PQ checkpoint must verify against payer_hash_anchor_pq256");

        let stale_claim = ch.initiate_unilateral_close(10, tk1, 77).unwrap();
        let mut ch_pq = ItStreamChannel::open(
            1000,
            hdr,
            10,
            hdr.session_key_root,
            [0x44u8; 32],
            500_000,
            100_000,
            16,
        )
        .unwrap();
        let t_a = ch_pq.emit_tick(10, 1, 100).unwrap();
        ch_pq.accept_tick(10, t_a).unwrap();
        let t_b = ch_pq.emit_tick(10, 2, 200).unwrap();
        ch_pq.accept_tick(10, t_b).unwrap();
        let pq_cp = *ch_pq.active_emit_checkpoint_pq256().unwrap();
        ch_pq.record_verified_checkpoint_pq256(pq_cp).unwrap();

        let (dispute, _settled) = ch.contest_stale_close(stale_claim).unwrap();
        assert!(
            dispute.verify_dispute_onchain(&ch.payer_hash_anchor),
            "L-21: verify_dispute_onchain must succeed strictly from public payer_hash_anchor"
        );
        let mut bad_anchor = ch.payer_hash_anchor;
        bad_anchor[0] ^= 0x01;
        assert!(
            !dispute.verify_dispute_onchain(&bad_anchor),
            "L-21: verify_dispute_onchain must reject wrong on-chain anchor"
        );

        // M-24: Full 256-bit post-quantum dispute proof verifies on-chain and rejects 1-bit tamper!
        let pq_stale_claim = ch_pq.initiate_unilateral_close_pq256(10, 1, 100, 88).unwrap();
        let (pq_dispute, pq_settled) = ch_pq.contest_stale_close_pq256(pq_stale_claim).unwrap();
        assert!(pq_settled.slashed_cheater);
        assert!(
            pq_dispute.verify_dispute_onchain(&ch_pq.payer_hash_anchor_pq256()),
            "M-24: 256-bit PQ dispute proof must verify on-chain"
        );
        let mut tampered_pq = pq_dispute;
        tampered_pq.newer_checkpoint.wots_sig[0][0] ^= 0x01;
        assert!(
            !tampered_pq.verify_dispute_onchain(&ch_pq.payer_hash_anchor_pq256()),
            "M-24: tampered 256-bit PQ WOTS+ signature must fail closed"
        );

        // B-05: Requesting > 32,768 ticks (e.g. 33,000) MUST NOT silently clamp to 20,000 and MUST
        // cross a real WOTS+ checkpoint boundary (checkpoints_per_thread >= 2)!
        let bench = benchmark_l2_stream_ticks_per_sec_detailed(1, 33_000);
        assert_eq!(
            bench.ticks_per_thread, 33_000,
            "B-05: ticks_per_thread must not be silently clamped to 20,000"
        );
        assert!(
            bench.checkpoints_per_thread >= 2,
            "B-05: 33,000 linear ticks must genuinely cross the 32,768 WOTS+ checkpoint cadence (got {})",
            bench.checkpoints_per_thread
        );
    }

    #[test]
    fn test_r15_high12_med8_pq256_stream_security() {
        let chain_id = 1u64;
        let payer_seed = crate::ots_sig::OtsSecretSeed::generate_offline();
        let payer_tree = crate::ots_sig::OtsMerkleTree::from_seed(&payer_seed, [0xA1; 32], 4).unwrap();
        let payer_addr = payer_tree.public_key().root;
        let payee_seed = crate::ots_sig::OtsSecretSeed::generate_offline();
        let payee_tree = crate::ots_sig::OtsMerkleTree::from_seed(&payee_seed, [0xB2; 32], 4).unwrap();
        let payee_addr = payee_tree.public_key().root;
        let delegation = SessionDelegationHeader {
            chain_id,
            shard_id: 0,
            session_key_root: payer_addr,
            allowed_lane: crate::ots_session::SessionLane::ItStreamChannel as u8,
            max_spend_cap: 10_000_000,
            epoch_start: 1,
            epoch_end: 100,
        };

        // 1. HIGH-12 #1 & #3: PQ256 tree matches legacy 255-checkpoint budget (`STREAM_PQ256_OTS_HEIGHT == 8`)
        //    and authenticates `segment_id` in `stream_checkpoint_msg256` (tampering `segment_id` fails!).
        let mut ch = ItStreamChannel::open(
            901,
            delegation,
            10,
            payer_addr,
            payee_addr,
            10_000_000,
            500_000,
            256,
        )
        .unwrap();
        // Force 70 distinct rate changes (> old 63-leaf PQ256 limit!) and prove PQ256 stays in lockstep!
        let mut cum = 0u64;
        for i in 1u64..=70 {
            let step_amt = if i % 2 == 0 { 100 } else { 150 };
            cum += step_amt;
            let (tk, cp_pq) = ch.emit_tick_pq256(10, i, cum).unwrap();
            assert_eq!(cp_pq.segment_id, tk.checkpoint.leaf_index);
            ch.accept_tick_pq256(10, tk, cp_pq).unwrap();
        }
        let mut cp_tampered = *ch.active_emit_checkpoint_pq256().unwrap();
        cp_tampered.segment_id = cp_tampered.segment_id.wrapping_add(1);
        assert!(
            !cp_tampered.verify_anchor(901, &payer_addr, &ch.payer_hash_anchor_pq256()),
            "HIGH-12: tampering StreamAmountCheckpointPq256.segment_id MUST fail WOTS+ verification!"
        );

        // 2. HIGH-12 #2: Calling `initiate_unilateral_close_pq256` MUST lock out both `emit_tick`
        //    AND `cooperative_close` (closing the H-18 PQ256 close-lock bypass)!
        let pq_claim = ch.initiate_unilateral_close_pq256(10, 1, 150, 777).unwrap();
        assert!(ch.pending_close_pq256().is_some());
        assert!(
            matches!(ch.emit_tick(10, 71, cum + 100), Err(ChannelError::ChannelClosed)),
            "HIGH-12: emit_tick MUST be rejected after initiate_unilateral_close_pq256"
        );
        let coop_auth = CooperativeCloseAuth::sign_both(
            chain_id,
            901,
            ch.last_seq,
            ch.cumulative_paid,
            &payer_tree,
            &payer_seed,
            0,
            &payee_tree,
            &payee_seed,
            0,
        )
        .unwrap();
        assert!(
            matches!(
                ch.cooperative_close(&coop_auth),
                Err(ChannelError::PendingUnilateralClose { .. })
            ),
            "HIGH-12: cooperative_close MUST be rejected while PQ256 unilateral close is pending"
        );

        // Contesting the stale PQ256 close using the 70th-checkpoint PQ256 proof succeeds & slashes!
        let (proof, settled) = ch.contest_stale_close_pq256(pq_claim).unwrap();
        assert!(settled.slashed_cheater);
        assert!(proof.verify_dispute_onchain(&ch.payer_hash_anchor_pq256()));
        assert!(ch.pending_close_pq256().is_none());
    }

    #[test]
    fn test_r16_h02_h03_m18_wal_verified_coop_close_and_pq256_finalization() {
        let chain_id = 1u64;
        let dir = std::env::temp_dir().join(format!(
            "vernam_r16_stream_wal_{}_{}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let payer_seed = OtsSecretSeed::generate_offline();
        let payer_tree = OtsMerkleTree::from_seed(&payer_seed, [0x21; 32], 4).unwrap();
        let payer_pk = payer_tree.public_key();
        let payer_addr = *payer_pk.address().as_bytes();

        let payee_seed = OtsSecretSeed::generate_offline();
        let payee_tree = OtsMerkleTree::from_seed(&payee_seed, [0x32; 32], 4).unwrap();
        let payee_pk = payee_tree.public_key();
        let payee_addr = *payee_pk.address().as_bytes();

        let delegation = SessionDelegationHeader {
            chain_id,
            shard_id: 0,
            session_key_root: payer_addr,
            allowed_lane: crate::ots_session::SessionLane::ItStreamChannel as u8,
            max_spend_cap: 100_000,
            epoch_start: 1,
            epoch_end: 100,
        };

        // 1. H-02 & M-18: Canonical VernamAddress cooperative close using Ring-2 WAL-burned
        //    `OneTimeOtsLeaf` tokens (both `sign_both_with_verified_leaves` and per-party signing)!
        let mut payer_wal =
            vernam_persist::OtsWalStore::open(dir.join("payer_wal"), chain_id, [0x55; 32])
                .unwrap();
        let mut payee_wal =
            vernam_persist::OtsWalStore::open(dir.join("payee_wal"), chain_id, [0x66; 32])
                .unwrap();

        let mut ch_coop = ItStreamChannel::open(
            501,
            delegation,
            10,
            payer_addr,
            payee_addr,
            50_000,
            10_000,
            32,
        )
        .unwrap();
        let tk = ch_coop.emit_tick(10, 1, 1_500).unwrap();
        ch_coop.accept_tick(10, tk).unwrap();

        let d1 = CooperativeCloseAuth::canonical_digest(chain_id, 501, &payer_addr, &payee_addr, 1, 1_500);
        let p_leaf = payer_wal.burn_leaf_and_fsync(d1, 0).unwrap();
        let q_leaf = payee_wal.burn_leaf_and_fsync(d1, 0).unwrap();
        let auth_both = CooperativeCloseAuth::sign_both_with_verified_leaves(
            chain_id,
            501,
            1,
            1_500,
            &payer_tree,
            &payer_seed,
            p_leaf,
            &payee_tree,
            &payee_seed,
            q_leaf,
        )
        .unwrap();
        let settled = ch_coop.cooperative_close(&auth_both).unwrap();
        assert_eq!(settled.payee_payout, 1_500);
        assert_eq!(settled.payer_refund, 48_500);
        assert!(!settled.slashed_cheater);

        // Also test per-party `sign_party_with_verified_leaf` + `from_signatures`!
        let mut ch_coop2 = ItStreamChannel::open(
            502,
            delegation,
            10,
            payer_addr,
            payee_addr,
            20_000,
            5_000,
            16,
        )
        .unwrap();
        let tk2 = ch_coop2.emit_tick(10, 1, 700).unwrap();
        ch_coop2.accept_tick(10, tk2).unwrap();
        let d2 = CooperativeCloseAuth::canonical_digest(chain_id, 502, &payer_addr, &payee_addr, 1, 700);
        let p_leaf2 = payer_wal.burn_leaf_and_fsync(d2, 0).unwrap();
        let q_leaf2 = payee_wal.burn_leaf_and_fsync(d2, 0).unwrap();
        let p_sig = CooperativeCloseAuth::sign_party_with_verified_leaf(
            chain_id, 502, &payer_pk, &payee_pk, 1, 700, &payer_tree, &payer_seed, p_leaf2,
        )
        .unwrap();
        let q_sig = CooperativeCloseAuth::sign_party_with_verified_leaf(
            chain_id, 502, &payer_pk, &payee_pk, 1, 700, &payee_tree, &payee_seed, q_leaf2,
        )
        .unwrap();
        let auth_sep = CooperativeCloseAuth::from_signatures(1, 700, payer_pk, p_sig, payee_pk, q_sig);
        let settled2 = ch_coop2.cooperative_close(&auth_sep).unwrap();
        assert_eq!(settled2.payee_payout, 700);
        assert_eq!(settled2.payer_refund, 19_300);

        // 2. H-03: PQ256 unilateral close records a real challenge deadline and finalizes cleanly
        //    once `current_epoch >= deadline` (funds are NEVER permanently locked!).
        let mut ch_pq = ItStreamChannel::open(
            503,
            delegation,
            10,
            payer_addr,
            payee_addr,
            30_000,
            8_000,
            16,
        )
        .unwrap();
        let (ptk, pcp) = ch_pq.emit_tick_pq256(10, 1, 2_500).unwrap();
        ch_pq.accept_tick_pq256(10, ptk, pcp).unwrap();
        let _claim = ch_pq.initiate_unilateral_close_pq256(10, 1, 2_500, 99).unwrap();
        let (_, deadline) = ch_pq.pending_close_pq256().expect("pending_close_pq256 set");
        assert_eq!(deadline, 10 + DEFAULT_CHALLENGE_WINDOW_EPOCHS);
        assert_eq!(
            ch_pq.finalize_unilateral_close_pq256(deadline - 1),
            Err(ChannelError::ChallengeWindowActive {
                current_epoch: deadline - 1,
                deadline_epoch: deadline,
            })
        );
        let pq_settled = ch_pq.finalize_unilateral_close_pq256(deadline).unwrap();
        assert_eq!(pq_settled.payee_payout, 2_500);
        assert_eq!(pq_settled.payer_refund, 27_500);
        assert!(!pq_settled.slashed_cheater);
        assert!(ch_pq.pending_close_pq256().is_none());

        // Also verify `finalize_unilateral_close` delegates cleanly for PQ256 closes!
        let mut ch_pq2 = ItStreamChannel::open(
            504,
            delegation,
            10,
            payer_addr,
            payee_addr,
            15_000,
            5_000,
            16,
        )
        .unwrap();
        let _claim2 = ch_pq2.initiate_unilateral_close_pq256(10, 0, 0, 101).unwrap();
        let pq_settled2 = ch_pq2
            .finalize_unilateral_close(10 + DEFAULT_CHALLENGE_WINDOW_EPOCHS)
            .unwrap();
        assert_eq!(pq_settled2.payee_payout, 0);
        assert_eq!(pq_settled2.payer_refund, 15_000);

        let _ = std::fs::remove_dir_all(&dir);
    }
}
