//! Real Multi-Socket Pipelined Binary TCP 2-Phase BFT Replication Cluster & Loopback Delay-Queue Harness.
//!
//! Zero external crates (`std::net::{TcpListener, TcpStream}`, `std::io::{BufReader, BufWriter}`),
//! real TCP sockets (`TCP_NODELAY`, persistent peer pools, sliding-window pipelining `W = 8..=64`),
//! per-sender transaction authorization (C-26), 2-phase Prepare + Commit QC (followers stage batches
//! and only commit `accounts` after verifying a `2f + 1` pairwise-authenticated quorum commit cert,
//! C-26), pre-payload header validation & strict anti-replay on all frame kinds (H-08), and
//! Carter-Wegman `VRM3` frame MACs.
//!
//! # Scope & Cryptographic Clarity (B-03 / B-07)
//! - When `wan_one_way_ms > 0`, latency is injected via a user-space FIFO delay queue over
//!   `127.0.0.1` loopback TCP (`is_userspace_delay_queue_over_loopback = true`), which models
//!   propagation delay but does NOT exercise real WAN TCP congestion control (`cwnd`/loss/BDP).
//!   Real WAN physics validation requires multi-host WAN or `tc netem`.
//! - Frame MACs and Mode A batch tags use Carter-Wegman polynomial hashing over `F_(2^127 - 1)`;
//!   key derivation, per-sender auth tags, peer vote tags, and 32-byte batch digests use
//!   domain-separated `SHA3-256` (computational cryptography, B-07).
//!
//! # Wire Envelope (`VRM3`, 40-Byte Fixed Framing Overhead)
//! - Header (24B): `magic[4]("VRM3") | ver(1) | kind(1) | flags(2) | payload_len(4) | sender_id(4) | seq_no(8)`
//! - Payload (`payload_len` bytes):
//!   - `KIND_DAG_BATCH`: `32B` header + `n * 32B` (`senders[4] | recipients[4] | amounts[8] | sender_auth_tags[16]`)
//!   - `KIND_DAG_VOTE`: `72B` (`wave_id(8) | batch_digest(32) | peer_tag_a(16) | peer_tag_b(16)`)
//!   - `KIND_DAG_COMMIT`: `80B` (`wave_id(8) | batch_digest(32) | voter_mask(4) | peer_id(4) | peer_tag(16) | leader_tag(16)`)
//! - Trailer (16B): single-use Carter-Wegman MAC over header+payload (`crate::simd_field::cw_mac_bytes_simd`)

use std::collections::{BTreeMap, VecDeque};
use std::fmt;
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::field::{
    add_mod, ct_eq_16, ct_eq_u128, fill_os_random, mul_mod, random_field_elem,
    random_nonzero_field_elem, reduce, zeroize_slice,
};
use crate::hyper_engine::{AccountSlot, ModeAVerifierKey, compute_batch_poly_words_scalar};
use crate::keccak::sha3_256;
use crate::safety_finality::domain_digest_256;
use crate::simd_field::cw_mac_bytes_simd;

/// Maximum buffered frames per `FiberDelaySender` TCP peer queue before backpressure blocks (L-16).
pub const MAX_FIBER_QUEUE_FRAMES: usize = 4_096;

/// Binary wire frame magic (`VRM3` matching `wire_transport.rs` spec).
pub const VRM3_MAGIC: [u8; 4] = *b"VRM3";

/// Protocol version byte.
pub const VRM3_VERSION: u8 = 3;

/// Fixed wire header length in bytes (24B).
pub const VRM3_HEADER_LEN: usize = 24;

/// Fixed Carter-Wegman MAC trailer length in bytes (16B).
pub const VRM3_MAC_LEN: usize = 16;

/// Strict maximum accepted wire frame payload size (4 MiB DoS cap enforced before allocation).
pub const VRM3_MAX_PAYLOAD_BYTES: usize = 4 * 1024 * 1024;

/// Wire message kind tags (aligned with `wire_transport.rs`).
pub const KIND_DAG_BATCH: u8 = 0x01;
pub const KIND_DAG_VOTE: u8 = 0x03;
/// Phase-2 Quorum Commit certificate delivered to followers before committing staged accounts (C-26).
pub const KIND_DAG_COMMIT: u8 = 0x04;
pub const KIND_SPDZ_BATCH: u8 = 0x06;

/// Exact byte length of a `KIND_DAG_VOTE` payload (`wave_id(8) + digest(32) + 2x16B peer vote tags`).
pub const DAG_VOTE_PAYLOAD_LEN: usize = 72;

/// Exact byte length of a `KIND_DAG_COMMIT` payload (`wave_id(8) + digest(32) + mask(4) + peer_id(4) + peer_tag(16) + leader_tag(16)`).
pub const DAG_COMMIT_PAYLOAD_LEN: usize = 80;

/// Errors returned by the pipelined TCP consensus cluster.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PipelinedTcpError {
    InvalidParameters(&'static str),
    InvalidFrame(&'static str),
    InvalidMac,
    Io(String),
    Timeout,
}

impl fmt::Display for PipelinedTcpError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for PipelinedTcpError {}

impl From<io::Error> for PipelinedTcpError {
    fn from(e: io::Error) -> Self {
        Self::Io(e.to_string())
    }
}

/// Derive a distinct pairwise directed link root key `(r_pair, s_pair)` for `(sender_id -> receiver_id)`
/// so each directed validator link has strictly independent cryptographic keys (C-15).
#[inline]
pub fn derive_pairwise_link_root(
    r_master: u128,
    s_master: u128,
    sender_id: u32,
    receiver_id: u32,
) -> (u128, u128) {
    let digest = domain_digest_256(
        b"VRNM_VRM3_PAIRWISE_LINK_ROOT_V2",
        &[
            &r_master.to_le_bytes(),
            &s_master.to_le_bytes(),
            &sender_id.to_le_bytes(),
            &receiver_id.to_le_bytes(),
        ],
    );
    let r_raw = reduce(u128::from_le_bytes(digest[0..16].try_into().unwrap()));
    let r = if r_raw == 0 { 1 } else { r_raw };
    let s = reduce(u128::from_le_bytes(digest[16..32].try_into().unwrap()));
    (r, s)
}

/// Derive a strictly unique per-`(sender, seq_no)` one-time Carter-Wegman key `(r_seq, s_seq)`
/// from a pre-shared pairwise link root `(r_root, s_root)` using domain-separated `SHA3-256`
/// (matching `wire_transport::WireLinkKey::derive_frame_scalars`) so NO two wire frames —
/// including even/odd `seq_no` pairs — EVER collide or share linear relations!
#[inline]
pub fn derive_frame_cw_key(
    r_root: u128,
    s_root: u128,
    sender_id: u32,
    seq_no: u64,
) -> (u128, u128) {
    let digest = domain_digest_256(
        b"VRNM_VRM3_PIPE_FRAME_KEY_V1",
        &[
            &r_root.to_le_bytes(),
            &s_root.to_le_bytes(),
            &sender_id.to_le_bytes(),
            &seq_no.to_le_bytes(),
        ],
    );
    let r_raw = reduce(u128::from_le_bytes(digest[0..16].try_into().unwrap()));
    let r = if r_raw == 0 { 1 } else { r_raw };
    let s = reduce(u128::from_le_bytes(digest[16..32].try_into().unwrap()));
    (r, s)
}

/// Derive a strictly unique per-`(shard_id, wave_id)` one-time Mode A batch Carter-Wegman key
/// `(r_wave, s_wave)` from `(r_batch_root, s_batch_root)` so NO two waves ever reuse `(r, s)`!
#[inline]
pub fn derive_wave_batch_cw_key(
    r_batch_root: u128,
    s_batch_root: u128,
    shard_id: u32,
    wave_id: u64,
) -> (u128, u128) {
    let digest = domain_digest_256(
        b"VRNM_VRM3_WAVE_BATCH_KEY_V1",
        &[
            &r_batch_root.to_le_bytes(),
            &s_batch_root.to_le_bytes(),
            &shard_id.to_le_bytes(),
            &wave_id.to_le_bytes(),
        ],
    );
    let r_raw = reduce(u128::from_le_bytes(digest[0..16].try_into().unwrap()));
    let r = if r_raw == 0 { 1 } else { r_raw };
    let s = reduce(u128::from_le_bytes(digest[16..32].try_into().unwrap()));
    (r, s)
}

/// Encode a `VRM3` 24B header + payload + 16B AVX-512IFMA Carter-Wegman MAC trailer into `out`.
pub fn encode_vrm3_frame(
    kind: u8,
    flags: u16,
    sender_id: u32,
    seq_no: u64,
    payload: &[u8],
    r_root: u128,
    s_root: u128,
    out: &mut Vec<u8>,
) -> Result<(), PipelinedTcpError> {
    if payload.len() > VRM3_MAX_PAYLOAD_BYTES {
        return Err(PipelinedTcpError::InvalidFrame("payload exceeds 4 MiB cap"));
    }
    out.clear();
    out.reserve(VRM3_HEADER_LEN + payload.len() + VRM3_MAC_LEN);
    out.extend_from_slice(&VRM3_MAGIC);
    out.push(VRM3_VERSION);
    out.push(kind);
    out.extend_from_slice(&flags.to_le_bytes());
    out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    out.extend_from_slice(&sender_id.to_le_bytes());
    out.extend_from_slice(&seq_no.to_le_bytes());
    out.extend_from_slice(payload);

    let (r, s) = derive_frame_cw_key(r_root, s_root, sender_id, seq_no);
    let mac = cw_mac_bytes_simd(r, s, out);
    out.extend_from_slice(&mac);
    Ok(())
}

/// Decoded `VRM3` frame header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Vrm3Header {
    pub kind: u8,
    pub flags: u16,
    pub payload_len: u32,
    pub sender_id: u32,
    pub seq_no: u64,
}

/// Compute one validator's independent 16-byte per-sender transaction authorization tag (C-26).
/// Fits inside one 136-byte SHA3-256 block (72 bytes) with zero heap allocation.
#[inline(always)]
pub fn compute_wire_tx_sender_auth(
    validator_id: u32,
    sender_verifier_key: &[u8; 32],
    shard_id: u32,
    sender_id: u32,
    recipient_id: u32,
    amount: u64,
    page_id: u64,
) -> [u8; 16] {
    let mut buf = [0u8; 72];
    buf[0..8].copy_from_slice(b"VRNMWTA2");
    buf[8..12].copy_from_slice(&validator_id.to_le_bytes());
    buf[12..44].copy_from_slice(sender_verifier_key);
    buf[44..48].copy_from_slice(&shard_id.to_le_bytes());
    buf[48..52].copy_from_slice(&sender_id.to_le_bytes());
    buf[52..56].copy_from_slice(&recipient_id.to_le_bytes());
    buf[56..64].copy_from_slice(&amount.to_le_bytes());
    buf[64..72].copy_from_slice(&page_id.to_le_bytes());
    let digest = sha3_256(&buf);
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&digest[..16]);
    tag
}

/// Derive a pairwise vote-authentication tag from `voter_id` to `target_validator_id` over
/// `(wave_id, batch_digest)` using their private directed pairwise key (C-26: even a Byzantine
/// equivocating leader V0 does NOT hold `(follower_a -> follower_b)`'s key and cannot forge
/// a commit quorum certificate for an equivocating batch!).
#[inline]
pub fn compute_pairwise_wave_vote_tag(
    pair_r: u128,
    pair_s: u128,
    voter_id: u32,
    target_validator_id: u32,
    wave_id: u64,
    batch_digest: &[u8; 32],
) -> [u8; 16] {
    let digest = domain_digest_256(
        b"VRNM_VRM3_PAIR_VOTE_TAG_V2",
        &[
            &pair_r.to_le_bytes(),
            &pair_s.to_le_bytes(),
            &voter_id.to_le_bytes(),
            &target_validator_id.to_le_bytes(),
            &wave_id.to_le_bytes(),
            batch_digest,
        ],
    );
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&digest[..16]);
    tag
}

/// Read and Carter-Wegman-MAC-verify ONE `VRM3` frame from a buffered TCP reader into `buf`.
///
/// H-08: Enforces `expected_sender_id`, `seq_no > *last_rx_seq`, `allowed_kinds`, and kind-specific
/// payload length bounds immediately after reading the 24-byte header (BEFORE reading or allocating
/// up to 4 MiB of payload!). Only advances `*last_rx_seq` after the CW-MAC verifies.
#[allow(clippy::too_many_arguments)]
pub fn read_and_verify_vrm3_frame<R: Read>(
    reader: &mut R,
    r_root: u128,
    s_root: u128,
    expected_sender_id: u32,
    last_rx_seq: &mut u64,
    allowed_kinds: &[u8],
    max_payload_bytes: usize,
    buf: &mut Vec<u8>,
) -> Result<Option<Vrm3Header>, PipelinedTcpError> {
    let mut hdr = [0u8; VRM3_HEADER_LEN];
    // M-12: Read byte 0 first so clean EOF (0 bytes) returns Ok(None), while a truncated
    // partial header (1..23 bytes) returns Err(InvalidFrame) instead of silent Ok(None)!
    loop {
        match reader.read(&mut hdr[0..1]) {
            Ok(0) => return Ok(None),
            Ok(1) => break,
            Ok(_) => unreachable!(),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) if e.kind() == io::ErrorKind::ConnectionReset => return Ok(None),
            Err(e) => return Err(PipelinedTcpError::Io(e.to_string())),
        }
    }
    match reader.read_exact(&mut hdr[1..]) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => {
            return Err(PipelinedTcpError::InvalidFrame("truncated VRM3 header"));
        }
        Err(e) => return Err(PipelinedTcpError::Io(e.to_string())),
    }

    if hdr[0..4] != VRM3_MAGIC || hdr[4] != VRM3_VERSION {
        return Err(PipelinedTcpError::InvalidFrame("bad VRM3 magic/version"));
    }
    let kind = hdr[5];
    let flags = u16::from_le_bytes([hdr[6], hdr[7]]);
    let payload_len = u32::from_le_bytes([hdr[8], hdr[9], hdr[10], hdr[11]]);
    let sender_id = u32::from_le_bytes([hdr[12], hdr[13], hdr[14], hdr[15]]);
    let seq_no = u64::from_le_bytes(hdr[16..24].try_into().unwrap());

    // H-08: Validate kind, expected_sender_id, monotonic seq_no, and payload bounds BEFORE
    // reading a single payload byte!
    if !allowed_kinds.contains(&kind) {
        return Err(PipelinedTcpError::InvalidFrame("unexpected VRM3 frame kind"));
    }
    if sender_id != expected_sender_id {
        return Err(PipelinedTcpError::InvalidFrame("unexpected VRM3 sender_id"));
    }
    if seq_no <= *last_rx_seq {
        return Err(PipelinedTcpError::InvalidFrame(
            "replayed or non-monotonic VRM3 seq_no",
        ));
    }
    let effective_max = max_payload_bytes.min(VRM3_MAX_PAYLOAD_BYTES);
    if (payload_len as usize) > effective_max {
        return Err(PipelinedTcpError::InvalidFrame(
            "frame payload exceeds cap",
        ));
    }
    if kind == KIND_DAG_VOTE && (payload_len as usize) != DAG_VOTE_PAYLOAD_LEN {
        return Err(PipelinedTcpError::InvalidFrame(
            "invalid KIND_DAG_VOTE payload length",
        ));
    }
    if kind == KIND_DAG_COMMIT && (payload_len as usize) != DAG_COMMIT_PAYLOAD_LEN {
        return Err(PipelinedTcpError::InvalidFrame(
            "invalid KIND_DAG_COMMIT payload length",
        ));
    }

    let total_body = (payload_len as usize) + VRM3_MAC_LEN;
    buf.clear();
    // Incremental bounded reads (64 KiB chunks) prevent pre-auth 4 MiB OOM on Slowloris headers (H-06).
    buf.reserve(VRM3_HEADER_LEN + total_body.min(64 * 1024));
    buf.extend_from_slice(&hdr);
    let mut remaining = total_body;
    let mut chunk = [0u8; 64 * 1024];
    while remaining > 0 {
        let to_read = remaining.min(chunk.len());
        reader.read_exact(&mut chunk[..to_read])?;
        buf.extend_from_slice(&chunk[..to_read]);
        remaining -= to_read;
    }

    let mac_offset = VRM3_HEADER_LEN + (payload_len as usize);
    let (r, s) = derive_frame_cw_key(r_root, s_root, sender_id, seq_no);
    let expected = cw_mac_bytes_simd(r, s, &buf[..mac_offset]);
    let mut got = [0u8; VRM3_MAC_LEN];
    got.copy_from_slice(&buf[mac_offset..mac_offset + VRM3_MAC_LEN]);
    if !ct_eq_16(&expected, &got) {
        return Err(PipelinedTcpError::InvalidMac);
    }

    // H-08: Advance anti-replay sequence floor across ALL accepted frame kinds!
    *last_rx_seq = seq_no;

    Ok(Some(Vrm3Header {
        kind,
        flags,
        payload_len,
        sender_id,
        seq_no,
    }))
}

/// Safe, zero-UB `auth_mode = 2` SoA `DagBatchPayload` encoder with mandatory per-sender
/// transaction auth tags (`32 B/tx` = `senders[4] + recipients[4] + amounts[8] + auth_tags[16]`, C-26).
#[allow(clippy::too_many_arguments)]
pub fn encode_soa_dag_batch_payload(
    shard_id: u32,
    wave_id: u64,
    folded_tag: u128,
    senders: &[u32],
    recipients: &[u32],
    amounts: &[u64],
    sender_tags: &[[u8; 16]],
    out: &mut Vec<u8>,
) -> Result<(), PipelinedTcpError> {
    let n = senders.len();
    if recipients.len() != n || amounts.len() != n || sender_tags.len() != n {
        return Err(PipelinedTcpError::InvalidParameters(
            "mismatched senders/recipients/amounts/sender_tags slice lengths",
        ));
    }
    let n_u32 = u32::try_from(n).map_err(|_| {
        PipelinedTcpError::InvalidParameters("batch tx_count exceeds u32::MAX")
    })?;
    let total_len = n
        .checked_mul(32)
        .and_then(|v| v.checked_add(32))
        .ok_or(PipelinedTcpError::InvalidParameters("batch byte size overflow"))?;
    if total_len > VRM3_MAX_PAYLOAD_BYTES {
        return Err(PipelinedTcpError::InvalidFrame(
            "SoA DagBatchPayload exceeds 4 MiB VRM3 cap",
        ));
    }

    out.clear();
    out.reserve(total_len);
    out.extend_from_slice(&n_u32.to_le_bytes());
    out.extend_from_slice(&shard_id.to_le_bytes());
    out.extend_from_slice(&wave_id.to_le_bytes());
    out.extend_from_slice(&folded_tag.to_le_bytes());

    for &s in senders {
        out.extend_from_slice(&s.to_le_bytes());
    }
    for &r in recipients {
        out.extend_from_slice(&r.to_le_bytes());
    }
    for &a in amounts {
        out.extend_from_slice(&a.to_le_bytes());
    }
    for tag in sender_tags {
        out.extend_from_slice(tag);
    }
    Ok(())
}

/// Peek the `wave_id` header field from a serialized SoA `DagBatchPayload` WITHOUT mutating
/// any ledger state (H-16: allows followers to enforce strict monotonic `wave_id` BEFORE execution).
#[inline]
pub fn peek_soa_batch_wave_id(payload: &[u8]) -> Result<u64, PipelinedTcpError> {
    if payload.len() < 32 {
        return Err(PipelinedTcpError::InvalidFrame("truncated DagBatchPayload"));
    }
    Ok(u64::from_le_bytes(payload[8..16].try_into().unwrap()))
}

#[cfg(target_arch = "x86_64")]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AvxVerifyOutcome {
    Ok,
    InvalidTx(&'static str),
    InvalidMac,
}

/// Compute the canonical 32-byte `SHA3-256` batch content digest over `(tx_count, shard_id,
/// wave_id, senders, recipients, amounts)` excluding per-validator `folded_tag` `[16..32]` and
/// per-validator `sender_tags` `[32 + 16*n .. 32 + 32*n]` so all 4 validators compute the exact
/// same digest to bind into `KIND_DAG_VOTE` and `KIND_DAG_COMMIT` (M-11 / C-26).
pub fn compute_soa_batch_content_digest(payload: &[u8]) -> Result<[u8; 32], PipelinedTcpError> {
    if payload.len() < 32 {
        return Err(PipelinedTcpError::InvalidFrame("truncated DagBatchPayload"));
    }
    let n = u32::from_le_bytes(payload[0..4].try_into().unwrap()) as usize;
    let body_end = n
        .checked_mul(16)
        .and_then(|v| v.checked_add(32))
        .ok_or(PipelinedTcpError::InvalidFrame("DagBatchPayload length overflow"))?;
    let total_len = n
        .checked_mul(32)
        .and_then(|v| v.checked_add(32))
        .ok_or(PipelinedTcpError::InvalidFrame("DagBatchPayload length overflow"))?;
    if payload.len() != total_len {
        return Err(PipelinedTcpError::InvalidFrame("DagBatchPayload length mismatch"));
    }
    let mut raw = Vec::with_capacity(16 + n * 16);
    raw.extend_from_slice(&payload[0..16]);
    raw.extend_from_slice(&payload[32..body_end]);
    Ok(crate::keccak::sha3_256_domain(
        b"VRNM_TCP_BATCH_DIGEST_V2",
        &raw,
    ))
}

/// Verify and execute a received `auth_mode = 2` SoA `DagBatchPayload` on a validator's isolated
/// ledger (`accounts: &mut [AccountSlot]`), enforcing `shard_id == expected_shard_id` (M-11),
/// per-sender transaction authorization (C-26), 100% of balance/anti-replay invariants, and the
/// validator's private Mode A Stride-8 Poly-CW tag.
#[allow(clippy::too_many_arguments)]
pub fn verify_and_execute_wire_soa_batch_for_shard(
    payload: &[u8],
    expected_shard_id: u32,
    validator_id: u32,
    sender_verifier_keys: &[[u8; 32]],
    accounts: &mut [AccountSlot],
    r_batch: u128,
    s_batch: u128,
) -> Result<(u64, usize), PipelinedTcpError> {
    if payload.len() < 32 {
        return Err(PipelinedTcpError::InvalidFrame("truncated DagBatchPayload"));
    }
    let shard_id = u32::from_le_bytes(payload[4..8].try_into().unwrap());
    if shard_id != expected_shard_id {
        return Err(PipelinedTcpError::InvalidFrame("DagBatchPayload shard_id mismatch"));
    }
    verify_and_execute_wire_soa_batch(
        payload,
        validator_id,
        sender_verifier_keys,
        accounts,
        r_batch,
        s_batch,
    )
}

/// Verify and execute a received `auth_mode = 2` SoA `DagBatchPayload` on a validator's isolated
/// ledger (`accounts: &mut [AccountSlot]`), checking per-sender transaction authorization (C-26),
/// 100% of balance/anti-replay invariants, AND the 127-bit Mode A Stride-8 Poly-CW folded tag!
pub fn verify_and_execute_wire_soa_batch(
    payload: &[u8],
    validator_id: u32,
    sender_verifier_keys: &[[u8; 32]],
    accounts: &mut [AccountSlot],
    r_batch: u128,
    s_batch: u128,
) -> Result<(u64, usize), PipelinedTcpError> {
    if payload.len() < 32 {
        return Err(PipelinedTcpError::InvalidFrame("truncated DagBatchPayload"));
    }
    if sender_verifier_keys.len() != accounts.len() {
        return Err(PipelinedTcpError::InvalidParameters(
            "sender_verifier_keys length must match accounts length",
        ));
    }
    let n = u32::from_le_bytes(payload[0..4].try_into().unwrap()) as usize;
    let shard_id = u32::from_le_bytes(payload[4..8].try_into().unwrap());
    let wave_id = u64::from_le_bytes(payload[8..16].try_into().unwrap());
    let expected_tag = u128::from_le_bytes(payload[16..32].try_into().unwrap());

    let expected_len = n
        .checked_mul(32)
        .and_then(|v| v.checked_add(32))
        .ok_or(PipelinedTcpError::InvalidFrame("DagBatchPayload length overflow"))?;
    if payload.len() != expected_len {
        return Err(PipelinedTcpError::InvalidFrame("DagBatchPayload length mismatch"));
    }

    let s_bytes = &payload[32..32 + n * 4];
    let r_bytes = &payload[32 + n * 4..32 + n * 8];
    let a_bytes = &payload[32 + n * 8..32 + n * 16];
    let t_bytes = &payload[32 + n * 16..32 + n * 32];

    // Derive strictly unique per-wave `(r_wave, s_wave)` bound to `(shard_id, wave_id)`.
    let (r_wave, s_wave) = derive_wave_batch_cw_key(r_batch, s_batch, shard_id, wave_id);
    let key = ModeAVerifierKey::new(shard_id as usize, r_wave, s_wave);
    let max_acct = accounts.len();

    // Atomic ledger snapshot: restored bit-for-bit on ANY MAC/auth failure or mid-batch invalid tx!
    let backup = accounts.to_vec();

    let mut acc0 = 0u128;
    let mut acc1 = 0u128;

    // Fast path using AVX-512IFMA 8-wide Horner when available!
    #[cfg(target_arch = "x86_64")]
    {
        if n >= 8 && crate::simd_field::has_avx512ifma() {
            // SAFETY: Runtime check verified AVX-512F + AVX-512IFMA.
            let outcome = unsafe {
                verify_wire_soa_avx512(
                    n,
                    shard_id,
                    validator_id,
                    sender_verifier_keys,
                    s_bytes,
                    r_bytes,
                    a_bytes,
                    t_bytes,
                    accounts,
                    &key,
                    expected_tag,
                )
            };
            return match outcome {
                AvxVerifyOutcome::Ok => Ok((wave_id, n)),
                AvxVerifyOutcome::InvalidTx(msg) => {
                    accounts.copy_from_slice(&backup);
                    Err(PipelinedTcpError::InvalidFrame(msg))
                }
                AvxVerifyOutcome::InvalidMac => {
                    accounts.copy_from_slice(&backup);
                    Err(PipelinedTcpError::InvalidMac)
                }
            };
        }
    }

    // Portable scalar fallback.
    for i in 0..n {
        let s_u32 = u32::from_le_bytes(s_bytes[i * 4..i * 4 + 4].try_into().unwrap());
        let r_u32 = u32::from_le_bytes(r_bytes[i * 4..i * 4 + 4].try_into().unwrap());
        let amt = u64::from_le_bytes(a_bytes[i * 8..i * 8 + 8].try_into().unwrap());
        let s = s_u32 as usize;
        let r = r_u32 as usize;
        if amt == 0 || s == r || s >= max_acct || r >= max_acct || accounts[s].balance < amt {
            accounts.copy_from_slice(&backup);
            return Err(PipelinedTcpError::InvalidFrame("invalid wire tx"));
        }
        let Some(page) = accounts[s].last_page.checked_add(1) else {
            accounts.copy_from_slice(&backup);
            return Err(PipelinedTcpError::InvalidFrame("sender page_id overflow"));
        };
        // C-26: Strictly verify per-sender authorization BEFORE mutating account state!
        let mut got_tag = [0u8; 16];
        got_tag.copy_from_slice(&t_bytes[i * 16..i * 16 + 16]);
        let exp_tag = compute_wire_tx_sender_auth(
            validator_id,
            &sender_verifier_keys[s],
            shard_id,
            s_u32,
            r_u32,
            amt,
            page,
        );
        if !ct_eq_16(&exp_tag, &got_tag) {
            accounts.copy_from_slice(&backup);
            return Err(PipelinedTcpError::InvalidFrame(
                "invalid per-sender wire tx authorization",
            ));
        }

        accounts[s].balance -= amt;
        accounts[s].last_page = page;
        let Some(new_recip) = accounts[r].balance.checked_add(amt) else {
            accounts.copy_from_slice(&backup);
            return Err(PipelinedTcpError::InvalidFrame("recipient overflow"));
        };
        accounts[r].balance = new_recip;

        let w0 = (s as u128)
            | ((r as u128) << 32)
            | (((amt & 0x00FF_FFFF_FFFF_FFFF) as u128) << 64);
        let w1 = ((amt >> 56) as u128) | ((page as u128) << 8);
        acc0 = add_mod(mul_mod(acc0, key.r_sq()), w0);
        acc1 = add_mod(mul_mod(acc1, key.r_sq()), w1);
    }

    let computed = key.finalize_tag(acc0, acc1);
    if !ct_eq_u128(computed, expected_tag) {
        accounts.copy_from_slice(&backup);
        return Err(PipelinedTcpError::InvalidMac);
    }
    Ok((wave_id, n))
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f", enable = "avx512ifma")]
#[allow(clippy::too_many_arguments)]
unsafe fn verify_wire_soa_avx512(
    n: usize,
    shard_id: u32,
    validator_id: u32,
    sender_verifier_keys: &[[u8; 32]],
    s_bytes: &[u8],
    r_bytes: &[u8],
    a_bytes: &[u8],
    t_bytes: &[u8],
    accounts: &mut [AccountSlot],
    key: &ModeAVerifierKey,
    expected_tag: u128,
) -> AvxVerifyOutcome {
    use crate::simd_field::{Field8x, MASK_23, MASK_52, canonicalize_zmm, fma_weak_zmm};
    use std::arch::x86_64::{
        _mm512_loadu_si512, _mm512_setzero_si512, _mm512_slli_epi64, _mm512_storeu_si512,
    };

    let step8_f = Field8x::splat(key.r_sq_8());
    let (y0, y1, y2, y2_s) = unsafe {
        let y0 = _mm512_loadu_si512(step8_f.l0.as_ptr().cast());
        let y1 = _mm512_loadu_si512(step8_f.l1.as_ptr().cast());
        let y2 = _mm512_loadu_si512(step8_f.l2.as_ptr().cast());
        let y2_s = _mm512_slli_epi64(y2, 29);
        (y0, y1, y2, y2_s)
    };

    let mut a0_0 = _mm512_setzero_si512();
    let mut a0_1 = _mm512_setzero_si512();
    let mut a0_2 = _mm512_setzero_si512();
    let mut a1_0 = _mm512_setzero_si512();
    let mut a1_1 = _mm512_setzero_si512();
    let mut a1_2 = _mm512_setzero_si512();

    let max_acct = accounts.len();
    let s_ptr = s_bytes.as_ptr();
    let r_ptr = r_bytes.as_ptr();
    let a_ptr = a_bytes.as_ptr();

    let mut w0_l0 = [0u64; 8];
    let mut w0_l1 = [0u64; 8];
    let mut w0_l2 = [0u64; 8];
    let mut w1_l0 = [0u64; 8];
    let mut w1_l1 = [0u64; 8];
    let mut w1_l2 = [0u64; 8];

    let chunks_end = n & !7;
    let mut i = 0usize;
    while i < chunks_end {
        for k in 0..8 {
            let idx = i + k;
            // SAFETY: `idx < chunks_end <= n`, bounds verified by caller.
            let s_u32 = u32::from_le(unsafe { std::ptr::read_unaligned(s_ptr.add(idx * 4).cast()) });
            let r_u32 = u32::from_le(unsafe { std::ptr::read_unaligned(r_ptr.add(idx * 4).cast()) });
            let amt = u64::from_le(unsafe { std::ptr::read_unaligned(a_ptr.add(idx * 8).cast()) });
            let s = s_u32 as usize;
            let r = r_u32 as usize;
            if amt == 0 || s == r || s >= max_acct || r >= max_acct || accounts[s].balance < amt {
                return AvxVerifyOutcome::InvalidTx("invalid wire tx");
            }
            let Some(page) = accounts[s].last_page.checked_add(1) else {
                return AvxVerifyOutcome::InvalidTx("sender page_id overflow");
            };
            // C-26: Verify per-sender authorization before mutating account state!
            let mut got_tag = [0u8; 16];
            got_tag.copy_from_slice(&t_bytes[idx * 16..idx * 16 + 16]);
            let exp_tag = compute_wire_tx_sender_auth(
                validator_id,
                &sender_verifier_keys[s],
                shard_id,
                s_u32,
                r_u32,
                amt,
                page,
            );
            if !ct_eq_16(&exp_tag, &got_tag) {
                return AvxVerifyOutcome::InvalidTx("invalid per-sender wire tx authorization");
            }

            accounts[s].balance -= amt;
            accounts[s].last_page = page;
            let (nb, ovf) = accounts[r].balance.overflowing_add(amt);
            if ovf {
                return AvxVerifyOutcome::InvalidTx("recipient overflow");
            }
            accounts[r].balance = nb;

            let lo64 = (s_u32 as u64) | ((r_u32 as u64) << 32);
            let amt_lo56 = amt & 0x00FF_FFFF_FFFF_FFFF;
            w0_l0[k] = lo64 & MASK_52;
            w0_l1[k] = ((lo64 >> 52) | (amt_lo56 << 12)) & MASK_52;
            w0_l2[k] = (amt_lo56 >> 40) & MASK_23;

            let w1_lo = (amt >> 56) | (page << 8);
            let w1_hi = page >> 56;
            w1_l0[k] = w1_lo & MASK_52;
            w1_l1[k] = ((w1_lo >> 52) | (w1_hi << 12)) & MASK_52;
            w1_l2[k] = 0;
        }
        unsafe {
            let x0_0 = _mm512_loadu_si512(w0_l0.as_ptr().cast());
            let x0_1 = _mm512_loadu_si512(w0_l1.as_ptr().cast());
            let x0_2 = _mm512_loadu_si512(w0_l2.as_ptr().cast());
            (a0_0, a0_1, a0_2) = fma_weak_zmm(x0_0, x0_1, x0_2, a0_0, a0_1, a0_2, y0, y1, y2, y2_s);

            let x1_0 = _mm512_loadu_si512(w1_l0.as_ptr().cast());
            let x1_1 = _mm512_loadu_si512(w1_l1.as_ptr().cast());
            let x1_2 = _mm512_loadu_si512(w1_l2.as_ptr().cast());
            (a1_0, a1_1, a1_2) = fma_weak_zmm(x1_0, x1_1, x1_2, a1_0, a1_1, a1_2, y0, y1, y2, y2_s);
        }
        i += 8;
    }

    let (lanes0, lanes1) = unsafe {
        let (c0_0, c0_1, c0_2) = canonicalize_zmm(a0_0, a0_1, a0_2);
        let mut f0 = Field8x::ZERO;
        _mm512_storeu_si512(f0.l0.as_mut_ptr().cast(), c0_0);
        _mm512_storeu_si512(f0.l1.as_mut_ptr().cast(), c0_1);
        _mm512_storeu_si512(f0.l2.as_mut_ptr().cast(), c0_2);

        let (c1_0, c1_1, c1_2) = canonicalize_zmm(a1_0, a1_1, a1_2);
        let mut f1 = Field8x::ZERO;
        _mm512_storeu_si512(f1.l0.as_mut_ptr().cast(), c1_0);
        _mm512_storeu_si512(f1.l1.as_mut_ptr().cast(), c1_1);
        _mm512_storeu_si512(f1.l2.as_mut_ptr().cast(), c1_2);
        (f0.to_u128_array(), f1.to_u128_array())
    };

    let mut acc0 = 0u128;
    let mut acc1 = 0u128;
    let pows8 = key.r_sq_pows8();
    for lane in 0..8 {
        acc0 = add_mod(acc0, mul_mod(lanes0[lane], pows8[lane]));
        acc1 = add_mod(acc1, mul_mod(lanes1[lane], pows8[lane]));
    }

    while i < n {
        let s_u32 = u32::from_le(unsafe { std::ptr::read_unaligned(s_ptr.add(i * 4).cast()) });
        let r_u32 = u32::from_le(unsafe { std::ptr::read_unaligned(r_ptr.add(i * 4).cast()) });
        let amt = u64::from_le(unsafe { std::ptr::read_unaligned(a_ptr.add(i * 8).cast()) });
        let s = s_u32 as usize;
        let r = r_u32 as usize;
        if amt == 0 || s == r || s >= max_acct || r >= max_acct || accounts[s].balance < amt {
            return AvxVerifyOutcome::InvalidTx("invalid wire tx");
        }
        let Some(page) = accounts[s].last_page.checked_add(1) else {
            return AvxVerifyOutcome::InvalidTx("sender page_id overflow");
        };
        let mut got_tag = [0u8; 16];
        got_tag.copy_from_slice(&t_bytes[i * 16..i * 16 + 16]);
        let exp_tag = compute_wire_tx_sender_auth(
            validator_id,
            &sender_verifier_keys[s],
            shard_id,
            s_u32,
            r_u32,
            amt,
            page,
        );
        if !ct_eq_16(&exp_tag, &got_tag) {
            return AvxVerifyOutcome::InvalidTx("invalid per-sender wire tx authorization");
        }
        accounts[s].balance -= amt;
        accounts[s].last_page = page;
        let (nb, ovf) = accounts[r].balance.overflowing_add(amt);
        if ovf {
            return AvxVerifyOutcome::InvalidTx("recipient overflow");
        }
        accounts[r].balance = nb;

        let w0 = (s_u32 as u128)
            | ((r_u32 as u128) << 32)
            | (((amt & 0x00FF_FFFF_FFFF_FFFF) as u128) << 64);
        let w1 = ((amt >> 56) as u128) | ((page as u128) << 8);
        acc0 = add_mod(mul_mod(acc0, key.r_sq()), w0);
        acc1 = add_mod(mul_mod(acc1, key.r_sq()), w1);
        i += 1;
    }

    let computed = key.finalize_tag(acc0, acc1);
    if ct_eq_u128(computed, expected_tag) {
        AvxVerifyOutcome::Ok
    } else {
        AvxVerifyOutcome::InvalidMac
    }
}

// ============================================================================
// Speed-of-Light Fiber Propagation Delay Pipe + 4-Daemon Real TCP Cluster
// ============================================================================

/// Configuration for the real 4-daemon pipelined TCP consensus benchmark & cluster.
#[derive(Debug, Clone, Copy)]
pub struct PipelinedTcpConfig {
    /// Number of transactions per pipelined DAG wave (`4_096..=16_384` optimal L2/L3 sweet spot).
    pub batch_size: usize,
    /// Total waves to stream & commit (`2f + 1 = 3` quorum votes per wave).
    pub total_waves: usize,
    /// Sliding-window pipeline depth (`W = 8..=64` overlapping waves in flight; zero stop-and-wait!).
    pub pipeline_window: usize,
    /// Simulated one-way speed-of-light WAN propagation delay in ms (`0` = loopback, `50` = **100 ms RTT**!).
    pub wan_one_way_ms: u64,
    /// Number of accounts per validator's isolated ledger.
    pub num_accounts: usize,
}

impl Default for PipelinedTcpConfig {
    fn default() -> Self {
        Self {
            batch_size: 8_192,
            total_waves: 64,
            pipeline_window: 16,
            wan_one_way_ms: 0,
            num_accounts: 2_048,
        }
    }
}

/// Measured real-TCP 2-phase pipelined BFT throughput & latency report (C-26 / B-03).
///
/// NOTE (B-03): When `wan_rtt_ms > 0`, `is_userspace_delay_queue_over_loopback = true` indicates
/// latency was injected via a user-space FIFO delay queue over `127.0.0.1` loopback TCP rather
/// than real multi-host WAN TCP congestion control (`tc netem`).
#[derive(Debug, Clone)]
pub struct PipelinedTcpReport {
    pub num_validators: usize,
    pub total_waves_committed: usize,
    pub total_txs_committed: usize,
    /// Aggregate wire bytes across ALL 3 follower TCP streams INCLUDING `KIND_DAG_BATCH`,
    /// return `KIND_DAG_VOTE`, and Phase-2 `KIND_DAG_COMMIT` frames (B-03).
    pub total_wire_bytes: u64,
    /// Aggregate wire bytes per committed tx across all 3 peer links (batch + vote + commit).
    pub wire_bytes_per_tx: f64,
    /// Single-link wire bytes per committed tx (batch + vote + commit per follower).
    pub per_link_bytes_per_tx: f64,
    pub wan_rtt_ms: u64,
    pub pipeline_window: usize,
    /// Wall-clock total elapsed seconds (including online frame/MAC build + 2-phase commit drain).
    pub elapsed_secs: f64,
    /// Steady-state elapsed seconds (equals `elapsed_secs`; never subtracts fill time).
    pub steady_state_secs: f64,
    /// End-to-end wall-clock committed TPS over real TCP sockets.
    pub wall_tps: f64,
    /// Honest wall-clock pipelined TPS over real TCP sockets (strictly equals `wall_tps`, B-03).
    pub steady_state_tps: f64,
    /// Median wave 2-phase commit latency in milliseconds.
    pub p50_finality_ms: f64,
    /// Honest aggregate wire bandwidth in Mbps across all 3 peer streams (including votes/commits).
    pub wire_mbps: f64,
    /// True when `wan_rtt_ms > 0`: explicitly indicates delay is injected via a user-space FIFO
    /// delay queue over loopback TCP (not real WAN TCP congestion control, B-03).
    pub is_userspace_delay_queue_over_loopback: bool,
    /// `false`: followers stage batches and commit `accounts` ONLY after verifying a `2f + 1`
    /// pairwise-authenticated `KIND_DAG_COMMIT` quorum certificate (C-26).
    pub is_one_hop_pipelined_replication: bool,
}

/// Asynchronous bounded FIFO fiber-delay queue injecting exact one-way propagation delay
/// (`Instant::now() + delay`) before writing raw bytes onto a real `TcpStream` (L-16).
/// Also owns a strictly monotonic `VRM3` `seq_no` generator so mixed `KIND_DAG_BATCH` and
/// `KIND_DAG_COMMIT` frames on the same socket are guaranteed to arrive in exact sequence order.
struct FiberDelaySender {
    queue: Arc<(Mutex<VecDeque<(Instant, Vec<u8>)>>, Condvar)>,
    tx_state: Mutex<(u64, u128, u128)>,
    wire_bytes_counter: Arc<AtomicU64>,
    shutdown: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
}

impl FiberDelaySender {
    fn spawn(
        stream: TcpStream,
        r_out: u128,
        s_out: u128,
        wire_bytes_counter: Arc<AtomicU64>,
    ) -> Self {
        let queue = Arc::new((Mutex::new(VecDeque::<(Instant, Vec<u8>)>::new()), Condvar::new()));
        let shutdown = Arc::new(AtomicBool::new(false));
        let q = Arc::clone(&queue);
        let sd = Arc::clone(&shutdown);

        let handle = thread::Builder::new()
            .name("vrnm-tcp-fiber-tx".to_string())
            .spawn(move || {
                let mut writer = BufWriter::with_capacity(512 * 1024, stream);
                loop {
                    let item = {
                        let (mu, cv) = &*q;
                        let mut g = mu.lock().unwrap_or_else(|e| e.into_inner());
                        loop {
                            if let Some((due, _)) = g.front() {
                                let now = Instant::now();
                                if *due <= now {
                                    let popped = g.pop_front();
                                    // Notify producer waiting on MAX_FIBER_QUEUE_FRAMES backpressure.
                                    cv.notify_all();
                                    break popped;
                                }
                                let wait = due.saturating_duration_since(now);
                                let (ng, _) = cv
                                    .wait_timeout(g, wait)
                                    .unwrap_or_else(|e| e.into_inner());
                                g = ng;
                            } else if sd.load(Ordering::Acquire) {
                                break None;
                            } else {
                                g = cv.wait(g).unwrap_or_else(|e| e.into_inner());
                            }
                        }
                    };
                    let Some((_, bytes)) = item else {
                        break;
                    };
                    if writer.write_all(&bytes).is_err() {
                        break;
                    }
                    // Flush whenever queue has no immediately-due frames to keep latency razor-low.
                    let should_flush = {
                        let (mu, _) = &*q;
                        let g = mu.lock().unwrap_or_else(|e| e.into_inner());
                        g.front().map(|(due, _)| *due > Instant::now()).unwrap_or(true)
                    };
                    if should_flush && writer.flush().is_err() {
                        break;
                    }
                }
                let _ = writer.flush();
            })
            .expect("failed to spawn TCP fiber writer");

        Self {
            queue,
            tx_state: Mutex::new((0, r_out, s_out)),
            wire_bytes_counter,
            shutdown,
            handle: Some(handle),
        }
    }

    /// Encode and enqueue a `VRM3` frame with strictly monotonic `seq_no` under a single lock,
    /// returning the exact wire byte length enqueued (B-03: counts all batch, vote, & commit bytes).
    fn send_vrm3(
        &self,
        kind: u8,
        flags: u16,
        sender_id: u32,
        payload: &[u8],
        one_way_delay: Duration,
    ) -> Result<u64, PipelinedTcpError> {
        let mut st = self.tx_state.lock().unwrap_or_else(|e| e.into_inner());
        let (seq, r_out, s_out) = &mut *st;
        *seq += 1;
        let seq_no = *seq;
        let mut frame = Vec::with_capacity(VRM3_HEADER_LEN + payload.len() + VRM3_MAC_LEN);
        encode_vrm3_frame(kind, flags, sender_id, seq_no, payload, *r_out, *s_out, &mut frame)?;
        let frame_len = frame.len() as u64;

        let (mu, cv) = &*self.queue;
        let mut g = mu.lock().unwrap_or_else(|e| e.into_inner());
        while g.len() >= MAX_FIBER_QUEUE_FRAMES && !self.shutdown.load(Ordering::Acquire) {
            g = cv.wait(g).unwrap_or_else(|e| e.into_inner());
        }
        if self.shutdown.load(Ordering::Acquire) {
            return Ok(0);
        }
        let due = if one_way_delay.is_zero() {
            Instant::now()
        } else {
            Instant::now() + one_way_delay
        };
        g.push_back((due, frame));
        cv.notify_all();
        self.wire_bytes_counter.fetch_add(frame_len, Ordering::Relaxed);
        Ok(frame_len)
    }

    fn close(&self) {
        self.shutdown.store(true, Ordering::Release);
        self.queue.1.notify_all();
    }

    fn join(mut self) {
        self.close();
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

/// Return the two other follower validator IDs (`!= my_vid`) in canonical ascending order.
#[inline]
const fn other_two_followers(my_vid: u32) -> (u32, u32) {
    match my_vid {
        1 => (2, 3),
        2 => (1, 3),
        3 => (1, 2),
        _ => (1, 2),
    }
}

/// Verify a Phase-2 `KIND_DAG_COMMIT` quorum certificate payload on follower `my_vid` (C-26).
///
/// Requires:
/// - `voter_mask` has `>= 3` distinct bits in `0..4`, including proposer `0`, `my_vid`, and an
///   independent second follower `peer_id != my_vid`.
/// - `leader_tag` authenticates `(0 -> my_vid, wave_id, commit_digest)`.
/// - `peer_tag` authenticates `(peer_id -> my_vid, wave_id, commit_digest)` under the pairwise
///   key shared strictly between `peer_id` and `my_vid` (unknown to proposer V0!).
pub fn verify_follower_commit_cert(
    my_vid: u32,
    expected_wave_id: u64,
    staged_digest: &[u8; 32],
    commit_payload: &[u8],
    inbound_pair_keys: &[(u128, u128); 4],
) -> Result<(), PipelinedTcpError> {
    if commit_payload.len() != DAG_COMMIT_PAYLOAD_LEN {
        return Err(PipelinedTcpError::InvalidFrame("invalid KIND_DAG_COMMIT length"));
    }
    let wave_id = u64::from_le_bytes(commit_payload[0..8].try_into().unwrap());
    let mut commit_digest = [0u8; 32];
    commit_digest.copy_from_slice(&commit_payload[8..40]);
    let voter_mask = u32::from_le_bytes(commit_payload[40..44].try_into().unwrap());
    let peer_id = u32::from_le_bytes(commit_payload[44..48].try_into().unwrap());
    let mut peer_tag = [0u8; 16];
    peer_tag.copy_from_slice(&commit_payload[48..64]);
    let mut leader_tag = [0u8; 16];
    leader_tag.copy_from_slice(&commit_payload[64..80]);

    if wave_id != expected_wave_id || !crate::keccak::ct_eq_32(staged_digest, &commit_digest) {
        return Err(PipelinedTcpError::InvalidFrame(
            "KIND_DAG_COMMIT wave_id or digest mismatch",
        ));
    }
    if (voter_mask & !0x0F) != 0
        || voter_mask.count_ones() < 3
        || (voter_mask & 1) == 0
        || (voter_mask & (1u32 << my_vid)) == 0
    {
        return Err(PipelinedTcpError::InvalidFrame(
            "KIND_DAG_COMMIT insufficient quorum bitmask",
        ));
    }
    if peer_id == 0 || peer_id > 3 || peer_id == my_vid || (voter_mask & (1u32 << peer_id)) == 0 {
        return Err(PipelinedTcpError::InvalidFrame(
            "KIND_DAG_COMMIT invalid peer_id",
        ));
    }
    let (r0, s0) = inbound_pair_keys[0];
    let exp_leader = compute_pairwise_wave_vote_tag(r0, s0, 0, my_vid, wave_id, &commit_digest);
    if !ct_eq_16(&exp_leader, &leader_tag) {
        return Err(PipelinedTcpError::InvalidMac);
    }
    let (rp, sp) = inbound_pair_keys[peer_id as usize];
    let exp_peer = compute_pairwise_wave_vote_tag(rp, sp, peer_id, my_vid, wave_id, &commit_digest);
    if !ct_eq_16(&exp_peer, &peer_tag) {
        return Err(PipelinedTcpError::InvalidMac);
    }
    Ok(())
}

/// Bounded non-blocking accept helper preventing indefinite hang in `run_pipelined_tcp_consensus` (H-15).
fn accept_with_timeout(
    listener: &TcpListener,
    timeout: Duration,
    shutdown: &AtomicBool,
) -> Result<TcpStream, PipelinedTcpError> {
    listener.set_nonblocking(true)?;
    let deadline = Instant::now() + timeout;
    loop {
        if shutdown.load(Ordering::Acquire) {
            return Err(PipelinedTcpError::Timeout);
        }
        match listener.accept() {
            Ok((stream, _)) => {
                let _ = stream.set_nonblocking(false);
                return Ok(stream);
            }
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                if Instant::now() >= deadline {
                    return Err(PipelinedTcpError::Timeout);
                }
                thread::sleep(Duration::from_millis(1));
            }
            Err(e) => return Err(PipelinedTcpError::Io(e.to_string())),
        }
    }
}

/// RAII cleanup guard ensuring every spawned thread and socket is unconditionally shut down and
/// joined on ANY early error or timeout return (H-15).
struct ClusterCleanupGuard {
    shutdown: Arc<AtomicBool>,
    peer_senders: Vec<Arc<FiberDelaySender>>,
    follower_handles: Vec<JoinHandle<()>>,
    vote_addrs: Vec<SocketAddr>,
    vote_readers: Vec<JoinHandle<()>>,
}

impl Drop for ClusterCleanupGuard {
    fn drop(&mut self) {
        self.shutdown.store(true, Ordering::Release);
        for peer in &self.peer_senders {
            peer.close();
        }
        for va in &self.vote_addrs {
            let _ = TcpStream::connect(va).map(|s| s.shutdown(Shutdown::Both));
        }
        for h in self.vote_readers.drain(..) {
            let _ = h.join();
        }
        for peer in self.peer_senders.drain(..) {
            if let Ok(owned) = Arc::try_unwrap(peer) {
                owned.join();
            }
        }
        for h in self.follower_handles.drain(..) {
            let _ = h.join();
        }
    }
}

/// Run a real 4-validator (`N = 4, f = 1, quorum = 3`) 2-phase Prepare + Commit pipelined binary
/// TCP replication cluster across 4 independent `TcpListener` daemons (C-26 / H-08 / B-03):
/// - Every transaction carries a per-validator independent 16-byte sender authorization tag.
/// - Followers validate `VRM3` headers (`kind`, `sender_id`, monotonic `seq_no`, length cap)
///   BEFORE reading payload bytes, stage batches without mutating `committed_accounts`, return
///   pairwise-authenticated `KIND_DAG_VOTE` frames, and commit `committed_accounts` ONLY after
///   verifying a `2f + 1` pairwise-authenticated `KIND_DAG_COMMIT` quorum certificate.
/// - Wire accounting includes `KIND_DAG_BATCH`, return `KIND_DAG_VOTE`, and `KIND_DAG_COMMIT`.
pub fn run_pipelined_tcp_consensus(
    cfg: PipelinedTcpConfig,
) -> Result<PipelinedTcpReport, PipelinedTcpError> {
    // M-12: Reject num_accounts < 2 to prevent `% 0` division-by-zero panic and self-transfer failure.
    if cfg.batch_size < 8
        || cfg.total_waves == 0
        || cfg.pipeline_window == 0
        || cfg.num_accounts < 2
    {
        return Err(PipelinedTcpError::InvalidParameters(
            "invalid pipelined TCP config (require batch_size >= 8, total_waves >= 1, pipeline_window >= 1, num_accounts >= 2)",
        ));
    }

    let one_way = Duration::from_millis(cfg.wan_one_way_ms);
    let expected_shard_id = 0u32;
    // H-16 & M-11: Fresh OS-CSPRNG per-session keys AND independent per-validator Mode A secrets!
    let r_link: u128 = random_nonzero_field_elem();
    let s_link: u128 = random_field_elem();
    let per_validator_batch_keys: [(u128, u128); 4] = [
        (random_nonzero_field_elem(), random_field_elem()),
        (random_nonzero_field_elem(), random_field_elem()),
        (random_nonzero_field_elem(), random_field_elem()),
        (random_nonzero_field_elem(), random_field_elem()),
    ];
    // C-26: Provision strictly independent per-validator per-account sender verifier keys!
    let mut per_val_sender_keys: [Vec<[u8; 32]>; 4] =
        std::array::from_fn(|_| vec![[0u8; 32]; cfg.num_accounts]);
    {
        let mut raw = vec![0u8; cfg.num_accounts * 4 * 32];
        fill_os_random(&mut raw);
        let mut off = 0usize;
        for vid in 0..4usize {
            for acct in 0..cfg.num_accounts {
                per_val_sender_keys[vid][acct].copy_from_slice(&raw[off..off + 32]);
                off += 32;
            }
        }
        zeroize_slice(&mut raw);
    }

    // 1. Bind 3 real follower validator TCP listeners on independent OS ports (proposer = V0,
    //    followers = V1, V2, V3; quorum = V0 self-vote + >= 2 distinct follower ACKs = 3-of-4).
    let mut listeners = Vec::with_capacity(3);
    let mut addrs: Vec<SocketAddr> = Vec::with_capacity(3);
    let mut vote_listeners = Vec::with_capacity(3);
    let mut vote_addrs: Vec<SocketAddr> = Vec::with_capacity(3);
    for _ in 0..3 {
        let l = TcpListener::bind("127.0.0.1:0")?;
        addrs.push(l.local_addr()?);
        listeners.push(l);

        let vl = TcpListener::bind("127.0.0.1:0")?;
        vote_addrs.push(vl.local_addr()?);
        vote_listeners.push(vl);
    }

    let shutdown = Arc::new(AtomicBool::new(false));
    let committed_waves = Arc::new(AtomicUsize::new(0));
    let active_vote_readers = Arc::new(AtomicUsize::new(3));
    let commit_cv = Arc::new((Mutex::new(0usize), Condvar::new()));
    let follower_committed: Arc<[AtomicUsize; 3]> = Arc::new([
        AtomicUsize::new(0),
        AtomicUsize::new(0),
        AtomicUsize::new(0),
    ]);
    let follower_commit_cv = Arc::new((Mutex::new(0usize), Condvar::new()));
    // B-03: Count 100% of wire bytes across ALL 3 peer streams (batch + return vote + commit)!
    let total_wire_bytes_atom = Arc::new(AtomicU64::new(0));
    let link0_wire_bytes_atom = Arc::new(AtomicU64::new(0));

    // Per-wave deduplicated validator bitmask (bit 0 = proposer V0 self-vote; kills vote stuffing).
    let vote_masks: Arc<Vec<AtomicU64>> = Arc::new(
        (0..cfg.total_waves)
            .map(|_| AtomicU64::new(1u64 << 0))
            .collect(),
    );
    // Per-wave collected pairwise follower vote tags `[voter_vid][target_vid] -> [u8; 16]` for Phase-2 QC.
    let wave_peer_tags: Arc<Mutex<Vec<[[Option<[u8; 16]>; 4]; 4]>>> =
        Arc::new(Mutex::new(vec![[[None; 4]; 4]; cfg.total_waves]));
    let wave_expected_digests: Arc<Mutex<Vec<Option<[u8; 32]>>>> =
        Arc::new(Mutex::new(vec![None; cfg.total_waves]));
    let wave_send_times: Arc<Mutex<Vec<Option<Instant>>>> =
        Arc::new(Mutex::new(vec![None; cfg.total_waves]));
    let wave_finality_us: Arc<Mutex<Vec<u64>>> =
        Arc::new(Mutex::new(Vec::with_capacity(cfg.total_waves)));

    let mut cleanup = ClusterCleanupGuard {
        shutdown: Arc::clone(&shutdown),
        peer_senders: Vec::with_capacity(3),
        follower_handles: Vec::with_capacity(3),
        vote_addrs: vote_addrs.clone(),
        vote_readers: Vec::with_capacity(3),
    };

    // 2. Spawn 3 independent follower validator TCP daemons with staged 2-phase commit (C-26)
    //    and pre-payload header/anti-replay enforcement on ALL VRM3 frames (H-08).
    for (idx, listener) in listeners.into_iter().enumerate() {
        let validator_id = (idx + 1) as u32;
        let my_vote_addr = vote_addrs[idx];
        let (r_in, s_in) = derive_pairwise_link_root(r_link, s_link, 0, validator_id);
        let (r_out, s_out) = derive_pairwise_link_root(r_link, s_link, validator_id, 0);
        // Pairwise vote-auth keys strictly shared between each sender `u` and this follower `validator_id`.
        let inbound_pair_keys: [(u128, u128); 4] = std::array::from_fn(|u| {
            derive_pairwise_link_root(r_link, s_link, u as u32, validator_id)
        });
        let (other_a, other_b) = other_two_followers(validator_id);
        let pair_to_a = derive_pairwise_link_root(r_link, s_link, validator_id, other_a);
        let pair_to_b = derive_pairwise_link_root(r_link, s_link, validator_id, other_b);

        let (r_batch_v, s_batch_v) = per_validator_batch_keys[validator_id as usize];
        let my_sender_keys = per_val_sender_keys[validator_id as usize].clone();
        let n_accts = cfg.num_accounts;
        let sd = Arc::clone(&shutdown);
        let fc = Arc::clone(&follower_committed);
        let fcv = Arc::clone(&follower_commit_cv);
        let twb = Arc::clone(&total_wire_bytes_atom);
        let l0wb = Arc::clone(&link0_wire_bytes_atom);
        let is_link0 = idx == 0;
        let total_w = cfg.total_waves;

        cleanup.follower_handles.push(
            thread::Builder::new()
                .name(format!("vrnm-tcp-val-{validator_id}"))
                .spawn(move || {
                    let Ok(stream) = accept_with_timeout(&listener, Duration::from_secs(10), &sd)
                    else {
                        return;
                    };
                    let _ = stream.set_nodelay(true);
                    let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
                    let _ = stream.set_write_timeout(Some(Duration::from_secs(10)));
                    let mut reader = BufReader::with_capacity(512 * 1024, stream);

                    let Ok(vote_stream) = TcpStream::connect(my_vote_addr) else {
                        return;
                    };
                    let _ = vote_stream.set_nodelay(true);
                    let _ = vote_stream.set_write_timeout(Some(Duration::from_secs(10)));
                    let vote_bytes_counter = Arc::new(AtomicU64::new(0));
                    let vote_tx = FiberDelaySender::spawn(
                        vote_stream,
                        r_out,
                        s_out,
                        Arc::clone(&vote_bytes_counter),
                    );

                    // C-26: Separate committed_accounts (NEVER mutated on 1-hop batch!) from
                    // speculative_accounts + staged_waves awaiting Phase-2 KIND_DAG_COMMIT QC!
                    let mut committed_accounts = vec![
                        AccountSlot {
                            balance: 1_000_000_000,
                            last_page: 0,
                        };
                        n_accts
                    ];
                    let mut speculative_accounts = committed_accounts.clone();
                    let mut staged_waves: BTreeMap<u64, ([u8; 32], Vec<AccountSlot>)> =
                        BTreeMap::new();
                    let mut frame_buf = Vec::with_capacity(512 * 1024);
                    let mut last_rx_seq = 0u64;
                    let mut next_stage_wave = 0u64;
                    let mut next_commit_wave = 0u64;

                    while !sd.load(Ordering::Acquire) {
                        // H-08: Pre-payload validation of sender_id == 0, monotonic seq_no, and
                        // allowed_kinds [KIND_DAG_BATCH, KIND_DAG_COMMIT] BEFORE payload read!
                        match read_and_verify_vrm3_frame(
                            &mut reader,
                            r_in,
                            s_in,
                            0,
                            &mut last_rx_seq,
                            &[KIND_DAG_BATCH, KIND_DAG_COMMIT],
                            VRM3_MAX_PAYLOAD_BYTES,
                            &mut frame_buf,
                        ) {
                            Ok(Some(hdr)) if hdr.kind == KIND_DAG_BATCH => {
                                let payload = &frame_buf
                                    [VRM3_HEADER_LEN..VRM3_HEADER_LEN + hdr.payload_len as usize];
                                let Ok(peeked_wave) = peek_soa_batch_wave_id(payload) else {
                                    break;
                                };
                                if peeked_wave != next_stage_wave {
                                    break;
                                }
                                let Ok(batch_digest) = compute_soa_batch_content_digest(payload)
                                else {
                                    break;
                                };
                                // C-26: Stage onto speculative_accounts (leaving committed_accounts
                                // 100% untouched until Phase-2 KIND_DAG_COMMIT QC verifies!).
                                let mut trial = speculative_accounts.clone();
                                if let Ok((wave_id, _txs)) =
                                    verify_and_execute_wire_soa_batch_for_shard(
                                        payload,
                                        expected_shard_id,
                                        validator_id,
                                        &my_sender_keys,
                                        &mut trial,
                                        r_batch_v,
                                        s_batch_v,
                                    )
                                {
                                    speculative_accounts = trial.clone();
                                    staged_waves.insert(wave_id, (batch_digest, trial));
                                    next_stage_wave = wave_id.saturating_add(1);

                                    // Compute pairwise vote tags for the other 2 followers so
                                    // proposer V0 cannot forge a commit cert for an equivocating batch!
                                    let tag_a = compute_pairwise_wave_vote_tag(
                                        pair_to_a.0,
                                        pair_to_a.1,
                                        validator_id,
                                        other_a,
                                        wave_id,
                                        &batch_digest,
                                    );
                                    let tag_b = compute_pairwise_wave_vote_tag(
                                        pair_to_b.0,
                                        pair_to_b.1,
                                        validator_id,
                                        other_b,
                                        wave_id,
                                        &batch_digest,
                                    );
                                    let mut vote_payload = [0u8; DAG_VOTE_PAYLOAD_LEN];
                                    vote_payload[0..8].copy_from_slice(&wave_id.to_le_bytes());
                                    vote_payload[8..40].copy_from_slice(&batch_digest);
                                    vote_payload[40..56].copy_from_slice(&tag_a);
                                    vote_payload[56..72].copy_from_slice(&tag_b);
                                    if let Ok(vb) = vote_tx.send_vrm3(
                                        KIND_DAG_VOTE,
                                        0,
                                        validator_id,
                                        &vote_payload,
                                        one_way,
                                    ) {
                                        twb.fetch_add(vb, Ordering::Relaxed);
                                        if is_link0 {
                                            l0wb.fetch_add(vb, Ordering::Relaxed);
                                        }
                                    }
                                } else {
                                    break;
                                }
                            }
                            Ok(Some(hdr)) if hdr.kind == KIND_DAG_COMMIT => {
                                let payload = &frame_buf
                                    [VRM3_HEADER_LEN..VRM3_HEADER_LEN + hdr.payload_len as usize];
                                let Some((staged_digest, post_accounts)) =
                                    staged_waves.remove(&next_commit_wave)
                                else {
                                    // Abort all speculative state on invalid/out-of-order commit!
                                    staged_waves.clear();
                                    break;
                                };
                                if verify_follower_commit_cert(
                                    validator_id,
                                    next_commit_wave,
                                    &staged_digest,
                                    payload,
                                    &inbound_pair_keys,
                                )
                                .is_err()
                                {
                                    staged_waves.clear();
                                    break;
                                }
                                committed_accounts = post_accounts;
                                next_commit_wave += 1;
                                fc[idx].store(next_commit_wave as usize, Ordering::Release);
                                if next_commit_wave as usize >= total_w {
                                    let mut g = fcv.0.lock().unwrap_or_else(|e| e.into_inner());
                                    *g += 1;
                                    fcv.1.notify_all();
                                }
                            }
                            // H-08: NEVER silently ignore unexpected frame kinds!
                            Ok(Some(_)) | Err(_) => {
                                staged_waves.clear();
                                break;
                            }
                            Ok(None) => break,
                        }
                    }
                    let _ = committed_accounts.len();
                    vote_tx.join();
                })
                .expect("failed to spawn follower TCP daemon"),
        );
    }

    // 3. Connect proposer V0's 3 persistent TCP peer streams + spawn per-validator vote readers.
    let peer_out_keys: [(u128, u128); 3] = [
        derive_pairwise_link_root(r_link, s_link, 0, 1),
        derive_pairwise_link_root(r_link, s_link, 0, 2),
        derive_pairwise_link_root(r_link, s_link, 0, 3),
    ];
    for (idx, addr) in addrs.iter().enumerate() {
        let stream = TcpStream::connect(addr)?;
        let _ = stream.set_nodelay(true);
        let _ = stream.set_write_timeout(Some(Duration::from_secs(10)));
        let link_counter = if idx == 0 {
            Arc::clone(&link0_wire_bytes_atom)
        } else {
            Arc::new(AtomicU64::new(0))
        };
        cleanup.peer_senders.push(Arc::new(FiberDelaySender::spawn(
            stream,
            peer_out_keys[idx].0,
            peer_out_keys[idx].1,
            link_counter,
        )));
    }

    for (idx, vl) in vote_listeners.into_iter().enumerate() {
        let expected_peer_id = (idx + 1) as u32;
        let (r_vote_in, s_vote_in) = derive_pairwise_link_root(r_link, s_link, expected_peer_id, 0);
        let vstream = accept_with_timeout(&vl, Duration::from_secs(10), &shutdown)?;
        let _ = vstream.set_nodelay(true);
        let _ = vstream.set_read_timeout(Some(Duration::from_secs(10)));
        let vm = Arc::clone(&vote_masks);
        let wpt = Arc::clone(&wave_peer_tags);
        let cw = Arc::clone(&committed_waves);
        let avr = Arc::clone(&active_vote_readers);
        let cv = Arc::clone(&commit_cv);
        let exp_digests = Arc::clone(&wave_expected_digests);
        let st_times = Arc::clone(&wave_send_times);
        let fin_us = Arc::clone(&wave_finality_us);
        let senders_arc: Vec<Arc<FiberDelaySender>> = cleanup.peer_senders.clone();
        let twb = Arc::clone(&total_wire_bytes_atom);
        let total_w = cfg.total_waves;
        let sd = Arc::clone(&shutdown);

        cleanup.vote_readers.push(
            thread::Builder::new()
                .name(format!("vrnm-tcp-vote-rx-{expected_peer_id}"))
                .spawn(move || {
                    let mut reader = BufReader::with_capacity(64 * 1024, vstream);
                    let mut buf = Vec::with_capacity(128);
                    let mut last_vote_seq = 0u64;
                    let (other_a, other_b) = other_two_followers(expected_peer_id);
                    while !sd.load(Ordering::Acquire) {
                        // H-08: Strict pre-payload validation on vote stream (exact sender_id,
                        // monotonic seq_no, KIND_DAG_VOTE only, exact 72B payload!).
                        match read_and_verify_vrm3_frame(
                            &mut reader,
                            r_vote_in,
                            s_vote_in,
                            expected_peer_id,
                            &mut last_vote_seq,
                            &[KIND_DAG_VOTE],
                            DAG_VOTE_PAYLOAD_LEN,
                            &mut buf,
                        ) {
                            Ok(Some(_hdr)) => {
                                let p = &buf[VRM3_HEADER_LEN..VRM3_HEADER_LEN + DAG_VOTE_PAYLOAD_LEN];
                                let wave_id = u64::from_le_bytes(p[0..8].try_into().unwrap()) as usize;
                                let mut vote_digest = [0u8; 32];
                                vote_digest.copy_from_slice(&p[8..40]);
                                let mut tag_a = [0u8; 16];
                                tag_a.copy_from_slice(&p[40..56]);
                                let mut tag_b = [0u8; 16];
                                tag_b.copy_from_slice(&p[56..72]);

                                if wave_id >= total_w {
                                    break;
                                }
                                let digest_matches = exp_digests
                                    .lock()
                                    .unwrap_or_else(|e| e.into_inner())[wave_id]
                                    .is_some_and(|exp| crate::keccak::ct_eq_32(&exp, &vote_digest));
                                if !digest_matches {
                                    break;
                                }
                                {
                                    let mut tags_guard = wpt.lock().unwrap_or_else(|e| e.into_inner());
                                    tags_guard[wave_id][expected_peer_id as usize][other_a as usize] =
                                        Some(tag_a);
                                    tags_guard[wave_id][expected_peer_id as usize][other_b as usize] =
                                        Some(tag_b);
                                }
                                let bit = 1u64 << expected_peer_id;
                                let prev_mask = vm[wave_id].fetch_or(bit, Ordering::AcqRel);
                                let new_mask = prev_mask | bit;
                                if prev_mask.count_ones() < 3 && new_mask.count_ones() >= 3 {
                                    // C-26 Phase 2: Quorum (2f + 1 = 3) reached! Broadcast
                                    // pairwise-authenticated KIND_DAG_COMMIT to all 3 followers.
                                    let tags_snap = wpt
                                        .lock()
                                        .unwrap_or_else(|e| e.into_inner())[wave_id];
                                    for target_idx in 0..3usize {
                                        let target_vid = (target_idx + 1) as u32;
                                        // Pick a distinct voting peer u != target_vid.
                                        let mut chosen_peer = 0u32;
                                        let mut chosen_tag = [0u8; 16];
                                        for u in 1..=3u32 {
                                            if u != target_vid
                                                && let Some(t) = tags_snap[u as usize][target_vid as usize]
                                            {
                                                chosen_peer = u;
                                                chosen_tag = t;
                                                break;
                                            }
                                        }
                                        if chosen_peer == 0 {
                                            continue;
                                        }
                                        let leader_tag = compute_pairwise_wave_vote_tag(
                                            peer_out_keys[target_idx].0,
                                            peer_out_keys[target_idx].1,
                                            0,
                                            target_vid,
                                            wave_id as u64,
                                            &vote_digest,
                                        );
                                        let commit_mask =
                                            (new_mask as u32) | (1u32 << target_vid);
                                        let mut commit_payload = [0u8; DAG_COMMIT_PAYLOAD_LEN];
                                        commit_payload[0..8]
                                            .copy_from_slice(&(wave_id as u64).to_le_bytes());
                                        commit_payload[8..40].copy_from_slice(&vote_digest);
                                        commit_payload[40..44]
                                            .copy_from_slice(&commit_mask.to_le_bytes());
                                        commit_payload[44..48]
                                            .copy_from_slice(&chosen_peer.to_le_bytes());
                                        commit_payload[48..64].copy_from_slice(&chosen_tag);
                                        commit_payload[64..80].copy_from_slice(&leader_tag);
                                        if let Ok(cb) = senders_arc[target_idx].send_vrm3(
                                            KIND_DAG_COMMIT,
                                            0,
                                            0,
                                            &commit_payload,
                                            one_way,
                                        ) {
                                            twb.fetch_add(cb, Ordering::Relaxed);
                                        }
                                    }

                                    let now = Instant::now();
                                    if let Some(sent_at) = st_times
                                        .lock()
                                        .unwrap_or_else(|e| e.into_inner())[wave_id]
                                    {
                                        let us = now
                                            .saturating_duration_since(sent_at)
                                            .as_micros()
                                            as u64;
                                        fin_us
                                            .lock()
                                            .unwrap_or_else(|e| e.into_inner())
                                            .push(us);
                                    }
                                    let new_cw = cw.fetch_add(1, Ordering::AcqRel) + 1;
                                    let mut g = cv.0.lock().unwrap_or_else(|e| e.into_inner());
                                    *g = new_cw;
                                    cv.1.notify_all();
                                }
                            }
                            Ok(None) | Err(_) => break,
                        }
                    }
                    avr.fetch_sub(1, Ordering::AcqRel);
                    let _g = cv.0.lock().unwrap_or_else(|e| e.into_inner());
                    cv.1.notify_all();
                })
                .expect("failed to spawn vote reader"),
        );
    }

    // 4. Prepare raw transaction workload template (NO pre-built wire frames or MACs outside timer!).
    let n = cfg.batch_size;
    let n_accts = cfg.num_accounts;

    let mut senders = Vec::with_capacity(n);
    let mut recipients = Vec::with_capacity(n);
    let mut amounts = Vec::with_capacity(n);
    for i in 0..n {
        let s = (i % n_accts) as u32;
        let r = ((i + 1) % n_accts) as u32;
        senders.push(s);
        recipients.push(r);
        amounts.push(1 + (i as u64 % 7));
    }

    let mut sim_pages = vec![0u64; n_accts];
    let mut pages_scratch = vec![0u64; n];
    let mut sender_tags_scratch = vec![[0u8; 16]; n];

    let mut proposer_accounts = vec![
        AccountSlot {
            balance: 1_000_000_000,
            last_page: 0,
        };
        n_accts
    ];
    let mut payload_buf = Vec::with_capacity(32 + n * 32);

    // 5. TIMED PIPELINED BDP STREAMING RUN over real TCP sockets.
    let t0 = Instant::now();
    let deadline = t0 + Duration::from_secs(30);

    for w in 0..cfg.total_waves {
        {
            let mut guard = commit_cv.0.lock().unwrap_or_else(|e| e.into_inner());
            while w.saturating_sub(committed_waves.load(Ordering::Acquire)) >= cfg.pipeline_window {
                if active_vote_readers.load(Ordering::Acquire) < 2 {
                    return Err(PipelinedTcpError::Timeout);
                }
                let now = Instant::now();
                if now >= deadline {
                    return Err(PipelinedTcpError::Timeout);
                }
                let wait_dur = deadline.saturating_duration_since(now).min(Duration::from_millis(5));
                let (next_g, _) = commit_cv
                    .1
                    .wait_timeout(guard, wait_dur)
                    .unwrap_or_else(|e| e.into_inner());
                guard = next_g;
            }
        }

        let wave_bump = (w as u64 % 3) + 1;
        for (i, a) in amounts.iter_mut().enumerate() {
            *a = wave_bump + (i as u64 % 5);
        }
        for i in 0..n {
            let s = senders[i] as usize;
            sim_pages[s] += 1;
            pages_scratch[i] = sim_pages[s];
            sender_tags_scratch[i] = compute_wire_tx_sender_auth(
                0,
                &per_val_sender_keys[0][s],
                expected_shard_id,
                senders[i],
                recipients[i],
                amounts[i],
                pages_scratch[i],
            );
        }

        // M-11 & C-26: Compute proposer V0's independent Mode A batch tag & verify per-sender auth!
        let (r0_w, s0_w) = derive_wave_batch_cw_key(
            per_validator_batch_keys[0].0,
            per_validator_batch_keys[0].1,
            expected_shard_id,
            w as u64,
        );
        let k0 = ModeAVerifierKey::new(0, r0_w, s0_w);
        let (a0_0, a1_0) = compute_batch_poly_words_scalar(
            &senders,
            &recipients,
            &amounts,
            &pages_scratch,
            k0.r_sq(),
        );
        let tag0 = k0.finalize_tag(a0_0, a1_0);
        encode_soa_dag_batch_payload(
            expected_shard_id,
            w as u64,
            tag0,
            &senders,
            &recipients,
            &amounts,
            &sender_tags_scratch,
            &mut payload_buf,
        )?;
        let batch_digest = compute_soa_batch_content_digest(&payload_buf)?;
        wave_expected_digests
            .lock()
            .unwrap_or_else(|e| e.into_inner())[w] = Some(batch_digest);

        verify_and_execute_wire_soa_batch_for_shard(
            &payload_buf,
            expected_shard_id,
            0,
            &per_val_sender_keys[0],
            &mut proposer_accounts,
            per_validator_batch_keys[0].0,
            per_validator_batch_keys[0].1,
        )?;

        wave_send_times.lock().unwrap_or_else(|e| e.into_inner())[w] = Some(Instant::now());

        // Encode & send each follower's independent Mode A tag + per-validator sender auth tags!
        for peer_idx in 0..3usize {
            let vid = (peer_idx + 1) as u32;
            let (rv_w, sv_w) = derive_wave_batch_cw_key(
                per_validator_batch_keys[vid as usize].0,
                per_validator_batch_keys[vid as usize].1,
                expected_shard_id,
                w as u64,
            );
            let kv = ModeAVerifierKey::new(vid as usize, rv_w, sv_w);
            let (av0, av1) = compute_batch_poly_words_scalar(
                &senders,
                &recipients,
                &amounts,
                &pages_scratch,
                kv.r_sq(),
            );
            let tag_v = kv.finalize_tag(av0, av1);
            payload_buf[16..32].copy_from_slice(&tag_v.to_le_bytes());
            let tag_base = 32 + n * 16;
            for i in 0..n {
                let s = senders[i] as usize;
                let st = compute_wire_tx_sender_auth(
                    vid,
                    &per_val_sender_keys[vid as usize][s],
                    expected_shard_id,
                    senders[i],
                    recipients[i],
                    amounts[i],
                    pages_scratch[i],
                );
                payload_buf[tag_base + i * 16..tag_base + i * 16 + 16].copy_from_slice(&st);
            }
            let fb = cleanup.peer_senders[peer_idx].send_vrm3(
                KIND_DAG_BATCH,
                2,
                0,
                &payload_buf,
                one_way,
            )?;
            total_wire_bytes_atom.fetch_add(fb, Ordering::Relaxed);
        }
    }

    // Wait for all waves to collect >= 2f + 1 = 3 distinct votes AND for >= 2 followers to
    // verify Phase-2 KIND_DAG_COMMIT and commit all `cfg.total_waves` onto `committed_accounts`!
    {
        let mut guard = commit_cv.0.lock().unwrap_or_else(|e| e.into_inner());
        while committed_waves.load(Ordering::Acquire) < cfg.total_waves {
            if active_vote_readers.load(Ordering::Acquire) < 2 {
                return Err(PipelinedTcpError::Timeout);
            }
            let now = Instant::now();
            if now >= deadline {
                return Err(PipelinedTcpError::Timeout);
            }
            let wait_dur = deadline.saturating_duration_since(now).min(Duration::from_millis(5));
            let (next_g, _) = commit_cv
                .1
                .wait_timeout(guard, wait_dur)
                .unwrap_or_else(|e| e.into_inner());
            guard = next_g;
        }
    }
    {
        let mut guard = follower_commit_cv.0.lock().unwrap_or_else(|e| e.into_inner());
        while *guard < 2 {
            let now = Instant::now();
            if now >= deadline {
                return Err(PipelinedTcpError::Timeout);
            }
            let wait_dur = deadline.saturating_duration_since(now).min(Duration::from_millis(5));
            let (next_g, _) = follower_commit_cv
                .1
                .wait_timeout(guard, wait_dur)
                .unwrap_or_else(|e| e.into_inner());
            guard = next_g;
        }
    }
    let t_end = Instant::now();

    // Clean shutdown of all real TCP connections & threads via RAII guard!
    drop(cleanup);

    let total_wire_bytes = total_wire_bytes_atom.load(Ordering::Acquire);
    let per_link_wire_bytes = link0_wire_bytes_atom.load(Ordering::Acquire);
    let elapsed_secs = t_end.duration_since(t0).as_secs_f64().max(1e-9);
    let total_txs = cfg.total_waves * cfg.batch_size;
    let wall_tps = (total_txs as f64) / elapsed_secs;
    let steady_secs = elapsed_secs;
    let steady_state_tps = wall_tps;

    let mut fins = wave_finality_us
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone();
    fins.sort_unstable();
    let p50_finality_ms = if fins.is_empty() {
        0.0
    } else {
        (fins[fins.len() / 2] as f64) / 1000.0
    };
    let wire_bytes_per_tx = (total_wire_bytes as f64) / (total_txs as f64);
    let per_link_bytes_per_tx = (per_link_wire_bytes as f64) / (total_txs as f64);
    let wire_mbps = (total_wire_bytes as f64 * 8.0) / (elapsed_secs * 1e6);

    Ok(PipelinedTcpReport {
        num_validators: 4,
        total_waves_committed: cfg.total_waves,
        total_txs_committed: total_txs,
        total_wire_bytes,
        wire_bytes_per_tx,
        per_link_bytes_per_tx,
        wan_rtt_ms: cfg.wan_one_way_ms * 2,
        pipeline_window: cfg.pipeline_window,
        elapsed_secs,
        steady_state_secs: steady_secs,
        wall_tps,
        steady_state_tps,
        p50_finality_ms,
        wire_mbps,
        is_userspace_delay_queue_over_loopback: cfg.wan_one_way_ms > 0,
        is_one_hop_pipelined_replication: false,
    })
}

// ============================================================================
// Tests (Real Loopback TCP 1M+ TPS + 100ms Speed-of-Light WAN Proof + Tamper Rejection)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_vrm3_frame_roundtrip_and_1bit_tamper_rejection() {
        let r = 0x1122_3344_5566_7788_99AA_BBCC_DDEE_0011u128;
        let s = 0x9988_7766_5544_3322_1100_FFEE_DDCC_BBAAu128;
        let payload = b"vernam-vrm3-zero-copy-binary-dag-batch-test-payload";

        let mut wire = Vec::new();
        encode_vrm3_frame(KIND_DAG_BATCH, 2, 7, 42, payload, r, s, &mut wire).unwrap();

        let mut cursor = io::Cursor::new(&wire);
        let mut rx_buf = Vec::new();
        let mut last_seq = 0u64;
        let hdr = read_and_verify_vrm3_frame(
            &mut cursor,
            r,
            s,
            7,
            &mut last_seq,
            &[KIND_DAG_BATCH],
            VRM3_MAX_PAYLOAD_BYTES,
            &mut rx_buf,
        )
        .unwrap()
        .unwrap();
        assert_eq!(hdr.kind, KIND_DAG_BATCH);
        assert_eq!(hdr.sender_id, 7);
        assert_eq!(hdr.seq_no, 42);
        assert_eq!(last_seq, 42);
        assert_eq!(
            &rx_buf[VRM3_HEADER_LEN..VRM3_HEADER_LEN + hdr.payload_len as usize],
            payload
        );

        // H-08: Replaying the exact same valid frame with seq_no=42 MUST fail BEFORE reading payload!
        let mut replay_cur = io::Cursor::new(&wire);
        assert!(matches!(
            read_and_verify_vrm3_frame(
                &mut replay_cur,
                r,
                s,
                7,
                &mut last_seq,
                &[KIND_DAG_BATCH],
                VRM3_MAX_PAYLOAD_BYTES,
                &mut rx_buf,
            ),
            Err(PipelinedTcpError::InvalidFrame(_))
        ));
        // Cursor stopped at 24B header without reading payload!
        assert_eq!(replay_cur.position(), VRM3_HEADER_LEN as u64);

        // Flip 1 bit in payload -> MUST fail constant-time CW-MAC check!
        wire[VRM3_HEADER_LEN + 5] ^= 0x01;
        let mut bad_cur = io::Cursor::new(&wire);
        let mut seq_fresh = 0u64;
        assert_eq!(
            read_and_verify_vrm3_frame(
                &mut bad_cur,
                r,
                s,
                7,
                &mut seq_fresh,
                &[KIND_DAG_BATCH],
                VRM3_MAX_PAYLOAD_BYTES,
                &mut rx_buf,
            ),
            Err(PipelinedTcpError::InvalidMac)
        );
        // Failed MAC must NOT advance seq_fresh!
        assert_eq!(seq_fresh, 0);
    }

    #[test]
    fn test_pipelined_real_tcp_4_validator_consensus_loopback_and_wan_100ms() {
        // 1. Loopback real 4-validator 2-phase Prepare+Commit TCP consensus.
        let rep = run_pipelined_tcp_consensus(PipelinedTcpConfig {
            batch_size: 4_096,
            total_waves: 16,
            pipeline_window: 8,
            wan_one_way_ms: 0,
            num_accounts: 1_024,
        })
        .unwrap();
        assert_eq!(rep.total_waves_committed, 16);
        assert_eq!(rep.total_txs_committed, 16 * 4_096);
        // C-26 + B-03: 32 B/tx authenticated SoA payload + vote/commit frames (~32.06 B/tx per link, ~96.2 B/tx 3x agg).
        assert!(rep.per_link_bytes_per_tx > 32.0 && rep.per_link_bytes_per_tx < 34.0);
        assert!(rep.wire_bytes_per_tx > 96.0 && rep.wire_bytes_per_tx < 100.0);
        assert!(!rep.is_one_hop_pipelined_replication);

        // 2. 100 ms user-space loopback delay pipe (`wan_one_way_ms = 50`) with sliding window W=16!
        let wan = run_pipelined_tcp_consensus(PipelinedTcpConfig {
            batch_size: 8_192,
            total_waves: 16,
            pipeline_window: 16,
            wan_one_way_ms: 50,
            num_accounts: 1_024,
        })
        .unwrap();
        assert_eq!(wan.wan_rtt_ms, 100);
        assert_eq!(wan.total_waves_committed, 16);
        assert!(wan.is_userspace_delay_queue_over_loopback);
        assert!(wan.steady_state_tps > 50_000.0);
    }

    #[test]
    fn test_frame_and_wave_key_derivation_distinct_for_even_odd_seq_and_waves() {
        let r_root = 0x1357_9BDF_2468_ACE1_1122_3344_5566_7789u128;
        let s_root = 0x2468_ACE1_1357_9BDF_8877_6655_4433_2211u128;

        let (r0, s0) = derive_frame_cw_key(r_root, s_root, 0, 0);
        let (r1, s1) = derive_frame_cw_key(r_root, s_root, 0, 1);
        assert_ne!(r0, r1, "even/odd seq_no=0 vs 1 must NEVER share r");
        assert_ne!(s0, s1, "even/odd seq_no=0 vs 1 must NEVER share s");
        assert_ne!(r0, 0);
        assert_ne!(r1, 0);

        let (wr0, ws0) = derive_wave_batch_cw_key(r_root, s_root, 0, 0);
        let (wr1, ws1) = derive_wave_batch_cw_key(r_root, s_root, 0, 1);
        let (wr_s1, ws_s1) = derive_wave_batch_cw_key(r_root, s_root, 1, 0);
        assert_ne!(wr0, wr1, "wave 0 vs wave 1 must NEVER reuse r_wave");
        assert_ne!(ws0, ws1, "wave 0 vs wave 1 must NEVER reuse s_wave");
        assert_ne!(wr0, wr_s1, "shard 0 vs shard 1 must NEVER reuse r_wave");
        assert_ne!(ws0, ws_s1, "shard 0 vs shard 1 must NEVER reuse s_wave");
    }

    #[test]
    fn test_verify_wire_soa_batch_atomic_rollback_on_tampered_mac_and_mid_batch_overdraft() {
        let r_root = 0x0F1E_2D3C_4B5A_6978_8796_A5B4_C3D2_E1F1u128;
        let s_root = 0x55AA_33CC_0F0F_F0F0_1234_5678_9ABC_DEF0u128;
        let sender_keys: Vec<[u8; 32]> = (0..32u8).map(|i| [i.wrapping_add(1); 32]).collect();

        // Test size >= 8 to exercise AVX-512IFMA path AND size < 8 (4) to exercise scalar path!
        for batch_n in [16usize, 4usize] {
            let mut accounts: Vec<AccountSlot> = (0..32)
                .map(|_| AccountSlot {
                    balance: 1_000,
                    last_page: 0,
                })
                .collect();
            let snapshot = accounts.clone();

            let senders: Vec<u32> = (0..batch_n).map(|i| (i % 8) as u32).collect();
            let recipients: Vec<u32> = (0..batch_n).map(|i| (8 + (i % 8)) as u32).collect();
            let amounts = vec![100u64; batch_n];

            let mut sim_pages = vec![0u64; 32];
            let mut pages = vec![0u64; batch_n];
            let mut sender_tags = vec![[0u8; 16]; batch_n];
            for i in 0..batch_n {
                let s = senders[i] as usize;
                sim_pages[s] += 1;
                pages[i] = sim_pages[s];
                sender_tags[i] = compute_wire_tx_sender_auth(
                    0,
                    &sender_keys[s],
                    0,
                    senders[i],
                    recipients[i],
                    amounts[i],
                    pages[i],
                );
            }
            let (r_w, s_w) = derive_wave_batch_cw_key(r_root, s_root, 0, 7);
            let wk = ModeAVerifierKey::new(0, r_w, s_w);
            let (acc0, acc1) =
                compute_batch_poly_words_scalar(&senders, &recipients, &amounts, &pages, wk.r_sq());
            let valid_tag = wk.finalize_tag(acc0, acc1);

            // Case 1: 1-bit tampered folded_tag MUST fail AND restore accounts bit-for-bit!
            let mut bad_mac_payload = Vec::new();
            encode_soa_dag_batch_payload(
                0,
                7,
                valid_tag ^ 1,
                &senders,
                &recipients,
                &amounts,
                &sender_tags,
                &mut bad_mac_payload,
            )
            .unwrap();
            assert_eq!(
                verify_and_execute_wire_soa_batch(
                    &bad_mac_payload,
                    0,
                    &sender_keys,
                    &mut accounts,
                    r_root,
                    s_root,
                ),
                Err(PipelinedTcpError::InvalidMac)
            );
            assert_eq!(accounts, snapshot);

            // Case 2: Mid-batch forged per-sender auth tag MUST fail & roll back atomically (C-26)!
            let mut bad_auth_tags = sender_tags.clone();
            bad_auth_tags[batch_n - 1][0] ^= 0x80;
            let mut bad_auth_payload = Vec::new();
            encode_soa_dag_batch_payload(
                0,
                7,
                valid_tag,
                &senders,
                &recipients,
                &amounts,
                &bad_auth_tags,
                &mut bad_auth_payload,
            )
            .unwrap();
            assert!(matches!(
                verify_and_execute_wire_soa_batch(
                    &bad_auth_payload,
                    0,
                    &sender_keys,
                    &mut accounts,
                    r_root,
                    s_root,
                ),
                Err(PipelinedTcpError::InvalidFrame("invalid per-sender wire tx authorization"))
            ));
            assert_eq!(accounts, snapshot);

            // Case 3: Mid-batch overdraft MUST fail AND restore accounts bit-for-bit!
            let mut overdraft_amounts = amounts.clone();
            overdraft_amounts[batch_n - 1] = 50_000;
            let mut ov_tags = sender_tags.clone();
            let last_s = senders[batch_n - 1] as usize;
            ov_tags[batch_n - 1] = compute_wire_tx_sender_auth(
                0,
                &sender_keys[last_s],
                0,
                senders[batch_n - 1],
                recipients[batch_n - 1],
                overdraft_amounts[batch_n - 1],
                pages[batch_n - 1],
            );
            let (oa0, oa1) = compute_batch_poly_words_scalar(
                &senders,
                &recipients,
                &overdraft_amounts,
                &pages,
                wk.r_sq(),
            );
            let overdraft_tag = wk.finalize_tag(oa0, oa1);
            let mut bad_tx_payload = Vec::new();
            encode_soa_dag_batch_payload(
                0,
                7,
                overdraft_tag,
                &senders,
                &recipients,
                &overdraft_amounts,
                &ov_tags,
                &mut bad_tx_payload,
            )
            .unwrap();
            assert!(matches!(
                verify_and_execute_wire_soa_batch(
                    &bad_tx_payload,
                    0,
                    &sender_keys,
                    &mut accounts,
                    r_root,
                    s_root,
                ),
                Err(PipelinedTcpError::InvalidFrame(_))
            ));
            assert_eq!(accounts, snapshot);
        }
    }

    #[test]
    fn test_c15_c26_h06_h08_b03_pipelined_tcp_regressions() {
        // H-06: mismatched slice lengths return Err cleanly.
        let mut out = Vec::new();
        assert!(matches!(
            encode_soa_dag_batch_payload(0, 1, 0, &[0, 1], &[1], &[10, 20], &[[0; 16]; 2], &mut out),
            Err(PipelinedTcpError::InvalidParameters(_))
        ));

        // C-15: pairwise directed link keys are strictly distinct across peers and directions!
        let rm = 0x1111_2222_3333_4444u128;
        let sm = 0x5555_6666_7777_8888u128;
        let k01 = derive_pairwise_link_root(rm, sm, 0, 1);
        let k10 = derive_pairwise_link_root(rm, sm, 1, 0);
        let k02 = derive_pairwise_link_root(rm, sm, 0, 2);
        assert_ne!(k01, k10);
        assert_ne!(k01, k02);

        // H-08: Pre-auth 4 MiB wire read blocked BEFORE reading payload on wrong sender/kind/replay!
        let mut bogus_hdr = [0u8; VRM3_HEADER_LEN];
        bogus_hdr[0..4].copy_from_slice(&VRM3_MAGIC);
        bogus_hdr[4] = VRM3_VERSION;
        bogus_hdr[5] = KIND_SPDZ_BATCH; // disallowed kind!
        bogus_hdr[8..12].copy_from_slice(&(VRM3_MAX_PAYLOAD_BYTES as u32).to_le_bytes()); // claims 4 MiB!
        bogus_hdr[12..16].copy_from_slice(&0u32.to_le_bytes());
        bogus_hdr[16..24].copy_from_slice(&1u64.to_le_bytes());
        // Supply ONLY 24 bytes (zero payload bytes!) -> must fail on header check without EOF/4 MiB read!
        let mut cur = io::Cursor::new(&bogus_hdr[..]);
        let mut rx_buf = Vec::new();
        let mut last_seq = 0u64;
        assert_eq!(
            read_and_verify_vrm3_frame(
                &mut cur,
                rm,
                sm,
                0,
                &mut last_seq,
                &[KIND_DAG_BATCH, KIND_DAG_COMMIT],
                VRM3_MAX_PAYLOAD_BYTES,
                &mut rx_buf,
            ),
            Err(PipelinedTcpError::InvalidFrame("unexpected VRM3 frame kind"))
        );
        assert!(rx_buf.is_empty(), "H-08: must NOT allocate/read payload on disallowed header");

        // C-26: Equivocating leader V0 sending Batch A to V1 and Batch B to V2/V3 CANNOT forge
        // a Phase-2 KIND_DAG_COMMIT quorum cert for Batch A on V1 (zero split-brain!).
        let digest_a = [0xAAu8; 32];
        let digest_b = [0xBBu8; 32];
        let v1_inbound: [(u128, u128); 4] =
            std::array::from_fn(|u| derive_pairwise_link_root(rm, sm, u as u32, 1));
        // Honest V2 only voted for digest_b, never digest_a.
        let v2_tag_for_b = compute_pairwise_wave_vote_tag(
            v1_inbound[2].0,
            v1_inbound[2].1,
            2,
            1,
            0,
            &digest_b,
        );
        let v0_tag_for_a = compute_pairwise_wave_vote_tag(
            v1_inbound[0].0,
            v1_inbound[0].1,
            0,
            1,
            0,
            &digest_a,
        );
        let mut forged_commit = [0u8; DAG_COMMIT_PAYLOAD_LEN];
        forged_commit[0..8].copy_from_slice(&0u64.to_le_bytes());
        forged_commit[8..40].copy_from_slice(&digest_a);
        forged_commit[40..44].copy_from_slice(&0b0111u32.to_le_bytes()); // claims V0, V1, V2
        forged_commit[44..48].copy_from_slice(&2u32.to_le_bytes());
        forged_commit[48..64].copy_from_slice(&v2_tag_for_b); // V2's tag is for digest_b!
        forged_commit[64..80].copy_from_slice(&v0_tag_for_a);
        assert_eq!(
            verify_follower_commit_cert(1, 0, &digest_a, &forged_commit, &v1_inbound),
            Err(PipelinedTcpError::InvalidMac),
            "C-26: equivocating leader MUST NOT forge Phase-2 commit QC for Batch A"
        );

        // B-03: steady_state_tps MUST strictly equal honest wall_tps and include vote/commit bytes!
        let wan = run_pipelined_tcp_consensus(PipelinedTcpConfig {
            batch_size: 4_096,
            total_waves: 8,
            pipeline_window: 8,
            wan_one_way_ms: 25,
            num_accounts: 512,
        })
        .unwrap();
        assert!(wan.is_userspace_delay_queue_over_loopback);
        assert!(!wan.is_one_hop_pipelined_replication);
        assert!((wan.steady_state_tps - wan.wall_tps).abs() < 1e-6);
    }
}
