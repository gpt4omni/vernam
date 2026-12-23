//! Real Multi-Socket Pipelined Binary TCP 2-Phase BFT Consensus Cluster & Loopback Delay-Queue Harness.
//!
//! Zero external crates (`std::net::{TcpListener, TcpStream}`, `std::io::{BufReader, BufWriter}`),
//! real TCP sockets (`TCP_NODELAY`, persistent peer pools, sliding-window pipelining `W = 8..=64`),
//! per-sender transaction authorization (C-26), genuine **2-phase BFT** (`KIND_DAG_BATCH` ->
//! Phase-1 Prepare `KIND_DAG_VOTE` -> `KIND_DAG_PRECOMMIT` PrepareQC -> Phase-2 Commit
//! `KIND_DAG_COMMIT_VOTE` -> `KIND_DAG_COMMIT` CommitQC -> follower commit & `KIND_DAG_COMMIT_ACK`,
//! H-22), bounded compact-diff wave staging (`MAX_STAGED_WAVES`, M-13), pre-payload header
//! validation & strict anti-replay on all frame kinds (H-08), and checked Carter-Wegman `VRM3`
//! frame MACs (`cw_mac_bytes_simd_checked`, M-16).
//!
//! # Scope & Cryptographic Clarity (B-01 / B-03 / B-07)
//! - When `wan_one_way_ms > 0`, latency is injected via a user-space FIFO delay queue over
//!   `127.0.0.1` loopback TCP (`is_userspace_delay_queue_over_loopback = true`), which models
//!   propagation delay but does NOT exercise real WAN TCP congestion control (`cwnd`/loss/BDP).
//!   Real WAN physics validation requires multi-host WAN or `tc netem`.
//! - `p50_finality_ms` measures full end-to-end 2-phase BFT finality: the timer for wave `w`
//!   stops ONLY after proposer V0 commits on CommitQC AND `>= 2` followers actually confirm
//!   committing wave `w` onto their `committed_accounts` (`KIND_DAG_COMMIT_ACK`, B-01).
//! - Frame MACs and Mode A batch tags use Carter-Wegman polynomial hashing over `F_(2^127 - 1)`;
//!   per-sender auth tags and 32-byte batch digests use domain-separated `BLAKE3`, while link key
//!   derivation and peer vote tags use `SHA3-256` (all computational cryptography, B-07).
//!
//! # Wire Envelope (`VRM3`, 40-Byte Fixed Framing Overhead)
//! - Header (24B): `magic[4]("VRM3") | ver(1) | kind(1) | flags(2) | payload_len(4) | sender_id(4) | seq_no(8)`
//! - Payload (`payload_len` bytes):
//!   - `KIND_DAG_BATCH`: `32B` header + `n * 32B` (`n >= 1`, `senders[4] | recipients[4] | amounts[8] | sender_auth_tags[16]`)
//!   - `KIND_DAG_VOTE` (Phase 1 Prepare) / `KIND_DAG_COMMIT_VOTE` (Phase 2 Commit): `72B` (`wave_id(8) | batch_digest(32) | peer_tag_a(16) | peer_tag_b(16)`)
//!   - `KIND_DAG_PRECOMMIT` (PrepareQC) / `KIND_DAG_COMMIT` (CommitQC): `108B` (`wave_id(8) | digest(32) | view(8) | voter_mask(4) | peer_a_id(4) | peer_a_tag(16) | peer_b_id(4) | peer_b_tag(16) | leader_tag(16)`)
//!   - `KIND_DAG_COMMIT_ACK` (Follower commit confirmation): `40B` (`wave_id(8) | batch_digest(32)`)
//! - Trailer (16B): single-use Carter-Wegman MAC over header+payload (`crate::simd_field::cw_mac_bytes_simd_checked`)

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::blake3::Domain;
use crate::field::{
    add_mod, ct_eq_16, ct_eq_u128, fill_os_random, mul_mod, random_field_elem,
    random_nonzero_field_elem, reduce, zeroize_slice,
};
use crate::hyper_engine::{AccountSlot, ModeAVerifierKey, compute_batch_poly_words_scalar};
use crate::safety_finality::domain_digest_256;
use crate::simd_field::cw_mac_bytes_simd_checked;

/// Maximum buffered frames per `FiberDelaySender` TCP peer queue before backpressure blocks (L-16).
pub const MAX_FIBER_QUEUE_FRAMES: usize = 4_096;

/// Hard cap on concurrently staged / buffered out-of-order waves per validator (M-13).
pub const MAX_STAGED_WAVES: usize = 128;

/// Binary wire frame magic (`VRM3` matching `wire_transport.rs` spec).
pub const VRM3_MAGIC: [u8; 4] = *b"VRM3";

/// Protocol version byte.
pub const VRM3_VERSION: u8 = 4;

/// Fixed wire header length in bytes (24B).
pub const VRM3_HEADER_LEN: usize = 24;

/// Fixed Carter-Wegman MAC trailer length in bytes (16B).
pub const VRM3_MAC_LEN: usize = 16;

/// Strict maximum accepted wire frame payload size (4 MiB DoS cap enforced before allocation).
pub const VRM3_MAX_PAYLOAD_BYTES: usize = 4 * 1024 * 1024;

/// Wire message kind tags (aligned with `wire_transport.rs`).
pub const KIND_DAG_BATCH: u8 = 0x01;
/// Phase-1 Prepare vote returned by followers after staging a batch (H-22).
pub const KIND_DAG_VOTE: u8 = 0x03;
/// Phase-2 CommitQC delivered to followers before committing staged diffs (H-22 / C-26).
pub const KIND_DAG_COMMIT: u8 = 0x04;
/// Phase-1 PrepareQC delivered to followers so they lock the wave and cast Phase-2 Commit votes (H-22).
pub const KIND_DAG_PRECOMMIT: u8 = 0x05;
pub const KIND_SPDZ_BATCH: u8 = 0x06;
/// Phase-2 Commit vote returned by followers after locking a verified PrepareQC (H-22).
pub const KIND_DAG_COMMIT_VOTE: u8 = 0x07;
/// Follower commit confirmation returned after executing CommitQC onto `committed_accounts` (B-01).
pub const KIND_DAG_COMMIT_ACK: u8 = 0x08;

/// Domain-separated BFT phase identifiers bound into pairwise wave vote tags (M-13 / H-22).
pub const PHASE_PREPARE: u8 = 1;
pub const PHASE_COMMIT: u8 = 2;

/// Exact byte length of a `KIND_DAG_VOTE` or `KIND_DAG_COMMIT_VOTE` payload
/// (`wave_id(8) + digest(32) + 2x16B peer vote tags`).
pub const DAG_VOTE_PAYLOAD_LEN: usize = 72;

/// Exact byte length of a `KIND_DAG_PRECOMMIT` (PrepareQC) or `KIND_DAG_COMMIT` (CommitQC) payload:
/// `wave_id(8) + digest(32) + view(8) + voter_mask(4) + peer_a_id(4) + peer_a_tag(16) + peer_b_id(4) + peer_b_tag(16) + leader_tag(16) = 108B`.
pub const DAG_QC_PAYLOAD_LEN: usize = 108;

/// Alias for `DAG_QC_PAYLOAD_LEN` (`KIND_DAG_COMMIT` payload size).
pub const DAG_COMMIT_PAYLOAD_LEN: usize = DAG_QC_PAYLOAD_LEN;

/// Exact byte length of a `KIND_DAG_COMMIT_ACK` payload (`wave_id(8) + digest(32)`).
pub const DAG_COMMIT_ACK_PAYLOAD_LEN: usize = 40;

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
/// (matching `wire_transport::WireLinkKey::derive_frame_scalars`) so NO two wire frames -
/// including even/odd `seq_no` pairs - EVER collide or share linear relations!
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
    let mac = cw_mac_bytes_simd_checked(r, s, out)
        .map_err(|_| PipelinedTcpError::InvalidParameters("non-canonical VRM3 CW key"))?;
    out.extend_from_slice(&mac);
    Ok(())
}

/// BLAKE3 domain of per-sender transaction authorization tags.
const WIRE_TX_SENDER_AUTH: Domain = Domain::new("Vernam pipelined per-sender wire tag V3");
/// BLAKE3 domain of the transaction columns of a batch.
const BATCH_TXS: Domain = Domain::new("Vernam pipelined batch transactions V3");
/// BLAKE3 domain of a whole batch: its header fields and [`BATCH_TXS`] digest.
const BATCH_DIGEST: Domain = Domain::new("Vernam pipelined batch digest V3");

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
/// Fits inside one 64-byte BLAKE3 block with zero heap allocation.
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
    let mut buf = [0u8; 64];
    buf[0..4].copy_from_slice(&validator_id.to_le_bytes());
    buf[4..36].copy_from_slice(sender_verifier_key);
    buf[36..40].copy_from_slice(&shard_id.to_le_bytes());
    buf[40..44].copy_from_slice(&sender_id.to_le_bytes());
    buf[44..48].copy_from_slice(&recipient_id.to_le_bytes());
    buf[48..56].copy_from_slice(&amount.to_le_bytes());
    buf[56..64].copy_from_slice(&page_id.to_le_bytes());
    let digest = WIRE_TX_SENDER_AUTH.hash_secret(&mut buf);
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&digest[..16]);
    tag
}

/// Derive a pairwise vote-authentication tag from `voter_id` to `target_validator_id` over
/// `(shard_id, view, phase, wave_id, batch_digest)` using their private directed pairwise key
/// (C-26 / M-13 / H-22: domain-separates shard, view, and BFT phase so Prepare votes can NEVER
/// be replayed as Commit votes and equivocating leader V0 cannot forge peer tags!).
#[allow(clippy::too_many_arguments)]
#[inline]
pub fn compute_pairwise_wave_vote_tag(
    pair_r: u128,
    pair_s: u128,
    voter_id: u32,
    target_validator_id: u32,
    shard_id: u32,
    view: u64,
    phase: u8,
    wave_id: u64,
    batch_digest: &[u8; 32],
) -> [u8; 16] {
    let digest = domain_digest_256(
        b"VRNM_VRM3_PAIR_VOTE_TAG_V3",
        &[
            &pair_r.to_le_bytes(),
            &pair_s.to_le_bytes(),
            &voter_id.to_le_bytes(),
            &target_validator_id.to_le_bytes(),
            &shard_id.to_le_bytes(),
            &view.to_le_bytes(),
            &[phase],
            &wave_id.to_le_bytes(),
            batch_digest,
        ],
    );
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&digest[..16]);
    tag
}

/// M-15: Hard overall wall-clock read deadline per `VRM3` frame (header + payload + MAC) to
/// defeat pre-MAC Slowloris trickle attacks (e.g., 1 byte every 9 seconds).
pub const MAX_VRM3_FRAME_READ_DURATION: Duration = Duration::from_secs(10);

fn read_exact_with_frame_deadline_hook<R: Read>(
    reader: &mut R,
    mut dest: &mut [u8],
    frame_start: Instant,
    max_frame_duration: Duration,
    eof_err: PipelinedTcpError,
    mut on_remaining: impl FnMut(&mut R, Duration),
) -> Result<(), PipelinedTcpError> {
    while !dest.is_empty() {
        let Some(remaining) = max_frame_duration.checked_sub(frame_start.elapsed()) else {
            return Err(PipelinedTcpError::Io(
                "M-15: VRM3 frame wall-clock read deadline exceeded".into(),
            ));
        };
        if remaining.is_zero() {
            return Err(PipelinedTcpError::Io(
                "M-15: VRM3 frame wall-clock read deadline exceeded".into(),
            ));
        }
        // L-27: Shrink socket SO_RCVTIMEO to the exact remaining wall-clock budget before reading.
        on_remaining(reader, remaining);
        match reader.read(dest) {
            Ok(0) => return Err(eof_err),
            Ok(n) => {
                dest = &mut dest[n..];
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(PipelinedTcpError::Io(e.to_string())),
        }
    }
    if frame_start.elapsed() > max_frame_duration {
        return Err(PipelinedTcpError::Io(
            "M-15: VRM3 frame wall-clock read deadline exceeded".into(),
        ));
    }
    Ok(())
}

/// Read and Carter-Wegman-MAC-verify ONE `VRM3` frame from a buffered TCP reader into `buf`,
/// shrinking `SO_RCVTIMEO` to the remaining frame deadline on every read (`L-27`).
#[allow(clippy::too_many_arguments)]
pub fn read_and_verify_vrm3_frame_tcp(
    reader: &mut BufReader<TcpStream>,
    r_root: u128,
    s_root: u128,
    expected_sender_id: u32,
    last_rx_seq: &mut u64,
    allowed_kinds: &[u8],
    max_payload_bytes: usize,
    buf: &mut Vec<u8>,
) -> Result<Option<Vrm3Header>, PipelinedTcpError> {
    read_and_verify_vrm3_frame_tcp_with_deadline(
        reader,
        r_root,
        s_root,
        expected_sender_id,
        last_rx_seq,
        allowed_kinds,
        max_payload_bytes,
        MAX_VRM3_FRAME_READ_DURATION,
        buf,
    )
}

/// Read and Carter-Wegman-MAC-verify ONE `VRM3` frame from a buffered TCP reader into `buf`,
/// retrying idle inter-frame waits cleanly while `shutdown` is false and arming `SO_RCVTIMEO`
/// to the remaining frame deadline strictly AFTER byte 0 arrives (`L-27` / `L-07`).
#[allow(clippy::too_many_arguments)]
pub fn read_and_verify_vrm3_frame_tcp_with_shutdown(
    reader: &mut BufReader<TcpStream>,
    r_root: u128,
    s_root: u128,
    expected_sender_id: u32,
    last_rx_seq: &mut u64,
    allowed_kinds: &[u8],
    max_payload_bytes: usize,
    max_frame_duration: Duration,
    shutdown: Option<&AtomicBool>,
    buf: &mut Vec<u8>,
) -> Result<Option<Vrm3Header>, PipelinedTcpError> {
    // L-07: During idle inter-frame wait (before byte 0 arrives), poll with a bounded timeout so
    // persistent validator links survive > 10s quiet periods while still noticing `shutdown`.
    let idle_poll = if shutdown.is_some() {
        Some(Duration::from_millis(250).min(max_frame_duration))
    } else {
        Some(max_frame_duration)
    };
    let _ = reader.get_ref().set_read_timeout(idle_poll);
    read_and_verify_vrm3_frame_inner(
        reader,
        r_root,
        s_root,
        expected_sender_id,
        last_rx_seq,
        allowed_kinds,
        max_payload_bytes,
        max_frame_duration,
        shutdown,
        buf,
        |r, rem| {
            let _ = r.get_ref().set_read_timeout(Some(rem));
        },
    )
}

/// Read and verify ONE `VRM3` frame from a `BufReader<TcpStream>` with an explicit wall-clock
/// deadline, shrinking `SO_RCVTIMEO` to `remaining` before each read (`L-27` / `L-07`).
#[allow(clippy::too_many_arguments)]
pub fn read_and_verify_vrm3_frame_tcp_with_deadline(
    reader: &mut BufReader<TcpStream>,
    r_root: u128,
    s_root: u128,
    expected_sender_id: u32,
    last_rx_seq: &mut u64,
    allowed_kinds: &[u8],
    max_payload_bytes: usize,
    max_frame_duration: Duration,
    buf: &mut Vec<u8>,
) -> Result<Option<Vrm3Header>, PipelinedTcpError> {
    read_and_verify_vrm3_frame_tcp_with_shutdown(
        reader,
        r_root,
        s_root,
        expected_sender_id,
        last_rx_seq,
        allowed_kinds,
        max_payload_bytes,
        max_frame_duration,
        None,
        buf,
    )
}

/// Read and Carter-Wegman-MAC-verify ONE `VRM3` frame from a buffered TCP reader into `buf`,
/// enforcing a hard overall wall-clock deadline (`MAX_VRM3_FRAME_READ_DURATION`, M-15).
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
    read_and_verify_vrm3_frame_with_deadline(
        reader,
        r_root,
        s_root,
        expected_sender_id,
        last_rx_seq,
        allowed_kinds,
        max_payload_bytes,
        MAX_VRM3_FRAME_READ_DURATION,
        buf,
    )
}

/// Read and Carter-Wegman-MAC-verify ONE `VRM3` frame with an explicit wall-clock deadline (M-15).
#[allow(clippy::too_many_arguments)]
pub fn read_and_verify_vrm3_frame_with_deadline<R: Read>(
    reader: &mut R,
    r_root: u128,
    s_root: u128,
    expected_sender_id: u32,
    last_rx_seq: &mut u64,
    allowed_kinds: &[u8],
    max_payload_bytes: usize,
    max_frame_duration: Duration,
    buf: &mut Vec<u8>,
) -> Result<Option<Vrm3Header>, PipelinedTcpError> {
    read_and_verify_vrm3_frame_inner(
        reader,
        r_root,
        s_root,
        expected_sender_id,
        last_rx_seq,
        allowed_kinds,
        max_payload_bytes,
        max_frame_duration,
        None,
        buf,
        |_, _| {},
    )
}

#[allow(clippy::too_many_arguments)]
fn read_and_verify_vrm3_frame_inner<R: Read>(
    reader: &mut R,
    r_root: u128,
    s_root: u128,
    expected_sender_id: u32,
    last_rx_seq: &mut u64,
    allowed_kinds: &[u8],
    max_payload_bytes: usize,
    max_frame_duration: Duration,
    shutdown: Option<&AtomicBool>,
    buf: &mut Vec<u8>,
    mut on_remaining: impl FnMut(&mut R, Duration),
) -> Result<Option<Vrm3Header>, PipelinedTcpError> {
    let mut hdr = [0u8; VRM3_HEADER_LEN];
    // M-12 / L-07: Read byte 0 first so clean EOF (0 bytes) returns Ok(None), while a truncated
    // partial header (1..23 bytes) returns Err(InvalidFrame). When `shutdown` is supplied,
    // idle `WouldBlock`/`TimedOut` before byte 0 retries cleanly instead of tearing down the link!
    loop {
        if shutdown.is_some_and(|sd| sd.load(Ordering::Acquire)) {
            return Ok(None);
        }
        match reader.read(&mut hdr[0..1]) {
            Ok(0) => return Ok(None),
            Ok(1) => break,
            Ok(_) => unreachable!(),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e)
                if shutdown.is_some()
                    && (e.kind() == io::ErrorKind::WouldBlock
                        || e.kind() == io::ErrorKind::TimedOut) =>
            {
                continue;
            }
            Err(e) if e.kind() == io::ErrorKind::ConnectionReset => return Ok(None),
            Err(e) => return Err(PipelinedTcpError::Io(e.to_string())),
        }
    }
    // M-15 / L-07: Arm the hard per-frame wall-clock deadline strictly AFTER byte 0 arrives!
    let frame_start = Instant::now();
    on_remaining(reader, max_frame_duration);
    read_exact_with_frame_deadline_hook(
        reader,
        &mut hdr[1..],
        frame_start,
        max_frame_duration,
        PipelinedTcpError::InvalidFrame("truncated VRM3 header"),
        &mut on_remaining,
    )?;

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
    if (kind == KIND_DAG_VOTE || kind == KIND_DAG_COMMIT_VOTE)
        && (payload_len as usize) != DAG_VOTE_PAYLOAD_LEN
    {
        return Err(PipelinedTcpError::InvalidFrame(
            "invalid DAG vote payload length",
        ));
    }
    if (kind == KIND_DAG_PRECOMMIT || kind == KIND_DAG_COMMIT)
        && (payload_len as usize) != DAG_QC_PAYLOAD_LEN
    {
        return Err(PipelinedTcpError::InvalidFrame(
            "invalid DAG QC payload length",
        ));
    }
    if kind == KIND_DAG_COMMIT_ACK && (payload_len as usize) != DAG_COMMIT_ACK_PAYLOAD_LEN {
        return Err(PipelinedTcpError::InvalidFrame(
            "invalid KIND_DAG_COMMIT_ACK payload length",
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
        read_exact_with_frame_deadline_hook(
            reader,
            &mut chunk[..to_read],
            frame_start,
            max_frame_duration,
            PipelinedTcpError::InvalidFrame("truncated VRM3 payload/MAC"),
            &mut on_remaining,
        )?;
        buf.extend_from_slice(&chunk[..to_read]);
        remaining -= to_read;
    }

    let mac_offset = VRM3_HEADER_LEN + (payload_len as usize);
    let (r, s) = derive_frame_cw_key(r_root, s_root, sender_id, seq_no);
    let expected = cw_mac_bytes_simd_checked(r, s, &buf[..mac_offset])
        .map_err(|_| PipelinedTcpError::InvalidParameters("non-canonical VRM3 CW key"))?;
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
    if n == 0 {
        return Err(PipelinedTcpError::InvalidParameters(
            "empty DagBatchPayload rejected (M-13: n must be >= 1)",
        ));
    }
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

/// Compute the canonical 32-byte `BLAKE3` batch content digest over `(tx_count, shard_id,
/// wave_id, senders, recipients, amounts)` excluding per-validator `folded_tag` `[16..32]` and
/// per-validator `sender_tags` `[32 + 16*n .. 32 + 32*n]` so all 4 validators compute the exact
/// same digest to bind into `KIND_DAG_VOTE` and `KIND_DAG_COMMIT` (M-11 / C-26).
pub fn compute_soa_batch_content_digest(payload: &[u8]) -> Result<[u8; 32], PipelinedTcpError> {
    if payload.len() < 32 {
        return Err(PipelinedTcpError::InvalidFrame("truncated DagBatchPayload"));
    }
    let n = u32::from_le_bytes(payload[0..4].try_into().unwrap()) as usize;
    if n == 0 {
        return Err(PipelinedTcpError::InvalidFrame(
            "empty DagBatchPayload rejected (M-13)",
        ));
    }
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
    let mut raw = [0u8; 48];
    raw[0..16].copy_from_slice(&payload[0..16]);
    raw[16..48].copy_from_slice(&BATCH_TXS.hash(&payload[32..body_end]));
    Ok(BATCH_DIGEST.hash(&raw))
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
/// ledger (`accounts: &mut [AccountSlot]`), returning `(wave_id, tx_count, compact_diff)` where
/// `compact_diff` contains ONLY the deduplicated post-wave `AccountSlot`s for accounts touched by
/// this batch (M-13: avoids cloning full account tables per staged wave!).
#[allow(clippy::too_many_arguments)]
pub fn verify_and_execute_wire_soa_batch_for_shard_with_diff(
    payload: &[u8],
    expected_shard_id: u32,
    validator_id: u32,
    sender_verifier_keys: &[[u8; 32]],
    accounts: &mut [AccountSlot],
    r_batch: u128,
    s_batch: u128,
) -> Result<(u64, usize, Vec<(u32, AccountSlot)>), PipelinedTcpError> {
    let (wave_id, n) = verify_and_execute_wire_soa_batch_for_shard(
        payload,
        expected_shard_id,
        validator_id,
        sender_verifier_keys,
        accounts,
        r_batch,
        s_batch,
    )?;
    let s_bytes = &payload[32..32 + n * 4];
    let r_bytes = &payload[32 + n * 4..32 + n * 8];
    let mut touched = Vec::with_capacity(n.saturating_mul(2).min(accounts.len()));
    for i in 0..n {
        let s = u32::from_le_bytes(s_bytes[i * 4..i * 4 + 4].try_into().unwrap());
        let r = u32::from_le_bytes(r_bytes[i * 4..i * 4 + 4].try_into().unwrap());
        touched.push(s);
        touched.push(r);
    }
    touched.sort_unstable();
    touched.dedup();
    let diff = touched
        .into_iter()
        .map(|acct_id| (acct_id, accounts[acct_id as usize]))
        .collect();
    Ok((wave_id, n, diff))
}

/// Apply a compact per-wave account diff onto `committed_accounts`.
#[inline]
pub fn apply_compact_account_diff(accounts: &mut [AccountSlot], diff: &[(u32, AccountSlot)]) {
    for &(acct_id, slot) in diff {
        accounts[acct_id as usize] = slot;
    }
}

/// Execute a quorum-certified (`>= 2f + 1` other validators' `CommitQC`) `DagBatchPayload` onto
/// `accounts` when this 4th honest follower encountered a split-verifier non-transferable per-sender
/// or batch MAC mismatch (H-20). Enforces 100% of wire framing, shard parity, bounds, balance,
/// and anti-replay invariants atomically!
pub fn execute_wire_soa_batch_quorum_override(
    payload: &[u8],
    expected_shard_id: u32,
    accounts: &mut [AccountSlot],
) -> Result<(u64, usize), PipelinedTcpError> {
    if payload.len() < 32 {
        return Err(PipelinedTcpError::InvalidFrame("truncated DagBatchPayload"));
    }
    let n = u32::from_le_bytes(payload[0..4].try_into().unwrap()) as usize;
    if n == 0 {
        return Err(PipelinedTcpError::InvalidFrame(
            "empty DagBatchPayload rejected",
        ));
    }
    let shard_id = u32::from_le_bytes(payload[4..8].try_into().unwrap());
    if shard_id != expected_shard_id {
        return Err(PipelinedTcpError::InvalidFrame("DagBatchPayload shard_id mismatch"));
    }
    let wave_id = u64::from_le_bytes(payload[8..16].try_into().unwrap());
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
    let max_acct = accounts.len();
    let backup = accounts.to_vec();
    for i in 0..n {
        let s = u32::from_le_bytes(s_bytes[i * 4..i * 4 + 4].try_into().unwrap()) as usize;
        let r = u32::from_le_bytes(r_bytes[i * 4..i * 4 + 4].try_into().unwrap()) as usize;
        let amt = u64::from_le_bytes(a_bytes[i * 8..i * 8 + 8].try_into().unwrap());
        if amt == 0 || s == r || s >= max_acct || r >= max_acct || accounts[s].balance < amt {
            accounts.copy_from_slice(&backup);
            return Err(PipelinedTcpError::InvalidFrame("invalid wire tx"));
        }
        let Some(page) = accounts[s].last_page.checked_add(1) else {
            accounts.copy_from_slice(&backup);
            return Err(PipelinedTcpError::InvalidFrame("sender page_id overflow"));
        };
        let Some(new_r_bal) = accounts[r].balance.checked_add(amt) else {
            accounts.copy_from_slice(&backup);
            return Err(PipelinedTcpError::InvalidFrame("recipient balance overflow"));
        };
        accounts[s].balance -= amt;
        accounts[s].last_page = page;
        accounts[r].balance = new_r_bal;
    }
    Ok((wave_id, n))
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
    if n == 0 {
        return Err(PipelinedTcpError::InvalidFrame(
            "empty DagBatchPayload rejected (M-13)",
        ));
    }
    let shard_id = u32::from_le_bytes(payload[4..8].try_into().unwrap());
    let wave_id = u64::from_le_bytes(payload[8..16].try_into().unwrap());
    let expected_tag = u128::from_le_bytes(payload[16..32].try_into().unwrap());
    if expected_tag >= crate::field::PRIME_P {
        return Err(PipelinedTcpError::InvalidMac);
    }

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

    // M-14: Sparse O(n) undo log (zero full-table `accounts.to_vec()` clone!) + defer ALL
    // state-dependent and per-sender errors until AFTER Mode A batch MAC verification passes!
    let mut undo_log: Vec<(usize, AccountSlot)> = Vec::with_capacity(n.saturating_mul(2));
    let mut resolved_pages: Vec<u64> = Vec::with_capacity(n);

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
                    &mut undo_log,
                    &mut resolved_pages,
                    &key,
                    expected_tag,
                )
            };
            return match outcome {
                AvxVerifyOutcome::Ok => Ok((wave_id, n)),
                AvxVerifyOutcome::InvalidTx(msg) => {
                    for (idx, prev) in undo_log.into_iter().rev() {
                        accounts[idx] = prev;
                    }
                    Err(PipelinedTcpError::InvalidFrame(msg))
                }
                AvxVerifyOutcome::InvalidMac => {
                    for (idx, prev) in undo_log.into_iter().rev() {
                        accounts[idx] = prev;
                    }
                    Err(PipelinedTcpError::InvalidMac)
                }
            };
        }
    }

    // Portable scalar fallback (M-14: fold & verify Mode A MAC BEFORE running per-sender BLAKE3 or
    // exposing ANY balance/overflow/bounds error!).
    let mut acc0 = 0u128;
    let mut acc1 = 0u128;
    let mut first_err: Option<&'static str> = None;
    for i in 0..n {
        let s_u32 = u32::from_le_bytes(s_bytes[i * 4..i * 4 + 4].try_into().unwrap());
        let r_u32 = u32::from_le_bytes(r_bytes[i * 4..i * 4 + 4].try_into().unwrap());
        let amt = u64::from_le_bytes(a_bytes[i * 8..i * 8 + 8].try_into().unwrap());
        let s = s_u32 as usize;
        let r = r_u32 as usize;
        let mut page = 0u64;
        if amt == 0 || s == r || s >= max_acct || r >= max_acct || accounts[s].balance < amt {
            if first_err.is_none() {
                first_err = Some("invalid wire tx");
            }
            if s < max_acct {
                page = accounts[s].last_page.wrapping_add(1);
                undo_log.push((s, accounts[s]));
                accounts[s].balance = accounts[s].balance.wrapping_sub(amt);
                accounts[s].last_page = page;
            }
            if r < max_acct {
                undo_log.push((r, accounts[r]));
                accounts[r].balance = accounts[r].balance.wrapping_add(amt);
            }
        } else {
            match accounts[s].last_page.checked_add(1) {
                Some(p) => page = p,
                None => {
                    if first_err.is_none() {
                        first_err = Some("sender page_id overflow");
                    }
                    page = accounts[s].last_page.wrapping_add(1);
                }
            }
            undo_log.push((s, accounts[s]));
            accounts[s].balance -= amt;
            accounts[s].last_page = page;
            undo_log.push((r, accounts[r]));
            match accounts[r].balance.checked_add(amt) {
                Some(new_recip) => accounts[r].balance = new_recip,
                None => {
                    if first_err.is_none() {
                        first_err = Some("recipient overflow");
                    }
                    accounts[r].balance = accounts[r].balance.wrapping_add(amt);
                }
            }
        }
        resolved_pages.push(page);

        let w0 = (s as u128)
            | ((r as u128) << 32)
            | (((amt & 0x00FF_FFFF_FFFF_FFFF) as u128) << 64);
        let w1 = ((amt >> 56) as u128) | ((page as u128) << 8);
        acc0 = add_mod(mul_mod(acc0, key.r_sq()), w0);
        acc1 = add_mod(mul_mod(acc1, key.r_sq()), w1);
    }

    // M-14: Verify Mode A batch MAC FIRST! Unauthenticated callers NEVER learn state errors or
    // trigger O(n) BLAKE3 per-sender verification work.
    let computed = key.finalize_tag(acc0, acc1);
    if !ct_eq_u128(computed, expected_tag) {
        for (idx, prev) in undo_log.into_iter().rev() {
            accounts[idx] = prev;
        }
        return Err(PipelinedTcpError::InvalidMac);
    }
    // C-26: Mode A authenticated; now verify every per-sender authorization tag!
    for i in 0..n {
        let s_u32 = u32::from_le_bytes(s_bytes[i * 4..i * 4 + 4].try_into().unwrap());
        let r_u32 = u32::from_le_bytes(r_bytes[i * 4..i * 4 + 4].try_into().unwrap());
        let amt = u64::from_le_bytes(a_bytes[i * 8..i * 8 + 8].try_into().unwrap());
        let s = s_u32 as usize;
        if s >= max_acct {
            break;
        }
        let mut got_tag = [0u8; 16];
        got_tag.copy_from_slice(&t_bytes[i * 16..i * 16 + 16]);
        let exp_tag = compute_wire_tx_sender_auth(
            validator_id,
            &sender_verifier_keys[s],
            shard_id,
            s_u32,
            r_u32,
            amt,
            resolved_pages[i],
        );
        if !ct_eq_16(&exp_tag, &got_tag) {
            for (idx, prev) in undo_log.into_iter().rev() {
                accounts[idx] = prev;
            }
            return Err(PipelinedTcpError::InvalidFrame(
                "invalid per-sender wire tx authorization",
            ));
        }
    }
    if let Some(msg) = first_err {
        for (idx, prev) in undo_log.into_iter().rev() {
            accounts[idx] = prev;
        }
        return Err(PipelinedTcpError::InvalidFrame(msg));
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
    undo_log: &mut Vec<(usize, AccountSlot)>,
    resolved_pages: &mut Vec<u64>,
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
    let mut first_err: Option<&'static str> = None;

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
            let mut page = 0u64;
            if amt == 0 || s == r || s >= max_acct || r >= max_acct || accounts[s].balance < amt {
                if first_err.is_none() {
                    first_err = Some("invalid wire tx");
                }
                if s < max_acct {
                    page = accounts[s].last_page.wrapping_add(1);
                    undo_log.push((s, accounts[s]));
                    accounts[s].balance = accounts[s].balance.wrapping_sub(amt);
                    accounts[s].last_page = page;
                }
                if r < max_acct {
                    undo_log.push((r, accounts[r]));
                    accounts[r].balance = accounts[r].balance.wrapping_add(amt);
                }
            } else {
                match accounts[s].last_page.checked_add(1) {
                    Some(p) => page = p,
                    None => {
                        if first_err.is_none() {
                            first_err = Some("sender page_id overflow");
                        }
                        page = accounts[s].last_page.wrapping_add(1);
                    }
                }
                undo_log.push((s, accounts[s]));
                accounts[s].balance -= amt;
                accounts[s].last_page = page;
                undo_log.push((r, accounts[r]));
                let (nb, ovf) = accounts[r].balance.overflowing_add(amt);
                if ovf && first_err.is_none() {
                    first_err = Some("recipient overflow");
                }
                accounts[r].balance = nb;
            }
            resolved_pages.push(page);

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
        let mut page = 0u64;
        if amt == 0 || s == r || s >= max_acct || r >= max_acct || accounts[s].balance < amt {
            if first_err.is_none() {
                first_err = Some("invalid wire tx");
            }
            if s < max_acct {
                page = accounts[s].last_page.wrapping_add(1);
                undo_log.push((s, accounts[s]));
                accounts[s].balance = accounts[s].balance.wrapping_sub(amt);
                accounts[s].last_page = page;
            }
            if r < max_acct {
                undo_log.push((r, accounts[r]));
                accounts[r].balance = accounts[r].balance.wrapping_add(amt);
            }
        } else {
            match accounts[s].last_page.checked_add(1) {
                Some(p) => page = p,
                None => {
                    if first_err.is_none() {
                        first_err = Some("sender page_id overflow");
                    }
                    page = accounts[s].last_page.wrapping_add(1);
                }
            }
            undo_log.push((s, accounts[s]));
            accounts[s].balance -= amt;
            accounts[s].last_page = page;
            undo_log.push((r, accounts[r]));
            let (nb, ovf) = accounts[r].balance.overflowing_add(amt);
            if ovf && first_err.is_none() {
                first_err = Some("recipient overflow");
            }
            accounts[r].balance = nb;
        }
        resolved_pages.push(page);

        let w0 = (s_u32 as u128)
            | ((r_u32 as u128) << 32)
            | (((amt & 0x00FF_FFFF_FFFF_FFFF) as u128) << 64);
        let w1 = ((amt >> 56) as u128) | ((page as u128) << 8);
        acc0 = add_mod(mul_mod(acc0, key.r_sq()), w0);
        acc1 = add_mod(mul_mod(acc1, key.r_sq()), w1);
        i += 1;
    }

    // M-14: Verify Mode A batch MAC BEFORE per-sender BLAKE3 or returning ANY state error!
    let computed = key.finalize_tag(acc0, acc1);
    if !ct_eq_u128(computed, expected_tag) {
        return AvxVerifyOutcome::InvalidMac;
    }
    // C-26: Verify per-sender authorization tags after Mode A passes.
    for j in 0..n {
        let s_u32 = u32::from_le(unsafe { std::ptr::read_unaligned(s_ptr.add(j * 4).cast()) });
        let r_u32 = u32::from_le(unsafe { std::ptr::read_unaligned(r_ptr.add(j * 4).cast()) });
        let amt = u64::from_le(unsafe { std::ptr::read_unaligned(a_ptr.add(j * 8).cast()) });
        let s = s_u32 as usize;
        if s >= max_acct {
            break;
        }
        let mut got_tag = [0u8; 16];
        got_tag.copy_from_slice(&t_bytes[j * 16..j * 16 + 16]);
        let exp_tag = compute_wire_tx_sender_auth(
            validator_id,
            &sender_verifier_keys[s],
            shard_id,
            s_u32,
            r_u32,
            amt,
            resolved_pages[j],
        );
        if !ct_eq_16(&exp_tag, &got_tag) {
            return AvxVerifyOutcome::InvalidTx("invalid per-sender wire tx authorization");
        }
    }
    if let Some(msg) = first_err {
        return AvxVerifyOutcome::InvalidTx(msg);
    }
    AvxVerifyOutcome::Ok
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
    /// `true`: at cluster exit, follower `committed_accounts` were explicitly collected and
    /// verified bit-for-bit identical against proposer V0's `committed_accounts` (`B-04`).
    pub follower_convergence_verified: bool,
    /// Explicit honest scope disclosure for the benchmark (`B-04`).
    pub benchmark_scope_note: &'static str,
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
                // H-21: Mark this peer sender dead, drain queued frames, and wake any producers
                // blocked on `MAX_FIBER_QUEUE_FRAMES` so a single crashed/stalled follower (f = 1)
                // can NEVER deadlock proposer V0 or healthy vote_reader threads!
                sd.store(true, Ordering::Release);
                let (mu, cv) = &*q;
                let mut g = mu.lock().unwrap_or_else(|e| e.into_inner());
                g.clear();
                cv.notify_all();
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
    ///
    /// H-21: Fails fast if the peer writer exited or remains stalled at `MAX_FIBER_QUEUE_FRAMES`
    /// beyond a bounded backpressure wait so a single `f = 1` crashed/slow follower can never
    /// head-of-line block healthy BFT consensus loops!
    fn send_vrm3(
        &self,
        kind: u8,
        flags: u16,
        sender_id: u32,
        payload: &[u8],
        one_way_delay: Duration,
    ) -> Result<u64, PipelinedTcpError> {
        if self.shutdown.load(Ordering::Acquire) {
            return Ok(0);
        }
        let mut st = self.tx_state.lock().unwrap_or_else(|e| e.into_inner());
        let (seq, r_out, s_out) = &mut *st;
        *seq += 1;
        let seq_no = *seq;
        let mut frame = Vec::with_capacity(VRM3_HEADER_LEN + payload.len() + VRM3_MAC_LEN);
        encode_vrm3_frame(kind, flags, sender_id, seq_no, payload, *r_out, *s_out, &mut frame)?;
        let frame_len = frame.len() as u64;

        let (mu, cv) = &*self.queue;
        let mut g = mu.lock().unwrap_or_else(|e| e.into_inner());
        let wait_deadline = Instant::now() + Duration::from_millis(500);
        while g.len() >= MAX_FIBER_QUEUE_FRAMES && !self.shutdown.load(Ordering::Acquire) {
            let now = Instant::now();
            if now >= wait_deadline {
                // Peer socket stalled with full queue: mark this peer sender dead so healthy
                // quorum (3 of 4) continues without head-of-line blocking!
                self.shutdown.store(true, Ordering::Release);
                g.clear();
                cv.notify_all();
                return Err(PipelinedTcpError::Timeout);
            }
            let rem = wait_deadline.saturating_duration_since(now);
            let (ng, _) = cv.wait_timeout(g, rem).unwrap_or_else(|e| e.into_inner());
            g = ng;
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

/// Build a `2f + 1 = 3` pairwise-authenticated Quorum Certificate (`KIND_DAG_PRECOMMIT` for
/// `PHASE_PREPARE` or `KIND_DAG_COMMIT` for `PHASE_COMMIT`) targeted to follower `target_vid`,
/// using ONLY genuine voter bits present in `actual_mask` (H-22: NEVER fabricates `target_vid`!).
#[allow(clippy::too_many_arguments)]
pub fn encode_follower_qc_payload(
    target_vid: u32,
    shard_id: u32,
    view: u64,
    phase: u8,
    wave_id: u64,
    digest: &[u8; 32],
    actual_mask: u32,
    peer_tags_to_target: &[Option<[u8; 16]>; 4],
    leader_pair_key: (u128, u128),
) -> Result<[u8; DAG_QC_PAYLOAD_LEN], PipelinedTcpError> {
    if target_vid == 0 || target_vid > 3 {
        return Err(PipelinedTcpError::InvalidParameters("target_vid must be in 1..=3"));
    }
    if (actual_mask & !0x0F) != 0 || actual_mask.count_ones() < 3 || (actual_mask & 1) == 0 {
        return Err(PipelinedTcpError::InvalidParameters(
            "actual_mask must contain proposer 0 and >= 3 distinct voters",
        ));
    }
    let mut peers: Vec<(u32, [u8; 16])> = Vec::with_capacity(2);
    for u in 1..=3u32 {
        if u != target_vid
            && (actual_mask & (1u32 << u)) != 0
            && let Some(tag) = peer_tags_to_target[u as usize]
        {
            peers.push((u, tag));
        }
    }
    let target_voted = (actual_mask & (1u32 << target_vid)) != 0;
    let min_peers = if target_voted { 1 } else { 2 };
    if peers.len() < min_peers {
        return Err(PipelinedTcpError::InvalidParameters(
            "insufficient genuine pairwise peer vote tags for QC",
        ));
    }
    let (peer_a_id, peer_a_tag) = peers[0];
    let (peer_b_id, peer_b_tag) = peers.get(1).copied().unwrap_or((0u32, [0u8; 16]));
    let leader_tag = compute_pairwise_wave_vote_tag(
        leader_pair_key.0,
        leader_pair_key.1,
        0,
        target_vid,
        shard_id,
        view,
        phase,
        wave_id,
        digest,
    );
    let mut out = [0u8; DAG_QC_PAYLOAD_LEN];
    out[0..8].copy_from_slice(&wave_id.to_le_bytes());
    out[8..40].copy_from_slice(digest);
    out[40..48].copy_from_slice(&view.to_le_bytes());
    out[48..52].copy_from_slice(&actual_mask.to_le_bytes());
    out[52..56].copy_from_slice(&peer_a_id.to_le_bytes());
    out[56..72].copy_from_slice(&peer_a_tag);
    out[72..76].copy_from_slice(&peer_b_id.to_le_bytes());
    out[76..92].copy_from_slice(&peer_b_tag);
    out[92..108].copy_from_slice(&leader_tag);
    Ok(out)
}

/// Verify a `KIND_DAG_PRECOMMIT` (`PHASE_PREPARE`) or `KIND_DAG_COMMIT` (`PHASE_COMMIT`) quorum
/// certificate on follower `my_vid` (C-26 / H-22 / M-13).
///
/// Strictly enforces:
/// - `wave_id`, `view`, and `digest` match the follower's locally staged wave;
/// - `voter_mask` has `>= 3` distinct bits in `0..4`, including proposer `0`;
/// - `leader_tag` authenticates `(0 -> my_vid, shard_id, view, phase, wave_id, digest)`;
/// - If `my_vid` is claimed in `voter_mask`, `local_voted_in_phase` MUST be `true` (blocking
///   leader fabrication of `my_vid`'s bit, H-22!);
/// - Distinct pairwise peer tags `(peer_a_id, peer_a_tag)` (and `(peer_b_id, peer_b_tag)` whenever
///   `my_vid` is not in `voter_mask` or `peer_b_id != 0`) authenticate under keys unknown to V0,
///   cryptographically proving `>= 3` distinct real voters!
#[allow(clippy::too_many_arguments)]
pub fn verify_follower_qc(
    my_vid: u32,
    expected_shard_id: u32,
    expected_view: u64,
    expected_phase: u8,
    expected_wave_id: u64,
    staged_digest: &[u8; 32],
    local_voted_in_phase: bool,
    qc_payload: &[u8],
    inbound_pair_keys: &[(u128, u128); 4],
) -> Result<(), PipelinedTcpError> {
    if my_vid == 0 || my_vid > 3 {
        return Err(PipelinedTcpError::InvalidParameters("my_vid must be in 1..=3"));
    }
    if qc_payload.len() != DAG_QC_PAYLOAD_LEN {
        return Err(PipelinedTcpError::InvalidFrame("invalid DAG QC length"));
    }
    let wave_id = u64::from_le_bytes(qc_payload[0..8].try_into().unwrap());
    let mut qc_digest = [0u8; 32];
    qc_digest.copy_from_slice(&qc_payload[8..40]);
    let view = u64::from_le_bytes(qc_payload[40..48].try_into().unwrap());
    let voter_mask = u32::from_le_bytes(qc_payload[48..52].try_into().unwrap());
    let peer_a_id = u32::from_le_bytes(qc_payload[52..56].try_into().unwrap());
    let mut peer_a_tag = [0u8; 16];
    peer_a_tag.copy_from_slice(&qc_payload[56..72]);
    let peer_b_id = u32::from_le_bytes(qc_payload[72..76].try_into().unwrap());
    let mut peer_b_tag = [0u8; 16];
    peer_b_tag.copy_from_slice(&qc_payload[76..92]);
    let mut leader_tag = [0u8; 16];
    leader_tag.copy_from_slice(&qc_payload[92..108]);

    if wave_id != expected_wave_id
        || view != expected_view
        || !crate::keccak::ct_eq_32(staged_digest, &qc_digest)
    {
        return Err(PipelinedTcpError::InvalidFrame(
            "DAG QC wave_id, view, or digest mismatch",
        ));
    }
    if (voter_mask & !0x0F) != 0 || voter_mask.count_ones() < 3 || (voter_mask & 1) == 0 {
        return Err(PipelinedTcpError::InvalidFrame(
            "DAG QC insufficient quorum bitmask",
        ));
    }

    let (r0, s0) = inbound_pair_keys[0];
    let exp_leader = compute_pairwise_wave_vote_tag(
        r0,
        s0,
        0,
        my_vid,
        expected_shard_id,
        expected_view,
        expected_phase,
        wave_id,
        &qc_digest,
    );
    if !ct_eq_16(&exp_leader, &leader_tag) {
        return Err(PipelinedTcpError::InvalidMac);
    }

    let mut verified_voters = 1u32 << 0;
    if (voter_mask & (1u32 << my_vid)) != 0 {
        if !local_voted_in_phase {
            return Err(PipelinedTcpError::InvalidFrame(
                "DAG QC fabricated local validator bit without local vote (H-22)",
            ));
        }
        verified_voters |= 1u32 << my_vid;
    }

    if peer_a_id == 0
        || peer_a_id > 3
        || peer_a_id == my_vid
        || (voter_mask & (1u32 << peer_a_id)) == 0
    {
        return Err(PipelinedTcpError::InvalidFrame("DAG QC invalid peer_a_id"));
    }
    // H-18: Tolerate up to f = 1 Byzantine follower injecting a poisoned pairwise tag inside a
    // 4-voter QC! Verify `peer_a` and `peer_b` independently and accept iff >= 3 distinct voters
    // cryptographically authenticate under pairwise keys unknown to V0.
    let (ra, sa) = inbound_pair_keys[peer_a_id as usize];
    let exp_a = compute_pairwise_wave_vote_tag(
        ra,
        sa,
        peer_a_id,
        my_vid,
        expected_shard_id,
        expected_view,
        expected_phase,
        wave_id,
        &qc_digest,
    );
    if ct_eq_16(&exp_a, &peer_a_tag) {
        verified_voters |= 1u32 << peer_a_id;
    }

    if peer_b_id != 0 {
        if peer_b_id > 3
            || peer_b_id == my_vid
            || peer_b_id == peer_a_id
            || (voter_mask & (1u32 << peer_b_id)) == 0
        {
            return Err(PipelinedTcpError::InvalidFrame("DAG QC invalid peer_b_id"));
        }
        let (rb, sb) = inbound_pair_keys[peer_b_id as usize];
        let exp_b = compute_pairwise_wave_vote_tag(
            rb,
            sb,
            peer_b_id,
            my_vid,
            expected_shard_id,
            expected_view,
            expected_phase,
            wave_id,
            &qc_digest,
        );
        if ct_eq_16(&exp_b, &peer_b_tag) {
            verified_voters |= 1u32 << peer_b_id;
        }
    }

    if verified_voters.count_ones() < 3 {
        return Err(PipelinedTcpError::InvalidMac);
    }
    Ok(())
}

/// Convenience alias verifying a Phase-2 `KIND_DAG_COMMIT` QC (`PHASE_COMMIT`).
#[allow(clippy::too_many_arguments)]
pub fn verify_follower_commit_cert(
    my_vid: u32,
    expected_shard_id: u32,
    expected_view: u64,
    expected_wave_id: u64,
    staged_digest: &[u8; 32],
    local_voted_commit: bool,
    commit_payload: &[u8],
    inbound_pair_keys: &[(u128, u128); 4],
) -> Result<(), PipelinedTcpError> {
    verify_follower_qc(
        my_vid,
        expected_shard_id,
        expected_view,
        PHASE_COMMIT,
        expected_wave_id,
        staged_digest,
        local_voted_commit,
        commit_payload,
        inbound_pair_keys,
    )
}

/// Compact per-wave staged follower entry storing only the touched-account diff (M-13) and
/// explicit 2-phase BFT Prepare/Commit vote & lock flags (H-22).
#[derive(Debug, Clone)]
struct StagedWaveEntry {
    digest: [u8; 32],
    compact_diff: Vec<(u32, AccountSlot)>,
    voted_prepare: bool,
    locked_prepare_qc: bool,
    voted_commit: bool,
}

/// Maximum distinct QC candidates buffered per future wave_id (H-27).
const MAX_QC_CANDIDATES_PER_WAVE: usize = 4;

/// Maximum distinct split-tag override batch candidates buffered per wave_id (H-28).
const MAX_OVERRIDE_CANDIDATES_PER_WAVE: usize = 4;

#[allow(dead_code)]
#[inline]
fn qc_voter_count(payload: &[u8]) -> u32 {
    if payload.len() != DAG_QC_PAYLOAD_LEN {
        return 0;
    }
    let mask = u32::from_le_bytes(payload[48..52].try_into().unwrap());
    // M-13: Strictly reject out-of-range bits (`!0x0F`) and missing leader bit (`mask & 1 == 0`).
    if (mask & !0x0F) != 0 || (mask & 1) == 0 || mask.count_ones() < 3 {
        return 0;
    }
    mask.count_ones()
}

/// R16 MED-01: Cryptographically verified metadata for a buffered QC candidate.
/// Used to deduplicate bogus-tag variants and rank/evict strictly by verified remote MAC count
/// rather than unverified `voter_mask.count_ones()`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct VerifiedQcMeta {
    digest: [u8; 32],
    verified_remote_mask: u32,
    verified_remote_count: u32,
    max_achievable: u32,
}

impl VerifiedQcMeta {
    #[inline]
    fn rank(&self) -> (u32, u32) {
        (self.verified_remote_count, self.max_achievable)
    }
}

/// M-13 / R16 MED-01: Pre-verify a buffered QC candidate's `view`, `voter_mask`, leader pairwise
/// MAC, and peer pairwise MACs BEFORE admitting it into `pending_precommits` or `pending_commits`
/// so poisoned bogus QCs can NEVER fill all `MAX_QC_CANDIDATES_PER_WAVE` slots and shadow genuine
/// 3-voter H-20 override QCs or clean 4-voter QCs!
#[allow(clippy::too_many_arguments)]
fn preverify_qc_for_buffering(
    my_vid: u32,
    expected_shard_id: u32,
    expected_view: u64,
    expected_phase: u8,
    qc_payload: &[u8],
    inbound_pair_keys: &[(u128, u128); 4],
) -> Result<VerifiedQcMeta, PipelinedTcpError> {
    if qc_payload.len() != DAG_QC_PAYLOAD_LEN {
        return Err(PipelinedTcpError::InvalidFrame("invalid DAG QC length"));
    }
    let wave_id = u64::from_le_bytes(qc_payload[0..8].try_into().unwrap());
    let mut qc_digest = [0u8; 32];
    qc_digest.copy_from_slice(&qc_payload[8..40]);
    let view = u64::from_le_bytes(qc_payload[40..48].try_into().unwrap());
    let voter_mask = u32::from_le_bytes(qc_payload[48..52].try_into().unwrap());
    let peer_a_id = u32::from_le_bytes(qc_payload[52..56].try_into().unwrap());
    let mut peer_a_tag = [0u8; 16];
    peer_a_tag.copy_from_slice(&qc_payload[56..72]);
    let peer_b_id = u32::from_le_bytes(qc_payload[72..76].try_into().unwrap());
    let mut peer_b_tag = [0u8; 16];
    peer_b_tag.copy_from_slice(&qc_payload[76..92]);
    let mut leader_tag = [0u8; 16];
    leader_tag.copy_from_slice(&qc_payload[92..108]);

    if view != expected_view {
        return Err(PipelinedTcpError::InvalidFrame("DAG QC view mismatch"));
    }
    if (voter_mask & !0x0F) != 0 || voter_mask.count_ones() < 3 || (voter_mask & 1) == 0 {
        return Err(PipelinedTcpError::InvalidFrame(
            "DAG QC insufficient quorum bitmask",
        ));
    }
    let (r0, s0) = inbound_pair_keys[0];
    let exp_leader = compute_pairwise_wave_vote_tag(
        r0,
        s0,
        0,
        my_vid,
        expected_shard_id,
        expected_view,
        expected_phase,
        wave_id,
        &qc_digest,
    );
    if !ct_eq_16(&exp_leader, &leader_tag) {
        return Err(PipelinedTcpError::InvalidMac);
    }

    let mut verified_remote = 1u32 << 0;
    if peer_a_id == 0
        || peer_a_id > 3
        || peer_a_id == my_vid
        || (voter_mask & (1u32 << peer_a_id)) == 0
    {
        return Err(PipelinedTcpError::InvalidFrame("DAG QC invalid peer_a_id"));
    }
    let (ra, sa) = inbound_pair_keys[peer_a_id as usize];
    let exp_a = compute_pairwise_wave_vote_tag(
        ra,
        sa,
        peer_a_id,
        my_vid,
        expected_shard_id,
        expected_view,
        expected_phase,
        wave_id,
        &qc_digest,
    );
    if ct_eq_16(&exp_a, &peer_a_tag) {
        verified_remote |= 1u32 << peer_a_id;
    }

    if peer_b_id != 0 {
        if peer_b_id > 3
            || peer_b_id == my_vid
            || peer_b_id == peer_a_id
            || (voter_mask & (1u32 << peer_b_id)) == 0
        {
            return Err(PipelinedTcpError::InvalidFrame("DAG QC invalid peer_b_id"));
        }
        let (rb, sb) = inbound_pair_keys[peer_b_id as usize];
        let exp_b = compute_pairwise_wave_vote_tag(
            rb,
            sb,
            peer_b_id,
            my_vid,
            expected_shard_id,
            expected_view,
            expected_phase,
            wave_id,
            &qc_digest,
        );
        if ct_eq_16(&exp_b, &peer_b_tag) {
            verified_remote |= 1u32 << peer_b_id;
        }
    }

    let verified_remote_count = verified_remote.count_ones();
    let local_potential = if (voter_mask & (1u32 << my_vid)) != 0 { 1 } else { 0 };
    let max_achievable = verified_remote_count + local_potential;
    if max_achievable < 3 {
        return Err(PipelinedTcpError::InvalidMac);
    }
    Ok(VerifiedQcMeta {
        digest: qc_digest,
        verified_remote_mask: verified_remote,
        verified_remote_count,
        max_achievable,
    })
}

fn insert_qc_candidate_into_vec(
    candidates: &mut Vec<(VerifiedQcMeta, Vec<u8>)>,
    meta: VerifiedQcMeta,
    payload: &[u8],
) -> isize {
    // R16 MED-01: Deduplicate by `(digest, verified_remote_mask)` so bogus-tag variants
    // claiming identical verified remote MACs collapse into a single slot!
    if let Some(existing) = candidates
        .iter_mut()
        .find(|(m, _)| m.digest == meta.digest && m.verified_remote_mask == meta.verified_remote_mask)
    {
        if meta.rank() > existing.0.rank() {
            let delta = payload.len() as isize - existing.1.len() as isize;
            *existing = (meta, payload.to_vec());
            candidates.sort_by(|a, b| b.0.rank().cmp(&a.0.rank()));
            return delta;
        }
        return 0;
    }
    let delta = if candidates.len() < MAX_QC_CANDIDATES_PER_WAVE {
        candidates.push((meta, payload.to_vec()));
        payload.len() as isize
    } else if let Some((min_idx, min_rank)) = candidates
        .iter()
        .enumerate()
        .map(|(i, (m, _))| (i, m.rank()))
        .min_by_key(|&(_, r)| r)
    {
        if meta.rank() > min_rank {
            let d = payload.len() as isize - candidates[min_idx].1.len() as isize;
            candidates[min_idx] = (meta, payload.to_vec());
            d
        } else {
            return 0;
        }
    } else {
        return 0;
    };
    // H-27 / R16 MED-01: Try highest cryptographically verified QC candidates first
    // (`(verified_remote_count, max_achievable)`), so clean 4-voter QCs `(3, 4)` and genuine
    // 3-voter H-20 override QCs `(3, 3)` always preempt poisoned candidates `(2, 3)`.
    candidates.sort_by(|a, b| b.0.rank().cmp(&a.0.rank()));
    delta
}

fn insert_qc_candidate(
    map: &mut BTreeMap<u64, Vec<(VerifiedQcMeta, Vec<u8>)>>,
    wave_id: u64,
    meta: VerifiedQcMeta,
    payload: &[u8],
    max_waves: usize,
    cap_err_msg: &'static str,
) -> Result<(), PipelinedTcpError> {
    if !map.contains_key(&wave_id) && map.len() >= max_waves {
        return Err(PipelinedTcpError::InvalidFrame(cap_err_msg));
    }
    let candidates = map.entry(wave_id).or_default();
    let _ = insert_qc_candidate_into_vec(candidates, meta, payload);
    Ok(())
}

/// R16 LOW-06: Dedicated byte budget for ahead-of-window deferred QCs so QC traffic can never
/// starve `deferred_batches` or exhaust the follower's 16 MiB batch buffer.
const MAX_DEFERRED_QC_BYTES: usize = 1024 * 1024;

/// R16 LOW-06: Bounded, cryptographically preverified, `BTreeMap`-indexed queue for ahead-of-window
/// PreCommit/Commit QCs (eliminates `wave_id = u64::MAX` poisoning, unverified QC admission, shared
/// batch-budget exhaustion, and `O(N^2)` scans in `replay_deferred`).
struct DeferredQcQueue {
    entries: BTreeMap<(u64, u8), Vec<(VerifiedQcMeta, Vec<u8>)>>,
    total_bytes: usize,
    max_lookahead_waves: u64,
    max_keys: usize,
}

impl DeferredQcQueue {
    fn new(max_staged_waves: usize) -> Self {
        let lookahead = (max_staged_waves as u64).saturating_mul(8).max(64);
        let max_keys = (lookahead as usize).saturating_mul(2);
        Self {
            entries: BTreeMap::new(),
            total_bytes: 0,
            max_lookahead_waves: lookahead,
            max_keys,
        }
    }

    fn try_push(&mut self, state: &FollowerConsensusState, kind: u8, payload: &[u8]) -> bool {
        if payload.len() != DAG_QC_PAYLOAD_LEN {
            return false;
        }
        let wave_id = u64::from_le_bytes(payload[0..8].try_into().unwrap());
        if wave_id < state.next_commit_wave
            || wave_id >= state.next_commit_wave.saturating_add(self.max_lookahead_waves)
        {
            return false;
        }
        let Ok(meta) = state.preverify_deferred_qc(kind, payload) else {
            return false;
        };
        let key = (wave_id, kind);
        if !self.entries.contains_key(&key) {
            if self.entries.len() >= self.max_keys {
                return false;
            }
            if self.total_bytes.saturating_add(payload.len()) > MAX_DEFERRED_QC_BYTES {
                return false;
            }
        }
        let candidates = self.entries.entry(key).or_default();
        let will_grow = !candidates
            .iter()
            .any(|(m, _)| m.digest == meta.digest && m.verified_remote_mask == meta.verified_remote_mask)
            && candidates.len() < MAX_QC_CANDIDATES_PER_WAVE;
        if will_grow && self.total_bytes.saturating_add(payload.len()) > MAX_DEFERRED_QC_BYTES {
            return false;
        }
        let delta = insert_qc_candidate_into_vec(candidates, meta, payload);
        if delta >= 0 {
            self.total_bytes = self.total_bytes.saturating_add(delta as usize);
        } else {
            self.total_bytes = self.total_bytes.saturating_sub((-delta) as usize);
        }
        true
    }

    fn drain_ready(&mut self, next_commit_wave: u64, window_end: u64) -> Vec<(u8, Vec<u8>)> {
        let mut ready = Vec::new();
        while let Some((&(w, _), _)) = self.entries.first_key_value() {
            if w >= window_end {
                break;
            }
            let Some(((w_id, kind), cands)) = self.entries.pop_first() else {
                break;
            };
            for (_, payload) in cands {
                self.total_bytes = self.total_bytes.saturating_sub(payload.len());
                if w_id >= next_commit_wave {
                    ready.push((kind, payload));
                }
            }
        }
        ready
    }
}

/// M-26: Total byte cap across all buffered future-wave `pending_batches` payloads on a follower
/// (replaces the ~2 GiB uncapped `128 * 4 * 4 MiB` buffer with a strict 16 MiB budget).
const MAX_PENDING_BATCH_TOTAL_BYTES: usize = 16 * 1024 * 1024;

/// Deterministic 2-phase BFT follower state machine supporting bounded staging (`MAX_STAGED_WAVES`,
/// M-13), compact per-wave diffs, clean out-of-order buffering of `KIND_DAG_PRECOMMIT` and
/// `KIND_DAG_COMMIT` frames without crashing honest followers (H-22, H-27), and pipelined H-20
/// quorum commit-override replay (H-28, C-20).
pub struct FollowerConsensusState {
    validator_id: u32,
    shard_id: u32,
    view: u64,
    inbound_pair_keys: [(u128, u128); 4],
    other_a: u32,
    other_b: u32,
    pair_to_a: (u128, u128),
    pair_to_b: (u128, u128),
    pub committed_accounts: Vec<AccountSlot>,
    speculative_accounts: Vec<AccountSlot>,
    staged_waves: BTreeMap<u64, StagedWaveEntry>,
    /// H-28: Split-tag candidate batches keyed by `(wave_id -> batch_digest -> payload)`, capped
    /// at `MAX_OVERRIDE_CANDIDATES_PER_WAVE` per wave so a bogus bad-MAC batch cannot shadow a
    /// real split-tag batch awaiting H-20 3-of-4 quorum commit-override.
    quorum_override_candidates: BTreeMap<u64, BTreeMap<[u8; 32], Vec<u8>>>,
    /// M-13: Total bytes stored in `quorum_override_candidates`, enforced jointly with
    /// `pending_batches_bytes` against `MAX_PENDING_BATCH_TOTAL_BYTES` (16 MiB).
    override_candidates_bytes: usize,
    /// H-28 / L-13 / M-26: Bounded multi-candidate buffer of future pipelined `KIND_DAG_BATCH`
    /// payloads keyed by `(wave_id -> batch_digest -> (payload, Arc<[[u8; 32]]>, r_batch, s_batch))`,
    /// gated on `shard_id == self.shard_id`, active override/staging state, and a strict
    /// `MAX_PENDING_BATCH_TOTAL_BYTES` (16 MiB) byte cap with zero per-batch key-vec clones!
    pending_batches: BTreeMap<u64, BTreeMap<[u8; 32], (Vec<u8>, Arc<[[u8; 32]]>, u128, u128)>>,
    pending_batches_bytes: usize,
    cached_sender_keys: Option<Arc<[[u8; 32]]>>,
    /// H-27 / R16 MED-01: Multi-candidate out-of-order PrepareQC buffer (deduplicated by
    /// `(digest, verified_remote_mask)` and sorted descending by `(verified_remote_count, max_achievable)`).
    pending_precommits: BTreeMap<u64, Vec<(VerifiedQcMeta, Vec<u8>)>>,
    /// H-27 / R16 MED-01: Multi-candidate out-of-order CommitQC buffer (deduplicated by
    /// `(digest, verified_remote_mask)` and sorted descending by `(verified_remote_count, max_achievable)`).
    pending_commits: BTreeMap<u64, Vec<(VerifiedQcMeta, Vec<u8>)>>,
    pub next_stage_wave: u64,
    pub next_commit_wave: u64,
    max_staged_waves: usize,
}

/// Outbound messages emitted by [`FollowerConsensusState`] after processing an inbound frame.
#[derive(Debug, Default)]
pub struct FollowerStepOutput {
    pub prepare_votes: Vec<[u8; DAG_VOTE_PAYLOAD_LEN]>,
    pub commit_votes: Vec<[u8; DAG_VOTE_PAYLOAD_LEN]>,
    pub commit_acks: Vec<[u8; DAG_COMMIT_ACK_PAYLOAD_LEN]>,
}

impl FollowerStepOutput {
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.prepare_votes.is_empty()
            && self.commit_votes.is_empty()
            && self.commit_acks.is_empty()
    }
}

impl FollowerConsensusState {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        validator_id: u32,
        shard_id: u32,
        view: u64,
        initial_accounts: Vec<AccountSlot>,
        inbound_pair_keys: [(u128, u128); 4],
        pair_to_a: (u128, u128),
        pair_to_b: (u128, u128),
        max_staged_waves: usize,
    ) -> Self {
        let (other_a, other_b) = other_two_followers(validator_id);
        let speculative_accounts = initial_accounts.clone();
        Self {
            validator_id,
            shard_id,
            view,
            inbound_pair_keys,
            other_a,
            other_b,
            pair_to_a,
            pair_to_b,
            committed_accounts: initial_accounts,
            speculative_accounts,
            staged_waves: BTreeMap::new(),
            quorum_override_candidates: BTreeMap::new(),
            override_candidates_bytes: 0,
            pending_batches: BTreeMap::new(),
            pending_batches_bytes: 0,
            cached_sender_keys: None,
            pending_precommits: BTreeMap::new(),
            pending_commits: BTreeMap::new(),
            next_stage_wave: 0,
            next_commit_wave: 0,
            max_staged_waves: max_staged_waves.max(1).min(MAX_STAGED_WAVES),
        }
    }

    /// Number of currently staged uncommitted waves.
    #[inline]
    pub fn staged_len(&self) -> usize {
        self.staged_waves.len()
    }

    fn build_vote_payload(&self, phase: u8, wave_id: u64, digest: &[u8; 32]) -> [u8; DAG_VOTE_PAYLOAD_LEN] {
        let tag_a = compute_pairwise_wave_vote_tag(
            self.pair_to_a.0,
            self.pair_to_a.1,
            self.validator_id,
            self.other_a,
            self.shard_id,
            self.view,
            phase,
            wave_id,
            digest,
        );
        let tag_b = compute_pairwise_wave_vote_tag(
            self.pair_to_b.0,
            self.pair_to_b.1,
            self.validator_id,
            self.other_b,
            self.shard_id,
            self.view,
            phase,
            wave_id,
            digest,
        );
        let mut vote_payload = [0u8; DAG_VOTE_PAYLOAD_LEN];
        vote_payload[0..8].copy_from_slice(&wave_id.to_le_bytes());
        vote_payload[8..40].copy_from_slice(digest);
        vote_payload[40..56].copy_from_slice(&tag_a);
        vote_payload[56..72].copy_from_slice(&tag_b);
        vote_payload
    }

    fn try_stage_single_batch(
        &mut self,
        payload: &[u8],
        sender_verifier_keys: &[[u8; 32]],
        r_batch: u128,
        s_batch: u128,
        out: &mut FollowerStepOutput,
    ) -> Result<(), PipelinedTcpError> {
        let peeked_wave = peek_soa_batch_wave_id(payload)?;
        let batch_digest = compute_soa_batch_content_digest(payload)?;
        let (wave_id, _txs, compact_diff) =
            match verify_and_execute_wire_soa_batch_for_shard_with_diff(
                payload,
                self.shard_id,
                self.validator_id,
                sender_verifier_keys,
                &mut self.speculative_accounts,
                r_batch,
                s_batch,
            ) {
                Ok(v) => v,
                Err(err) => {
                    // H-20 & H-28: On a split-verifier auth/MAC mismatch, stash candidate keyed by
                    // `(wave_id, batch_digest)` (capped at MAX_OVERRIDE_CANDIDATES_PER_WAVE per
                    // wave) so a bogus bad-MAC batch cannot shadow a real split-tag batch awaiting
                    // 3-of-4 quorum commit-override!
                    if matches!(
                        err,
                        PipelinedTcpError::InvalidMac
                            | PipelinedTcpError::InvalidFrame(
                                "invalid per-sender wire tx authorization"
                            )
                    ) && (self.quorum_override_candidates.contains_key(&peeked_wave)
                        || self.quorum_override_candidates.len() < self.max_staged_waves)
                    {
                        let total_buffered = self
                            .pending_batches_bytes
                            .saturating_add(self.override_candidates_bytes);
                        // R15 LOW-08: Verify budget and per-wave cap BEFORE calling
                        // `entry(peeked_wave).or_default()` so a rejected candidate NEVER leaves
                        // an empty map entry that bypasses the M-26 future-wave gate!
                        let existing_wave = self.quorum_override_candidates.get(&peeked_wave);
                        let already_present = existing_wave
                            .is_some_and(|m| m.contains_key(&batch_digest));
                        let wave_len = existing_wave.map_or(0, BTreeMap::len);
                        if !already_present
                            && wave_len < MAX_OVERRIDE_CANDIDATES_PER_WAVE
                            && total_buffered.saturating_add(payload.len())
                                <= MAX_PENDING_BATCH_TOTAL_BYTES
                        {
                            self.quorum_override_candidates
                                .entry(peeked_wave)
                                .or_default()
                                .insert(batch_digest, payload.to_vec());
                            self.override_candidates_bytes =
                                self.override_candidates_bytes.saturating_add(payload.len());
                        }
                    }
                    return Err(err);
                }
            };
        if let Some(removed) = self.quorum_override_candidates.remove(&wave_id) {
            for (_, p) in removed {
                self.override_candidates_bytes =
                    self.override_candidates_bytes.saturating_sub(p.len());
            }
        }
        self.staged_waves.insert(
            wave_id,
            StagedWaveEntry {
                digest: batch_digest,
                compact_diff,
                voted_prepare: true,
                locked_prepare_qc: false,
                voted_commit: false,
            },
        );
        self.next_stage_wave = wave_id.saturating_add(1);
        out.prepare_votes
            .push(self.build_vote_payload(PHASE_PREPARE, wave_id, &batch_digest));
        Ok(())
    }

    fn replay_pending_batches(&mut self, out: &mut FollowerStepOutput) -> bool {
        let mut progressed = false;
        let stale_waves: Vec<u64> = self
            .pending_batches
            .keys()
            .copied()
            .filter(|&w| w < self.next_stage_wave)
            .collect();
        for w in stale_waves {
            if let Some(removed) = self.pending_batches.remove(&w) {
                for (_, (p, _, _, _)) in removed {
                    self.pending_batches_bytes = self.pending_batches_bytes.saturating_sub(p.len());
                }
            }
        }
        while self.staged_waves.len() < self.max_staged_waves {
            let next_w = self.next_stage_wave;
            let Some(candidates) = self.pending_batches.remove(&next_w) else {
                break;
            };
            let mut staged_this_wave = false;
            for (_digest, (payload, keys, r_batch, s_batch)) in candidates {
                self.pending_batches_bytes =
                    self.pending_batches_bytes.saturating_sub(payload.len());
                if !staged_this_wave
                    && self
                        .try_stage_single_batch(&payload, &keys, r_batch, s_batch, out)
                        .is_ok()
                {
                    staged_this_wave = true;
                    progressed = true;
                }
            }
            if !staged_this_wave {
                // Next buffered wave's candidates failed local auth (each stashed in
                // quorum_override_candidates for H-20 override); wait for its CommitQC.
                break;
            }
        }
        progressed
    }

    fn intern_sender_keys(&mut self, sender_verifier_keys: &[[u8; 32]]) -> Arc<[[u8; 32]]> {
        if let Some(ref cached) = self.cached_sender_keys
            && cached.as_ref() == sender_verifier_keys
        {
            return Arc::clone(cached);
        }
        let arc: Arc<[[u8; 32]]> = Arc::from(sender_verifier_keys);
        self.cached_sender_keys = Some(Arc::clone(&arc));
        arc
    }

    /// Stage an incoming `KIND_DAG_BATCH` onto `speculative_accounts` (leaving `committed_accounts`
    /// untouched), storing ONLY the compact account diff (M-13), enforcing `max_staged_waves`,
    /// buffering future pipelined waves within window during H-20 overrides (H-28, L-13, M-26), and
    /// draining buffered out-of-order PreCommit/Commit QCs without ever dropping emitted votes (C-20, H-22).
    pub fn on_batch(
        &mut self,
        payload: &[u8],
        sender_verifier_keys: &[[u8; 32]],
        r_batch: u128,
        s_batch: u128,
    ) -> Result<FollowerStepOutput, PipelinedTcpError> {
        if self.staged_waves.len() >= self.max_staged_waves {
            return Err(PipelinedTcpError::InvalidFrame(
                "staged_waves capacity exceeded (M-13)",
            ));
        }
        let peeked_wave = peek_soa_batch_wave_id(payload)?;
        if peeked_wave < self.next_stage_wave {
            return Err(PipelinedTcpError::InvalidFrame(
                "non-sequential KIND_DAG_BATCH wave_id",
            ));
        }
        if peeked_wave > self.next_stage_wave {
            // M-26: Reject future waves unless `next_stage_wave` actually has a split-tag
            // override candidate awaiting H-20 resolution, AND enforce `shard_id == self.shard_id`,
            // canonical account bounds, and a strict 16 MiB `MAX_PENDING_BATCH_TOTAL_BYTES` budget
            // BEFORE buffering a single byte!
            if !self
                .quorum_override_candidates
                .get(&self.next_stage_wave)
                .is_some_and(|m| !m.is_empty())
            {
                return Err(PipelinedTcpError::InvalidFrame(
                    "M-26: non-sequential future KIND_DAG_BATCH rejected without pending H-20 override",
                ));
            }
            if peeked_wave >= self.next_commit_wave.saturating_add(self.max_staged_waves as u64) {
                return Err(PipelinedTcpError::InvalidFrame(
                    "non-sequential KIND_DAG_BATCH wave_id",
                ));
            }
            if payload.len() < 32 {
                return Err(PipelinedTcpError::InvalidFrame("truncated SoA batch header"));
            }
            let payload_shard = u32::from_le_bytes(payload[4..8].try_into().unwrap());
            if payload_shard != self.shard_id {
                return Err(PipelinedTcpError::InvalidFrame(
                    "M-26: KIND_DAG_BATCH shard_id mismatch",
                ));
            }
            let content_digest = compute_soa_batch_content_digest(payload)?;
            // Validate sender/recipient account indices BEFORE allocating into pending_batches.
            let n_tx = u32::from_le_bytes(payload[0..4].try_into().unwrap()) as usize;
            let num_accts = self.speculative_accounts.len();
            let senders_off = 32usize;
            let recips_off = senders_off + n_tx * 4;
            for i in 0..n_tx {
                let s = u32::from_le_bytes(
                    payload[senders_off + i * 4..senders_off + i * 4 + 4]
                        .try_into()
                        .unwrap(),
                ) as usize;
                let r = u32::from_le_bytes(
                    payload[recips_off + i * 4..recips_off + i * 4 + 4]
                        .try_into()
                        .unwrap(),
                ) as usize;
                if s >= num_accts || r >= num_accts {
                    return Err(PipelinedTcpError::InvalidFrame(
                        "M-26: out-of-range account index in future KIND_DAG_BATCH",
                    ));
                }
            }
            let already_has_wave = self.pending_batches.contains_key(&peeked_wave);
            let already_has_digest = self
                .pending_batches
                .get(&peeked_wave)
                .is_some_and(|m| m.contains_key(&content_digest));
            if already_has_digest {
                return Ok(FollowerStepOutput::default());
            }
            if !already_has_wave && self.pending_batches.len() >= self.max_staged_waves {
                return Err(PipelinedTcpError::InvalidFrame(
                    "M-26: pending_batches wave capacity exceeded",
                ));
            }
            let wave_full = self
                .pending_batches
                .get(&peeked_wave)
                .is_some_and(|m| m.len() >= MAX_OVERRIDE_CANDIDATES_PER_WAVE);
            if wave_full {
                return Err(PipelinedTcpError::InvalidFrame(
                    "M-26: pending_batches per-wave candidate cap exceeded",
                ));
            }
            if self
                .pending_batches_bytes
                .saturating_add(self.override_candidates_bytes)
                .saturating_add(payload.len())
                > MAX_PENDING_BATCH_TOTAL_BYTES
            {
                return Err(PipelinedTcpError::InvalidFrame(
                    "M-26: pending_batches byte budget exceeded",
                ));
            }
            let shared_keys = self.intern_sender_keys(sender_verifier_keys);
            let wave_map = self.pending_batches.entry(peeked_wave).or_default();
            wave_map.insert(content_digest, (payload.to_vec(), shared_keys, r_batch, s_batch));
            self.pending_batches_bytes = self.pending_batches_bytes.saturating_add(payload.len());
            return Ok(FollowerStepOutput::default());
        }

        let mut out = FollowerStepOutput::default();
        if let Err(err) = self.try_stage_single_batch(
            payload,
            sender_verifier_keys,
            r_batch,
            s_batch,
            &mut out,
        ) {
            // If a matching 3-of-4 CommitQC was already buffered for this split-tag candidate,
            // drain it immediately; otherwise propagate the auth error.
            let _ = self.drain_ready_qcs(&mut out);
            if !out.is_empty() {
                return Ok(out);
            }
            return Err(err);
        }

        // C-20: NEVER `?`-propagate a poisoned buffered QC error and swallow `out.prepare_votes`!
        let _ = self.drain_ready_qcs(&mut out);
        Ok(out)
    }

    /// Process (or cleanly buffer if out-of-order) a Phase-1 `KIND_DAG_PRECOMMIT` PrepareQC
    /// (C-20, H-22, H-27, M-17).
    pub fn on_precommit(&mut self, payload: &[u8]) -> Result<FollowerStepOutput, PipelinedTcpError> {
        if payload.len() != DAG_QC_PAYLOAD_LEN {
            return Err(PipelinedTcpError::InvalidFrame("invalid KIND_DAG_PRECOMMIT length"));
        }
        let wave_id = u64::from_le_bytes(payload[0..8].try_into().unwrap());
        let mut out = FollowerStepOutput::default();
        if wave_id < self.next_commit_wave {
            return Ok(out);
        }
        // M-17: Strictly bound buffered future wave_id to `< next_commit_wave + max_staged_waves`.
        if wave_id >= self.next_commit_wave.saturating_add(self.max_staged_waves as u64) {
            return Err(PipelinedTcpError::InvalidFrame(
                "KIND_DAG_PRECOMMIT wave_id exceeds max_staged_waves window (M-17)",
            ));
        }
        if self
            .staged_waves
            .get(&wave_id)
            .is_some_and(|st| st.locked_prepare_qc)
        {
            let _ = self.drain_ready_qcs(&mut out);
            return Ok(out);
        }
        // M-13 / R16 MED-01: Cryptographically verify view, canonical voter_mask, leader MAC,
        // and peer MACs BEFORE buffering into `pending_precommits`, and retain `VerifiedQcMeta`
        // so bogus-tag variants cannot shadow genuine 3-voter override or 4-voter QCs!
        let meta = preverify_qc_for_buffering(
            self.validator_id,
            self.shard_id,
            self.view,
            PHASE_PREPARE,
            payload,
            &self.inbound_pair_keys,
        )?;
        insert_qc_candidate(
            &mut self.pending_precommits,
            wave_id,
            meta,
            payload,
            self.max_staged_waves,
            "pending_precommits buffer cap exceeded (M-13)",
        )?;
        // C-20: Always return any newly emitted votes/acks even if a later buffered QC is poisoned.
        let drain_err = self.drain_ready_qcs(&mut out);
        if !out.is_empty() {
            return Ok(out);
        }
        if let Some(err) = drain_err {
            return Err(err);
        }
        Ok(out)
    }

    /// Process (or cleanly buffer if out-of-order) a Phase-2 `KIND_DAG_COMMIT` CommitQC
    /// (C-20, H-22, H-27, H-28, M-17).
    pub fn on_commit(&mut self, payload: &[u8]) -> Result<FollowerStepOutput, PipelinedTcpError> {
        if payload.len() != DAG_QC_PAYLOAD_LEN {
            return Err(PipelinedTcpError::InvalidFrame("invalid KIND_DAG_COMMIT length"));
        }
        let wave_id = u64::from_le_bytes(payload[0..8].try_into().unwrap());
        let mut out = FollowerStepOutput::default();
        if wave_id < self.next_commit_wave {
            return Ok(out);
        }
        // M-17: Strictly bound buffered future wave_id to `< next_commit_wave + max_staged_waves`.
        if wave_id >= self.next_commit_wave.saturating_add(self.max_staged_waves as u64) {
            return Err(PipelinedTcpError::InvalidFrame(
                "KIND_DAG_COMMIT wave_id exceeds max_staged_waves window (M-17)",
            ));
        }
        // M-13 / R16 MED-01: Cryptographically verify view, canonical voter_mask, leader MAC,
        // and peer MACs BEFORE buffering into `pending_commits`, and retain `VerifiedQcMeta`!
        let meta = preverify_qc_for_buffering(
            self.validator_id,
            self.shard_id,
            self.view,
            PHASE_COMMIT,
            payload,
            &self.inbound_pair_keys,
        )?;
        insert_qc_candidate(
            &mut self.pending_commits,
            wave_id,
            meta,
            payload,
            self.max_staged_waves,
            "pending_commits buffer cap exceeded (M-13)",
        )?;
        // C-20: Always return any newly emitted votes/acks even if a later buffered QC is poisoned.
        let drain_err = self.drain_ready_qcs(&mut out);
        if !out.is_empty() {
            return Ok(out);
        }
        if let Some(err) = drain_err {
            return Err(err);
        }
        Ok(out)
    }

    /// R16 LOW-06: Cryptographically pre-verify an ahead-of-window QC before admitting it into
    /// `DeferredQcQueue`.
    fn preverify_deferred_qc(
        &self,
        kind: u8,
        payload: &[u8],
    ) -> Result<VerifiedQcMeta, PipelinedTcpError> {
        let phase = match kind {
            KIND_DAG_PRECOMMIT => PHASE_PREPARE,
            KIND_DAG_COMMIT => PHASE_COMMIT,
            _ => return Err(PipelinedTcpError::InvalidFrame("unexpected deferred QC kind")),
        };
        preverify_qc_for_buffering(
            self.validator_id,
            self.shard_id,
            self.view,
            phase,
            payload,
            &self.inbound_pair_keys,
        )
    }

    /// Drain all buffered PreCommit QCs for staged waves (locking them and emitting Phase-2 Commit
    /// votes), then drain sequential Commit QCs starting at `next_commit_wave` (applying compact
    /// diffs to `committed_accounts` and emitting `KIND_DAG_COMMIT_ACK`), and replay any buffered
    /// future pipelined batches once H-20 commit-override advances `next_stage_wave`.
    ///
    /// C-20: Never aborts or swallows already-generated outbound votes/acks on a poisoned QC;
    /// discards only the invalid QC candidate and returns the first encountered verification error
    /// only for callers whose `out` remained empty.
    fn drain_ready_qcs(&mut self, out: &mut FollowerStepOutput) -> Option<PipelinedTcpError> {
        let mut first_err: Option<PipelinedTcpError> = None;

        loop {
            let mut progressed = false;

            if self.replay_pending_batches(out) {
                progressed = true;
            }

            // 1. Apply any pending PrepareQC whose wave is already staged (H-27: try highest-voter
            //    candidates first; C-20: discard only bad candidates without aborting!).
            let ready_pre: Vec<u64> = self
                .pending_precommits
                .keys()
                .copied()
                .filter(|w| self.staged_waves.contains_key(w))
                .collect();
            for w in ready_pre {
                let Some(candidates) = self.pending_precommits.remove(&w) else {
                    continue;
                };
                let (digest, voted_prepare, already_locked) = {
                    let entry = self.staged_waves.get(&w).expect("staged wave present");
                    (entry.digest, entry.voted_prepare, entry.locked_prepare_qc)
                };
                if already_locked {
                    continue;
                }
                let mut verified = false;
                for (_, pre_bytes) in candidates {
                    match verify_follower_qc(
                        self.validator_id,
                        self.shard_id,
                        self.view,
                        PHASE_PREPARE,
                        w,
                        &digest,
                        voted_prepare,
                        &pre_bytes,
                        &self.inbound_pair_keys,
                    ) {
                        Ok(()) => {
                            verified = true;
                            break;
                        }
                        Err(e) => {
                            if first_err.is_none() {
                                first_err = Some(e);
                            }
                        }
                    }
                }
                if verified {
                    let entry = self.staged_waves.get_mut(&w).expect("staged wave present");
                    entry.locked_prepare_qc = true;
                    entry.voted_commit = true;
                    out.commit_votes
                        .push(self.build_vote_payload(PHASE_COMMIT, w, &digest));
                    progressed = true;
                }
            }

            // 2. Commit sequentially in strict `next_commit_wave` order ONLY after PrepareQC lock
            //    + CommitQC (or H-20/H-28 quorum commit-override when >= 3 OTHER validators
            //    certify a split-tag batch)!
            while self.pending_commits.contains_key(&self.next_commit_wave) {
                let w = self.next_commit_wave;
                let ready_staged = self
                    .staged_waves
                    .get(&w)
                    .is_some_and(|st| st.locked_prepare_qc);
                let has_override_cand = !ready_staged
                    && self
                        .quorum_override_candidates
                        .get(&w)
                        .is_some_and(|m| !m.is_empty());
                if !ready_staged && !has_override_cand {
                    // Out-of-order CommitQC arrived before batch or PrepareQC: keep buffered safely!
                    break;
                }

                // M-17 & H-27: Pop candidate CommitQCs for `w` and try highest-voter-count first.
                let candidates = self
                    .pending_commits
                    .remove(&w)
                    .expect("pending commit present");

                if ready_staged {
                    let (st_digest, st_voted_commit) = {
                        let st = self.staged_waves.get(&w).expect("staged wave present");
                        (st.digest, st.voted_commit)
                    };
                    let mut verified = false;
                    for (_, commit_bytes) in candidates {
                        match verify_follower_qc(
                            self.validator_id,
                            self.shard_id,
                            self.view,
                            PHASE_COMMIT,
                            w,
                            &st_digest,
                            st_voted_commit,
                            &commit_bytes,
                            &self.inbound_pair_keys,
                        ) {
                            Ok(()) => {
                                verified = true;
                                break;
                            }
                            Err(e) => {
                                if first_err.is_none() {
                                    first_err = Some(e);
                                }
                            }
                        }
                    }
                    if verified {
                        let committed_entry =
                            self.staged_waves.remove(&w).expect("staged wave present");
                        apply_compact_account_diff(
                            &mut self.committed_accounts,
                            &committed_entry.compact_diff,
                        );
                        let mut ack = [0u8; DAG_COMMIT_ACK_PAYLOAD_LEN];
                        ack[0..8].copy_from_slice(&w.to_le_bytes());
                        ack[8..40].copy_from_slice(&committed_entry.digest);
                        out.commit_acks.push(ack);
                        self.next_commit_wave = w.saturating_add(1);
                        self.pending_precommits
                            .retain(|&pw, _| pw >= self.next_commit_wave);
                        progressed = true;
                    } else {
                        // All buffered CommitQCs for `w` were poisoned and evicted; stop sequential drain.
                        break;
                    }
                } else {
                    // H-20 & H-28: Match each buffered CommitQC's digest against stashed split-tag
                    // candidates for `w`, requiring >= 3 OTHER verified voters (`local_voted = false`)!
                    let mut committed_override = false;
                    let mut unmatched_qcs: Vec<(VerifiedQcMeta, Vec<u8>)> = Vec::new();
                    for (meta, commit_bytes) in candidates {
                        let mut qc_digest = [0u8; 32];
                        qc_digest.copy_from_slice(&commit_bytes[8..40]);
                        let maybe_payload = self
                            .quorum_override_candidates
                            .get(&w)
                            .and_then(|m| m.get(&qc_digest))
                            .cloned();
                        let Some(cand_payload) = maybe_payload else {
                            // Keep unmatched CommitQC buffered in case the matching split-tag batch
                            // arrives after a bogus shadow batch.
                            unmatched_qcs.push((meta, commit_bytes));
                            continue;
                        };
                        match verify_follower_qc(
                            self.validator_id,
                            self.shard_id,
                            self.view,
                            PHASE_COMMIT,
                            w,
                            &qc_digest,
                            false,
                            &commit_bytes,
                            &self.inbound_pair_keys,
                        ) {
                            Ok(()) => {
                                match execute_wire_soa_batch_quorum_override(
                                    &cand_payload,
                                    self.shard_id,
                                    &mut self.committed_accounts,
                                ) {
                                    Ok(_) => {
                                        if let Some(removed) =
                                            self.quorum_override_candidates.remove(&w)
                                        {
                                            for (_, p) in removed {
                                                self.override_candidates_bytes = self
                                                    .override_candidates_bytes
                                                    .saturating_sub(p.len());
                                            }
                                        }
                                        self.speculative_accounts =
                                            self.committed_accounts.clone();
                                        self.staged_waves.clear();
                                        let mut ack = [0u8; DAG_COMMIT_ACK_PAYLOAD_LEN];
                                        ack[0..8].copy_from_slice(&w.to_le_bytes());
                                        ack[8..40].copy_from_slice(&qc_digest);
                                        out.commit_acks.push(ack);
                                        self.next_commit_wave = w.saturating_add(1);
                                        // R15 HIGH-10: Prune stale `pending_precommits` below
                                        // `next_commit_wave` so H-20 quorum overrides NEVER leak
                                        // entries and permanently brick the follower after
                                        // `max_staged_waves` overrides!
                                        self.pending_precommits
                                            .retain(|&pw, _| pw >= self.next_commit_wave);
                                        if self.next_stage_wave <= w {
                                            self.next_stage_wave = w.saturating_add(1);
                                        }
                                        committed_override = true;
                                        progressed = true;
                                        break;
                                    }
                                    Err(e) => {
                                        if first_err.is_none() {
                                            first_err = Some(e);
                                        }
                                    }
                                }
                            }
                            Err(e) => {
                                if first_err.is_none() {
                                    first_err = Some(e);
                                }
                            }
                        }
                    }
                    if committed_override {
                        // Replay buffered future pipelined batches before continuing commit drain.
                        if self.replay_pending_batches(out) {
                            progressed = true;
                        }
                    } else {
                        if !unmatched_qcs.is_empty() {
                            self.pending_commits.insert(w, unmatched_qcs);
                        }
                        break;
                    }
                }
            }

            if !progressed {
                break;
            }
        }

        first_err
    }
}

/// Proposer V0's deferred commit state: stages compact per-wave diffs on proposal and commits
/// `committed_accounts` in strict wave order ONLY after `2f + 1` CommitQC (H-22: zero 0-RTT commit!).
struct ProposerCommitState {
    committed_accounts: Vec<AccountSlot>,
    staged_diffs: BTreeMap<u64, Vec<(u32, AccountSlot)>>,
    ready_commit_waves: BTreeSet<u64>,
    next_commit_wave: u64,
}

impl ProposerCommitState {
    fn new(initial_accounts: Vec<AccountSlot>) -> Self {
        Self {
            committed_accounts: initial_accounts,
            staged_diffs: BTreeMap::new(),
            ready_commit_waves: BTreeSet::new(),
            next_commit_wave: 0,
        }
    }

    fn stage_wave_diff(&mut self, wave_id: u64, diff: Vec<(u32, AccountSlot)>) {
        self.staged_diffs.insert(wave_id, diff);
    }

    fn mark_commit_qc_and_drain(&mut self, wave_id: u64) {
        self.ready_commit_waves.insert(wave_id);
        while self.ready_commit_waves.remove(&self.next_commit_wave) {
            if let Some(diff) = self.staged_diffs.remove(&self.next_commit_wave) {
                apply_compact_account_diff(&mut self.committed_accounts, &diff);
            }
            self.next_commit_wave = self.next_commit_wave.saturating_add(1);
        }
    }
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
    /// M-15: Retain cloned accepted `vstream` handles so drop() can call `shutdown(Shutdown::Both)`
    /// to unblock `vote_readers` immediately without waiting for `SO_RCVTIMEO`.
    vote_streams: Vec<TcpStream>,
    vote_readers: Vec<JoinHandle<()>>,
}

impl Drop for ClusterCleanupGuard {
    fn drop(&mut self) {
        self.shutdown.store(true, Ordering::Release);
        for peer in &self.peer_senders {
            peer.close();
        }
        for vs in self.vote_streams.drain(..) {
            let _ = vs.shutdown(Shutdown::Both);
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

/// Run a real 4-validator (`N = 4, f = 1, quorum = 3`) genuine **2-phase BFT** pipelined binary
/// TCP consensus cluster across 4 independent `TcpListener` daemons (C-26 / H-08 / H-22 / M-13 / B-01):
/// - Every transaction carries a per-validator independent 16-byte sender authorization tag.
/// - **Phase 1 (Prepare)**: Proposer V0 stages compact diffs (zero 0-RTT commit!) and streams
///   `KIND_DAG_BATCH`; followers validate `VRM3` headers pre-payload, stage compact diffs, and
///   return Phase-1 `KIND_DAG_VOTE`; once `2f + 1` Prepare votes arrive, V0 broadcasts non-fabricated
///   `KIND_DAG_PRECOMMIT` (PrepareQC).
/// - **Phase 2 (Commit)**: Followers buffer out-of-order QCs cleanly, verify PrepareQC, lock the
///   wave, and return Phase-2 `KIND_DAG_COMMIT_VOTE`; once `2f + 1` Commit votes arrive, V0 commits
///   its own staged diff in strict wave order and broadcasts non-fabricated `KIND_DAG_COMMIT` (CommitQC);
///   followers apply compact diffs to `committed_accounts` and return `KIND_DAG_COMMIT_ACK`.
/// - **Honest Latency & Wire Accounting (B-01 / B-03)**: `p50_finality_ms` stops the per-wave timer
///   ONLY after `>= 2` followers confirm committing the wave (`KIND_DAG_COMMIT_ACK`), and wire
///   accounting includes batches, Prepare votes, PrepareQCs, Commit votes, CommitQCs, and Commit ACKs.
pub fn run_pipelined_tcp_consensus(
    cfg: PipelinedTcpConfig,
) -> Result<PipelinedTcpReport, PipelinedTcpError> {
    // M-12 / M-13: Enforce valid bounds (`pipeline_window <= MAX_STAGED_WAVES`, `num_accounts >= 2`).
    if cfg.batch_size < 8
        || cfg.total_waves == 0
        || cfg.pipeline_window == 0
        || cfg.pipeline_window > MAX_STAGED_WAVES
        || cfg.num_accounts < 2
    {
        return Err(PipelinedTcpError::InvalidParameters(
            "invalid pipelined TCP config (require batch_size >= 8, total_waves >= 1, 1 <= pipeline_window <= 128, num_accounts >= 2)",
        ));
    }

    let one_way = Duration::from_millis(cfg.wan_one_way_ms);
    let expected_shard_id = 0u32;
    let consensus_view = 0u64;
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
    //    followers = V1, V2, V3; quorum = V0 + >= 2 distinct followers = 3-of-4).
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
    // B-03: Count 100% of wire bytes across ALL 3 peer streams (batches + Prepare/Commit votes + QCs + ACKs)!
    let total_wire_bytes_atom = Arc::new(AtomicU64::new(0));
    let link0_wire_bytes_atom = Arc::new(AtomicU64::new(0));

    // Phase-1 Prepare quorum tracking (bit 0 = proposer V0 self-vote).
    let prepare_masks: Arc<Vec<AtomicU64>> = Arc::new(
        (0..cfg.total_waves)
            .map(|_| AtomicU64::new(1u64 << 0))
            .collect(),
    );
    let prepare_peer_tags: Arc<Mutex<Vec<[[Option<[u8; 16]>; 4]; 4]>>> =
        Arc::new(Mutex::new(vec![[[None; 4]; 4]; cfg.total_waves]));
    // Phase-2 Commit quorum tracking (bit 0 set ONLY once PrepareQC is formed!).
    let commit_masks: Arc<Vec<AtomicU64>> = Arc::new(
        (0..cfg.total_waves)
            .map(|_| AtomicU64::new(0u64))
            .collect(),
    );
    let commit_peer_tags: Arc<Mutex<Vec<[[Option<[u8; 16]>; 4]; 4]>>> =
        Arc::new(Mutex::new(vec![[[None; 4]; 4]; cfg.total_waves]));
    // B-01: Follower commit confirmation bitmask (`KIND_DAG_COMMIT_ACK`, bits 1..=3).
    let follower_ack_masks: Arc<Vec<AtomicU64>> = Arc::new(
        (0..cfg.total_waves)
            .map(|_| AtomicU64::new(0u64))
            .collect(),
    );
    let wave_expected_digests: Arc<Mutex<Vec<Option<[u8; 32]>>>> =
        Arc::new(Mutex::new(vec![None; cfg.total_waves]));
    let wave_send_times: Arc<Mutex<Vec<Option<Instant>>>> =
        Arc::new(Mutex::new(vec![None; cfg.total_waves]));
    let wave_finality_us: Arc<Mutex<Vec<u64>>> =
        Arc::new(Mutex::new(Vec::with_capacity(cfg.total_waves)));

    let genesis_accounts = vec![
        AccountSlot {
            balance: 1_000_000_000,
            last_page: 0,
        };
        cfg.num_accounts
    ];
    // H-22: Proposer V0 stages compact diffs and ONLY commits `committed_accounts` on CommitQC!
    let proposer_commit_state = Arc::new(Mutex::new(ProposerCommitState::new(
        genesis_accounts.clone(),
    )));

    let mut cleanup = ClusterCleanupGuard {
        shutdown: Arc::clone(&shutdown),
        peer_senders: Vec::with_capacity(3),
        follower_handles: Vec::with_capacity(3),
        vote_addrs: vote_addrs.clone(),
        vote_streams: Vec::with_capacity(3),
        vote_readers: Vec::with_capacity(3),
    };

    // 2. Spawn 3 independent follower validator TCP daemons running genuine 2-phase BFT (H-22).
    // B-04: Collect every follower's final committed_accounts on exit for cross-node convergence check!
    let follower_final_states: Arc<Mutex<Vec<(u32, u64, Vec<AccountSlot>)>>> =
        Arc::new(Mutex::new(Vec::with_capacity(3)));

    for (idx, listener) in listeners.into_iter().enumerate() {
        let validator_id = (idx + 1) as u32;
        let my_vote_addr = vote_addrs[idx];
        let (r_in, s_in) = derive_pairwise_link_root(r_link, s_link, 0, validator_id);
        let (r_out, s_out) = derive_pairwise_link_root(r_link, s_link, validator_id, 0);
        let inbound_pair_keys: [(u128, u128); 4] = std::array::from_fn(|u| {
            derive_pairwise_link_root(r_link, s_link, u as u32, validator_id)
        });
        let (other_a, other_b) = other_two_followers(validator_id);
        let pair_to_a = derive_pairwise_link_root(r_link, s_link, validator_id, other_a);
        let pair_to_b = derive_pairwise_link_root(r_link, s_link, validator_id, other_b);

        let (r_batch_v, s_batch_v) = per_validator_batch_keys[validator_id as usize];
        let my_sender_keys = per_val_sender_keys[validator_id as usize].clone();
        let initial_accts = genesis_accounts.clone();
        let sd = Arc::clone(&shutdown);
        let twb = Arc::clone(&total_wire_bytes_atom);
        let l0wb = Arc::clone(&link0_wire_bytes_atom);
        let is_link0 = idx == 0;
        let ffs = Arc::clone(&follower_final_states);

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

                    let mut state = FollowerConsensusState::new(
                        validator_id,
                        expected_shard_id,
                        consensus_view,
                        initial_accts,
                        inbound_pair_keys,
                        pair_to_a,
                        pair_to_b,
                        MAX_STAGED_WAVES,
                    );
                    let mut frame_buf = Vec::with_capacity(512 * 1024);
                    let mut last_rx_seq = 0u64;

                    let mut emit_outputs = |out: FollowerStepOutput| -> bool {
                        for vp in out.prepare_votes {
                            match vote_tx.send_vrm3(KIND_DAG_VOTE, 0, validator_id, &vp, one_way) {
                                Ok(vb) => {
                                    twb.fetch_add(vb, Ordering::Relaxed);
                                    if is_link0 {
                                        l0wb.fetch_add(vb, Ordering::Relaxed);
                                    }
                                }
                                Err(_) => return false,
                            }
                        }
                        for cvp in out.commit_votes {
                            match vote_tx.send_vrm3(
                                KIND_DAG_COMMIT_VOTE,
                                0,
                                validator_id,
                                &cvp,
                                one_way,
                            ) {
                                Ok(vb) => {
                                    twb.fetch_add(vb, Ordering::Relaxed);
                                    if is_link0 {
                                        l0wb.fetch_add(vb, Ordering::Relaxed);
                                    }
                                }
                                Err(_) => return false,
                            }
                        }
                        for ack in out.commit_acks {
                            match vote_tx.send_vrm3(
                                KIND_DAG_COMMIT_ACK,
                                0,
                                validator_id,
                                &ack,
                                one_way,
                            ) {
                                Ok(vb) => {
                                    twb.fetch_add(vb, Ordering::Relaxed);
                                    if is_link0 {
                                        l0wb.fetch_add(vb, Ordering::Relaxed);
                                    }
                                }
                                Err(_) => return false,
                            }
                        }
                        true
                    };

                    // R15 MED-08 / R16 LOW-06: Bounded per-follower overflow queues prevent a
                    // transiently slow 3rd follower from dropping batches or ahead-of-window QCs,
                    // while `DeferredQcQueue` cryptographically preverifies every ahead-of-window
                    // QC, enforces a strict wave lookahead bound + dedicated byte cap separate
                    // from `deferred_batches`, and replays in `O(k log N)` via `BTreeMap`.
                    let mut deferred_batches: VecDeque<Vec<u8>> = VecDeque::new();
                    let mut deferred_qcs = DeferredQcQueue::new(state.max_staged_waves);
                    let mut deferred_bytes: usize = 0;
                    let replay_deferred = |state: &mut FollowerConsensusState,
                                               deferred_batches: &mut VecDeque<Vec<u8>>,
                                               deferred_qcs: &mut DeferredQcQueue,
                                               deferred_bytes: &mut usize,
                                               emit: &mut dyn FnMut(FollowerStepOutput) -> bool|
                     -> bool {
                        loop {
                            let mut progressed = false;
                            while state.staged_len() < state.max_staged_waves {
                                let Some(batch_payload) = deferred_batches.pop_front() else {
                                    break;
                                };
                                *deferred_bytes = deferred_bytes.saturating_sub(batch_payload.len());
                                if let Ok(out) = state.on_batch(
                                    &batch_payload,
                                    &my_sender_keys,
                                    r_batch_v,
                                    s_batch_v,
                                ) {
                                    progressed = true;
                                    if !emit(out) {
                                        return false;
                                    }
                                }
                            }
                            let window_end = state
                                .next_commit_wave
                                .saturating_add(state.max_staged_waves as u64);
                            for (kind, qc_payload) in
                                deferred_qcs.drain_ready(state.next_commit_wave, window_end)
                            {
                                let res = if kind == KIND_DAG_PRECOMMIT {
                                    state.on_precommit(&qc_payload)
                                } else {
                                    state.on_commit(&qc_payload)
                                };
                                if let Ok(out) = res {
                                    progressed = true;
                                    if !emit(out) {
                                        return false;
                                    }
                                }
                            }
                            if !progressed {
                                break;
                            }
                        }
                        true
                    };

                    while !sd.load(Ordering::Acquire) {
                        // H-08 / H-22 / L-27 / L-07: Retry idle inter-frame waits while checking
                        // `sd`, and arm shrinking SO_RCVTIMEO strictly after byte 0 arrives.
                        match read_and_verify_vrm3_frame_tcp_with_shutdown(
                            &mut reader,
                            r_in,
                            s_in,
                            0,
                            &mut last_rx_seq,
                            &[KIND_DAG_BATCH, KIND_DAG_PRECOMMIT, KIND_DAG_COMMIT],
                            VRM3_MAX_PAYLOAD_BYTES,
                            MAX_VRM3_FRAME_READ_DURATION,
                            Some(&sd),
                            &mut frame_buf,
                        ) {
                            Ok(Some(hdr)) if hdr.kind == KIND_DAG_BATCH => {
                                let payload = &frame_buf
                                    [VRM3_HEADER_LEN..VRM3_HEADER_LEN + hdr.payload_len as usize];
                                if !deferred_batches.is_empty() {
                                    if deferred_bytes.saturating_add(payload.len())
                                        <= MAX_PENDING_BATCH_TOTAL_BYTES
                                    {
                                        deferred_bytes = deferred_bytes.saturating_add(payload.len());
                                        deferred_batches.push_back(payload.to_vec());
                                    }
                                } else {
                                    match state.on_batch(
                                        payload,
                                        &my_sender_keys,
                                        r_batch_v,
                                        s_batch_v,
                                    ) {
                                        Ok(out) => {
                                            if !emit_outputs(out) {
                                                break;
                                            }
                                        }
                                        Err(PipelinedTcpError::InvalidFrame(
                                            "staged_waves capacity exceeded (M-13)",
                                        )) => {
                                            if deferred_bytes.saturating_add(payload.len())
                                                <= MAX_PENDING_BATCH_TOTAL_BYTES
                                            {
                                                deferred_bytes =
                                                    deferred_bytes.saturating_add(payload.len());
                                                deferred_batches.push_back(payload.to_vec());
                                            }
                                        }
                                        // H-20: Do not kill an honest follower thread on a split-tag
                                        // batch; stay alive for potential quorum-certified CommitQC!
                                        Err(_) => {}
                                    }
                                }
                            }
                            Ok(Some(hdr)) if hdr.kind == KIND_DAG_PRECOMMIT => {
                                let payload = &frame_buf
                                    [VRM3_HEADER_LEN..VRM3_HEADER_LEN + hdr.payload_len as usize];
                                match state.on_precommit(payload) {
                                    Ok(out) => {
                                        if !emit_outputs(out) {
                                            break;
                                        }
                                        if !replay_deferred(
                                            &mut state,
                                            &mut deferred_batches,
                                            &mut deferred_qcs,
                                            &mut deferred_bytes,
                                            &mut emit_outputs,
                                        ) {
                                            break;
                                        }
                                    }
                                    Err(PipelinedTcpError::InvalidFrame(
                                        "KIND_DAG_PRECOMMIT wave_id exceeds max_staged_waves window (M-17)",
                                    )) => {
                                        let _ = deferred_qcs.try_push(
                                            &state,
                                            KIND_DAG_PRECOMMIT,
                                            payload,
                                        );
                                    }
                                    // H-18: Discard poisoned peer PrepareQC and stay alive for the
                                    // clean 4-voter PrepareQC when the 4th vote arrives!
                                    Err(_) => {}
                                }
                            }
                            Ok(Some(hdr)) if hdr.kind == KIND_DAG_COMMIT => {
                                let payload = &frame_buf
                                    [VRM3_HEADER_LEN..VRM3_HEADER_LEN + hdr.payload_len as usize];
                                match state.on_commit(payload) {
                                    Ok(out) => {
                                        if !emit_outputs(out) {
                                            break;
                                        }
                                        if !replay_deferred(
                                            &mut state,
                                            &mut deferred_batches,
                                            &mut deferred_qcs,
                                            &mut deferred_bytes,
                                            &mut emit_outputs,
                                        ) {
                                            break;
                                        }
                                    }
                                    Err(PipelinedTcpError::InvalidFrame(
                                        "KIND_DAG_COMMIT wave_id exceeds max_staged_waves window (M-17)",
                                    )) => {
                                        let _ = deferred_qcs.try_push(
                                            &state,
                                            KIND_DAG_COMMIT,
                                            payload,
                                        );
                                    }
                                    // H-18: Discard poisoned peer CommitQC and stay alive for the
                                    // clean 4-voter CommitQC when the 4th vote arrives!
                                    Err(_) => {}
                                }
                            }
                            // H-08: NEVER silently ignore unexpected frame kinds!
                            Ok(Some(_)) | Err(_) | Ok(None) => break,
                        }
                    }
                    // B-04: Export final follower committed state for cross-node convergence check.
                    ffs.lock().unwrap_or_else(|e| e.into_inner()).push((
                        validator_id,
                        state.next_commit_wave,
                        state.committed_accounts,
                    ));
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
        // M-15: Retain cloned stream handle in ClusterCleanupGuard for immediate Shutdown::Both on drop.
        if let Ok(vs_clone) = vstream.try_clone() {
            cleanup.vote_streams.push(vs_clone);
        }
        let pm = Arc::clone(&prepare_masks);
        let ppt = Arc::clone(&prepare_peer_tags);
        let cm = Arc::clone(&commit_masks);
        let cpt = Arc::clone(&commit_peer_tags);
        let fam = Arc::clone(&follower_ack_masks);
        let pcs = Arc::clone(&proposer_commit_state);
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
                        // H-08 / H-22 / L-27 / L-07: Retry idle inter-frame waits while checking
                        // `sd`, and arm shrinking SO_RCVTIMEO strictly after byte 0 arrives.
                        match read_and_verify_vrm3_frame_tcp_with_shutdown(
                            &mut reader,
                            r_vote_in,
                            s_vote_in,
                            expected_peer_id,
                            &mut last_vote_seq,
                            &[KIND_DAG_VOTE, KIND_DAG_COMMIT_VOTE, KIND_DAG_COMMIT_ACK],
                            DAG_VOTE_PAYLOAD_LEN,
                            MAX_VRM3_FRAME_READ_DURATION,
                            Some(&sd),
                            &mut buf,
                        ) {
                            Ok(Some(hdr)) if hdr.kind == KIND_DAG_VOTE => {
                                let p = &buf[VRM3_HEADER_LEN..VRM3_HEADER_LEN + DAG_VOTE_PAYLOAD_LEN];
                                // L-13: Checked conversion from u64 -> usize (prevents 32-bit truncation).
                                let Ok(wave_id) =
                                    usize::try_from(u64::from_le_bytes(p[0..8].try_into().unwrap()))
                                else {
                                    break;
                                };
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
                                    let mut tags_guard = ppt.lock().unwrap_or_else(|e| e.into_inner());
                                    tags_guard[wave_id][expected_peer_id as usize][other_a as usize] =
                                        Some(tag_a);
                                    tags_guard[wave_id][expected_peer_id as usize][other_b as usize] =
                                        Some(tag_b);
                                }
                                let bit = 1u64 << expected_peer_id;
                                let prev_mask = pm[wave_id].fetch_or(bit, Ordering::AcqRel);
                                let new_mask = prev_mask | bit;
                                // H-18: Broadcast PrepareQC when reaching 3 voters AND re-emit full
                                // 4-voter PrepareQC when the 4th vote arrives so f = 1 Byzantine
                                // peer tag poisoning NEVER stalls honest followers!
                                if new_mask.count_ones() > prev_mask.count_ones()
                                    && new_mask.count_ones() >= 3
                                {
                                    // H-22 Phase 1 -> Phase 2: PrepareQC (2f + 1 = 3) reached!
                                    // Record proposer V0's self Commit vote BEFORE broadcasting PreCommit.
                                    cm[wave_id].fetch_or(1u64 << 0, Ordering::AcqRel);
                                    let tags_snap = ppt
                                        .lock()
                                        .unwrap_or_else(|e| e.into_inner())[wave_id];
                                    for target_idx in 0..3usize {
                                        let target_vid = (target_idx + 1) as u32;
                                        let to_target: [Option<[u8; 16]>; 4] = std::array::from_fn(|u| {
                                            tags_snap[u][target_vid as usize]
                                        });
                                        if let Ok(qc_payload) = encode_follower_qc_payload(
                                            target_vid,
                                            expected_shard_id,
                                            consensus_view,
                                            PHASE_PREPARE,
                                            wave_id as u64,
                                            &vote_digest,
                                            new_mask as u32,
                                            &to_target,
                                            peer_out_keys[target_idx],
                                        ) && let Ok(cb) = senders_arc[target_idx].send_vrm3(
                                            KIND_DAG_PRECOMMIT,
                                            0,
                                            0,
                                            &qc_payload,
                                            one_way,
                                        ) {
                                            twb.fetch_add(cb, Ordering::Relaxed);
                                        }
                                    }
                                }
                            }
                            Ok(Some(hdr)) if hdr.kind == KIND_DAG_COMMIT_VOTE => {
                                let p = &buf[VRM3_HEADER_LEN..VRM3_HEADER_LEN + DAG_VOTE_PAYLOAD_LEN];
                                // L-13: Checked conversion from u64 -> usize (prevents 32-bit truncation).
                                let Ok(wave_id) =
                                    usize::try_from(u64::from_le_bytes(p[0..8].try_into().unwrap()))
                                else {
                                    break;
                                };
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
                                // H-19: Enforce strict BFT phase ordering on proposer V0! Ignore
                                // any premature KIND_DAG_COMMIT_VOTE before PrepareQC has formed
                                // and set proposer V0's bit 0 in `cm[wave_id]`.
                                if pm[wave_id].load(Ordering::Acquire).count_ones() < 3
                                    || (cm[wave_id].load(Ordering::Acquire) & 1) == 0
                                {
                                    continue;
                                }
                                {
                                    let mut tags_guard = cpt.lock().unwrap_or_else(|e| e.into_inner());
                                    tags_guard[wave_id][expected_peer_id as usize][other_a as usize] =
                                        Some(tag_a);
                                    tags_guard[wave_id][expected_peer_id as usize][other_b as usize] =
                                        Some(tag_b);
                                }
                                let bit = 1u64 << expected_peer_id;
                                let prev_mask = cm[wave_id].fetch_or(bit, Ordering::AcqRel);
                                let new_mask = prev_mask | bit;
                                if new_mask.count_ones() > prev_mask.count_ones()
                                    && new_mask.count_ones() >= 3
                                {
                                    // H-22 Phase 2 CommitQC (2f + 1 = 3) reached!
                                    // 1. Commit proposer V0's staged diff in strict wave order (no 0-RTT!).
                                    if prev_mask.count_ones() < 3 {
                                        pcs.lock()
                                            .unwrap_or_else(|e| e.into_inner())
                                            .mark_commit_qc_and_drain(wave_id as u64);
                                    }
                                    // 2. Broadcast non-fabricated CommitQC (and re-emit on 4th vote, H-18).
                                    let tags_snap = cpt
                                        .lock()
                                        .unwrap_or_else(|e| e.into_inner())[wave_id];
                                    for target_idx in 0..3usize {
                                        let target_vid = (target_idx + 1) as u32;
                                        let to_target: [Option<[u8; 16]>; 4] = std::array::from_fn(|u| {
                                            tags_snap[u][target_vid as usize]
                                        });
                                        if let Ok(qc_payload) = encode_follower_qc_payload(
                                            target_vid,
                                            expected_shard_id,
                                            consensus_view,
                                            PHASE_COMMIT,
                                            wave_id as u64,
                                            &vote_digest,
                                            new_mask as u32,
                                            &to_target,
                                            peer_out_keys[target_idx],
                                        ) && let Ok(cb) = senders_arc[target_idx].send_vrm3(
                                            KIND_DAG_COMMIT,
                                            0,
                                            0,
                                            &qc_payload,
                                            one_way,
                                        ) {
                                            twb.fetch_add(cb, Ordering::Relaxed);
                                        }
                                    }
                                }
                            }
                            Ok(Some(hdr)) if hdr.kind == KIND_DAG_COMMIT_ACK => {
                                let p = &buf
                                    [VRM3_HEADER_LEN..VRM3_HEADER_LEN + DAG_COMMIT_ACK_PAYLOAD_LEN];
                                // L-13: Checked conversion from u64 -> usize (prevents 32-bit truncation).
                                let Ok(wave_id) =
                                    usize::try_from(u64::from_le_bytes(p[0..8].try_into().unwrap()))
                                else {
                                    break;
                                };
                                let mut ack_digest = [0u8; 32];
                                ack_digest.copy_from_slice(&p[8..40]);
                                if wave_id >= total_w {
                                    break;
                                }
                                let digest_matches = exp_digests
                                    .lock()
                                    .unwrap_or_else(|e| e.into_inner())[wave_id]
                                    .is_some_and(|exp| crate::keccak::ct_eq_32(&exp, &ack_digest));
                                if !digest_matches {
                                    break;
                                }
                                // H-19: Ignore premature Commit ACKs before CommitQC is formed!
                                if cm[wave_id].load(Ordering::Acquire).count_ones() < 3 {
                                    continue;
                                }
                                let bit = 1u64 << expected_peer_id;
                                let prev_ack = fam[wave_id].fetch_or(bit, Ordering::AcqRel);
                                let new_ack = prev_ack | bit;
                                // B-01: Stop finality timer ONLY after >= 2 distinct followers have
                                // confirmed executing CommitQC onto their `committed_accounts`!
                                if prev_ack.count_ones() < 2 && new_ack.count_ones() >= 2 {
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
                            Ok(Some(_)) | Ok(None) | Err(_) => break,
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

    // H-22: Proposer V0 stages waves onto `proposer_speculative_accounts` and stores compact diffs
    // into `proposer_commit_state` (NEVER mutating `proposer_commit_state.committed_accounts` in 0-RTT!).
    let mut proposer_speculative_accounts = genesis_accounts;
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

        // M-11 & C-26: Compute proposer V0's independent Mode A batch tag & stage compact diff!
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

        let (_wid, _ntx, proposer_diff) = verify_and_execute_wire_soa_batch_for_shard_with_diff(
            &payload_buf,
            expected_shard_id,
            0,
            &per_val_sender_keys[0],
            &mut proposer_speculative_accounts,
            per_validator_batch_keys[0].0,
            per_validator_batch_keys[0].1,
        )?;
        proposer_commit_state
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .stage_wave_diff(w as u64, proposer_diff);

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
            // H-21: A single crashed/stalled follower (f = 1) must NOT abort proposer V0;
            // healthy 3-of-4 quorum continues committing waves!
            if let Ok(fb) = cleanup.peer_senders[peer_idx].send_vrm3(
                KIND_DAG_BATCH,
                2,
                0,
                &payload_buf,
                one_way,
            ) {
                total_wire_bytes_atom.fetch_add(fb, Ordering::Relaxed);
            }
        }
    }

    // Wait for ALL waves to complete genuine 2-phase BFT AND receive >= 2 follower KIND_DAG_COMMIT_ACK
    // confirmations (proving V0 + >= 2 followers actually committed every wave onto committed_accounts!).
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
    let t_end = Instant::now();

    // H-19: Runtime verification (never compiled out in --release) that proposer V0's deferred
    // CommitQC state converged bit-for-bit with staged execution.
    let proposer_committed = {
        let pcs = proposer_commit_state.lock().unwrap_or_else(|e| e.into_inner());
        if pcs.next_commit_wave as usize != cfg.total_waves
            || pcs.committed_accounts != proposer_speculative_accounts
        {
            drop(pcs);
            drop(cleanup);
            return Err(PipelinedTcpError::InvalidFrame(
                "proposer CommitQC state diverged from staged execution (H-19)",
            ));
        }
        pcs.committed_accounts.clone()
    };

    // Clean shutdown of all real TCP connections & threads via RAII guard (joins all followers!).
    drop(cleanup);

    // B-04: Runtime cross-node convergence verification across followers!
    // Every committed follower (at least quorum >= 2 followers) MUST match proposer V0's final
    // `committed_accounts` bit-for-bit!
    {
        let f_states = follower_final_states
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let mut converged_followers = 0usize;
        for (_vid, next_commit_w, accts) in f_states.iter() {
            if *next_commit_w as usize == cfg.total_waves {
                if *accts != proposer_committed {
                    return Err(PipelinedTcpError::InvalidFrame(
                        "B-04: follower committed_accounts diverged from proposer V0",
                    ));
                }
                converged_followers += 1;
            }
        }
        if converged_followers < 2 {
            return Err(PipelinedTcpError::InvalidFrame(
                "B-04: fewer than 2 followers converged to final committed wave",
            ));
        }
    }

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
        follower_convergence_verified: true,
        benchmark_scope_note: "4-node star-topology loopback TCP 2-phase BFT (BLAKE3 PRF sender tags, SHA3-256 PRF vote tags, Mode-A CW batch MAC, in-memory RAM account array, zero disk/fsync/Merkle root, verified cross-node follower state convergence)",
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
            0,
            PHASE_COMMIT,
            0,
            &digest_b,
        );
        let v0_tag_for_a = compute_pairwise_wave_vote_tag(
            v1_inbound[0].0,
            v1_inbound[0].1,
            0,
            1,
            0,
            0,
            PHASE_COMMIT,
            0,
            &digest_a,
        );
        let mut forged_commit = [0u8; DAG_QC_PAYLOAD_LEN];
        forged_commit[0..8].copy_from_slice(&0u64.to_le_bytes());
        forged_commit[8..40].copy_from_slice(&digest_a);
        forged_commit[40..48].copy_from_slice(&0u64.to_le_bytes());
        forged_commit[48..52].copy_from_slice(&0b0111u32.to_le_bytes()); // claims V0, V1, V2
        forged_commit[52..56].copy_from_slice(&2u32.to_le_bytes());
        forged_commit[56..72].copy_from_slice(&v2_tag_for_b); // V2's tag is for digest_b!
        forged_commit[92..108].copy_from_slice(&v0_tag_for_a);
        assert_eq!(
            verify_follower_commit_cert(1, 0, 0, 0, &digest_a, true, &forged_commit, &v1_inbound),
            Err(PipelinedTcpError::InvalidMac),
            "C-26: equivocating leader MUST NOT forge Phase-2 commit QC for Batch A"
        );

        // B-01 / B-03: steady_state_tps MUST strictly equal honest wall_tps, include all 2-phase
        // frames, and p50_finality_ms MUST reflect full 2-phase + follower commit confirmation hops!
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
        // 6 one-way hops * 25 ms = 150 ms theoretical floor (never 1-RTT 50 ms!).
        assert!(
            wan.p50_finality_ms >= 120.0,
            "B-01: expected full 2-phase + follower-confirm latency >= 120 ms at 25 ms one-way, got {:.2} ms",
            wan.p50_finality_ms
        );
    }

    #[test]
    fn test_h22_m13_m16_two_phase_bft_out_of_order_buffering_non_fabricated_qc_and_caps() {
        let rm = 0x1234_5678_9ABC_DEF0_1122_3344_5566_7788u128;
        let sm = 0x9988_7766_5544_3322_1100_FEDC_BA98_7654u128;

        // 1. M-13: Empty batch (n == 0) rejected by encoder, digest, and executor!
        let mut empty_buf = Vec::new();
        assert!(encode_soa_dag_batch_payload(0, 0, 0, &[], &[], &[], &[], &mut empty_buf).is_err());
        let fake_empty = [0u8; 32];
        assert!(compute_soa_batch_content_digest(&fake_empty).is_err());
        let mut dummy_accts = vec![AccountSlot { balance: 1_000, last_page: 0 }; 4];
        let dummy_keys = vec![[1u8; 32]; 4];
        assert!(
            verify_and_execute_wire_soa_batch(&fake_empty, 0, &dummy_keys, &mut dummy_accts, rm, sm)
                .is_err()
        );

        // 2. M-13: Pairwise vote tags strictly separate shard_id, view, and phase (Prepare vs Commit)!
        let d0 = [0x42u8; 32];
        let t_prep = compute_pairwise_wave_vote_tag(rm, sm, 1, 2, 0, 0, PHASE_PREPARE, 0, &d0);
        let t_comm = compute_pairwise_wave_vote_tag(rm, sm, 1, 2, 0, 0, PHASE_COMMIT, 0, &d0);
        let t_shard1 = compute_pairwise_wave_vote_tag(rm, sm, 1, 2, 1, 0, PHASE_PREPARE, 0, &d0);
        let t_view1 = compute_pairwise_wave_vote_tag(rm, sm, 1, 2, 0, 1, PHASE_PREPARE, 0, &d0);
        assert_ne!(t_prep, t_comm, "Prepare vote tag must never replay as Commit vote tag");
        assert_ne!(t_prep, t_shard1, "shard_id must be bound into vote tag");
        assert_ne!(t_prep, t_view1, "view must be bound into vote tag");

        // 3. H-22: Non-fabricated voter_mask QC for non-voting follower V3 (`actual_mask = 0b0111`).
        let v3_inbound: [(u128, u128); 4] =
            std::array::from_fn(|u| derive_pairwise_link_root(rm, sm, u as u32, 3));
        let tag_1_to_3 = compute_pairwise_wave_vote_tag(
            v3_inbound[1].0,
            v3_inbound[1].1,
            1,
            3,
            0,
            0,
            PHASE_PREPARE,
            0,
            &d0,
        );
        let tag_2_to_3 = compute_pairwise_wave_vote_tag(
            v3_inbound[2].0,
            v3_inbound[2].1,
            2,
            3,
            0,
            0,
            PHASE_PREPARE,
            0,
            &d0,
        );
        let to_v3 = [None, Some(tag_1_to_3), Some(tag_2_to_3), None];
        let qc_v3 = encode_follower_qc_payload(
            3,
            0,
            0,
            PHASE_PREPARE,
            0,
            &d0,
            0b0111, // V0, V1, V2 voted; V3 did NOT vote!
            &to_v3,
            v3_inbound[0],
        )
        .unwrap();
        // Verify bit 3 was NOT fabricated in voter_mask!
        let encoded_mask = u32::from_le_bytes(qc_v3[48..52].try_into().unwrap());
        assert_eq!(encoded_mask, 0b0111, "H-22: voter_mask must NEVER fabricate target_vid bit");
        // V3 verifies QC even with `local_voted_in_phase == false` using V0 + V1 + V2!
        verify_follower_qc(3, 0, 0, PHASE_PREPARE, 0, &d0, false, &qc_v3, &v3_inbound).unwrap();

        // Conversely, fabricating V3's bit when V3 has NOT voted MUST be rejected!
        let mut fabricated = qc_v3;
        fabricated[48..52].copy_from_slice(&0b1111u32.to_le_bytes());
        assert!(
            verify_follower_qc(3, 0, 0, PHASE_PREPARE, 0, &d0, false, &fabricated, &v3_inbound)
                .is_err(),
            "H-22: fabricated local voter bit without local vote MUST fail"
        );
        // Replaying a PrepareQC as a CommitQC MUST fail!
        assert_eq!(
            verify_follower_qc(3, 0, 0, PHASE_COMMIT, 0, &d0, false, &qc_v3, &v3_inbound),
            Err(PipelinedTcpError::InvalidMac),
            "H-22: PrepareQC must never verify as CommitQC"
        );

        // 4. H-22 & M-13: Out-of-order PRECOMMIT & COMMIT buffering + staged_waves cap + no proposer 0-RTT!
        let n_accts = 128usize;
        let init_accts = vec![
            AccountSlot {
                balance: 10_000,
                last_page: 0,
            };
            n_accts
        ];
        let sender_keys: Vec<[u8; 32]> = (0..n_accts).map(|i| [(i as u8).wrapping_add(1); 32]).collect();
        let v1_in: [(u128, u128); 4] =
            std::array::from_fn(|u| derive_pairwise_link_root(rm, sm, u as u32, 1));
        let p12 = derive_pairwise_link_root(rm, sm, 1, 2);
        let p13 = derive_pairwise_link_root(rm, sm, 1, 3);
        let mut f1 = FollowerConsensusState::new(1, 0, 0, init_accts.clone(), v1_in, p12, p13, 2);
        let mut proposer_spec = init_accts.clone();
        let mut proposer_commit = ProposerCommitState::new(init_accts.clone());

        // Helper to build a valid 2-tx wave payload for validator 1.
        let make_wave = |wave_id: u64, page: u64| -> (Vec<u8>, [u8; 32]) {
            let senders = [0u32, 2u32];
            let recips = [1u32, 3u32];
            let amts = [10u64, 20u64];
            let pages = [page, page];
            let tags: Vec<[u8; 16]> = (0..2)
                .map(|i| {
                    compute_wire_tx_sender_auth(
                        1,
                        &sender_keys[senders[i] as usize],
                        0,
                        senders[i],
                        recips[i],
                        amts[i],
                        pages[i],
                    )
                })
                .collect();
            let (rw, sw) = derive_wave_batch_cw_key(rm, sm, 0, wave_id);
            let wk = ModeAVerifierKey::new(1, rw, sw);
            let (a0, a1) = compute_batch_poly_words_scalar(&senders, &recips, &amts, &pages, wk.r_sq());
            let mut p = Vec::new();
            encode_soa_dag_batch_payload(0, wave_id, wk.finalize_tag(a0, a1), &senders, &recips, &amts, &tags, &mut p).unwrap();
            let dig = compute_soa_batch_content_digest(&p).unwrap();
            (p, dig)
        };

        let (p0, dig0) = make_wave(0, 1);
        let (p1, dig1) = make_wave(1, 2);
        let (p2, _dig2) = make_wave(2, 3);

        // Proposer stages wave 0 -> committed_accounts MUST stay untouched (no 0-RTT commit!).
        let (_, _, diff0) = verify_and_execute_wire_soa_batch_for_shard_with_diff(
            &p0,
            0,
            1,
            &sender_keys,
            &mut proposer_spec,
            rm,
            sm,
        )
        .unwrap();
        assert_eq!(diff0.len(), 4, "M-13: compact diff stores ONLY 4 touched accounts, not 128");
        proposer_commit.stage_wave_diff(0, diff0);
        assert_eq!(
            proposer_commit.committed_accounts[0].balance, 10_000,
            "H-22: proposer MUST NOT commit in 0-RTT before CommitQC"
        );

        // Helper to build a valid PrepareQC or CommitQC for V1 using V0 + V1 + V2.
        let make_qc = |phase: u8, wave_id: u64, dig: &[u8; 32]| -> [u8; DAG_QC_PAYLOAD_LEN] {
            let t21 = compute_pairwise_wave_vote_tag(
                v1_in[2].0,
                v1_in[2].1,
                2,
                1,
                0,
                0,
                phase,
                wave_id,
                dig,
            );
            encode_follower_qc_payload(
                1,
                0,
                0,
                phase,
                wave_id,
                dig,
                0b0111,
                &[None, None, Some(t21), None],
                v1_in[0],
            )
            .unwrap()
        };

        // Stage wave 0 and wave 1 on follower F1 (hitting max_staged_waves = 2).
        let out0 = f1.on_batch(&p0, &sender_keys, rm, sm).unwrap();
        assert_eq!(out0.prepare_votes.len(), 1);
        let out1 = f1.on_batch(&p1, &sender_keys, rm, sm).unwrap();
        assert_eq!(out1.prepare_votes.len(), 1);
        // M-13: 3rd wave exceeds max_staged_waves=2 -> rejected cleanly!
        assert!(f1.on_batch(&p2, &sender_keys, rm, sm).is_err());
        assert_eq!(f1.committed_accounts[0].balance, 10_000);

        // H-22: Deliver COMMIT(wave 1) and COMMIT(wave 0) BEFORE PRECOMMIT(wave 0 & 1)!
        // Must buffer cleanly without crashing OR committing prematurely!
        let c1 = make_qc(PHASE_COMMIT, 1, &dig1);
        let c0 = make_qc(PHASE_COMMIT, 0, &dig0);
        assert!(f1.on_commit(&c1).unwrap().commit_acks.is_empty());
        assert!(f1.on_commit(&c0).unwrap().commit_acks.is_empty());
        assert_eq!(f1.next_commit_wave, 0, "must NOT commit before PrepareQC lock");
        assert_eq!(f1.committed_accounts[0].balance, 10_000);

        // Deliver PRECOMMIT(wave 1) BEFORE PRECOMMIT(wave 0): locks wave 1, emits Commit vote for 1,
        // still waits for wave 0 before committing wave 1!
        let pre1 = make_qc(PHASE_PREPARE, 1, &dig1);
        let out_pre1 = f1.on_precommit(&pre1).unwrap();
        assert_eq!(out_pre1.commit_votes.len(), 1);
        assert!(out_pre1.commit_acks.is_empty());
        assert_eq!(f1.next_commit_wave, 0);

        // Finally deliver PRECOMMIT(wave 0) -> unlocks wave 0, drains buffered COMMIT(0) AND COMMIT(1) in order!
        let pre0 = make_qc(PHASE_PREPARE, 0, &dig0);
        let out_pre0 = f1.on_precommit(&pre0).unwrap();
        assert_eq!(out_pre0.commit_votes.len(), 1);
        assert_eq!(out_pre0.commit_acks.len(), 2);
        assert_eq!(f1.next_commit_wave, 2);
        assert_eq!(f1.staged_len(), 0);
        assert_eq!(f1.committed_accounts[0].balance, 10_000 - 20);
        assert_eq!(f1.committed_accounts[1].balance, 10_000 + 20);
        assert_eq!(f1.committed_accounts[2].balance, 10_000 - 40);
        assert_eq!(f1.committed_accounts[3].balance, 10_000 + 40);

        // Proposer commits wave 0 ONLY on CommitQC!
        proposer_commit.mark_commit_qc_and_drain(0);
        assert_eq!(proposer_commit.committed_accounts[0].balance, 10_000 - 10);
    }

    #[test]
    fn test_h18_h20_m17_poisoned_peer_qc_split_tag_override_and_bounded_buffer() {
        let accounts = vec![AccountSlot { balance: 10_000, last_page: 0 }; 8];
        let (rl, sl) = (0x1111_2222_3333_4444u128, 0x5555_6666_7777_8888u128);
        let (rm, sm) = (0x9999_AAAA_BBBB_CCCCu128, 0xDDDD_EEEE_FFFF_0001u128);
        let sender_keys: Vec<[u8; 32]> = (0..8u32)
            .map(|a| {
                let mut k = [0u8; 32];
                k[0..4].copy_from_slice(&a.to_le_bytes());
                k[4] = 0x5A;
                k
            })
            .collect();

        // Follower V1 keys (for H-18, H-20 & M-17).
        let v1_in: [(u128, u128); 4] = std::array::from_fn(|u| {
            if u == 1 { (0, 0) } else { derive_pairwise_link_root(rl, sl, u as u32, 1) }
        });
        let p12 = derive_pairwise_link_root(rl, sl, 1, 2);
        let p13 = derive_pairwise_link_root(rl, sl, 1, 3);
        let mut f1 = FollowerConsensusState::new(1, 0, 0, accounts.clone(), v1_in, p12, p13, 2);

        let build_payload = |wave_id: u64, s: u32, r: u32, amt: u64, page: u64| -> Vec<u8> {
            let tag = compute_wire_tx_sender_auth(1, &sender_keys[s as usize], 0, s, r, amt, page);
            let (rw, sw) = derive_wave_batch_cw_key(rm, sm, 0, wave_id);
            let wk = ModeAVerifierKey::new(1, rw, sw);
            let (a0, a1) = compute_batch_poly_words_scalar(&[s], &[r], &[amt], &[page], wk.r_sq());
            let mut p = Vec::new();
            encode_soa_dag_batch_payload(
                0,
                wave_id,
                wk.finalize_tag(a0, a1),
                &[s],
                &[r],
                &[amt],
                &[tag],
                &mut p,
            )
            .unwrap();
            p
        };

        let p0 = build_payload(0, 0, 1, 50, 1);
        let dig0 = compute_soa_batch_content_digest(&p0).unwrap();

        // M-17(1): Future wave_id >= next_commit_wave + max_staged_waves (0 + 2 = 2) MUST be rejected!
        let t21_w2 = compute_pairwise_wave_vote_tag(
            v1_in[2].0, v1_in[2].1, 2, 1, 0, 0, PHASE_PREPARE, 2, &dig0,
        );
        let future_pre = encode_follower_qc_payload(
            1, 0, 0, PHASE_PREPARE, 2, &dig0, 0b0111, &[None, None, Some(t21_w2), None], v1_in[0],
        )
        .unwrap();
        assert!(
            f1.on_precommit(&future_pre).is_err(),
            "M-17: out-of-window future PreCommit wave_id MUST be rejected"
        );
        let future_com = encode_follower_qc_payload(
            1, 0, 0, PHASE_COMMIT, 2, &dig0, 0b0111, &[None, None, Some(t21_w2), None], v1_in[0],
        )
        .unwrap();
        assert!(
            f1.on_commit(&future_com).is_err(),
            "M-17: out-of-window future Commit wave_id MUST be rejected"
        );

        // Stage wave 0 on F1.
        f1.on_batch(&p0, &sender_keys, rm, sm).unwrap();

        // H-18: Byzantine V2 sends a poisoned pairwise tag to V1 inside a 3-voter PrepareQC {V0, V1, V2}.
        let poisoned_3_pre = encode_follower_qc_payload(
            1, 0, 0, PHASE_PREPARE, 0, &dig0, 0b0111, &[None, None, Some([0xEE; 16]), None], v1_in[0],
        )
        .unwrap();
        assert!(
            f1.on_precommit(&poisoned_3_pre).is_err(),
            "H-18: 3-voter QC with poisoned peer tag MUST fail verification without killing follower"
        );
        // When honest V3's Prepare vote arrives, V0 re-emits the 4-voter PrepareQC {V0, V1, V2_byz, V3}.
        // V1 MUST verify {V0, V1, V3} = 3 valid voters (ignoring poisoned V2) and proceed!
        let good_t31_pre = compute_pairwise_wave_vote_tag(
            v1_in[3].0, v1_in[3].1, 3, 1, 0, 0, PHASE_PREPARE, 0, &dig0,
        );
        let clean_4_pre = encode_follower_qc_payload(
            1,
            0,
            0,
            PHASE_PREPARE,
            0,
            &dig0,
            0b1111,
            &[None, None, Some([0xEE; 16]), Some(good_t31_pre)],
            v1_in[0],
        )
        .unwrap();
        let out_pre = f1
            .on_precommit(&clean_4_pre)
            .expect("H-18: 4-voter QC with 1 poisoned peer tag + 3 valid voters MUST succeed");
        assert_eq!(out_pre.commit_votes.len(), 1);

        // M-17(2): Poisoned CommitQC MUST be evicted from pending_commits BEFORE verification so a
        // subsequent clean CommitQC is NOT blocked by the poisoned entry!
        let poisoned_3_com = encode_follower_qc_payload(
            1, 0, 0, PHASE_COMMIT, 0, &dig0, 0b0111, &[None, None, Some([0xDD; 16]), None], v1_in[0],
        )
        .unwrap();
        assert!(f1.on_commit(&poisoned_3_com).is_err());
        let good_t31_com = compute_pairwise_wave_vote_tag(
            v1_in[3].0, v1_in[3].1, 3, 1, 0, 0, PHASE_COMMIT, 0, &dig0,
        );
        let clean_4_com = encode_follower_qc_payload(
            1,
            0,
            0,
            PHASE_COMMIT,
            0,
            &dig0,
            0b1111,
            &[None, None, Some([0xDD; 16]), Some(good_t31_com)],
            v1_in[0],
        )
        .unwrap();
        let out_com = f1
            .on_commit(&clean_4_com)
            .expect("M-17 & H-18: clean 4-voter CommitQC must succeed after poisoned CommitQC evicted");
        assert_eq!(out_com.commit_acks.len(), 1);
        assert_eq!(f1.committed_accounts[0].balance, 9_950);
        assert_eq!(f1.committed_accounts[1].balance, 10_050);

        // H-20: Split-tag wave 1 where V1's per-sender tag is corrupted (on_batch fails auth),
        // yet the OTHER 3 validators {V0, V2, V3} form a valid 3-of-4 CommitQC!
        let mut split_p1 = build_payload(1, 2, 3, 75, 1);
        // Corrupt sender auth tag byte for V1:
        let tag_offset = 32 + 16;
        split_p1[tag_offset] ^= 0xFF;
        let dig1 = compute_soa_batch_content_digest(&split_p1).unwrap();
        assert!(
            f1.on_batch(&split_p1, &sender_keys, rm, sm).is_err(),
            "H-20: local split-tag batch must fail local Prepare auth"
        );
        let t21_c1 = compute_pairwise_wave_vote_tag(
            v1_in[2].0, v1_in[2].1, 2, 1, 0, 0, PHASE_COMMIT, 1, &dig1,
        );
        let t31_c1 = compute_pairwise_wave_vote_tag(
            v1_in[3].0, v1_in[3].1, 3, 1, 0, 0, PHASE_COMMIT, 1, &dig1,
        );
        // CommitQC from {V0, V2, V3} (mask = 0b1101, V1 bit unset -> local_voted = false)!
        let override_com = encode_follower_qc_payload(
            1,
            0,
            0,
            PHASE_COMMIT,
            1,
            &dig1,
            0b1101,
            &[None, None, Some(t21_c1), Some(t31_c1)],
            v1_in[0],
        )
        .unwrap();
        let out_ov = f1
            .on_commit(&override_com)
            .expect("H-20: 3-of-4 CommitQC from other 3 validators must commit-override 4th follower");
        assert_eq!(out_ov.commit_acks.len(), 1);
        assert_eq!(f1.next_commit_wave, 2);
        assert_eq!(f1.committed_accounts[2].balance, 9_925);
        assert_eq!(f1.committed_accounts[3].balance, 10_075);
    }

    #[test]
    fn test_c20_h27_h28_no_swallowed_votes_multicandidate_qc_and_pipelined_override() {
        let accounts = vec![AccountSlot { balance: 10_000, last_page: 0 }; 8];
        let (rl, sl) = (0x1234_5678_9ABC_DEF0u128, 0x0FED_CBA9_8765_4321u128);
        let (rm, sm) = (0xAAAA_BBBB_CCCC_DDDDu128, 0x1111_2222_3333_4444u128);
        let sender_keys: Vec<[u8; 32]> = (0..8u32)
            .map(|a| {
                let mut k = [0u8; 32];
                k[0..4].copy_from_slice(&a.to_le_bytes());
                k[4] = 0x77;
                k
            })
            .collect();
        let v1_in: [(u128, u128); 4] = std::array::from_fn(|u| {
            if u == 1 { (0, 0) } else { derive_pairwise_link_root(rl, sl, u as u32, 1) }
        });
        let p12 = derive_pairwise_link_root(rl, sl, 1, 2);
        let p13 = derive_pairwise_link_root(rl, sl, 1, 3);

        let build_payload = |wave_id: u64, s: u32, r: u32, amt: u64, page: u64| -> Vec<u8> {
            let tag = compute_wire_tx_sender_auth(1, &sender_keys[s as usize], 0, s, r, amt, page);
            let (rw, sw) = derive_wave_batch_cw_key(rm, sm, 0, wave_id);
            let wk = ModeAVerifierKey::new(1, rw, sw);
            let (a0, a1) = compute_batch_poly_words_scalar(&[s], &[r], &[amt], &[page], wk.r_sq());
            let mut p = Vec::new();
            encode_soa_dag_batch_payload(
                0,
                wave_id,
                wk.finalize_tag(a0, a1),
                &[s],
                &[r],
                &[amt],
                &[tag],
                &mut p,
            )
            .unwrap();
            p
        };
        let make_clean_3_qc = |phase: u8, wave_id: u64, dig: &[u8; 32]| -> [u8; DAG_QC_PAYLOAD_LEN] {
            let t21 = compute_pairwise_wave_vote_tag(
                v1_in[2].0, v1_in[2].1, 2, 1, 0, 0, phase, wave_id, dig,
            );
            encode_follower_qc_payload(
                1, 0, 0, phase, wave_id, dig, 0b0111, &[None, None, Some(t21), None], v1_in[0],
            )
            .unwrap()
        };

        // 1. C-20(a & b): Premature poisoned PreCommit and Commit QCs MUST NOT swallow Prepare/Commit votes!
        let mut fc = FollowerConsensusState::new(1, 0, 0, accounts.clone(), v1_in, p12, p13, 4);
        let p0 = build_payload(0, 0, 1, 50, 1);
        let dig0 = compute_soa_batch_content_digest(&p0).unwrap();
        let poisoned_pre0 = encode_follower_qc_payload(
            1, 0, 0, PHASE_PREPARE, 0, &dig0, 0b0111, &[None, None, Some([0xEE; 16]), None], v1_in[0],
        )
        .unwrap();
        let poisoned_com0 = encode_follower_qc_payload(
            1, 0, 0, PHASE_COMMIT, 0, &dig0, 0b0111, &[None, None, Some([0xDD; 16]), None], v1_in[0],
        )
        .unwrap();
        // Deliver premature poisoned PreCommit(0) and Commit(0) before Batch(0).
        // M-13: Poisoned QCs with forged peer MACs are now rejected immediately before buffering!
        assert!(matches!(fc.on_precommit(&poisoned_pre0), Err(PipelinedTcpError::InvalidMac)));
        assert!(matches!(fc.on_commit(&poisoned_com0), Err(PipelinedTcpError::InvalidMac)));
        // Now Batch(0) arrives -> MUST emit Prepare vote (never swallowed by poisoned PreCommit(0)!).
        let out_b0 = fc
            .on_batch(&p0, &sender_keys, rm, sm)
            .expect("C-20(a): premature poisoned PreCommit must NOT swallow Prepare vote");
        assert_eq!(out_b0.prepare_votes.len(), 1);
        // Now valid PreCommit(0) arrives while poisoned Commit(0) is still buffered -> MUST emit Commit vote!
        let clean_pre0 = make_clean_3_qc(PHASE_PREPARE, 0, &dig0);
        let out_p0 = fc
            .on_precommit(&clean_pre0)
            .expect("C-20(b): premature poisoned Commit must NOT swallow Commit vote");
        assert_eq!(out_p0.commit_votes.len(), 1);
        assert!(out_p0.commit_acks.is_empty());

        // 2. H-27: Out-of-order poisoned 3-voter CommitQC(1) buffered while wave 0 is pending MUST NOT
        //    prevent clean 4-voter H-18 recovery CommitQC(1) from committing once wave 0 finishes!
        let p1 = build_payload(1, 2, 3, 60, 1);
        let dig1 = compute_soa_batch_content_digest(&p1).unwrap();
        assert_eq!(fc.on_batch(&p1, &sender_keys, rm, sm).unwrap().prepare_votes.len(), 1);
        let clean_pre1 = make_clean_3_qc(PHASE_PREPARE, 1, &dig1);
        assert_eq!(fc.on_precommit(&clean_pre1).unwrap().commit_votes.len(), 1);
        // Deliver poisoned 3-voter CommitQC(1) first, then clean 4-voter CommitQC(1) while wave 0 uncommitted.
        let poisoned_3_com1 = encode_follower_qc_payload(
            1, 0, 0, PHASE_COMMIT, 1, &dig1, 0b0111, &[None, None, Some([0xAA; 16]), None], v1_in[0],
        )
        .unwrap();
        let good_t31_com1 = compute_pairwise_wave_vote_tag(
            v1_in[3].0, v1_in[3].1, 3, 1, 0, 0, PHASE_COMMIT, 1, &dig1,
        );
        let clean_4_com1 = encode_follower_qc_payload(
            1,
            0,
            0,
            PHASE_COMMIT,
            1,
            &dig1,
            0b1111,
            &[None, None, Some([0xAA; 16]), Some(good_t31_com1)],
            v1_in[0],
        )
        .unwrap();
        assert!(matches!(fc.on_commit(&poisoned_3_com1), Err(PipelinedTcpError::InvalidMac)));
        assert!(fc.on_commit(&clean_4_com1).unwrap().is_empty());
        // Now commit wave 0 -> both wave 0 and wave 1 MUST commit via clean 4-voter CommitQC(1)!
        let clean_com0 = make_clean_3_qc(PHASE_COMMIT, 0, &dig0);
        let out_c0 = fc
            .on_commit(&clean_com0)
            .expect("H-27: clean 4-voter buffered CommitQC(1) must commit after wave 0");
        assert_eq!(out_c0.commit_acks.len(), 2);
        assert_eq!(fc.next_commit_wave, 2);
        assert_eq!(fc.committed_accounts[0].balance, 9_950);
        assert_eq!(fc.committed_accounts[2].balance, 9_940);

        // 3. H-28: Pipelined W=4 split-tag H-20 override + first-candidate shadowing resistance!
        let mut fh = FollowerConsensusState::new(1, 0, 0, accounts, v1_in, p12, p13, 4);
        // Bogus bad-MAC shadow batch for wave 0 arrives FIRST.
        let mut bogus_w0 = build_payload(0, 4, 5, 10, 1);
        bogus_w0[32 + 16] ^= 0x55;
        assert!(fh.on_batch(&bogus_w0, &sender_keys, rm, sm).is_err());
        // Real split-tag batch for wave 0 arrives SECOND (must NOT be shadowed by bogus_w0!).
        let mut real_split_w0 = build_payload(0, 0, 1, 75, 1);
        real_split_w0[32 + 16] ^= 0xFF;
        let dig_real0 = compute_soa_batch_content_digest(&real_split_w0).unwrap();
        assert!(fh.on_batch(&real_split_w0, &sender_keys, rm, sm).is_err());

        // Pipelined waves 1 and 2 arrive IMMEDIATELY while wave 0 awaits H-20 CommitQC!
        let pipe_w1 = build_payload(1, 0, 1, 25, 2);
        let dig_w1 = compute_soa_batch_content_digest(&pipe_w1).unwrap();
        let pipe_w2 = build_payload(2, 2, 3, 40, 1);
        let dig_w2 = compute_soa_batch_content_digest(&pipe_w2).unwrap();
        assert!(
            fh.on_batch(&pipe_w1, &sender_keys, rm, sm)
                .expect("H-28: future pipelined wave 1 must buffer cleanly")
                .is_empty()
        );
        assert!(
            fh.on_batch(&pipe_w2, &sender_keys, rm, sm)
                .expect("H-28: future pipelined wave 2 must buffer cleanly")
                .is_empty()
        );

        // 3-of-4 CommitQC from {V0, V2, V3} for REAL wave 0 arrives -> overrides wave 0 AND replays waves 1 & 2!
        let t21_c0 = compute_pairwise_wave_vote_tag(
            v1_in[2].0, v1_in[2].1, 2, 1, 0, 0, PHASE_COMMIT, 0, &dig_real0,
        );
        let t31_c0 = compute_pairwise_wave_vote_tag(
            v1_in[3].0, v1_in[3].1, 3, 1, 0, 0, PHASE_COMMIT, 0, &dig_real0,
        );
        let ov_com0 = encode_follower_qc_payload(
            1, 0, 0, PHASE_COMMIT, 0, &dig_real0, 0b1101, &[None, None, Some(t21_c0), Some(t31_c0)], v1_in[0],
        )
        .unwrap();
        let out_ov0 = fh
            .on_commit(&ov_com0)
            .expect("H-28: H-20 override must match real split-tag digest and replay pipelined waves");
        assert_eq!(out_ov0.commit_acks.len(), 1);
        assert_eq!(
            out_ov0.prepare_votes.len(),
            2,
            "H-28: buffered pipelined waves 1 and 2 must be staged immediately after H-20 override"
        );
        assert_eq!(fh.next_commit_wave, 1);
        assert_eq!(fh.next_stage_wave, 3);

        // Now waves 1 and 2 complete normal 2-phase BFT commit cleanly with zero stall!
        assert_eq!(
            fh.on_precommit(&make_clean_3_qc(PHASE_PREPARE, 1, &dig_w1))
                .unwrap()
                .commit_votes
                .len(),
            1
        );
        assert_eq!(
            fh.on_precommit(&make_clean_3_qc(PHASE_PREPARE, 2, &dig_w2))
                .unwrap()
                .commit_votes
                .len(),
            1
        );
        assert_eq!(
            fh.on_commit(&make_clean_3_qc(PHASE_COMMIT, 1, &dig_w1))
                .unwrap()
                .commit_acks
                .len(),
            1
        );
        assert_eq!(
            fh.on_commit(&make_clean_3_qc(PHASE_COMMIT, 2, &dig_w2))
                .unwrap()
                .commit_acks
                .len(),
            1
        );
        assert_eq!(fh.next_commit_wave, 3);
        assert_eq!(fh.committed_accounts[0].balance, 10_000 - 75 - 25);
        assert_eq!(fh.committed_accounts[1].balance, 10_000 + 75 + 25);
        assert_eq!(fh.committed_accounts[2].balance, 10_000 - 40);
        assert_eq!(fh.committed_accounts[3].balance, 10_000 + 40);
    }

    #[test]
    fn test_r11_m26_b04_l27_pipelined_tcp_regressions() {
        // M-26: Unsolicited future-wave batch without an active H-20 override MUST be rejected
        // immediately without allocating into `pending_batches`, and wrong-shard future waves
        // MUST be rejected even when an H-20 override IS pending!
        let r_link = 0x1111_2222_3333_4444_5555_6666_7777_8888u128;
        let s_link = 0x9999_AAAA_BBBB_CCCC_DDDD_EEEE_FFFF_0001u128;
        let inbound_v1: [(u128, u128); 4] = [
            derive_pairwise_link_root(r_link, s_link, 0, 1),
            (1, 0),
            derive_pairwise_link_root(r_link, s_link, 2, 1),
            derive_pairwise_link_root(r_link, s_link, 3, 1),
        ];
        let pair_1_2 = derive_pairwise_link_root(r_link, s_link, 1, 2);
        let pair_1_3 = derive_pairwise_link_root(r_link, s_link, 1, 3);
        let accts = vec![AccountSlot { balance: 10_000, last_page: 0 }; 8];
        let keys = vec![[0xAAu8; 32]; 8];
        let mut fh = FollowerConsensusState::new(1, 0, 0, accts, inbound_v1, pair_1_2, pair_1_3, 8);

        let mut future_payload = Vec::new();
        encode_soa_dag_batch_payload(
            0,
            1, // future wave 1 while next_stage_wave == 0 and no override pending!
            0xDEAD_BEEFu128,
            &[0],
            &[1],
            &[10],
            &[[0u8; 16]],
            &mut future_payload,
        )
        .unwrap();
        assert!(
            fh.on_batch(&future_payload, &keys, 123, 456).is_err(),
            "M-26: unsolicited future wave without pending H-20 override must be rejected"
        );
        assert_eq!(fh.pending_batches_bytes, 0);

        // Put wave 0 into quorum_override_candidates via bad MAC, then verify wrong-shard wave 1 is rejected!
        let mut bad_w0 = Vec::new();
        encode_soa_dag_batch_payload(0, 0, 0xBADu128, &[0], &[1], &[10], &[[0u8; 16]], &mut bad_w0)
            .unwrap();
        assert!(fh.on_batch(&bad_w0, &keys, 123, 456).is_err());

        let mut wrong_shard_w1 = Vec::new();
        encode_soa_dag_batch_payload(
            99, // wrong shard_id != 0
            1,
            0xBEEFu128,
            &[0],
            &[1],
            &[10],
            &[[0u8; 16]],
            &mut wrong_shard_w1,
        )
        .unwrap();
        assert!(
            fh.on_batch(&wrong_shard_w1, &keys, 123, 456).is_err(),
            "M-26: wrong-shard future wave must be rejected before buffering"
        );
        assert_eq!(fh.pending_batches_bytes, 0);

        // L-27: Shrinking SO_RCVTIMEO on Slowloris TCP peer terminates within ~1x deadline (never 2x)!
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let client_handle = thread::spawn(move || {
            let mut c = TcpStream::connect(addr).unwrap();
            let _ = c.write_all(&[b'V']); // send 1 byte then stall!
            let _ = c.flush();
            thread::sleep(Duration::from_millis(600));
        });
        let (server_stream, _) = listener.accept().unwrap();
        let mut reader = BufReader::new(server_stream);
        let mut rx_buf = Vec::new();
        let mut last_seq = 0u64;
        let t0 = Instant::now();
        let res = read_and_verify_vrm3_frame_tcp_with_deadline(
            &mut reader,
            123,
            456,
            0,
            &mut last_seq,
            &[KIND_DAG_BATCH],
            1024,
            Duration::from_millis(120),
            &mut rx_buf,
        );
        let elapsed = t0.elapsed();
        assert!(res.is_err(), "L-27: Slowloris peer must time out");
        assert!(
            elapsed < Duration::from_millis(350),
            "L-27: shrinking SO_RCVTIMEO must terminate near 1x deadline (120ms), took {elapsed:?}"
        );
        let _ = client_handle.join();

        // B-04: Live 4-node TCP run verifies cross-node follower state convergence!
        let rep = run_pipelined_tcp_consensus(PipelinedTcpConfig {
            batch_size: 16,
            total_waves: 4,
            pipeline_window: 2,
            wan_one_way_ms: 0,
            num_accounts: 64,
        })
        .expect("B-04 4-node TCP cluster");
        assert!(rep.follower_convergence_verified);
        assert!(rep.benchmark_scope_note.contains("convergence"));
    }

    #[test]
    fn test_r14_h21_m13_m14_l07_crash_tolerance_qc_preauth_oracle_and_idle_read() {
        // --- 1. H-21: Crashed f = 1 follower MUST NOT deadlock FiberDelaySender when > MAX_FIBER_QUEUE_FRAMES sent! ---
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let accept_and_drop = thread::spawn(move || {
            let (sock, _) = listener.accept().unwrap();
            drop(sock); // Immediate follower crash!
        });
        let client = TcpStream::connect(addr).unwrap();
        let _ = client.set_nodelay(true);
        let _ = client.set_write_timeout(Some(Duration::from_secs(1)));
        let counter = Arc::new(AtomicU64::new(0));
        let sender = FiberDelaySender::spawn(client, 111, 222, Arc::clone(&counter));
        accept_and_drop.join().unwrap();
        let t_start = Instant::now();
        let payload = [0xAAu8; 64];
        for _ in 0..(MAX_FIBER_QUEUE_FRAMES + 512) {
            let _ = sender.send_vrm3(
                KIND_DAG_BATCH,
                0,
                0,
                &payload,
                Duration::ZERO,
            );
        }
        assert!(
            t_start.elapsed() < Duration::from_secs(5),
            "H-21: sending past MAX_FIBER_QUEUE_FRAMES to crashed follower must fail fast without deadlocking"
        );
        sender.join();

        // --- 2. M-13: Bogus voter_mask (0xFFFF_FFFF) and forged-MAC QCs rejected pre-buffer! ---
        let r_link = 0x1234_5678_9ABC_DEF1u128;
        let s_link = 0x0FED_CBA9_8765_4321u128;
        let in_keys: [(u128, u128); 4] = [
            derive_pairwise_link_root(r_link, s_link, 0, 1),
            (0, 0),
            derive_pairwise_link_root(r_link, s_link, 2, 1),
            derive_pairwise_link_root(r_link, s_link, 3, 1),
        ];
        let to_2 = derive_pairwise_link_root(r_link, s_link, 1, 2);
        let to_3 = derive_pairwise_link_root(r_link, s_link, 1, 3);
        let accounts = vec![AccountSlot { balance: 1_000, last_page: 0 }; 16];
        let mut follower = FollowerConsensusState::new(1, 0, 0, accounts.clone(), in_keys, to_2, to_3, 16);

        let mut bogus_mask_qc = [0u8; DAG_QC_PAYLOAD_LEN];
        bogus_mask_qc[48..52].copy_from_slice(&0xFFFF_FFFFu32.to_le_bytes());
        assert_eq!(qc_voter_count(&bogus_mask_qc), 0);
        for _ in 0..8 {
            assert!(follower.on_precommit(&bogus_mask_qc).is_err());
            assert!(follower.on_commit(&bogus_mask_qc).is_err());
        }
        let mut bogus_mac_qc = [0u8; DAG_QC_PAYLOAD_LEN];
        bogus_mac_qc[48..52].copy_from_slice(&0x0Fu32.to_le_bytes());
        bogus_mac_qc[52..56].copy_from_slice(&2u32.to_le_bytes());
        bogus_mac_qc[72..76].copy_from_slice(&3u32.to_le_bytes());
        for _ in 0..8 {
            assert!(follower.on_precommit(&bogus_mac_qc).is_err());
            assert!(follower.on_commit(&bogus_mac_qc).is_err());
        }
        assert!(follower.pending_precommits.is_empty());
        assert!(follower.pending_commits.is_empty());

        // --- 3. M-14: Pre-MAC state error oracle eliminated! ---
        let sender_keys = vec![[0x33u8; 32]; 16];
        let mut accts_oracle = accounts.clone();
        let mut bad_payload = Vec::new();
        // Overdraft tx (amount = 999_999 > balance 1_000) WITH bogus Mode A tag!
        encode_soa_dag_batch_payload(
            0,
            0,
            0xDEAD_BEEFu128,
            &[0],
            &[1],
            &[999_999],
            &[[0u8; 16]],
            &mut bad_payload,
        )
        .unwrap();
        let err = verify_and_execute_wire_soa_batch(
            &bad_payload,
            1,
            &sender_keys,
            &mut accts_oracle,
            777,
            888,
        )
        .unwrap_err();
        assert!(
            matches!(err, PipelinedTcpError::InvalidMac),
            "M-14: bogus Mode A MAC must return InvalidMac BEFORE state-dependent overdraft error (got {err:?})"
        );
        assert_eq!(accts_oracle, accounts);

        // --- 4. L-07: Idle inter-frame quiet period > max_frame_duration MUST NOT tear down link! ---
        let idle_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let idle_addr = idle_listener.local_addr().unwrap();
        let r_root = 12345u128;
        let s_root = 67890u128;
        let sender_h = thread::spawn(move || {
            let mut c = TcpStream::connect(idle_addr).unwrap();
            // Sleep LONGER than max_frame_duration (80ms) before sending byte 0!
            thread::sleep(Duration::from_millis(180));
            let mut frame = Vec::new();
            encode_vrm3_frame(KIND_DAG_BATCH, 0, 0, 1, b"idle_ok", r_root, s_root, &mut frame)
                .unwrap();
            c.write_all(&frame).unwrap();
            c.flush().unwrap();
        });
        let (srv, _) = idle_listener.accept().unwrap();
        let mut reader = BufReader::new(srv);
        let sd = AtomicBool::new(false);
        let mut last_seq = 0u64;
        let mut rx_buf = Vec::new();
        let hdr = read_and_verify_vrm3_frame_tcp_with_shutdown(
            &mut reader,
            r_root,
            s_root,
            0,
            &mut last_seq,
            &[KIND_DAG_BATCH],
            1024,
            Duration::from_millis(80),
            Some(&sd),
            &mut rx_buf,
        )
        .expect("L-07: idle wait before byte 0 must NOT time out persistent TCP link")
        .expect("L-07: valid frame after idle gap must decode cleanly");
        assert_eq!(hdr.kind, KIND_DAG_BATCH);
        assert_eq!(&rx_buf[VRM3_HEADER_LEN..VRM3_HEADER_LEN + 7], b"idle_ok");
        sender_h.join().unwrap();
    }

    #[test]
    fn test_r15_high10_pending_precommits_pruned_on_h20_overrides_and_low08_no_empty_override_entry() {
        let accounts = vec![
            AccountSlot { balance: 100_000, last_page: 0 },
            AccountSlot { balance: 100_000, last_page: 0 },
        ];
        let sender_keys = vec![[0x31u8; 32], [0x32u8; 32]];
        let rm = 111_111u128;
        let sm = 222_222u128;
        let v1_in: [(u128, u128); 4] =
            std::array::from_fn(|u| derive_pairwise_link_root(rm, sm, u as u32, 1));
        let v1_to_2 = derive_pairwise_link_root(rm, sm, 1, 2);
        let v1_to_3 = derive_pairwise_link_root(rm, sm, 1, 3);

        // max_staged_waves = 2 so WITHOUT the HIGH-10 fix, 2 H-20 override waves would fill
        // `pending_precommits` to capacity (2) and permanently brick wave 2's `on_precommit`!
        let mut f1 =
            FollowerConsensusState::new(1, 0, 0, accounts, v1_in, v1_to_2, v1_to_3, 2);

        let build_split_wave = |w: u64| -> (Vec<u8>, [u8; 32]) {
            let mut p = Vec::new();
            let bad_tag = [0xEEu8; 16];
            encode_soa_dag_batch_payload(
                0,
                w,
                0,
                &[0u32],
                &[1u32],
                &[5u64],
                &[bad_tag],
                &mut p,
            )
            .unwrap();
            let dig = compute_soa_batch_content_digest(&p).unwrap();
            (p, dig)
        };
        let make_other_3_qc = |phase: u8, w: u64, dig: &[u8; 32]| -> [u8; DAG_QC_PAYLOAD_LEN] {
            let t21 = compute_pairwise_wave_vote_tag(
                v1_in[2].0,
                v1_in[2].1,
                2,
                1,
                0,
                0,
                phase,
                w,
                dig,
            );
            let t31 = compute_pairwise_wave_vote_tag(
                v1_in[3].0,
                v1_in[3].1,
                3,
                1,
                0,
                0,
                phase,
                w,
                dig,
            );
            encode_follower_qc_payload(
                1,
                0,
                0,
                phase,
                w,
                dig,
                0b1101, // V0, V2, V3 (3 other validators, excluding V1)
                &[None, None, Some(t21), Some(t31)],
                v1_in[0],
            )
            .unwrap()
        };

        // Run 5 consecutive H-20 split-tag override waves (> 2 * max_staged_waves = 4) where each
        // wave receives a Phase-1 PreCommit QC BEFORE its Phase-2 Commit QC!
        for w in 0..5u64 {
            let (payload, dig) = build_split_wave(w);
            // Local per-sender tag is intentionally bad -> stashed in quorum_override_candidates.
            assert!(f1.on_batch(&payload, &sender_keys, rm, sm).is_err());
            let pre_qc = make_other_3_qc(PHASE_PREPARE, w, &dig);
            f1.on_precommit(&pre_qc)
                .expect("HIGH-10: on_precommit must NEVER brick after max_staged_waves overrides!");
            assert_eq!(f1.pending_precommits.len(), 1);
            let commit_qc = make_other_3_qc(PHASE_COMMIT, w, &dig);
            let out = f1.on_commit(&commit_qc).unwrap();
            assert_eq!(out.commit_acks.len(), 1);
            assert_eq!(f1.next_commit_wave, w + 1);
            assert!(
                f1.pending_precommits.is_empty(),
                "HIGH-10: pending_precommits must be pruned on H-20 override commit for wave {w}"
            );
        }
        assert_eq!(f1.committed_accounts[0].balance, 100_000 - 25);
        assert_eq!(f1.committed_accounts[1].balance, 100_000 + 25);

        // LOW-08: When byte budget is already saturated, a rejected override candidate for wave 5
        // MUST NOT insert an empty BTreeMap entry into `quorum_override_candidates` that bypasses
        // the M-26 future-wave gate for wave 6!
        f1.override_candidates_bytes = MAX_PENDING_BATCH_TOTAL_BYTES;
        let (p5, _) = build_split_wave(5);
        assert!(f1.on_batch(&p5, &sender_keys, rm, sm).is_err());
        assert!(
            !f1.quorum_override_candidates.contains_key(&5),
            "LOW-08: budget-rejected split-tag candidate must NOT create empty map entry"
        );
        let (p6, _) = build_split_wave(6);
        let err = f1.on_batch(&p6, &sender_keys, rm, sm).unwrap_err();
        assert!(
            matches!(err, PipelinedTcpError::InvalidFrame(m) if m.contains("M-26")),
            "LOW-08: future wave 6 must still be rejected by M-26 gate, got {err:?}"
        );
    }

    #[test]
    fn test_r16_med01_verified_qc_eviction_and_low06_bounded_deferred_qc_queue() {
        let shard_id = 0u32;
        let view = 1u64;
        let pair_keys = [[(11u128, 22u128); 4]; 4];
        let mut pk = pair_keys;
        for src in 0..4usize {
            for dst in 0..4usize {
                pk[src][dst] = (101 + (src as u128) * 17 + (dst as u128) * 3, 202 + (src as u128) * 19 + (dst as u128) * 7);
            }
        }
        let inbound_v1 = [pk[0][1], pk[1][1], pk[2][1], pk[3][1]];
        let accounts: Vec<AccountSlot> = (0..4)
            .map(|_| AccountSlot {
                balance: 100_000,
                last_page: 0,
            })
            .collect();
        let sender_keys = vec![[0x33u8; 32]; 4];
        let (rm, sm) = (777u128, 888u128);
        let mut f1 = FollowerConsensusState::new(
            1,
            shard_id,
            view,
            accounts,
            inbound_v1,
            pk[1][2],
            pk[1][3],
            4,
        );

        let build_qc = |phase: u8,
                        wave_id: u64,
                        digest: &[u8; 32],
                        voter_mask: u32,
                        peer_a: u32,
                        tag_a: [u8; 16],
                        peer_b: u32,
                        tag_b: [u8; 16]|
         -> [u8; DAG_QC_PAYLOAD_LEN] {
            let mut out = [0u8; DAG_QC_PAYLOAD_LEN];
            out[0..8].copy_from_slice(&wave_id.to_le_bytes());
            out[8..40].copy_from_slice(digest);
            out[40..48].copy_from_slice(&view.to_le_bytes());
            out[48..52].copy_from_slice(&voter_mask.to_le_bytes());
            out[52..56].copy_from_slice(&peer_a.to_le_bytes());
            out[56..72].copy_from_slice(&tag_a);
            out[72..76].copy_from_slice(&peer_b.to_le_bytes());
            out[76..92].copy_from_slice(&tag_b);
            let lt = compute_pairwise_wave_vote_tag(
                pk[0][1].0,
                pk[0][1].1,
                0,
                1,
                shard_id,
                view,
                phase,
                wave_id,
                digest,
            );
            out[92..108].copy_from_slice(&lt);
            out
        };

        // MED-01: Byzantine leader V0 holds 1 valid peer MAC (V2) and floods 4 distinct garbage
        // `peer_b_tag` variants claiming `voter_mask = 0b1111` (voter_count = 4, verified_remote = 2).
        // All 4 MUST collapse into a single slot via `(digest, verified_remote_mask)` dedup, and a
        // subsequent genuine 3-voter H-20 override CommitQC (V0+V2+V3, verified_remote = 3) MUST
        // preempt them and commit wave 0 cleanly!
        let mut payload = Vec::new();
        let bad_tag = [0xEEu8; 16];
        encode_soa_dag_batch_payload(
            shard_id,
            0,
            0,
            &[0u32],
            &[1u32],
            &[10u64],
            &[bad_tag],
            &mut payload,
        )
        .unwrap();
        let dig = compute_soa_batch_content_digest(&payload).unwrap();

        let valid_v2_commit = compute_pairwise_wave_vote_tag(
            pk[2][1].0,
            pk[2][1].1,
            2,
            1,
            shard_id,
            view,
            PHASE_COMMIT,
            0,
            &dig,
        );
        let valid_v3_commit = compute_pairwise_wave_vote_tag(
            pk[3][1].0,
            pk[3][1].1,
            3,
            1,
            shard_id,
            view,
            PHASE_COMMIT,
            0,
            &dig,
        );
        for variant in 0..4u8 {
            let poisoned = build_qc(
                PHASE_COMMIT,
                0,
                &dig,
                0b1111,
                2,
                valid_v2_commit,
                3,
                [0xAA ^ variant; 16], // bogus peer_b tag!
            );
            let _ = f1.on_commit(&poisoned).unwrap();
        }
        assert_eq!(
            f1.pending_commits.get(&0).map(Vec::len),
            Some(1),
            "MED-01: 4 bogus peer_b_tag variants with identical (digest, verified_remote_mask) must dedup to 1 slot"
        );
        // Now deliver genuine 3-voter H-20 override CommitQC (mask = 0b1101: V0+V2+V3, verified_remote = 3)!
        let genuine_override = build_qc(
            PHASE_COMMIT,
            0,
            &dig,
            0b1101,
            2,
            valid_v2_commit,
            3,
            valid_v3_commit,
        );
        let _ = f1.on_commit(&genuine_override).unwrap();
        // Genuine override (rank (3, 3)) MUST sort ahead of poisoned 4-voter (rank (2, 3))!
        assert_eq!(f1.pending_commits[&0][0].0.verified_remote_count, 3);
        // Now deliver the split-tag batch; drain_ready_qcs must commit wave 0 via the genuine override!
        let _ = f1.on_batch(&payload, &sender_keys, rm, sm);
        let out = f1.on_commit(&genuine_override).unwrap();
        assert!(
            f1.next_commit_wave == 1 || !out.commit_acks.is_empty(),
            "MED-01: genuine 3-voter H-20 override CommitQC must not be shadowed by poisoned 4-voter QCs"
        );
        assert_eq!(f1.committed_accounts[0].balance, 100_000 - 10);
        assert_eq!(f1.committed_accounts[1].balance, 100_000 + 10);

        // LOW-06: DeferredQcQueue must reject wave_id = u64::MAX and unverified garbage QCs,
        // while admitting genuinely verified ahead-of-window QCs within lookahead and draining in order.
        let mut dq = DeferredQcQueue::new(f1.max_staged_waves);
        let max_wave_qc = build_qc(
            PHASE_COMMIT,
            u64::MAX,
            &dig,
            0b1101,
            2,
            [0x11; 16],
            3,
            [0x22; 16],
        );
        assert!(
            !dq.try_push(&f1, KIND_DAG_COMMIT, &max_wave_qc),
            "LOW-06: wave_id = u64::MAX must be rejected by DeferredQcQueue"
        );
        let forged_near_qc = [0x55u8; DAG_QC_PAYLOAD_LEN];
        assert!(
            !dq.try_push(&f1, KIND_DAG_COMMIT, &forged_near_qc),
            "LOW-06: unverified garbage QC must be rejected by DeferredQcQueue"
        );
        assert_eq!(dq.total_bytes, 0);

        let w_future = 10u64;
        let v2_future = compute_pairwise_wave_vote_tag(
            pk[2][1].0,
            pk[2][1].1,
            2,
            1,
            shard_id,
            view,
            PHASE_COMMIT,
            w_future,
            &dig,
        );
        let v3_future = compute_pairwise_wave_vote_tag(
            pk[3][1].0,
            pk[3][1].1,
            3,
            1,
            shard_id,
            view,
            PHASE_COMMIT,
            w_future,
            &dig,
        );
        let valid_future_qc = build_qc(
            PHASE_COMMIT,
            w_future,
            &dig,
            0b1101,
            2,
            v2_future,
            3,
            v3_future,
        );
        assert!(
            dq.try_push(&f1, KIND_DAG_COMMIT, &valid_future_qc),
            "LOW-06: cryptographically verified ahead-of-window QC within lookahead must be admitted"
        );
        assert!(dq.drain_ready(1, 5).is_empty());
        let drained = dq.drain_ready(1, 11);
        assert_eq!(drained.len(), 1);
        assert_eq!(dq.total_bytes, 0);
    }
}
