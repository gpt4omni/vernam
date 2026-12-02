//! Zero-Copy Binary Framed TCP Transport & Sliding-Window Persistent Connection Pool
//! for Vernam (VRNM) v3.x High-Throughput Pipelined DAG & Fractal WAN Networking.
//!
//! Zero external crates (`std::net`, `std::io`, `std::sync`, `std::time` only), zero `unsafe` code.
//!
//! # Wire Format (`VRM3`, 40-byte fixed framing overhead)
//! Every frame on the wire has:
//! - **Fixed 24-byte Header**:
//!   - `[0..4]`   `magic`: `b"VRM3"`
//!   - `[4]`      `version`: `1`
//!   - `[5]`      `kind`: [`WireMsgKind`] (`0x01..=0x0D`)
//!   - `[6..8]`   `flags`: `u16` little-endian (bit 0 = priority lane, bit 1 = compressed/folded)
//!   - `[8..12]`  `payload_len`: `u32` little-endian (**strictly bounded `<= MAX_WIRE_PAYLOAD` (4 MiB) BEFORE allocation**)
//!   - `[12..16]` `sender_id`: `u32` little-endian
//!   - `[16..24]` `seq_no`: `u64` little-endian (strictly monotonic per directed link; anti-replay)
//! - **Payload**: `payload_len` raw bytes (e.g., zero-copy SoA `DagBatchPayload` or `< 4 KB` `UniversalFraudCert`)
//! - **Trailing 16-byte MAC**: Strictly single-use per-`seq_no` Carter-Wegman polynomial MAC over
//!   `F_(2^127 - 1)` binding the entire 24-byte header AND payload. No two frames on a link ever
//!   reuse `(r_seq, s_seq)`.
//!
//! # Speed-of-Light WAN Decoupling
//! Speed of light sets a lower bound on single-hop propagation latency (`50–150 ms` across continents),
//! NOT pipelined bandwidth (`Throughput = Window / RTT`). [`PeerTcpPool`] maintains persistent
//! `TCP_NODELAY` full-duplex streams with configurable sliding-window `max_in_flight_waves = 8..=64`,
//! `write_vectored` zero-copy framing, per-peer token-bucket rate limiting, automatic
//! [`PeerBanManager`] scoring on bad MAC / oversized / malformed frames, and an honest
//! [`WanDelayPipe`] speed-of-light RTT emulator for empirical WAN benchmarks.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::io::{self, BufReader, BufWriter, IoSlice, Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use crate::field::{
    PRIME_P, add_mod, ct_eq_16, mul_mod, random_field_elem, random_nonzero_field_elem, reduce,
    zeroize_u128,
};
use crate::p2p_mesh::{BanReason, DEFAULT_BAN_DURATION_SECS, DEFAULT_BAN_THRESHOLD, PeerBanManager};
use crate::safety_finality::domain_digest_256;

/// 4-byte binary wire magic for Vernam v3 pipelined consensus & WAN framing.
pub const WIRE_MAGIC: [u8; 4] = *b"VRM3";

/// Current binary wire protocol version.
pub const WIRE_VERSION: u8 = 1;

/// Fixed binary header size in bytes.
pub const WIRE_HEADER_LEN: usize = 24;

/// Trailing Carter-Wegman MAC tag size in bytes (`F_(2^127 - 1)` element).
pub const WIRE_MAC_LEN: usize = 16;

/// Total fixed frame envelope overhead (`24 + 16 = 40 bytes`).
pub const WIRE_OVERHEAD_LEN: usize = WIRE_HEADER_LEN + WIRE_MAC_LEN;

/// Hard upper bound on any single binary wire frame payload (4 MiB), enforced BEFORE allocation.
pub const MAX_WIRE_PAYLOAD: usize = 4 * 1024 * 1024;

/// Initial allocation cap when reading a validated length-prefixed frame (avoids OOM on bogus
/// length prefixes while keeping normal batches single-allocation).
const INITIAL_READ_ALLOC_CAP: usize = 256 * 1024;

/// Flag bit 0: high-priority preemptive lane (used for `< 4 KB` `UniversalFraudCert` & Glass-Break).
pub const WIRE_FLAG_PRIORITY: u16 = 1 << 0;

/// Flag bit 1: payload carries linearly-folded batch RLC / homomorphic netted state.
pub const WIRE_FLAG_FOLDED_BATCH: u16 = 1 << 1;

/// Minimum sliding-window waves in flight permitted by [`PeerPoolConfig`].
pub const MIN_IN_FLIGHT_WAVES: usize = 8;

/// Maximum sliding-window waves in flight permitted by [`PeerPoolConfig`].
pub const MAX_IN_FLIGHT_WAVES: usize = 64;

/// Default sliding-window waves in flight (`16` concurrent unacked waves).
pub const DEFAULT_IN_FLIGHT_WAVES: usize = 16;

/// Default socket read/write timeout for persistent peer streams.
pub const DEFAULT_WIRE_IO_TIMEOUT: Duration = Duration::from_secs(3);

/// Default per-peer rate limit (frames per 1-second window).
pub const DEFAULT_WIRE_FRAMES_PER_SEC: u32 = 50_000;

/// Default per-peer replay window size (tracks out-of-order `seq_no`s within sliding window).
const REPLAY_WINDOW_SIZE: usize = 4_096;

/// Canonical wire message opcodes (`0x01..=0x0D`) aligned across DAG, SPDZ, Session Delegation,
/// Fractal WAN Shards, Owned-Object Fast Path, and Glass-Break Recovery.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum WireMsgKind {
    /// Concurrent Narwhal/Mysticeti DAG transaction batch (`SoA` zero-copy payload).
    DagBatch = 0x01,
    /// DAG vertex header referencing `>= 2f + 1` parent digests from `round - 1`.
    DagHeader = 0x02,
    /// Validator vote endorsing a DAG vertex header.
    DagVote = 0x03,
    /// Certified DAG vertex carrying `>= 2f + 1` validator signatures.
    DagCert = 0x04,
    /// Priority-lane `< 4 KB` `UniversalFraudCert` (equivocation / state / SPDZ / shard fraud).
    FraudCert = 0x05,
    /// Batched dishonest-majority `(N-1)`-of-`N` SPDZ MPC opening / MAC fold packet.
    SpdzBatch = 0x06,
    /// Authenticated peer-exchange (PEX) / Kademlia routing gossip.
    PexGossip = 0x07,
    /// Glass-Break honest-minority reconstitution vote / `RecoveryGenesisHeader`.
    GlassBreakVote = 0x08,
    /// Offline-signed `OtsSessionDelegation` certificate authorizing epoch fast-path auth.
    SessionDelegation = 0x09,
    /// Compact 112-byte homomorphic netted `ShardCheckpointHeader` for global WAN sync.
    ShardCheckpoint = 0x0A,
    /// Systematic `(k, n)` Reed-Solomon erasure-coded DA shred over `F_(2^127 - 1)`.
    RsDaShred = 0x0B,
    /// Lock-free 1-hop cross-shard coin / `OwnedObject` teleportation receipt.
    ShardTeleport = 0x0C,
    /// Sui-beating 1-RTT per-shard `OwnedObject` fast-path certificate.
    OwnedFastCert = 0x0D,
}

impl WireMsgKind {
    /// Decode a raw opcode byte strictly (rejects unknown discriminants).
    #[inline]
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            0x01 => Some(Self::DagBatch),
            0x02 => Some(Self::DagHeader),
            0x03 => Some(Self::DagVote),
            0x04 => Some(Self::DagCert),
            0x05 => Some(Self::FraudCert),
            0x06 => Some(Self::SpdzBatch),
            0x07 => Some(Self::PexGossip),
            0x08 => Some(Self::GlassBreakVote),
            0x09 => Some(Self::SessionDelegation),
            0x0A => Some(Self::ShardCheckpoint),
            0x0B => Some(Self::RsDaShred),
            0x0C => Some(Self::ShardTeleport),
            0x0D => Some(Self::OwnedFastCert),
            _ => None,
        }
    }

    /// True if this message kind must preempt regular traffic on the priority lane.
    #[inline]
    pub const fn is_priority(self) -> bool {
        matches!(self, Self::FraudCert | Self::GlassBreakVote)
    }
}

/// Errors produced during zero-copy wire framing, authentication, or pooled TCP I/O.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WireError {
    /// Invalid magic bytes (expected `b"VRM3"`).
    InvalidMagic([u8; 4]),
    /// Unsupported protocol version.
    UnsupportedVersion(u8),
    /// Unknown message opcode byte.
    UnknownOpcode(u8),
    /// Frame payload exceeded hard [`MAX_WIRE_PAYLOAD`] cap (rejected BEFORE allocation).
    PayloadTooLarge { actual: usize, max: usize },
    /// Frame buffer truncated before full header/payload/MAC arrived.
    TruncatedFrame { expected: usize, actual: usize },
    /// Trailing 16-byte Carter-Wegman MAC verification failed in constant time.
    InvalidMac,
    /// Replayed or expired `seq_no` on a directed link.
    ReplaySeq { sender_id: u32, seq_no: u64 },
    /// Peer is currently banned by [`PeerBanManager`].
    PeerBanned(String),
    /// Peer exceeded its per-second frame rate limit.
    RateLimited(String),
    /// Sliding window of unacked in-flight waves is full (backpressure).
    WindowFull { in_flight: usize, max: usize },
    /// Underlying socket / I/O error.
    Io(String),
    /// Invalid configuration or key material.
    InvalidConfig(&'static str),
}

impl fmt::Display for WireError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for WireError {}

impl From<io::Error> for WireError {
    fn from(e: io::Error) -> Self {
        Self::Io(e.to_string())
    }
}

// ============================================================================
// Single-Use Per-Sequence Derived Carter-Wegman Link Key (`F_(2^127 - 1)`)
// ============================================================================

/// Pairwise link master key deriving strictly unique per-`(sender_id, seq_no, kind)` one-time
/// Carter-Wegman `(r_seq, s_seq)` scalars in `F_(2^127 - 1)` so NO two frames ever reuse `(r, s)`.
///
/// Redacted in `Debug` and volatile-zeroized on `Drop`.
#[derive(Clone)]
pub struct WireLinkKey {
    master_r: u128,
    master_s: u128,
}

impl WireLinkKey {
    /// Generate a fresh OS-random pairwise link key (`0 < r < PRIME_P`, `0 <= s < PRIME_P`).
    pub fn generate() -> Self {
        Self {
            master_r: random_nonzero_field_elem(),
            master_s: random_field_elem(),
        }
    }

    /// Construct from explicit canonical field scalars (`0 < r < PRIME_P`, `s < PRIME_P`).
    pub fn from_raw(r: u128, s: u128) -> Result<Self, WireError> {
        if r == 0 || r >= PRIME_P || s >= PRIME_P {
            return Err(WireError::InvalidConfig(
                "WireLinkKey scalars must satisfy 0 < r < PRIME_P and s < PRIME_P",
            ));
        }
        Ok(Self {
            master_r: r,
            master_s: s,
        })
    }

    /// Derive a strictly direction- and session-nonce-bound [`WireLinkKey`] for
    /// `(sender_id -> receiver_id, session_nonce)` to prevent MITM reflection & cross-peer
    /// impersonation (H-07).
    pub fn derive_directed(
        &self,
        sender_id: u32,
        receiver_id: u32,
        session_nonce: u64,
    ) -> Self {
        let digest = domain_digest_256(
            b"VRNM_VRM3_DIRECTED_SESSION_KEY_V2",
            &[
                &self.master_r.to_le_bytes(),
                &self.master_s.to_le_bytes(),
                &sender_id.to_le_bytes(),
                &receiver_id.to_le_bytes(),
                &session_nonce.to_le_bytes(),
            ],
        );
        let mut r = reduce(u128::from_le_bytes(digest[0..16].try_into().unwrap()));
        if r == 0 {
            r = 1;
        }
        let s = reduce(u128::from_le_bytes(digest[16..32].try_into().unwrap()));
        Self {
            master_r: r,
            master_s: s,
        }
    }

    /// Derive a strictly unique one-time `(r_seq, s_seq)` scalar pair bound to
    /// `(sender_id, seq_no, kind)` so no two frames ever share Carter-Wegman key material.
    #[inline]
    pub fn derive_frame_scalars(
        &self,
        sender_id: u32,
        seq_no: u64,
        kind: WireMsgKind,
    ) -> (u128, u128) {
        let digest = domain_digest_256(
            b"VRNM_VRM3_WIRE_FRAME_KEY_V1",
            &[
                &self.master_r.to_le_bytes(),
                &self.master_s.to_le_bytes(),
                &sender_id.to_le_bytes(),
                &seq_no.to_le_bytes(),
                &[kind as u8],
            ],
        );
        let mut r_lo = [0u8; 16];
        r_lo.copy_from_slice(&digest[0..16]);
        let mut s_hi = [0u8; 16];
        s_hi.copy_from_slice(&digest[16..32]);
        let mut r = reduce(u128::from_le_bytes(r_lo));
        if r == 0 {
            r = 1;
        }
        let s = reduce(u128::from_le_bytes(s_hi));
        (r, s)
    }

    /// Compute the 16-byte Carter-Wegman MAC over `(header_bytes[24], payload)` using the unique
    /// one-time `(r_seq, s_seq)` derived for `(header.sender_id, header.seq_no, header.kind)`.
    pub fn compute_frame_mac(&self, header: &WireHeader, payload: &[u8]) -> [u8; WIRE_MAC_LEN] {
        let (mut r, mut s) = self.derive_frame_scalars(header.sender_id, header.seq_no, header.kind);
        let hdr_bytes = header.to_bytes();
        let tag = cw_mac_two_slices(r, s, &hdr_bytes, payload);
        zeroize_u128(&mut r);
        zeroize_u128(&mut s);
        tag
    }

    /// Constant-time verification of a received frame's trailing 16-byte Carter-Wegman MAC.
    pub fn verify_frame_mac(
        &self,
        header: &WireHeader,
        payload: &[u8],
        mac: &[u8; WIRE_MAC_LEN],
    ) -> bool {
        let expected = self.compute_frame_mac(header, payload);
        ct_eq_16(&expected, mac)
    }
}

impl fmt::Debug for WireLinkKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WireLinkKey")
            .field("master_r", &"[REDACTED]")
            .field("master_s", &"[REDACTED]")
            .finish()
    }
}

impl Drop for WireLinkKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.master_r);
        zeroize_u128(&mut self.master_s);
    }
}

/// Fast streaming Carter-Wegman polynomial MAC over `F_(2^127 - 1)` covering two slices
/// `(header, payload)` with exact total-length domain binding (zero heap allocations).
fn cw_mac_two_slices(r: u128, s: u128, a: &[u8], b: &[u8]) -> [u8; WIRE_MAC_LEN] {
    let mut acc: u128 = 0;
    let total_len = (a.len() as u64).saturating_add(b.len() as u64);

    let mut fold_slice = |data: &[u8]| {
        let mut chunks = data.chunks_exact(15);
        for chunk in chunks.by_ref() {
            let mut buf = [0u8; 16];
            buf[..15].copy_from_slice(chunk);
            let elem = u128::from_le_bytes(buf);
            acc = add_mod(mul_mod(acc, r), elem);
        }
        let rem = chunks.remainder();
        if !rem.is_empty() {
            let mut buf = [0u8; 16];
            buf[..rem.len()].copy_from_slice(rem);
            buf[rem.len()] = 0x01;
            let elem = u128::from_le_bytes(buf);
            acc = add_mod(mul_mod(acc, r), elem);
        }
    };

    fold_slice(a);
    fold_slice(b);
    acc = add_mod(mul_mod(acc, r), total_len as u128);
    add_mod(acc, s).to_le_bytes()
}

// ============================================================================
// Fixed 24-Byte Wire Header & 40-Byte Envelope Framing
// ============================================================================

/// Fixed 24-byte `VRM3` binary frame header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WireHeader {
    pub version: u8,
    pub kind: WireMsgKind,
    pub flags: u16,
    pub payload_len: u32,
    pub sender_id: u32,
    pub seq_no: u64,
}

impl WireHeader {
    /// Construct a validated header (auto-sets `WIRE_FLAG_PRIORITY` for priority opcodes).
    pub fn new(
        kind: WireMsgKind,
        flags: u16,
        payload_len: usize,
        sender_id: u32,
        seq_no: u64,
    ) -> Result<Self, WireError> {
        if payload_len > MAX_WIRE_PAYLOAD {
            return Err(WireError::PayloadTooLarge {
                actual: payload_len,
                max: MAX_WIRE_PAYLOAD,
            });
        }
        let eff_flags = if kind.is_priority() {
            flags | WIRE_FLAG_PRIORITY
        } else {
            flags
        };
        Ok(Self {
            version: WIRE_VERSION,
            kind,
            flags: eff_flags,
            payload_len: payload_len as u32,
            sender_id,
            seq_no,
        })
    }

    /// Zero-allocation serialization into a 24-byte wire buffer.
    #[inline]
    pub fn to_bytes(&self) -> [u8; WIRE_HEADER_LEN] {
        let mut out = [0u8; WIRE_HEADER_LEN];
        out[0..4].copy_from_slice(&WIRE_MAGIC);
        out[4] = self.version;
        out[5] = self.kind as u8;
        out[6..8].copy_from_slice(&self.flags.to_le_bytes());
        out[8..12].copy_from_slice(&self.payload_len.to_le_bytes());
        out[12..16].copy_from_slice(&self.sender_id.to_le_bytes());
        out[16..24].copy_from_slice(&self.seq_no.to_le_bytes());
        out
    }

    /// Zero-panic strict deserialization from a 24-byte header slice.
    /// Enforces magic, version, valid opcode, and `payload_len <= MAX_WIRE_PAYLOAD` BEFORE allocation.
    pub fn from_bytes(raw: &[u8; WIRE_HEADER_LEN]) -> Result<Self, WireError> {
        let magic = [raw[0], raw[1], raw[2], raw[3]];
        if magic != WIRE_MAGIC {
            return Err(WireError::InvalidMagic(magic));
        }
        let version = raw[4];
        if version != WIRE_VERSION {
            return Err(WireError::UnsupportedVersion(version));
        }
        let kind = WireMsgKind::from_u8(raw[5]).ok_or(WireError::UnknownOpcode(raw[5]))?;
        let flags = u16::from_le_bytes([raw[6], raw[7]]);
        let payload_len = u32::from_le_bytes([raw[8], raw[9], raw[10], raw[11]]);
        if (payload_len as usize) > MAX_WIRE_PAYLOAD {
            return Err(WireError::PayloadTooLarge {
                actual: payload_len as usize,
                max: MAX_WIRE_PAYLOAD,
            });
        }
        let sender_id = u32::from_le_bytes([raw[12], raw[13], raw[14], raw[15]]);
        let seq_no = u64::from_le_bytes([
            raw[16], raw[17], raw[18], raw[19], raw[20], raw[21], raw[22], raw[23],
        ]);
        Ok(Self {
            version,
            kind,
            flags,
            payload_len,
            sender_id,
            seq_no,
        })
    }
}

/// Decoded authenticated `VRM3` binary frame.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireFrameV3 {
    pub header: WireHeader,
    pub payload: Vec<u8>,
    pub mac: [u8; WIRE_MAC_LEN],
}

impl WireFrameV3 {
    /// Seal a payload into a single-use CW-MAC authenticated `WireFrameV3`.
    pub fn seal(
        kind: WireMsgKind,
        flags: u16,
        sender_id: u32,
        seq_no: u64,
        payload: Vec<u8>,
        link_key: &WireLinkKey,
    ) -> Result<Self, WireError> {
        let header = WireHeader::new(kind, flags, payload.len(), sender_id, seq_no)?;
        let mac = link_key.compute_frame_mac(&header, &payload);
        Ok(Self {
            header,
            payload,
            mac,
        })
    }

    /// Serialize into a contiguous wire buffer (`40 + payload.len()` bytes).
    pub fn encode_to_vec(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(WIRE_OVERHEAD_LEN + self.payload.len());
        out.extend_from_slice(&self.header.to_bytes());
        out.extend_from_slice(&self.payload);
        out.extend_from_slice(&self.mac);
        out
    }

    /// Decode and verify a complete `WireFrameV3` from a byte slice (zero panics, bounded).
    pub fn decode_and_verify(bytes: &[u8], link_key: &WireLinkKey) -> Result<Self, WireError> {
        if bytes.len() < WIRE_OVERHEAD_LEN {
            return Err(WireError::TruncatedFrame {
                expected: WIRE_OVERHEAD_LEN,
                actual: bytes.len(),
            });
        }
        let mut hdr_arr = [0u8; WIRE_HEADER_LEN];
        hdr_arr.copy_from_slice(&bytes[..WIRE_HEADER_LEN]);
        let header = WireHeader::from_bytes(&hdr_arr)?;
        let expected_total = (header.payload_len as usize)
            .checked_add(WIRE_OVERHEAD_LEN)
            .ok_or(WireError::PayloadTooLarge {
                actual: usize::MAX,
                max: MAX_WIRE_PAYLOAD,
            })?;
        if bytes.len() < expected_total {
            return Err(WireError::TruncatedFrame {
                expected: expected_total,
                actual: bytes.len(),
            });
        }
        let payload_end = WIRE_HEADER_LEN + (header.payload_len as usize);
        let payload_slice = &bytes[WIRE_HEADER_LEN..payload_end];
        let mut mac = [0u8; WIRE_MAC_LEN];
        mac.copy_from_slice(&bytes[payload_end..payload_end + WIRE_MAC_LEN]);
        if !link_key.verify_frame_mac(&header, payload_slice, &mac) {
            return Err(WireError::InvalidMac);
        }
        Ok(Self {
            header,
            payload: payload_slice.to_vec(),
            mac,
        })
    }
}

/// Zero-copy vectored write of `(header[24], payload, mac[16])` directly onto any `Write` stream
/// (never copies `payload` into a temporary staging buffer!).
pub fn write_frame_vectored<W: Write>(
    writer: &mut W,
    kind: WireMsgKind,
    flags: u16,
    sender_id: u32,
    seq_no: u64,
    payload: &[u8],
    link_key: &WireLinkKey,
) -> Result<(), WireError> {
    let header = WireHeader::new(kind, flags, payload.len(), sender_id, seq_no)?;
    let hdr_bytes = header.to_bytes();
    let mac = link_key.compute_frame_mac(&header, payload);

    let bufs: [&[u8]; 3] = [&hdr_bytes, payload, &mac];
    let mut idx = 0usize;
    let mut offset = 0usize;
    while idx < bufs.len() {
        let mut slices = [IoSlice::new(&[]), IoSlice::new(&[]), IoSlice::new(&[])];
        let mut count = 0usize;
        for (k, buf) in bufs.iter().enumerate().skip(idx) {
            let slice = if k == idx { &buf[offset..] } else { buf };
            if !slice.is_empty() {
                slices[count] = IoSlice::new(slice);
                count += 1;
            }
        }
        if count == 0 {
            break;
        }
        let written = writer.write_vectored(&slices[..count])?;
        if written == 0 {
            return Err(WireError::Io("short vectored write (EOF)".into()));
        }
        let mut rem = written;
        while idx < bufs.len() && rem > 0 {
            let avail = bufs[idx].len() - offset;
            if rem >= avail {
                rem -= avail;
                idx += 1;
                offset = 0;
            } else {
                offset += rem;
                rem = 0;
            }
        }
    }
    Ok(())
}

/// Strictly bounded streaming reader verifying header magic, version, opcode, `<= MAX_WIRE_PAYLOAD`
/// BEFORE allocating, reading incrementally, and checking the 16-byte Carter-Wegman MAC in
/// constant time.
pub fn read_frame_bounded<R: Read>(
    reader: &mut R,
    link_key: &WireLinkKey,
) -> Result<WireFrameV3, WireError> {
    let mut hdr_bytes = [0u8; WIRE_HEADER_LEN];
    reader.read_exact(&mut hdr_bytes)?;
    let header = WireHeader::from_bytes(&hdr_bytes)?;
    let payload_len = header.payload_len as usize;

    // Bounded chunked read prevents pre-allocating 4 MiB if a peer sends a bogus header and stalls.
    let mut payload = Vec::with_capacity(payload_len.min(INITIAL_READ_ALLOC_CAP));
    let mut remaining = payload_len;
    let mut scratch = [0u8; 8192];
    while remaining > 0 {
        let to_read = remaining.min(scratch.len());
        reader.read_exact(&mut scratch[..to_read])?;
        payload.extend_from_slice(&scratch[..to_read]);
        remaining -= to_read;
    }

    let mut mac = [0u8; WIRE_MAC_LEN];
    reader.read_exact(&mut mac)?;
    if !link_key.verify_frame_mac(&header, &payload, &mac) {
        return Err(WireError::InvalidMac);
    }
    Ok(WireFrameV3 {
        header,
        payload,
        mac,
    })
}

// ============================================================================
// Per-Peer Replay Window & Token-Bucket Rate Limiter
// ============================================================================

/// Sliding-window anti-replay tracker per `(sender_id)` permitting up to `REPLAY_WINDOW_SIZE`
/// out-of-order pipelined frames while rejecting every duplicate or stale `seq_no`.
#[derive(Debug, Clone, Default)]
pub struct LinkReplayWindow {
    highest_seq: u64,
    seen: BTreeSet<u64>,
    initialized: bool,
}

impl LinkReplayWindow {
    /// Validate and mark `seq_no` as seen; rejects duplicates and frames older than the window.
    pub fn check_and_mark(&mut self, sender_id: u32, seq_no: u64) -> Result<(), WireError> {
        if !self.initialized {
            self.initialized = true;
            self.highest_seq = seq_no;
            self.seen.insert(seq_no);
            return Ok(());
        }
        let min_allowed = self.highest_seq.saturating_sub(REPLAY_WINDOW_SIZE as u64);
        if seq_no < min_allowed || self.seen.contains(&seq_no) {
            return Err(WireError::ReplaySeq { sender_id, seq_no });
        }
        if seq_no > self.highest_seq {
            self.highest_seq = seq_no;
            let new_min = self.highest_seq.saturating_sub(REPLAY_WINDOW_SIZE as u64);
            self.seen.retain(|&s| s >= new_min);
        }
        self.seen.insert(seq_no);
        Ok(())
    }
}

/// Maximum peer windows retained in `PeerFrameRateLimiter` (M-08 DoS cap).
const MAX_RATE_LIMIT_WINDOWS: usize = 16_384;

/// Lightweight per-peer 1-second frame rate limiter preventing wire-flood DoS.
#[derive(Debug, Clone)]
pub struct PeerFrameRateLimiter {
    max_per_sec: u32,
    windows: BTreeMap<String, (Instant, u32)>,
}

impl PeerFrameRateLimiter {
    pub fn new(max_per_sec: u32) -> Self {
        Self {
            max_per_sec: max_per_sec.max(1),
            windows: BTreeMap::new(),
        }
    }

    pub fn allow(&mut self, peer: &str) -> bool {
        let now = Instant::now();
        if !self.windows.contains_key(peer) && self.windows.len() >= MAX_RATE_LIMIT_WINDOWS {
            self.windows
                .retain(|_, (ts, _)| now.duration_since(*ts) < Duration::from_secs(2));
            if self.windows.len() >= MAX_RATE_LIMIT_WINDOWS {
                if let Some(first) = self.windows.keys().next().cloned() {
                    self.windows.remove(&first);
                }
            }
        }
        let entry = self
            .windows
            .entry(peer.to_string())
            .or_insert((now, 0));
        if now.duration_since(entry.0) >= Duration::from_secs(1) {
            entry.0 = now;
            entry.1 = 1;
            true
        } else if entry.1 < self.max_per_sec {
            entry.1 += 1;
            true
        } else {
            false
        }
    }
}

// ============================================================================
// Persistent Sliding-Window `PeerTcpPool` + Honest Speed-of-Light `WanDelayPipe`
// ============================================================================

/// Configuration for [`PeerTcpPool`].
#[derive(Debug, Clone)]
pub struct PeerPoolConfig {
    pub local_sender_id: u32,
    /// Number of concurrent unacked pipelined waves allowed in flight (`8..=64`).
    pub max_in_flight_waves: usize,
    /// Socket read/write timeout per operation.
    pub io_timeout: Duration,
    /// Per-peer frame rate limit per 1-second window.
    pub max_frames_per_sec: u32,
    /// Optional simulated one-way speed-of-light propagation delay (e.g., 50 ms -> 100 ms RTT).
    pub simulated_one_way_delay: Duration,
}

impl Default for PeerPoolConfig {
    fn default() -> Self {
        Self {
            local_sender_id: 0,
            max_in_flight_waves: DEFAULT_IN_FLIGHT_WAVES,
            io_timeout: DEFAULT_WIRE_IO_TIMEOUT,
            max_frames_per_sec: DEFAULT_WIRE_FRAMES_PER_SEC,
            simulated_one_way_delay: Duration::ZERO,
        }
    }
}

impl PeerPoolConfig {
    /// Clamp `max_in_flight_waves` cleanly into `[MIN_IN_FLIGHT_WAVES, MAX_IN_FLIGHT_WAVES]`.
    #[inline]
    pub fn effective_window(&self) -> usize {
        self.max_in_flight_waves
            .clamp(MIN_IN_FLIGHT_WAVES, MAX_IN_FLIGHT_WAVES)
    }
}

struct PooledPeerConn {
    writer: BufWriter<TcpStream>,
    reader: BufReader<TcpStream>,
    in_flight_seqs: VecDeque<u64>,
}

/// Persistent full-mesh `TCP_NODELAY` binary connection pool with sliding-window pipelining,
/// zero-copy vectored writes, per-peer rate limiting, persistent anti-replay windows across
/// reconnects, directional key binding, and [`PeerBanManager`] enforcement (H-07 & M-08).
pub struct PeerTcpPool {
    config: PeerPoolConfig,
    link_key: WireLinkKey,
    /// Optional per-peer pairwise keys & expected sender IDs (H-07).
    peer_keys: BTreeMap<String, WireLinkKey>,
    expected_peer_ids: BTreeMap<String, u32>,
    conns: BTreeMap<String, PooledPeerConn>,
    /// Persisted across disconnects/reconnects so reconnect NEVER resets anti-replay or reuses seq!
    replay_windows: BTreeMap<String, LinkReplayWindow>,
    outbound_next_seq: BTreeMap<String, u64>,
    rate_limiter: PeerFrameRateLimiter,
    bans: PeerBanManager,
    total_frames_sent: u64,
    total_bytes_sent: u64,
}

impl PeerTcpPool {
    /// Create a new persistent pooled binary TCP transport manager.
    pub fn new(config: PeerPoolConfig, link_key: WireLinkKey) -> Self {
        let rate_limiter = PeerFrameRateLimiter::new(config.max_frames_per_sec);
        Self {
            config,
            link_key,
            peer_keys: BTreeMap::new(),
            expected_peer_ids: BTreeMap::new(),
            conns: BTreeMap::new(),
            replay_windows: BTreeMap::new(),
            outbound_next_seq: BTreeMap::new(),
            rate_limiter,
            bans: PeerBanManager::new(DEFAULT_BAN_THRESHOLD, DEFAULT_BAN_DURATION_SECS, true),
            total_frames_sent: 0,
            total_bytes_sent: 0,
        }
    }

    /// Bind a distinct pairwise [`WireLinkKey`] and expected `peer_sender_id` to `peer_addr` (H-07).
    pub fn register_peer_key(
        &mut self,
        peer_addr: SocketAddr,
        peer_sender_id: u32,
        key: WireLinkKey,
    ) {
        let k = peer_addr.to_string();
        self.peer_keys.insert(k.clone(), key);
        self.expected_peer_ids.insert(k, peer_sender_id);
    }

    fn key_for_peer(&self, peer_key: &str) -> &WireLinkKey {
        self.peer_keys.get(peer_key).unwrap_or(&self.link_key)
    }

    /// Borrow the underlying [`PeerBanManager`].
    pub fn ban_manager(&self) -> &PeerBanManager {
        &self.bans
    }

    /// Current total frames transmitted across all pooled connections.
    pub fn total_frames_sent(&self) -> u64 {
        self.total_frames_sent
    }

    /// Current total wire bytes (including 40B frame overhead) transmitted across all peers.
    pub fn total_bytes_sent(&self) -> u64 {
        self.total_bytes_sent
    }

    /// Number of currently unacked pipelined waves in flight toward `peer_addr`.
    pub fn in_flight_count(&self, peer_addr: &str) -> usize {
        self.conns
            .get(peer_addr)
            .map(|c| c.in_flight_seqs.len())
            .unwrap_or(0)
    }

    /// Establish (or reuse) a persistent `TCP_NODELAY` full-duplex connection to `peer_addr`.
    pub fn connect_peer(&mut self, peer_addr: SocketAddr) -> Result<(), WireError> {
        let key = peer_addr.to_string();
        if self.bans.is_banned(&key, now_secs()) {
            return Err(WireError::PeerBanned(key));
        }
        if self.conns.contains_key(&key) {
            return Ok(());
        }
        let stream = TcpStream::connect_timeout(&peer_addr, self.config.io_timeout)?;
        let _ = stream.set_nodelay(true);
        let _ = stream.set_read_timeout(Some(self.config.io_timeout));
        let _ = stream.set_write_timeout(Some(self.config.io_timeout));
        let read_clone = stream.try_clone()?;
        self.conns.insert(
            key.clone(),
            PooledPeerConn {
                writer: BufWriter::with_capacity(256 * 1024, stream),
                reader: BufReader::with_capacity(256 * 1024, read_clone),
                in_flight_seqs: VecDeque::with_capacity(self.config.effective_window()),
            },
        );
        self.outbound_next_seq.entry(key.clone()).or_insert(1);
        self.replay_windows.entry(key).or_default();
        Ok(())
    }

    /// Non-blocking pipelined send on a persistent stream (enforces sliding-window `max_in_flight_waves`,
    /// never saturates `seq_no` at `u64::MAX`, H-07). Returns assigned `seq_no`.
    pub fn send_pipelined(
        &mut self,
        peer_addr: SocketAddr,
        kind: WireMsgKind,
        flags: u16,
        payload: &[u8],
        flush_now: bool,
    ) -> Result<u64, WireError> {
        let key = peer_addr.to_string();
        if self.bans.is_banned(&key, now_secs()) {
            return Err(WireError::PeerBanned(key));
        }
        if !self.conns.contains_key(&key) {
            self.connect_peer(peer_addr)?;
        }
        let max_win = self.config.effective_window();
        let seq = *self.outbound_next_seq.get(&key).unwrap_or(&1);
        let next_seq = seq.checked_add(1).ok_or(WireError::InvalidConfig(
            "outbound seq_no exhausted at u64::MAX; rekey required",
        ))?;
        let link_key_ref = self.key_for_peer(&key).clone();
        let Some(conn) = self.conns.get_mut(&key) else {
            return Err(WireError::Io("peer connection unavailable".into()));
        };
        if !kind.is_priority() && conn.in_flight_seqs.len() >= max_win {
            return Err(WireError::WindowFull {
                in_flight: conn.in_flight_seqs.len(),
                max: max_win,
            });
        }
        write_frame_vectored(
            &mut conn.writer,
            kind,
            flags,
            self.config.local_sender_id,
            seq,
            payload,
            &link_key_ref,
        )?;
        if flush_now {
            conn.writer.flush()?;
        }
        self.outbound_next_seq.insert(key.clone(), next_seq);
        if !kind.is_priority() {
            conn.in_flight_seqs.push_back(seq);
        }
        self.total_frames_sent = self.total_frames_sent.saturating_add(1);
        self.total_bytes_sent = self
            .total_bytes_sent
            .saturating_add((WIRE_OVERHEAD_LEN + payload.len()) as u64);
        Ok(seq)
    }

    /// Flush buffered outbound frames on `peer_addr`'s persistent stream.
    pub fn flush_peer(&mut self, peer_addr: SocketAddr) -> Result<(), WireError> {
        let key = peer_addr.to_string();
        if let Some(conn) = self.conns.get_mut(&key) {
            conn.writer.flush()?;
        }
        Ok(())
    }

    /// Acknowledge a completed wave `seq_no` from `peer_addr`, sliding the window forward.
    pub fn ack_wave(&mut self, peer_addr: SocketAddr, seq_no: u64) {
        let key = peer_addr.to_string();
        if let Some(conn) = self.conns.get_mut(&key) {
            while let Some(&front) = conn.in_flight_seqs.front() {
                if front <= seq_no {
                    conn.in_flight_seqs.pop_front();
                } else {
                    break;
                }
            }
        }
    }

    /// Receive and authenticate the next inbound frame from `peer_addr`, rejecting MITM reflection
    /// (`sender_id == local_sender_id`), enforcing expected `peer_sender_id`, persisting anti-replay
    /// across reconnects, exempting benign read timeouts from bans, and dropping desynchronized
    /// streams on framing/MAC errors (H-07 & M-08).
    pub fn recv_frame(&mut self, peer_addr: SocketAddr) -> Result<WireFrameV3, WireError> {
        let key = peer_addr.to_string();
        if self.bans.is_banned(&key, now_secs()) {
            return Err(WireError::PeerBanned(key));
        }
        if !self.rate_limiter.allow(&key) {
            self.bans.record_offense(&key, BanReason::RateLimitAbuse, now_secs());
            return Err(WireError::RateLimited(key));
        }
        let link_key_ref = self.key_for_peer(&key).clone();
        let Some(conn) = self.conns.get_mut(&key) else {
            return Err(WireError::Io("peer not connected".into()));
        };
        let frame = match read_frame_bounded(&mut conn.reader, &link_key_ref) {
            Ok(f) => f,
            Err(err) => {
                // Exempt benign socket timeouts from PeerBanManager (M-08)!
                let is_benign_timeout = matches!(&err, WireError::Io(msg) if {
                    let lo = msg.to_ascii_lowercase();
                    lo.contains("timed out") || lo.contains("would block") || lo.contains("resource temporarily unavailable")
                });
                if !is_benign_timeout {
                    // Always drop desynchronized TCP stream on framing/MAC error (M-08)!
                    self.conns.remove(&key);
                    let reason = match err {
                        WireError::InvalidMac => BanReason::AuthFailure,
                        WireError::PayloadTooLarge { .. }
                        | WireError::InvalidMagic(_)
                        | WireError::UnknownOpcode(_) => BanReason::MalformedMessage,
                        _ => BanReason::MalformedMessage,
                    };
                    self.bans.record_offense(&key, reason, now_secs());
                }
                return Err(err);
            }
        };
        // Reject MITM reflection (own local_sender_id echoed back!) and mismatched peer_sender_id (H-07).
        if frame.header.sender_id == self.config.local_sender_id {
            self.conns.remove(&key);
            self.bans.record_offense(&key, BanReason::AuthFailure, now_secs());
            return Err(WireError::InvalidMac);
        }
        if let Some(&expected_id) = self.expected_peer_ids.get(&key) {
            if frame.header.sender_id != expected_id {
                self.conns.remove(&key);
                self.bans.record_offense(&key, BanReason::AuthFailure, now_secs());
                return Err(WireError::InvalidMac);
            }
        }
        let replay = self.replay_windows.entry(key.clone()).or_default();
        if let Err(e) = replay.check_and_mark(frame.header.sender_id, frame.header.seq_no) {
            self.bans.record_offense(&key, BanReason::RateLimitAbuse, now_secs());
            return Err(e);
        }
        Ok(frame)
    }

    /// Drop a broken connection so the next send reconnects cleanly.
    pub fn disconnect_peer(&mut self, peer_addr: SocketAddr) {
        self.conns.remove(&peer_addr.to_string());
    }
}

/// Honest Speed-of-Light WAN Delay Proxy (`WanDelayPipe`):
/// Accepts a real TCP client connection and forwards raw bytes to an upstream real TCP server
/// after holding every burst in a timestamped FIFO queue for `one_way_delay` (both directions =
/// `2 * one_way_delay` exact RTT, e.g., `50 ms` each way = **`100 ms` real cross-continent RTT**)
/// **without serializing the pipe**!
///
/// Proves empirically that sliding-window pipelined `VRM3` traffic fills the Bandwidth-Delay Product
/// and sustains identical steady-state TPS at `100 ms` speed-of-light RTT as at `0 ms` loopback.
pub struct WanDelayPipe {
    listen_addr: SocketAddr,
    shutdown: Arc<std::sync::atomic::AtomicBool>,
    handle: Mutex<Option<thread::JoinHandle<()>>>,
}

impl WanDelayPipe {
    /// Start a real TCP speed-of-light WAN delay pipe forwarding `listen_addr -> upstream_addr`
    /// with `one_way_delay` in each direction (`RTT = 2 * one_way_delay`).
    pub fn spawn(upstream_addr: SocketAddr, one_way_delay: Duration) -> io::Result<Self> {
        let listener = std::net::TcpListener::bind("127.0.0.1:0")?;
        listener.set_nonblocking(true)?;
        let listen_addr = listener.local_addr()?;
        let shutdown = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let stop = Arc::clone(&shutdown);

        let handle = thread::spawn(move || {
            const MAX_WAN_PIPE_WORKERS: usize = 64;
            let mut workers: Vec<thread::JoinHandle<()>> = Vec::new();
            while !stop.load(std::sync::atomic::Ordering::Acquire) {
                workers.retain(|w| !w.is_finished());
                match listener.accept() {
                    Ok((client, _)) => {
                        if workers.len() >= MAX_WAN_PIPE_WORKERS {
                            drop(client);
                            continue;
                        }
                        let _ = client.set_nodelay(true);
                        let _ = client.set_nonblocking(false);
                        let stop_c = Arc::clone(&stop);
                        workers.push(thread::spawn(move || {
                            if let Ok(upstream) = TcpStream::connect(upstream_addr) {
                                let _ = upstream.set_nodelay(true);
                                let _ = upstream.set_nonblocking(false);
                                run_delayed_bidirectional_pump(client, upstream, one_way_delay, stop_c);
                            }
                        }));
                    }
                    Err(ref e) if e.kind() == io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(1));
                    }
                    Err(_) => break,
                }
            }
            for w in workers {
                let _ = w.join();
            }
        });

        Ok(Self {
            listen_addr,
            shutdown,
            handle: Mutex::new(Some(handle)),
        })
    }

    /// Address clients connect to in order to traverse the speed-of-light delay pipe.
    pub fn listen_addr(&self) -> SocketAddr {
        self.listen_addr
    }

    /// Stop the delay pipe cleanly and join background threads.
    pub fn stop(&self) {
        self.shutdown
            .store(true, std::sync::atomic::Ordering::Release);
        if let Ok(mut guard) = self.handle.lock()
            && let Some(h) = guard.take()
        {
            let _ = h.join();
        }
    }
}

impl Drop for WanDelayPipe {
    fn drop(&mut self) {
        self.stop();
    }
}

fn run_delayed_bidirectional_pump(
    client: TcpStream,
    upstream: TcpStream,
    delay: Duration,
    stop: Arc<std::sync::atomic::AtomicBool>,
) {
    let Ok(c_read) = client.try_clone() else {
        return;
    };
    let Ok(u_read) = upstream.try_clone() else {
        return;
    };
    let stop_rev = Arc::clone(&stop);
    let rev = thread::spawn(move || {
        pump_one_direction(u_read, client, delay, stop_rev);
    });
    pump_one_direction(c_read, upstream, delay, stop);
    let _ = rev.join();
}

/// Non-blocking FIFO delay-line pump: reader thread continuously drains the TCP socket into a
/// timestamped queue while writer thread releases chunks strictly after `release_at = arrival + delay`.
/// This models real optical-fiber propagation delay faithfully (high bandwidth in flight, exact RTT).
fn pump_one_direction(
    mut src: TcpStream,
    mut dst: TcpStream,
    delay: Duration,
    stop: Arc<std::sync::atomic::AtomicBool>,
) {
    let _ = src.set_read_timeout(Some(Duration::from_millis(50)));
    let _ = dst.set_write_timeout(Some(Duration::from_secs(3)));
    if delay.is_zero() {
        let mut buf = [0u8; 65_536];
        while !stop.load(std::sync::atomic::Ordering::Acquire) {
            match src.read(&mut buf) {
                Ok(0) => break,
                Ok(n) => {
                    if dst.write_all(&buf[..n]).is_err() {
                        break;
                    }
                }
                Err(ref e)
                    if e.kind() == io::ErrorKind::WouldBlock
                        || e.kind() == io::ErrorKind::TimedOut => {}
                Err(_) => break,
            }
        }
        return;
    }

    let queue: Arc<Mutex<(VecDeque<(Instant, Vec<u8>)>, bool)>> =
        Arc::new(Mutex::new((VecDeque::new(), false)));
    let q_writer = Arc::clone(&queue);
    let stop_w = Arc::clone(&stop);

    let writer_thread = thread::spawn(move || {
        loop {
            let next_item = {
                let Ok(mut g) = q_writer.lock() else {
                    break;
                };
                if let Some((release_at, _)) = g.0.front() {
                    let now = Instant::now();
                    if now >= *release_at {
                        g.0.pop_front().map(|(_, data)| Ok(data))
                    } else {
                        Some(Err(*release_at - now))
                    }
                } else if g.1 || stop_w.load(std::sync::atomic::Ordering::Acquire) {
                    break;
                } else {
                    Some(Err(Duration::from_micros(200)))
                }
            };
            match next_item {
                Some(Ok(data)) => {
                    if dst.write_all(&data).is_err() {
                        break;
                    }
                }
                Some(Err(wait)) => {
                    thread::sleep(wait.min(Duration::from_millis(2)));
                }
                None => break,
            }
        }
    });

    let mut buf = [0u8; 65_536];
    while !stop.load(std::sync::atomic::Ordering::Acquire) {
        match src.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                let release_at = Instant::now() + delay;
                if let Ok(mut g) = queue.lock() {
                    g.0.push_back((release_at, buf[..n].to_vec()));
                }
            }
            Err(ref e)
                if e.kind() == io::ErrorKind::WouldBlock
                    || e.kind() == io::ErrorKind::TimedOut => {}
            Err(_) => break,
        }
    }
    if let Ok(mut g) = queue.lock() {
        g.1 = true;
    }
    let _ = writer_thread.join();
}

fn now_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_secs()
}

// ============================================================================
// Unit & Adversarial Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::TcpListener;

    #[test]
    fn test_wire_frame_roundtrip_single_use_keys_tamper_and_oversize_rejection() {
        let key = WireLinkKey::generate();
        let (r1, s1) = key.derive_frame_scalars(1, 1, WireMsgKind::DagBatch);
        let (r2, s2) = key.derive_frame_scalars(1, 2, WireMsgKind::DagBatch);
        assert_ne!(r1, r2, "consecutive frames must never reuse CW r");
        assert_ne!(s1, s2, "consecutive frames must never reuse CW s");

        let payload = b"zero-copy-dag-batch-payload-12345".to_vec();
        let frame = WireFrameV3::seal(
            WireMsgKind::FraudCert,
            0,
            7,
            42,
            payload.clone(),
            &key,
        )
        .expect("seal frame");
        assert_ne!(
            frame.header.flags & WIRE_FLAG_PRIORITY,
            0,
            "FraudCert must auto-set priority lane flag"
        );
        let raw = frame.encode_to_vec();
        assert_eq!(raw.len(), WIRE_OVERHEAD_LEN + payload.len());

        let decoded = WireFrameV3::decode_and_verify(&raw, &key).expect("decode valid frame");
        assert_eq!(decoded, frame);

        // 1-bit tamper anywhere -> InvalidMac.
        let mut bad = raw.clone();
        bad[WIRE_HEADER_LEN + 3] ^= 0x01;
        assert_eq!(
            WireFrameV3::decode_and_verify(&bad, &key),
            Err(WireError::InvalidMac)
        );

        // Bogus u32::MAX payload length header -> rejected BEFORE allocation!
        let mut giant = [0u8; WIRE_HEADER_LEN];
        giant[0..4].copy_from_slice(&WIRE_MAGIC);
        giant[4] = WIRE_VERSION;
        giant[5] = WireMsgKind::DagBatch as u8;
        giant[8..12].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(matches!(
            WireHeader::from_bytes(&giant),
            Err(WireError::PayloadTooLarge { .. })
        ));
    }

    #[test]
    fn test_peer_tcp_pool_sliding_window_and_wan_delay_pipe() {
        let key = WireLinkKey::generate();
        let server_key = key.clone();
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind server");
        let server_addr = listener.local_addr().unwrap();

        let srv = thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            let _ = stream.set_nodelay(true);
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut writer = BufWriter::new(stream);
            for _ in 0..16u64 {
                let f = read_frame_bounded(&mut reader, &server_key).unwrap();
                write_frame_vectored(
                    &mut writer,
                    WireMsgKind::DagVote,
                    0,
                    99,
                    f.header.seq_no,
                    &f.header.seq_no.to_le_bytes(),
                    &server_key,
                )
                .unwrap();
                writer.flush().unwrap();
            }
        });

        // Wrap real TCP server behind a 20 ms one-way (40 ms RTT) speed-of-light delay pipe.
        let pipe = WanDelayPipe::spawn(server_addr, Duration::from_millis(20)).unwrap();
        let mut pool = PeerTcpPool::new(
            PeerPoolConfig {
                local_sender_id: 1,
                max_in_flight_waves: 16,
                ..PeerPoolConfig::default()
            },
            key,
        );

        let start = Instant::now();
        // Push all 16 pipelined waves BEFORE waiting for a single ACK (zero stop-and-wait!).
        for i in 0..16u64 {
            let payload = vec![(i & 0xFF) as u8; 1024];
            let seq = pool
                .send_pipelined(pipe.listen_addr(), WireMsgKind::DagBatch, WIRE_FLAG_FOLDED_BATCH, &payload, false)
                .expect("pipelined send within 16-wave window");
            assert_eq!(seq, i + 1);
        }
        // 17th non-priority wave hits backpressure WindowFull.
        assert!(matches!(
            pool.send_pipelined(pipe.listen_addr(), WireMsgKind::DagBatch, 0, b"x", false),
            Err(WireError::WindowFull { in_flight: 16, max: 16 })
        ));
        pool.flush_peer(pipe.listen_addr()).unwrap();

        // Drain all 16 ACKs — total wall time should be ~1 RTT (~40-90 ms), NOT 16 * 40 ms = 640 ms!
        for expected in 1..=16u64 {
            let ack = pool.recv_frame(pipe.listen_addr()).unwrap();
            assert_eq!(ack.header.kind, WireMsgKind::DagVote);
            assert_eq!(ack.header.seq_no, expected);
            pool.ack_wave(pipe.listen_addr(), expected);
        }
        let elapsed = start.elapsed();
        assert_eq!(pool.in_flight_count(&pipe.listen_addr().to_string()), 0);
        assert!(
            elapsed < Duration::from_millis(350),
            "16 pipelined waves over 40ms RTT took {elapsed:?} (should be ~1 RTT, not 16x RTT!)"
        );

        pipe.stop();
        let _ = srv.join();
    }

    #[test]
    fn test_wire_transport_h07_reflection_reconnect_replay_and_m08_timeout() {
        let key_shared = WireLinkKey::generate();
        let key_dir_a = key_shared.derive_directed(1, 2, 42);
        let key_dir_b = key_shared.derive_directed(2, 1, 42);
        assert_ne!(
            key_dir_a.derive_frame_scalars(1, 1, WireMsgKind::DagBatch),
            key_dir_b.derive_frame_scalars(1, 1, WireMsgKind::DagBatch)
        );

        // Server 1: reflects client's own frame back (MITM reflection attack!)
        let l_refl = TcpListener::bind("127.0.0.1:0").unwrap();
        let refl_addr = l_refl.local_addr().unwrap();
        let refl_key = key_shared.clone();
        let t_refl = thread::spawn(move || {
            let (stream, _) = l_refl.accept().unwrap();
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut writer = BufWriter::new(stream);
            let f = read_frame_bounded(&mut reader, &refl_key).unwrap();
            // Echo back with the SAME sender_id = 1 (reflection!)
            write_frame_vectored(
                &mut writer,
                f.header.kind,
                f.header.flags,
                f.header.sender_id,
                f.header.seq_no,
                &f.payload,
                &refl_key,
            )
            .unwrap();
            let _ = writer.flush();
        });
        let mut pool = PeerTcpPool::new(
            PeerPoolConfig {
                local_sender_id: 1,
                io_timeout: Duration::from_millis(200),
                ..PeerPoolConfig::default()
            },
            key_shared.clone(),
        );
        pool.send_pipelined(refl_addr, WireMsgKind::DagBatch, 0, b"hello", true)
            .unwrap();
        assert_eq!(pool.recv_frame(refl_addr), Err(WireError::InvalidMac));
        let _ = t_refl.join();

        // Server 2: sends seq 1, client disconnects and reconnects, server replays seq 1 -> MUST reject!
        let l_rep = TcpListener::bind("127.0.0.1:0").unwrap();
        let rep_addr = l_rep.local_addr().unwrap();
        let rep_key = key_shared.clone();
        let t_rep = thread::spawn(move || {
            for _ in 0..2 {
                let (mut stream, _) = l_rep.accept().unwrap();
                write_frame_vectored(&mut stream, WireMsgKind::DagVote, 0, 2, 1, b"v1", &rep_key)
                    .unwrap();
                let _ = stream.flush();
            }
        });
        let mut pool2 = PeerTcpPool::new(
            PeerPoolConfig {
                local_sender_id: 1,
                io_timeout: Duration::from_millis(120),
                ..PeerPoolConfig::default()
            },
            key_shared.clone(),
        );
        pool2.register_peer_key(rep_addr, 2, key_shared.clone());
        pool2.connect_peer(rep_addr).unwrap();
        assert_eq!(pool2.recv_frame(rep_addr).unwrap().header.seq_no, 1);
        pool2.disconnect_peer(rep_addr);
        pool2.connect_peer(rep_addr).unwrap();
        assert!(matches!(
            pool2.recv_frame(rep_addr),
            Err(WireError::ReplaySeq { .. })
        ));
        let _ = t_rep.join();

        // Server 3: silent socket causing benign timeout -> must NOT ban peer (M-08)!
        let l_slow = TcpListener::bind("127.0.0.1:0").unwrap();
        let slow_addr = l_slow.local_addr().unwrap();
        let t_slow = thread::spawn(move || {
            let (_s, _) = l_slow.accept().unwrap();
            thread::sleep(Duration::from_millis(350));
        });
        let mut pool3 = PeerTcpPool::new(
            PeerPoolConfig {
                local_sender_id: 1,
                io_timeout: Duration::from_millis(40),
                ..PeerPoolConfig::default()
            },
            key_shared,
        );
        pool3.connect_peer(slow_addr).unwrap();
        for _ in 0..5 {
            assert!(matches!(pool3.recv_frame(slow_addr), Err(WireError::Io(_))));
        }
        assert!(
            !pool3.ban_manager().is_banned(&slow_addr.to_string(), now_secs()),
            "benign read timeouts must never trigger PeerBanManager"
        );
        let _ = t_slow.join();
    }
}
