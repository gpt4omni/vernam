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
//! Speed of light sets a lower bound on single-hop propagation latency (`50-150 ms` across continents),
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
    zeroize_slice, zeroize_u128,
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

/// Flag bit 2: payload is stream-OTP encrypted on the wire (mandatory for `SpdzBatch`, M-21).
pub const WIRE_FLAG_OTP_ENCRYPTED: u16 = 1 << 2;

/// Maximum simultaneous pooled TCP connections in `PeerTcpPool` (M-21 RAM/FD cap).
pub const MAX_POOLED_CONNS: usize = 256;

/// Maximum persisted anti-replay & outbound sequence windows in `PeerTcpPool` (M-21 RAM cap).
pub const MAX_REPLAY_WINDOWS: usize = 16_384;

/// Maximum buffered chunks per direction in `WanDelayPipe` before backpressure (M-21 RAM cap).
pub const MAX_WAN_PIPE_QUEUE_CHUNKS: usize = 4_096;

/// Minimum sliding-window waves in flight permitted by [`PeerPoolConfig`].
pub const MIN_IN_FLIGHT_WAVES: usize = 8;

/// Maximum sliding-window waves in flight permitted by [`PeerPoolConfig`].
pub const MAX_IN_FLIGHT_WAVES: usize = 64;

/// Default sliding-window waves in flight (`16` concurrent unacked waves).
pub const DEFAULT_IN_FLIGHT_WAVES: usize = 16;

/// Default socket read/write timeout for persistent peer streams.
pub const DEFAULT_WIRE_IO_TIMEOUT: Duration = Duration::from_secs(3);

/// Hard overall wall-clock deadline for receiving a complete frame once its first byte arrives
/// (closes 1-byte/2.5s Slowloris connection-hold attacks, M-19).
pub const MAX_FRAME_READ_DURATION: Duration = Duration::from_secs(10);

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
    /// Frame buffer contained unauthenticated trailing bytes after the 16-byte CW-MAC tag.
    TrailingBytes { expected: usize, actual: usize },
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
    /// Overall wall-clock deadline for receiving a complete frame was exceeded (Slowloris, M-21).
    FrameReadDeadlineExceeded,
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

    /// Encode this link key as `"<r_hex>:<s_hex>"` (64 lowercase hex chars + colon).
    pub fn to_hex_string(&self) -> String {
        format!("{:032x}:{:032x}", self.master_r, self.master_s)
    }

    /// Parse a link key from `"<r_hex>:<s_hex>"` or 64-char hex.
    pub fn from_hex_str(raw: &str) -> Result<Self, WireError> {
        let trimmed = raw.trim();
        let (r_hex, s_hex) = if let Some(pair) = trimmed
            .split_once(':')
            .or_else(|| trimmed.split_once(','))
        {
            pair
        } else if trimmed.len() == 64 {
            (&trimmed[..32], &trimmed[32..])
        } else {
            return Err(WireError::InvalidConfig(
                "expected '<r_hex>:<s_hex>' or 64-char hex WireLinkKey",
            ));
        };
        let r = u128::from_str_radix(r_hex.trim(), 16)
            .map_err(|_| WireError::InvalidConfig("invalid hex for WireLinkKey.r"))?;
        let s = u128::from_str_radix(s_hex.trim(), 16)
            .map_err(|_| WireError::InvalidConfig("invalid hex for WireLinkKey.s"))?;
        Self::from_raw(r, s)
    }

    /// Derive a strictly direction- and session-nonce-bound [`WireLinkKey`] for
    /// `(sender_id -> receiver_id, session_nonce)` to prevent MITM reflection & cross-peer
    /// impersonation (H-07, L-18).
    pub fn derive_directed(
        &self,
        sender_id: u32,
        receiver_id: u32,
        session_nonce: u64,
    ) -> Self {
        let mut digest = domain_digest_256(
            b"VRNM_VRM3_DIRECTED_SESSION_KEY_V2",
            &[
                &self.master_r.to_le_bytes(),
                &self.master_s.to_le_bytes(),
                &sender_id.to_le_bytes(),
                &receiver_id.to_le_bytes(),
                &session_nonce.to_le_bytes(),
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
        zeroize_slice(&mut r_lo);
        zeroize_slice(&mut s_hi);
        zeroize_slice(&mut digest);
        Self {
            master_r: r,
            master_s: s,
        }
    }

    /// Derive a fresh ephemeral session [`WireLinkKey`] from full concatenated 128-bit
    /// `(client_nonce, server_nonce)` OS-random nonces (`H-29`, `L-18`: eliminates 64-bit XOR
    /// birthday collapse and guarantees zero restart/reconnect OTP or Carter-Wegman key reuse).
    pub fn derive_ephemeral_session_128(
        &self,
        client_id: u32,
        server_id: u32,
        client_nonce: &[u8; 16],
        server_nonce: &[u8; 16],
    ) -> Self {
        let mut digest = domain_digest_256(
            b"VRNM_VRM3_EPHEMERAL_SESSION_KEY_V3",
            &[
                &self.master_r.to_le_bytes(),
                &self.master_s.to_le_bytes(),
                &client_id.to_le_bytes(),
                &server_id.to_le_bytes(),
                client_nonce,
                server_nonce,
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
        zeroize_slice(&mut r_lo);
        zeroize_slice(&mut s_hi);
        zeroize_slice(&mut digest);
        Self {
            master_r: r,
            master_s: s,
        }
    }

    /// Derive a strictly unique one-time `(r_seq, s_seq)` scalar pair bound to
    /// `(sender_id, seq_no, kind)` so no two frames ever share Carter-Wegman key material (L-18).
    #[inline]
    pub fn derive_frame_scalars(
        &self,
        sender_id: u32,
        seq_no: u64,
        kind: WireMsgKind,
    ) -> (u128, u128) {
        let mut digest = domain_digest_256(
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
        zeroize_slice(&mut r_lo);
        zeroize_slice(&mut s_hi);
        zeroize_slice(&mut digest);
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

    /// Apply symmetric domain-separated SHA3-256 one-time stream-OTP XOR mask to `data` for
    /// confidential message kinds (e.g. `SpdzBatch`), bound to `(master_r, master_s, sender_id,
    /// seq_no, kind)` so plaintext SPDZ shares/openings NEVER travel in the clear on the wire (M-21, L-18).
    pub fn otp_xor_payload(
        &self,
        sender_id: u32,
        seq_no: u64,
        kind: WireMsgKind,
        data: &mut [u8],
    ) {
        let mut seed = domain_digest_256(
            b"VRNM_VRM3_WIRE_OTP_SEED_V1",
            &[
                &self.master_r.to_le_bytes(),
                &self.master_s.to_le_bytes(),
                &sender_id.to_le_bytes(),
                &seq_no.to_le_bytes(),
                &[kind as u8],
            ],
        );
        let mut block_idx = 0u64;
        for chunk in data.chunks_mut(32) {
            let mut ks = domain_digest_256(
                b"VRNM_VRM3_WIRE_OTP_BLK_V1",
                &[&seed, &block_idx.to_le_bytes()],
            );
            for (b, k) in chunk.iter_mut().zip(ks.iter()) {
                *b ^= *k;
            }
            zeroize_slice(&mut ks);
            block_idx = block_idx.wrapping_add(1);
        }
        zeroize_slice(&mut seed);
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
    /// Confidential `SpdzBatch` payloads (or explicit `WIRE_FLAG_OTP_ENCRYPTED`) are stream-OTP
    /// encrypted BEFORE computing the MAC so ciphertext never leaks plaintext on the wire (M-21).
    pub fn seal(
        kind: WireMsgKind,
        flags: u16,
        sender_id: u32,
        seq_no: u64,
        mut payload: Vec<u8>,
        link_key: &WireLinkKey,
    ) -> Result<Self, WireError> {
        let encrypt = kind == WireMsgKind::SpdzBatch || (flags & WIRE_FLAG_OTP_ENCRYPTED) != 0;
        let eff_flags = if encrypt {
            flags | WIRE_FLAG_OTP_ENCRYPTED
        } else {
            flags
        };
        let header = WireHeader::new(kind, eff_flags, payload.len(), sender_id, seq_no)?;
        if encrypt {
            link_key.otp_xor_payload(sender_id, seq_no, kind, &mut payload);
        }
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
    /// Automatically decrypts `WIRE_FLAG_OTP_ENCRYPTED` / `SpdzBatch` payloads after MAC check (M-21).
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
        if bytes.len() != expected_total {
            if bytes.len() < expected_total {
                return Err(WireError::TruncatedFrame {
                    expected: expected_total,
                    actual: bytes.len(),
                });
            }
            return Err(WireError::TrailingBytes {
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
        if header.kind == WireMsgKind::SpdzBatch
            && (header.flags & WIRE_FLAG_OTP_ENCRYPTED) == 0
        {
            return Err(WireError::InvalidMac);
        }
        let mut payload = payload_slice.to_vec();
        if (header.flags & WIRE_FLAG_OTP_ENCRYPTED) != 0 {
            link_key.otp_xor_payload(header.sender_id, header.seq_no, header.kind, &mut payload);
        }
        Ok(Self {
            header,
            payload,
            mac,
        })
    }
}

/// Zero-copy vectored write of `(header[24], payload, mac[16])` directly onto any `Write` stream
/// (never copies non-encrypted `payload` into a temporary staging buffer; stream-OTP encrypts
/// confidential `SpdzBatch` frames before MACing, M-21).
pub fn write_frame_vectored<W: Write>(
    writer: &mut W,
    kind: WireMsgKind,
    flags: u16,
    sender_id: u32,
    seq_no: u64,
    payload: &[u8],
    link_key: &WireLinkKey,
) -> Result<(), WireError> {
    let encrypt = kind == WireMsgKind::SpdzBatch || (flags & WIRE_FLAG_OTP_ENCRYPTED) != 0;
    let eff_flags = if encrypt {
        flags | WIRE_FLAG_OTP_ENCRYPTED
    } else {
        flags
    };
    let header = WireHeader::new(kind, eff_flags, payload.len(), sender_id, seq_no)?;
    let hdr_bytes = header.to_bytes();
    let encrypted_buf: Vec<u8>;
    let wire_payload: &[u8] = if encrypt {
        let mut tmp = payload.to_vec();
        link_key.otp_xor_payload(sender_id, seq_no, kind, &mut tmp);
        encrypted_buf = tmp;
        &encrypted_buf
    } else {
        payload
    };
    let mac = link_key.compute_frame_mac(&header, wire_payload);

    let bufs: [&[u8]; 3] = [&hdr_bytes, wire_payload, &mac];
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

/// Read `buf.len()` bytes strictly before `deadline`, preventing 1-byte trickle Slowloris holds (M-19).
fn read_exact_before_deadline<R: Read>(
    reader: &mut R,
    mut buf: &mut [u8],
    deadline: Instant,
) -> Result<(), WireError> {
    while !buf.is_empty() {
        if Instant::now() >= deadline {
            return Err(WireError::Io(
                "frame read timed out: overall wall-clock deadline exceeded".into(),
            ));
        }
        match reader.read(buf) {
            Ok(0) => {
                return Err(WireError::Io("unexpected EOF mid-frame".into()));
            }
            Ok(n) => {
                buf = &mut buf[n..];
                if !buf.is_empty() && Instant::now() >= deadline {
                    return Err(WireError::Io(
                        "frame read timed out: overall wall-clock deadline exceeded".into(),
                    ));
                }
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(WireError::Io(e.to_string())),
        }
    }
    Ok(())
}

/// Strictly bounded streaming reader with an explicit shrinking overall wall-clock deadline once
/// byte 0 arrives (closes Slowloris frame holds across all `read` chunks, M-19), differentiating
/// 0-byte idle socket timeouts (`Ok_idle = true`) from mid-frame partial timeouts (`false`).
pub fn read_frame_bounded_with_deadline<R: Read>(
    reader: &mut R,
    link_key: &WireLinkKey,
    max_frame_duration: Duration,
) -> Result<WireFrameV3, (WireError, bool)> {
    let mut hdr_bytes = [0u8; WIRE_HEADER_LEN];
    // Read byte 0 separately so a 0-byte idle timeout leaves the stream 100% synchronized (M-20).
    loop {
        match reader.read(&mut hdr_bytes[..1]) {
            Ok(0) => {
                return Err((WireError::Io("unexpected EOF before frame header".into()), false));
            }
            Ok(_) => break,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e)
                if e.kind() == io::ErrorKind::WouldBlock
                    || e.kind() == io::ErrorKind::TimedOut =>
            {
                return Err((WireError::Io(e.to_string()), true));
            }
            Err(e) => return Err((WireError::Io(e.to_string()), false)),
        }
    }
    // M-19: Start the overall wall-clock frame deadline as soon as byte 0 arrives.
    let deadline = Instant::now() + max_frame_duration;
    // Any timeout after byte 0 means a partial frame is in flight (stream is desynchronized!).
    read_exact_before_deadline(reader, &mut hdr_bytes[1..], deadline).map_err(|e| (e, false))?;
    let header = WireHeader::from_bytes(&hdr_bytes).map_err(|e| (e, false))?;
    let payload_len = header.payload_len as usize;

    // Bounded chunked read prevents pre-allocating 4 MiB if a peer sends a bogus header and stalls.
    let mut payload = Vec::with_capacity(payload_len.min(INITIAL_READ_ALLOC_CAP));
    let mut remaining = payload_len;
    let mut scratch = [0u8; 8192];
    while remaining > 0 {
        let to_read = remaining.min(scratch.len());
        read_exact_before_deadline(reader, &mut scratch[..to_read], deadline)
            .map_err(|e| (e, false))?;
        payload.extend_from_slice(&scratch[..to_read]);
        remaining -= to_read;
    }

    let mut mac = [0u8; WIRE_MAC_LEN];
    read_exact_before_deadline(reader, &mut mac, deadline).map_err(|e| (e, false))?;
    if !link_key.verify_frame_mac(&header, &payload, &mac) {
        return Err((WireError::InvalidMac, false));
    }
    if header.kind == WireMsgKind::SpdzBatch && (header.flags & WIRE_FLAG_OTP_ENCRYPTED) == 0 {
        return Err((WireError::InvalidMac, false));
    }
    if (header.flags & WIRE_FLAG_OTP_ENCRYPTED) != 0 {
        link_key.otp_xor_payload(header.sender_id, header.seq_no, header.kind, &mut payload);
    }
    Ok(WireFrameV3 {
        header,
        payload,
        mac,
    })
}

/// Strictly bounded streaming reader for `BufReader<TcpStream>` that ALSO shrinks the OS socket's
/// `SO_RCVTIMEO` to the remaining overall frame deadline before each read after byte 0 (M-19),
/// guaranteeing kernel wakeups never overshoot `max_frame_duration` on Slowloris stalls.
pub fn read_frame_tcp_bounded_checked(
    reader: &mut BufReader<TcpStream>,
    link_key: &WireLinkKey,
    io_timeout: Duration,
    max_frame_duration: Duration,
) -> Result<WireFrameV3, (WireError, bool)> {
    let mut hdr_bytes = [0u8; WIRE_HEADER_LEN];
    let _ = reader.get_ref().set_read_timeout(Some(io_timeout));
    loop {
        match reader.read(&mut hdr_bytes[..1]) {
            Ok(0) => {
                return Err((WireError::Io("unexpected EOF before frame header".into()), false));
            }
            Ok(_) => break,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e)
                if e.kind() == io::ErrorKind::WouldBlock
                    || e.kind() == io::ErrorKind::TimedOut =>
            {
                return Err((WireError::Io(e.to_string()), true));
            }
            Err(e) => return Err((WireError::Io(e.to_string()), false)),
        }
    }

    let deadline = Instant::now() + max_frame_duration;
    let res = (|| -> Result<WireFrameV3, WireError> {
        let read_exact_shrinking =
            |rdr: &mut BufReader<TcpStream>, mut buf: &mut [u8]| -> Result<(), WireError> {
                while !buf.is_empty() {
                    let now = Instant::now();
                    if now >= deadline {
                        return Err(WireError::FrameReadDeadlineExceeded);
                    }
                    let rem = deadline.saturating_duration_since(now).min(io_timeout);
                    let _ = rdr
                        .get_ref()
                        .set_read_timeout(Some(rem.max(Duration::from_millis(1))));
                    match rdr.read(buf) {
                        Ok(0) => return Err(WireError::Io("unexpected EOF mid-frame".into())),
                        Ok(n) => {
                            buf = &mut buf[n..];
                            if !buf.is_empty() && Instant::now() >= deadline {
                                return Err(WireError::FrameReadDeadlineExceeded);
                            }
                        }
                        Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                        Err(e)
                            if (e.kind() == io::ErrorKind::TimedOut
                                || e.kind() == io::ErrorKind::WouldBlock)
                                && Instant::now() >= deadline =>
                        {
                            return Err(WireError::FrameReadDeadlineExceeded);
                        }
                        Err(e) => return Err(WireError::Io(e.to_string())),
                    }
                }
                Ok(())
            };

        read_exact_shrinking(reader, &mut hdr_bytes[1..])?;
        let header = WireHeader::from_bytes(&hdr_bytes)?;
        let payload_len = header.payload_len as usize;
        let mut payload = Vec::with_capacity(payload_len.min(INITIAL_READ_ALLOC_CAP));
        let mut remaining = payload_len;
        let mut scratch = [0u8; 8192];
        while remaining > 0 {
            let to_read = remaining.min(scratch.len());
            read_exact_shrinking(reader, &mut scratch[..to_read])?;
            payload.extend_from_slice(&scratch[..to_read]);
            remaining -= to_read;
        }
        let mut mac = [0u8; WIRE_MAC_LEN];
        read_exact_shrinking(reader, &mut mac)?;
        if !link_key.verify_frame_mac(&header, &payload, &mac) {
            return Err(WireError::InvalidMac);
        }
        if header.kind == WireMsgKind::SpdzBatch && (header.flags & WIRE_FLAG_OTP_ENCRYPTED) == 0 {
            return Err(WireError::InvalidMac);
        }
        if (header.flags & WIRE_FLAG_OTP_ENCRYPTED) != 0 {
            link_key.otp_xor_payload(header.sender_id, header.seq_no, header.kind, &mut payload);
        }
        Ok(WireFrameV3 {
            header,
            payload,
            mac,
        })
    })();
    let _ = reader.get_ref().set_read_timeout(Some(io_timeout));
    res.map_err(|e| (e, false))
}

/// Strictly bounded streaming reader that enforces [`MAX_FRAME_READ_DURATION`] overall wall-clock
/// deadline (M-19), differentiates 0-byte idle socket timeouts (`Ok_idle = true`) from mid-frame
/// partial timeouts (`false`), and decrypts `WIRE_FLAG_OTP_ENCRYPTED` payloads (M-21).
pub fn read_frame_bounded_checked<R: Read>(
    reader: &mut R,
    link_key: &WireLinkKey,
) -> Result<WireFrameV3, (WireError, bool)> {
    read_frame_bounded_with_deadline(reader, link_key, MAX_FRAME_READ_DURATION)
}

/// Strictly bounded streaming reader verifying header magic, version, opcode, `<= MAX_WIRE_PAYLOAD`
/// BEFORE allocating, reading incrementally, and checking the 16-byte Carter-Wegman MAC in
/// constant time.
pub fn read_frame_bounded<R: Read>(
    reader: &mut R,
    link_key: &WireLinkKey,
) -> Result<WireFrameV3, WireError> {
    read_frame_bounded_checked(reader, link_key).map_err(|(e, _)| e)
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
    /// Overall wall-clock deadline for receiving a complete frame after byte 0 arrives (M-21).
    pub max_frame_read_duration: Duration,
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
            max_frame_read_duration: MAX_FRAME_READ_DURATION,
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
/// zero-copy vectored writes, per-peer rate limiting, mandatory per-peer key & sender-ID binding
/// (no pool-wide fallback key, M-20), mandatory 128-bit ephemeral session handshake on every
/// connect/reconnect (zero restart two-time-pad / CW key reuse, H-29), and [`PeerBanManager`]
/// enforcement (H-07, M-08, M-21).
pub struct PeerTcpPool {
    config: PeerPoolConfig,
    /// Explicit per-peer long-term pairwise base keys (M-20: NO pool-wide fallback key!).
    base_peer_keys: BTreeMap<String, WireLinkKey>,
    /// Active ephemeral session keys derived exclusively by the `VRM3SES2` 128-bit nonce handshake (H-29).
    session_keys: BTreeMap<String, WireLinkKey>,
    /// Explicit per-peer expected `sender_id` bindings (M-20: required for every peer).
    expected_peer_ids: BTreeMap<String, u32>,
    conns: BTreeMap<String, PooledPeerConn>,
    /// Anti-replay & outbound sequence state per active ephemeral session.
    replay_windows: BTreeMap<String, LinkReplayWindow>,
    outbound_next_seq: BTreeMap<String, u64>,
    rate_limiter: PeerFrameRateLimiter,
    bans: PeerBanManager,
    total_frames_sent: u64,
    total_bytes_sent: u64,
}

impl PeerTcpPool {
    /// Create a new strict persistent pooled binary TCP transport manager with NO pool-wide
    /// fallback key (`M-20`). Every peer must be bound via [`Self::register_peer_key`] or
    /// [`Self::connect_peer_with_ephemeral_handshake`].
    pub fn new_strict(config: PeerPoolConfig) -> Self {
        let rate_limiter = PeerFrameRateLimiter::new(config.max_frames_per_sec);
        Self {
            config,
            base_peer_keys: BTreeMap::new(),
            session_keys: BTreeMap::new(),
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

    /// Compatibility constructor matching the 2-argument signature (`M-20`: `_unused_fallback_key`
    /// is intentionally dropped and NEVER used as a pool-wide fallback key to prevent cross-peer
    /// `sender_id` spoofing!).
    pub fn new(config: PeerPoolConfig, _unused_fallback_key: WireLinkKey) -> Self {
        Self::new_strict(config)
    }

    /// Bind a distinct pairwise base [`WireLinkKey`] and expected `peer_sender_id` to `peer_addr`
    /// (`H-07`, `M-20`).
    pub fn register_peer_key(
        &mut self,
        peer_addr: SocketAddr,
        peer_sender_id: u32,
        key: WireLinkKey,
    ) {
        let k = peer_addr.to_string();
        self.base_peer_keys.insert(k.clone(), key);
        self.expected_peer_ids.insert(k, peer_sender_id);
    }

    fn session_key_for_peer(&self, peer_key: &str) -> Result<&WireLinkKey, WireError> {
        self.session_keys.get(peer_key).ok_or(WireError::InvalidConfig(
            "H-29/M-20: peer lacks an authenticated ephemeral session key; register peer key and complete ephemeral handshake first",
        ))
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

    /// Internal TCP connect helper enforcing `MAX_POOLED_CONNS` and `MAX_REPLAY_WINDOWS` bounds.
    fn open_raw_stream(&mut self, peer_addr: SocketAddr) -> Result<(), WireError> {
        let key = peer_addr.to_string();
        if self.bans.is_banned(&key, now_secs()) {
            self.conns.remove(&key);
            self.session_keys.remove(&key);
            return Err(WireError::PeerBanned(key));
        }
        if self.conns.len() >= MAX_POOLED_CONNS {
            return Err(WireError::InvalidConfig("MAX_POOLED_CONNS reached"));
        }
        // H-35: Fail closed instead of evicting existing replay windows / outbound_next_seq
        // entries.
        if !self.outbound_next_seq.contains_key(&key)
            && self.outbound_next_seq.len() >= MAX_REPLAY_WINDOWS
        {
            return Err(WireError::InvalidConfig(
                "MAX_REPLAY_WINDOWS reached; refusing eviction to prevent seq/OTP reuse",
            ));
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
        Ok(())
    }

    /// Establish (or reuse) an authenticated `TCP_NODELAY` connection to a registered `peer_addr`
    /// (`H-29`, `M-20`).
    ///
    /// Fails closed if `peer_addr` has not been explicitly bound via [`Self::register_peer_key`],
    /// and ALWAYS executes the 128-bit `VRM3SES2` ephemeral session handshake on every fresh TCP
    /// connection so process restarts and reconnects NEVER reuse OTP keystreams or Carter-Wegman
    /// `(r_seq, s_seq)` scalars at `seq_no = 1`!
    pub fn connect_peer(&mut self, peer_addr: SocketAddr) -> Result<(), WireError> {
        let key = peer_addr.to_string();
        if self.bans.is_banned(&key, now_secs()) {
            self.conns.remove(&key);
            self.session_keys.remove(&key);
            return Err(WireError::PeerBanned(key));
        }
        if self.conns.contains_key(&key) && self.session_keys.contains_key(&key) {
            return Ok(());
        }
        let base_key = self
            .base_peer_keys
            .get(&key)
            .cloned()
            .ok_or(WireError::InvalidConfig(
                "M-20: peer_addr not registered with explicit pairwise key (no pool-wide fallback)",
            ))?;
        let peer_sender_id = *self
            .expected_peer_ids
            .get(&key)
            .ok_or(WireError::InvalidConfig(
                "M-20: peer_addr missing expected peer_sender_id binding",
            ))?;
        let _session_id =
            self.connect_peer_with_ephemeral_handshake(peer_addr, peer_sender_id, &base_key)?;
        Ok(())
    }

    /// Perform an authenticated 128-bit ephemeral session-nonce handshake (`VRM3SES2`, `H-29`, `M-20`).
    ///
    /// Exchanges fresh 128-bit OS-random `(client_nonce, server_nonce)` authenticated with the
    /// pairwise `base_key`, concatenates the full 256 bits into `domain_digest_256` (eliminating
    /// 64-bit XOR birthday collisions), installs the fresh ephemeral session [`WireLinkKey`] and
    /// `expected_peer_id`, and returns the 256-bit session transcript ID.
    pub fn connect_peer_with_ephemeral_handshake(
        &mut self,
        peer_addr: SocketAddr,
        peer_sender_id: u32,
        base_key: &WireLinkKey,
    ) -> Result<[u8; 32], WireError> {
        if peer_sender_id == self.config.local_sender_id {
            return Err(WireError::InvalidConfig(
                "peer_sender_id cannot equal local_sender_id",
            ));
        }
        self.register_peer_key(peer_addr, peer_sender_id, base_key.clone());
        self.disconnect_peer(peer_addr);
        self.open_raw_stream(peer_addr)?;
        let key = peer_addr.to_string();
        let mut client_nonce = [0u8; 16];
        crate::field::fill_os_random(&mut client_nonce);
        let mut client_tag = domain_digest_256(
            b"VRNM_VRM3_SES_HELLO_C2",
            &[
                &base_key.master_r.to_le_bytes(),
                &base_key.master_s.to_le_bytes(),
                &self.config.local_sender_id.to_le_bytes(),
                &peer_sender_id.to_le_bytes(),
                &client_nonce,
            ],
        );
        let mut hello = [0u8; 40];
        hello[0..8].copy_from_slice(b"VRM3SES2");
        hello[8..24].copy_from_slice(&client_nonce);
        hello[24..40].copy_from_slice(&client_tag[0..16]);
        zeroize_slice(&mut client_tag);

        let Some(conn) = self.conns.get_mut(&key) else {
            zeroize_slice(&mut client_nonce);
            zeroize_slice(&mut hello);
            return Err(WireError::Io("peer connection unavailable".into()));
        };
        if let Err(e) = conn.writer.write_all(&hello).and_then(|_| conn.writer.flush()) {
            zeroize_slice(&mut client_nonce);
            zeroize_slice(&mut hello);
            self.conns.remove(&key);
            self.session_keys.remove(&key);
            return Err(WireError::Io(e.to_string()));
        }
        zeroize_slice(&mut hello);

        let mut resp = [0u8; 40];
        if let Err(e) = conn.reader.read_exact(&mut resp) {
            zeroize_slice(&mut client_nonce);
            self.conns.remove(&key);
            self.session_keys.remove(&key);
            return Err(WireError::Io(e.to_string()));
        }
        if &resp[0..8] != b"VRM3SES2" {
            zeroize_slice(&mut client_nonce);
            self.conns.remove(&key);
            self.session_keys.remove(&key);
            self.bans.record_offense(&key, BanReason::AuthFailure, now_secs());
            return Err(WireError::InvalidMac);
        }
        let mut server_nonce = [0u8; 16];
        server_nonce.copy_from_slice(&resp[8..24]);
        let mut expected_srv_tag = domain_digest_256(
            b"VRNM_VRM3_SES_HELLO_S2",
            &[
                &base_key.master_r.to_le_bytes(),
                &base_key.master_s.to_le_bytes(),
                &peer_sender_id.to_le_bytes(),
                &self.config.local_sender_id.to_le_bytes(),
                &client_nonce,
                &server_nonce,
            ],
        );
        let mut got_tag = [0u8; 16];
        got_tag.copy_from_slice(&resp[24..40]);
        let mut exp_16 = [0u8; 16];
        exp_16.copy_from_slice(&expected_srv_tag[0..16]);
        zeroize_slice(&mut expected_srv_tag);
        if !ct_eq_16(&got_tag, &exp_16) {
            zeroize_slice(&mut client_nonce);
            zeroize_slice(&mut server_nonce);
            self.conns.remove(&key);
            self.session_keys.remove(&key);
            self.bans.record_offense(&key, BanReason::AuthFailure, now_secs());
            return Err(WireError::InvalidMac);
        }

        let session_id = domain_digest_256(
            b"VRNM_VRM3_SES_TRANSCRIPT_V2",
            &[
                &self.config.local_sender_id.to_le_bytes(),
                &peer_sender_id.to_le_bytes(),
                &client_nonce,
                &server_nonce,
            ],
        );
        let session_key = base_key.derive_ephemeral_session_128(
            self.config.local_sender_id,
            peer_sender_id,
            &client_nonce,
            &server_nonce,
        );
        zeroize_slice(&mut client_nonce);
        zeroize_slice(&mut server_nonce);

        self.session_keys.insert(key.clone(), session_key);
        // Fresh 256-bit ephemeral cryptographic session key -> safe to start clean seq & replay window!
        self.outbound_next_seq.insert(key.clone(), 1);
        self.replay_windows.insert(key, LinkReplayWindow::default());
        Ok(session_id)
    }

    /// Server-side counterpart to [`Self::connect_peer_with_ephemeral_handshake`] (`VRM3SES2`, `H-29`).
    /// Authenticates the client's 128-bit nonce, responds with a fresh 128-bit server nonce, and
    /// returns the derived ephemeral session [`WireLinkKey`] and 256-bit `session_id`.
    pub fn accept_ephemeral_handshake<RW: Read + Write>(
        stream: &mut RW,
        server_id: u32,
        client_id: u32,
        base_key: &WireLinkKey,
    ) -> Result<(WireLinkKey, [u8; 32]), WireError> {
        if server_id == client_id {
            return Err(WireError::InvalidConfig(
                "server_id cannot equal client_id",
            ));
        }
        let mut hello = [0u8; 40];
        stream.read_exact(&mut hello)?;
        if &hello[0..8] != b"VRM3SES2" {
            return Err(WireError::InvalidMac);
        }
        let mut client_nonce = [0u8; 16];
        client_nonce.copy_from_slice(&hello[8..24]);
        let mut expected_c_tag = domain_digest_256(
            b"VRNM_VRM3_SES_HELLO_C2",
            &[
                &base_key.master_r.to_le_bytes(),
                &base_key.master_s.to_le_bytes(),
                &client_id.to_le_bytes(),
                &server_id.to_le_bytes(),
                &client_nonce,
            ],
        );
        let mut got_c = [0u8; 16];
        got_c.copy_from_slice(&hello[24..40]);
        let mut exp_c = [0u8; 16];
        exp_c.copy_from_slice(&expected_c_tag[0..16]);
        zeroize_slice(&mut expected_c_tag);
        if !ct_eq_16(&got_c, &exp_c) {
            zeroize_slice(&mut client_nonce);
            return Err(WireError::InvalidMac);
        }

        let mut server_nonce = [0u8; 16];
        crate::field::fill_os_random(&mut server_nonce);
        let mut srv_tag = domain_digest_256(
            b"VRNM_VRM3_SES_HELLO_S2",
            &[
                &base_key.master_r.to_le_bytes(),
                &base_key.master_s.to_le_bytes(),
                &server_id.to_le_bytes(),
                &client_id.to_le_bytes(),
                &client_nonce,
                &server_nonce,
            ],
        );
        let mut resp = [0u8; 40];
        resp[0..8].copy_from_slice(b"VRM3SES2");
        resp[8..24].copy_from_slice(&server_nonce);
        resp[24..40].copy_from_slice(&srv_tag[0..16]);
        zeroize_slice(&mut srv_tag);
        stream.write_all(&resp)?;
        stream.flush()?;
        zeroize_slice(&mut resp);

        let session_id = domain_digest_256(
            b"VRNM_VRM3_SES_TRANSCRIPT_V2",
            &[
                &client_id.to_le_bytes(),
                &server_id.to_le_bytes(),
                &client_nonce,
                &server_nonce,
            ],
        );
        let session_key =
            base_key.derive_ephemeral_session_128(client_id, server_id, &client_nonce, &server_nonce);
        zeroize_slice(&mut client_nonce);
        zeroize_slice(&mut server_nonce);
        Ok((session_key, session_id))
    }

    /// Non-blocking pipelined send on an ephemeral-handshake-authenticated persistent stream
    /// (enforces sliding-window `max_in_flight_waves`, never saturates `seq_no` at `u64::MAX`,
    /// never falls back to a static/pool-wide key, `H-07`, `H-29`, `M-20`). Returns assigned `seq_no`.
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
            self.conns.remove(&key);
            self.session_keys.remove(&key);
            return Err(WireError::PeerBanned(key));
        }
        if !self.conns.contains_key(&key) || !self.session_keys.contains_key(&key) {
            self.connect_peer(peer_addr)?;
        }
        let max_win = self.config.effective_window();
        let seq = *self.outbound_next_seq.get(&key).unwrap_or(&1);
        let next_seq = seq.checked_add(1).ok_or(WireError::InvalidConfig(
            "outbound seq_no exhausted at u64::MAX; rekey required",
        ))?;
        let link_key_ref = self.session_key_for_peer(&key)?.clone();
        {
            let Some(conn) = self.conns.get(&key) else {
                return Err(WireError::Io("peer connection unavailable".into()));
            };
            if !kind.is_priority() && conn.in_flight_seqs.len() >= max_win {
                return Err(WireError::WindowFull {
                    in_flight: conn.in_flight_seqs.len(),
                    max: max_win,
                });
            }
        }
        // H-35: Burn/advance outbound_next_seq BEFORE touching the socket so a partial write or
        // flush error can NEVER reuse the consumed OTP keystream or CW-MAC (r_seq, s_seq) on retry.
        self.outbound_next_seq.insert(key.clone(), next_seq);
        let write_res: Result<(), WireError> = (|| {
            let Some(conn) = self.conns.get_mut(&key) else {
                return Err(WireError::Io("peer connection unavailable".into()));
            };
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
            if !kind.is_priority() {
                conn.in_flight_seqs.push_back(seq);
            }
            Ok(())
        })();
        if let Err(err) = write_res {
            // H-35 / H-29: Poison and close the broken stream + drop its ephemeral session key so
            // reconnect MUST negotiate a brand-new ephemeral session key!
            self.conns.remove(&key);
            self.session_keys.remove(&key);
            return Err(err);
        }
        self.total_frames_sent = self.total_frames_sent.saturating_add(1);
        self.total_bytes_sent = self
            .total_bytes_sent
            .saturating_add((WIRE_OVERHEAD_LEN + payload.len()) as u64);
        Ok(seq)
    }

    /// Flush buffered outbound frames on `peer_addr`'s persistent stream.
    /// Drops and poisons the broken stream on flush error (H-35).
    pub fn flush_peer(&mut self, peer_addr: SocketAddr) -> Result<(), WireError> {
        let key = peer_addr.to_string();
        let res = if let Some(conn) = self.conns.get_mut(&key) {
            conn.writer.flush()
        } else {
            return Ok(());
        };
        if let Err(err) = res {
            self.conns.remove(&key);
            self.session_keys.remove(&key);
            return Err(err.into());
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
    /// (`sender_id == local_sender_id`), strictly enforcing bound `expected_peer_id` (M-20),
    /// requiring an active ephemeral session key (H-29), scoring Slowloris wall-clock deadline
    /// expirations in `PeerBanManager` (M-21), exempting benign idle read timeouts from bans, and
    /// dropping desynchronized streams on framing/MAC errors (H-07 & M-08).
    pub fn recv_frame(&mut self, peer_addr: SocketAddr) -> Result<WireFrameV3, WireError> {
        let key = peer_addr.to_string();
        if self.bans.is_banned(&key, now_secs()) {
            self.conns.remove(&key);
            self.session_keys.remove(&key);
            return Err(WireError::PeerBanned(key));
        }
        if !self.rate_limiter.allow(&key) {
            if self.bans.record_offense(&key, BanReason::RateLimitAbuse, now_secs()) {
                self.conns.remove(&key);
                self.session_keys.remove(&key);
            }
            return Err(WireError::RateLimited(key));
        }
        let expected_id = *self
            .expected_peer_ids
            .get(&key)
            .ok_or(WireError::InvalidConfig(
                "M-20: peer lacks explicit expected_peer_id binding",
            ))?;
        let link_key_ref = self.session_key_for_peer(&key)?.clone();
        let Some(conn) = self.conns.get_mut(&key) else {
            return Err(WireError::Io("peer not connected".into()));
        };
        let io_timeout = self.config.io_timeout;
        let max_frame_dur = self.config.max_frame_read_duration;
        let frame = match read_frame_tcp_bounded_checked(
            &mut conn.reader,
            &link_key_ref,
            io_timeout,
            max_frame_dur,
        ) {
            Ok(f) => f,
            Err((err, is_idle_zero_byte_timeout)) => {
                let is_timeout_io = matches!(&err, WireError::Io(msg) if {
                    let lo = msg.to_ascii_lowercase();
                    lo.contains("timed out")
                        || lo.contains("would block")
                        || lo.contains("resource temporarily unavailable")
                });
                let is_clean_eof_before_header = matches!(
                    &err,
                    WireError::Io(msg) if msg == "unexpected EOF before frame header"
                );
                if is_idle_zero_byte_timeout {
                    // M-20: Benign 0-byte idle timeout leaves TCP stream synchronized; do NOT drop or ban.
                } else if is_clean_eof_before_header {
                    // L-10: Clean 0-byte TCP EOF before byte 0 of frame header is a normal peer disconnect;
                    // drop the closed stream so the next send reconnects, WITHOUT penalizing ban score.
                    self.conns.remove(&key);
                    self.session_keys.remove(&key);
                } else if is_timeout_io {
                    // M-20: Single-read mid-frame partial timeout (below overall Slowloris deadline)
                    // desynchronizes the stream! Drop connection cleanly WITHOUT banning.
                    self.conns.remove(&key);
                    self.session_keys.remove(&key);
                } else {
                    // Always drop desynchronized TCP stream on framing/MAC/Slowloris-deadline error
                    // and score ban (M-08, M-21)!
                    self.conns.remove(&key);
                    self.session_keys.remove(&key);
                    let reason = match err {
                        WireError::InvalidMac => BanReason::AuthFailure,
                        WireError::FrameReadDeadlineExceeded => BanReason::RateLimitAbuse,
                        WireError::PayloadTooLarge { .. }
                        | WireError::InvalidMagic(_)
                        | WireError::UnknownOpcode(_)
                        | WireError::TrailingBytes { .. } => BanReason::MalformedMessage,
                        _ => BanReason::MalformedMessage,
                    };
                    self.bans.record_offense(&key, reason, now_secs());
                }
                return Err(err);
            }
        };
        // Reject MITM reflection (own local_sender_id echoed back!) and mismatched peer_sender_id (H-07, M-20).
        if frame.header.sender_id == self.config.local_sender_id
            || frame.header.sender_id != expected_id
        {
            self.conns.remove(&key);
            self.session_keys.remove(&key);
            self.bans.record_offense(&key, BanReason::AuthFailure, now_secs());
            return Err(WireError::InvalidMac);
        }
        let replay = self.replay_windows.entry(key.clone()).or_default();
        if let Err(e) = replay.check_and_mark(frame.header.sender_id, frame.header.seq_no) {
            if self.bans.record_offense(&key, BanReason::RateLimitAbuse, now_secs()) {
                self.conns.remove(&key);
                self.session_keys.remove(&key);
            }
            return Err(e);
        }
        Ok(frame)
    }

    /// Drop a broken connection and its ephemeral session key so the next connect negotiates a
    /// fresh 128-bit ephemeral session (`H-29`).
    pub fn disconnect_peer(&mut self, peer_addr: SocketAddr) {
        let key = peer_addr.to_string();
        self.conns.remove(&key);
        self.session_keys.remove(&key);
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
        // M-21: Enforce bounded WanDelayPipe queue capacity (`MAX_WAN_PIPE_QUEUE_CHUNKS`).
        let queue_full = queue
            .lock()
            .map(|g| g.0.len() >= MAX_WAN_PIPE_QUEUE_CHUNKS)
            .unwrap_or(true);
        if queue_full {
            thread::sleep(Duration::from_millis(1));
            continue;
        }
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
            let (mut stream, _) = listener.accept().unwrap();
            let _ = stream.set_nodelay(true);
            let (ses_key, _) =
                PeerTcpPool::accept_ephemeral_handshake(&mut stream, 99, 1, &server_key).unwrap();
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut writer = BufWriter::new(stream);
            for _ in 0..16u64 {
                let f = read_frame_bounded(&mut reader, &ses_key).unwrap();
                write_frame_vectored(
                    &mut writer,
                    WireMsgKind::DagVote,
                    0,
                    99,
                    f.header.seq_no,
                    &f.header.seq_no.to_le_bytes(),
                    &ses_key,
                )
                .unwrap();
                writer.flush().unwrap();
            }
        });

        // Wrap real TCP server behind a 20 ms one-way (40 ms RTT) speed-of-light delay pipe.
        let pipe = WanDelayPipe::spawn(server_addr, Duration::from_millis(20)).unwrap();
        let mut pool = PeerTcpPool::new_strict(PeerPoolConfig {
            local_sender_id: 1,
            max_in_flight_waves: 16,
            ..PeerPoolConfig::default()
        });
        pool.register_peer_key(pipe.listen_addr(), 99, key);
        pool.connect_peer(pipe.listen_addr()).unwrap();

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

        // Drain all 16 ACKs - total wall time should be ~1 RTT (~40-90 ms), NOT 16 * 40 ms = 640 ms!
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
            let (mut stream, _) = l_refl.accept().unwrap();
            let (ses_key, _) =
                PeerTcpPool::accept_ephemeral_handshake(&mut stream, 2, 1, &refl_key).unwrap();
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut writer = BufWriter::new(stream);
            let f = read_frame_bounded(&mut reader, &ses_key).unwrap();
            // Echo back with the SAME sender_id = 1 (reflection!)
            write_frame_vectored(
                &mut writer,
                f.header.kind,
                f.header.flags,
                f.header.sender_id,
                f.header.seq_no,
                &f.payload,
                &ses_key,
            )
            .unwrap();
            let _ = writer.flush();
        });
        let mut pool = PeerTcpPool::new_strict(PeerPoolConfig {
            local_sender_id: 1,
            io_timeout: Duration::from_millis(200),
            ..PeerPoolConfig::default()
        });
        pool.register_peer_key(refl_addr, 2, key_shared.clone());
        pool.send_pipelined(refl_addr, WireMsgKind::DagBatch, 0, b"hello", true)
            .unwrap();
        assert_eq!(pool.recv_frame(refl_addr), Err(WireError::InvalidMac));
        let _ = t_refl.join();

        // Server 2: sends seq 1 twice on the SAME ephemeral session -> MUST reject as ReplaySeq!
        let l_rep = TcpListener::bind("127.0.0.1:0").unwrap();
        let rep_addr = l_rep.local_addr().unwrap();
        let rep_key = key_shared.clone();
        let t_rep = thread::spawn(move || {
            let (mut stream, _) = l_rep.accept().unwrap();
            let (ses_key, _) =
                PeerTcpPool::accept_ephemeral_handshake(&mut stream, 2, 1, &rep_key).unwrap();
            write_frame_vectored(&mut stream, WireMsgKind::DagVote, 0, 2, 1, b"v1", &ses_key)
                .unwrap();
            write_frame_vectored(&mut stream, WireMsgKind::DagVote, 0, 2, 1, b"v1", &ses_key)
                .unwrap();
            let _ = stream.flush();
        });
        let mut pool2 = PeerTcpPool::new_strict(PeerPoolConfig {
            local_sender_id: 1,
            io_timeout: Duration::from_millis(120),
            ..PeerPoolConfig::default()
        });
        pool2.register_peer_key(rep_addr, 2, key_shared.clone());
        pool2.connect_peer(rep_addr).unwrap();
        assert_eq!(pool2.recv_frame(rep_addr).unwrap().header.seq_no, 1);
        assert!(matches!(
            pool2.recv_frame(rep_addr),
            Err(WireError::ReplaySeq { .. })
        ));
        let _ = t_rep.join();

        // Server 3: silent socket causing benign timeout -> must NOT ban peer (M-08)!
        let l_slow = TcpListener::bind("127.0.0.1:0").unwrap();
        let slow_addr = l_slow.local_addr().unwrap();
        let slow_key = key_shared.clone();
        let t_slow = thread::spawn(move || {
            let (mut s, _) = l_slow.accept().unwrap();
            let _ = PeerTcpPool::accept_ephemeral_handshake(&mut s, 2, 1, &slow_key).unwrap();
            thread::sleep(Duration::from_millis(350));
        });
        let mut pool3 = PeerTcpPool::new_strict(PeerPoolConfig {
            local_sender_id: 1,
            io_timeout: Duration::from_millis(40),
            ..PeerPoolConfig::default()
        });
        pool3.register_peer_key(slow_addr, 2, key_shared);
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

    #[test]
    fn test_wire_transport_m20_partial_timeout_and_m21_spdz_otp_and_ephemeral_session() {
        // M-21(a): SpdzBatch payloads MUST be OTP-encrypted on the wire and decrypted on decode!
        let key = WireLinkKey::generate();
        let secret_share = b"CONFIDENTIAL_SPDZ_SHARE_ALPHA_99887766".to_vec();
        let frame = WireFrameV3::seal(
            WireMsgKind::SpdzBatch,
            0,
            1,
            7,
            secret_share.clone(),
            &key,
        )
        .unwrap();
        assert_ne!(frame.header.flags & WIRE_FLAG_OTP_ENCRYPTED, 0);
        let wire_bytes = frame.encode_to_vec();
        // Plaintext secret MUST NOT appear on the wire!
        assert!(!wire_bytes.windows(secret_share.len()).any(|w| w == secret_share.as_slice()));
        let decoded = WireFrameV3::decode_and_verify(&wire_bytes, &key).unwrap();
        assert_eq!(decoded.payload, secret_share);

        // M-20: Partial mid-frame timeout (below overall Slowloris deadline) MUST drop the
        // desynchronized connection WITHOUT banning!
        let l_part = TcpListener::bind("127.0.0.1:0").unwrap();
        let part_addr = l_part.local_addr().unwrap();
        let part_key = key.clone();
        let t_part = thread::spawn(move || {
            let (mut s, _) = l_part.accept().unwrap();
            let _ = PeerTcpPool::accept_ephemeral_handshake(&mut s, 2, 1, &part_key).unwrap();
            // Send only 10 bytes of the 24-byte header then stall past io_timeout!
            let _ = s.write_all(b"VRM3\x01\x01\x00\x00\x10\x00");
            let _ = s.flush();
            thread::sleep(Duration::from_millis(200));
        });
        let mut pool_part = PeerTcpPool::new_strict(PeerPoolConfig {
            local_sender_id: 1,
            io_timeout: Duration::from_millis(40),
            max_frame_read_duration: Duration::from_secs(5),
            ..PeerPoolConfig::default()
        });
        pool_part.register_peer_key(part_addr, 2, key.clone());
        pool_part.connect_peer(part_addr).unwrap();
        assert!(matches!(pool_part.recv_frame(part_addr), Err(WireError::Io(_))));
        assert!(
            !pool_part.conns.contains_key(&part_addr.to_string()),
            "M-20: mid-frame partial timeout MUST drop desynchronized connection"
        );
        assert!(
            !pool_part.ban_manager().is_banned(&part_addr.to_string(), now_secs()),
            "M-20: mid-frame partial timeout must NOT ban the peer"
        );
        let _ = t_part.join();

        // H-29: Ephemeral 128-bit session-nonce handshake derives unique session keys per reconnect!
        let l_ses = TcpListener::bind("127.0.0.1:0").unwrap();
        let ses_addr = l_ses.local_addr().unwrap();
        let srv_base = key.clone();
        let t_ses = thread::spawn(move || {
            let mut session_ids = Vec::new();
            let mut key_scalars = Vec::new();
            for _ in 0..2 {
                let (mut s, _) = l_ses.accept().unwrap();
                let (s_key, sid) =
                    PeerTcpPool::accept_ephemeral_handshake(&mut s, 2, 1, &srv_base).unwrap();
                key_scalars.push(s_key.derive_frame_scalars(1, 1, WireMsgKind::SpdzBatch));
                let f = read_frame_bounded(&mut s, &s_key).unwrap();
                assert_eq!(f.payload, b"fresh-session");
                session_ids.push(sid);
            }
            assert_ne!(
                session_ids[0], session_ids[1],
                "H-29: reconnect must derive fresh 256-bit session ID"
            );
            assert_ne!(
                key_scalars[0], key_scalars[1],
                "H-29: reconnect at seq=1 must derive distinct CW-MAC/OTP scalars"
            );
        });
        let mut pool_ses = PeerTcpPool::new_strict(PeerPoolConfig {
            local_sender_id: 1,
            io_timeout: Duration::from_secs(2),
            ..PeerPoolConfig::default()
        });
        let n1 = pool_ses
            .connect_peer_with_ephemeral_handshake(ses_addr, 2, &key)
            .unwrap();
        pool_ses
            .send_pipelined(ses_addr, WireMsgKind::SpdzBatch, 0, b"fresh-session", true)
            .unwrap();
        let n2 = pool_ses
            .connect_peer_with_ephemeral_handshake(ses_addr, 2, &key)
            .unwrap();
        assert_ne!(n1, n2);
        pool_ses
            .send_pipelined(ses_addr, WireMsgKind::SpdzBatch, 0, b"fresh-session", true)
            .unwrap();
        let _ = t_ses.join();
    }

    #[test]
    fn test_h35_send_error_burns_seq_and_closes_stream_and_refuses_replay_eviction() {
        let key = WireLinkKey::generate();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();

        let key_srv = WireLinkKey::from_raw(key.master_r, key.master_s).unwrap();
        let accept_t = thread::spawn(move || {
            // Accept first connection, complete handshake, then close socket to force write/flush error.
            let (mut s1, _) = listener.accept().unwrap();
            let (_k1, sid1) =
                PeerTcpPool::accept_ephemeral_handshake(&mut s1, 2, 1, &key_srv).unwrap();
            drop(s1);
            // Accept second connection: MUST perform a fresh ephemeral handshake (new sid2 != sid1)
            // before transmitting so seq=1 on the new session uses completely fresh OTP/CW scalars!
            let (mut s2, _) = listener.accept().unwrap();
            let (k2, sid2) =
                PeerTcpPool::accept_ephemeral_handshake(&mut s2, 2, 1, &key_srv).unwrap();
            assert_ne!(sid1, sid2, "H-29: reconnect after write drop must establish fresh session");
            let f = read_frame_bounded(&mut s2, &k2).unwrap();
            f.header.seq_no
        });

        let mut pool = PeerTcpPool::new_strict(PeerPoolConfig {
            local_sender_id: 1,
            io_timeout: Duration::from_secs(2),
            ..PeerPoolConfig::default()
        });
        pool.register_peer_key(addr, 2, WireLinkKey::from_raw(key.master_r, key.master_s).unwrap());
        pool.connect_peer(addr).unwrap();
        // Give the server thread a moment to drop s1 so send fails on broken pipe/reset.
        thread::sleep(Duration::from_millis(25));
        let mut saw_err = false;
        let big_payload = vec![0xABu8; 64 * 1024];
        let mut last_attempted_seq = 0u64;
        for _ in 0..8 {
            match pool.send_pipelined(addr, WireMsgKind::SpdzBatch, 0, &big_payload, true) {
                Ok(s) => last_attempted_seq = s,
                Err(_) => {
                    saw_err = true;
                    break;
                }
            }
        }
        assert!(saw_err, "closed peer socket must trigger write/flush error");
        assert!(
            !pool.conns.contains_key(&addr.to_string()),
            "H-35: failed send_pipelined must unconditionally drop/close broken stream"
        );
        assert!(
            !pool.session_keys.contains_key(&addr.to_string()),
            "H-29: failed send_pipelined must drop stale ephemeral session key"
        );
        let next_seq_after_err = *pool.outbound_next_seq.get(&addr.to_string()).unwrap();
        assert!(
            next_seq_after_err > last_attempted_seq + 1,
            "H-35: failed send must still burn its seq_no (got next={next_seq_after_err}, last_ok={last_attempted_seq})"
        );

        // Retry reconnects cleanly with a brand-new 128-bit ephemeral session handshake!
        let seq_retry = pool
            .send_pipelined(addr, WireMsgKind::SpdzBatch, 0, b"after-drop", true)
            .unwrap();
        assert_eq!(seq_retry, 1);
        let recv_seq = accept_t.join().unwrap();
        assert_eq!(recv_seq, 1);

        // H-35(b): At MAX_REPLAY_WINDOWS, connect_peer MUST fail closed without evicting windows!
        let mut full_pool = PeerTcpPool::new_strict(PeerPoolConfig {
            local_sender_id: 1,
            io_timeout: Duration::from_secs(1),
            ..PeerPoolConfig::default()
        });
        for i in 0..MAX_REPLAY_WINDOWS {
            let fake_key = format!("10.0.{}.{}:9000", (i >> 8) & 0xFF, i & 0xFF);
            full_pool.outbound_next_seq.insert(fake_key.clone(), 42);
            full_pool
                .replay_windows
                .insert(fake_key, LinkReplayWindow::default());
        }
        let extra_addr: SocketAddr = "127.0.0.1:9".parse().unwrap();
        full_pool.register_peer_key(extra_addr, 7, WireLinkKey::generate());
        let err = full_pool.connect_peer(extra_addr).unwrap_err();
        assert!(matches!(err, WireError::InvalidConfig(_)));
        assert_eq!(full_pool.outbound_next_seq.len(), MAX_REPLAY_WINDOWS);
        assert_eq!(full_pool.outbound_next_seq.get("10.0.0.0:9000"), Some(&42));
    }

    #[test]
    fn test_m19_slowloris_frame_read_overall_wall_clock_deadline() {
        let key = WireLinkKey::generate();
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind slowloris listener");
        let addr = listener.local_addr().unwrap();

        // Trickle 1 byte every 25 ms (well below per-syscall 3 s timeout, but exceeds 80 ms frame deadline).
        let sender = thread::spawn(move || {
            let mut s = TcpStream::connect(addr).expect("connect slowloris");
            let mut hdr = [0u8; WIRE_HEADER_LEN];
            hdr[0..4].copy_from_slice(&WIRE_MAGIC);
            hdr[4] = WIRE_VERSION;
            hdr[5] = WireMsgKind::DagBatch as u8;
            hdr[8..12].copy_from_slice(&(1024u32).to_le_bytes());
            for &b in &hdr {
                if s.write_all(&[b]).is_err() {
                    break;
                }
                let _ = s.flush();
                thread::sleep(Duration::from_millis(25));
            }
        });

        let (srv, _) = listener.accept().expect("accept slowloris");
        let mut reader = BufReader::new(srv);
        let t0 = Instant::now();
        let res = read_frame_tcp_bounded_checked(
            &mut reader,
            &key,
            Duration::from_secs(3),
            Duration::from_millis(80),
        );
        let elapsed = t0.elapsed();
        drop(reader);
        let _ = sender.join();

        let (err, is_idle) = res.expect_err("M-19: Slowloris trickle must abort on overall deadline");
        assert!(!is_idle, "mid-frame Slowloris timeout must not be classified as idle");
        assert_eq!(
            err,
            WireError::FrameReadDeadlineExceeded,
            "M-21: expected dedicated FrameReadDeadlineExceeded variant, got {err:?}"
        );
        assert!(
            elapsed < Duration::from_millis(500),
            "M-19: Slowloris frame must abort near 80 ms deadline, took {elapsed:?}"
        );
    }

    #[test]
    fn test_l10_clean_eof_before_frame_header_does_not_ban_peer() {
        let key = WireLinkKey::generate();
        let srv_key = key.clone();
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind eof listener");
        let peer_addr = listener.local_addr().unwrap();

        // Peer completes ephemeral handshake and then cleanly closes at byte 0 of next frame.
        let server = thread::spawn(move || {
            for _ in 0..12 {
                if let Ok((mut stream, _)) = listener.accept() {
                    let _ = PeerTcpPool::accept_ephemeral_handshake(&mut stream, 2, 1, &srv_key);
                    drop(stream);
                }
            }
        });

        let mut pool = PeerTcpPool::new_strict(PeerPoolConfig {
            local_sender_id: 1,
            io_timeout: Duration::from_millis(500),
            ..PeerPoolConfig::default()
        });
        pool.register_peer_key(peer_addr, 2, key);

        for _ in 0..12 {
            pool.connect_peer(peer_addr).expect("connect peer");
            let err = pool
                .recv_frame(peer_addr)
                .expect_err("clean EOF should return WireError::Io");
            assert!(matches!(err, WireError::Io(_)));
            assert!(
                !pool.bans.is_banned(&peer_addr.to_string(), now_secs()),
                "L-10: clean 0-byte EOF before frame header must NOT ban peer"
            );
        }
        let _ = server.join();
    }

    #[test]
    fn test_r14_h29_m20_m21_no_fallback_key_mandatory_handshake_and_slowloris_ban() {
        let base_key = WireLinkKey::generate();

        // M-20: Unregistered peer MUST fail closed (no pool-wide fallback key!).
        let l_unreg = TcpListener::bind("127.0.0.1:0").unwrap();
        let unreg_addr = l_unreg.local_addr().unwrap();
        let mut pool_unreg = PeerTcpPool::new(
            PeerPoolConfig {
                local_sender_id: 1,
                io_timeout: Duration::from_millis(200),
                ..PeerPoolConfig::default()
            },
            base_key.clone(),
        );
        assert!(
            matches!(
                pool_unreg.connect_peer(unreg_addr),
                Err(WireError::InvalidConfig(_))
            ),
            "M-20: connect_peer without explicit per-peer registration must fail closed"
        );
        assert!(
            matches!(
                pool_unreg.send_pipelined(unreg_addr, WireMsgKind::DagBatch, 0, b"hi", true),
                Err(WireError::InvalidConfig(_))
            ),
            "M-20: send_pipelined without explicit per-peer registration must fail closed"
        );

        // M-20(b): Spoofing another validator's sender_id on a registered peer link MUST be rejected!
        let l_spoof = TcpListener::bind("127.0.0.1:0").unwrap();
        let spoof_addr = l_spoof.local_addr().unwrap();
        let spoof_key = base_key.clone();
        let t_spoof = thread::spawn(move || {
            let (mut s, _) = l_spoof.accept().unwrap();
            let (ses_key, _) =
                PeerTcpPool::accept_ephemeral_handshake(&mut s, 2, 1, &spoof_key).unwrap();
            // Send authenticated frame claiming sender_id = 99 (spoofing another validator!).
            write_frame_vectored(&mut s, WireMsgKind::DagVote, 0, 99, 1, b"spoof", &ses_key)
                .unwrap();
            let _ = s.flush();
        });
        let mut pool_spoof = PeerTcpPool::new_strict(PeerPoolConfig {
            local_sender_id: 1,
            io_timeout: Duration::from_millis(500),
            ..PeerPoolConfig::default()
        });
        pool_spoof.register_peer_key(spoof_addr, 2, base_key.clone());
        pool_spoof.connect_peer(spoof_addr).unwrap();
        assert_eq!(
            pool_spoof.recv_frame(spoof_addr),
            Err(WireError::InvalidMac),
            "M-20: frame with wrong sender_id must be rejected"
        );
        let _ = t_spoof.join();

        // H-29: Simulated process restart (two brand-new PeerTcpPool instances with the SAME static
        // pairwise key) MUST produce completely distinct encrypted SPDZ ciphertexts and CW-MAC tags
        // at seq = 1 (eliminating two-time-pad PT_1 ^ PT_2 and CW key recovery)!
        let l_restart = TcpListener::bind("127.0.0.1:0").unwrap();
        let restart_addr = l_restart.local_addr().unwrap();
        let srv_k = base_key.clone();
        let t_restart = thread::spawn(move || {
            let mut raw_frames = Vec::new();
            for _ in 0..2 {
                let (mut s, _) = l_restart.accept().unwrap();
                let (ses_key, _) =
                    PeerTcpPool::accept_ephemeral_handshake(&mut s, 2, 1, &srv_k).unwrap();
                let f = read_frame_bounded(&mut s, &ses_key).unwrap();
                assert_eq!(f.header.seq_no, 1);
                assert_eq!(f.payload, b"TOP_SECRET_SPDZ_SHARE_SAME_MSG");
                raw_frames.push((f.mac, ses_key.derive_frame_scalars(1, 1, WireMsgKind::SpdzBatch)));
            }
            raw_frames
        });
        for _ in 0..2 {
            // Fresh PeerTcpPool instance simulating full process restart with identical static key!
            let mut restarted_pool = PeerTcpPool::new_strict(PeerPoolConfig {
                local_sender_id: 1,
                io_timeout: Duration::from_secs(2),
                ..PeerPoolConfig::default()
            });
            restarted_pool.register_peer_key(restart_addr, 2, base_key.clone());
            let seq = restarted_pool
                .send_pipelined(
                    restart_addr,
                    WireMsgKind::SpdzBatch,
                    0,
                    b"TOP_SECRET_SPDZ_SHARE_SAME_MSG",
                    true,
                )
                .unwrap();
            assert_eq!(seq, 1);
        }
        let observed = t_restart.join().unwrap();
        assert_ne!(
            observed[0].0, observed[1].0,
            "H-29: restarted node at seq=1 MUST NOT emit identical CW-MAC tag"
        );
        assert_ne!(
            observed[0].1, observed[1].1,
            "H-29: restarted node at seq=1 MUST NOT reuse CW/OTP scalars"
        );

        // M-21: Slowloris wall-clock deadline expiry MUST return FrameReadDeadlineExceeded AND
        // score a PeerBanManager offense (eventually banning repeat Slowloris peers)!
        let l_loris = TcpListener::bind("127.0.0.1:0").unwrap();
        l_loris.set_nonblocking(true).unwrap();
        let loris_addr = l_loris.local_addr().unwrap();
        let loris_key = base_key.clone();
        let loris_stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let loris_stop_srv = loris_stop.clone();
        let t_loris = thread::spawn(move || {
            while !loris_stop_srv.load(std::sync::atomic::Ordering::Relaxed) {
                let (mut s, _) = match l_loris.accept() {
                    Ok(pair) => pair,
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                        continue;
                    }
                    Err(_) => break,
                };
                let _ = s.set_nonblocking(false);
                if PeerTcpPool::accept_ephemeral_handshake(&mut s, 2, 1, &loris_key).is_err() {
                    continue;
                }
                let mut hdr = [0u8; WIRE_HEADER_LEN];
                hdr[0..4].copy_from_slice(&WIRE_MAGIC);
                hdr[4] = WIRE_VERSION;
                hdr[5] = WireMsgKind::DagBatch as u8;
                hdr[8..12].copy_from_slice(&(1024u32).to_le_bytes());
                for &b in &hdr {
                    if loris_stop_srv.load(std::sync::atomic::Ordering::Relaxed)
                        || s.write_all(&[b]).is_err()
                    {
                        break;
                    }
                    let _ = s.flush();
                    thread::sleep(Duration::from_millis(20));
                }
            }
        });
        let mut pool_loris = PeerTcpPool::new_strict(PeerPoolConfig {
            local_sender_id: 1,
            io_timeout: Duration::from_secs(2),
            max_frame_read_duration: Duration::from_millis(60),
            ..PeerPoolConfig::default()
        });
        pool_loris.register_peer_key(loris_addr, 2, base_key);
        let mut banned = false;
        for _ in 0..10 {
            match pool_loris.connect_peer(loris_addr) {
                Err(WireError::PeerBanned(_)) => {
                    banned = true;
                    break;
                }
                Ok(()) => {}
                Err(other) => panic!("unexpected connect error: {other:?}"),
            }
            let err = pool_loris.recv_frame(loris_addr).unwrap_err();
            assert_eq!(
                err,
                WireError::FrameReadDeadlineExceeded,
                "M-21: Slowloris deadline must surface FrameReadDeadlineExceeded"
            );
            if pool_loris.ban_manager().is_banned(&loris_addr.to_string(), now_secs()) {
                banned = true;
                break;
            }
        }
        assert!(
            banned,
            "M-21: repeated Slowloris deadline violations MUST trigger PeerBanManager ban"
        );
        loris_stop.store(true, std::sync::atomic::Ordering::Relaxed);
        drop(pool_loris);
        let _ = t_loris.join();
    }
}
