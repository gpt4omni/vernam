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
// Live Batched Wave Engine (`VRWV` Codec, WOTS+ Delegated Session Auth,
// Parallel AVX-512IFMA CW-MAC Verifier, Group-Commit Binary WAL, and
// Persistent Keep-Alive P2P Wave Replicator)
// ============================================================================

pub mod live_wave {
    use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
    use std::fmt;
    use std::fs::{self, File, OpenOptions};
    use std::io::{self, IoSlice, Read, Seek, SeekFrom, Write};
    use std::net::{SocketAddr, TcpStream, ToSocketAddrs};
    #[cfg(unix)]
    use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
    use std::path::{Path, PathBuf};
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
    use std::sync::{Arc, Condvar, Mutex};
    use std::thread::{self, JoinHandle};
    use std::time::{Duration, Instant};

    use crate::address::VernamAddress;
    use crate::blake3::Domain;
    use crate::field::{PRIME_P, add_mod, ct_eq_16, mul_mod, reduce, zeroize_slice, zeroize_u128};
    use crate::keccak::{Sha3_256, ct_eq_32};
    use crate::ots_session::{MAX_COMPACT_AMOUNT, SessionDelegationCert, SessionLane};
    use crate::ots_sig::SpentLeafRegistry;
    use crate::safety_finality::{ValidatorAuthRegistry, domain_digest_256};
    use crate::simd_field::verify_wc_tx_batch_8x;
    use crate::tokenomics::{BPS_DENOMINATOR, DEFAULT_FEE_BURN_BPS, MAX_SUPPLY};
    use crate::uss_it::UssVerifierKeyStore;

    use super::{WireLinkKey, WireMsgKind, cw_mac_two_slices};

    /// Compact binary wave magic (`"VRWV"`).
    pub const WAVE_MAGIC: [u8; 4] = *b"VRWV";

    /// Current binary wave wire version. Version 2 replaced SHA3-256 and SHAKE256 with BLAKE3 in
    /// payment pads and wave hashes.
    pub const WAVE_VERSION: u8 = 2;

    /// Oldest wave version still accepted from this node's own WAL, never from the network.
    const OLDEST_LOGGED_WAVE_VERSION: u8 = 1;

    /// Fixed wave header length in bytes.
    pub const WAVE_HEADER_LEN: usize = 36;

    /// Fixed per-transaction compact binary record size in bytes (`4 + 4 + 8 + 8 + 4 + 16 = 44`).
    pub const WAVE_TX_LEN: usize = 44;

    /// Trailing P2P validator auth envelope size (`validator_id(8) + seq_no(8) + mac(16) = 32`).
    pub const WAVE_P2P_AUTH_LEN: usize = 32;

    /// Header flag bit 0: payload carries trailing validator P2P authentication envelope.
    pub const WAVE_FLAG_P2P_AUTH: u8 = 1 << 0;

    /// Maximum transactions allowed in a single binary wave (`16,384` txs = ~704 KiB).
    pub const MAX_WAVE_TXS: usize = 16_384;

    /// Hard upper bound on HTTP body size for `/tx/wave` and `/p2p/wave` (2 MiB).
    pub const MAX_WAVE_BODY_BYTES: usize = 2 * 1024 * 1024;

    /// Compact binary session registration magic (`"VRSR"`).
    pub const SESSION_REG_MAGIC: [u8; 4] = *b"VRSR";

    /// Current binary session registration wire version.
    pub const SESSION_REG_VERSION: u8 = 1;

    /// Hard upper bound on `/session/register` and `/p2p/session` payload size (32 KiB).
    pub const MAX_SESSION_REG_BYTES: usize = 32 * 1024;

    /// Maximum flat-indexed wave ledger accounts (`0..65_536`).
    pub const MAX_WAVE_ACCOUNTS: usize = 65_536;

    /// Maximum active registered WOTS+-delegated wave sessions per node.
    pub const MAX_ACTIVE_WAVE_SESSIONS: usize = 16_384;

    /// Maximum deduplicated wave hashes/IDs retained in RAM (bounded ring buffer).
    pub const MAX_SEEN_WAVES: usize = 65_536;

    /// Append-only group-commit WAL record magic (`"VWL2"`, BLAKE3 checksum).
    pub const WAVE_WAL_MAGIC: [u8; 4] = *b"VWL2";

    /// Magic of WAL records written before BLAKE3 (`"VWAL"`, SHA3-256 checksum). They are still
    /// replayed, because an unknown record makes replay cut the file off at that point.
    const WAVE_WAL_MAGIC_SHA3: [u8; 4] = *b"VWAL";

    const WAVE_PAD_BLOCK: Domain = Domain::new("Vernam wave payment pad block V2");
    const WAVE_TXS: Domain = Domain::new("Vernam wave transactions V2");
    const WAVE_HASH: Domain = Domain::new("Vernam wave hash V2");
    const P2P_WAVE_AUTH: Domain = Domain::new("Vernam wave P2P envelope V2");
    const P2P_SESSION_AUTH: Domain = Domain::new("Vernam session P2P envelope V2");
    const P2P_SESSION_CORE: Domain = Domain::new("Vernam session P2P payload V2");
    const WAL_PAYLOAD: Domain = Domain::new("Vernam wave WAL payload V2");
    const WAL_RECORD: Domain = Domain::new("Vernam wave WAL record V2");
    const WAVE_STATE: Domain = Domain::new("Vernam wave state digest V2");

    /// WAL record kind: genesis funding allocation.
    const WAL_KIND_GENESIS_FUND: u8 = 1;
    /// WAL record kind: WOTS+-verified session delegation registration.
    const WAL_KIND_SESSION_REG: u8 = 2;
    /// WAL record kind: committed authenticated wave.
    const WAL_KIND_WAVE_COMMIT: u8 = 3;

    /// Maximum queued async replication jobs per peer.
    const MAX_PEER_REPLICATION_QUEUE: usize = 256;

    /// Maximum HTTP requests served on one keep-alive connection.
    pub const MAX_HTTP_KEEPALIVE_REQUESTS: usize = 10_000;

    /// Idle read timeout between requests on a keep-alive HTTP connection.
    pub const HTTP_KEEPALIVE_IDLE_TIMEOUT: Duration = Duration::from_secs(2);

    /// Sliding anti-replay window width for peer P2P wave/session authentication.
    const P2P_WAVE_REPLAY_WINDOW: usize = 4_096;

    #[cfg(all(
        target_os = "linux",
        any(
            target_arch = "aarch64",
            target_arch = "arm",
            target_arch = "powerpc",
            target_arch = "powerpc64"
        )
    ))]
    const UNIX_O_NOFOLLOW: i32 = 0o100000;

    #[cfg(all(
        target_os = "linux",
        not(any(
            target_arch = "aarch64",
            target_arch = "arm",
            target_arch = "powerpc",
            target_arch = "powerpc64"
        ))
    ))]
    const UNIX_O_NOFOLLOW: i32 = 0o400000;

    #[cfg(any(
        target_os = "macos",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    ))]
    const UNIX_O_NOFOLLOW: i32 = 0x0100;

    #[cfg(all(
        unix,
        not(any(
            target_os = "linux",
            target_os = "macos",
            target_os = "freebsd",
            target_os = "openbsd",
            target_os = "netbsd",
            target_os = "dragonfly"
        ))
    ))]
    const UNIX_O_NOFOLLOW: i32 = 0;

    /// Errors returned by binary wave decoding, parallel crypto verification, state apply, or WAL.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum WaveError {
        PayloadTooLarge { actual: usize, max: usize },
        Malformed(String),
        ChainIdMismatch { expected: u64, got: u64 },
        MissingPeerAuth,
        UnauthorizedPeer(String),
        UnknownSession(u32),
        SessionExpired {
            session_id: u32,
            current_epoch: u64,
            expiry_epoch: u64,
        },
        InvalidMac { tx_index: usize },
        NonceMismatch {
            tx_index: usize,
            session_id: u32,
            expected: u64,
            got: u64,
        },
        SeqCapExceeded {
            tx_index: usize,
            session_id: u32,
            nonce: u64,
            max_seq: u64,
        },
        SpendCapExceeded {
            tx_index: usize,
            session_id: u32,
            attempted: u64,
            max_cap: u64,
        },
        InsufficientBalance {
            tx_index: usize,
            account_id: u32,
            balance: u64,
            needed: u64,
        },
        InvalidAmount { tx_index: usize },
        InvalidRecipient { tx_index: usize, recipient_id: u32 },
        BalanceOverflow { tx_index: usize },
        SupplyInvariantViolation(String),
        SessionRegistrationFailed(String),
        WalPersistenceError(String),
        SafetyFrozen,
    }

    impl WaveError {
        /// Map this wave error to a canonical HTTP `(status_code, status_text)` pair.
        pub fn http_status(&self) -> (u16, &'static str) {
            match self {
                Self::PayloadTooLarge { .. } => (413, "Payload Too Large"),
                Self::MissingPeerAuth => (401, "Unauthorized"),
                Self::UnauthorizedPeer(_)
                | Self::SessionExpired { .. }
                | Self::InvalidMac { .. }
                | Self::SeqCapExceeded { .. }
                | Self::SpendCapExceeded { .. } => (403, "Forbidden"),
                Self::NonceMismatch { .. } => (409, "Conflict"),
                Self::SafetyFrozen => (503, "Service Unavailable"),
                Self::SupplyInvariantViolation(_) | Self::WalPersistenceError(_) => {
                    (500, "Internal Server Error")
                }
                Self::Malformed(_)
                | Self::ChainIdMismatch { .. }
                | Self::UnknownSession(_)
                | Self::InsufficientBalance { .. }
                | Self::InvalidAmount { .. }
                | Self::InvalidRecipient { .. }
                | Self::BalanceOverflow { .. }
                | Self::SessionRegistrationFailed(_) => (400, "Bad Request"),
            }
        }
    }

    impl fmt::Display for WaveError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                Self::PayloadTooLarge { actual, max } => {
                    write!(f, "wave payload too large: {actual} bytes > max {max} bytes")
                }
                Self::Malformed(msg) => write!(f, "malformed wave payload: {msg}"),
                Self::ChainIdMismatch { expected, got } => {
                    write!(f, "wave chain_id mismatch: expected {expected}, got {got}")
                }
                Self::MissingPeerAuth => {
                    write!(f, "hardened /p2p/wave requires authenticated validator envelope")
                }
                Self::UnauthorizedPeer(msg) => write!(f, "unauthorized P2P wave peer: {msg}"),
                Self::UnknownSession(sid) => write!(f, "unknown wave session_id {sid}"),
                Self::SessionExpired {
                    session_id,
                    current_epoch,
                    expiry_epoch,
                } => write!(
                    f,
                    "wave session {session_id} expired: current_epoch {current_epoch} > expiry_epoch {expiry_epoch}"
                ),
                Self::InvalidMac { tx_index } => {
                    write!(f, "invalid 127-bit Carter-Wegman MAC at tx index {tx_index}")
                }
                Self::NonceMismatch {
                    tx_index,
                    session_id,
                    expected,
                    got,
                } => write!(
                    f,
                    "replayed or out-of-order nonce at tx index {tx_index} for session {session_id}: expected {expected}, got {got}"
                ),
                Self::SeqCapExceeded {
                    tx_index,
                    session_id,
                    nonce,
                    max_seq,
                } => write!(
                    f,
                    "session {session_id} seq cap exceeded at tx index {tx_index}: nonce {nonce} >= max_seq {max_seq}"
                ),
                Self::SpendCapExceeded {
                    tx_index,
                    session_id,
                    attempted,
                    max_cap,
                } => write!(
                    f,
                    "session {session_id} spend cap exceeded at tx index {tx_index}: attempted {attempted} > max_spend_cap {max_cap}"
                ),
                Self::InsufficientBalance {
                    tx_index,
                    account_id,
                    balance,
                    needed,
                } => write!(
                    f,
                    "insufficient balance at tx index {tx_index} for account {account_id}: have {balance}, need {needed}"
                ),
                Self::InvalidAmount { tx_index } => {
                    write!(f, "invalid amount (zero or > 2^56-1) at tx index {tx_index}")
                }
                Self::InvalidRecipient {
                    tx_index,
                    recipient_id,
                } => write!(
                    f,
                    "invalid recipient account {recipient_id} at tx index {tx_index}"
                ),
                Self::BalanceOverflow { tx_index } => {
                    write!(f, "recipient balance overflow at tx index {tx_index}")
                }
                Self::SupplyInvariantViolation(msg) => {
                    write!(f, "supply conservation invariant violated: {msg}")
                }
                Self::SessionRegistrationFailed(msg) => {
                    write!(f, "session registration failed: {msg}")
                }
                Self::WalPersistenceError(msg) => {
                    write!(f, "wave group-commit WAL persistence failed: {msg}")
                }
                Self::SafetyFrozen => {
                    write!(f, "chain halted under Emergency Safety Freeze")
                }
            }
        }
    }

    impl std::error::Error for WaveError {}

    /// Compact 44-byte authenticated transaction inside a [`BinaryWave`].
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct WaveTx {
        pub session_id: u32,
        pub recipient_id: u32,
        pub amount: u64,
        pub nonce: u64,
        pub fee_vern: u32,
        pub mac_tag: [u8; 16],
    }

    impl WaveTx {
        /// Pack `(session_id, recipient_id, amount)` into canonical `w0 < 2^120 < PRIME_P`
        /// and `(nonce, fee_vern)` into canonical `w1 < 2^96 < 2^104`.
        #[inline(always)]
        pub fn pack_words(&self) -> Option<(u128, u128)> {
            if self.amount == 0 || self.amount > MAX_COMPACT_AMOUNT {
                return None;
            }
            let w0 = (self.session_id as u128)
                | ((self.recipient_id as u128) << 32)
                | ((self.amount as u128) << 64);
            let w1 = (self.nonce as u128) | ((self.fee_vern as u128) << 64);
            Some((w0, w1))
        }

        #[inline(always)]
        pub fn write_to(&self, out: &mut Vec<u8>) {
            out.extend_from_slice(&self.session_id.to_le_bytes());
            out.extend_from_slice(&self.recipient_id.to_le_bytes());
            out.extend_from_slice(&self.amount.to_le_bytes());
            out.extend_from_slice(&self.nonce.to_le_bytes());
            out.extend_from_slice(&self.fee_vern.to_le_bytes());
            out.extend_from_slice(&self.mac_tag);
        }

        #[inline(always)]
        pub fn read_from(slice: &[u8]) -> Self {
            debug_assert_eq!(slice.len(), WAVE_TX_LEN);
            let session_id = u32::from_le_bytes(slice[0..4].try_into().unwrap());
            let recipient_id = u32::from_le_bytes(slice[4..8].try_into().unwrap());
            let amount = u64::from_le_bytes(slice[8..16].try_into().unwrap());
            let nonce = u64::from_le_bytes(slice[16..24].try_into().unwrap());
            let fee_vern = u32::from_le_bytes(slice[24..28].try_into().unwrap());
            let mut mac_tag = [0u8; 16];
            mac_tag.copy_from_slice(&slice[28..44]);
            Self {
                session_id,
                recipient_id,
                amount,
                nonce,
                fee_vern,
                mac_tag,
            }
        }
    }

    /// Trailing 32-byte authenticated validator peer envelope for `/p2p/wave` and `/p2p/session`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct WaveP2pAuth {
        pub validator_id: u64,
        pub seq_no: u64,
        pub mac: [u8; 16],
    }

    impl WaveP2pAuth {
        pub fn write_to(&self, out: &mut Vec<u8>) {
            out.extend_from_slice(&self.validator_id.to_le_bytes());
            out.extend_from_slice(&self.seq_no.to_le_bytes());
            out.extend_from_slice(&self.mac);
        }

        pub fn read_from(slice: &[u8]) -> Self {
            debug_assert_eq!(slice.len(), WAVE_P2P_AUTH_LEN);
            let validator_id = u64::from_le_bytes(slice[0..8].try_into().unwrap());
            let seq_no = u64::from_le_bytes(slice[8..16].try_into().unwrap());
            let mut mac = [0u8; 16];
            mac.copy_from_slice(&slice[16..32]);
            Self {
                validator_id,
                seq_no,
                mac,
            }
        }
    }

    /// Compute the deterministic `session_key_root` committed inside a WOTS+-signed
    /// [`SessionDelegationCert`], binding `session_id` and `cw_mac_key_seed`.
    pub fn compute_session_key_root(session_id: u32, cw_mac_key_seed: &[u8; 32]) -> [u8; 32] {
        domain_digest_256(
            b"VRNM_WAVE_SESSION_KEY_ROOT_V1",
            &[&session_id.to_le_bytes(), cw_mac_key_seed],
        )
    }

    /// Derive canonical session Wegman-Carter polynomial evaluation keys `(r1, r2)` in `F_p*`
    /// and 256-bit one-time pad PRF seed `pad_seed`, bound to `(chain_id, session_id, cert_id)`.
    pub fn derive_session_cw_keys(
        chain_id: u64,
        session_id: u32,
        cert_id: &[u8; 32],
        cw_mac_key_seed: &[u8; 32],
    ) -> (u128, u128, [u8; 32]) {
        let mut d1 = domain_digest_256(
            b"VRNM_WAVE_SESS_R1_V1",
            &[
                &chain_id.to_le_bytes(),
                &session_id.to_le_bytes(),
                cert_id,
                cw_mac_key_seed,
            ],
        );
        let mut d2 = domain_digest_256(
            b"VRNM_WAVE_SESS_R2_V1",
            &[
                &chain_id.to_le_bytes(),
                &session_id.to_le_bytes(),
                cert_id,
                cw_mac_key_seed,
            ],
        );
        let pad_seed = domain_digest_256(
            b"VRNM_WAVE_SESS_PAD_V1",
            &[
                &chain_id.to_le_bytes(),
                &session_id.to_le_bytes(),
                cert_id,
                cw_mac_key_seed,
            ],
        );
        let mut r1 = reduce(u128::from_le_bytes(d1[0..16].try_into().unwrap()));
        if r1 == 0 {
            r1 = 1;
        }
        let mut r2 = reduce(u128::from_le_bytes(d2[0..16].try_into().unwrap()));
        if r2 == 0 {
            r2 = 1;
        }
        zeroize_slice(&mut d1);
        zeroize_slice(&mut d2);
        (r1, r2, pad_seed)
    }

    /// Derive 8 strictly independent canonical `F_(2^127 - 1)` one-time additive pads for nonces
    /// `block_idx * 8 .. block_idx * 8 + 8` from two 64-byte `BLAKE3` output blocks.
    #[inline]
    pub fn derive_pad_block_8(pad_seed: &[u8; 32], block_idx: u64) -> [u128; 8] {
        let mut input = [0u8; 40];
        input[0..32].copy_from_slice(pad_seed);
        input[32..40].copy_from_slice(&block_idx.to_le_bytes());
        let mut raw = [0u8; 128];
        WAVE_PAD_BLOCK.fill(&input, &mut raw);

        let mut pads = [0u128; 8];
        for (pad, bytes) in pads.iter_mut().zip(raw.as_chunks::<16>().0) {
            *pad = reduce(u128::from_le_bytes(*bytes));
        }
        zeroize_slice(&mut raw);
        zeroize_slice(&mut input);
        pads
    }

    /// Derive the single-use canonical pad `s` in `F_(2^127 - 1)` for a specific `nonce`.
    #[inline]
    pub fn derive_tx_pad(pad_seed: &[u8; 32], nonce: u64) -> u128 {
        let block = derive_pad_block_8(pad_seed, nonce >> 3);
        block[(nonce & 7) as usize]
    }

    /// Compute the canonical 127-bit Wegman-Carter MAC tag for a single [`WaveTx`].
    #[inline]
    pub fn compute_wave_tx_mac(r1: u128, r2: u128, pad_s: u128, tx: &WaveTx) -> Option<[u8; 16]> {
        let (w0, w1) = tx.pack_words()?;
        let t = add_mod(add_mod(mul_mod(w0, r1), mul_mod(w1, r2)), pad_s);
        Some(t.to_le_bytes())
    }

    /// Sign a slice of transactions belonging to the same session in place, caching 8 pads per
    /// pad block for maximal client / benchmark signing speed.
    pub fn sign_wave_txs_for_session(
        r1: u128,
        r2: u128,
        pad_seed: &[u8; 32],
        txs: &mut [WaveTx],
    ) -> Result<(), WaveError> {
        let mut cached_blk: Option<(u64, [u128; 8])> = None;
        for (idx, tx) in txs.iter_mut().enumerate() {
            let blk_id = tx.nonce >> 3;
            let pads = match cached_blk {
                Some((id, p)) if id == blk_id => p,
                _ => {
                    let p = derive_pad_block_8(pad_seed, blk_id);
                    cached_blk = Some((blk_id, p));
                    p
                }
            };
            let pad_s = pads[(tx.nonce & 7) as usize];
            tx.mac_tag = compute_wave_tx_mac(r1, r2, pad_s, tx)
                .ok_or(WaveError::InvalidAmount { tx_index: idx })?;
        }
        if let Some((_, ref mut p)) = cached_blk {
            for elem in p.iter_mut() {
                zeroize_u128(elem);
            }
        }
        Ok(())
    }

    /// Compute the per-`seq_no` single-use Carter-Wegman P2P MAC binding `(domain, validator_id,
    /// seq_no, core_digest)` under `key`. `core_digest` is the BLAKE3 digest of the payload without
    /// its envelope.
    pub fn compute_p2p_envelope_mac(
        key: &WireLinkKey,
        domain: &Domain,
        validator_id: u64,
        seq_no: u64,
        core_digest: &[u8; 32],
    ) -> [u8; 16] {
        let mut bound = [0u8; 48];
        bound[0..8].copy_from_slice(&validator_id.to_le_bytes());
        bound[8..16].copy_from_slice(&seq_no.to_le_bytes());
        bound[16..48].copy_from_slice(core_digest);
        let digest = domain.hash(&bound);
        let (mut r, mut s) = key.derive_frame_scalars(validator_id as u32, seq_no, WireMsgKind::DagBatch);
        let mut hdr = [0u8; 16];
        hdr[0..8].copy_from_slice(&validator_id.to_le_bytes());
        hdr[8..16].copy_from_slice(&seq_no.to_le_bytes());
        let tag = cw_mac_two_slices(r, s, &hdr, &digest);
        zeroize_u128(&mut r);
        zeroize_u128(&mut s);
        tag
    }

    /// Decoded compact binary wave (`Magic = "VRWV"`, version `2`).
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct BinaryWave {
        pub wave_id: u64,
        pub chain_id: u64,
        pub timestamp_secs: u64,
        pub txs: Vec<WaveTx>,
        pub p2p_auth: Option<WaveP2pAuth>,
    }

    impl BinaryWave {
        /// Encode the wave core (header with `flags = 0` + all `tx_count` compact 44-byte txs).
        pub fn encode_core(&self) -> Vec<u8> {
            let mut out = Vec::with_capacity(WAVE_HEADER_LEN + self.txs.len() * WAVE_TX_LEN);
            out.extend_from_slice(&WAVE_MAGIC);
            out.push(WAVE_VERSION);
            out.push(0u8);
            out.extend_from_slice(&0u16.to_le_bytes());
            out.extend_from_slice(&self.wave_id.to_le_bytes());
            out.extend_from_slice(&self.chain_id.to_le_bytes());
            out.extend_from_slice(&(self.txs.len() as u32).to_le_bytes());
            out.extend_from_slice(&self.timestamp_secs.to_le_bytes());
            for tx in &self.txs {
                tx.write_to(&mut out);
            }
            out
        }

        /// Encode this wave, including trailing P2P auth envelope if present.
        pub fn encode(&self) -> Vec<u8> {
            let mut out = self.encode_core();
            if let Some(auth) = self.p2p_auth {
                out[5] |= WAVE_FLAG_P2P_AUTH;
                auth.write_to(&mut out);
            }
            out
        }

        /// Encode this wave with a fresh single-use validator P2P authentication envelope.
        pub fn encode_with_p2p_auth(
            &self,
            validator_id: u64,
            seq_no: u64,
            key: &WireLinkKey,
        ) -> Vec<u8> {
            let mut out = self.encode_core();
            let mac = compute_p2p_envelope_mac(
                key,
                &P2P_WAVE_AUTH,
                validator_id,
                seq_no,
                &Self::wave_hash_from_core(&out),
            );
            out[5] |= WAVE_FLAG_P2P_AUTH;
            WaveP2pAuth {
                validator_id,
                seq_no,
                mac,
            }
            .write_to(&mut out);
            out
        }

        /// Compute canonical BLAKE3 wave hash over the un-enveloped core bytes.
        pub fn wave_hash(&self) -> [u8; 32] {
            let core = self.encode_core();
            Self::wave_hash_from_core(&core)
        }

        /// Compute canonical BLAKE3 wave hash directly from encoded core bytes: a hash of the
        /// 36-byte header (with `flags = 0`, so the P2P envelope never matters) and the digest of
        /// all transactions.
        pub fn wave_hash_from_core(core: &[u8]) -> [u8; 32] {
            let (header, txs) = core.split_at(core.len().min(WAVE_HEADER_LEN));
            let mut buf = [0u8; WAVE_HEADER_LEN + 32];
            buf[..header.len()].copy_from_slice(header);
            buf[5] = 0;
            buf[WAVE_HEADER_LEN..].copy_from_slice(&WAVE_TXS.hash(txs));
            WAVE_HASH.hash(&buf)
        }

        /// Strictly decode a binary `VRWV` wave, enforcing hard size and tx-count bounds BEFORE
        /// allocating the transaction vector.
        pub fn decode(bytes: &[u8]) -> Result<(Self, [u8; 32]), WaveError> {
            Self::decode_since(bytes, WAVE_VERSION)
        }

        /// Decode a wave from this node's own WAL, which may predate the current version. Its
        /// payments were verified before they were logged.
        fn decode_logged(bytes: &[u8]) -> Result<(Self, [u8; 32]), WaveError> {
            Self::decode_since(bytes, OLDEST_LOGGED_WAVE_VERSION)
        }

        fn decode_since(bytes: &[u8], oldest: u8) -> Result<(Self, [u8; 32]), WaveError> {
            if bytes.len() > MAX_WAVE_BODY_BYTES {
                return Err(WaveError::PayloadTooLarge {
                    actual: bytes.len(),
                    max: MAX_WAVE_BODY_BYTES,
                });
            }
            if bytes.len() < WAVE_HEADER_LEN {
                return Err(WaveError::Malformed("wave shorter than 36-byte header".into()));
            }
            if bytes[0..4] != WAVE_MAGIC {
                return Err(WaveError::Malformed("invalid wave magic (expected VRWV)".into()));
            }
            if !(oldest..=WAVE_VERSION).contains(&bytes[4]) {
                return Err(WaveError::Malformed(format!(
                    "unsupported wave version {}",
                    bytes[4]
                )));
            }
            let flags = bytes[5];
            if (flags & !WAVE_FLAG_P2P_AUTH) != 0 {
                return Err(WaveError::Malformed(format!("unknown wave flags 0x{flags:02x}")));
            }
            let reserved = u16::from_le_bytes(bytes[6..8].try_into().unwrap());
            if reserved != 0 {
                return Err(WaveError::Malformed("non-zero reserved header field".into()));
            }
            let wave_id = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
            let chain_id = u64::from_le_bytes(bytes[16..24].try_into().unwrap());
            let tx_count = u32::from_le_bytes(bytes[24..28].try_into().unwrap()) as usize;
            let timestamp_secs = u64::from_le_bytes(bytes[28..36].try_into().unwrap());
            if tx_count == 0 || tx_count > MAX_WAVE_TXS {
                return Err(WaveError::Malformed(format!(
                    "tx_count {tx_count} out of range 1..={MAX_WAVE_TXS}"
                )));
            }
            let has_p2p = (flags & WAVE_FLAG_P2P_AUTH) != 0;
            let core_len = WAVE_HEADER_LEN
                .checked_add(
                    tx_count
                        .checked_mul(WAVE_TX_LEN)
                        .ok_or_else(|| WaveError::Malformed("tx byte length overflow".into()))?,
                )
                .ok_or_else(|| WaveError::Malformed("wave byte length overflow".into()))?;
            let expected_len = core_len
                .checked_add(if has_p2p { WAVE_P2P_AUTH_LEN } else { 0 })
                .ok_or_else(|| WaveError::Malformed("wave total length overflow".into()))?;
            if bytes.len() != expected_len {
                return Err(WaveError::Malformed(format!(
                    "wave length mismatch: got {} bytes, expected {expected_len}",
                    bytes.len()
                )));
            }

            let mut txs = Vec::with_capacity(tx_count);
            let mut off = WAVE_HEADER_LEN;
            for _ in 0..tx_count {
                txs.push(WaveTx::read_from(&bytes[off..off + WAVE_TX_LEN]));
                off += WAVE_TX_LEN;
            }
            let p2p_auth = if has_p2p {
                Some(WaveP2pAuth::read_from(&bytes[core_len..expected_len]))
            } else {
                None
            };

            // Compute canonical wave_hash with `flags = 0` (independent of P2P auth envelope).
            let wave_hash = Self::wave_hash_from_core(&bytes[..core_len]);

            Ok((
                Self {
                    wave_id,
                    chain_id,
                    timestamp_secs,
                    txs,
                    p2p_auth,
                },
                wave_hash,
            ))
        }

        /// Verify the trailing P2P validator auth MAC directly against the raw received bytes.
        pub fn verify_raw_p2p_auth(
            raw_bytes: &[u8],
            auth: &WaveP2pAuth,
            key: &WireLinkKey,
        ) -> bool {
            if raw_bytes.len() < WAVE_HEADER_LEN + WAVE_P2P_AUTH_LEN {
                return false;
            }
            let core_len = raw_bytes.len() - WAVE_P2P_AUTH_LEN;
            let expected = compute_p2p_envelope_mac(
                key,
                &P2P_WAVE_AUTH,
                auth.validator_id,
                auth.seq_no,
                &Self::wave_hash_from_core(&raw_bytes[..core_len]),
            );
            ct_eq_16(&expected, &auth.mac)
        }
    }

    /// Compact binary session delegation registration payload (`POST /session/register` & `POST /p2p/session`).
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct SessionRegisterPayload {
        pub session_id: u32,
        pub cw_mac_key_seed: [u8; 32],
        pub cert: SessionDelegationCert,
        pub p2p_auth: Option<WaveP2pAuth>,
    }

    impl SessionRegisterPayload {
        pub fn encode_core(&self) -> Vec<u8> {
            let cert_bytes = self.cert.to_bytes();
            let mut out = Vec::with_capacity(4 + 1 + 1 + 2 + 4 + 32 + 4 + cert_bytes.len());
            out.extend_from_slice(&SESSION_REG_MAGIC);
            out.push(SESSION_REG_VERSION);
            out.push(0u8);
            out.extend_from_slice(&0u16.to_le_bytes());
            out.extend_from_slice(&self.session_id.to_le_bytes());
            out.extend_from_slice(&self.cw_mac_key_seed);
            out.extend_from_slice(&(cert_bytes.len() as u32).to_le_bytes());
            out.extend_from_slice(&cert_bytes);
            out
        }

        pub fn encode(&self) -> Vec<u8> {
            let mut out = self.encode_core();
            if let Some(auth) = self.p2p_auth {
                out[5] |= WAVE_FLAG_P2P_AUTH;
                auth.write_to(&mut out);
            }
            out
        }

        pub fn encode_with_p2p_auth(
            &self,
            validator_id: u64,
            seq_no: u64,
            key: &WireLinkKey,
        ) -> Vec<u8> {
            let mut out = self.encode_core();
            let mac = compute_p2p_envelope_mac(
                key,
                &P2P_SESSION_AUTH,
                validator_id,
                seq_no,
                &P2P_SESSION_CORE.hash(&out),
            );
            out[5] |= WAVE_FLAG_P2P_AUTH;
            WaveP2pAuth {
                validator_id,
                seq_no,
                mac,
            }
            .write_to(&mut out);
            out
        }

        pub fn decode(bytes: &[u8]) -> Result<Self, WaveError> {
            if bytes.len() > MAX_SESSION_REG_BYTES {
                return Err(WaveError::PayloadTooLarge {
                    actual: bytes.len(),
                    max: MAX_SESSION_REG_BYTES,
                });
            }
            let min_hdr = 4 + 1 + 1 + 2 + 4 + 32 + 4;
            if bytes.len() < min_hdr {
                return Err(WaveError::Malformed("session register payload truncated".into()));
            }
            if bytes[0..4] != SESSION_REG_MAGIC {
                return Err(WaveError::Malformed(
                    "invalid session register magic (expected VRSR)".into(),
                ));
            }
            if bytes[4] != SESSION_REG_VERSION {
                return Err(WaveError::Malformed(format!(
                    "unsupported session register version {}",
                    bytes[4]
                )));
            }
            let flags = bytes[5];
            if (flags & !WAVE_FLAG_P2P_AUTH) != 0 {
                return Err(WaveError::Malformed("unknown session register flags".into()));
            }
            if bytes[6..8] != [0, 0] {
                return Err(WaveError::Malformed("non-zero reserved bytes in session register".into()));
            }
            let session_id = u32::from_le_bytes(bytes[8..12].try_into().unwrap());
            let mut cw_mac_key_seed = [0u8; 32];
            cw_mac_key_seed.copy_from_slice(&bytes[12..44]);
            let cert_len = u32::from_le_bytes(bytes[44..48].try_into().unwrap()) as usize;
            let has_p2p = (flags & WAVE_FLAG_P2P_AUTH) != 0;
            let core_len = min_hdr
                .checked_add(cert_len)
                .ok_or_else(|| WaveError::Malformed("session cert_len overflow".into()))?;
            let expected_len = core_len
                .checked_add(if has_p2p { WAVE_P2P_AUTH_LEN } else { 0 })
                .ok_or_else(|| WaveError::Malformed("session total len overflow".into()))?;
            if bytes.len() != expected_len {
                return Err(WaveError::Malformed(format!(
                    "session register length mismatch: got {}, expected {expected_len}",
                    bytes.len()
                )));
            }
            let cert = SessionDelegationCert::from_bytes(&bytes[min_hdr..core_len])
                .map_err(|e| WaveError::SessionRegistrationFailed(e.to_string()))?;
            let p2p_auth = if has_p2p {
                Some(WaveP2pAuth::read_from(&bytes[core_len..expected_len]))
            } else {
                None
            };
            Ok(Self {
                session_id,
                cw_mac_key_seed,
                cert,
                p2p_auth,
            })
        }

        pub fn verify_raw_p2p_auth(
            raw_bytes: &[u8],
            auth: &WaveP2pAuth,
            key: &WireLinkKey,
        ) -> bool {
            let min_hdr = 4 + 1 + 1 + 2 + 4 + 32 + 4;
            if raw_bytes.len() < min_hdr + WAVE_P2P_AUTH_LEN {
                return false;
            }
            let core_len = raw_bytes.len() - WAVE_P2P_AUTH_LEN;
            let mut core = Vec::with_capacity(core_len);
            core.extend_from_slice(&raw_bytes[..core_len]);
            core[5] = 0;
            let expected = compute_p2p_envelope_mac(
                key,
                &P2P_SESSION_AUTH,
                auth.validator_id,
                auth.seq_no,
                &P2P_SESSION_CORE.hash(&core),
            );
            ct_eq_16(&expected, &auth.mac)
        }
    }

    /// Active WOTS+-delegated session registered on a live node.
    #[derive(Clone)]
    pub struct RegisteredWaveSession {
        pub session_id: u32,
        pub account_id: u32,
        pub owner_address: VernamAddress,
        pub cert_id: [u8; 32],
        pub max_spend_cap: u64,
        pub spent_so_far: u64,
        pub max_seq: u64,
        pub next_nonce: u64,
        pub expiry_epoch: u64,
        pub r1: u128,
        pub r2: u128,
        pub pad_seed: [u8; 32],
    }

    impl Drop for RegisteredWaveSession {
        fn drop(&mut self) {
            zeroize_u128(&mut self.r1);
            zeroize_u128(&mut self.r2);
            zeroize_slice(&mut self.pad_seed);
        }
    }

    impl fmt::Debug for RegisteredWaveSession {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("RegisteredWaveSession")
                .field("session_id", &self.session_id)
                .field("account_id", &self.account_id)
                .field("max_spend_cap", &self.max_spend_cap)
                .field("spent_so_far", &self.spent_so_far)
                .field("next_nonce", &self.next_nonce)
                .field("expiry_epoch", &self.expiry_epoch)
                .field("keys", &"[REDACTED]")
                .finish()
        }
    }

    /// Read-only verification snapshot cloned off-lock for parallel AVX-512IFMA verification.
    #[derive(Clone)]
    pub struct SessionVerifySnapshot {
        pub session_id: u32,
        pub max_seq: u64,
        pub expiry_epoch: u64,
        pub r1: u128,
        pub r2: u128,
        pub pad_seed: [u8; 32],
    }

    impl Drop for SessionVerifySnapshot {
        fn drop(&mut self) {
            zeroize_u128(&mut self.r1);
            zeroize_u128(&mut self.r2);
            zeroize_slice(&mut self.pad_seed);
        }
    }

    /// Verify ALL per-transaction 127-bit Wegman-Carter MACs in `wave` off-lock across worker
    /// threads using `std::thread::scope` and AVX-512IFMA (`verify_wc_tx_batch_8x`).
    pub fn verify_wave_macs_parallel(
        wave: &BinaryWave,
        sessions: &BTreeMap<u32, SessionVerifySnapshot>,
        current_epoch: u64,
    ) -> Result<(), WaveError> {
        let tx_count = wave.txs.len();
        if tx_count == 0 {
            return Err(WaveError::Malformed("empty wave".into()));
        }

        // Fast check: collect distinct session groups preserving exact original tx indices.
        let mut by_session: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
        for (idx, tx) in wave.txs.iter().enumerate() {
            let Some(sess) = sessions.get(&tx.session_id) else {
                return Err(WaveError::UnknownSession(tx.session_id));
            };
            if current_epoch > sess.expiry_epoch {
                return Err(WaveError::SessionExpired {
                    session_id: tx.session_id,
                    current_epoch,
                    expiry_epoch: sess.expiry_epoch,
                });
            }
            if tx.amount == 0 || tx.amount > MAX_COMPACT_AMOUNT {
                return Err(WaveError::InvalidAmount { tx_index: idx });
            }
            if tx.nonce >= sess.max_seq {
                return Err(WaveError::SeqCapExceeded {
                    tx_index: idx,
                    session_id: tx.session_id,
                    nonce: tx.nonce,
                    max_seq: sess.max_seq,
                });
            }
            by_session.entry(tx.session_id).or_default().push(idx);
        }

        // Build work chunks (~1,024-2,048 txs per chunk so multi-core saturates cleanly even for 1 session).
        let num_workers = thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4)
            .clamp(1, 8);
        let chunk_target = (tx_count / num_workers).clamp(256, 2_048);

        let mut work_items: Vec<(&SessionVerifySnapshot, &[usize])> = Vec::new();
        for (sid, indices) in &by_session {
            let sess = &sessions[sid];
            for slice in indices.chunks(chunk_target) {
                work_items.push((sess, slice));
            }
        }

        let verify_chunk = |sess: &SessionVerifySnapshot, indices: &[usize]| -> Result<(), WaveError> {
            // L1-cache-resident 512-tx tiles (`512 * 16 B * 4 = 32 KiB`).
            const TILE: usize = 512;
            let mut w0 = [0u128; TILE];
            let mut w1 = [0u128; TILE];
            let mut pads_s = [0u128; TILE];
            let mut tags = [0u128; TILE];
            let mut cached_blk: Option<(u64, [u128; 8])> = None;

            for tile_indices in indices.chunks(TILE) {
                let m = tile_indices.len();
                for (k, &orig_idx) in tile_indices.iter().enumerate() {
                    let tx = &wave.txs[orig_idx];
                    let Some((x0, x1)) = tx.pack_words() else {
                        return Err(WaveError::InvalidAmount { tx_index: orig_idx });
                    };
                    w0[k] = x0;
                    w1[k] = x1;
                    let tag_val = u128::from_le_bytes(tx.mac_tag);
                    if tag_val >= PRIME_P {
                        return Err(WaveError::InvalidMac { tx_index: orig_idx });
                    }
                    tags[k] = tag_val;
                    let blk_id = tx.nonce >> 3;
                    let pads = match cached_blk {
                        Some((id, p)) if id == blk_id => p,
                        _ => {
                            let p = derive_pad_block_8(&sess.pad_seed, blk_id);
                            cached_blk = Some((blk_id, p));
                            p
                        }
                    };
                    pads_s[k] = pads[(tx.nonce & 7) as usize];
                }

                let res = verify_wc_tx_batch_8x(
                    sess.r1,
                    sess.r2,
                    &w0[..m],
                    &w1[..m],
                    &pads_s[..m],
                    &tags[..m],
                );
                for p in &mut pads_s[..m] {
                    zeroize_u128(p);
                }
                if let Err(bad_k) = res {
                    return Err(WaveError::InvalidMac {
                        tx_index: tile_indices[bad_k],
                    });
                }
            }
            if let Some((_, ref mut p)) = cached_blk {
                for elem in p.iter_mut() {
                    zeroize_u128(elem);
                }
            }
            Ok(())
        };

        if work_items.len() <= 1 || tx_count < 256 {
            for (sess, slice) in work_items {
                verify_chunk(sess, slice)?;
            }
            return Ok(());
        }

        let first_err: Mutex<Option<WaveError>> = Mutex::new(None);
        let aborted = AtomicBool::new(false);
        let work_per_thread = work_items.len().div_ceil(num_workers);
        thread::scope(|s| {
            for worker_batch in work_items.chunks(work_per_thread) {
                let first_err_ref = &first_err;
                let aborted_ref = &aborted;
                s.spawn(move || {
                    for &(sess, slice) in worker_batch {
                        if aborted_ref.load(Ordering::Relaxed) {
                            break;
                        }
                        if let Err(e) = verify_chunk(sess, slice) {
                            aborted_ref.store(true, Ordering::Relaxed);
                            let mut guard = first_err_ref.lock().unwrap_or_else(|p| p.into_inner());
                            if guard.is_none() {
                                *guard = Some(e);
                            }
                            break;
                        }
                    }
                });
            }
        });

        if let Some(err) = first_err.into_inner().unwrap_or_else(|p| p.into_inner()) {
            return Err(err);
        }
        Ok(())
    }

    /// Sliding anti-replay window for per-validator P2P wave/session messages.
    #[derive(Debug, Default)]
    struct PeerSeqReplayWindow {
        highest: u64,
        recent: HashSet<u64>,
        order: VecDeque<u64>,
    }

    impl PeerSeqReplayWindow {
        fn check_and_record(&mut self, seq: u64) -> bool {
            if seq == 0 {
                return false;
            }
            if self.recent.contains(&seq) {
                return false;
            }
            if self.highest > P2P_WAVE_REPLAY_WINDOW as u64
                && seq <= self.highest - P2P_WAVE_REPLAY_WINDOW as u64
            {
                return false;
            }
            if seq > self.highest {
                self.highest = seq;
            }
            self.recent.insert(seq);
            self.order.push_back(seq);
            while self.order.len() > P2P_WAVE_REPLAY_WINDOW {
                if let Some(old) = self.order.pop_front() {
                    self.recent.remove(&old);
                }
            }
            true
        }
    }

    /// Append-only checksum-verified binary group-commit WAL (`1 write_all + 1 sync_data per wave`).
    pub struct WaveGroupCommitWal {
        path: PathBuf,
        file: File,
        records_written: u64,
    }

    impl WaveGroupCommitWal {
        /// Open or create `<dir>/waves.wal` with `0600` + `O_NOFOLLOW`, verify and replay all
        /// complete records, and truncate any torn trailing bytes cleanly.
        pub fn open_and_replay(dir: &Path) -> io::Result<(Self, Vec<(u8, Vec<u8>)>)> {
            #[cfg(unix)]
            {
                let mut builder = fs::DirBuilder::new();
                builder.recursive(true).mode(0o700);
                builder.create(dir)?;
            }
            #[cfg(not(unix))]
            {
                fs::create_dir_all(dir)?;
            }
            let path = dir.join("waves.wal");
            let mut opts = OpenOptions::new();
            opts.create(true).read(true).write(true);
            #[cfg(unix)]
            {
                opts.mode(0o600).custom_flags(UNIX_O_NOFOLLOW);
            }
            let mut file = opts.open(&path)?;
            let file_len = file.metadata()?.len();
            let mut records = Vec::new();
            let mut valid_offset = 0u64;

            if file_len > 0 {
                file.seek(SeekFrom::Start(0))?;
                let mut raw = Vec::new();
                file.read_to_end(&mut raw)?;
                let mut pos = 0usize;
                while pos + 9 <= raw.len() {
                    let checksum: fn(u8, &[u8]) -> [u8; 32] = match &raw[pos..pos + 4] {
                        magic if *magic == WAVE_WAL_MAGIC => Self::record_checksum,
                        magic if *magic == WAVE_WAL_MAGIC_SHA3 => Self::record_checksum_sha3,
                        _ => break,
                    };
                    let kind = raw[pos + 4];
                    let plen =
                        u32::from_le_bytes(raw[pos + 5..pos + 9].try_into().unwrap()) as usize;
                    if plen > MAX_WAVE_BODY_BYTES + 64 {
                        break;
                    }
                    let rec_end = match pos.checked_add(9 + plen + 32) {
                        Some(end) if end <= raw.len() => end,
                        _ => break,
                    };
                    let payload = &raw[pos + 9..pos + 9 + plen];
                    let stored_mac: [u8; 32] =
                        raw[pos + 9 + plen..rec_end].try_into().unwrap();
                    let expected_mac = checksum(kind, payload);
                    if !ct_eq_32(&stored_mac, &expected_mac) {
                        break;
                    }
                    records.push((kind, payload.to_vec()));
                    pos = rec_end;
                    valid_offset = pos as u64;
                }
                if valid_offset < file_len {
                    file.set_len(valid_offset)?;
                    file.sync_data()?;
                }
            }
            file.seek(SeekFrom::End(0))?;
            let count = records.len() as u64;
            Ok((
                Self {
                    path,
                    file,
                    records_written: count,
                },
                records,
            ))
        }

        fn record_checksum(kind: u8, payload: &[u8]) -> [u8; 32] {
            let mut buf = [0u8; 37];
            buf[0] = kind;
            buf[1..5].copy_from_slice(&(payload.len() as u32).to_le_bytes());
            buf[5..].copy_from_slice(&WAL_PAYLOAD.hash(payload));
            WAL_RECORD.hash(&buf)
        }

        /// Checksum of records written before BLAKE3 ([`WAVE_WAL_MAGIC_SHA3`]).
        fn record_checksum_sha3(kind: u8, payload: &[u8]) -> [u8; 32] {
            let mut h = Sha3_256::new();
            h.update(b"VRNM_WAL_REC_V1");
            h.update(&[kind]);
            h.update(&(payload.len() as u32).to_le_bytes());
            h.update(payload);
            h.finalize()
        }

        /// Append one atomic group-commit record and call `sync_data()` (`fdatasync` / `fsync`).
        pub fn append_and_fsync(&mut self, kind: u8, payload: &[u8]) -> io::Result<()> {
            let checksum = Self::record_checksum(kind, payload);
            let mut hdr = [0u8; 9];
            hdr[0..4].copy_from_slice(&WAVE_WAL_MAGIC);
            hdr[4] = kind;
            hdr[5..9].copy_from_slice(&(payload.len() as u32).to_le_bytes());

            // Build single write buffer for atomic append syscall.
            let mut buf = Vec::with_capacity(9 + payload.len() + 32);
            buf.extend_from_slice(&hdr);
            buf.extend_from_slice(payload);
            buf.extend_from_slice(&checksum);
            self.file.write_all(&buf)?;
            self.file.sync_data()?;
            self.records_written = self.records_written.saturating_add(1);
            Ok(())
        }

        pub fn path(&self) -> &Path {
            &self.path
        }

        pub fn records_written(&self) -> u64 {
            self.records_written
        }
    }

    /// Outcome of committing a verified wave to [`WaveLedgerEngine`].
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct WaveCommitOutcome {
        pub duplicate: bool,
        pub wave_id: u64,
        pub wave_hash: [u8; 32],
        pub tx_count: usize,
        pub wave_height: u64,
        pub wave_txs_committed: u64,
        pub wave_fees_vern: u64,
        pub wave_burned_vern: u64,
        pub total_supply_vern: u64,
        pub total_burned_vern: u64,
        pub state_digest: [u8; 32],
        pub touched_balances: Vec<(u32, u64)>,
    }

    /// Core live wave ledger engine embedded inside `TestnetState` and `P2pNodeState`.
    ///
    /// Enforces:
    /// - Full WOTS+ verification (`SessionDelegationCert::verify_and_burn_stateful_validator`) on
    ///   session registration (zero replay, zero USS tier downgrade).
    /// - Off-lock parallel AVX-512IFMA 127-bit Carter-Wegman MAC verification across worker threads.
    /// - Atomic all-or-nothing staged validation (balances, strictly monotonic per-session nonces,
    ///   spend caps, expiry epoch, zero overflow, exact supply conservation).
    /// - Single `write_all + sync_data` group-commit WAL durability per wave BEFORE RAM mutation.
    /// - O(1) bounded deduplication by `wave_hash` & `wave_id` (clean 1-hop P2P gossip termination).
    pub struct WaveLedgerEngine {
        balances: Vec<u64>,
        nonzero_accounts: BTreeSet<u32>,
        sessions: BTreeMap<u32, RegisteredWaveSession>,
        seen_session_certs: BTreeSet<[u8; 32]>,
        seen_wave_hashes: HashSet<[u8; 32]>,
        seen_wave_hash_order: VecDeque<[u8; 32]>,
        seen_wave_ids: HashSet<u64>,
        seen_wave_id_order: VecDeque<u64>,
        peer_replay: HashMap<u64, PeerSeqReplayWindow>,
        pub wave_height: u64,
        pub wave_txs_committed: u64,
        pub total_supply: u64,
        pub total_burned: u64,
        pub total_validator_fees: u64,
        pub local_validator_id: u64,
        p2p_key: Option<WireLinkKey>,
        outbound_p2p_seq: AtomicU64,
        wal: Option<WaveGroupCommitWal>,
        configured_peers: Vec<String>,
        replicator: Option<Arc<WavePeerReplicator>>,
    }

    impl Default for WaveLedgerEngine {
        fn default() -> Self {
            Self::new()
        }
    }

    impl WaveLedgerEngine {
        pub fn new() -> Self {
            Self {
                balances: vec![0u64; MAX_WAVE_ACCOUNTS],
                nonzero_accounts: BTreeSet::new(),
                sessions: BTreeMap::new(),
                seen_session_certs: BTreeSet::new(),
                seen_wave_hashes: HashSet::new(),
                seen_wave_hash_order: VecDeque::new(),
                seen_wave_ids: HashSet::new(),
                seen_wave_id_order: VecDeque::new(),
                peer_replay: HashMap::new(),
                wave_height: 0,
                wave_txs_committed: 0,
                total_supply: 0,
                total_burned: 0,
                total_validator_fees: 0,
                local_validator_id: 0,
                p2p_key: None,
                outbound_p2p_seq: AtomicU64::new(1),
                wal: None,
                configured_peers: Vec::new(),
                replicator: None,
            }
        }

        /// Install the cluster pairwise P2P authentication key and local validator ID.
        pub fn set_p2p_auth(&mut self, local_validator_id: u64, key: WireLinkKey) {
            self.local_validator_id = local_validator_id;
            self.p2p_key = Some(key);
        }

        /// Borrow the configured P2P link key, if any.
        pub fn p2p_key(&self) -> Option<&WireLinkKey> {
            self.p2p_key.as_ref()
        }

        /// Allocate the next strictly monotonic outbound P2P sequence number.
        pub fn next_p2p_seq(&self) -> u64 {
            self.outbound_p2p_seq.fetch_add(1, Ordering::Relaxed)
        }

        /// Configure static operator peers (`--peer host:port`) and initialize persistent
        /// keep-alive replication channels.
        pub fn set_configured_peers(&mut self, peers: Vec<String>) {
            let clean: Vec<String> = peers
                .into_iter()
                .map(|p| p.trim().to_string())
                .filter(|p| !p.is_empty())
                .collect();
            self.configured_peers = clean.clone();
            if clean.is_empty() {
                self.replicator = None;
            } else {
                self.replicator = Some(Arc::new(WavePeerReplicator::new(clean)));
            }
        }

        /// Return the configured static peer list.
        pub fn configured_peers(&self) -> &[String] {
            &self.configured_peers
        }

        /// Clone the replicator handle so HTTP handlers can enqueue replication AFTER releasing
        /// the state mutex.
        pub fn replicator(&self) -> Option<Arc<WavePeerReplicator>> {
            self.replicator.as_ref().map(Arc::clone)
        }

        /// Enable crash-safe append-only group-commit WAL inside `data_dir` and replay any
        /// persisted genesis funds, WOTS+ sessions, and committed waves.
        pub fn enable_wal(
            &mut self,
            data_dir: &Path,
            chain_id: u64,
            current_epoch: u64,
            leaf_registry: &mut SpentLeafRegistry,
            uss_store: &UssVerifierKeyStore,
        ) -> io::Result<u64> {
            let (wal, records) = WaveGroupCommitWal::open_and_replay(data_dir)?;
            let mut replayed_txs = 0u64;
            for (kind, payload) in records {
                match kind {
                    WAL_KIND_GENESIS_FUND if payload.len() == 12 => {
                        let acct = u32::from_le_bytes(payload[0..4].try_into().unwrap());
                        let amt = u64::from_le_bytes(payload[4..12].try_into().unwrap());
                        let _ = self.fund_genesis_account_inner(acct, amt, false);
                    }
                    WAL_KIND_SESSION_REG => {
                        if let Ok(req) = SessionRegisterPayload::decode(&payload) {
                            let _ = self.register_session_inner(
                                &req,
                                chain_id,
                                current_epoch,
                                leaf_registry,
                                uss_store,
                                false,
                            );
                        }
                    }
                    WAL_KIND_WAVE_COMMIT => {
                        if let Ok((wave, wave_hash)) = BinaryWave::decode_logged(&payload) {
                            if let Ok(outcome) =
                                self.apply_verified_wave_inner(&wave, wave_hash, current_epoch, false)
                            {
                                if !outcome.duplicate {
                                    replayed_txs =
                                        replayed_txs.saturating_add(outcome.tx_count as u64);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            // Each locally originated session or wave gets at most one outbound
            // sequence after its WAL append. Genesis and inbound records can only
            // add gaps, so an intact WAL bounds all sequences used before restart.
            let next_seq = wal
                .records_written()
                .checked_add(1)
                .ok_or_else(|| io::Error::other("wave P2P sequence exhausted"))?;
            self.outbound_p2p_seq.fetch_max(next_seq, Ordering::Relaxed);
            self.wal = Some(wal);
            Ok(replayed_txs)
        }

        /// Check if WAL persistence is active.
        pub fn has_wal(&self) -> bool {
            self.wal.is_some()
        }

        /// Number of records persisted in the wave group-commit WAL.
        pub fn wal_records_written(&self) -> u64 {
            self.wal.as_ref().map_or(0, |w| w.records_written())
        }

        /// Fund a deterministic genesis account balance at startup (strictly bounded by `MAX_SUPPLY`).
        pub fn fund_genesis_account(&mut self, account_id: u32, amount: u64) -> Result<(), WaveError> {
            self.fund_genesis_account_inner(account_id, amount, true)
        }

        fn fund_genesis_account_inner(
            &mut self,
            account_id: u32,
            amount: u64,
            persist: bool,
        ) -> Result<(), WaveError> {
            if (account_id as usize) >= MAX_WAVE_ACCOUNTS {
                return Err(WaveError::InvalidRecipient {
                    tx_index: 0,
                    recipient_id: account_id,
                });
            }
            if amount == 0 {
                return Ok(());
            }
            let new_supply = self
                .total_supply
                .checked_add(amount)
                .ok_or_else(|| WaveError::SupplyInvariantViolation("total_supply overflow".into()))?;
            if new_supply > MAX_SUPPLY {
                return Err(WaveError::SupplyInvariantViolation(format!(
                    "genesis allocation exceeds MAX_SUPPLY ({new_supply} > {MAX_SUPPLY})"
                )));
            }
            let new_bal = self.balances[account_id as usize]
                .checked_add(amount)
                .ok_or(WaveError::BalanceOverflow { tx_index: 0 })?;
            if persist {
                if let Some(ref mut wal) = self.wal {
                    let mut rec = [0u8; 12];
                    rec[0..4].copy_from_slice(&account_id.to_le_bytes());
                    rec[4..12].copy_from_slice(&amount.to_le_bytes());
                    wal.append_and_fsync(WAL_KIND_GENESIS_FUND, &rec)
                        .map_err(|e| WaveError::WalPersistenceError(e.to_string()))?;
                }
            }
            self.balances[account_id as usize] = new_bal;
            self.nonzero_accounts.insert(account_id);
            self.total_supply = new_supply;
            Ok(())
        }

        /// Read the live wave balance of `account_id`.
        #[inline]
        pub fn balance_of(&self, account_id: u32) -> u64 {
            self.balances.get(account_id as usize).copied().unwrap_or(0)
        }

        /// Number of currently registered active wave sessions.
        #[inline]
        pub fn active_sessions_count(&self) -> usize {
            self.sessions.len()
        }

        /// Check if a wave has already been committed (1-hop gossip deduplication).
        #[inline]
        pub fn is_duplicate_wave(&self, wave_id: u64, wave_hash: &[u8; 32]) -> bool {
            self.seen_wave_hashes.contains(wave_hash) || self.seen_wave_ids.contains(&wave_id)
        }

        /// Authenticate an inbound `/p2p/wave` or `/p2p/session` envelope in hardened mode.
        pub fn verify_inbound_p2p_auth(
            &mut self,
            hardened: bool,
            raw_bytes: &[u8],
            auth_opt: Option<WaveP2pAuth>,
            is_session: bool,
            validator_registry: &ValidatorAuthRegistry,
        ) -> Result<Option<u64>, WaveError> {
            let Some(auth) = auth_opt else {
                if hardened {
                    return Err(WaveError::MissingPeerAuth);
                }
                return Ok(None);
            };
            if hardened && !validator_registry.ots_keys.contains_key(&auth.validator_id) {
                return Err(WaveError::UnauthorizedPeer(format!(
                    "validator_id {} is not registered in ValidatorAuthRegistry",
                    auth.validator_id
                )));
            }
            let Some(ref key) = self.p2p_key else {
                return Err(WaveError::UnauthorizedPeer(
                    "node has no configured wave P2P authentication key".into(),
                ));
            };
            let mac_ok = if is_session {
                SessionRegisterPayload::verify_raw_p2p_auth(raw_bytes, &auth, key)
            } else {
                BinaryWave::verify_raw_p2p_auth(raw_bytes, &auth, key)
            };
            if !mac_ok {
                return Err(WaveError::UnauthorizedPeer(
                    "invalid P2P validator Carter-Wegman MAC".into(),
                ));
            }
            let win = self.peer_replay.entry(auth.validator_id).or_default();
            if !win.check_and_record(auth.seq_no) {
                return Err(WaveError::UnauthorizedPeer(format!(
                    "replayed P2P seq_no {} from validator {}",
                    auth.seq_no, auth.validator_id
                )));
            }
            Ok(Some(auth.validator_id))
        }

        /// Register a WOTS+-signed session delegation (`POST /session/register` & `POST /p2p/session`).
        /// Returns `Ok(true)` if newly registered, `Ok(false)` if idempotent duplicate.
        pub fn register_session(
            &mut self,
            req: &SessionRegisterPayload,
            chain_id: u64,
            current_epoch: u64,
            leaf_registry: &mut SpentLeafRegistry,
            uss_store: &UssVerifierKeyStore,
        ) -> Result<bool, WaveError> {
            self.register_session_inner(req, chain_id, current_epoch, leaf_registry, uss_store, true)
        }

        fn register_session_inner(
            &mut self,
            req: &SessionRegisterPayload,
            chain_id: u64,
            current_epoch: u64,
            leaf_registry: &mut SpentLeafRegistry,
            uss_store: &UssVerifierKeyStore,
            persist: bool,
        ) -> Result<bool, WaveError> {
            let cert_id = req.cert.cert_id();
            if let Some(existing) = self.sessions.get(&req.session_id) {
                if ct_eq_32(&existing.cert_id, &cert_id) {
                    return Ok(false);
                }
                return Err(WaveError::SessionRegistrationFailed(format!(
                    "session_id {} already registered to a different certificate",
                    req.session_id
                )));
            }
            if self.sessions.len() >= MAX_ACTIVE_WAVE_SESSIONS {
                return Err(WaveError::SessionRegistrationFailed(format!(
                    "active session limit reached ({MAX_ACTIVE_WAVE_SESSIONS})"
                )));
            }
            if req.cert.header.allowed_lane != SessionLane::Express {
                return Err(WaveError::SessionRegistrationFailed(
                    "wave session delegation requires SessionLane::Express".into(),
                ));
            }
            let Some(account_id) = req.cert.header.owner_account_idx else {
                return Err(WaveError::SessionRegistrationFailed(
                    "session delegation missing owner_account_idx".into(),
                ));
            };
            if (account_id as usize) >= MAX_WAVE_ACCOUNTS {
                return Err(WaveError::SessionRegistrationFailed(format!(
                    "owner_account_idx {account_id} exceeds MAX_WAVE_ACCOUNTS"
                )));
            }
            let expected_root = compute_session_key_root(req.session_id, &req.cw_mac_key_seed);
            if !ct_eq_32(&expected_root, &req.cert.header.session_key_root) {
                return Err(WaveError::SessionRegistrationFailed(
                    "session_key_root mismatch: cw_mac_key_seed / session_id not bound by WOTS+ signature"
                        .into(),
                ));
            }
            // Real full WOTS+ signature verification + leaf burn + USS downgrade protection!
            req.cert
                .verify_and_burn_stateful_validator(
                    chain_id,
                    current_epoch,
                    leaf_registry,
                    uss_store,
                    &mut self.seen_session_certs,
                )
                .map_err(|e| WaveError::SessionRegistrationFailed(e.to_string()))?;

            if persist {
                if let Some(ref mut wal) = self.wal {
                    let core = req.encode_core();
                    wal.append_and_fsync(WAL_KIND_SESSION_REG, &core)
                        .map_err(|e| WaveError::WalPersistenceError(e.to_string()))?;
                }
            }

            let (r1, r2, pad_seed) =
                derive_session_cw_keys(chain_id, req.session_id, &cert_id, &req.cw_mac_key_seed);
            self.sessions.insert(
                req.session_id,
                RegisteredWaveSession {
                    session_id: req.session_id,
                    account_id,
                    owner_address: req.cert.header.owner_address,
                    cert_id,
                    max_spend_cap: req.cert.header.max_spend_cap,
                    spent_so_far: 0,
                    max_seq: req.cert.header.max_seq,
                    next_nonce: 0,
                    expiry_epoch: req.cert.header.epoch_end,
                    r1,
                    r2,
                    pad_seed,
                },
            );
            Ok(true)
        }

        /// Snapshot read-only crypto verification parameters for every session referenced in `wave`
        /// so parallel AVX-512IFMA verification can run completely OFF the state lock.
        pub fn snapshot_sessions_for_wave(
            &self,
            wave: &BinaryWave,
        ) -> Result<BTreeMap<u32, SessionVerifySnapshot>, WaveError> {
            let mut snap = BTreeMap::new();
            for tx in &wave.txs {
                if snap.contains_key(&tx.session_id) {
                    continue;
                }
                let Some(sess) = self.sessions.get(&tx.session_id) else {
                    return Err(WaveError::UnknownSession(tx.session_id));
                };
                snap.insert(
                    tx.session_id,
                    SessionVerifySnapshot {
                        session_id: sess.session_id,
                        max_seq: sess.max_seq,
                        expiry_epoch: sess.expiry_epoch,
                        r1: sess.r1,
                        r2: sess.r2,
                        pad_seed: sess.pad_seed,
                    },
                );
            }
            Ok(snap)
        }

        /// Atomically validate and commit a wave whose per-tx MACs have ALREADY been verified
        /// off-lock by [`verify_wave_macs_parallel`].
        ///
        /// Performs all balance, monotonic nonce, spend-cap, overflow, and supply conservation
        /// checks on staged scratch state, writes + `sync_data()`s 1 compact binary WAL record,
        /// and only then applies staged mutations to RAM (100% atomic all-or-nothing!).
        pub fn apply_verified_wave(
            &mut self,
            wave: &BinaryWave,
            wave_hash: [u8; 32],
            current_epoch: u64,
        ) -> Result<WaveCommitOutcome, WaveError> {
            self.apply_verified_wave_inner(wave, wave_hash, current_epoch, true)
        }

        fn apply_verified_wave_inner(
            &mut self,
            wave: &BinaryWave,
            wave_hash: [u8; 32],
            current_epoch: u64,
            persist: bool,
        ) -> Result<WaveCommitOutcome, WaveError> {
            if self.is_duplicate_wave(wave.wave_id, &wave_hash) {
                return Ok(WaveCommitOutcome {
                    duplicate: true,
                    wave_id: wave.wave_id,
                    wave_hash,
                    tx_count: wave.txs.len(),
                    wave_height: self.wave_height,
                    wave_txs_committed: self.wave_txs_committed,
                    wave_fees_vern: 0,
                    wave_burned_vern: 0,
                    total_supply_vern: self.total_supply,
                    total_burned_vern: self.total_burned,
                    state_digest: self.canonical_state_digest(),
                    touched_balances: Vec::new(),
                });
            }

            // Stage ALL mutations against scratch maps BEFORE touching RAM or WAL.
            let mut staged_bal: HashMap<u32, u64> = HashMap::new();
            let mut staged_sess: HashMap<u32, (u64, u64)> = HashMap::new(); // (next_nonce, spent_so_far)
            let mut wave_fees: u64 = 0;

            for (idx, tx) in wave.txs.iter().enumerate() {
                if tx.amount == 0 || tx.amount > MAX_COMPACT_AMOUNT {
                    return Err(WaveError::InvalidAmount { tx_index: idx });
                }
                if (tx.recipient_id as usize) >= MAX_WAVE_ACCOUNTS {
                    return Err(WaveError::InvalidRecipient {
                        tx_index: idx,
                        recipient_id: tx.recipient_id,
                    });
                }
                let Some(sess) = self.sessions.get(&tx.session_id) else {
                    return Err(WaveError::UnknownSession(tx.session_id));
                };
                if current_epoch > sess.expiry_epoch {
                    return Err(WaveError::SessionExpired {
                        session_id: tx.session_id,
                        current_epoch,
                        expiry_epoch: sess.expiry_epoch,
                    });
                }
                let (cur_nonce, cur_spent) = *staged_sess
                    .entry(tx.session_id)
                    .or_insert((sess.next_nonce, sess.spent_so_far));

                if tx.nonce != cur_nonce {
                    return Err(WaveError::NonceMismatch {
                        tx_index: idx,
                        session_id: tx.session_id,
                        expected: cur_nonce,
                        got: tx.nonce,
                    });
                }
                if tx.nonce >= sess.max_seq {
                    return Err(WaveError::SeqCapExceeded {
                        tx_index: idx,
                        session_id: tx.session_id,
                        nonce: tx.nonce,
                        max_seq: sess.max_seq,
                    });
                }
                let fee_u64 = tx.fee_vern as u64;
                let total_debit = tx
                    .amount
                    .checked_add(fee_u64)
                    .ok_or(WaveError::BalanceOverflow { tx_index: idx })?;
                let new_spent = cur_spent
                    .checked_add(total_debit)
                    .ok_or(WaveError::SpendCapExceeded {
                        tx_index: idx,
                        session_id: tx.session_id,
                        attempted: u64::MAX,
                        max_cap: sess.max_spend_cap,
                    })?;
                if new_spent > sess.max_spend_cap {
                    return Err(WaveError::SpendCapExceeded {
                        tx_index: idx,
                        session_id: tx.session_id,
                        attempted: new_spent,
                        max_cap: sess.max_spend_cap,
                    });
                }

                let sender_acct = sess.account_id;
                let sender_bal = *staged_bal
                    .entry(sender_acct)
                    .or_insert(self.balances[sender_acct as usize]);
                if sender_bal < total_debit {
                    return Err(WaveError::InsufficientBalance {
                        tx_index: idx,
                        account_id: sender_acct,
                        balance: sender_bal,
                        needed: total_debit,
                    });
                }
                staged_bal.insert(sender_acct, sender_bal - total_debit);

                let recip_bal = *staged_bal
                    .entry(tx.recipient_id)
                    .or_insert(self.balances[tx.recipient_id as usize]);
                let new_recip_bal = recip_bal
                    .checked_add(tx.amount)
                    .ok_or(WaveError::BalanceOverflow { tx_index: idx })?;
                staged_bal.insert(tx.recipient_id, new_recip_bal);

                staged_sess.insert(tx.session_id, (cur_nonce + 1, new_spent));
                wave_fees = wave_fees
                    .checked_add(fee_u64)
                    .ok_or(WaveError::BalanceOverflow { tx_index: idx })?;
            }

            // Exact 80/20 fee split + strict supply conservation check over touched accounts.
            let burned = ((wave_fees as u128 * DEFAULT_FEE_BURN_BPS as u128)
                / BPS_DENOMINATOR as u128) as u64;
            let validator_fee = wave_fees - burned;

            let mut before_sum: u128 = 0;
            let mut after_sum: u128 = 0;
            for (&acct, &new_bal) in &staged_bal {
                before_sum += self.balances[acct as usize] as u128;
                after_sum += new_bal as u128;
            }
            if after_sum + (wave_fees as u128) != before_sum {
                return Err(WaveError::SupplyInvariantViolation(format!(
                    "touched delta mismatch: before={before_sum}, after={after_sum}, fees={wave_fees}"
                )));
            }

            // Group-commit WAL append + fsync BEFORE mutating live RAM!
            if persist {
                if let Some(ref mut wal) = self.wal {
                    let core = wave.encode_core();
                    wal.append_and_fsync(WAL_KIND_WAVE_COMMIT, &core)
                        .map_err(|e| WaveError::WalPersistenceError(e.to_string()))?;
                }
            }

            // Infallible atomic RAM commit.
            let mut touched_balances = Vec::with_capacity(staged_bal.len());
            for (acct, new_bal) in staged_bal {
                self.balances[acct as usize] = new_bal;
                if new_bal == 0 {
                    self.nonzero_accounts.remove(&acct);
                } else {
                    self.nonzero_accounts.insert(acct);
                }
                touched_balances.push((acct, new_bal));
            }
            for (sid, (next_nonce, spent_so_far)) in staged_sess {
                if let Some(sess) = self.sessions.get_mut(&sid) {
                    sess.next_nonce = next_nonce;
                    sess.spent_so_far = spent_so_far;
                }
            }
            self.total_burned = self.total_burned.saturating_add(burned);
            self.total_validator_fees = self.total_validator_fees.saturating_add(validator_fee);
            self.wave_height = self.wave_height.saturating_add(1);
            self.wave_txs_committed = self
                .wave_txs_committed
                .saturating_add(wave.txs.len() as u64);

            self.record_seen_wave(wave.wave_id, wave_hash);

            Ok(WaveCommitOutcome {
                duplicate: false,
                wave_id: wave.wave_id,
                wave_hash,
                tx_count: wave.txs.len(),
                wave_height: self.wave_height,
                wave_txs_committed: self.wave_txs_committed,
                wave_fees_vern: wave_fees,
                wave_burned_vern: burned,
                total_supply_vern: self.total_supply,
                total_burned_vern: self.total_burned,
                state_digest: self.canonical_state_digest(),
                touched_balances,
            })
        }

        fn record_seen_wave(&mut self, wave_id: u64, wave_hash: [u8; 32]) {
            if self.seen_wave_hashes.insert(wave_hash) {
                self.seen_wave_hash_order.push_back(wave_hash);
                while self.seen_wave_hash_order.len() > MAX_SEEN_WAVES {
                    if let Some(old) = self.seen_wave_hash_order.pop_front() {
                        self.seen_wave_hashes.remove(&old);
                    }
                }
            }
            if self.seen_wave_ids.insert(wave_id) {
                self.seen_wave_id_order.push_back(wave_id);
                while self.seen_wave_id_order.len() > MAX_SEEN_WAVES {
                    if let Some(old) = self.seen_wave_id_order.pop_front() {
                        self.seen_wave_ids.remove(&old);
                    }
                }
            }
        }

        /// Compute exact sum of all account balances + burned + validator fees to prove conservation.
        pub fn sum_conserved_supply(&self) -> u64 {
            let bal_sum: u64 = self
                .nonzero_accounts
                .iter()
                .map(|&acct| self.balances[acct as usize])
                .sum();
            bal_sum
                .saturating_add(self.total_burned)
                .saturating_add(self.total_validator_fees)
        }

        /// Deterministic order-independent canonical BLAKE3 state digest over all balances,
        /// session nonces/spend totals, supply, and committed tx count.
        pub fn canonical_state_digest(&self) -> [u8; 32] {
            let mut buf = Vec::with_capacity(
                48 + self.nonzero_accounts.len() * 12 + self.sessions.len() * 24,
            );
            buf.extend_from_slice(&self.total_supply.to_le_bytes());
            buf.extend_from_slice(&self.total_burned.to_le_bytes());
            buf.extend_from_slice(&self.total_validator_fees.to_le_bytes());
            buf.extend_from_slice(&self.wave_txs_committed.to_le_bytes());
            buf.extend_from_slice(&(self.nonzero_accounts.len() as u64).to_le_bytes());
            for &acct in &self.nonzero_accounts {
                buf.extend_from_slice(&acct.to_le_bytes());
                buf.extend_from_slice(&self.balances[acct as usize].to_le_bytes());
            }
            buf.extend_from_slice(&(self.sessions.len() as u64).to_le_bytes());
            for (&sid, sess) in &self.sessions {
                buf.extend_from_slice(&sid.to_le_bytes());
                buf.extend_from_slice(&sess.account_id.to_le_bytes());
                buf.extend_from_slice(&sess.next_nonce.to_le_bytes());
                buf.extend_from_slice(&sess.spent_so_far.to_le_bytes());
            }
            WAVE_STATE.hash(&buf)
        }
    }

    // ------------------------------------------------------------------------
    // Persistent Keep-Alive TCP Peer Replicator (`POST /p2p/wave`, `/p2p/session`)
    // ------------------------------------------------------------------------

    struct ReplicationJob {
        path: &'static str,
        body: Arc<Vec<u8>>,
    }

    struct PeerWorker {
        queue: Arc<(Mutex<VecDeque<ReplicationJob>>, Condvar)>,
        shutdown: Arc<AtomicBool>,
        handle: Option<JoinHandle<()>>,
    }

    /// Persistent HTTP/1.1 Keep-Alive `TCP_NODELAY` P2P replication pool.
    /// Maintains one dedicated async worker and reusable socket per configured peer so
    /// wave replication pays zero TCP handshake and zero thread-spawn overhead.
    pub struct WavePeerReplicator {
        workers: Mutex<Vec<PeerWorker>>,
        shutdown: Arc<AtomicBool>,
    }

    impl WavePeerReplicator {
        pub fn new(peers: Vec<String>) -> Self {
            let shutdown = Arc::new(AtomicBool::new(false));
            let mut workers = Vec::with_capacity(peers.len());
            for peer_addr in peers {
                let queue = Arc::new((Mutex::new(VecDeque::with_capacity(64)), Condvar::new()));
                let q_clone = Arc::clone(&queue);
                let stop_clone = Arc::clone(&shutdown);
                let peer_name = peer_addr.clone();
                let handle = thread::Builder::new()
                    .name(format!("vrnm-wave-rep-{}", peer_name))
                    .spawn(move || {
                        peer_replication_loop(&peer_addr, q_clone, stop_clone);
                    })
                    .ok();
                workers.push(PeerWorker {
                    queue,
                    shutdown: Arc::clone(&shutdown),
                    handle,
                });
            }
            Self {
                workers: Mutex::new(workers),
                shutdown,
            }
        }

        /// Enqueue a binary payload (`POST /p2p/wave` or `POST /p2p/session`) for asynchronous
        /// parallel broadcast across all configured peers over persistent keep-alive streams.
        pub fn broadcast(&self, path: &'static str, body: Arc<Vec<u8>>) {
            let workers = self.workers.lock().unwrap_or_else(|e| e.into_inner());
            for w in workers.iter() {
                let (lock, cv) = &*w.queue;
                let mut q = lock.lock().unwrap_or_else(|e| e.into_inner());
                if q.len() >= MAX_PEER_REPLICATION_QUEUE {
                    let _ = q.pop_front();
                }
                q.push_back(ReplicationJob {
                    path,
                    body: Arc::clone(&body),
                });
                cv.notify_one();
            }
        }
    }

    impl Drop for WavePeerReplicator {
        fn drop(&mut self) {
            self.shutdown.store(true, Ordering::Release);
            let mut workers = self.workers.lock().unwrap_or_else(|e| e.into_inner());
            for w in workers.iter_mut() {
                w.shutdown.store(true, Ordering::Release);
                w.queue.1.notify_all();
            }
            for w in workers.iter_mut() {
                if let Some(h) = w.handle.take() {
                    let _ = h.join();
                }
            }
        }
    }

    /// Reusable persistent HTTP/1.1 Keep-Alive binary POST client (used by both peer workers and
    /// live benchmarks/tests).
    pub struct PersistentHttpClient {
        peer_addr: String,
        sock_addr: Option<SocketAddr>,
        stream: Option<TcpStream>,
        read_buf: Vec<u8>,
    }

    impl PersistentHttpClient {
        pub fn new(peer_addr: impl Into<String>) -> Self {
            Self {
                peer_addr: peer_addr.into(),
                sock_addr: None,
                stream: None,
                read_buf: Vec::with_capacity(4096),
            }
        }

        fn ensure_connected(&mut self) -> io::Result<&mut TcpStream> {
            if self.stream.is_none() {
                let sa = match self.sock_addr {
                    Some(sa) => sa,
                    None => {
                        let resolved = self
                            .peer_addr
                            .to_socket_addrs()?
                            .next()
                            .ok_or_else(|| {
                                io::Error::new(
                                    io::ErrorKind::AddrNotAvailable,
                                    "peer address resolved to empty list",
                                )
                            })?;
                        self.sock_addr = Some(resolved);
                        resolved
                    }
                };
                let s = TcpStream::connect_timeout(&sa, Duration::from_millis(1500))?;
                let _ = s.set_nodelay(true);
                let _ = s.set_read_timeout(Some(Duration::from_secs(5)));
                let _ = s.set_write_timeout(Some(Duration::from_secs(5)));
                self.read_buf.clear();
                self.stream = Some(s);
            }
            Ok(self.stream.as_mut().expect("connected above"))
        }

        /// Send a binary `POST` (`application/octet-stream`) with `Connection: keep-alive` and
        /// return `(status_code, response_body_string)`. Automatically reconnects once on EOF/reset.
        pub fn post_binary(&mut self, path: &str, body: &[u8]) -> io::Result<(u16, String)> {
            self.request_keepalive("POST", path, Some("application/octet-stream"), body)
        }

        /// Send a `GET` request over the persistent keep-alive stream.
        pub fn get(&mut self, path: &str) -> io::Result<(u16, String)> {
            self.request_keepalive("GET", path, None, &[])
        }

        fn request_keepalive(
            &mut self,
            method: &str,
            path: &str,
            content_type: Option<&str>,
            body: &[u8],
        ) -> io::Result<(u16, String)> {
            for attempt in 0..2 {
                match self.request_once(method, path, content_type, body) {
                    Ok(res) => return Ok(res),
                    Err(e) => {
                        self.stream = None;
                        self.read_buf.clear();
                        if attempt == 1 {
                            return Err(e);
                        }
                    }
                }
            }
            unreachable!()
        }

        fn request_once(
            &mut self,
            method: &str,
            path: &str,
            content_type: Option<&str>,
            body: &[u8],
        ) -> io::Result<(u16, String)> {
            let host = self.peer_addr.clone();
            let header = match content_type {
                Some(ct) => format!(
                    "{method} {path} HTTP/1.1\r\nHost: {host}\r\nContent-Type: {ct}\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n",
                    body.len()
                ),
                None => format!(
                    "{method} {path} HTTP/1.1\r\nHost: {host}\r\nConnection: keep-alive\r\n\r\n"
                ),
            };
            {
                let stream = self.ensure_connected()?;
                if body.is_empty() {
                    stream.write_all(header.as_bytes())?;
                } else {
                    write_all_vectored_pair(stream, header.as_bytes(), body)?;
                }
            }

            // Read HTTP response headers + Content-Length body from persistent buffer.
            let mut tmp = [0u8; 4096];
            let header_end = loop {
                if let Some(pos) = find_crlf2(&self.read_buf) {
                    break pos;
                }
                let stream = self.stream.as_mut().expect("connected");
                let n = stream.read(&mut tmp)?;
                if n == 0 {
                    return Err(io::Error::new(
                        io::ErrorKind::UnexpectedEof,
                        "keep-alive peer closed before response headers",
                    ));
                }
                self.read_buf.extend_from_slice(&tmp[..n]);
                if self.read_buf.len() > 64 * 1024 {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "peer HTTP response header too large",
                    ));
                }
            };

            let hdr_str = std::str::from_utf8(&self.read_buf[..header_end]).map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidData, "non-UTF8 response headers")
            })?;
            let mut lines = hdr_str.split("\r\n");
            let status_line = lines.next().unwrap_or("");
            let status_code = status_line
                .split_whitespace()
                .nth(1)
                .and_then(|s| s.parse::<u16>().ok())
                .ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "malformed HTTP status line")
                })?;
            let mut content_length = 0usize;
            let mut peer_wants_close = false;
            for line in lines {
                if let Some((name, val)) = line.split_once(':') {
                    if name.eq_ignore_ascii_case("content-length") {
                        content_length = val.trim().parse::<usize>().unwrap_or(0);
                    } else if name.eq_ignore_ascii_case("connection")
                        && val.trim().eq_ignore_ascii_case("close")
                    {
                        peer_wants_close = true;
                    }
                }
            }
            if content_length > MAX_WAVE_BODY_BYTES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "response body exceeds cap",
                ));
            }
            let total_needed = header_end + 4 + content_length;
            while self.read_buf.len() < total_needed {
                let stream = self.stream.as_mut().expect("connected");
                let n = stream.read(&mut tmp)?;
                if n == 0 {
                    return Err(io::Error::new(
                        io::ErrorKind::UnexpectedEof,
                        "peer closed mid-response body",
                    ));
                }
                self.read_buf.extend_from_slice(&tmp[..n]);
            }
            let resp_body = String::from_utf8_lossy(&self.read_buf[header_end + 4..total_needed])
                .into_owned();
            self.read_buf.drain(..total_needed);
            if peer_wants_close {
                self.stream = None;
                self.read_buf.clear();
            }
            Ok((status_code, resp_body))
        }
    }

    fn write_all_vectored_pair(stream: &mut TcpStream, a: &[u8], b: &[u8]) -> io::Result<()> {
        let mut off_a = 0usize;
        let mut off_b = 0usize;
        while off_a < a.len() || off_b < b.len() {
            let written = if off_a < a.len() && off_b < b.len() {
                let bufs = [IoSlice::new(&a[off_a..]), IoSlice::new(&b[off_b..])];
                stream.write_vectored(&bufs)?
            } else if off_a < a.len() {
                stream.write(&a[off_a..])?
            } else {
                stream.write(&b[off_b..])?
            };
            if written == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::WriteZero,
                    "failed to write HTTP keep-alive request",
                ));
            }
            if off_a < a.len() {
                let take_a = written.min(a.len() - off_a);
                off_a += take_a;
                off_b += written - take_a;
            } else {
                off_b += written;
            }
        }
        Ok(())
    }

    #[inline]
    fn find_crlf2(buf: &[u8]) -> Option<usize> {
        buf.windows(4).position(|w| w == b"\r\n\r\n")
    }

    fn peer_replication_loop(
        peer_addr: &str,
        queue: Arc<(Mutex<VecDeque<ReplicationJob>>, Condvar)>,
        shutdown: Arc<AtomicBool>,
    ) {
        let mut client = PersistentHttpClient::new(peer_addr);
        loop {
            let job = {
                let (lock, cv) = &*queue;
                let mut q = lock.lock().unwrap_or_else(|e| e.into_inner());
                while q.is_empty() && !shutdown.load(Ordering::Acquire) {
                    let (g, _) = cv
                        .wait_timeout(q, Duration::from_millis(25))
                        .unwrap_or_else(|e| e.into_inner());
                    q = g;
                }
                if shutdown.load(Ordering::Acquire) && q.is_empty() {
                    break;
                }
                q.pop_front()
            };
            let Some(job) = job else {
                continue;
            };
            // Best-effort delivery with 1 immediate reconnect retry; if peer was starting up, retry once more after brief pause.
            if client.post_binary(job.path, &job.body).is_err()
                && !shutdown.load(Ordering::Acquire)
            {
                let start = Instant::now();
                while start.elapsed() < Duration::from_millis(25)
                    && !shutdown.load(Ordering::Acquire)
                {
                    thread::sleep(Duration::from_millis(5));
                }
                let _ = client.post_binary(job.path, &job.body);
            }
        }
    }

    /// Lowercase hex helper for wave digests.
    pub fn hex_encode_32(bytes: &[u8; 32]) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(64);
        for &b in bytes {
            out.push(HEX[(b >> 4) as usize] as char);
            out.push(HEX[(b & 0x0f) as usize] as char);
        }
        out
    }

    /// Parse comma-separated `account:amount` genesis wave allocations.
    pub fn parse_genesis_allocs(raw: &str) -> Result<Vec<(u32, u64)>, String> {
        let mut out = Vec::new();
        for item in raw.split(',') {
            let trimmed = item.trim();
            if trimmed.is_empty() {
                continue;
            }
            let (acct_s, amt_s) = trimmed
                .split_once(':')
                .ok_or_else(|| format!("invalid --genesis-alloc entry '{trimmed}' (expected acct:amount)"))?;
            let acct = acct_s
                .trim()
                .parse::<u32>()
                .map_err(|_| format!("invalid account id in '{trimmed}'"))?;
            let amt = amt_s
                .trim()
                .parse::<u64>()
                .map_err(|_| format!("invalid amount in '{trimmed}'"))?;
            out.push((acct, amt));
        }
        Ok(out)
    }

    /// Load a `WireLinkKey` from `VRNM_WAVE_P2P_KEY` or a keyfile (creating one with `0600`
    /// permissions if missing).
    pub fn load_or_create_wave_key(path: &Path) -> Result<WireLinkKey, String> {
        if let Ok(mut raw) = std::env::var("VRNM_WAVE_P2P_KEY") {
            if !raw.trim().is_empty() {
                let res = WireLinkKey::from_hex_str(&raw).map_err(|e| e.to_string());
                // Best-effort clear via fresh copy avoided; drop String.
                raw.clear();
                return res;
            }
        }
        match fs::read_to_string(path) {
            Ok(raw) => WireLinkKey::from_hex_str(&raw).map_err(|e| e.to_string()),
            Err(ref e) if e.kind() == io::ErrorKind::NotFound => {
                let key = WireLinkKey::generate();
                if let Some(parent) = path.parent() {
                    let _ = fs::create_dir_all(parent);
                }
                let mut opts = OpenOptions::new();
                opts.create(true).write(true).truncate(true);
                #[cfg(unix)]
                {
                    opts.mode(0o600).custom_flags(UNIX_O_NOFOLLOW);
                }
                let mut f = opts
                    .open(path)
                    .map_err(|e| format!("failed to create wave keyfile {}: {e}", path.display()))?;
                f.write_all(key.to_hex_string().as_bytes())
                    .map_err(|e| format!("failed to write wave keyfile: {e}"))?;
                f.sync_all()
                    .map_err(|e| format!("failed to sync wave keyfile: {e}"))?;
                Ok(key)
            }
            Err(e) => Err(format!("failed to read wave keyfile {}: {e}", path.display())),
        }
    }
}

// ============================================================================
// Unit & Adversarial Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::TcpListener;

    #[test]
    fn wave_outbound_sequence_advances_past_wal_on_restart() {
        use super::live_wave::WaveLedgerEngine;
        use crate::ots_sig::SpentLeafRegistry;
        use crate::uss_it::UssVerifierKeyStore;

        let dir = std::env::temp_dir().join(format!(
            "vrnm_wave_seq_{}_{}",
            std::process::id(),
            random_field_elem()
        ));
        std::fs::create_dir(&dir).unwrap();
        let uss = UssVerifierKeyStore::new(1).unwrap();
        let enable = |engine: &mut WaveLedgerEngine| {
            engine
                .enable_wal(&dir, 2, 0, &mut SpentLeafRegistry::default(), &uss)
                .unwrap();
        };
        {
            let mut first = WaveLedgerEngine::new();
            enable(&mut first);
            first.fund_genesis_account(1, 10).unwrap();
            first.fund_genesis_account(2, 20).unwrap();
            assert_eq!(first.next_p2p_seq(), 1);
        }
        {
            let mut restarted = WaveLedgerEngine::new();
            enable(&mut restarted);
            assert_eq!(restarted.wal_records_written(), 2);
            assert_eq!(restarted.next_p2p_seq(), 3);
        }
        {
            let mut active = WaveLedgerEngine::new();
            for expected in 1..=4 {
                assert_eq!(active.next_p2p_seq(), expected);
            }
            enable(&mut active);
            assert_eq!(active.next_p2p_seq(), 5);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn wave_wal_written_before_blake3_is_replayed_and_not_cut_off() {
        use super::live_wave::{BinaryWave, WaveGroupCommitWal, WaveLedgerEngine};
        use crate::keccak::Sha3_256;
        use crate::ots_sig::SpentLeafRegistry;
        use crate::uss_it::UssVerifierKeyStore;

        let dir = std::env::temp_dir().join(format!(
            "vrnm_wave_old_wal_{}_{}",
            std::process::id(),
            random_field_elem()
        ));
        std::fs::create_dir(&dir).unwrap();
        // One record exactly as versions before BLAKE3 wrote it.
        let old_record = |kind: u8, payload: &[u8]| {
            let mut h = Sha3_256::new();
            h.update(b"VRNM_WAL_REC_V1");
            h.update(&[kind]);
            h.update(&(payload.len() as u32).to_le_bytes());
            h.update(payload);
            let mut rec = b"VWAL".to_vec();
            rec.push(kind);
            rec.extend_from_slice(&(payload.len() as u32).to_le_bytes());
            rec.extend_from_slice(payload);
            rec.extend_from_slice(&h.finalize());
            rec
        };
        let fund = |account: u32, amount: u64| {
            old_record(
                1,
                &[&account.to_le_bytes()[..], &amount.to_le_bytes()].concat(),
            )
        };
        let old_log = [fund(1, 10), fund(2, 20)].concat();
        let path = dir.join("waves.wal");
        std::fs::write(&path, &old_log).unwrap();

        let uss = UssVerifierKeyStore::new(1).unwrap();
        let open = || {
            let mut engine = WaveLedgerEngine::new();
            engine
                .enable_wal(&dir, 2, 0, &mut SpentLeafRegistry::default(), &uss)
                .unwrap();
            engine
        };
        let mut engine = open();
        assert_eq!((engine.balance_of(1), engine.balance_of(2)), (10, 20));
        engine.fund_genesis_account(3, 30).unwrap();
        drop(engine);
        assert!(std::fs::read(&path).unwrap().starts_with(&old_log));
        // The file now holds old and new records, and both kinds are still checked.
        assert_eq!(open().wal_records_written(), 3);
        assert_eq!(open().balance_of(3), 30);
        let mut damaged = old_log.clone();
        damaged[10] ^= 1;
        std::fs::write(&path, &damaged).unwrap();
        assert!(
            WaveGroupCommitWal::open_and_replay(&dir)
                .unwrap()
                .1
                .is_empty()
        );
        std::fs::remove_dir_all(dir).unwrap();

        // Old waves are read from this node's own log only, never from the network.
        let tx = super::live_wave::WaveTx {
            session_id: 1,
            recipient_id: 2,
            amount: 3,
            nonce: 0,
            fee_vern: 1,
            mac_tag: [0; 16],
        };
        let mut wave = BinaryWave {
            wave_id: 1,
            chain_id: 2,
            timestamp_secs: 0,
            txs: vec![tx],
            p2p_auth: None,
        }
        .encode();
        assert!(BinaryWave::decode(&wave).is_ok());
        wave[4] = 1;
        assert!(BinaryWave::decode(&wave).is_err());
    }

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
