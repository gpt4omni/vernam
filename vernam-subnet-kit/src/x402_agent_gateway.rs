//! Native HTTP `402 Payment Required` (`x402` V2) and Model Context Protocol (MCP) JSON-RPC 2.0
//! Paid-Tool Agent Payment Gateway (`std`-only, zero external crates, zero `unsafe`).
//!
//! Wires HTTP `x402` V2 challenges, receipts, and MCP `initialize` / `tools/list` / `tools/call`
//! middleware directly to Vernam's three core security primitives:
//! 1. [`AgentCapabilityCert`]: offline cold-signed spending caps (`max_per_tx`, `max_per_epoch`,
//!    `max_spend_cap`, `epoch_start..=epoch_end`, `allowed_lane`, and `allowed_recipients`) enforced
//!    deterministically BEFORE signing on [`X402AgentClient`] and re-verified on [`X402McpServer`],
//!    defeating prompt-injection cap-bypass attacks.
//! 2. [`ItStreamChannel`] (`vernam-stream-v1`): feeless micro-ticks carrying Pure-IT Carter-Wegman
//!    MACs over `F_(2^127 - 1)` plus payer-only WOTS+ Merkle checkpoints and reverse `SHA3-256`
//!    hashchains, bound to each `quote_id` via a constant-time keyed binding tag.
//! 3. Post-quantum WOTS+ [`SignedTx`] (`vernam-ots-v1`): one-shot pay-per-call settlement without
//!    opening a payment channel, with `payload_hash` bound to `(quote_id, asset_id, resource_path)`
//!    and permanent OTS leaf burn via [`SpentLeafRegistry`].
//!
//! Zero external crates, zero `unsafe` code.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::io::{self, Read, Write};
use std::net::{IpAddr, Ipv6Addr, SocketAddr, TcpListener, TcpStream, ToSocketAddrs};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use vernam_rs::address::{Network, VernamAddress};
use vernam_rs::agent_capability::{
    AgentCapabilityCert, CAP_DOMAIN_EXPRESS, CAP_DOMAIN_STREAM_CHANNEL, SessionDelegationHeader,
};
use vernam_rs::ct_hardening::{ZeroizeU128Vec, ct_eq_bytes, zeroize_bytes};
use vernam_rs::field::{PRIME_P, fill_os_random, zeroize_u128};
use vernam_rs::it_stream_channel::{
    ChannelDisputeProof, ChannelError, ItCwTick, ItStreamChannel, MAX_HASHCHAIN_VERIFY_DELTA,
    StreamAmountCheckpoint, UnilateralCloseClaim,
};
use vernam_rs::keccak::{Sha3_256, ct_eq_32, sha3_256_domain};
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
use vernam_rs::ots_sig::AuthTier;
use vernam_rs::ots_sig::{
    OTS_PUBKEY_BYTES, OtsError, OtsMerkleTree, OtsPublicKey, OtsSecretSeed, OtsSignature,
    SignedTx, SpentLeafRegistry, TxAuthProof, TxDomain, UnsignedTx,
};

// ============================================================================
// Protocol Constants & Hardened Server Bounds
// ============================================================================

/// Wire protocol version identifier for Vernam's native x402 V2 gateway.
pub const X402_PROTOCOL_VERSION: &str = "x402-v2";

/// Payment scheme for feeless `ItStreamChannel` micro-tick settlement.
pub const X402_SCHEME_STREAM_V1: &str = "vernam-stream-v1";

/// Payment scheme for one-shot post-quantum WOTS+ `SignedTx` settlement.
pub const X402_SCHEME_OTS_V1: &str = "vernam-ots-v1";

/// Native VRNM 32-byte asset ID (`00..00`).
pub const X402_NATIVE_VRNM_ASSET_ID: [u8; 32] = [0u8; 32];

/// Native VRNM 64-char lowercase hex asset ID.
pub const X402_NATIVE_VRNM_ASSET_HEX: &str =
    "0000000000000000000000000000000000000000000000000000000000000000";

/// Crypto suite ID for Pure-IT CW-MAC (`F_(2^127 - 1)`) + 128-bit WOTS+ checkpoint stream ticks.
pub const X402_CRYPTO_SUITE_STREAM_CW_WOTS: u16 = 0x0101;

/// Crypto suite ID for post-quantum SHA3-256 WOTS+ Merkle `SignedTx`.
pub const X402_CRYPTO_SUITE_WOTS_SHA3_256: u16 = 0x0102;

/// HTTP header carrying the `X402PaymentRequired` challenge on HTTP `402 Payment Required`.
pub const HEADER_X_PAYMENT_REQUIRED: &str = "X-PAYMENT-REQUIRED";

/// HTTP header carrying the `X402PaymentHeader` payment proof on client retries.
pub const HEADER_X_PAYMENT: &str = "X-PAYMENT";

/// HTTP header carrying the signed `X402PaymentReceipt` on HTTP `200 OK`.
pub const HEADER_X_PAYMENT_RESPONSE: &str = "X-PAYMENT-RESPONSE";

/// Fixed wire size of a serialized [`ItCwTick`] (`8 + 8 + 8 + 16 + 32 + 754 = 826` bytes).
pub const STREAM_TICK_WIRE_BYTES: usize = 826;

const STREAM_WOTS_LEN: usize = 35;
const STREAM_OTS_HEIGHT: usize = 8;

/// Maximum concurrent TCP connections accepted by [`X402McpServer`].
pub const MAX_X402_CONCURRENT_CONNS: usize = 64;

/// Maximum concurrent TCP connections allowed from a single client IP (`M-02`).
pub const MAX_X402_CONNS_PER_IP: usize = 16;

/// Maximum HTTP request header section size (32 KiB, safely bounds WOTS+ `X-PAYMENT` headers).
pub const MAX_X402_HEADER_BYTES: usize = 32 * 1024;

/// Maximum number of HTTP headers per request.
pub const MAX_X402_HEADER_COUNT: usize = 64;

/// Maximum HTTP request body size (256 KiB).
pub const MAX_X402_BODY_BYTES: usize = 256 * 1024;

/// Maximum JSON nesting depth accepted by the zero-dep JSON parser.
pub const MAX_X402_JSON_DEPTH: usize = 16;

/// Maximum live unpaid quotes retained simultaneously (protects server RAM from 402 quote flooding).
pub const MAX_ACTIVE_QUOTES: usize = 16_384;

/// Maximum consumed quote IDs retained in the explicit replay audit ring.
pub const MAX_SEEN_QUOTES: usize = 65_536;

/// Maximum [`AgentCapabilityCert`] entries retained simultaneously by [`X402McpServer`] (`H-02`).
pub const MAX_REGISTERED_CERTS: usize = 4_096;

/// Maximum unpinned inline `DirectOts` certificates permitted in the cache (`MED-14`),
/// strictly reserving `MAX_REGISTERED_CERTS - MAX_INLINE_CERTS` slots for operator-pinned certs.
pub const MAX_INLINE_CERTS: usize = 1_024;

/// Maximum allowed `epoch_end - current_epoch` lifetime span for unpinned inline `DirectOts`
/// certificates (`MED-14`), preventing `epoch_end = u64::MAX` permanent slot-pinning DoS.
pub const MAX_INLINE_CERT_EPOCH_SPAN: u64 = 1_024;

/// Maximum settled `DirectOtsPayment` [`SignedTx`] audit records retained in memory (`C-01`).
pub const MAX_RETAINED_SETTLED_TXS: usize = 16_384;

/// Default maximum unpaid 402 quotes issued per IP per rate-limit window (`M-01`).
pub const MAX_QUOTES_PER_IP_PER_WINDOW: u32 = 512;

/// Duration of the per-IP unpaid 402 quote rate-limit window in seconds (`M-01`).
pub const QUOTE_RATE_WINDOW_SECS: u64 = 10;

/// Maximum distinct client IPs tracked in the quote rate-limiter table (`M-01`).
const MAX_TRACKED_RATE_IPS: usize = 4_096;

/// Default quote time-to-live in seconds.
pub const DEFAULT_QUOTE_TTL_SECS: u64 = 120;

/// Wall-clock deadline for reading a single HTTP request (Slowloris defense).
const X402_HTTP_READ_DEADLINE: Duration = Duration::from_secs(5);

/// Socket write timeout for HTTP responses.
const X402_HTTP_WRITE_TIMEOUT: Duration = Duration::from_secs(5);

/// Client-side TCP connect/read/write timeout and overall HTTP exchange deadline (`M-02`).
const X402_CLIENT_IO_TIMEOUT: Duration = Duration::from_secs(5);

// ============================================================================
// Errors
// ============================================================================

/// Errors produced by x402 V2 wire parsing, agent capability enforcement, or gateway settlement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum X402Error {
    InvalidWireFormat(String),
    UnsupportedVersion(String),
    UnsupportedScheme(String),
    SchemeMismatch { expected: X402Scheme, got: X402Scheme },
    NetworkMismatch { expected: String, got: String },
    InvalidAddress(String),
    InvalidAssetId(String),
    UnauthorizedAsset([u8; 32]),
    UnauthorizedRecipient([u8; 32]),
    UnauthorizedDomain { required: u8, allowed: u8 },
    EpochOutOfRange { current: u64, start: u64, end: u64 },
    PerTxCapExceeded { price: u64, max_per_tx: u64 },
    PerEpochCapExceeded { attempted: u64, max_per_epoch: u64 },
    TotalBudgetExceeded { attempted: u64, max_total_budget: u64 },
    ZeroPriceRejected,
    QuoteExpired { expires_unix: u64, now_unix: u64 },
    QuoteReplayed([u8; 16]),
    UnknownQuote([u8; 16]),
    ResourceMismatch { expected: String, got: String },
    Underpayment { required: u64, paid: u64 },
    SettlementBackendUnconfigured,
    InsufficientL1Balance { asset_id: [u8; 32], required: u64, available: u64 },
    CapacityExceeded(&'static str),
    RateLimitExceeded,
    ChannelNotFound(u64),
    InsufficientChannelDeposit { required: u64, remaining: u64 },
    InvalidQuoteBindingTag,
    InvalidReceiptSignature,
    ChannelFailure(String),
    OtsFailure(String),
    CapabilityVerificationFailed(String),
    HttpError { status: u16, body: String },
    IoError(String),
    InvalidToolOrResourceName(String),
}

impl fmt::Display for X402Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for X402Error {}

impl From<ChannelError> for X402Error {
    fn from(e: ChannelError) -> Self {
        Self::ChannelFailure(e.to_string())
    }
}

impl From<OtsError> for X402Error {
    fn from(e: OtsError) -> Self {
        Self::OtsFailure(e.to_string())
    }
}

// ============================================================================
// Scheme, Network, Hex, JSON, and Cryptographic Binding Helpers
// ============================================================================

/// Supported Vernam x402 V2 settlement schemes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X402Scheme {
    /// Feeless `ItStreamChannel` micro-ticks (`vernam-stream-v1`).
    VernamStreamV1,
    /// Direct one-shot WOTS+ `SignedTx` (`vernam-ots-v1`).
    VernamOtsV1,
}

impl X402Scheme {
    #[inline]
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::VernamStreamV1 => X402_SCHEME_STREAM_V1,
            Self::VernamOtsV1 => X402_SCHEME_OTS_V1,
        }
    }

    #[inline]
    pub const fn crypto_suite_id(&self) -> u16 {
        match self {
            Self::VernamStreamV1 => X402_CRYPTO_SUITE_STREAM_CW_WOTS,
            Self::VernamOtsV1 => X402_CRYPTO_SUITE_WOTS_SHA3_256,
        }
    }

    pub fn parse(s: &str) -> Result<Self, X402Error> {
        match s {
            X402_SCHEME_STREAM_V1 => Ok(Self::VernamStreamV1),
            X402_SCHEME_OTS_V1 => Ok(Self::VernamOtsV1),
            other => Err(X402Error::UnsupportedScheme(other.to_string())),
        }
    }
}

/// Canonical x402 V2 network identifier (`vernam:mainnet` / `vernam:testnet`).
#[inline]
pub const fn x402_network_id(network: Network) -> &'static str {
    match network {
        Network::Mainnet => "vernam:mainnet",
        Network::Testnet => "vernam:testnet",
    }
}

/// Parse an x402 V2 network string back to [`Network`].
pub fn parse_x402_network(s: &str) -> Result<Network, X402Error> {
    match s {
        "vernam:mainnet" => Ok(Network::Mainnet),
        "vernam:testnet" => Ok(Network::Testnet),
        other => Err(X402Error::NetworkMismatch {
            expected: "vernam:mainnet or vernam:testnet".to_string(),
            got: other.to_string(),
        }),
    }
}

fn current_unix_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn decode_hex_vec(s: &str) -> Result<Vec<u8>, X402Error> {
    let t = s.trim();
    if t.len() % 2 != 0 {
        return Err(X402Error::InvalidWireFormat("odd hex string length".into()));
    }
    let bytes = t.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.chunks_exact(2) {
        let hi = hex_nibble(pair[0])?;
        let lo = hex_nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

#[inline]
fn hex_nibble(b: u8) -> Result<u8, X402Error> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(X402Error::InvalidWireFormat("invalid hex digit".into())),
    }
}

fn decode_hex_fixed<const N: usize>(s: &str) -> Result<[u8; N], X402Error> {
    let v = decode_hex_vec(s)?;
    if v.len() != N {
        return Err(X402Error::InvalidWireFormat(format!(
            "expected {N} hex bytes, got {}",
            v.len()
        )));
    }
    let mut out = [0u8; N];
    out.copy_from_slice(&v);
    Ok(out)
}

/// Escape arbitrary text into a strict ASCII-safe RFC 8259 JSON string body (no control bytes,
/// safe to embed in both JSON bodies and single-line HTTP headers).
fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || (c as u32) == 0x7f => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out
}

/// Validate a tool or HTTP resource identifier (`1..=64` ASCII `[A-Za-z0-9_.-]`, no `..`).
fn validate_identifier(name: &str) -> Result<(), X402Error> {
    if name.is_empty()
        || name.len() > 64
        || name.contains("..")
        || !name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
    {
        return Err(X402Error::InvalidToolOrResourceName(name.to_string()));
    }
    Ok(())
}

/// Compute the 32-byte keyed binding tag tying an [`ItCwTick`] to a specific x402 quote,
/// capability cert, asset, and resource path using the channel's secret `cw_r` key.
pub fn compute_stream_quote_binding_tag(
    cw_r: u128,
    channel_id: u64,
    seq: u64,
    cumulative_paid: u64,
    cw_tag: u128,
    quote_id: &[u8; 16],
    cert_id: &[u8; 32],
    asset_id: &[u8; 32],
    resource_path: &str,
) -> [u8; 32] {
    let res_hash = sha3_256_domain(b"VRNM_X402_RES_V2", resource_path.as_bytes());
    let mut h = Sha3_256::new();
    h.update(b"VRNM_X402_TICK_BIND_V2");
    h.update(&cw_r.to_le_bytes());
    h.update(&channel_id.to_le_bytes());
    h.update(&seq.to_le_bytes());
    h.update(&cumulative_paid.to_le_bytes());
    h.update(&cw_tag.to_le_bytes());
    h.update(quote_id);
    h.update(cert_id);
    h.update(asset_id);
    h.update(&res_hash);
    h.finalize()
}

/// Compute the deterministic 32-byte `UnsignedTx::payload_hash` binding a one-shot WOTS+
/// [`SignedTx`] to a specific x402 quote, asset, resource path, and chain ID.
pub fn compute_ots_quote_payload_hash(
    quote_id: &[u8; 16],
    asset_id: &[u8; 32],
    resource_path: &str,
    chain_id: u64,
) -> [u8; 32] {
    let res_hash = sha3_256_domain(b"VRNM_X402_RES_V2", resource_path.as_bytes());
    let mut h = Sha3_256::new();
    h.update(b"VRNM_X402_OTS_PAYLOAD_V2");
    h.update(&chain_id.to_le_bytes());
    h.update(quote_id);
    h.update(asset_id);
    h.update(&res_hash);
    h.finalize()
}

// ============================================================================
// Pure-Std Depth-Bounded Strict JSON Parser (Rejects Duplicate Keys)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum JsonVal {
    Null,
    Bool(bool),
    U64(u64),
    I64(i64),
    Str(String),
    Array(Vec<JsonVal>),
    Object(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    fn as_obj(&self) -> Option<&BTreeMap<String, JsonVal>> {
        match self {
            Self::Object(m) => Some(m),
            _ => None,
        }
    }

    fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn as_u64(&self) -> Option<u64> {
        match self {
            Self::U64(v) => Some(*v),
            Self::I64(v) if *v >= 0 => Some(*v as u64),
            _ => None,
        }
    }

    fn to_json_string(&self) -> String {
        match self {
            Self::Null => "null".to_string(),
            Self::Bool(true) => "true".to_string(),
            Self::Bool(false) => "false".to_string(),
            Self::U64(v) => v.to_string(),
            Self::I64(v) => v.to_string(),
            Self::Str(s) => format!("\"{}\"", json_escape(s)),
            Self::Array(items) => {
                let mut out = String::from("[");
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    out.push_str(&item.to_json_string());
                }
                out.push(']');
                out
            }
            Self::Object(map) => {
                let mut out = String::from("{");
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    out.push('"');
                    out.push_str(&json_escape(k));
                    out.push_str("\":");
                    out.push_str(&v.to_json_string());
                }
                out.push('}');
                out
            }
        }
    }
}

/// Minimum remaining L1 block headroom required for non-zero `tx.valid_until` (`M-05`).
const MIN_OTS_EXPIRY_SAFETY_MARGIN: u64 = 2;

struct JsonParser<'a> {
    input: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn parse(input: &'a str) -> Result<JsonVal, X402Error> {
        let mut p = Self {
            input,
            bytes: input.as_bytes(),
            pos: 0,
        };
        p.skip_ws();
        let val = p.parse_value(0)?;
        p.skip_ws();
        if p.pos != p.bytes.len() {
            return Err(X402Error::InvalidWireFormat("trailing bytes in JSON".into()));
        }
        Ok(val)
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\r' | b'\n')
        {
            self.pos += 1;
        }
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonVal, X402Error> {
        if depth > MAX_X402_JSON_DEPTH {
            return Err(X402Error::InvalidWireFormat(
                "JSON nesting depth limit exceeded".into(),
            ));
        }
        self.skip_ws();
        if self.pos >= self.bytes.len() {
            return Err(X402Error::InvalidWireFormat("unexpected end of JSON".into()));
        }
        match self.bytes[self.pos] {
            b'{' => self.parse_object(depth + 1),
            b'[' => self.parse_array(depth + 1),
            b'"' => Ok(JsonVal::Str(self.parse_string()?)),
            b't' => self.expect_lit(b"true", JsonVal::Bool(true)),
            b'f' => self.expect_lit(b"false", JsonVal::Bool(false)),
            b'n' => self.expect_lit(b"null", JsonVal::Null),
            b'-' | b'0'..=b'9' => self.parse_number(),
            _ => Err(X402Error::InvalidWireFormat("unexpected JSON token".into())),
        }
    }

    fn expect_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, X402Error> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(X402Error::InvalidWireFormat("invalid JSON literal".into()))
        }
    }

    fn parse_string(&mut self) -> Result<String, X402Error> {
        if self.pos >= self.bytes.len() || self.bytes[self.pos] != b'"' {
            return Err(X402Error::InvalidWireFormat("expected JSON string".into()));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b < 0x20 {
                return Err(X402Error::InvalidWireFormat(
                    "unescaped control byte in JSON string".into(),
                ));
            }
            if b == b'\\' {
                self.pos += 1;
                if self.pos >= self.bytes.len() {
                    return Err(X402Error::InvalidWireFormat(
                        "unterminated JSON escape".into(),
                    ));
                }
                match self.bytes[self.pos] {
                    b'"' => {
                        out.push('"');
                        self.pos += 1;
                    }
                    b'\\' => {
                        out.push('\\');
                        self.pos += 1;
                    }
                    b'/' => {
                        out.push('/');
                        self.pos += 1;
                    }
                    b'b' => {
                        out.push('\x08');
                        self.pos += 1;
                    }
                    b'f' => {
                        out.push('\x0c');
                        self.pos += 1;
                    }
                    b'n' => {
                        out.push('\n');
                        self.pos += 1;
                    }
                    b'r' => {
                        out.push('\r');
                        self.pos += 1;
                    }
                    b't' => {
                        out.push('\t');
                        self.pos += 1;
                    }
                    b'u' => {
                        self.pos += 1;
                        let code = self.parse_u16_hex()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            if self.pos + 2 > self.bytes.len()
                                || self.bytes[self.pos] != b'\\'
                                || self.bytes[self.pos + 1] != b'u'
                            {
                                return Err(X402Error::InvalidWireFormat(
                                    "missing low surrogate in JSON \\u escape".into(),
                                ));
                            }
                            self.pos += 2;
                            let low = self.parse_u16_hex()?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return Err(X402Error::InvalidWireFormat(
                                    "invalid low surrogate in JSON \\u escape".into(),
                                ));
                            }
                            let cp = 0x10000
                                + (((code as u32 - 0xD800) << 10) | (low as u32 - 0xDC00));
                            let ch = char::from_u32(cp).ok_or_else(|| {
                                X402Error::InvalidWireFormat("invalid unicode scalar".into())
                            })?;
                            out.push(ch);
                        } else {
                            let ch = char::from_u32(code as u32).ok_or_else(|| {
                                X402Error::InvalidWireFormat("invalid unicode escape".into())
                            })?;
                            out.push(ch);
                        }
                    }
                    _ => {
                        return Err(X402Error::InvalidWireFormat(
                            "unsupported JSON escape".into(),
                        ));
                    }
                }
                continue;
            }
            // H-07: O(1)-per-byte ASCII fast path and O(1) UTF-8 scalar extraction from &'a str
            // (eliminates O(N^2) suffix re-validation DoS on large JSON strings).
            if b < 0x80 {
                let start = self.pos;
                while self.pos < self.bytes.len() {
                    let c = self.bytes[self.pos];
                    if c < 0x20 || c >= 0x80 || c == b'"' || c == b'\\' {
                        break;
                    }
                    self.pos += 1;
                }
                out.push_str(&self.input[start..self.pos]);
            } else {
                let ch = self.input[self.pos..]
                    .chars()
                    .next()
                    .ok_or_else(|| X402Error::InvalidWireFormat("unexpected end of string".into()))?;
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err(X402Error::InvalidWireFormat(
            "unterminated JSON string".into(),
        ))
    }

    fn parse_u16_hex(&mut self) -> Result<u16, X402Error> {
        if self.pos + 4 > self.bytes.len() {
            return Err(X402Error::InvalidWireFormat(
                "truncated \\uXXXX escape".into(),
            ));
        }
        let mut acc = 0u16;
        for i in 0..4 {
            let nib = hex_nibble(self.bytes[self.pos + i])?;
            acc = (acc << 4) | (nib as u16);
        }
        self.pos += 4;
        Ok(acc)
    }

    fn parse_number(&mut self) -> Result<JsonVal, X402Error> {
        let start = self.pos;
        let neg = self.bytes[self.pos] == b'-';
        if neg {
            self.pos += 1;
        }
        if self.pos >= self.bytes.len() || !self.bytes[self.pos].is_ascii_digit() {
            return Err(X402Error::InvalidWireFormat("invalid JSON number".into()));
        }
        if self.bytes[self.pos] == b'0' {
            self.pos += 1;
            if self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                return Err(X402Error::InvalidWireFormat(
                    "leading zero in JSON number".into(),
                ));
            }
        } else {
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
        }
        // Reject fractional/scientific numbers on integer fields or parse cleanly as error.
        if self.pos < self.bytes.len() && matches!(self.bytes[self.pos], b'.' | b'e' | b'E') {
            return Err(X402Error::InvalidWireFormat(
                "floating-point JSON numbers are not supported".into(),
            ));
        }
        let raw = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| X402Error::InvalidWireFormat("invalid number UTF-8".into()))?;
        if neg {
            let v = raw
                .parse::<i64>()
                .map_err(|_| X402Error::InvalidWireFormat("i64 overflow in JSON".into()))?;
            Ok(JsonVal::I64(v))
        } else {
            let v = raw
                .parse::<u64>()
                .map_err(|_| X402Error::InvalidWireFormat("u64 overflow in JSON".into()))?;
            Ok(JsonVal::U64(v))
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonVal, X402Error> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        self.skip_ws();
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b']' {
            self.pos += 1;
            return Ok(JsonVal::Array(items));
        }
        loop {
            if items.len() >= 1_024 {
                return Err(X402Error::InvalidWireFormat(
                    "JSON array element cap exceeded".into(),
                ));
            }
            let val = self.parse_value(depth)?;
            items.push(val);
            self.skip_ws();
            if self.pos >= self.bytes.len() {
                return Err(X402Error::InvalidWireFormat(
                    "unterminated JSON array".into(),
                ));
            }
            match self.bytes[self.pos] {
                b',' => {
                    self.pos += 1;
                }
                b']' => {
                    self.pos += 1;
                    return Ok(JsonVal::Array(items));
                }
                _ => {
                    return Err(X402Error::InvalidWireFormat(
                        "expected ',' or ']' in JSON array".into(),
                    ));
                }
            }
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonVal, X402Error> {
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b'}' {
            self.pos += 1;
            return Ok(JsonVal::Object(map));
        }
        loop {
            if map.len() >= 256 {
                return Err(X402Error::InvalidWireFormat(
                    "JSON object key cap exceeded".into(),
                ));
            }
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.pos >= self.bytes.len() || self.bytes[self.pos] != b':' {
                return Err(X402Error::InvalidWireFormat(
                    "expected ':' after JSON object key".into(),
                ));
            }
            self.pos += 1;
            let val = self.parse_value(depth)?;
            if map.insert(key, val).is_some() {
                return Err(X402Error::InvalidWireFormat(
                    "duplicate JSON object key rejected".into(),
                ));
            }
            self.skip_ws();
            if self.pos >= self.bytes.len() {
                return Err(X402Error::InvalidWireFormat(
                    "unterminated JSON object".into(),
                ));
            }
            match self.bytes[self.pos] {
                b',' => {
                    self.pos += 1;
                }
                b'}' => {
                    self.pos += 1;
                    return Ok(JsonVal::Object(map));
                }
                _ => {
                    return Err(X402Error::InvalidWireFormat(
                        "expected ',' or '}' in JSON object".into(),
                    ));
                }
            }
        }
    }
}

fn req_str<'a>(map: &'a BTreeMap<String, JsonVal>, key: &str) -> Result<&'a str, X402Error> {
    map.get(key)
        .and_then(JsonVal::as_str)
        .ok_or_else(|| X402Error::InvalidWireFormat(format!("missing string field '{key}'")))
}

fn req_u64(map: &BTreeMap<String, JsonVal>, key: &str) -> Result<u64, X402Error> {
    map.get(key)
        .and_then(JsonVal::as_u64)
        .ok_or_else(|| X402Error::InvalidWireFormat(format!("missing u64 field '{key}'")))
}

// ============================================================================
// Binary Wire Codecs for ItCwTick and AgentCapabilityCert
// ============================================================================

/// Encode an [`ItCwTick`] into its canonical 826-byte wire representation.
pub fn encode_stream_tick(tick: &ItCwTick) -> [u8; STREAM_TICK_WIRE_BYTES] {
    let mut out = [0u8; STREAM_TICK_WIRE_BYTES];
    let mut off = 0usize;
    out[off..off + 8].copy_from_slice(&tick.channel_id.to_le_bytes());
    off += 8;
    out[off..off + 8].copy_from_slice(&tick.seq.to_le_bytes());
    off += 8;
    out[off..off + 8].copy_from_slice(&tick.cumulative_paid.to_le_bytes());
    off += 8;
    out[off..off + 16].copy_from_slice(&tick.cw_tag.to_le_bytes());
    off += 16;
    out[off..off + 32].copy_from_slice(&tick.payer_preimage);
    off += 32;

    let cp = &tick.checkpoint;
    out[off..off + 8].copy_from_slice(&cp.checkpoint_seq.to_le_bytes());
    off += 8;
    out[off..off + 8].copy_from_slice(&cp.max_seq.to_le_bytes());
    off += 8;
    out[off..off + 8].copy_from_slice(&cp.checkpoint_cumulative.to_le_bytes());
    off += 8;
    out[off..off + 8].copy_from_slice(&cp.unit_amount.to_le_bytes());
    off += 8;
    out[off..off + 32].copy_from_slice(&cp.checkpoint_tip);
    off += 32;
    out[off..off + 2].copy_from_slice(&cp.leaf_index.to_le_bytes());
    off += 2;
    for s in &cp.wots_sig {
        out[off..off + 16].copy_from_slice(s);
        off += 16;
    }
    for p in &cp.merkle_path {
        out[off..off + 16].copy_from_slice(p);
        off += 16;
    }
    debug_assert_eq!(off, STREAM_TICK_WIRE_BYTES);
    out
}

/// Decode an [`ItCwTick`] from its canonical 826-byte wire representation.
pub fn decode_stream_tick(bytes: &[u8]) -> Result<ItCwTick, X402Error> {
    if bytes.len() != STREAM_TICK_WIRE_BYTES {
        return Err(X402Error::InvalidWireFormat(format!(
            "ItCwTick len {} != expected {STREAM_TICK_WIRE_BYTES}",
            bytes.len()
        )));
    }
    let mut off = 0usize;
    let channel_id = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
    off += 8;
    let seq = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
    off += 8;
    let cumulative_paid = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
    off += 8;
    let cw_tag = u128::from_le_bytes(bytes[off..off + 16].try_into().unwrap());
    off += 16;
    let mut payer_preimage = [0u8; 32];
    payer_preimage.copy_from_slice(&bytes[off..off + 32]);
    off += 32;

    let checkpoint_seq = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
    off += 8;
    let max_seq = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
    off += 8;
    let checkpoint_cumulative = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
    off += 8;
    let unit_amount = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
    off += 8;
    let mut checkpoint_tip = [0u8; 32];
    checkpoint_tip.copy_from_slice(&bytes[off..off + 32]);
    off += 32;
    let leaf_index = u16::from_le_bytes(bytes[off..off + 2].try_into().unwrap());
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
    debug_assert_eq!(off, STREAM_TICK_WIRE_BYTES);

    Ok(ItCwTick {
        channel_id,
        seq,
        cumulative_paid,
        cw_tag,
        payer_preimage,
        checkpoint: StreamAmountCheckpoint {
            checkpoint_seq,
            max_seq,
            checkpoint_cumulative,
            unit_amount,
            checkpoint_tip,
            leaf_index,
            wots_sig,
            merkle_path,
        },
    })
}

/// Encode an [`AgentCapabilityCert`] into canonical binary wire bytes.
pub fn encode_capability_cert(cert: &AgentCapabilityCert) -> Vec<u8> {
    let sig_bytes = cert.owner_sig.to_bytes();
    let mut out = Vec::with_capacity(
        32 + 67 + OTS_PUBKEY_BYTES * 2 + 8 + 8 + 2 + cert.allowed_recipients.len() * 32 + 8 + 4 + sig_bytes.len(),
    );
    out.extend_from_slice(&cert.cert_id);
    out.extend_from_slice(&cert.header.to_bytes());
    out.extend_from_slice(&cert.owner_pubkey.to_bytes());
    out.extend_from_slice(&cert.agent_pubkey.to_bytes());
    out.extend_from_slice(&cert.max_per_tx.to_le_bytes());
    out.extend_from_slice(&cert.max_per_epoch.to_le_bytes());
    out.extend_from_slice(&(cert.allowed_recipients.len() as u16).to_le_bytes());
    for r in &cert.allowed_recipients {
        out.extend_from_slice(r);
    }
    out.extend_from_slice(&cert.revocation_nonce.to_le_bytes());
    out.extend_from_slice(&(sig_bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(&sig_bytes);
    out
}

/// Decode an [`AgentCapabilityCert`] from canonical binary wire bytes.
pub fn decode_capability_cert(bytes: &[u8]) -> Result<AgentCapabilityCert, X402Error> {
    let min_len = 32 + 67 + OTS_PUBKEY_BYTES * 2 + 8 + 8 + 2 + 8 + 4;
    if bytes.len() < min_len {
        return Err(X402Error::InvalidWireFormat(
            "AgentCapabilityCert truncated".into(),
        ));
    }
    let mut off = 0usize;
    let mut cert_id = [0u8; 32];
    cert_id.copy_from_slice(&bytes[off..off + 32]);
    off += 32;
    let header = SessionDelegationHeader::from_bytes(&bytes[off..off + 67])
        .ok_or_else(|| X402Error::InvalidWireFormat("invalid SessionDelegationHeader".into()))?;
    off += 67;
    let owner_pubkey = OtsPublicKey::from_bytes(&bytes[off..off + OTS_PUBKEY_BYTES])?;
    off += OTS_PUBKEY_BYTES;
    let agent_pubkey = OtsPublicKey::from_bytes(&bytes[off..off + OTS_PUBKEY_BYTES])?;
    off += OTS_PUBKEY_BYTES;
    let max_per_tx = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
    off += 8;
    let max_per_epoch = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
    off += 8;
    let rec_len = u16::from_le_bytes(bytes[off..off + 2].try_into().unwrap()) as usize;
    off += 2;
    if rec_len > 256 {
        return Err(X402Error::InvalidWireFormat(
            "allowed_recipients cap exceeded on wire".into(),
        ));
    }
    let rec_bytes = rec_len
        .checked_mul(32)
        .ok_or_else(|| X402Error::InvalidWireFormat("recipient length overflow".into()))?;
    if off + rec_bytes + 8 + 4 > bytes.len() {
        return Err(X402Error::InvalidWireFormat(
            "AgentCapabilityCert recipients truncated".into(),
        ));
    }
    let mut allowed_recipients = Vec::with_capacity(rec_len);
    for _ in 0..rec_len {
        let mut r = [0u8; 32];
        r.copy_from_slice(&bytes[off..off + 32]);
        off += 32;
        allowed_recipients.push(r);
    }
    let revocation_nonce = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
    off += 8;
    let sig_len = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap()) as usize;
    off += 4;
    if sig_len == 0 || off + sig_len != bytes.len() {
        return Err(X402Error::InvalidWireFormat(
            "AgentCapabilityCert signature length mismatch".into(),
        ));
    }
    let owner_sig = OtsSignature::from_bytes(&bytes[off..off + sig_len])?;
    Ok(AgentCapabilityCert {
        cert_id,
        header,
        owner_pubkey,
        agent_pubkey,
        max_per_tx,
        max_per_epoch,
        allowed_recipients,
        revocation_nonce,
        owner_sig,
    })
}

// ============================================================================
// 1. x402 V2 Payment Challenge, Payment Header, and Signed Receipt Types
// ============================================================================

/// HTTP `402 Payment Required` challenge returned in both `X-PAYMENT-REQUIRED` and JSON body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X402PaymentRequired {
    pub version: String,
    pub scheme: X402Scheme,
    pub network: String,
    pub asset_id_hex: String,
    pub price_units: u64,
    pub recipient_bech32m: String,
    pub resource_path: String,
    pub quote_id: [u8; 16],
    pub expires_unix: u64,
    pub crypto_suite_id: u16,
}

impl X402PaymentRequired {
    /// Validate wire invariants and return `(Network, VernamAddress, asset_id)`.
    pub fn validate(&self) -> Result<(Network, VernamAddress, [u8; 32]), X402Error> {
        if self.version != X402_PROTOCOL_VERSION {
            return Err(X402Error::UnsupportedVersion(self.version.clone()));
        }
        let network = parse_x402_network(&self.network)?;
        if self.price_units == 0 {
            return Err(X402Error::ZeroPriceRejected);
        }
        let recipient = VernamAddress::from_bech32m_for_network(&self.recipient_bech32m, network)
            .map_err(|e| X402Error::InvalidAddress(e.to_string()))?;
        let asset_id = decode_hex_fixed::<32>(&self.asset_id_hex)
            .map_err(|_| X402Error::InvalidAssetId(self.asset_id_hex.clone()))?;
        if self.resource_path.is_empty() || self.resource_path.len() > 256 {
            return Err(X402Error::InvalidWireFormat(
                "invalid resource_path length".into(),
            ));
        }
        if self.crypto_suite_id != self.scheme.crypto_suite_id() {
            return Err(X402Error::InvalidWireFormat(format!(
                "crypto_suite_id {} does not match scheme {}",
                self.crypto_suite_id,
                self.scheme.as_str()
            )));
        }
        Ok((network, recipient, asset_id))
    }

    /// Serialize into compact, single-line ASCII-safe JSON (usable as both body and header value).
    pub fn to_json(&self) -> String {
        format!(
            "{{\"version\":\"{}\",\"scheme\":\"{}\",\"network\":\"{}\",\"asset_id_hex\":\"{}\",\"price_units\":{},\"recipient_bech32m\":\"{}\",\"resource_path\":\"{}\",\"quote_id\":\"{}\",\"expires_unix\":{},\"crypto_suite_id\":{}}}",
            json_escape(&self.version),
            self.scheme.as_str(),
            json_escape(&self.network),
            json_escape(&self.asset_id_hex),
            self.price_units,
            json_escape(&self.recipient_bech32m),
            json_escape(&self.resource_path),
            encode_hex(&self.quote_id),
            self.expires_unix,
            self.crypto_suite_id
        )
    }

    /// Deserialize from strict JSON (rejecting duplicate keys and missing fields).
    pub fn from_json(s: &str) -> Result<Self, X402Error> {
        let val = JsonParser::parse(s)?;
        let obj = val
            .as_obj()
            .ok_or_else(|| X402Error::InvalidWireFormat("challenge must be JSON object".into()))?;
        let version = req_str(obj, "version")?.to_string();
        let scheme = X402Scheme::parse(req_str(obj, "scheme")?)?;
        let network = req_str(obj, "network")?.to_string();
        let asset_id_hex = req_str(obj, "asset_id_hex")?.to_ascii_lowercase();
        let price_units = req_u64(obj, "price_units")?;
        let recipient_bech32m = req_str(obj, "recipient_bech32m")?.to_string();
        let resource_path = req_str(obj, "resource_path")?.to_string();
        let quote_id = decode_hex_fixed::<16>(req_str(obj, "quote_id")?)?;
        let expires_unix = req_u64(obj, "expires_unix")?;
        let crypto_suite_u64 = req_u64(obj, "crypto_suite_id")?;
        let crypto_suite_id = u16::try_from(crypto_suite_u64)
            .map_err(|_| X402Error::InvalidWireFormat("crypto_suite_id out of u16 range".into()))?;
        let challenge = Self {
            version,
            scheme,
            network,
            asset_id_hex,
            price_units,
            recipient_bech32m,
            resource_path,
            quote_id,
            expires_unix,
            crypto_suite_id,
        };
        challenge.validate()?;
        Ok(challenge)
    }
}

/// Stream-channel micro-tick payment payload inside `X-PAYMENT`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StreamTickPayment {
    pub channel_id: u64,
    pub quote_id: [u8; 16],
    pub tick: ItCwTick,
    pub cert_id: [u8; 32],
    pub epoch: u64,
    pub quote_binding_tag: [u8; 32],
}

/// One-shot direct WOTS+ `SignedTx` payment payload inside `X-PAYMENT`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DirectOtsPayment {
    pub quote_id: [u8; 16],
    pub signed_tx: SignedTx,
    pub cert_id: Option<[u8; 32]>,
    pub capability_cert: Option<AgentCapabilityCert>,
}

/// Client payment authorization carried in the `X-PAYMENT` HTTP header.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum X402PaymentHeader {
    StreamTick(StreamTickPayment),
    DirectOts(DirectOtsPayment),
}

impl X402PaymentHeader {
    #[inline]
    pub const fn scheme(&self) -> X402Scheme {
        match self {
            Self::StreamTick(_) => X402Scheme::VernamStreamV1,
            Self::DirectOts(_) => X402Scheme::VernamOtsV1,
        }
    }

    #[inline]
    pub const fn quote_id(&self) -> [u8; 16] {
        match self {
            Self::StreamTick(p) => p.quote_id,
            Self::DirectOts(p) => p.quote_id,
        }
    }

    /// Serialize into compact single-line ASCII-safe JSON for the `X-PAYMENT` header.
    pub fn to_header_value(&self) -> String {
        match self {
            Self::StreamTick(p) => {
                let tick_bytes = encode_stream_tick(&p.tick);
                format!(
                    "{{\"version\":\"{}\",\"scheme\":\"{}\",\"channel_id\":{},\"quote_id\":\"{}\",\"cert_id\":\"{}\",\"epoch\":{},\"quote_binding_tag\":\"{}\",\"tick_hex\":\"{}\"}}",
                    X402_PROTOCOL_VERSION,
                    X402_SCHEME_STREAM_V1,
                    p.channel_id,
                    encode_hex(&p.quote_id),
                    encode_hex(&p.cert_id),
                    p.epoch,
                    encode_hex(&p.quote_binding_tag),
                    encode_hex(&tick_bytes)
                )
            }
            Self::DirectOts(p) => {
                let tx_hex = encode_hex(&p.signed_tx.to_bytes());
                let mut out = format!(
                    "{{\"version\":\"{}\",\"scheme\":\"{}\",\"quote_id\":\"{}\",\"signed_tx_hex\":\"{}\"",
                    X402_PROTOCOL_VERSION,
                    X402_SCHEME_OTS_V1,
                    encode_hex(&p.quote_id),
                    tx_hex
                );
                if let Some(cid) = p.cert_id {
                    out.push_str(&format!(",\"cert_id\":\"{}\"", encode_hex(&cid)));
                }
                if let Some(ref cert) = p.capability_cert {
                    out.push_str(&format!(
                        ",\"capability_cert_hex\":\"{}\"",
                        encode_hex(&encode_capability_cert(cert))
                    ));
                }
                out.push('}');
                out
            }
        }
    }

    /// Parse from the `X-PAYMENT` HTTP header string.
    pub fn from_header_value(raw: &str) -> Result<Self, X402Error> {
        let val = JsonParser::parse(raw)?;
        let obj = val
            .as_obj()
            .ok_or_else(|| X402Error::InvalidWireFormat("X-PAYMENT must be JSON object".into()))?;
        let version = req_str(obj, "version")?;
        if version != X402_PROTOCOL_VERSION {
            return Err(X402Error::UnsupportedVersion(version.to_string()));
        }
        let scheme = X402Scheme::parse(req_str(obj, "scheme")?)?;
        let quote_id = decode_hex_fixed::<16>(req_str(obj, "quote_id")?)?;
        match scheme {
            X402Scheme::VernamStreamV1 => {
                let channel_id = req_u64(obj, "channel_id")?;
                let cert_id = decode_hex_fixed::<32>(req_str(obj, "cert_id")?)?;
                let epoch = req_u64(obj, "epoch")?;
                let quote_binding_tag =
                    decode_hex_fixed::<32>(req_str(obj, "quote_binding_tag")?)?;
                let tick_raw = decode_hex_vec(req_str(obj, "tick_hex")?)?;
                let tick = decode_stream_tick(&tick_raw)?;
                Ok(Self::StreamTick(StreamTickPayment {
                    channel_id,
                    quote_id,
                    tick,
                    cert_id,
                    epoch,
                    quote_binding_tag,
                }))
            }
            X402Scheme::VernamOtsV1 => {
                let tx_raw = decode_hex_vec(req_str(obj, "signed_tx_hex")?)?;
                let signed_tx = SignedTx::from_bytes(&tx_raw)?;
                let cert_id = match obj.get("cert_id") {
                    Some(v) => Some(decode_hex_fixed::<32>(v.as_str().ok_or_else(|| {
                        X402Error::InvalidWireFormat("cert_id must be hex string".into())
                    })?)?),
                    None => None,
                };
                let capability_cert = match obj.get("capability_cert_hex") {
                    Some(v) => {
                        let raw_cert = decode_hex_vec(v.as_str().ok_or_else(|| {
                            X402Error::InvalidWireFormat(
                                "capability_cert_hex must be hex string".into(),
                            )
                        })?)?;
                        Some(decode_capability_cert(&raw_cert)?)
                    }
                    None => None,
                };
                Ok(Self::DirectOts(DirectOtsPayment {
                    quote_id,
                    signed_tx,
                    cert_id,
                    capability_cert,
                }))
            }
        }
    }
}

/// Cryptographically authenticated settlement receipt returned in `X-PAYMENT-RESPONSE`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X402PaymentReceipt {
    pub version: String,
    pub scheme: X402Scheme,
    pub quote_id: [u8; 16],
    pub paid_units: u64,
    pub remaining_channel_balance: u64,
    pub remaining_agent_cap: u64,
    pub settled_unix: u64,
    pub receipt_digest: [u8; 32],
    /// Server-keyed SHA3-256 authentication tag over `receipt_digest` (strictly server-private).
    pub server_auth_tag: [u8; 32],
    /// Isolated per-client SHA3-256 authentication tag over `receipt_digest` derived from
    /// `SHA3-256("VRNM-X402-CLIENT-RCPT-V1" || global_receipt_key || client_addr)` (`MED-03`).
    pub client_auth_tag: Option<[u8; 32]>,
    /// Optional channel-keyed acknowledgment tag verifiable by the stream client using `cw_r`.
    pub channel_ack_tag: Option<[u8; 32]>,
}

impl X402PaymentReceipt {
    /// Recompute the canonical `receipt_digest` from the receipt's settlement fields.
    pub fn compute_digest(
        scheme: X402Scheme,
        quote_id: &[u8; 16],
        paid_units: u64,
        remaining_channel_balance: u64,
        remaining_agent_cap: u64,
        settled_unix: u64,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_X402_RECEIPT_V2");
        h.update(scheme.as_str().as_bytes());
        h.update(quote_id);
        h.update(&paid_units.to_le_bytes());
        h.update(&remaining_channel_balance.to_le_bytes());
        h.update(&remaining_agent_cap.to_le_bytes());
        h.update(&settled_unix.to_le_bytes());
        h.finalize()
    }

    /// Compute the server's strictly private keyed receipt signature tag.
    fn compute_server_auth_tag(server_key: &[u8; 32], receipt_digest: &[u8; 32]) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_X402_SERVER_SIG_V2");
        h.update(server_key);
        h.update(receipt_digest);
        h.finalize()
    }

    /// Derive an isolated per-client receipt verification key (`MED-03`):
    /// `SHA3-256("VRNM-X402-CLIENT-RCPT-V1" || global_receipt_key || client_addr)`.
    pub fn derive_client_receipt_key(
        global_receipt_key: &[u8; 32],
        client_addr: &[u8; 32],
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-X402-CLIENT-RCPT-V1");
        h.update(global_receipt_key);
        h.update(client_addr);
        h.finalize()
    }

    /// Compute the isolated per-client receipt verification tag (`MED-03`).
    fn compute_client_auth_tag(client_key: &[u8; 32], receipt_digest: &[u8; 32]) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_X402_CLIENT_SIG_V2");
        h.update(client_key);
        h.update(receipt_digest);
        h.finalize()
    }

    /// Compute the stream channel's client-verifiable receipt acknowledgment tag.
    fn compute_channel_ack_tag(cw_r: u128, receipt_digest: &[u8; 32]) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_X402_CH_ACK_V2");
        h.update(&cw_r.to_le_bytes());
        h.update(receipt_digest);
        h.finalize()
    }

    /// Compute the DirectOts transaction-bound client-verifiable receipt acknowledgment tag (`L-06`).
    fn compute_ots_ack_tag(tx_hash: &[u8; 32], receipt_digest: &[u8; 32]) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_X402_OTS_ACK_V2");
        h.update(tx_hash);
        h.update(receipt_digest);
        h.finalize()
    }

    /// Verify internal digest integrity (and optionally channel ack tag) in constant time.
    pub fn verify_digest_and_ack(&self, expected_cw_r: Option<u128>) -> bool {
        if self.version != X402_PROTOCOL_VERSION {
            return false;
        }
        let expected_digest = Self::compute_digest(
            self.scheme,
            &self.quote_id,
            self.paid_units,
            self.remaining_channel_balance,
            self.remaining_agent_cap,
            self.settled_unix,
        );
        if !ct_eq_32(&expected_digest, &self.receipt_digest) {
            return false;
        }
        if let Some(cw_r) = expected_cw_r {
            let Some(ack) = self.channel_ack_tag else {
                return false;
            };
            let expected_ack = Self::compute_channel_ack_tag(cw_r, &self.receipt_digest);
            if !ct_eq_32(&expected_ack, &ack) {
                return false;
            }
        }
        true
    }

    /// Strictly verify receipt against the exact `challenge` (`scheme`, `paid_units >= price_units`,
    /// `quote_id`), plus stream `cw_r` ack or DirectOts `tx_hash` ack and optional pinned server
    /// authentication key (`L-06`).
    pub fn verify_for_challenge(
        &self,
        challenge: &X402PaymentRequired,
        expected_cw_r: Option<u128>,
        expected_ots_tx_hash: Option<&[u8; 32]>,
        expected_server_auth_key: Option<&[u8; 32]>,
    ) -> bool {
        if self.scheme != challenge.scheme || self.paid_units < challenge.price_units {
            return false;
        }
        if !ct_eq_bytes(&self.quote_id, &challenge.quote_id) {
            return false;
        }
        if !self.verify_digest_and_ack(expected_cw_r) {
            return false;
        }
        if let Some(tx_hash) = expected_ots_tx_hash {
            let Some(ack) = self.channel_ack_tag else {
                return false;
            };
            let expected_ack = Self::compute_ots_ack_tag(tx_hash, &self.receipt_digest);
            if !ct_eq_32(&expected_ack, &ack) {
                return false;
            }
        }
        if let Some(client_key) = expected_server_auth_key {
            let Some(client_tag) = self.client_auth_tag else {
                return false;
            };
            let expected_sig = Self::compute_client_auth_tag(client_key, &self.receipt_digest);
            if !ct_eq_32(&expected_sig, &client_tag) {
                return false;
            }
        }
        true
    }

    /// Serialize into compact single-line JSON for the `X-PAYMENT-RESPONSE` header.
    pub fn to_json(&self) -> String {
        let mut out = format!(
            "{{\"version\":\"{}\",\"scheme\":\"{}\",\"quote_id\":\"{}\",\"paid_units\":{},\"remaining_channel_balance\":{},\"remaining_agent_cap\":{},\"settled_unix\":{},\"receipt_digest\":\"{}\",\"server_auth_tag\":\"{}\"",
            json_escape(&self.version),
            self.scheme.as_str(),
            encode_hex(&self.quote_id),
            self.paid_units,
            self.remaining_channel_balance,
            self.remaining_agent_cap,
            self.settled_unix,
            encode_hex(&self.receipt_digest),
            encode_hex(&self.server_auth_tag),
        );
        if let Some(client_tag) = self.client_auth_tag {
            out.push_str(&format!(",\"client_auth_tag\":\"{}\"", encode_hex(&client_tag)));
        }
        if let Some(ack) = self.channel_ack_tag {
            out.push_str(&format!(",\"channel_ack_tag\":\"{}\"", encode_hex(&ack)));
        }
        out.push('}');
        out
    }

    /// Deserialize from `X-PAYMENT-RESPONSE` JSON.
    pub fn from_json(s: &str) -> Result<Self, X402Error> {
        let val = JsonParser::parse(s)?;
        let obj = val
            .as_obj()
            .ok_or_else(|| X402Error::InvalidWireFormat("receipt must be JSON object".into()))?;
        let version = req_str(obj, "version")?.to_string();
        if version != X402_PROTOCOL_VERSION {
            return Err(X402Error::UnsupportedVersion(version));
        }
        let scheme = X402Scheme::parse(req_str(obj, "scheme")?)?;
        let quote_id = decode_hex_fixed::<16>(req_str(obj, "quote_id")?)?;
        let paid_units = req_u64(obj, "paid_units")?;
        let remaining_channel_balance = req_u64(obj, "remaining_channel_balance")?;
        let remaining_agent_cap = req_u64(obj, "remaining_agent_cap")?;
        let settled_unix = req_u64(obj, "settled_unix")?;
        let receipt_digest = decode_hex_fixed::<32>(req_str(obj, "receipt_digest")?)?;
        let server_auth_tag = decode_hex_fixed::<32>(req_str(obj, "server_auth_tag")?)?;
        let client_auth_tag = match obj.get("client_auth_tag") {
            Some(v) => Some(decode_hex_fixed::<32>(v.as_str().ok_or_else(|| {
                X402Error::InvalidWireFormat("client_auth_tag must be hex string".into())
            })?)?),
            None => None,
        };
        let channel_ack_tag = match obj.get("channel_ack_tag") {
            Some(v) => Some(decode_hex_fixed::<32>(v.as_str().ok_or_else(|| {
                X402Error::InvalidWireFormat("channel_ack_tag must be hex string".into())
            })?)?),
            None => None,
        };
        let receipt = Self {
            version,
            scheme,
            quote_id,
            paid_units,
            remaining_channel_balance,
            remaining_agent_cap,
            settled_unix,
            receipt_digest,
            server_auth_tag,
            client_auth_tag,
            channel_ack_tag,
        };
        if !receipt.verify_digest_and_ack(None) {
            return Err(X402Error::InvalidReceiptSignature);
        }
        Ok(receipt)
    }
}

// ============================================================================
// Detached Payee-Side Stream Channel Verifier (Zero Shared Memory Across Hosts)
// ============================================================================

/// Local mirror of `it_stream_channel::stream_segment_step_hash` for O(delta) incremental
/// hashchain verification inside [`DetachedPayeeChannel`] (`M-06`).
#[inline]
fn detached_segment_step_hash(channel_id: u64, segment_id: u16, x: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 8 + 2 + 32];
    buf[0..8].copy_from_slice(&channel_id.to_le_bytes());
    buf[8..10].copy_from_slice(&segment_id.to_le_bytes());
    buf[10..42].copy_from_slice(x);
    sha3_256_domain(b"VRNM_HCHAIN_SEG_V4", &buf)
}

/// Standalone payee-side verifier for [`ItCwTick`] micro-ticks when payer and server run in
/// separate processes without sharing an in-memory `Arc<Mutex<ItStreamChannel>>`.
///
/// Binds an immutable 32-byte `asset_id` (`H-06`), performs incremental O(delta) hashchain
/// verification within a checkpoint segment (`M-06`), and retains the latest accepted tick &
/// single-use pad so the payee can export a [`ChannelDisputeProof`] against stale closes (`M-06`).
pub struct DetachedPayeeChannel {
    pub channel_id: u64,
    pub asset_id: [u8; 32],
    pub delegation: SessionDelegationHeader,
    pub payer_addr: [u8; 32],
    pub payee_addr: [u8; 32],
    pub deposit: u64,
    pub payer_hash_anchor: [u8; 32],
    cw_r: u128,
    verify_pads: ZeroizeU128Vec,
    last_seq: u64,
    cumulative_paid: u64,
    last_verified_checkpoint: Option<StreamAmountCheckpoint>,
    last_accepted_tick: Option<ItCwTick>,
    last_accepted_pad: Option<u128>,
    last_accepted_preimage: Option<[u8; 32]>,
}

impl DetachedPayeeChannel {
    /// Construct a detached payee verifier for native VRNM (`X402_NATIVE_VRNM_ASSET_ID`).
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        channel_id: u64,
        delegation: SessionDelegationHeader,
        payer_addr: [u8; 32],
        payee_addr: [u8; 32],
        deposit: u64,
        payer_hash_anchor: [u8; 32],
        cw_r: u128,
        verify_pads: ZeroizeU128Vec,
    ) -> Result<Self, ChannelError> {
        Self::new_for_asset(
            channel_id,
            X402_NATIVE_VRNM_ASSET_ID,
            delegation,
            payer_addr,
            payee_addr,
            deposit,
            payer_hash_anchor,
            cw_r,
            verify_pads,
        )
    }

    /// Construct a detached payee verifier immutably bound to `asset_id` (`H-06`).
    #[allow(clippy::too_many_arguments)]
    pub fn new_for_asset(
        channel_id: u64,
        asset_id: [u8; 32],
        delegation: SessionDelegationHeader,
        payer_addr: [u8; 32],
        payee_addr: [u8; 32],
        deposit: u64,
        payer_hash_anchor: [u8; 32],
        cw_r: u128,
        verify_pads: ZeroizeU128Vec,
    ) -> Result<Self, ChannelError> {
        if cw_r == 0 || cw_r >= PRIME_P {
            return Err(ChannelError::InvalidParameters(
                "cw_r must be in 1..PRIME_P",
            ));
        }
        if !ct_eq_32(&payer_addr, &delegation.session_key_root) {
            return Err(ChannelError::InvalidParameters(
                "payer_addr must match delegation.session_key_root",
            ));
        }
        if deposit == 0 || deposit > delegation.max_spend_cap || verify_pads.is_empty() {
            return Err(ChannelError::InvalidParameters(
                "invalid deposit or empty verify_pads",
            ));
        }
        if (delegation.allowed_lane & CAP_DOMAIN_STREAM_CHANNEL) == 0 {
            return Err(ChannelError::InvalidParameters(
                "delegation does not authorize CAP_DOMAIN_STREAM_CHANNEL",
            ));
        }
        if verify_pads.iter().any(|&p| p >= PRIME_P) {
            return Err(ChannelError::InvalidParameters(
                "verify_pads contains non-canonical element >= PRIME_P",
            ));
        }
        Ok(Self {
            channel_id,
            asset_id,
            delegation,
            payer_addr,
            payee_addr,
            deposit,
            payer_hash_anchor,
            cw_r,
            verify_pads,
            last_seq: 0,
            cumulative_paid: 0,
            last_verified_checkpoint: None,
            last_accepted_tick: None,
            last_accepted_pad: None,
            last_accepted_preimage: None,
        })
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
    pub const fn cw_r(&self) -> u128 {
        self.cw_r
    }

    #[inline]
    pub const fn last_accepted_tick(&self) -> Option<ItCwTick> {
        self.last_accepted_tick
    }

    /// Export a L1-verifiable [`ChannelDisputeProof`] contesting a cheating payer's stale
    /// [`UnilateralCloseClaim`] using the retained highest accepted tick and pad (`M-06`).
    pub fn export_dispute_proof(
        &self,
        stale_close_claim: &UnilateralCloseClaim,
    ) -> Result<ChannelDisputeProof, ChannelError> {
        let newer = self
            .last_accepted_tick
            .ok_or(ChannelError::InvalidAmountCheckpoint)?;
        let revealed_newer_pad = self
            .last_accepted_pad
            .ok_or(ChannelError::InvalidAmountCheckpoint)?;
        if stale_close_claim.channel_id != self.channel_id {
            return Err(ChannelError::InvalidUnilateralCloseClaim);
        }
        if !stale_close_claim.verify_anchor(&self.payer_addr, &self.payer_hash_anchor) {
            return Err(ChannelError::InvalidUnilateralCloseClaim);
        }
        if newer.cumulative_paid <= stale_close_claim.stale_cumulative {
            return Err(ChannelError::NonMonotonicCumulative {
                prev: stale_close_claim.stale_cumulative,
                got: newer.cumulative_paid,
            });
        }
        Ok(ChannelDisputeProof {
            channel_id: self.channel_id,
            cheater_addr: self.payer_addr,
            stale_seq: stale_close_claim.stale_seq,
            stale_cumulative: stale_close_claim.stale_cumulative,
            stale_tag: 0,
            newer_seq: newer.seq,
            newer_cumulative: newer.cumulative_paid,
            newer_tag: newer.cw_tag,
            revealed_r: self.cw_r,
            revealed_newer_pad,
            payer_hash_anchor: self.payer_hash_anchor,
            newer_payer_preimage: newer.payer_preimage,
            newer_checkpoint: newer.checkpoint,
            stale_close_claim: *stale_close_claim,
        })
    }

    /// Stateless pre-verification of a candidate tick against a snapshot of this channel's state
    /// (can run completely OUTSIDE any global server mutex, `M-06`).
    fn precheck_tick_stateless(
        channel_id: u64,
        delegation: &SessionDelegationHeader,
        payer_addr: &[u8; 32],
        deposit: u64,
        payer_hash_anchor: &[u8; 32],
        cw_r: u128,
        last_seq: u64,
        cumulative_paid: u64,
        last_verified_checkpoint: Option<StreamAmountCheckpoint>,
        last_accepted_preimage: Option<[u8; 32]>,
        s_seq: u128,
        current_epoch: u64,
        tick: &ItCwTick,
    ) -> Result<(), ChannelError> {
        if current_epoch < delegation.epoch_start || current_epoch > delegation.epoch_end {
            return Err(ChannelError::EpochOutOfRange {
                current: current_epoch,
                start: delegation.epoch_start,
                end: delegation.epoch_end,
            });
        }
        if tick.channel_id != channel_id {
            return Err(ChannelError::InvalidMacTag);
        }
        if tick.seq <= last_seq {
            return Err(ChannelError::NonMonotonicSequence {
                expected_gt: last_seq,
                got: tick.seq,
            });
        }
        if tick.cumulative_paid < cumulative_paid {
            return Err(ChannelError::NonMonotonicCumulative {
                prev: cumulative_paid,
                got: tick.cumulative_paid,
            });
        }
        if tick.cumulative_paid > deposit {
            return Err(ChannelError::DepositExceeded {
                cumulative: tick.cumulative_paid,
                deposit,
            });
        }
        let delta_seq = tick.seq - last_seq;
        if delta_seq > MAX_HASHCHAIN_VERIFY_DELTA {
            return Err(ChannelError::StepDeltaExceeded {
                delta: delta_seq,
                max: MAX_HASHCHAIN_VERIFY_DELTA,
            });
        }
        if !tick.verify(cw_r, s_seq) {
            return Err(ChannelError::InvalidMacTag);
        }
        if let (Some(prev_cp), Some(prev_pre)) = (last_verified_checkpoint, last_accepted_preimage)
            && prev_cp == tick.checkpoint
        {
            // M-06: O(delta_seq) incremental hashchain verification within the same already-verified
            // WOTS+ checkpoint segment (avoids O(32,768) SHA3 + WOTS+ recomputation on every tick).
            if !tick.checkpoint.matches_payout(tick.seq, tick.cumulative_paid) {
                return Err(ChannelError::InvalidAmountCheckpoint);
            }
            let mut cur = tick.payer_preimage;
            for _ in 0..delta_seq {
                cur = detached_segment_step_hash(channel_id, tick.checkpoint.leaf_index, &cur);
            }
            if !ct_eq_32(&cur, &prev_pre) {
                return Err(ChannelError::InvalidHashchainPreimage);
            }
        } else {
            if let Some(prev_cp) = last_verified_checkpoint
                && (tick.checkpoint.leaf_index <= prev_cp.leaf_index
                    || tick.checkpoint.checkpoint_seq <= prev_cp.checkpoint_seq)
            {
                return Err(ChannelError::InvalidAmountCheckpoint);
            }
            if !tick.checkpoint.verify_tick_non_repudiable(
                channel_id,
                payer_addr,
                tick.seq,
                tick.cumulative_paid,
                &tick.payer_preimage,
                payer_hash_anchor,
            ) {
                return Err(ChannelError::InvalidHashchainPreimage);
            }
        }
        Ok(())
    }

    /// Commit a tick that has already been verified (burning its pad slot and retaining dispute
    /// evidence while zeroizing the superseded pad, `M-06`).
    fn commit_verified_tick(&mut self, tick: ItCwTick) -> Result<(), ChannelError> {
        let idx = usize::try_from(tick.seq - 1).map_err(|_| ChannelError::PadTapeExhausted {
            seq: tick.seq,
            capacity: self.verify_pads.len(),
        })?;
        if idx >= self.verify_pads.len() {
            return Err(ChannelError::PadTapeExhausted {
                seq: tick.seq,
                capacity: self.verify_pads.len(),
            });
        }
        let s_seq = self.verify_pads[idx];
        zeroize_u128(&mut self.verify_pads[idx]);
        if let Some(ref mut old_pad) = self.last_accepted_pad {
            zeroize_u128(old_pad);
        }
        self.last_accepted_pad = Some(s_seq);
        self.last_accepted_tick = Some(tick);
        self.last_accepted_preimage = Some(tick.payer_preimage);
        self.last_seq = tick.seq;
        self.cumulative_paid = tick.cumulative_paid;
        self.last_verified_checkpoint = Some(tick.checkpoint);
        Ok(())
    }

    /// Verify and atomically accept an incoming [`ItCwTick`], burning its single-use verify pad
    /// while retaining dispute evidence for L1 stale-close contesting (`M-06`).
    pub fn accept_tick(&mut self, current_epoch: u64, tick: ItCwTick) -> Result<(), ChannelError> {
        if tick.seq == 0 {
            return Err(ChannelError::NonMonotonicSequence {
                expected_gt: self.last_seq,
                got: 0,
            });
        }
        let idx = usize::try_from(tick.seq - 1).map_err(|_| ChannelError::PadTapeExhausted {
            seq: tick.seq,
            capacity: self.verify_pads.len(),
        })?;
        if idx >= self.verify_pads.len() {
            return Err(ChannelError::PadTapeExhausted {
                seq: tick.seq,
                capacity: self.verify_pads.len(),
            });
        }
        let s_seq = self.verify_pads[idx];
        Self::precheck_tick_stateless(
            self.channel_id,
            &self.delegation,
            &self.payer_addr,
            self.deposit,
            &self.payer_hash_anchor,
            self.cw_r,
            self.last_seq,
            self.cumulative_paid,
            self.last_verified_checkpoint,
            self.last_accepted_preimage,
            s_seq,
            current_epoch,
            &tick,
        )?;
        self.commit_verified_tick(tick)
    }
}

impl Drop for DetachedPayeeChannel {
    fn drop(&mut self) {
        zeroize_u128(&mut self.cw_r);
        if let Some(ref mut pad) = self.last_accepted_pad {
            zeroize_u128(pad);
        }
    }
}

// ============================================================================
// 2. Hard Prompt-Injection-Proof Agent Wallet Client (`X402AgentClient`)
// ============================================================================

#[derive(Clone)]
struct PendingStreamTick {
    tick: ItCwTick,
    unconfirmed_delta: u64,
}

struct ClientStreamState {
    channel: Arc<Mutex<ItStreamChannel>>,
    channel_id: u64,
    asset_id: [u8; 32],
    next_emit_seq: u64,
    emitted_cumulative: u64,
    confirmed_cumulative: u64,
    pending_unconfirmed_tick: Option<PendingStreamTick>,
    deposit: u64,
    cw_r: u128,
}

impl Drop for ClientStreamState {
    fn drop(&mut self) {
        zeroize_u128(&mut self.cw_r);
    }
}

/// Result returned by high-level paid MCP or HTTP resource calls on [`X402AgentClient`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X402CallOutcome {
    pub status: u16,
    pub body: String,
    pub challenge: Option<X402PaymentRequired>,
    pub receipt: Option<X402PaymentReceipt>,
}

/// Prompt-injection-proof AI agent wallet client holding ONLY a delegated hot key, an offline
/// cold-signed [`AgentCapabilityCert`], and optional open [`ItStreamChannel`]s.
///
/// Every payment request (even if generated from an untrusted or prompt-injected tool response)
/// MUST pass deterministic offline-signed capability enforcement (caps, epoch window, domain,
/// recipient allow-list, asset allow-list, expiry, and quote anti-replay) BEFORE any stream pad
/// or WOTS+ leaf is ever consumed.
pub struct X402AgentClient {
    network: Network,
    cert: AgentCapabilityCert,
    #[cfg_attr(not(any(test, all(feature = "bench-sim", not(feature = "mainnet")))), allow(dead_code))]
    agent_seed: OtsSecretSeed,
    agent_tree: OtsMerkleTree,
    current_epoch: u64,
    next_leaf: u32,
    next_tx_nonce: u64,
    total_spent: u64,
    epoch_spent: BTreeMap<u64, u64>,
    paid_quotes: BTreeSet<[u8; 16]>,
    allowed_assets: BTreeSet<[u8; 32]>,
    /// Keyed strictly by `(payee_addr, asset_id)` to prevent cross-asset stream confusion (`H-06`).
    stream_channels: BTreeMap<([u8; 32], [u8; 32]), ClientStreamState>,
    /// Optional per-recipient pinned server receipt authentication keys (`L-06`).
    pinned_server_auth_keys: BTreeMap<[u8; 32], [u8; 32]>,
    include_cert_in_ots_header: bool,
    clock_override_unix: Option<u64>,
}

impl X402AgentClient {
    /// Create a new [`X402AgentClient`], immediately verifying the root owner's cold WOTS+
    /// signature on `cert` and confirming `agent_tree` matches `cert.agent_pubkey`.
    pub fn new(
        network: Network,
        cert: AgentCapabilityCert,
        agent_seed: OtsSecretSeed,
        agent_tree: OtsMerkleTree,
        current_epoch: u64,
    ) -> Result<Self, X402Error> {
        cert.verify_structure_and_signature(network.chain_id())
            .map_err(|e| X402Error::CapabilityVerificationFailed(e.to_string()))?;
        if agent_tree.public_key() != cert.agent_pubkey {
            return Err(X402Error::CapabilityVerificationFailed(
                "agent_tree public key does not match cert.agent_pubkey".into(),
            ));
        }
        let mut allowed_assets = BTreeSet::new();
        allowed_assets.insert(X402_NATIVE_VRNM_ASSET_ID);
        Ok(Self {
            network,
            cert,
            agent_seed,
            agent_tree,
            current_epoch,
            next_leaf: 0,
            next_tx_nonce: 1,
            total_spent: 0,
            epoch_spent: BTreeMap::new(),
            paid_quotes: BTreeSet::new(),
            allowed_assets,
            stream_channels: BTreeMap::new(),
            pinned_server_auth_keys: BTreeMap::new(),
            include_cert_in_ots_header: true,
            clock_override_unix: None,
        })
    }

    #[inline]
    pub fn cert(&self) -> &AgentCapabilityCert {
        &self.cert
    }

    #[inline]
    pub fn agent_address(&self) -> VernamAddress {
        self.agent_tree.address()
    }

    #[inline]
    pub const fn total_spent(&self) -> u64 {
        self.total_spent
    }

    #[inline]
    pub const fn remaining_total_cap(&self) -> u64 {
        self.cert.header.max_spend_cap.saturating_sub(self.total_spent)
    }

    #[inline]
    pub const fn next_leaf_index(&self) -> u32 {
        self.next_leaf
    }

    /// Set the active consensus epoch enforced against `cert.header.epoch_start..=epoch_end`.
    pub fn set_current_epoch(&mut self, epoch: u64) {
        self.current_epoch = epoch;
    }

    /// Authorize an additional 32-byte `VernamAsset` ID for automated x402 payments.
    pub fn allow_asset(&mut self, asset_id: [u8; 32]) {
        self.allowed_assets.insert(asset_id);
    }

    /// Control whether `DirectOtsPayment` embeds the full offline cold-signed `AgentCapabilityCert`.
    pub fn set_include_cert_in_ots_header(&mut self, include: bool) {
        self.include_cert_in_ots_header = include;
    }

    /// Override wall-clock Unix time (useful for deterministic expiry tests).
    pub fn set_clock_override_unix(&mut self, unix_ts: Option<u64>) {
        self.clock_override_unix = unix_ts;
    }

    fn now_unix(&self) -> u64 {
        self.clock_override_unix.unwrap_or_else(current_unix_secs)
    }

    /// Pin an expected server receipt auth key for `recipient` so `DirectOts` and stream receipts
    /// from that server are verified against `server_auth_tag` (`L-06`).
    pub fn pin_server_receipt_auth_key(&mut self, recipient: [u8; 32], auth_key: [u8; 32]) {
        self.pinned_server_auth_keys.insert(recipient, auth_key);
    }

    /// Attach an open native-VRNM [`ItStreamChannel`] for a specific vendor/payee address.
    pub fn attach_stream_channel(
        &mut self,
        channel: Arc<Mutex<ItStreamChannel>>,
    ) -> Result<(), X402Error> {
        self.attach_stream_channel_for_asset(channel, X402_NATIVE_VRNM_ASSET_ID)
    }

    /// Attach an open [`ItStreamChannel`] immutably bound to `(payee_addr, asset_id)` (`H-06`),
    /// validating that the channel is bound to this agent's `session_key_root` and an allow-listed
    /// recipient.
    pub fn attach_stream_channel_for_asset(
        &mut self,
        channel: Arc<Mutex<ItStreamChannel>>,
        asset_id: [u8; 32],
    ) -> Result<(), X402Error> {
        let guard = lock_recover(&channel);
        if !ct_eq_32(&guard.payer_addr, &self.cert.header.session_key_root) {
            return Err(X402Error::CapabilityVerificationFailed(
                "stream channel payer_addr does not match cert.header.session_key_root".into(),
            ));
        }
        if !self.cert.allowed_recipients.is_empty()
            && self
                .cert
                .allowed_recipients
                .binary_search(&guard.payee_addr)
                .is_err()
        {
            return Err(X402Error::UnauthorizedRecipient(guard.payee_addr));
        }
        let state = ClientStreamState {
            channel_id: guard.channel_id,
            asset_id,
            next_emit_seq: guard.last_seq().saturating_add(1),
            emitted_cumulative: guard.cumulative_paid(),
            confirmed_cumulative: guard.cumulative_paid(),
            pending_unconfirmed_tick: None,
            deposit: guard.deposit,
            cw_r: guard.cw_r(),
            channel: Arc::clone(&channel),
        };
        let payee = guard.payee_addr;
        drop(guard);
        self.stream_channels.insert((payee, asset_id), state);
        Ok(())
    }

    /// Deterministically validate an HTTP `402` challenge against the offline cold-signed
    /// [`AgentCapabilityCert`] BEFORE burning any stream pad or WOTS+ leaf, then produce a valid
    /// [`X402PaymentHeader`].
    pub fn pay_402_challenge(
        &mut self,
        challenge: &X402PaymentRequired,
        now_unix: u64,
    ) -> Result<X402PaymentHeader, X402Error> {
        // 1. Validate challenge structure, protocol version, network, recipient Bech32m, and asset.
        let (challenge_net, recipient, asset_id) = challenge.validate()?;
        if challenge_net != self.network {
            return Err(X402Error::NetworkMismatch {
                expected: x402_network_id(self.network).to_string(),
                got: challenge.network.clone(),
            });
        }
        if challenge.expires_unix <= now_unix {
            return Err(X402Error::QuoteExpired {
                expires_unix: challenge.expires_unix,
                now_unix,
            });
        }
        if self.paid_quotes.contains(&challenge.quote_id) {
            return Err(X402Error::QuoteReplayed(challenge.quote_id));
        }
        if !self.allowed_assets.contains(&asset_id) {
            return Err(X402Error::UnauthorizedAsset(asset_id));
        }

        // 2. Hard offline-signed capability policy checks BEFORE touching any key or pad!
        let hdr = self.cert.header;
        if self.current_epoch < hdr.epoch_start || self.current_epoch > hdr.epoch_end {
            return Err(X402Error::EpochOutOfRange {
                current: self.current_epoch,
                start: hdr.epoch_start,
                end: hdr.epoch_end,
            });
        }
        if !self.cert.allowed_recipients.is_empty()
            && self
                .cert
                .allowed_recipients
                .binary_search(recipient.as_bytes())
                .is_err()
        {
            return Err(X402Error::UnauthorizedRecipient(*recipient.as_bytes()));
        }
        let price = challenge.price_units;
        if price == 0 {
            return Err(X402Error::ZeroPriceRejected);
        }
        if price > self.cert.max_per_tx {
            return Err(X402Error::PerTxCapExceeded {
                price,
                max_per_tx: self.cert.max_per_tx,
            });
        }
        let cur_epoch_spent = self.epoch_spent.get(&self.current_epoch).copied().unwrap_or(0);

        // 3. Domain & settlement path selection (prefer stream when scheme is VernamStreamV1 and
        //    channel exists; fall back to DirectOts only when scheme is VernamOtsV1).
        match challenge.scheme {
            X402Scheme::VernamStreamV1 => {
                if (hdr.allowed_lane & CAP_DOMAIN_STREAM_CHANNEL) == 0 {
                    return Err(X402Error::UnauthorizedDomain {
                        required: CAP_DOMAIN_STREAM_CHANNEL,
                        allowed: hdr.allowed_lane,
                    });
                }
                let Some(ch_state) = self.stream_channels.get_mut(&(*recipient.as_bytes(), asset_id))
                else {
                    return Err(X402Error::ChannelNotFound(0));
                };
                if !ct_eq_32(&ch_state.asset_id, &asset_id) {
                    return Err(X402Error::UnauthorizedAsset(asset_id));
                }

                // M-01 & HIGH-21: If a prior quote was rejected before confirmation, reuse its
                // already-accounted `pending_unconfirmed_tick` (zero incremental spend) or only
                // charge the positive delta `price - pending.unconfirmed_delta` so we NEVER roll
                // back transmitted spend caps while still avoiding double-charging!
                let (tick, incremental_spend) =
                    if let Some(pending) = ch_state.pending_unconfirmed_tick.clone() {
                        if price <= pending.unconfirmed_delta {
                            // Tick was already counted in `total_spent`/`epoch_spent` on emit!
                            ch_state.pending_unconfirmed_tick = None;
                            ch_state.confirmed_cumulative = pending.tick.cumulative_paid;
                            (pending.tick, 0u64)
                        } else {
                            let inc = price.saturating_sub(pending.unconfirmed_delta);
                            let next_ep = cur_epoch_spent.checked_add(inc).ok_or(
                                X402Error::PerEpochCapExceeded {
                                    attempted: u64::MAX,
                                    max_per_epoch: self.cert.max_per_epoch,
                                },
                            )?;
                            if next_ep > self.cert.max_per_epoch {
                                return Err(X402Error::PerEpochCapExceeded {
                                    attempted: next_ep,
                                    max_per_epoch: self.cert.max_per_epoch,
                                });
                            }
                            let next_tot = self.total_spent.checked_add(inc).ok_or(
                                X402Error::TotalBudgetExceeded {
                                    attempted: u64::MAX,
                                    max_total_budget: hdr.max_spend_cap,
                                },
                            )?;
                            if next_tot > hdr.max_spend_cap {
                                return Err(X402Error::TotalBudgetExceeded {
                                    attempted: next_tot,
                                    max_total_budget: hdr.max_spend_cap,
                                });
                            }
                            let new_cum = ch_state.confirmed_cumulative.checked_add(price).ok_or(
                                X402Error::InsufficientChannelDeposit {
                                    required: price,
                                    remaining: ch_state
                                        .deposit
                                        .saturating_sub(ch_state.confirmed_cumulative),
                                },
                            )?;
                            if new_cum > ch_state.deposit {
                                return Err(X402Error::InsufficientChannelDeposit {
                                    required: price,
                                    remaining: ch_state
                                        .deposit
                                        .saturating_sub(ch_state.confirmed_cumulative),
                                });
                            }
                            let fresh_tick = {
                                let mut ch = lock_recover(&ch_state.channel);
                                ch.emit_tick(self.current_epoch, ch_state.next_emit_seq, new_cum)?
                            };
                            ch_state.next_emit_seq = ch_state.next_emit_seq.saturating_add(1);
                            ch_state.emitted_cumulative = new_cum;
                            ch_state.confirmed_cumulative = new_cum;
                            ch_state.pending_unconfirmed_tick = None;
                            (fresh_tick, inc)
                        }
                    } else {
                        let next_ep = cur_epoch_spent.checked_add(price).ok_or(
                            X402Error::PerEpochCapExceeded {
                                attempted: u64::MAX,
                                max_per_epoch: self.cert.max_per_epoch,
                            },
                        )?;
                        if next_ep > self.cert.max_per_epoch {
                            return Err(X402Error::PerEpochCapExceeded {
                                attempted: next_ep,
                                max_per_epoch: self.cert.max_per_epoch,
                            });
                        }
                        let next_tot = self.total_spent.checked_add(price).ok_or(
                            X402Error::TotalBudgetExceeded {
                                attempted: u64::MAX,
                                max_total_budget: hdr.max_spend_cap,
                            },
                        )?;
                        if next_tot > hdr.max_spend_cap {
                            return Err(X402Error::TotalBudgetExceeded {
                                attempted: next_tot,
                                max_total_budget: hdr.max_spend_cap,
                            });
                        }
                        let new_cum = ch_state.emitted_cumulative.checked_add(price).ok_or(
                            X402Error::InsufficientChannelDeposit {
                                required: price,
                                remaining: ch_state
                                    .deposit
                                    .saturating_sub(ch_state.emitted_cumulative),
                            },
                        )?;
                        if new_cum > ch_state.deposit {
                            return Err(X402Error::InsufficientChannelDeposit {
                                required: price,
                                remaining: ch_state
                                    .deposit
                                    .saturating_sub(ch_state.emitted_cumulative),
                            });
                        }
                        let fresh_tick = {
                            let mut ch = lock_recover(&ch_state.channel);
                            ch.emit_tick(self.current_epoch, ch_state.next_emit_seq, new_cum)?
                        };
                        ch_state.next_emit_seq = ch_state.next_emit_seq.saturating_add(1);
                        ch_state.emitted_cumulative = new_cum;
                        ch_state.confirmed_cumulative = new_cum;
                        (fresh_tick, price)
                    };

                let binding_tag = compute_stream_quote_binding_tag(
                    ch_state.cw_r,
                    ch_state.channel_id,
                    tick.seq,
                    tick.cumulative_paid,
                    tick.cw_tag,
                    &challenge.quote_id,
                    &self.cert.cert_id,
                    &asset_id,
                    &challenge.resource_path,
                );
                let payment = X402PaymentHeader::StreamTick(StreamTickPayment {
                    channel_id: ch_state.channel_id,
                    quote_id: challenge.quote_id,
                    tick,
                    cert_id: self.cert.cert_id,
                    epoch: self.current_epoch,
                    quote_binding_tag: binding_tag,
                });
                let final_epoch_spent = cur_epoch_spent.saturating_add(incremental_spend);
                let final_total_spent = self.total_spent.saturating_add(incremental_spend);
                self.total_spent = final_total_spent;
                self.epoch_spent
                    .insert(self.current_epoch, final_epoch_spent);
                self.paid_quotes.insert(challenge.quote_id);
                Ok(payment)
            }
            X402Scheme::VernamOtsV1 => {
                if (hdr.allowed_lane & CAP_DOMAIN_EXPRESS) == 0 {
                    return Err(X402Error::UnauthorizedDomain {
                        required: CAP_DOMAIN_EXPRESS,
                        allowed: hdr.allowed_lane,
                    });
                }
                let next_epoch_spent = cur_epoch_spent.checked_add(price).ok_or(
                    X402Error::PerEpochCapExceeded {
                        attempted: u64::MAX,
                        max_per_epoch: self.cert.max_per_epoch,
                    },
                )?;
                if next_epoch_spent > self.cert.max_per_epoch {
                    return Err(X402Error::PerEpochCapExceeded {
                        attempted: next_epoch_spent,
                        max_per_epoch: self.cert.max_per_epoch,
                    });
                }
                let next_total_spent = self.total_spent.checked_add(price).ok_or(
                    X402Error::TotalBudgetExceeded {
                        attempted: u64::MAX,
                        max_total_budget: hdr.max_spend_cap,
                    },
                )?;
                if next_total_spent > hdr.max_spend_cap {
                    return Err(X402Error::TotalBudgetExceeded {
                        attempted: next_total_spent,
                        max_total_budget: hdr.max_spend_cap,
                    });
                }
                let leaf = self.next_leaf;
                if leaf >= self.agent_tree.public_key().max_signatures() {
                    return Err(X402Error::OtsFailure(OtsError::TreeExhausted.to_string()));
                }
                let mut utx = UnsignedTx::express(
                    self.network,
                    self.agent_tree.address(),
                    recipient,
                    price,
                    0,
                    self.next_tx_nonce,
                    0,
                );
                utx.payload_hash = compute_ots_quote_payload_hash(
                    &challenge.quote_id,
                    &asset_id,
                    &challenge.resource_path,
                    self.network.chain_id(),
                );
                #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
                {
                    let msg = utx.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
                    let sig = self.agent_tree.sign_leaf_raw(
                        &self.agent_seed,
                        leaf,
                        TxDomain::Express,
                        self.network.chain_id(),
                        &msg,
                    )?;
                    let signed_tx = SignedTx {
                        tx: utx,
                        auth: TxAuthProof::OtsHash {
                            sender_pubkey: self.agent_tree.public_key(),
                            sig,
                        },
                    };
                    self.next_leaf = leaf + 1;
                    self.next_tx_nonce = self.next_tx_nonce.saturating_add(1);
                    self.total_spent = next_total_spent;
                    self.epoch_spent.insert(self.current_epoch, next_epoch_spent);
                    self.paid_quotes.insert(challenge.quote_id);
                    Ok(X402PaymentHeader::DirectOts(DirectOtsPayment {
                        quote_id: challenge.quote_id,
                        signed_tx,
                        cert_id: Some(self.cert.cert_id),
                        capability_cert: if self.include_cert_in_ots_header {
                            Some(self.cert.clone())
                        } else {
                            None
                        },
                    }))
                }
                #[cfg(not(any(test, all(feature = "bench-sim", not(feature = "mainnet")))))]
                {
                    let _ = (leaf, &utx, next_total_spent, next_epoch_spent);
                    Err(X402Error::UnsupportedScheme(
                        "direct-ots in-memory signing is disabled in mainnet builds (use WAL-backed OneTimeOtsLeaf or ItStreamChannel)"
                            .to_string(),
                    ))
                }
            }
        }
    }

    /// Fetch `GET /x402/catalog` from an [`X402McpServer`].
    pub fn fetch_catalog(&self, server_addr: &str) -> Result<String, X402Error> {
        let resp = http_exchange(server_addr, "GET", "/x402/catalog", &[], "")?;
        if resp.status != 200 {
            return Err(X402Error::HttpError {
                status: resp.status,
                body: resp.body,
            });
        }
        Ok(resp.body)
    }

    /// Call MCP `initialize` over `POST /mcp`.
    pub fn call_mcp_initialize(
        &self,
        server_addr: &str,
        request_id: u64,
    ) -> Result<String, X402Error> {
        let payload = format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{request_id},\"method\":\"initialize\",\"params\":{{\"protocolVersion\":\"2025-03-26\",\"clientInfo\":{{\"name\":\"vernam-x402-agent\",\"version\":\"6.0\"}}}}}}"
        );
        let resp = http_exchange(server_addr, "POST", "/mcp", &[], &payload)?;
        if resp.status != 200 {
            return Err(X402Error::HttpError {
                status: resp.status,
                body: resp.body,
            });
        }
        Ok(resp.body)
    }

    /// Call MCP `tools/list` over `POST /mcp`.
    pub fn call_mcp_tools_list(
        &self,
        server_addr: &str,
        request_id: u64,
    ) -> Result<String, X402Error> {
        let payload = format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{request_id},\"method\":\"tools/list\",\"params\":{{}}}}"
        );
        let resp = http_exchange(server_addr, "POST", "/mcp", &[], &payload)?;
        if resp.status != 200 {
            return Err(X402Error::HttpError {
                status: resp.status,
                body: resp.body,
            });
        }
        Ok(resp.body)
    }

    /// Stage any unconfirmed stream tick for reuse when a quote was rejected before confirmation
    /// without rolling back transmitted capability spend caps or `DirectOts` nonces (`HIGH-21`).
    ///
    /// Security invariant (`HIGH-21`): Once a signed `DirectOts` transaction or `ItCwTick` has
    /// been transmitted on the wire, `total_spent`, `epoch_spent`, `next_tx_nonce`, and
    /// `next_leaf` are NEVER decremented, so a malicious server returning HTTP `402` cannot reset
    /// client-side spend caps to harvest excess signed liabilities.
    pub fn rollback_rejected_payment(
        &mut self,
        challenge: &X402PaymentRequired,
        payment: &X402PaymentHeader,
        prev_confirmed_cumulative: Option<u64>,
        charged_amount: u64,
    ) {
        self.paid_quotes.remove(&challenge.quote_id);
        match payment {
            X402PaymentHeader::StreamTick(st) => {
                if let Ok((_, recipient, asset_id)) = challenge.validate()
                    && let Some(ch_state) =
                        self.stream_channels.get_mut(&(*recipient.as_bytes(), asset_id))
                {
                    let base_cum = prev_confirmed_cumulative
                        .unwrap_or_else(|| st.tick.cumulative_paid.saturating_sub(charged_amount));
                    ch_state.confirmed_cumulative = base_cum;
                    let delta = st.tick.cumulative_paid.saturating_sub(base_cum);
                    if delta > 0 {
                        ch_state.pending_unconfirmed_tick = Some(PendingStreamTick {
                            tick: st.tick,
                            unconfirmed_delta: delta,
                        });
                    }
                }
            }
            X402PaymentHeader::DirectOts(_) => {
                // HIGH-21: NEVER roll back total_spent, epoch_spent, next_tx_nonce, or next_leaf
                // after a valid L1-settleable DirectOts SignedTx has left the client!
            }
        }
    }

    /// Execute an MCP `tools/call` over `POST /mcp`, automatically handling `402 Payment Required`
    /// with deterministic offline capability enforcement and receipt verification.
    pub fn call_mcp_tool(
        &mut self,
        server_addr: &str,
        request_id: u64,
        tool_name: &str,
        args_json: &str,
    ) -> Result<X402CallOutcome, X402Error> {
        validate_identifier(tool_name)?;
        let args = if args_json.trim().is_empty() {
            "{}"
        } else {
            args_json.trim()
        };
        let payload = format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{request_id},\"method\":\"tools/call\",\"params\":{{\"name\":\"{}\",\"arguments\":{args}}}}}",
            json_escape(tool_name)
        );
        let expected_resource_path = format!("/mcp/tools/{tool_name}");
        self.execute_with_x402(server_addr, "/mcp", &expected_resource_path, &payload, None)
    }

    /// Execute a paid MCP `tools/call` requesting a specific settlement scheme (`vernam-stream-v1`
    /// or `vernam-ots-v1`).
    pub fn call_mcp_tool_with_scheme(
        &mut self,
        server_addr: &str,
        request_id: u64,
        tool_name: &str,
        args_json: &str,
        preferred_scheme: X402Scheme,
    ) -> Result<X402CallOutcome, X402Error> {
        validate_identifier(tool_name)?;
        let args = if args_json.trim().is_empty() {
            "{}"
        } else {
            args_json.trim()
        };
        let payload = format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{request_id},\"method\":\"tools/call\",\"params\":{{\"name\":\"{}\",\"arguments\":{args}}}}}",
            json_escape(tool_name)
        );
        let expected_resource_path = format!("/mcp/tools/{tool_name}");
        self.execute_with_x402(
            server_addr,
            "/mcp",
            &expected_resource_path,
            &payload,
            Some(preferred_scheme),
        )
    }

    /// Execute a paid HTTP resource call at `POST /x402/resource/<resource_name>`.
    pub fn call_paid_resource(
        &mut self,
        server_addr: &str,
        resource_name: &str,
        body_json: &str,
        preferred_scheme: Option<X402Scheme>,
    ) -> Result<X402CallOutcome, X402Error> {
        validate_identifier(resource_name)?;
        let path = format!("/x402/resource/{resource_name}");
        let body = if body_json.trim().is_empty() {
            "{}"
        } else {
            body_json.trim()
        };
        self.execute_with_x402(server_addr, &path, &path, body, preferred_scheme)
    }

    fn execute_with_x402(
        &mut self,
        server_addr: &str,
        path: &str,
        expected_resource_path: &str,
        payload: &str,
        preferred_scheme: Option<X402Scheme>,
    ) -> Result<X402CallOutcome, X402Error> {
        let mut init_headers: Vec<(&str, &str)> = Vec::new();
        if let Some(scheme) = preferred_scheme {
            init_headers.push(("X-PAYMENT-SCHEME", scheme.as_str()));
        }
        let first = http_exchange(server_addr, "POST", path, &init_headers, payload)?;
        if first.status == 200 {
            return Ok(X402CallOutcome {
                status: 200,
                body: first.body,
                challenge: None,
                receipt: None,
            });
        }
        if first.status != 402 {
            return Err(X402Error::HttpError {
                status: first.status,
                body: first.body,
            });
        }

        // Parse X-PAYMENT-REQUIRED header AND verify JSON body matches (preventing split-view).
        let hdr_raw = first
            .headers
            .get("x-payment-required")
            .ok_or_else(|| {
                X402Error::InvalidWireFormat("HTTP 402 response missing X-PAYMENT-REQUIRED".into())
            })?;
        let challenge = X402PaymentRequired::from_json(hdr_raw)?;
        let body_challenge = X402PaymentRequired::from_json(&first.body)?;
        if challenge != body_challenge {
            return Err(X402Error::InvalidWireFormat(
                "X-PAYMENT-REQUIRED header does not match 402 JSON body".into(),
            ));
        }
        // M-02: Bind challenge.resource_path to the requested endpoint and enforce preferred_scheme
        // BEFORE signing any payment so a malicious server/MITM cannot coerce cross-resource or
        // cross-scheme payments!
        if challenge.resource_path != expected_resource_path {
            return Err(X402Error::ResourceMismatch {
                expected: expected_resource_path.to_string(),
                got: challenge.resource_path,
            });
        }
        if let Some(req_scheme) = preferred_scheme
            && challenge.scheme != req_scheme
        {
            return Err(X402Error::SchemeMismatch {
                expected: req_scheme,
                got: challenge.scheme,
            });
        }

        let prev_total_spent = self.total_spent;
        let prev_confirmed_cum = challenge
            .validate()
            .ok()
            .and_then(|(_, rec, aid)| self.stream_channels.get(&(*rec.as_bytes(), aid)))
            .map(|s| s.confirmed_cumulative);

        let now = self.now_unix();
        let payment = self.pay_402_challenge(&challenge, now)?;
        let charged = self.total_spent.saturating_sub(prev_total_spent);
        let payment_hdr_val = payment.to_header_value();
        let retry_headers = [(HEADER_X_PAYMENT, payment_hdr_val.as_str())];
        let second = match http_exchange(server_addr, "POST", path, &retry_headers, payload) {
            Ok(resp) => resp,
            Err(io_err) => {
                // H-08: Never roll back after transmitting payment on the wire! A post-send
                // transport error may follow server-side settlement; rolling back would brick
                // stream channels, lock out OTS nonces, and under-count spend caps.
                return Err(io_err);
            }
        };
        if second.status != 200 {
            // HIGH-21: NEVER roll back total_spent, epoch_spent, or next_tx_nonce once a signed
            // payment has been transmitted on the wire! On explicit pre-settlement 402 without a
            // receipt, only stage an unconfirmed StreamTick for zero-delta reuse (never reducing
            // spend caps or nonces).
            if second.status == 402 && !second.headers.contains_key("x-payment-response") {
                self.rollback_rejected_payment(&challenge, &payment, prev_confirmed_cum, charged);
            }
            return Err(X402Error::HttpError {
                status: second.status,
                body: second.body,
            });
        }

        let receipt_raw = second
            .headers
            .get("x-payment-response")
            .ok_or_else(|| {
                X402Error::InvalidWireFormat(
                    "paid 200 OK response missing X-PAYMENT-RESPONSE".into(),
                )
            })?;
        let receipt = X402PaymentReceipt::from_json(receipt_raw)?;
        let (_, recipient, asset_id) = challenge.validate()?;
        let expected_cw_r = match &payment {
            X402PaymentHeader::StreamTick(_) => self
                .stream_channels
                .get(&(*recipient.as_bytes(), asset_id))
                .map(|s| s.cw_r),
            X402PaymentHeader::DirectOts(_) => None,
        };
        let expected_ots_tx_hash = match &payment {
            X402PaymentHeader::DirectOts(p) => Some(p.signed_tx.tx.tx_hash()),
            X402PaymentHeader::StreamTick(_) => None,
        };
        let expected_server_key = self.pinned_server_auth_keys.get(recipient.as_bytes());
        if !receipt.verify_for_challenge(
            &challenge,
            expected_cw_r,
            expected_ots_tx_hash.as_ref(),
            expected_server_key,
        ) {
            return Err(X402Error::InvalidReceiptSignature);
        }

        Ok(X402CallOutcome {
            status: 200,
            body: second.body,
            challenge: Some(challenge),
            receipt: Some(receipt),
        })
    }
}

// ============================================================================
// 3. Live HTTP x402 V2 + MCP JSON-RPC 2.0 Paid-Tool Server (`X402McpServer`)
// ============================================================================

/// Pluggable tool/resource handler closure invoked after free check or x402 payment verification.
pub type ToolHandler = Arc<dyn Fn(&str) -> Result<String, String> + Send + Sync>;

/// Auditable settlement record produced by a [`DirectOtsSettlementBackend`] after verifying
/// on-chain sender balance, nonce monotonicity, and atomic debit/credit (`C-01`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SettledOtsRecord {
    pub quote_id: [u8; 16],
    pub asset_id: [u8; 32],
    pub sender: [u8; 32],
    pub recipient: [u8; 32],
    pub amount: u64,
    pub tx_nonce: u64,
    pub signed_tx: SignedTx,
    pub settled_unix: u64,
}

/// Authoritative L1 / `VernamAsset` settlement backend for `DirectOtsPayment` (`C-01`).
///
/// Implementations MUST verify that `signed_tx.tx.sender` holds at least `signed_tx.tx.amount`
/// units of `asset_id` on-chain, enforce monotonic sender nonces, debit/settle the transfer, and
/// retain or broadcast `signed_tx` before the gateway executes any paid tool or returns HTTP `200 OK`.
pub trait DirectOtsSettlementBackend: Send + Sync {
    fn settle_direct_ots(
        &self,
        quote_id: [u8; 16],
        asset_id: [u8; 32],
        required_amount: u64,
        signed_tx: &SignedTx,
        now_unix: u64,
    ) -> Result<SettledOtsRecord, X402Error>;

    /// Return the number of settled `SignedTx` records retained by this backend.
    fn settled_tx_count(&self) -> usize;
}

struct InMemoryL1LedgerState {
    balances: BTreeMap<([u8; 32], [u8; 32]), u64>,
    last_nonce: BTreeMap<[u8; 32], u64>,
    settled_txs: VecDeque<SettledOtsRecord>,
}

/// Concrete in-memory L1 + `VernamAsset` settlement ledger implementing [`DirectOtsSettlementBackend`]
/// (`C-01`). Rejects zero-balance / underfunded accounts, enforces strict monotonic sender nonces,
/// settles both native VRNM and custom `VernamAsset` balances distinctly, and retains every
/// settled [`SignedTx`] in a bounded audit ring.
pub struct InMemoryL1SettlementLedger {
    state: Mutex<InMemoryL1LedgerState>,
}

impl Default for InMemoryL1SettlementLedger {
    fn default() -> Self {
        Self::new()
    }
}

impl InMemoryL1SettlementLedger {
    pub fn new() -> Self {
        Self {
            state: Mutex::new(InMemoryL1LedgerState {
                balances: BTreeMap::new(),
                last_nonce: BTreeMap::new(),
                settled_txs: VecDeque::new(),
            }),
        }
    }

    /// Credit `amount` native VRNM units to `account`.
    pub fn credit_native(&self, account: [u8; 32], amount: u64) {
        self.credit_asset(account, X402_NATIVE_VRNM_ASSET_ID, amount);
    }

    /// Credit `amount` units of `asset_id` (native VRNM or custom `VernamAsset`) to `account`.
    pub fn credit_asset(&self, account: [u8; 32], asset_id: [u8; 32], amount: u64) {
        let mut guard = lock_recover(&self.state);
        let entry = guard.balances.entry((account, asset_id)).or_insert(0);
        *entry = entry.saturating_add(amount);
    }

    /// Query the current on-chain balance of `(account, asset_id)`.
    pub fn balance_of(&self, account: &[u8; 32], asset_id: &[u8; 32]) -> u64 {
        let guard = lock_recover(&self.state);
        guard.balances.get(&(*account, *asset_id)).copied().unwrap_or(0)
    }

    /// Return a snapshot of all retained settled `SignedTx` records.
    pub fn settled_records(&self) -> Vec<SettledOtsRecord> {
        let guard = lock_recover(&self.state);
        guard.settled_txs.iter().cloned().collect()
    }
}

impl DirectOtsSettlementBackend for InMemoryL1SettlementLedger {
    fn settle_direct_ots(
        &self,
        quote_id: [u8; 16],
        asset_id: [u8; 32],
        required_amount: u64,
        signed_tx: &SignedTx,
        now_unix: u64,
    ) -> Result<SettledOtsRecord, X402Error> {
        let amount = signed_tx.tx.amount;
        let fee = signed_tx.tx.fee;
        if amount < required_amount {
            return Err(X402Error::Underpayment {
                required: required_amount,
                paid: amount,
            });
        }
        // M-05: Validate and debit `amount + fee` so L1 cannot reject the broadcast tx for
        // insufficient balance covering transaction fees.
        let total_debit = amount.checked_add(fee).ok_or_else(|| {
            X402Error::OtsFailure("amount + fee overflow during L1 settlement".into())
        })?;
        let sender = *signed_tx.tx.sender.as_bytes();
        let recipient = *signed_tx.tx.recipient.as_bytes();
        // C-05: Reject self-transfer (`sender == recipient`) to eliminate balance inflation.
        if ct_eq_32(&sender, &recipient) {
            return Err(X402Error::UnauthorizedRecipient(recipient));
        }
        let mut guard = lock_recover(&self.state);

        let prev_nonce = guard.last_nonce.get(&sender).copied().unwrap_or(0);
        if signed_tx.tx.nonce <= prev_nonce {
            return Err(X402Error::OtsFailure(format!(
                "stale or replayed tx nonce {} (last={prev_nonce})",
                signed_tx.tx.nonce
            )));
        }

        let available = guard.balances.get(&(sender, asset_id)).copied().unwrap_or(0);
        if available < total_debit {
            return Err(X402Error::InsufficientL1Balance {
                asset_id,
                required: total_debit,
                available,
            });
        }
        let next_sender_bal = available - total_debit;
        let rec_bal = guard
            .balances
            .get(&(recipient, asset_id))
            .copied()
            .unwrap_or(0);
        let new_rec_bal = rec_bal.checked_add(amount).ok_or_else(|| {
            X402Error::OtsFailure("recipient L1 balance overflow during settlement".into())
        })?;

        // Commit atomic debit/credit, nonce progression, and SignedTx retention.
        guard.balances.insert((sender, asset_id), next_sender_bal);
        guard.balances.insert((recipient, asset_id), new_rec_bal);
        guard.last_nonce.insert(sender, signed_tx.tx.nonce);

        let record = SettledOtsRecord {
            quote_id,
            asset_id,
            sender,
            recipient,
            amount,
            tx_nonce: signed_tx.tx.nonce,
            signed_tx: signed_tx.clone(),
            settled_unix: now_unix,
        };
        if guard.settled_txs.len() >= MAX_RETAINED_SETTLED_TXS {
            guard.settled_txs.pop_front();
        }
        guard.settled_txs.push_back(record.clone());
        Ok(record)
    }

    fn settled_tx_count(&self) -> usize {
        lock_recover(&self.state).settled_txs.len()
    }
}

/// Configuration for [`X402McpServer`].
#[derive(Debug, Clone)]
pub struct X402ServerConfig {
    pub server_name: String,
    pub server_version: String,
    pub network: Network,
    pub recipient_addr: VernamAddress,
    pub default_scheme: X402Scheme,
    pub current_epoch: u64,
    pub current_height: u64,
    pub quote_ttl_secs: u64,
    pub allowed_hosts: Vec<String>,
}

impl X402ServerConfig {
    /// Construct a production-safe default config for a given network and payee address.
    pub fn new(server_name: impl Into<String>, network: Network, recipient_addr: VernamAddress) -> Self {
        Self {
            server_name: server_name.into(),
            server_version: env!("CARGO_PKG_VERSION").to_string(),
            network,
            recipient_addr,
            default_scheme: X402Scheme::VernamStreamV1,
            current_epoch: 1,
            current_height: 1,
            quote_ttl_secs: DEFAULT_QUOTE_TTL_SECS,
            allowed_hosts: Vec::new(),
        }
    }
}

struct RegisteredEndpoint {
    name: String,
    description: String,
    price_units: u64,
    asset_id: [u8; 32],
    handler: ToolHandler,
}

#[derive(Clone)]
struct ActiveQuote {
    challenge: X402PaymentRequired,
    asset_id: [u8; 32],
}

enum ServerChannelBackend {
    Shared(Arc<Mutex<ItStreamChannel>>),
    Detached(DetachedPayeeChannel),
}

struct RegisteredStreamChannel {
    backend: ServerChannelBackend,
    asset_id: [u8; 32],
    cert_id: [u8; 32],
    cw_r: u128,
    deposit: u64,
    payee_addr: [u8; 32],
}

impl Drop for RegisteredStreamChannel {
    fn drop(&mut self) {
        zeroize_u128(&mut self.cw_r);
    }
}

struct TrackedCertSpend {
    cert: AgentCapabilityCert,
    total_spent: u64,
    epoch_spent: BTreeMap<u64, u64>,
}

struct X402ServerState {
    config: X402ServerConfig,
    receipt_signing_key: [u8; 32],
    clock_override_unix: Option<u64>,
    tools: BTreeMap<String, RegisteredEndpoint>,
    resources: BTreeMap<String, RegisteredEndpoint>,
    active_quotes: BTreeMap<[u8; 16], ActiveQuote>,
    /// FIFO issuance order for active quotes (`M-01`: evict expired/oldest, never random min-key).
    active_quotes_fifo: VecDeque<[u8; 16]>,
    /// Per-IP unpaid 402 quote issuance rate limiter (`M-01`).
    quote_rate_by_ip: BTreeMap<IpAddr, (u64, u32)>,
    seen_quotes: BTreeSet<[u8; 16]>,
    seen_quotes_fifo: VecDeque<[u8; 16]>,
    /// Quotes currently undergoing unlocked L1 settlement so concurrent requests cannot double-settle (`M-06`, `HIGH-20`).
    in_flight_quotes: BTreeSet<[u8; 16]>,
    /// WOTS+ `(sender, leaf_idx)` currently undergoing unlocked `DirectOts` L1 settlement (`HIGH-20`).
    in_flight_leaves: BTreeSet<(VernamAddress, u32)>,
    stream_channels: BTreeMap<u64, RegisteredStreamChannel>,
    certs: BTreeMap<[u8; 32], TrackedCertSpend>,
    /// Reverse lookup `agent_address -> set of registered cert_ids` (`H-01`).
    agent_certs: BTreeMap<[u8; 32], BTreeSet<[u8; 32]>>,
    /// Permanent set of agent hot keys ever bound to an `AgentCapabilityCert` (`M-06`).
    /// Prevents expired inline cert eviction from re-enabling unrestricted `DirectOtsPayment`.
    known_delegated_agents: BTreeSet<[u8; 32]>,
    /// FIFO registration order for bounded cert cache (`H-02`).
    certs_fifo: VecDeque<[u8; 32]>,
    /// Operator-registered certs pinned against inline-cert eviction (`H-02`).
    pinned_certs: BTreeSet<[u8; 32]>,
    /// Pluggable authoritative L1 / `VernamAsset` settlement backend for `DirectOtsPayment` (`C-01`).
    ots_settlement_backend: Option<Arc<dyn DirectOtsSettlementBackend>>,
    /// Retained audit ring of settled `DirectOtsPayment` transactions (`C-01`).
    retained_ots_txs: VecDeque<SettledOtsRecord>,
    spent_leaves: SpentLeafRegistry,
    total_settled_payments: u64,
    total_settled_units: u64,
}

impl Drop for X402ServerState {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.receipt_signing_key);
    }
}

impl X402ServerState {
    fn now_unix(&self) -> u64 {
        self.clock_override_unix.unwrap_or_else(current_unix_secs)
    }

    fn prune_expired_quotes(&mut self, now: u64) {
        self.active_quotes
            .retain(|_, q| q.challenge.expires_unix > now);
        self.active_quotes_fifo
            .retain(|qid| self.active_quotes.contains_key(qid));
    }

    /// Normalize client IP into a rate-limit / connection-cap bucket (`M-07`).
    /// IPv4 retains exact `/32`; IPv6 masks to its `/64` prefix so a single `/64` attacker
    /// cannot bypass per-IP TCP slot limits or quote rate limits.
    #[inline]
    fn ip_rate_bucket(ip: IpAddr) -> IpAddr {
        match ip {
            IpAddr::V4(v4) => IpAddr::V4(v4),
            IpAddr::V6(v6) => {
                let s = v6.segments();
                IpAddr::V6(std::net::Ipv6Addr::new(s[0], s[1], s[2], s[3], 0, 0, 0, 0))
            }
        }
    }

    fn check_quote_rate_limit(
        &mut self,
        peer_ip: Option<IpAddr>,
        now: u64,
    ) -> Result<(), X402Error> {
        let Some(raw_ip) = peer_ip else {
            return Ok(());
        };
        let ip = Self::ip_rate_bucket(raw_ip);
        if self.quote_rate_by_ip.len() >= MAX_TRACKED_RATE_IPS
            && !self.quote_rate_by_ip.contains_key(&ip)
        {
            self.quote_rate_by_ip
                .retain(|_, (win_start, _)| now.saturating_sub(*win_start) < QUOTE_RATE_WINDOW_SECS);
            // M-07: Evict strictly OLDEST window start instead of lexicographically smallest IP.
            if self.quote_rate_by_ip.len() >= MAX_TRACKED_RATE_IPS
                && let Some(oldest_ip) = self
                    .quote_rate_by_ip
                    .iter()
                    .min_by_key(|(_, (win_start, _))| *win_start)
                    .map(|(k, _)| *k)
            {
                self.quote_rate_by_ip.remove(&oldest_ip);
            }
        }
        let entry = self.quote_rate_by_ip.entry(ip).or_insert((now, 0));
        if now.saturating_sub(entry.0) >= QUOTE_RATE_WINDOW_SECS {
            *entry = (now, 1);
            return Ok(());
        }
        if entry.1 >= MAX_QUOTES_PER_IP_PER_WINDOW {
            return Err(X402Error::RateLimitExceeded);
        }
        entry.1 = entry.1.saturating_add(1);
        Ok(())
    }

    fn remove_cert_entry(&mut self, cid: &[u8; 32]) {
        if let Some(removed) = self.certs.remove(cid) {
            let agent_addr = *removed.cert.agent_pubkey.address().as_bytes();
            if let Some(set) = self.agent_certs.get_mut(&agent_addr) {
                set.remove(cid);
                if set.is_empty() {
                    self.agent_certs.remove(&agent_addr);
                }
            }
            self.pinned_certs.remove(cid);
        }
    }

    /// Read-only pre-check confirming `cid` is either already cached or a slot can be allocated
    /// without evicting pinned certs or unexpired certs with non-zero `total_spent` (`H-09`, `MED-14`).
    fn check_cert_cache_capacity(
        &self,
        cid: &[u8; 32],
        current_epoch: u64,
    ) -> Result<(), X402Error> {
        if self.certs.contains_key(cid) {
            return Ok(());
        }
        let unpinned_count = self.certs.len().saturating_sub(self.pinned_certs.len());
        if self.certs.len() < MAX_REGISTERED_CERTS && unpinned_count < MAX_INLINE_CERTS {
            return Ok(());
        }
        let has_evictable = self.certs.iter().any(|(id, tr)| {
            !self.pinned_certs.contains(id)
                && (tr.cert.header.epoch_end < current_epoch || tr.total_spent == 0)
        });
        if has_evictable {
            Ok(())
        } else {
            Err(X402Error::CapacityExceeded(
                "MAX_REGISTERED_CERTS or MAX_INLINE_CERTS reached with active/pinned certificates",
            ))
        }
    }

    fn insert_cert_bounded(
        &mut self,
        cert: AgentCapabilityCert,
        pinned: bool,
        current_epoch: u64,
    ) -> Result<(), X402Error> {
        let cid = cert.cert_id;
        let agent_addr = *cert.agent_pubkey.address().as_bytes();
        if self.certs.contains_key(&cid) {
            if pinned {
                self.pinned_certs.insert(cid);
            }
            self.agent_certs.entry(agent_addr).or_default().insert(cid);
            return Ok(());
        }
        // MED-14: Enforce strict bounded epoch span for unpinned inline certs so attackers cannot
        // pin cache slots indefinitely via `epoch_end = u64::MAX`.
        if !pinned {
            let span = cert.header.epoch_end.saturating_sub(current_epoch);
            if span > MAX_INLINE_CERT_EPOCH_SPAN {
                return Err(X402Error::CapabilityVerificationFailed(format!(
                    "inline capability cert epoch span {span} exceeds MAX_INLINE_CERT_EPOCH_SPAN ({MAX_INLINE_CERT_EPOCH_SPAN})"
                )));
            }
        }
        // H-02, H-09, MED-14: Enforce BOTH total MAX_REGISTERED_CERTS cap AND separate
        // MAX_INLINE_CERTS cap for unpinned inline certs so unprivileged callers can NEVER
        // exhaust operator-pinned slots! Sweep expired unpinned certs first, then evict ONLY
        // unpinned zero-spend certs from FIFO.
        let need_evict = |s: &Self| {
            let unpinned = s.certs.len().saturating_sub(s.pinned_certs.len());
            s.certs.len() >= MAX_REGISTERED_CERTS || (!pinned && unpinned >= MAX_INLINE_CERTS)
        };
        if need_evict(self) {
            let expired: Vec<[u8; 32]> = self
                .certs
                .iter()
                .filter(|(id, tr)| {
                    !self.pinned_certs.contains(*id) && tr.cert.header.epoch_end < current_epoch
                })
                .map(|(id, _)| *id)
                .collect();
            for eid in expired {
                self.remove_cert_entry(&eid);
            }
            self.certs_fifo.retain(|id| self.certs.contains_key(id));
        }
        while need_evict(self) {
            if let Some(pos) = self.certs_fifo.iter().position(|id| {
                !self.pinned_certs.contains(id)
                    && self
                        .certs
                        .get(id)
                        .map(|tr| tr.total_spent == 0 || tr.cert.header.epoch_end < current_epoch)
                        .unwrap_or(true)
            }) {
                if let Some(old_cid) = self.certs_fifo.remove(pos) {
                    self.remove_cert_entry(&old_cid);
                }
            } else {
                return Err(X402Error::CapacityExceeded(
                    "MAX_REGISTERED_CERTS or MAX_INLINE_CERTS reached with active/pinned certificates",
                ));
            }
        }
        self.certs.insert(
            cid,
            TrackedCertSpend {
                cert,
                total_spent: 0,
                epoch_spent: BTreeMap::new(),
            },
        );
        self.agent_certs.entry(agent_addr).or_default().insert(cid);
        self.known_delegated_agents.insert(agent_addr);
        self.certs_fifo.push_back(cid);
        if pinned {
            self.pinned_certs.insert(cid);
        }
        Ok(())
    }

    fn record_seen_quote(&mut self, quote_id: [u8; 16]) {
        if self.seen_quotes.insert(quote_id) {
            self.seen_quotes_fifo.push_back(quote_id);
            while self.seen_quotes_fifo.len() > MAX_SEEN_QUOTES {
                if let Some(old) = self.seen_quotes_fifo.pop_front() {
                    self.seen_quotes.remove(&old);
                }
            }
        }
    }

    fn issue_quote(
        &mut self,
        resource_path: String,
        price_units: u64,
        asset_id: [u8; 32],
        preferred_scheme: Option<X402Scheme>,
        peer_ip: Option<IpAddr>,
    ) -> Result<X402PaymentRequired, X402Error> {
        let now = self.now_unix();
        self.check_quote_rate_limit(peer_ip, now)?;
        self.prune_expired_quotes(now);
        // M-01: Evict strictly OLDEST live quote (FIFO), never random lexicographically smallest key!
        while self.active_quotes.len() >= MAX_ACTIVE_QUOTES {
            if let Some(oldest_key) = self.active_quotes_fifo.pop_front() {
                self.active_quotes.remove(&oldest_key);
            } else {
                break;
            }
        }
        let mut quote_id = [0u8; 16];
        fill_os_random(&mut quote_id);
        let scheme = preferred_scheme.unwrap_or(self.config.default_scheme);
        let ttl = self.config.quote_ttl_secs.max(1);
        let challenge = X402PaymentRequired {
            version: X402_PROTOCOL_VERSION.to_string(),
            scheme,
            network: x402_network_id(self.config.network).to_string(),
            asset_id_hex: encode_hex(&asset_id),
            price_units,
            recipient_bech32m: self.config.recipient_addr.to_bech32m(self.config.network),
            resource_path,
            quote_id,
            expires_unix: now.saturating_add(ttl),
            crypto_suite_id: scheme.crypto_suite_id(),
        };
        self.active_quotes.insert(
            quote_id,
            ActiveQuote {
                challenge: challenge.clone(),
                asset_id,
            },
        );
        self.active_quotes_fifo.push_back(quote_id);
        Ok(challenge)
    }

    fn verify_and_settle_payment(
        &mut self,
        expected_resource_path: &str,
        required_price: u64,
        required_asset_id: [u8; 32],
        payment: X402PaymentHeader,
    ) -> Result<X402PaymentReceipt, X402Error> {
        let now = self.now_unix();
        let quote_id = payment.quote_id();

        if self.seen_quotes.contains(&quote_id) {
            return Err(X402Error::QuoteReplayed(quote_id));
        }
        let Some(active) = self.active_quotes.get(&quote_id).cloned() else {
            return Err(X402Error::UnknownQuote(quote_id));
        };
        if now > active.challenge.expires_unix {
            self.active_quotes.remove(&quote_id);
            return Err(X402Error::QuoteExpired {
                expires_unix: active.challenge.expires_unix,
                now_unix: now,
            });
        }
        if active.challenge.resource_path != expected_resource_path {
            return Err(X402Error::ResourceMismatch {
                expected: expected_resource_path.to_string(),
                got: active.challenge.resource_path,
            });
        }
        if active.challenge.price_units != required_price
            || !ct_eq_32(&active.asset_id, &required_asset_id)
        {
            return Err(X402Error::InvalidWireFormat(
                "quote price or asset no longer matches endpoint".into(),
            ));
        }
        // H-01: Enforce exact quote-scheme binding so a VernamStreamV1 quote can NEVER be
        // satisfied via DirectOts (or vice versa)!
        if active.challenge.scheme != payment.scheme() {
            return Err(X402Error::SchemeMismatch {
                expected: active.challenge.scheme,
                got: payment.scheme(),
            });
        }

        let current_epoch = self.config.current_epoch;
        let current_height = self.config.current_height;
        let chain_id = self.config.network.chain_id();
        let server_recipient = *self.config.recipient_addr.as_bytes();

        match payment {
            X402PaymentHeader::StreamTick(p) => {
                if p.tick.channel_id != p.channel_id {
                    return Err(X402Error::InvalidWireFormat(
                        "tick.channel_id != payment.channel_id".into(),
                    ));
                }
                if p.epoch != current_epoch {
                    return Err(X402Error::EpochOutOfRange {
                        current: p.epoch,
                        start: current_epoch,
                        end: current_epoch,
                    });
                }

                // Read channel metadata and validate asset_id & quote binding BEFORE mutating channel/pads.
                let (cw_r, ch_asset_id, ch_cert_id, ch_payee, ch_deposit, prev_cum) = {
                    let Some(ch) = self.stream_channels.get(&p.channel_id) else {
                        return Err(X402Error::ChannelNotFound(p.channel_id));
                    };
                    let prev = match &ch.backend {
                        ServerChannelBackend::Shared(arc) => lock_recover(arc).cumulative_paid(),
                        ServerChannelBackend::Detached(det) => det.cumulative_paid(),
                    };
                    (ch.cw_r, ch.asset_id, ch.cert_id, ch.payee_addr, ch.deposit, prev)
                };

                // H-06: Enforce strict channel-asset equality against endpoint required_asset_id!
                if !ct_eq_32(&ch_asset_id, &required_asset_id) {
                    return Err(X402Error::UnauthorizedAsset(ch_asset_id));
                }
                if !ct_eq_32(&ch_payee, &server_recipient) {
                    return Err(X402Error::UnauthorizedRecipient(ch_payee));
                }
                if !ct_eq_32(&ch_cert_id, &p.cert_id) {
                    return Err(X402Error::CapabilityVerificationFailed(
                        "cert_id does not match registered channel capability".into(),
                    ));
                }

                // Constant-time check that this exact tick was emitted for this exact quote/resource.
                let expected_binding = compute_stream_quote_binding_tag(
                    cw_r,
                    p.channel_id,
                    p.tick.seq,
                    p.tick.cumulative_paid,
                    p.tick.cw_tag,
                    &quote_id,
                    &p.cert_id,
                    &required_asset_id,
                    expected_resource_path,
                );
                if !ct_eq_32(&expected_binding, &p.quote_binding_tag) {
                    return Err(X402Error::InvalidQuoteBindingTag);
                }

                // Enforce strictly sufficient payment delta BEFORE burning payee pad!
                let Some(delta_paid) = p.tick.cumulative_paid.checked_sub(prev_cum) else {
                    return Err(X402Error::Underpayment {
                        required: required_price,
                        paid: 0,
                    });
                };
                if delta_paid < required_price {
                    return Err(X402Error::Underpayment {
                        required: required_price,
                        paid: delta_paid,
                    });
                }

                // Enforce offline-signed AgentCapabilityCert limits server-side (defense in depth).
                let (next_total, next_ep, remaining_cap, client_addr) = {
                    let Some(tracked) = self.certs.get(&p.cert_id) else {
                        return Err(X402Error::CapabilityVerificationFailed(
                            "unregistered AgentCapabilityCert".into(),
                        ));
                    };
                    let (nt, ne, rem) = check_cert_spend_limits(
                        tracked,
                        current_epoch,
                        CAP_DOMAIN_STREAM_CHANNEL,
                        &server_recipient,
                        delta_paid,
                    )?;
                    (nt, ne, rem, *tracked.cert.agent_pubkey.address().as_bytes())
                };

                // Execute real Pure-IT CW-MAC + WOTS+ checkpoint + SHA3-256 hashchain verification.
                let new_cumulative = {
                    let ch = self
                        .stream_channels
                        .get_mut(&p.channel_id)
                        .ok_or(X402Error::ChannelNotFound(p.channel_id))?;
                    match &mut ch.backend {
                        ServerChannelBackend::Shared(arc) => {
                            let mut guard = lock_recover(arc);
                            guard.accept_tick(current_epoch, p.tick)?;
                            guard.cumulative_paid()
                        }
                        ServerChannelBackend::Detached(det) => {
                            det.accept_tick(current_epoch, p.tick)?;
                            det.cumulative_paid()
                        }
                    }
                };

                // Atomically commit quote anti-replay and capability spend accounting.
                self.active_quotes.remove(&quote_id);
                self.record_seen_quote(quote_id);
                if let Some(tracked) = self.certs.get_mut(&p.cert_id) {
                    tracked.total_spent = next_total;
                    tracked.epoch_spent.insert(current_epoch, next_ep);
                }
                self.total_settled_payments = self.total_settled_payments.saturating_add(1);
                self.total_settled_units = self.total_settled_units.saturating_add(delta_paid);

                let remaining_channel_balance = ch_deposit.saturating_sub(new_cumulative);
                let digest = X402PaymentReceipt::compute_digest(
                    X402Scheme::VernamStreamV1,
                    &quote_id,
                    delta_paid,
                    remaining_channel_balance,
                    remaining_cap,
                    now,
                );
                let server_auth_tag =
                    X402PaymentReceipt::compute_server_auth_tag(&self.receipt_signing_key, &digest);
                let mut client_key = X402PaymentReceipt::derive_client_receipt_key(
                    &self.receipt_signing_key,
                    &client_addr,
                );
                let client_auth_tag =
                    Some(X402PaymentReceipt::compute_client_auth_tag(&client_key, &digest));
                zeroize_bytes(&mut client_key);
                let channel_ack_tag = Some(X402PaymentReceipt::compute_channel_ack_tag(cw_r, &digest));

                Ok(X402PaymentReceipt {
                    version: X402_PROTOCOL_VERSION.to_string(),
                    scheme: X402Scheme::VernamStreamV1,
                    quote_id,
                    paid_units: delta_paid,
                    remaining_channel_balance,
                    remaining_agent_cap: remaining_cap,
                    settled_unix: now,
                    receipt_digest: digest,
                    server_auth_tag,
                    client_auth_tag,
                    channel_ack_tag,
                })
            }
            X402PaymentHeader::DirectOts(p) => {
                if p.signed_tx.tx.chain_id != chain_id {
                    return Err(X402Error::NetworkMismatch {
                        expected: chain_id.to_string(),
                        got: p.signed_tx.tx.chain_id.to_string(),
                    });
                }
                if p.signed_tx.tx.domain != TxDomain::Express {
                    return Err(X402Error::InvalidWireFormat(
                        "DirectOtsPayment requires TxDomain::Express".into(),
                    ));
                }
                if !ct_eq_32(p.signed_tx.tx.recipient.as_bytes(), &server_recipient) {
                    return Err(X402Error::UnauthorizedRecipient(
                        *p.signed_tx.tx.recipient.as_bytes(),
                    ));
                }
                let paid = p.signed_tx.tx.amount;
                if paid < required_price {
                    return Err(X402Error::Underpayment {
                        required: required_price,
                        paid,
                    });
                }
                let expected_payload_hash = compute_ots_quote_payload_hash(
                    &quote_id,
                    &required_asset_id,
                    expected_resource_path,
                    chain_id,
                );
                if !ct_eq_32(&p.signed_tx.tx.payload_hash, &expected_payload_hash) {
                    return Err(X402Error::InvalidQuoteBindingTag);
                }

                // C-01: Fail closed unless an authoritative L1/VernamAsset settlement backend is wired.
                let backend = self
                    .ots_settlement_backend
                    .as_ref()
                    .map(Arc::clone)
                    .ok_or(X402Error::SettlementBackendUnconfigured)?;

                // H-01 & H-02: Validate capability certificates READ-ONLY BEFORE signature
                // verification, L1 settlement, or mutating `self.certs`!
                let sender_addr = *p.signed_tx.tx.sender.as_bytes();
                let registered_cids_for_sender: Vec<[u8; 32]> = self
                    .agent_certs
                    .get(&sender_addr)
                    .map(|set| set.iter().copied().collect())
                    .unwrap_or_default();

                // Validate any inline cert strictly read-only without inserting into `self.certs`.
                let mut verified_inline_cert: Option<AgentCapabilityCert> = None;
                let mut explicit_cert_id = p.cert_id;
                if let Some(inline_cert) = p.capability_cert {
                    inline_cert
                        .verify_structure_and_signature(chain_id)
                        .map_err(|e| X402Error::CapabilityVerificationFailed(e.to_string()))?;
                    if !ct_eq_32(inline_cert.agent_pubkey.address().as_bytes(), &sender_addr) {
                        return Err(X402Error::CapabilityVerificationFailed(
                            "inline cert agent_pubkey does not match SignedTx sender".into(),
                        ));
                    }
                    if let Some(cid) = explicit_cert_id
                        && !ct_eq_32(&cid, &inline_cert.cert_id)
                    {
                        return Err(X402Error::CapabilityVerificationFailed(
                            "cert_id does not match inline capability_cert".into(),
                        ));
                    }
                    explicit_cert_id = Some(inline_cert.cert_id);
                    if !self.certs.contains_key(&inline_cert.cert_id) {
                        verified_inline_cert = Some(inline_cert);
                    }
                }

                // Build read-only spend updates for EVERY server-registered cert bound to
                // `sender_addr` (even if the caller omitted `cert_id` and `capability_cert`, H-01!)
                // plus any explicit / inline cert.
                let mut cap_updates: Vec<([u8; 32], u64, u64, u64)> = Vec::new();
                if !registered_cids_for_sender.is_empty() {
                    if let Some(cid) = explicit_cert_id
                        && !registered_cids_for_sender.contains(&cid)
                    {
                        return Err(X402Error::CapabilityVerificationFailed(
                            "sender has registered capability cert; unrecognized cert_id rejected"
                                .into(),
                        ));
                    }
                    for &cid in &registered_cids_for_sender {
                        let tracked = self.certs.get(&cid).ok_or_else(|| {
                            X402Error::CapabilityVerificationFailed(
                                "registered cert index inconsistent".into(),
                            )
                        })?;
                        let (nt, ne, rem) = check_cert_spend_limits(
                            tracked,
                            current_epoch,
                            CAP_DOMAIN_EXPRESS,
                            &server_recipient,
                            paid,
                        )?;
                        cap_updates.push((cid, nt, ne, rem));
                    }
                } else if let Some(cid) = explicit_cert_id {
                    if let Some(tracked) = self.certs.get(&cid) {
                        if !ct_eq_32(tracked.cert.agent_pubkey.address().as_bytes(), &sender_addr) {
                            return Err(X402Error::CapabilityVerificationFailed(
                                "SignedTx sender does not match registered cert agent_pubkey"
                                    .into(),
                            ));
                        }
                        let (nt, ne, rem) = check_cert_spend_limits(
                            tracked,
                            current_epoch,
                            CAP_DOMAIN_EXPRESS,
                            &server_recipient,
                            paid,
                        )?;
                        cap_updates.push((cid, nt, ne, rem));
                    } else if let Some(ref inline_cert) = verified_inline_cert {
                        let temp_tracked = TrackedCertSpend {
                            cert: inline_cert.clone(),
                            total_spent: 0,
                            epoch_spent: BTreeMap::new(),
                        };
                        let (nt, ne, rem) = check_cert_spend_limits(
                            &temp_tracked,
                            current_epoch,
                            CAP_DOMAIN_EXPRESS,
                            &server_recipient,
                            paid,
                        )?;
                        cap_updates.push((cid, nt, ne, rem));
                    } else {
                        return Err(X402Error::CapabilityVerificationFailed(
                            "unknown cert_id in DirectOtsPayment".into(),
                        ));
                    }
                } else if self.known_delegated_agents.contains(&sender_addr) {
                    // M-06: A delegated agent hot key whose expired inline cert was evicted from
                    // the bounded cert cache can NEVER revert to unrestricted DirectOtsPayment!
                    return Err(X402Error::CapabilityVerificationFailed(
                        "delegated agent hot key previously bound to an AgentCapabilityCert requires a valid active cert".into(),
                    ));
                }

                // Step 1 (read-only): Enforce L1 expiry safety margin (M-05), cert cache capacity
                // (H-09), real post-quantum WOTS+ Merkle signature, and leaf unspent check.
                let min_valid_until = current_height.saturating_add(MIN_OTS_EXPIRY_SAFETY_MARGIN);
                if p.signed_tx.tx.expiry_height != 0 && p.signed_tx.tx.expiry_height < min_valid_until {
                    return Err(X402Error::OtsFailure(format!(
                        "SignedTx expiry_height {} is below required L1 height+margin {min_valid_until}",
                        p.signed_tx.tx.expiry_height
                    )));
                }
                if let Some(ref inline_cert) = verified_inline_cert {
                    self.check_cert_cache_capacity(&inline_cert.cert_id, current_epoch)?;
                }
                p.signed_tx
                    .verify_full(chain_id, current_height, None, None)?;
                let tx_hash = p.signed_tx.tx.tx_hash();
                let leaf_idx_opt = match &p.signed_tx.auth {
                    TxAuthProof::OtsHash { sig, .. } => Some(sig.leaf_index),
                    TxAuthProof::HybridDual { ots_sig, .. } => Some(ots_sig.leaf_index),
                    TxAuthProof::ItUss { .. } => None,
                };
                if let Some(leaf_idx) = leaf_idx_opt {
                    self.spent_leaves
                        .check_unspent(p.signed_tx.tx.sender, leaf_idx, tx_hash)?;
                }

                // Step 2 (authoritative L1/asset settlement, C-01): Verify on-chain sender balance,
                // debit/credit exact `required_asset_id`, enforce nonce, and retain `SignedTx`!
                let settled_record = backend.settle_direct_ots(
                    quote_id,
                    required_asset_id,
                    required_price,
                    &p.signed_tx,
                    now,
                )?;

                // Step 3 (commit local state ONLY after cryptographic verification AND L1 settlement):
                if let Some(leaf_idx) = leaf_idx_opt {
                    self.spent_leaves
                        .mark_spent(p.signed_tx.tx.sender, leaf_idx, tx_hash)?;
                }
                if let Some(inline_cert) = verified_inline_cert {
                    // H-09: Fail closed if cert cache cannot retain spend tracking!
                    self.insert_cert_bounded(inline_cert, false, current_epoch)?;
                }
                self.active_quotes.remove(&quote_id);
                self.record_seen_quote(quote_id);
                if self.retained_ots_txs.len() >= MAX_RETAINED_SETTLED_TXS {
                    self.retained_ots_txs.pop_front();
                }
                self.retained_ots_txs.push_back(settled_record);

                let mut remaining_cap = 0u64;
                let mut first_cap = true;
                for (cid, nt, ne, rem) in cap_updates {
                    if let Some(tracked) = self.certs.get_mut(&cid) {
                        tracked.total_spent = nt;
                        tracked.epoch_spent.insert(current_epoch, ne);
                    }
                    if first_cap {
                        remaining_cap = rem;
                        first_cap = false;
                    } else {
                        remaining_cap = remaining_cap.min(rem);
                    }
                }
                self.total_settled_payments = self.total_settled_payments.saturating_add(1);
                self.total_settled_units = self.total_settled_units.saturating_add(paid);

                let digest = X402PaymentReceipt::compute_digest(
                    X402Scheme::VernamOtsV1,
                    &quote_id,
                    paid,
                    0,
                    remaining_cap,
                    now,
                );
                let server_auth_tag =
                    X402PaymentReceipt::compute_server_auth_tag(&self.receipt_signing_key, &digest);
                let mut client_key = X402PaymentReceipt::derive_client_receipt_key(
                    &self.receipt_signing_key,
                    &sender_addr,
                );
                let client_auth_tag =
                    Some(X402PaymentReceipt::compute_client_auth_tag(&client_key, &digest));
                zeroize_bytes(&mut client_key);
                let ots_ack_tag = Some(X402PaymentReceipt::compute_ots_ack_tag(&tx_hash, &digest));

                Ok(X402PaymentReceipt {
                    version: X402_PROTOCOL_VERSION.to_string(),
                    scheme: X402Scheme::VernamOtsV1,
                    quote_id,
                    paid_units: paid,
                    remaining_channel_balance: 0,
                    remaining_agent_cap: remaining_cap,
                    settled_unix: now,
                    receipt_digest: digest,
                    server_auth_tag,
                    client_auth_tag,
                    channel_ack_tag: ots_ack_tag,
                })
            }
        }
    }

    fn catalog_json(&self) -> String {
        let recipient = self.config.recipient_addr.to_bech32m(self.config.network);
        let mut tools_json = String::from("[");
        for (idx, ep) in self.tools.values().enumerate() {
            if idx > 0 {
                tools_json.push(',');
            }
            tools_json.push_str(&format!(
                "{{\"name\":\"{}\",\"description\":\"{}\",\"price_units\":{},\"asset_id_hex\":\"{}\",\"free\":{}}}",
                json_escape(&ep.name),
                json_escape(&ep.description),
                ep.price_units,
                encode_hex(&ep.asset_id),
                ep.price_units == 0
            ));
        }
        tools_json.push(']');

        let mut res_json = String::from("[");
        for (idx, ep) in self.resources.values().enumerate() {
            if idx > 0 {
                res_json.push(',');
            }
            res_json.push_str(&format!(
                "{{\"name\":\"{}\",\"description\":\"{}\",\"path\":\"/x402/resource/{}\",\"price_units\":{},\"asset_id_hex\":\"{}\",\"free\":{}}}",
                json_escape(&ep.name),
                json_escape(&ep.description),
                json_escape(&ep.name),
                ep.price_units,
                encode_hex(&ep.asset_id),
                ep.price_units == 0
            ));
        }
        res_json.push(']');

        format!(
            "{{\"protocol\":\"{}\",\"network\":\"{}\",\"recipient_bech32m\":\"{}\",\"accepted_schemes\":[\"{}\",\"{}\"],\"mcp_endpoint\":\"/mcp\",\"a2a_agent_card\":{{\"name\":\"{}\",\"version\":\"{}\",\"protocol\":\"a2a+mcp+x402-v2\",\"capabilities\":{{\"streaming_micropayments\":true,\"post_quantum_wots\":true,\"agent_capability_caps\":true}}}},\"tools\":{},\"resources\":{}}}",
            X402_PROTOCOL_VERSION,
            x402_network_id(self.config.network),
            json_escape(&recipient),
            X402_SCHEME_STREAM_V1,
            X402_SCHEME_OTS_V1,
            json_escape(&self.config.server_name),
            json_escape(&self.config.server_version),
            tools_json,
            res_json
        )
    }

    fn mcp_tools_list_json(&self) -> String {
        let recipient = self.config.recipient_addr.to_bech32m(self.config.network);
        let net = x402_network_id(self.config.network);
        let mut arr = String::from("[");
        for (idx, ep) in self.tools.values().enumerate() {
            if idx > 0 {
                arr.push(',');
            }
            arr.push_str(&format!(
                "{{\"name\":\"{}\",\"description\":\"{}\",\"inputSchema\":{{\"type\":\"object\"}},\"x402\":{{\"version\":\"{}\",\"price_units\":{},\"asset_id_hex\":\"{}\",\"network\":\"{}\",\"recipient_bech32m\":\"{}\"}}}}",
                json_escape(&ep.name),
                json_escape(&ep.description),
                X402_PROTOCOL_VERSION,
                ep.price_units,
                encode_hex(&ep.asset_id),
                net,
                json_escape(&recipient)
            ));
        }
        arr.push(']');
        format!("{{\"tools\":{arr}}}")
    }
}

fn check_cert_spend_limits(
    tracked: &TrackedCertSpend,
    current_epoch: u64,
    domain_bit: u8,
    recipient: &[u8; 32],
    amount: u64,
) -> Result<(u64, u64, u64), X402Error> {
    let cert = &tracked.cert;
    let hdr = cert.header;
    if current_epoch < hdr.epoch_start || current_epoch > hdr.epoch_end {
        return Err(X402Error::EpochOutOfRange {
            current: current_epoch,
            start: hdr.epoch_start,
            end: hdr.epoch_end,
        });
    }
    if (hdr.allowed_lane & domain_bit) == 0 {
        return Err(X402Error::UnauthorizedDomain {
            required: domain_bit,
            allowed: hdr.allowed_lane,
        });
    }
    if !cert.allowed_recipients.is_empty() && cert.allowed_recipients.binary_search(recipient).is_err()
    {
        return Err(X402Error::UnauthorizedRecipient(*recipient));
    }
    if amount == 0 {
        return Err(X402Error::ZeroPriceRejected);
    }
    if amount > cert.max_per_tx {
        return Err(X402Error::PerTxCapExceeded {
            price: amount,
            max_per_tx: cert.max_per_tx,
        });
    }
    let cur_ep = tracked.epoch_spent.get(&current_epoch).copied().unwrap_or(0);
    let next_ep = cur_ep
        .checked_add(amount)
        .ok_or(X402Error::PerEpochCapExceeded {
            attempted: u64::MAX,
            max_per_epoch: cert.max_per_epoch,
        })?;
    if next_ep > cert.max_per_epoch {
        return Err(X402Error::PerEpochCapExceeded {
            attempted: next_ep,
            max_per_epoch: cert.max_per_epoch,
        });
    }
    let next_total = tracked
        .total_spent
        .checked_add(amount)
        .ok_or(X402Error::TotalBudgetExceeded {
            attempted: u64::MAX,
            max_total_budget: hdr.max_spend_cap,
        })?;
    if next_total > hdr.max_spend_cap {
        return Err(X402Error::TotalBudgetExceeded {
            attempted: next_total,
            max_total_budget: hdr.max_spend_cap,
        });
    }
    let remaining_cap = hdr.max_spend_cap.saturating_sub(next_total);
    Ok((next_total, next_ep, remaining_cap))
}

/// Live HTTP `x402` V2 + MCP JSON-RPC 2.0 paid-tool gateway server.
#[derive(Clone)]
pub struct X402McpServer {
    state: Arc<Mutex<X402ServerState>>,
}

/// Running TCP listener handle with clean atomic shutdown.
pub struct X402ServerHandle {
    local_addr: SocketAddr,
    shutdown: Arc<AtomicBool>,
    accept_thread: Option<JoinHandle<()>>,
}

impl X402ServerHandle {
    #[inline]
    pub const fn local_addr(&self) -> SocketAddr {
        self.local_addr
    }

    /// Gracefully stop the accept loop and join the listener thread.
    pub fn shutdown(mut self) {
        self.stop_inner();
    }

    fn stop_inner(&mut self) {
        self.shutdown.store(true, Ordering::Release);
        if let Some(handle) = self.accept_thread.take() {
            let _ = handle.join();
        }
    }
}

impl Drop for X402ServerHandle {
    fn drop(&mut self) {
        self.stop_inner();
    }
}

impl X402McpServer {
    /// Construct a new [`X402McpServer`] with a fresh OS-random receipt signing key.
    ///
    /// Note (`C-01`): `DirectOtsPayment` fails closed with `SettlementBackendUnconfigured` until
    /// an authoritative [`DirectOtsSettlementBackend`] (such as [`InMemoryL1SettlementLedger`]) is
    /// attached via [`Self::set_ots_settlement_backend`].
    pub fn new(config: X402ServerConfig) -> Self {
        let mut receipt_signing_key = [0u8; 32];
        fill_os_random(&mut receipt_signing_key);
        Self {
            state: Arc::new(Mutex::new(X402ServerState {
                config,
                receipt_signing_key,
                clock_override_unix: None,
                tools: BTreeMap::new(),
                resources: BTreeMap::new(),
                active_quotes: BTreeMap::new(),
                active_quotes_fifo: VecDeque::new(),
                quote_rate_by_ip: BTreeMap::new(),
                seen_quotes: BTreeSet::new(),
                seen_quotes_fifo: VecDeque::new(),
                in_flight_quotes: BTreeSet::new(),
                in_flight_leaves: BTreeSet::new(),
                stream_channels: BTreeMap::new(),
                certs: BTreeMap::new(),
                agent_certs: BTreeMap::new(),
                known_delegated_agents: BTreeSet::new(),
                certs_fifo: VecDeque::new(),
                pinned_certs: BTreeSet::new(),
                ots_settlement_backend: None,
                retained_ots_txs: VecDeque::new(),
                spent_leaves: SpentLeafRegistry::default(),
                total_settled_payments: 0,
                total_settled_units: 0,
            })),
        }
    }

    /// Attach an authoritative L1 / `VernamAsset` settlement backend for `DirectOtsPayment` (`C-01`).
    pub fn set_ots_settlement_backend(&self, backend: Arc<dyn DirectOtsSettlementBackend>) {
        lock_recover(&self.state).ots_settlement_backend = Some(backend);
    }

    /// Return all retained settled `DirectOtsPayment` audit records (`C-01`).
    pub fn settled_ots_txs(&self) -> Vec<SettledOtsRecord> {
        lock_recover(&self.state)
            .retained_ots_txs
            .iter()
            .cloned()
            .collect()
    }

    /// Return the current number of cached [`AgentCapabilityCert`] entries (`H-02`).
    pub fn registered_cert_count(&self) -> usize {
        lock_recover(&self.state).certs.len()
    }

    /// Return the current number of active unpaid quotes (`M-01`).
    pub fn active_quote_count(&self) -> usize {
        lock_recover(&self.state).active_quotes.len()
    }

    /// Register a free or paid MCP tool (`price_units == 0` executes immediately; `price_units > 0`
    /// triggers HTTP `402 Payment Required` in native VRNM).
    pub fn register_tool(
        &self,
        name: impl Into<String>,
        description: impl Into<String>,
        price_units: u64,
        handler: ToolHandler,
    ) -> Result<(), X402Error> {
        self.register_tool_with_asset(
            name,
            description,
            price_units,
            X402_NATIVE_VRNM_ASSET_ID,
            handler,
        )
    }

    /// Register a free or paid MCP tool priced in any 32-byte `VernamAsset` ID.
    pub fn register_tool_with_asset(
        &self,
        name: impl Into<String>,
        description: impl Into<String>,
        price_units: u64,
        asset_id: [u8; 32],
        handler: ToolHandler,
    ) -> Result<(), X402Error> {
        let name_str = name.into();
        validate_identifier(&name_str)?;
        let mut guard = lock_recover(&self.state);
        guard.tools.insert(
            name_str.clone(),
            RegisteredEndpoint {
                name: name_str,
                description: description.into(),
                price_units,
                asset_id,
                handler,
            },
        );
        Ok(())
    }

    /// Register a generic paid or free HTTP resource exposed at `POST /x402/resource/<name>`.
    pub fn register_resource(
        &self,
        name: impl Into<String>,
        description: impl Into<String>,
        price_units: u64,
        handler: ToolHandler,
    ) -> Result<(), X402Error> {
        self.register_resource_with_asset(
            name,
            description,
            price_units,
            X402_NATIVE_VRNM_ASSET_ID,
            handler,
        )
    }

    /// Register a generic HTTP resource priced in any 32-byte `VernamAsset` ID.
    pub fn register_resource_with_asset(
        &self,
        name: impl Into<String>,
        description: impl Into<String>,
        price_units: u64,
        asset_id: [u8; 32],
        handler: ToolHandler,
    ) -> Result<(), X402Error> {
        let name_str = name.into();
        validate_identifier(&name_str)?;
        let mut guard = lock_recover(&self.state);
        guard.resources.insert(
            name_str.clone(),
            RegisteredEndpoint {
                name: name_str,
                description: description.into(),
                price_units,
                asset_id,
                handler,
            },
        );
        Ok(())
    }

    /// Register an offline cold-signed [`AgentCapabilityCert`] on the server, verifying its root
    /// WOTS+ signature immediately.
    pub fn register_capability_cert(&self, cert: AgentCapabilityCert) -> Result<(), X402Error> {
        let mut guard = lock_recover(&self.state);
        let chain_id = guard.config.network.chain_id();
        let current_epoch = guard.config.current_epoch;
        cert.verify_structure_and_signature(chain_id)
            .map_err(|e| X402Error::CapabilityVerificationFailed(e.to_string()))?;
        guard.insert_cert_bounded(cert, true, current_epoch)
    }

    /// Register a native-VRNM [`ItStreamChannel`] paired with its verified [`AgentCapabilityCert`].
    pub fn register_stream_channel(
        &self,
        channel: Arc<Mutex<ItStreamChannel>>,
        cert: AgentCapabilityCert,
    ) -> Result<(), X402Error> {
        self.register_stream_channel_for_asset(channel, cert, X402_NATIVE_VRNM_ASSET_ID)
    }

    /// Register an [`ItStreamChannel`] immutably bound to `asset_id` paired with its verified
    /// [`AgentCapabilityCert`] (`H-06`).
    pub fn register_stream_channel_for_asset(
        &self,
        channel: Arc<Mutex<ItStreamChannel>>,
        cert: AgentCapabilityCert,
        asset_id: [u8; 32],
    ) -> Result<(), X402Error> {
        let mut guard = lock_recover(&self.state);
        let chain_id = guard.config.network.chain_id();
        let current_epoch = guard.config.current_epoch;
        let server_recipient = *guard.config.recipient_addr.as_bytes();
        cert.verify_structure_and_signature(chain_id)
            .map_err(|e| X402Error::CapabilityVerificationFailed(e.to_string()))?;

        let (channel_id, cw_r, deposit, payer_addr, payee_addr) = {
            let ch = lock_recover(&channel);
            (
                ch.channel_id,
                ch.cw_r(),
                ch.deposit,
                ch.payer_addr,
                ch.payee_addr,
            )
        };
        if !ct_eq_32(&payer_addr, &cert.header.session_key_root) {
            return Err(X402Error::CapabilityVerificationFailed(
                "channel payer_addr != cert.header.session_key_root".into(),
            ));
        }
        if !ct_eq_32(&payee_addr, &server_recipient) {
            return Err(X402Error::UnauthorizedRecipient(payee_addr));
        }
        if !cert.allowed_recipients.is_empty()
            && cert.allowed_recipients.binary_search(&payee_addr).is_err()
        {
            return Err(X402Error::UnauthorizedRecipient(payee_addr));
        }
        let cert_id = cert.cert_id;
        guard.insert_cert_bounded(cert, true, current_epoch)?;
        guard.stream_channels.insert(
            channel_id,
            RegisteredStreamChannel {
                backend: ServerChannelBackend::Shared(channel),
                asset_id,
                cert_id,
                cw_r,
                deposit,
                payee_addr,
            },
        );
        Ok(())
    }

    /// Register a zero-shared-memory [`DetachedPayeeChannel`] paired with its [`AgentCapabilityCert`].
    pub fn register_detached_stream_channel(
        &self,
        channel: DetachedPayeeChannel,
        cert: AgentCapabilityCert,
    ) -> Result<(), X402Error> {
        let mut guard = lock_recover(&self.state);
        let chain_id = guard.config.network.chain_id();
        let current_epoch = guard.config.current_epoch;
        let server_recipient = *guard.config.recipient_addr.as_bytes();
        cert.verify_structure_and_signature(chain_id)
            .map_err(|e| X402Error::CapabilityVerificationFailed(e.to_string()))?;
        if !ct_eq_32(&channel.payer_addr, &cert.header.session_key_root) {
            return Err(X402Error::CapabilityVerificationFailed(
                "detached channel payer_addr != cert.header.session_key_root".into(),
            ));
        }
        if !ct_eq_32(&channel.payee_addr, &server_recipient) {
            return Err(X402Error::UnauthorizedRecipient(channel.payee_addr));
        }
        if !cert.allowed_recipients.is_empty()
            && cert
                .allowed_recipients
                .binary_search(&channel.payee_addr)
                .is_err()
        {
            return Err(X402Error::UnauthorizedRecipient(channel.payee_addr));
        }
        let cert_id = cert.cert_id;
        let channel_id = channel.channel_id;
        let asset_id = channel.asset_id;
        let cw_r = channel.cw_r();
        let deposit = channel.deposit;
        let payee_addr = channel.payee_addr;
        guard.insert_cert_bounded(cert, true, current_epoch)?;
        guard.stream_channels.insert(
            channel_id,
            RegisteredStreamChannel {
                backend: ServerChannelBackend::Detached(channel),
                asset_id,
                cert_id,
                cw_r,
                deposit,
                payee_addr,
            },
        );
        Ok(())
    }

    /// Export an isolated per-client receipt verification key derived from
    /// `SHA3-256("VRNM-X402-CLIENT-RCPT-V1" || global_receipt_key || client_addr)` (`MED-03`).
    ///
    /// NEVER exports the server's raw global `receipt_signing_key`, so a client holding its
    /// derived key can NEVER forge receipts for another client nor forge `server_auth_tag`
    /// accepted by [`Self::verify_receipt`].
    pub fn receipt_auth_key_for_client(&self, client_addr: &[u8; 32]) -> [u8; 32] {
        let guard = lock_recover(&self.state);
        X402PaymentReceipt::derive_client_receipt_key(&guard.receipt_signing_key, client_addr)
    }

    /// Verify a receipt previously signed by this server instance in constant time against the
    /// strictly server-private global `receipt_signing_key`.
    pub fn verify_receipt(&self, receipt: &X402PaymentReceipt) -> bool {
        if !receipt.verify_digest_and_ack(None) {
            return false;
        }
        let guard = lock_recover(&self.state);
        let expected_tag = X402PaymentReceipt::compute_server_auth_tag(
            &guard.receipt_signing_key,
            &receipt.receipt_digest,
        );
        ct_eq_32(&expected_tag, &receipt.server_auth_tag)
    }

    /// Verify both the server-private global `server_auth_tag` AND the isolated per-client
    /// `client_auth_tag` bound to `client_addr` (`MED-03`).
    pub fn verify_receipt_for_client(
        &self,
        receipt: &X402PaymentReceipt,
        client_addr: &[u8; 32],
    ) -> bool {
        if !self.verify_receipt(receipt) {
            return false;
        }
        let Some(client_tag) = receipt.client_auth_tag else {
            return false;
        };
        let guard = lock_recover(&self.state);
        let mut client_key = X402PaymentReceipt::derive_client_receipt_key(
            &guard.receipt_signing_key,
            client_addr,
        );
        let expected_client_tag =
            X402PaymentReceipt::compute_client_auth_tag(&client_key, &receipt.receipt_digest);
        zeroize_bytes(&mut client_key);
        ct_eq_32(&expected_client_tag, &client_tag)
    }

    /// Override server wall-clock Unix time (for deterministic quote expiry testing).
    pub fn set_clock_override_unix(&self, unix_ts: Option<u64>) {
        lock_recover(&self.state).clock_override_unix = unix_ts;
    }

    /// Update the server's active consensus epoch.
    pub fn set_current_epoch(&self, epoch: u64) {
        lock_recover(&self.state).config.current_epoch = epoch;
    }

    /// Update the server's observed L1 block height so expired `DirectOtsPayment` transactions are
    /// rejected before delivery (`M-05`).
    pub fn set_current_height(&self, height: u64) {
        lock_recover(&self.state).config.current_height = height;
    }

    /// Query the server's currently tracked L1 block height (`M-05`).
    pub fn current_height(&self) -> u64 {
        lock_recover(&self.state).config.current_height
    }

    /// Return `(total_settled_payments, total_settled_units)`.
    pub fn settlement_stats(&self) -> (u64, u64) {
        let guard = lock_recover(&self.state);
        (guard.total_settled_payments, guard.total_settled_units)
    }

    /// Bind a live `std::net::TcpListener` on `bind_addr` (e.g. `"127.0.0.1:0"`) and spawn the
    /// hardened HTTP/1.1 accept loop with global + per-IP concurrency caps and non-blocking `503`
    /// backpressure (`M-02`).
    pub fn bind_and_spawn(&self, bind_addr: &str) -> io::Result<X402ServerHandle> {
        let listener = TcpListener::bind(bind_addr)?;
        listener.set_nonblocking(true)?;
        let local_addr = listener.local_addr()?;
        let shutdown = Arc::new(AtomicBool::new(false));
        let shutdown_bg = Arc::clone(&shutdown);
        let state = Arc::clone(&self.state);
        let active_conns = Arc::new(AtomicUsize::new(0));
        let per_ip_conns: Arc<Mutex<BTreeMap<IpAddr, usize>>> =
            Arc::new(Mutex::new(BTreeMap::new()));

        let accept_thread = thread::spawn(move || {
            while !shutdown_bg.load(Ordering::Acquire) {
                match listener.accept() {
                    Ok((mut stream, peer)) => {
                        let peer_ip = peer.ip();
                        let peer_bucket = X402ServerState::ip_rate_bucket(peer_ip);
                        let prev = active_conns.fetch_add(1, Ordering::AcqRel);
                        if prev >= MAX_X402_CONCURRENT_CONNS {
                            active_conns.fetch_sub(1, Ordering::AcqRel);
                            write_http_503_nonblocking(
                                &mut stream,
                                "{\"error\":\"server connection cap reached\"}",
                            );
                            continue;
                        }
                        let ip_allowed = {
                            let mut map = lock_recover(&per_ip_conns);
                            let cnt = map.entry(peer_bucket).or_insert(0);
                            if *cnt >= MAX_X402_CONNS_PER_IP {
                                false
                            } else {
                                *cnt += 1;
                                true
                            }
                        };
                        if !ip_allowed {
                            active_conns.fetch_sub(1, Ordering::AcqRel);
                            write_http_503_nonblocking(
                                &mut stream,
                                "{\"error\":\"per-IP connection cap reached\"}",
                            );
                            continue;
                        }
                        let st = Arc::clone(&state);
                        let conns = Arc::clone(&active_conns);
                        let per_ip = Arc::clone(&per_ip_conns);
                        // L-06: Use fallible thread::Builder::spawn so OS thread exhaustion never
                        // panics the accept loop or leaks connection counters.
                        if thread::Builder::new()
                            .spawn(move || {
                                let _guard = ActiveConnGuard {
                                    global: conns,
                                    per_ip,
                                    peer_ip: peer_bucket,
                                };
                                let _ = stream.set_nonblocking(false);
                                handle_x402_connection(&st, &mut stream, peer_ip);
                            })
                            .is_err()
                        {
                            active_conns.fetch_sub(1, Ordering::AcqRel);
                            let mut map = lock_recover(&per_ip_conns);
                            if let Some(cnt) = map.get_mut(&peer_bucket) {
                                if *cnt <= 1 {
                                    map.remove(&peer_bucket);
                                } else {
                                    *cnt -= 1;
                                }
                            }
                        }
                    }
                    Err(ref e) if e.kind() == io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => {
                        thread::sleep(Duration::from_millis(10));
                    }
                }
            }
        });

        Ok(X402ServerHandle {
            local_addr,
            shutdown,
            accept_thread: Some(accept_thread),
        })
    }
}

struct ActiveConnGuard {
    global: Arc<AtomicUsize>,
    per_ip: Arc<Mutex<BTreeMap<IpAddr, usize>>>,
    peer_ip: IpAddr,
}

impl Drop for ActiveConnGuard {
    fn drop(&mut self) {
        self.global.fetch_sub(1, Ordering::AcqRel);
        let mut map = lock_recover(&self.per_ip);
        if let Some(cnt) = map.get_mut(&self.peer_ip) {
            if *cnt <= 1 {
                map.remove(&self.peer_ip);
            } else {
                *cnt -= 1;
            }
        }
    }
}

/// M-02: Non-blocking `503 Service Unavailable` write so the single accept loop NEVER stalls on
/// a slow or zero-window peer when shedding load.
fn write_http_503_nonblocking(stream: &mut TcpStream, body: &str) {
    let _ = stream.set_nonblocking(true);
    let resp = format!(
        "HTTP/1.1 503 Service Unavailable\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\nX-Content-Type-Options: nosniff\r\n\r\n{body}",
        body.len()
    );
    let _ = stream.write(resp.as_bytes());
}

fn lock_recover<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    match m.lock() {
        Ok(g) => g,
        Err(poisoned) => poisoned.into_inner(),
    }
}

// ============================================================================
// Hardened RFC 9112 HTTP/1.1 Server Parser, Router, and Minimal HTTP Client
// ============================================================================

struct ParsedHttpRequest {
    method: String,
    path: String,
    headers: BTreeMap<String, String>,
    body: String,
}

fn is_http_tchar(b: u8) -> bool {
    b.is_ascii_alphanumeric()
        || matches!(
            b,
            b'!' | b'#'
                | b'$'
                | b'%'
                | b'&'
                | b'\''
                | b'*'
                | b'+'
                | b'-'
                | b'.'
                | b'^'
                | b'_'
                | b'`'
                | b'|'
                | b'~'
        )
}

fn find_header_end(buf: &[u8]) -> Option<usize> {
    buf.windows(4).position(|w| w == b"\r\n\r\n")
}

fn validate_host_header(
    raw_host: &str,
    local_addr: Option<SocketAddr>,
    allowed_hosts: &[String],
) -> bool {
    let h_trim = raw_host.trim();
    if h_trim.is_empty() || h_trim.len() > 255 {
        return false;
    }
    // M-02: Strict RFC 3986 `[ipv6]` / `[ipv6]:port` and `host[:port]` parsing.
    let host_only = if h_trim.starts_with('[') {
        let Some((inside, rest)) = h_trim.split_once(']') else {
            return false;
        };
        let inner = &inside[1..];
        if inner.parse::<Ipv6Addr>().is_err() {
            return false;
        }
        if !rest.is_empty() {
            let Some(port_str) = rest.strip_prefix(':') else {
                return false;
            };
            if port_str.is_empty() || port_str.parse::<u16>().is_err() {
                return false;
            }
        }
        inner
    } else if let Some((h, port_str)) = h_trim.rsplit_once(':') {
        if h.contains(':') {
            return false;
        }
        if port_str.is_empty() || port_str.parse::<u16>().is_err() {
            return false;
        }
        h
    } else {
        h_trim
    };

    let is_loopback = host_only.eq_ignore_ascii_case("localhost")
        || host_only
            .parse::<IpAddr>()
            .is_ok_and(|ip| ip.is_loopback());
    let matches_local = local_addr.is_some_and(|la| {
        host_only
            .parse::<IpAddr>()
            .is_ok_and(|ip| ip == la.ip())
    });
    let matches_allowed = allowed_hosts.iter().any(|allowed| {
        allowed.eq_ignore_ascii_case(h_trim) || allowed.eq_ignore_ascii_case(host_only)
    });
    is_loopback || matches_local || matches_allowed
}

fn read_http_request(
    stream: &mut TcpStream,
    allowed_hosts: &[String],
) -> Result<ParsedHttpRequest, (&'static str, &'static str)> {
    let deadline = Instant::now() + X402_HTTP_READ_DEADLINE;
    let mut raw = Vec::with_capacity(4096);
    let mut scratch = [0u8; 4096];

    let hdr_end = loop {
        if let Some(pos) = find_header_end(&raw) {
            break pos;
        }
        if raw.len() >= MAX_X402_HEADER_BYTES {
            return Err((
                "431 Request Header Fields Too Large",
                "HTTP headers exceed 32 KiB cap",
            ));
        }
        let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
            return Err(("408 Request Timeout", "header read deadline exceeded"));
        };
        if rem.is_zero() {
            return Err(("408 Request Timeout", "header read deadline exceeded"));
        }
        let _ = stream.set_read_timeout(Some(rem));
        let max_read = (MAX_X402_HEADER_BYTES - raw.len()).min(scratch.len());
        match stream.read(&mut scratch[..max_read]) {
            Ok(0) => return Err(("400 Bad Request", "connection closed before headers complete")),
            Ok(n) => raw.extend_from_slice(&scratch[..n]),
            Err(ref e)
                if e.kind() == io::ErrorKind::WouldBlock || e.kind() == io::ErrorKind::TimedOut =>
            {
                return Err(("408 Request Timeout", "header read timeout"));
            }
            Err(_) => return Err(("400 Bad Request", "socket read error")),
        }
    };

    let hdr_str = std::str::from_utf8(&raw[..hdr_end])
        .map_err(|_| ("400 Bad Request", "non-UTF-8 HTTP headers"))?;
    let mut lines = hdr_str.split("\r\n");
    let req_line = lines
        .next()
        .ok_or(("400 Bad Request", "missing HTTP request line"))?;
    let mut parts = req_line.split(' ');
    let method = parts
        .next()
        .ok_or(("400 Bad Request", "missing HTTP method"))?;
    let target = parts
        .next()
        .ok_or(("400 Bad Request", "missing HTTP target"))?;
    let version = parts
        .next()
        .ok_or(("400 Bad Request", "missing HTTP version"))?;
    if parts.next().is_some() {
        return Err(("400 Bad Request", "extra tokens in HTTP request line"));
    }
    if !matches!(version, "HTTP/1.1" | "HTTP/1.0") {
        return Err(("505 HTTP Version Not Supported", "unsupported HTTP version"));
    }
    if method.is_empty() || !method.bytes().all(is_http_tchar) {
        return Err(("400 Bad Request", "invalid HTTP method"));
    }
    if !target.starts_with('/') || target.len() > 512 || target.contains("..") {
        return Err(("400 Bad Request", "invalid HTTP request target"));
    }
    if target.bytes().any(|b| b <= 0x20 || b == 0x7F) {
        return Err(("400 Bad Request", "invalid character in HTTP target"));
    }
    let path = target.split_once('?').map(|(p, _)| p).unwrap_or(target);

    let mut headers: BTreeMap<String, String> = BTreeMap::new();
    let mut content_length: Option<usize> = None;
    let mut header_count = 0usize;
    for line in lines {
        if line.is_empty() {
            return Err(("400 Bad Request", "unexpected empty header line"));
        }
        header_count += 1;
        if header_count > MAX_X402_HEADER_COUNT {
            return Err((
                "431 Request Header Fields Too Large",
                "too many HTTP headers",
            ));
        }
        let Some((k, v)) = line.split_once(':') else {
            return Err(("400 Bad Request", "malformed HTTP header line"));
        };
        if k.is_empty() || !k.bytes().all(is_http_tchar) {
            return Err(("400 Bad Request", "invalid HTTP header name (RFC 9112)"));
        }
        if v.bytes().any(|b| (b < 0x20 && b != b'\t') || b == 0x7F) {
            return Err(("400 Bad Request", "control byte in HTTP header value"));
        }
        let key_lower = k.to_ascii_lowercase();
        if key_lower == "transfer-encoding" {
            return Err((
                "400 Bad Request",
                "Transfer-Encoding not supported (request smuggling prevention)",
            ));
        }
        let val_trim = v.trim();
        if key_lower == "content-length" {
            if content_length.is_some() {
                return Err(("400 Bad Request", "duplicate Content-Length header"));
            }
            if val_trim.is_empty() || !val_trim.bytes().all(|b| b.is_ascii_digit()) {
                return Err(("400 Bad Request", "invalid Content-Length (digits only)"));
            }
            let parsed = val_trim
                .parse::<usize>()
                .map_err(|_| ("400 Bad Request", "Content-Length overflow"))?;
            if parsed > MAX_X402_BODY_BYTES {
                return Err((
                    "413 Payload Too Large",
                    "request body exceeds 256 KiB cap",
                ));
            }
            content_length = Some(parsed);
        }
        if matches!(
            key_lower.as_str(),
            "host" | "content-type" | "x-payment" | "x-payment-scheme"
        ) && headers.contains_key(&key_lower)
        {
            return Err(("400 Bad Request", "duplicate security-critical HTTP header"));
        }
        headers.insert(key_lower, val_trim.to_string());
    }

    // M-02: Require and validate `Host` on ALL requests (including HTTP/1.0) to close the
    // missing-Host DNS-rebinding bypass.
    let Some(raw_host) = headers.get("host").filter(|h| !h.is_empty()) else {
        return Err(("400 Bad Request", "request missing Host header"));
    };
    if !validate_host_header(raw_host, stream.local_addr().ok(), allowed_hosts) {
        return Err(("403 Forbidden", "disallowed Host header (DNS-rebinding guard)"));
    }

    let cl = content_length.unwrap_or(0);
    let body_start = hdr_end + 4;
    let mut body_bytes = Vec::with_capacity(cl.min(8192));
    if raw.len() > body_start {
        let already = &raw[body_start..];
        let take = already.len().min(cl);
        body_bytes.extend_from_slice(&already[..take]);
    }
    while body_bytes.len() < cl {
        let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
            return Err(("408 Request Timeout", "body read deadline exceeded"));
        };
        if rem.is_zero() {
            return Err(("408 Request Timeout", "body read deadline exceeded"));
        }
        let _ = stream.set_read_timeout(Some(rem));
        let need = (cl - body_bytes.len()).min(scratch.len());
        match stream.read(&mut scratch[..need]) {
            Ok(0) => return Err(("400 Bad Request", "truncated HTTP request body")),
            Ok(n) => body_bytes.extend_from_slice(&scratch[..n]),
            Err(ref e)
                if e.kind() == io::ErrorKind::WouldBlock || e.kind() == io::ErrorKind::TimedOut =>
            {
                return Err(("408 Request Timeout", "body read timeout"));
            }
            Err(_) => return Err(("400 Bad Request", "socket read error")),
        }
    }
    let body = String::from_utf8(body_bytes)
        .map_err(|_| ("400 Bad Request", "non-UTF-8 HTTP request body"))?;

    Ok(ParsedHttpRequest {
        method: method.to_string(),
        path: path.to_string(),
        headers,
        body,
    })
}

fn write_http_response(
    stream: &mut TcpStream,
    status_line: &str,
    extra_headers: &[(&str, String)],
    body: &str,
) {
    let _ = stream.set_write_timeout(Some(X402_HTTP_WRITE_TIMEOUT));
    let mut resp = format!(
        "HTTP/1.1 {status_line}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\nX-Content-Type-Options: nosniff\r\n",
        body.len()
    );
    for (k, v) in extra_headers {
        // Strip CR/LF defensively so header injection is structurally impossible.
        let safe_v = v.replace(['\r', '\n'], "");
        resp.push_str(&format!("{k}: {safe_v}\r\n"));
    }
    resp.push_str("\r\n");
    resp.push_str(body);
    let _ = stream.write_all(resp.as_bytes());
    let _ = stream.flush();
}

fn handle_x402_connection(
    state: &Arc<Mutex<X402ServerState>>,
    stream: &mut TcpStream,
    peer_ip: IpAddr,
) {
    let allowed_hosts = {
        let guard = lock_recover(state);
        guard.config.allowed_hosts.clone()
    };
    let req = match read_http_request(stream, &allowed_hosts) {
        Ok(r) => r,
        Err((status, msg)) => {
            write_http_response(
                stream,
                status,
                &[],
                &format!("{{\"error\":\"{}\"}}", json_escape(msg)),
            );
            return;
        }
    };

    match (req.method.as_str(), req.path.as_str()) {
        ("GET", "/x402/catalog") => {
            let body = lock_recover(state).catalog_json();
            write_http_response(stream, "200 OK", &[], &body);
        }
        ("POST", "/mcp") => {
            handle_mcp_request(state, &req, stream, peer_ip);
        }
        ("POST", p) if p.starts_with("/x402/resource/") => {
            let name = p.strip_prefix("/x402/resource/").unwrap_or("");
            handle_resource_request(state, name, &req, stream, peer_ip);
        }
        _ => {
            write_http_response(
                stream,
                "404 Not Found",
                &[],
                "{\"error\":\"unknown x402 gateway route\"}",
            );
        }
    }
}

fn jsonrpc_error_body(id_json: &str, code: i32, message: &str) -> String {
    format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":{id_json},\"error\":{{\"code\":{code},\"message\":\"{}\"}}}}",
        json_escape(message)
    )
}

fn jsonrpc_result_body(id_json: &str, result_json: &str) -> String {
    format!("{{\"jsonrpc\":\"2.0\",\"id\":{id_json},\"result\":{result_json}}}")
}

fn parse_preferred_scheme(headers: &BTreeMap<String, String>) -> Result<Option<X402Scheme>, X402Error> {
    match headers.get("x-payment-scheme") {
        Some(s) => Ok(Some(X402Scheme::parse(s.trim())?)),
        None => Ok(None),
    }
}

fn handle_mcp_request(
    state: &Arc<Mutex<X402ServerState>>,
    req: &ParsedHttpRequest,
    stream: &mut TcpStream,
    peer_ip: IpAddr,
) {
    let val = match JsonParser::parse(&req.body) {
        Ok(v) => v,
        Err(e) => {
            write_http_response(
                stream,
                "400 Bad Request",
                &[],
                &jsonrpc_error_body("null", -32700, &format!("parse error: {e}")),
            );
            return;
        }
    };
    let Some(obj) = val.as_obj() else {
        write_http_response(
            stream,
            "400 Bad Request",
            &[],
            &jsonrpc_error_body("null", -32600, "JSON-RPC request must be an object"),
        );
        return;
    };
    let id_json = obj
        .get("id")
        .map(JsonVal::to_json_string)
        .unwrap_or_else(|| "null".to_string());
    if obj.get("jsonrpc").and_then(JsonVal::as_str) != Some("2.0") {
        write_http_response(
            stream,
            "400 Bad Request",
            &[],
            &jsonrpc_error_body(&id_json, -32600, "jsonrpc must be '2.0'"),
        );
        return;
    }
    let Some(method) = obj.get("method").and_then(JsonVal::as_str) else {
        write_http_response(
            stream,
            "400 Bad Request",
            &[],
            &jsonrpc_error_body(&id_json, -32600, "missing JSON-RPC method"),
        );
        return;
    };

    match method {
        "initialize" => {
            let (name, ver) = {
                let g = lock_recover(state);
                (
                    g.config.server_name.clone(),
                    g.config.server_version.clone(),
                )
            };
            let result = format!(
                "{{\"protocolVersion\":\"2025-03-26\",\"serverInfo\":{{\"name\":\"{}\",\"version\":\"{}\"}},\"capabilities\":{{\"tools\":{{\"listChanged\":false}},\"x402\":{{\"version\":\"{}\",\"schemes\":[\"{}\",\"{}\"]}}}}}}",
                json_escape(&name),
                json_escape(&ver),
                X402_PROTOCOL_VERSION,
                X402_SCHEME_STREAM_V1,
                X402_SCHEME_OTS_V1
            );
            write_http_response(stream, "200 OK", &[], &jsonrpc_result_body(&id_json, &result));
        }
        "tools/list" => {
            let result = lock_recover(state).mcp_tools_list_json();
            write_http_response(stream, "200 OK", &[], &jsonrpc_result_body(&id_json, &result));
        }
        "tools/call" => {
            let Some(params) = obj.get("params").and_then(JsonVal::as_obj) else {
                write_http_response(
                    stream,
                    "400 Bad Request",
                    &[],
                    &jsonrpc_error_body(&id_json, -32602, "tools/call requires params object"),
                );
                return;
            };
            let Some(tool_name) = params.get("name").and_then(JsonVal::as_str) else {
                write_http_response(
                    stream,
                    "400 Bad Request",
                    &[],
                    &jsonrpc_error_body(&id_json, -32602, "tools/call requires params.name"),
                );
                return;
            };
            if validate_identifier(tool_name).is_err() {
                write_http_response(
                    stream,
                    "400 Bad Request",
                    &[],
                    &jsonrpc_error_body(&id_json, -32602, "invalid tool name"),
                );
                return;
            }
            let args_json = params
                .get("arguments")
                .map(JsonVal::to_json_string)
                .unwrap_or_else(|| "{}".to_string());

            let lookup = {
                let g = lock_recover(state);
                g.tools
                    .get(tool_name)
                    .map(|ep| (ep.price_units, ep.asset_id, Arc::clone(&ep.handler)))
            };
            let Some((price_units, asset_id, handler)) = lookup else {
                write_http_response(
                    stream,
                    "404 Not Found",
                    &[],
                    &jsonrpc_error_body(&id_json, -32601, "unknown MCP tool"),
                );
                return;
            };

            let resource_path = format!("/mcp/tools/{tool_name}");
            let mut receipt_opt: Option<X402PaymentReceipt> = None;

            if price_units > 0 {
                match req.headers.get("x-payment") {
                    None => {
                        let pref = match parse_preferred_scheme(&req.headers) {
                            Ok(s) => s,
                            Err(e) => {
                                write_http_response(
                                    stream,
                                    "400 Bad Request",
                                    &[],
                                    &format!("{{\"error\":\"{}\"}}", json_escape(&e.to_string())),
                                );
                                return;
                            }
                        };
                        let challenge = match lock_recover(state).issue_quote(
                            resource_path,
                            price_units,
                            asset_id,
                            pref,
                            Some(peer_ip),
                        ) {
                            Ok(c) => c,
                            Err(X402Error::RateLimitExceeded) => {
                                write_http_response(
                                    stream,
                                    "429 Too Many Requests",
                                    &[],
                                    "{\"error\":\"quote rate limit exceeded\"}",
                                );
                                return;
                            }
                            Err(e) => {
                                write_http_response(
                                    stream,
                                    "503 Service Unavailable",
                                    &[],
                                    &format!("{{\"error\":\"{}\"}}", json_escape(&e.to_string())),
                                );
                                return;
                            }
                        };
                        let chal_json = challenge.to_json();
                        write_http_response(
                            stream,
                            "402 Payment Required",
                            &[(HEADER_X_PAYMENT_REQUIRED, chal_json.clone())],
                            &chal_json,
                        );
                        return;
                    }
                    Some(raw_pay) => {
                        let payment = match X402PaymentHeader::from_header_value(raw_pay) {
                            Ok(p) => p,
                            Err(e) => {
                                write_http_response(
                                    stream,
                                    "402 Payment Required",
                                    &[],
                                    &format!(
                                        "{{\"error\":\"invalid X-PAYMENT header: {}\"}}",
                                        json_escape(&e.to_string())
                                    ),
                                );
                                return;
                            }
                        };
                        let receipt = match verify_and_settle_payment_unlocked(
                            state,
                            &resource_path,
                            price_units,
                            asset_id,
                            payment,
                        ) {
                            Ok(r) => r,
                            Err(e) => {
                                write_http_response(
                                    stream,
                                    "402 Payment Required",
                                    &[],
                                    &format!(
                                        "{{\"error\":\"payment rejected: {}\"}}",
                                        json_escape(&e.to_string())
                                    ),
                                );
                                return;
                            }
                        };
                        receipt_opt = Some(receipt);
                    }
                }
            }

            // Execute pluggable tool handler OUTSIDE the server state lock.
            let (is_err, text) = match handler(&args_json) {
                Ok(out) => (false, out),
                Err(err) => (true, err),
            };
            let mut extra_headers = Vec::new();
            let result_json = if let Some(receipt) = receipt_opt {
                let rec_json = receipt.to_json();
                extra_headers.push((HEADER_X_PAYMENT_RESPONSE, rec_json.clone()));
                format!(
                    "{{\"content\":[{{\"type\":\"text\",\"text\":\"{}\"}}],\"isError\":{is_err},\"_meta\":{{\"x402_receipt\":{rec_json}}}}}",
                    json_escape(&text)
                )
            } else {
                format!(
                    "{{\"content\":[{{\"type\":\"text\",\"text\":\"{}\"}}],\"isError\":{is_err}}}",
                    json_escape(&text)
                )
            };
            write_http_response(
                stream,
                "200 OK",
                &extra_headers,
                &jsonrpc_result_body(&id_json, &result_json),
            );
        }
        _ => {
            write_http_response(
                stream,
                "400 Bad Request",
                &[],
                &jsonrpc_error_body(&id_json, -32601, "unsupported MCP method"),
            );
        }
    }
}

/// Execute stateless WOTS+ verification, detached stream hashchain verification, and external
/// `DirectOtsSettlementBackend` I/O strictly OUTSIDE the global `X402ServerState` mutex (`M-06`),
/// acquiring the lock only for short atomic snapshot and commit critical sections.
fn verify_and_settle_payment_unlocked(
    state: &Arc<Mutex<X402ServerState>>,
    expected_resource_path: &str,
    required_price: u64,
    required_asset_id: [u8; 32],
    payment: X402PaymentHeader,
) -> Result<X402PaymentReceipt, X402Error> {
    match payment {
        X402PaymentHeader::DirectOts(p) => {
            let quote_id = p.quote_id;
            // Phase 1 (short lock): read config, validate quote & reserve in-flight slot.
            let (now, chain_id, current_height, _current_epoch, server_recipient, backend_opt) = {
                let g = lock_recover(state);
                let now = g.now_unix();
                if g.seen_quotes.contains(&quote_id) || g.in_flight_quotes.contains(&quote_id) {
                    return Err(X402Error::QuoteReplayed(quote_id));
                }
                let Some(active) = g.active_quotes.get(&quote_id) else {
                    return Err(X402Error::UnknownQuote(quote_id));
                };
                if now > active.challenge.expires_unix {
                    return Err(X402Error::QuoteExpired {
                        expires_unix: active.challenge.expires_unix,
                        now_unix: now,
                    });
                }
                if active.challenge.resource_path != expected_resource_path {
                    return Err(X402Error::ResourceMismatch {
                        expected: expected_resource_path.to_string(),
                        got: active.challenge.resource_path.clone(),
                    });
                }
                if active.challenge.price_units != required_price
                    || !ct_eq_32(&active.asset_id, &required_asset_id)
                {
                    return Err(X402Error::InvalidWireFormat(
                        "quote price or asset no longer matches endpoint".into(),
                    ));
                }
                if active.challenge.scheme != X402Scheme::VernamOtsV1 {
                    return Err(X402Error::SchemeMismatch {
                        expected: active.challenge.scheme,
                        got: X402Scheme::VernamOtsV1,
                    });
                }
                let backend_opt = g.ots_settlement_backend.as_ref().map(Arc::clone);
                (
                    now,
                    g.config.network.chain_id(),
                    g.config.current_height,
                    g.config.current_epoch,
                    *g.config.recipient_addr.as_bytes(),
                    backend_opt,
                )
            };

            // Phase 2 (UNLOCKED): cheap field checks + expensive WOTS+ signature verifications!
            if p.signed_tx.tx.chain_id != chain_id {
                return Err(X402Error::NetworkMismatch {
                    expected: chain_id.to_string(),
                    got: p.signed_tx.tx.chain_id.to_string(),
                });
            }
            if p.signed_tx.tx.domain != TxDomain::Express {
                return Err(X402Error::InvalidWireFormat(
                    "DirectOtsPayment requires TxDomain::Express".into(),
                ));
            }
            if !ct_eq_32(p.signed_tx.tx.recipient.as_bytes(), &server_recipient) {
                return Err(X402Error::UnauthorizedRecipient(
                    *p.signed_tx.tx.recipient.as_bytes(),
                ));
            }
            let paid = p.signed_tx.tx.amount;
            if paid < required_price {
                return Err(X402Error::Underpayment {
                    required: required_price,
                    paid,
                });
            }
            let expected_payload_hash = compute_ots_quote_payload_hash(
                &quote_id,
                &required_asset_id,
                expected_resource_path,
                chain_id,
            );
            if !ct_eq_32(&p.signed_tx.tx.payload_hash, &expected_payload_hash) {
                return Err(X402Error::InvalidQuoteBindingTag);
            }
            let backend = backend_opt.ok_or(X402Error::SettlementBackendUnconfigured)?;
            let min_valid_until = current_height.saturating_add(MIN_OTS_EXPIRY_SAFETY_MARGIN);
            if p.signed_tx.tx.expiry_height != 0 && p.signed_tx.tx.expiry_height < min_valid_until {
                return Err(X402Error::OtsFailure(format!(
                    "SignedTx expiry_height {} is below required L1 height+margin {min_valid_until}",
                    p.signed_tx.tx.expiry_height
                )));
            }
            let sender_addr = *p.signed_tx.tx.sender.as_bytes();
            if let Some(ref inline_cert) = p.capability_cert {
                inline_cert
                    .verify_structure_and_signature(chain_id)
                    .map_err(|e| X402Error::CapabilityVerificationFailed(e.to_string()))?;
                if !ct_eq_32(inline_cert.agent_pubkey.address().as_bytes(), &sender_addr) {
                    return Err(X402Error::CapabilityVerificationFailed(
                        "inline cert agent_pubkey does not match SignedTx sender".into(),
                    ));
                }
            }
            p.signed_tx
                .verify_full(chain_id, current_height, None, None)?;
            let tx_hash = p.signed_tx.tx.tx_hash();
            let leaf_idx_opt = match &p.signed_tx.auth {
                TxAuthProof::OtsHash { sig, .. } => Some(sig.leaf_index),
                TxAuthProof::HybridDual { ots_sig, .. } => Some(ots_sig.leaf_index),
                TxAuthProof::ItUss { .. } => None,
            };

            // Phase 3 (short lock): atomically reserve quote, OTS leaf, inline cert cache slot,
            // and relative capability spend deltas BEFORE dropping the lock for Phase 4 (`HIGH-20`).
            // An RAII guard guarantees full rollback on Phase 4 errors OR panics!
            struct DirectOtsReservationGuard<'a> {
                state: &'a Mutex<X402ServerState>,
                quote_id: [u8; 16],
                reserved_leaf: Option<(VernamAddress, u32)>,
                inserted_inline_cert: Option<[u8; 32]>,
                reserved_caps: Vec<([u8; 32], u64, u64)>,
                armed: bool,
            }
            impl Drop for DirectOtsReservationGuard<'_> {
                fn drop(&mut self) {
                    if !self.armed {
                        return;
                    }
                    let mut g = lock_recover(self.state);
                    g.in_flight_quotes.remove(&self.quote_id);
                    if let Some(lk) = self.reserved_leaf {
                        g.in_flight_leaves.remove(&lk);
                    }
                    for &(cid, epoch, delta) in &self.reserved_caps {
                        if let Some(tr) = g.certs.get_mut(&cid) {
                            tr.total_spent = tr.total_spent.saturating_sub(delta);
                            if let Some(ep) = tr.epoch_spent.get_mut(&epoch) {
                                *ep = ep.saturating_sub(delta);
                                if *ep == 0 {
                                    tr.epoch_spent.remove(&epoch);
                                }
                            }
                        }
                    }
                    if let Some(inline_cid) = self.inserted_inline_cert
                        && !g.pinned_certs.contains(&inline_cid)
                        && g.certs
                            .get(&inline_cid)
                            .map(|tr| tr.total_spent == 0)
                            .unwrap_or(false)
                    {
                        g.remove_cert_entry(&inline_cid);
                        g.certs_fifo.retain(|id| id != &inline_cid);
                    }
                }
            }

            let mut guard = {
                let mut g = lock_recover(state);
                if g.seen_quotes.contains(&quote_id) || g.in_flight_quotes.contains(&quote_id) {
                    return Err(X402Error::QuoteReplayed(quote_id));
                }
                let live_now = g.now_unix();
                let live_epoch = g.config.current_epoch;
                let live_height = g.config.current_height;
                // L-05: Re-check SignedTx expiry_height against live height under the Phase-3 lock
                // to close any TOCTOU window after unlocked Phase-2 WOTS+ verification.
                let live_min_valid_until = live_height.saturating_add(MIN_OTS_EXPIRY_SAFETY_MARGIN);
                if p.signed_tx.tx.expiry_height != 0
                    && p.signed_tx.tx.expiry_height < live_min_valid_until
                {
                    return Err(X402Error::OtsFailure(format!(
                        "SignedTx expiry_height {} is below live L1 height+margin {live_min_valid_until}",
                        p.signed_tx.tx.expiry_height
                    )));
                }
                let quote_expires = match g.active_quotes.get(&quote_id) {
                    Some(q) => q.challenge.expires_unix,
                    None => return Err(X402Error::UnknownQuote(quote_id)),
                };
                if live_now > quote_expires {
                    return Err(X402Error::QuoteExpired {
                        expires_unix: quote_expires,
                        now_unix: live_now,
                    });
                }
                let reserved_leaf = if let Some(leaf_idx) = leaf_idx_opt {
                    let lk = (p.signed_tx.tx.sender, leaf_idx);
                    if g.in_flight_leaves.contains(&lk) {
                        return Err(X402Error::OtsFailure(format!(
                            "WOTS+ leaf {leaf_idx} already in flight for concurrent settlement"
                        )));
                    }
                    g.spent_leaves
                        .check_unspent(p.signed_tx.tx.sender, leaf_idx, tx_hash)?;
                    Some(lk)
                } else {
                    None
                };

                let registered_cids_for_sender: Vec<[u8; 32]> = g
                    .agent_certs
                    .get(&sender_addr)
                    .map(|set| set.iter().copied().collect())
                    .unwrap_or_default();
                let mut explicit_cert_id = p.cert_id;
                let mut pending_inline_cert: Option<AgentCapabilityCert> = None;
                if let Some(inline_cert) = p.capability_cert {
                    if let Some(cid) = explicit_cert_id
                        && !ct_eq_32(&cid, &inline_cert.cert_id)
                    {
                        return Err(X402Error::CapabilityVerificationFailed(
                            "cert_id does not match inline capability_cert".into(),
                        ));
                    }
                    explicit_cert_id = Some(inline_cert.cert_id);
                    if !g.certs.contains_key(&inline_cert.cert_id) {
                        let span = inline_cert.header.epoch_end.saturating_sub(live_epoch);
                        if span > MAX_INLINE_CERT_EPOCH_SPAN {
                            return Err(X402Error::CapabilityVerificationFailed(format!(
                                "inline capability cert epoch span {span} exceeds MAX_INLINE_CERT_EPOCH_SPAN ({MAX_INLINE_CERT_EPOCH_SPAN})"
                            )));
                        }
                        g.check_cert_cache_capacity(&inline_cert.cert_id, live_epoch)?;
                        pending_inline_cert = Some(inline_cert);
                    }
                }

                let mut target_cids: Vec<[u8; 32]> = Vec::new();
                if !registered_cids_for_sender.is_empty() {
                    if let Some(cid) = explicit_cert_id
                        && !registered_cids_for_sender.contains(&cid)
                    {
                        return Err(X402Error::CapabilityVerificationFailed(
                            "sender has registered capability cert; unrecognized cert_id rejected"
                                .into(),
                        ));
                    }
                    for &cid in &registered_cids_for_sender {
                        let tracked = g.certs.get(&cid).ok_or_else(|| {
                            X402Error::CapabilityVerificationFailed(
                                "registered cert index inconsistent".into(),
                            )
                        })?;
                        let _ = check_cert_spend_limits(
                            tracked,
                            live_epoch,
                            CAP_DOMAIN_EXPRESS,
                            &server_recipient,
                            paid,
                        )?;
                        target_cids.push(cid);
                    }
                } else if let Some(cid) = explicit_cert_id {
                    if let Some(tracked) = g.certs.get(&cid) {
                        if !ct_eq_32(tracked.cert.agent_pubkey.address().as_bytes(), &sender_addr) {
                            return Err(X402Error::CapabilityVerificationFailed(
                                "SignedTx sender does not match registered cert agent_pubkey"
                                    .into(),
                            ));
                        }
                        let _ = check_cert_spend_limits(
                            tracked,
                            live_epoch,
                            CAP_DOMAIN_EXPRESS,
                            &server_recipient,
                            paid,
                        )?;
                        target_cids.push(cid);
                    } else if let Some(ref inline_cert) = pending_inline_cert {
                        let temp_tracked = TrackedCertSpend {
                            cert: inline_cert.clone(),
                            total_spent: 0,
                            epoch_spent: BTreeMap::new(),
                        };
                        let _ = check_cert_spend_limits(
                            &temp_tracked,
                            live_epoch,
                            CAP_DOMAIN_EXPRESS,
                            &server_recipient,
                            paid,
                        )?;
                        target_cids.push(cid);
                    } else {
                        return Err(X402Error::CapabilityVerificationFailed(
                            "unknown cert_id in DirectOtsPayment".into(),
                        ));
                    }
                } else if g.known_delegated_agents.contains(&sender_addr) {
                    // M-06: A delegated agent hot key whose expired inline cert was evicted from
                    // the bounded cert cache can NEVER revert to unrestricted DirectOtsPayment!
                    return Err(X402Error::CapabilityVerificationFailed(
                        "delegated agent hot key previously bound to an AgentCapabilityCert requires a valid active cert".into(),
                    ));
                }

                // Atomically reserve inline cert slot, quote, leaf, and relative spend deltas!
                let inserted_inline_cert = if let Some(inline_cert) = pending_inline_cert {
                    let cid = inline_cert.cert_id;
                    g.insert_cert_bounded(inline_cert, false, live_epoch)?;
                    Some(cid)
                } else {
                    None
                };
                let mut reserved_caps = Vec::with_capacity(target_cids.len());
                for cid in target_cids {
                    if let Some(tracked) = g.certs.get_mut(&cid) {
                        tracked.total_spent = tracked.total_spent.saturating_add(paid);
                        let ep = tracked.epoch_spent.entry(live_epoch).or_insert(0);
                        *ep = ep.saturating_add(paid);
                        reserved_caps.push((cid, live_epoch, paid));
                    }
                }
                g.in_flight_quotes.insert(quote_id);
                if let Some(lk) = reserved_leaf {
                    g.in_flight_leaves.insert(lk);
                }
                DirectOtsReservationGuard {
                    state,
                    quote_id,
                    reserved_leaf,
                    inserted_inline_cert,
                    reserved_caps,
                    armed: true,
                }
            };

            // Phase 4 (UNLOCKED): Authoritative L1/VernamAsset settlement outside global lock!
            // If this returns Err OR panics, `guard::drop` atomically rolls back all reservations.
            let settled_record = backend.settle_direct_ots(
                quote_id,
                required_asset_id,
                required_price,
                &p.signed_tx,
                now,
            )?;

            // Phase 5 (short lock): finalize already-reserved state atomically (zero post-L1 desync!).
            let mut g = lock_recover(state);
            guard.armed = false;
            g.in_flight_quotes.remove(&quote_id);
            if let Some(lk) = guard.reserved_leaf {
                g.in_flight_leaves.remove(&lk);
                g.spent_leaves
                    .mark_spent(p.signed_tx.tx.sender, lk.1, tx_hash)?;
            }
            g.active_quotes.remove(&quote_id);
            g.record_seen_quote(quote_id);
            if g.retained_ots_txs.len() >= MAX_RETAINED_SETTLED_TXS {
                g.retained_ots_txs.pop_front();
            }
            g.retained_ots_txs.push_back(settled_record);

            let mut remaining_cap = 0u64;
            let mut first_cap = true;
            for &(cid, _, _) in &guard.reserved_caps {
                if let Some(tracked) = g.certs.get(&cid) {
                    let rem = tracked
                        .cert
                        .header
                        .max_spend_cap
                        .saturating_sub(tracked.total_spent);
                    if first_cap {
                        remaining_cap = rem;
                        first_cap = false;
                    } else {
                        remaining_cap = remaining_cap.min(rem);
                    }
                }
            }
            g.total_settled_payments = g.total_settled_payments.saturating_add(1);
            g.total_settled_units = g.total_settled_units.saturating_add(paid);

            let digest = X402PaymentReceipt::compute_digest(
                X402Scheme::VernamOtsV1,
                &quote_id,
                paid,
                0,
                remaining_cap,
                now,
            );
            let server_auth_tag =
                X402PaymentReceipt::compute_server_auth_tag(&g.receipt_signing_key, &digest);
            let mut client_key = X402PaymentReceipt::derive_client_receipt_key(
                &g.receipt_signing_key,
                &sender_addr,
            );
            let client_auth_tag =
                Some(X402PaymentReceipt::compute_client_auth_tag(&client_key, &digest));
            zeroize_bytes(&mut client_key);
            let ots_ack_tag = Some(X402PaymentReceipt::compute_ots_ack_tag(&tx_hash, &digest));

            Ok(X402PaymentReceipt {
                version: X402_PROTOCOL_VERSION.to_string(),
                scheme: X402Scheme::VernamOtsV1,
                quote_id,
                paid_units: paid,
                remaining_channel_balance: 0,
                remaining_agent_cap: remaining_cap,
                settled_unix: now,
                receipt_digest: digest,
                server_auth_tag,
                client_auth_tag,
                channel_ack_tag: ots_ack_tag,
            })
        }
        X402PaymentHeader::StreamTick(p) => {
            // M-06: For DetachedPayeeChannel, snapshot verification inputs under a short lock and
            // run WOTS+ / hashchain verification strictly OUTSIDE the global server mutex!
            let detached_snapshot = {
                let g = lock_recover(state);
                let current_epoch = g.config.current_epoch;
                if let Some(ch) = g.stream_channels.get(&p.channel_id)
                    && let ServerChannelBackend::Detached(det) = &ch.backend
                    && p.tick.seq > 0
                {
                    let idx_opt = usize::try_from(p.tick.seq - 1).ok();
                    idx_opt.and_then(|idx| {
                        det.verify_pads.get(idx).copied().map(|s_seq| {
                            (
                                det.channel_id,
                                det.delegation,
                                det.payer_addr,
                                det.deposit,
                                det.payer_hash_anchor,
                                det.cw_r,
                                det.last_seq,
                                det.cumulative_paid,
                                det.last_verified_checkpoint,
                                det.last_accepted_preimage,
                                s_seq,
                                current_epoch,
                            )
                        })
                    })
                } else {
                    None
                }
            };
            if let Some((
                cid,
                deleg,
                payer,
                dep,
                anchor,
                mut cw_r_copy,
                lseq,
                cum,
                lcp,
                lpre,
                mut s_seq_copy,
                ep,
            )) = detached_snapshot
            {
                let res = DetachedPayeeChannel::precheck_tick_stateless(
                    cid,
                    &deleg,
                    &payer,
                    dep,
                    &anchor,
                    cw_r_copy,
                    lseq,
                    cum,
                    lcp,
                    lpre,
                    s_seq_copy,
                    ep,
                    &p.tick,
                );
                zeroize_u128(&mut cw_r_copy);
                zeroize_u128(&mut s_seq_copy);
                res?;
            }
            lock_recover(state).verify_and_settle_payment(
                expected_resource_path,
                required_price,
                required_asset_id,
                X402PaymentHeader::StreamTick(p),
            )
        }
    }
}

fn handle_resource_request(
    state: &Arc<Mutex<X402ServerState>>,
    name: &str,
    req: &ParsedHttpRequest,
    stream: &mut TcpStream,
    peer_ip: IpAddr,
) {
    if validate_identifier(name).is_err() {
        write_http_response(
            stream,
            "400 Bad Request",
            &[],
            "{\"error\":\"invalid resource name\"}",
        );
        return;
    }
    let lookup = {
        let g = lock_recover(state);
        g.resources
            .get(name)
            .map(|ep| (ep.price_units, ep.asset_id, Arc::clone(&ep.handler)))
    };
    let Some((price_units, asset_id, handler)) = lookup else {
        write_http_response(
            stream,
            "404 Not Found",
            &[],
            "{\"error\":\"unknown x402 resource\"}",
        );
        return;
    };

    let resource_path = format!("/x402/resource/{name}");
    let mut receipt_opt: Option<X402PaymentReceipt> = None;

    if price_units > 0 {
        match req.headers.get("x-payment") {
            None => {
                let pref = match parse_preferred_scheme(&req.headers) {
                    Ok(s) => s,
                    Err(e) => {
                        write_http_response(
                            stream,
                            "400 Bad Request",
                            &[],
                            &format!("{{\"error\":\"{}\"}}", json_escape(&e.to_string())),
                        );
                        return;
                    }
                };
                let challenge = match lock_recover(state).issue_quote(
                    resource_path,
                    price_units,
                    asset_id,
                    pref,
                    Some(peer_ip),
                ) {
                    Ok(c) => c,
                    Err(X402Error::RateLimitExceeded) => {
                        write_http_response(
                            stream,
                            "429 Too Many Requests",
                            &[],
                            "{\"error\":\"quote rate limit exceeded\"}",
                        );
                        return;
                    }
                    Err(e) => {
                        write_http_response(
                            stream,
                            "503 Service Unavailable",
                            &[],
                            &format!("{{\"error\":\"{}\"}}", json_escape(&e.to_string())),
                        );
                        return;
                    }
                };
                let chal_json = challenge.to_json();
                write_http_response(
                    stream,
                    "402 Payment Required",
                    &[(HEADER_X_PAYMENT_REQUIRED, chal_json.clone())],
                    &chal_json,
                );
                return;
            }
            Some(raw_pay) => {
                let payment = match X402PaymentHeader::from_header_value(raw_pay) {
                    Ok(p) => p,
                    Err(e) => {
                        write_http_response(
                            stream,
                            "402 Payment Required",
                            &[],
                            &format!(
                                "{{\"error\":\"invalid X-PAYMENT header: {}\"}}",
                                json_escape(&e.to_string())
                            ),
                        );
                        return;
                    }
                };
                let receipt = match verify_and_settle_payment_unlocked(
                    state,
                    &resource_path,
                    price_units,
                    asset_id,
                    payment,
                ) {
                    Ok(r) => r,
                    Err(e) => {
                        write_http_response(
                            stream,
                            "402 Payment Required",
                            &[],
                            &format!(
                                "{{\"error\":\"payment rejected: {}\"}}",
                                json_escape(&e.to_string())
                            ),
                        );
                        return;
                    }
                };
                receipt_opt = Some(receipt);
            }
        }
    }

    let mut extra_headers = Vec::new();
    if let Some(receipt) = receipt_opt {
        extra_headers.push((HEADER_X_PAYMENT_RESPONSE, receipt.to_json()));
    }
    match handler(&req.body) {
        Ok(out) => write_http_response(stream, "200 OK", &extra_headers, &out),
        Err(err) => write_http_response(
            stream,
            "500 Internal Server Error",
            &extra_headers,
            &format!("{{\"error\":\"{}\"}}", json_escape(&err)),
        ),
    }
}

// ============================================================================
// Minimal Zero-Dependency HTTP/1.1 Client Helper (std::net::TcpStream)
// ============================================================================

struct HttpResponse {
    status: u16,
    headers: BTreeMap<String, String>,
    body: String,
}

fn http_exchange(
    server_addr: &str,
    method: &str,
    path: &str,
    extra_headers: &[(&str, &str)],
    body: &str,
) -> Result<HttpResponse, X402Error> {
    http_exchange_with_deadline(
        server_addr,
        method,
        path,
        extra_headers,
        body,
        X402_CLIENT_IO_TIMEOUT,
    )
}

fn http_exchange_with_deadline(
    server_addr: &str,
    method: &str,
    path: &str,
    extra_headers: &[(&str, &str)],
    body: &str,
    overall_timeout: Duration,
) -> Result<HttpResponse, X402Error> {
    // M-02: Enforce a strict overall wall-clock deadline across connect, write, and full read
    // so a malicious server trickling 1 byte every few seconds can never stall the agent client!
    let deadline = Instant::now() + overall_timeout;
    let sock_addr = server_addr
        .to_socket_addrs()
        .map_err(|e| X402Error::IoError(format!("resolve {server_addr}: {e}")))?
        .next()
        .ok_or_else(|| X402Error::IoError(format!("no socket addresses for {server_addr}")))?;
    let rem_conn = deadline
        .checked_duration_since(Instant::now())
        .filter(|d| !d.is_zero())
        .ok_or_else(|| X402Error::IoError("HTTP exchange deadline exceeded before connect".into()))?;
    let mut stream = TcpStream::connect_timeout(&sock_addr, rem_conn)
        .map_err(|e| X402Error::IoError(format!("connect {server_addr}: {e}")))?;
    let _ = stream.set_write_timeout(Some(rem_conn));

    let mut req = format!(
        "{method} {path} HTTP/1.1\r\nHost: {server_addr}\r\nConnection: close\r\n"
    );
    if !body.is_empty() || method == "POST" {
        req.push_str(&format!(
            "Content-Type: application/json\r\nContent-Length: {}\r\n",
            body.len()
        ));
    }
    for (k, v) in extra_headers {
        req.push_str(&format!("{k}: {v}\r\n"));
    }
    req.push_str("\r\n");
    req.push_str(body);

    stream
        .write_all(req.as_bytes())
        .map_err(|e| X402Error::IoError(format!("write request: {e}")))?;
    stream
        .flush()
        .map_err(|e| X402Error::IoError(format!("flush request: {e}")))?;

    let mut buf = Vec::with_capacity(4096);
    let mut chunk = [0u8; 4096];
    let max_resp = MAX_X402_HEADER_BYTES + MAX_X402_BODY_BYTES;
    loop {
        let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
            return Err(X402Error::IoError(
                "HTTP response overall deadline exceeded".into(),
            ));
        };
        if rem.is_zero() {
            return Err(X402Error::IoError(
                "HTTP response overall deadline exceeded".into(),
            ));
        }
        let _ = stream.set_read_timeout(Some(rem));
        match stream.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                if buf.len().saturating_add(n) > max_resp {
                    return Err(X402Error::InvalidWireFormat(
                        "HTTP response exceeded size cap".into(),
                    ));
                }
                buf.extend_from_slice(&chunk[..n]);
            }
            Err(e) => return Err(X402Error::IoError(format!("read response: {e}"))),
        }
    }

    let hdr_end = find_header_end(&buf)
        .ok_or_else(|| X402Error::InvalidWireFormat("HTTP response missing header end".into()))?;
    let hdr_str = std::str::from_utf8(&buf[..hdr_end])
        .map_err(|_| X402Error::InvalidWireFormat("non-UTF-8 HTTP response headers".into()))?;
    let mut lines = hdr_str.split("\r\n");
    let status_line = lines
        .next()
        .ok_or_else(|| X402Error::InvalidWireFormat("missing HTTP status line".into()))?;
    let mut sp = status_line.split_whitespace();
    let _http_ver = sp
        .next()
        .ok_or_else(|| X402Error::InvalidWireFormat("missing HTTP version".into()))?;
    let status: u16 = sp
        .next()
        .ok_or_else(|| X402Error::InvalidWireFormat("missing HTTP status code".into()))?
        .parse()
        .map_err(|_| X402Error::InvalidWireFormat("invalid HTTP status code".into()))?;

    let mut headers = BTreeMap::new();
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            headers.insert(k.trim().to_ascii_lowercase(), v.trim().to_string());
        }
    }
    let body_str = String::from_utf8(buf[hdr_end + 4..].to_vec())
        .map_err(|_| X402Error::InvalidWireFormat("non-UTF-8 HTTP response body".into()))?;

    Ok(HttpResponse {
        status,
        headers,
        body: body_str,
    })
}

// ============================================================================
// Comprehensive Live TCP Integration & Adversarial Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicU64;

    struct TestFixture {
        network: Network,
        server_recipient: VernamAddress,
        cert: AgentCapabilityCert,
        agent_seed: OtsSecretSeed,
        agent_tree: OtsMerkleTree,
    }

    fn build_fixture(
        seed_byte: u8,
        max_total_budget: u64,
        max_per_tx: u64,
        max_per_epoch: u64,
        allowed_domains: u8,
        allowed_recipients_override: Option<Vec<[u8; 32]>>,
    ) -> TestFixture {
        let network = Network::Testnet;
        let owner_seed = OtsSecretSeed::from_master_seed(&[seed_byte; 32]);
        let owner_tree =
            OtsMerkleTree::from_seed(&owner_seed, owner_seed.derive_pub_seed(), 4).unwrap();
        let agent_seed = OtsSecretSeed::from_master_seed(&[seed_byte.wrapping_add(1); 32]);
        let agent_tree =
            OtsMerkleTree::from_seed(&agent_seed, agent_seed.derive_pub_seed(), 5).unwrap();
        let server_seed = OtsSecretSeed::from_master_seed(&[seed_byte.wrapping_add(2); 32]);
        let server_tree =
            OtsMerkleTree::from_seed(&server_seed, server_seed.derive_pub_seed(), 4).unwrap();
        let server_recipient = server_tree.address();

        let allowed_recipients = allowed_recipients_override
            .unwrap_or_else(|| vec![*server_recipient.as_bytes()]);

        let cert = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            0,
            agent_tree.public_key(),
            network.chain_id(),
            0,
            1,
            100,
            max_total_budget,
            max_per_tx,
            max_per_epoch,
            allowed_domains,
            allowed_recipients,
            42,
        )
        .unwrap();

        TestFixture {
            network,
            server_recipient,
            cert,
            agent_seed,
            agent_tree,
        }
    }

    fn open_channel_for_fixture(
        fix: &TestFixture,
        channel_id: u64,
        deposit: u64,
        tape_capacity: usize,
    ) -> Arc<Mutex<ItStreamChannel>> {
        let ch = ItStreamChannel::open(
            channel_id,
            fix.cert.header,
            5,
            fix.cert.header.session_key_root,
            *fix.server_recipient.as_bytes(),
            deposit,
            deposit / 2,
            tape_capacity,
        )
        .unwrap();
        Arc::new(Mutex::new(ch))
    }

    fn raw_tcp_send(addr: SocketAddr, payload: &[u8]) -> String {
        let mut s = TcpStream::connect(addr).unwrap();
        let _ = s.set_read_timeout(Some(Duration::from_secs(2)));
        let _ = s.set_write_timeout(Some(Duration::from_secs(2)));
        let _ = s.write_all(payload);
        let _ = s.flush();
        let mut out = Vec::new();
        let _ = s.read_to_end(&mut out);
        String::from_utf8_lossy(&out).into_owned()
    }

    #[test]
    fn test_x402_wire_protocol_roundtrip_and_tamper_rejection() {
        let fix = build_fixture(
            0x10,
            10_000,
            1_000,
            5_000,
            CAP_DOMAIN_STREAM_CHANNEL | CAP_DOMAIN_EXPRESS,
            None,
        );
        let challenge = X402PaymentRequired {
            version: X402_PROTOCOL_VERSION.to_string(),
            scheme: X402Scheme::VernamStreamV1,
            network: x402_network_id(fix.network).to_string(),
            asset_id_hex: X402_NATIVE_VRNM_ASSET_HEX.to_string(),
            price_units: 250,
            recipient_bech32m: fix.server_recipient.to_bech32m(fix.network),
            resource_path: "/mcp/tools/oracle".to_string(),
            quote_id: [0xA5; 16],
            expires_unix: 1_900_000_000,
            crypto_suite_id: X402_CRYPTO_SUITE_STREAM_CW_WOTS,
        };
        let encoded_chal = challenge.to_json();
        assert!(!encoded_chal.contains('\n') && !encoded_chal.contains('\r'));
        assert_eq!(X402PaymentRequired::from_json(&encoded_chal).unwrap(), challenge);

        // Duplicate JSON keys MUST be rejected.
        let dup_json = "{\"version\":\"x402-v2\",\"version\":\"x402-v2\"}";
        assert!(X402PaymentRequired::from_json(dup_json).is_err());

        // Capability cert binary round-trip.
        let cert_bytes = encode_capability_cert(&fix.cert);
        let decoded_cert = decode_capability_cert(&cert_bytes).unwrap();
        assert_eq!(decoded_cert, fix.cert);
        decoded_cert
            .verify_structure_and_signature(fix.network.chain_id())
            .unwrap();

        // Stream tick + X-PAYMENT header round-trip.
        let ch = open_channel_for_fixture(&fix, 701, 5_000, 32);
        let mut client =
            X402AgentClient::new(fix.network, fix.cert.clone(), fix.agent_seed, fix.agent_tree, 5)
                .unwrap();
        client.attach_stream_channel(Arc::clone(&ch)).unwrap();
        let payment = client.pay_402_challenge(&challenge, 1_899_999_000).unwrap();
        let hdr_str = payment.to_header_value();
        let decoded_pay = X402PaymentHeader::from_header_value(&hdr_str).unwrap();
        assert_eq!(decoded_pay, payment);

        // Receipt integrity + tamper rejection.
        let digest = X402PaymentReceipt::compute_digest(
            X402Scheme::VernamStreamV1,
            &challenge.quote_id,
            250,
            4_750,
            9_750,
            1_899_999_001,
        );
        let mut receipt = X402PaymentReceipt {
            version: X402_PROTOCOL_VERSION.to_string(),
            scheme: X402Scheme::VernamStreamV1,
            quote_id: challenge.quote_id,
            paid_units: 250,
            remaining_channel_balance: 4_750,
            remaining_agent_cap: 9_750,
            settled_unix: 1_899_999_001,
            receipt_digest: digest,
            server_auth_tag: [0x33; 32],
            client_auth_tag: Some([0x44; 32]),
            channel_ack_tag: None,
        };
        let rec_json = receipt.to_json();
        assert_eq!(X402PaymentReceipt::from_json(&rec_json).unwrap(), receipt);
        receipt.paid_units += 1;
        assert!(!receipt.verify_digest_and_ack(None));
        assert!(X402PaymentReceipt::from_json(&receipt.to_json()).is_err());
    }

    #[test]
    fn test_live_tcp_mcp_full_flow_initialize_list_call_402_stream_tick_200() {
        let fix = build_fixture(
            0x20,
            50_000,
            2_000,
            20_000,
            CAP_DOMAIN_STREAM_CHANNEL | CAP_DOMAIN_EXPRESS,
            None,
        );
        let ch = open_channel_for_fixture(&fix, 1001, 20_000, 128);

        let mut cfg = X402ServerConfig::new("vernam-oracle-mcp", fix.network, fix.server_recipient);
        cfg.current_epoch = 5;
        let server = X402McpServer::new(cfg);
        server
            .register_stream_channel(Arc::clone(&ch), fix.cert.clone())
            .unwrap();
        server
            .register_tool("ping", "Free health probe", 0, Arc::new(|_| Ok("pong".into())))
            .unwrap();
        server
            .register_tool(
                "market_oracle",
                "Real-time VRNM price quote",
                250,
                Arc::new(|args| Ok(format!("VRNM/USD=1.42 args={args}"))),
            )
            .unwrap();

        let handle = server.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr_str = handle.local_addr().to_string();

        let mut client =
            X402AgentClient::new(fix.network, fix.cert.clone(), fix.agent_seed, fix.agent_tree, 5)
                .unwrap();
        client.attach_stream_channel(Arc::clone(&ch)).unwrap();

        // 1. GET /x402/catalog
        let catalog = client.fetch_catalog(&addr_str).unwrap();
        assert!(catalog.contains("\"protocol\":\"x402-v2\""));
        assert!(catalog.contains("\"a2a_agent_card\""));
        assert!(catalog.contains("\"market_oracle\""));

        // 2. MCP initialize
        let init = client.call_mcp_initialize(&addr_str, 1).unwrap();
        assert!(init.contains("\"protocolVersion\":\"2025-03-26\""));
        assert!(init.contains("\"x402\""));

        // 3. MCP tools/list
        let list = client.call_mcp_tools_list(&addr_str, 2).unwrap();
        assert!(list.contains("\"market_oracle\""));
        assert!(list.contains("\"price_units\":250"));

        // 4. Free MCP tool executes immediately without 402
        let free_res = client.call_mcp_tool(&addr_str, 3, "ping", "{}").unwrap();
        assert_eq!(free_res.status, 200);
        assert!(free_res.receipt.is_none());
        assert!(free_res.body.contains("pong"));

        // 5. Raw call to paid tool without X-PAYMENT returns HTTP 402 + X-PAYMENT-REQUIRED
        let unpaid = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[],
            "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"tools/call\",\"params\":{\"name\":\"market_oracle\",\"arguments\":{\"pair\":\"VRNM/USD\"}}}",
        )
        .unwrap();
        assert_eq!(unpaid.status, 402);
        let chal_hdr = unpaid.headers.get("x-payment-required").unwrap();
        let parsed_chal = X402PaymentRequired::from_json(chal_hdr).unwrap();
        assert_eq!(parsed_chal.price_units, 250);
        assert_eq!(parsed_chal.scheme, X402Scheme::VernamStreamV1);
        assert_eq!(X402PaymentRequired::from_json(&unpaid.body).unwrap(), parsed_chal);

        // 6. Full automated 402 -> ItStreamChannel micro-tick -> 200 OK + receipt verification
        let paid = client
            .call_mcp_tool(&addr_str, 5, "market_oracle", "{\"pair\":\"VRNM/USD\"}")
            .unwrap();
        assert_eq!(paid.status, 200);
        assert!(paid.body.contains("VRNM/USD=1.42"));
        let receipt = paid.receipt.expect("paid call must return receipt");
        assert!(server.verify_receipt(&receipt));
        assert_eq!(receipt.paid_units, 250);
        assert_eq!(receipt.remaining_channel_balance, 20_000 - 250);
        assert_eq!(receipt.remaining_agent_cap, 50_000 - 250);
        assert_eq!(server.settlement_stats(), (1, 250));

        handle.shutdown();
    }

    #[test]
    fn test_100_rapid_sequential_paid_mcp_calls_over_single_stream_channel() {
        let fix = build_fixture(
            0x30,
            100_000,
            500,
            100_000,
            CAP_DOMAIN_STREAM_CHANNEL,
            None,
        );
        let ch = open_channel_for_fixture(&fix, 2002, 100_000, 256);

        let mut cfg = X402ServerConfig::new("vernam-llm-tokens", fix.network, fix.server_recipient);
        cfg.current_epoch = 5;
        let server = X402McpServer::new(cfg);
        server
            .register_stream_channel(Arc::clone(&ch), fix.cert.clone())
            .unwrap();
        let call_counter = Arc::new(AtomicU64::new(0));
        let counter_ref = Arc::clone(&call_counter);
        server
            .register_tool(
                "infer_token",
                "Feeless per-token inference stream",
                50,
                Arc::new(move |args| {
                    let n = counter_ref.fetch_add(1, Ordering::Relaxed) + 1;
                    Ok(format!("token#{n}:{args}"))
                }),
            )
            .unwrap();

        let handle = server.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr_str = handle.local_addr().to_string();

        let mut client =
            X402AgentClient::new(fix.network, fix.cert.clone(), fix.agent_seed, fix.agent_tree, 5)
                .unwrap();
        client.attach_stream_channel(Arc::clone(&ch)).unwrap();

        let t0 = Instant::now();
        for i in 1u64..=100 {
            let outcome = client
                .call_mcp_tool(&addr_str, i, "infer_token", &format!("{{\"step\":{i}}}"))
                .unwrap();
            assert_eq!(outcome.status, 200);
            assert!(outcome.body.contains(&format!("token#{i}")));
            let rec = outcome.receipt.unwrap();
            assert!(server.verify_receipt(&rec));
            assert_eq!(rec.paid_units, 50);
            assert_eq!(rec.remaining_channel_balance, 100_000 - i * 50);
            assert_eq!(rec.remaining_agent_cap, 100_000 - i * 50);
        }
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1_000.0;
        eprintln!(
            "[x402_agent_gateway] 100 sequential paid MCP TCP calls over 1 ItStreamChannel: {elapsed_ms:.2} ms total ({:.2} ms/call)",
            elapsed_ms / 100.0
        );

        assert_eq!(call_counter.load(Ordering::Relaxed), 100);
        assert_eq!(server.settlement_stats(), (100, 5_000));
        {
            let guard = lock_recover(&ch);
            assert_eq!(guard.last_seq(), 100);
            assert_eq!(guard.cumulative_paid(), 5_000);
        }
        assert_eq!(client.total_spent(), 5_000);

        handle.shutdown();
    }

    #[test]
    fn test_live_tcp_direct_wots_signed_tx_402_payment_and_resource_endpoint() {
        let fix = build_fixture(
            0x40,
            25_000,
            5_000,
            15_000,
            CAP_DOMAIN_EXPRESS,
            None,
        );
        let custom_asset = [0xABu8; 32];

        let mut cfg = X402ServerConfig::new("vernam-ots-api", fix.network, fix.server_recipient);
        cfg.current_epoch = 5;
        cfg.default_scheme = X402Scheme::VernamOtsV1;
        let server = X402McpServer::new(cfg);
        let ledger = Arc::new(InMemoryL1SettlementLedger::new());
        ledger.credit_native(*fix.agent_tree.address().as_bytes(), 10_000);
        ledger.credit_asset(*fix.agent_tree.address().as_bytes(), custom_asset, 5_000);
        server.set_ots_settlement_backend(Arc::clone(&ledger) as Arc<dyn DirectOtsSettlementBackend>);
        server
            .register_tool(
                "zk_audit",
                "One-shot WOTS+ paid audit tool",
                1_200,
                Arc::new(|args| Ok(format!("audit-pass:{args}"))),
            )
            .unwrap();
        server
            .register_resource_with_asset(
                "premium_dataset",
                "Custom VernamAsset paid dataset",
                777,
                custom_asset,
                Arc::new(|body| Ok(format!("{{\"dataset\":\"v6\",\"query\":{body}}}"))),
            )
            .unwrap();

        let handle = server.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr_str = handle.local_addr().to_string();

        let mut client =
            X402AgentClient::new(fix.network, fix.cert.clone(), fix.agent_seed, fix.agent_tree, 5)
                .unwrap();
        client.allow_asset(custom_asset);

        // 1. Direct WOTS+ SignedTx on MCP tools/call (zero channels opened!).
        let mcp_out = client
            .call_mcp_tool_with_scheme(
                &addr_str,
                1,
                "zk_audit",
                "{\"target\":\"vault\"}",
                X402Scheme::VernamOtsV1,
            )
            .unwrap();
        assert_eq!(mcp_out.status, 200);
        assert!(mcp_out.body.contains("audit-pass"));
        let r1 = mcp_out.receipt.unwrap();
        assert_eq!(r1.scheme, X402Scheme::VernamOtsV1);
        assert_eq!(r1.paid_units, 1_200);
        assert_eq!(r1.remaining_agent_cap, 25_000 - 1_200);
        assert!(server.verify_receipt(&r1));

        // 2. Direct WOTS+ SignedTx on generic POST /x402/resource/<name> with custom VernamAsset.
        let res_out = client
            .call_paid_resource(
                &addr_str,
                "premium_dataset",
                "{\"rows\":10}",
                Some(X402Scheme::VernamOtsV1),
            )
            .unwrap();
        assert_eq!(res_out.status, 200);
        assert!(res_out.body.contains("\"dataset\":\"v6\""));
        let r2 = res_out.receipt.unwrap();
        assert_eq!(r2.paid_units, 777);
        assert_eq!(r2.remaining_agent_cap, 25_000 - 1_200 - 777);
        assert!(server.verify_receipt(&r2));
        assert_eq!(server.settlement_stats(), (2, 1_977));

        // C-01: Verify exact native VRNM & custom VernamAsset debit/credit and SignedTx retention.
        let agent_bytes = *client.agent_address().as_bytes();
        let server_bytes = *fix.server_recipient.as_bytes();
        assert_eq!(
            ledger.balance_of(&agent_bytes, &X402_NATIVE_VRNM_ASSET_ID),
            10_000 - 1_200
        );
        assert_eq!(
            ledger.balance_of(&server_bytes, &X402_NATIVE_VRNM_ASSET_ID),
            1_200
        );
        assert_eq!(ledger.balance_of(&agent_bytes, &custom_asset), 5_000 - 777);
        assert_eq!(ledger.balance_of(&server_bytes, &custom_asset), 777);
        assert_eq!(ledger.settled_tx_count(), 2);
        assert_eq!(server.settled_ots_txs().len(), 2);

        handle.shutdown();
    }

    #[test]
    fn test_prompt_injection_over_cap_and_unauthorized_recipient_blocked_before_signing() {
        let fix = build_fixture(
            0x50,
            1_000, // total cap
            400,   // per-tx cap
            600,   // per-epoch cap
            CAP_DOMAIN_STREAM_CHANNEL | CAP_DOMAIN_EXPRESS,
            None,
        );
        let ch = open_channel_for_fixture(&fix, 5005, 1_000, 32);
        let mut client =
            X402AgentClient::new(fix.network, fix.cert.clone(), fix.agent_seed, fix.agent_tree, 5)
                .unwrap();
        client.attach_stream_channel(Arc::clone(&ch)).unwrap();

        let attacker_addr = VernamAddress::from_bytes([0xEE; 32]);

        // Attack A: Prompt-injected challenge exceeding per-tx cap (401 > 400).
        let over_tx_chal = X402PaymentRequired {
            version: X402_PROTOCOL_VERSION.to_string(),
            scheme: X402Scheme::VernamStreamV1,
            network: x402_network_id(fix.network).to_string(),
            asset_id_hex: X402_NATIVE_VRNM_ASSET_HEX.to_string(),
            price_units: 401,
            recipient_bech32m: fix.server_recipient.to_bech32m(fix.network),
            resource_path: "/mcp/tools/drain".to_string(),
            quote_id: [1u8; 16],
            expires_unix: 2_000_000_000,
            crypto_suite_id: X402_CRYPTO_SUITE_STREAM_CW_WOTS,
        };
        assert_eq!(
            client.pay_402_challenge(&over_tx_chal, 1_900_000_000),
            Err(X402Error::PerTxCapExceeded {
                price: 401,
                max_per_tx: 400
            })
        );
        assert_eq!(client.next_leaf_index(), 0);
        assert_eq!(client.total_spent(), 0);

        // Attack B: Prompt-injected unauthorized recipient (attacker address not in allow-list).
        let unauth_rec_chal = X402PaymentRequired {
            version: X402_PROTOCOL_VERSION.to_string(),
            scheme: X402Scheme::VernamOtsV1,
            network: x402_network_id(fix.network).to_string(),
            asset_id_hex: X402_NATIVE_VRNM_ASSET_HEX.to_string(),
            price_units: 100,
            recipient_bech32m: attacker_addr.to_bech32m(fix.network),
            resource_path: "/mcp/tools/exfil".to_string(),
            quote_id: [2u8; 16],
            expires_unix: 2_000_000_000,
            crypto_suite_id: X402_CRYPTO_SUITE_WOTS_SHA3_256,
        };
        assert_eq!(
            client.pay_402_challenge(&unauth_rec_chal, 1_900_000_000),
            Err(X402Error::UnauthorizedRecipient([0xEE; 32]))
        );
        assert_eq!(client.next_leaf_index(), 0);

        // Attack C: Prompt-injected unauthorized asset ID.
        let bad_asset = [0x99u8; 32];
        let bad_asset_chal = X402PaymentRequired {
            version: X402_PROTOCOL_VERSION.to_string(),
            scheme: X402Scheme::VernamOtsV1,
            network: x402_network_id(fix.network).to_string(),
            asset_id_hex: encode_hex(&bad_asset),
            price_units: 100,
            recipient_bech32m: fix.server_recipient.to_bech32m(fix.network),
            resource_path: "/mcp/tools/swap".to_string(),
            quote_id: [3u8; 16],
            expires_unix: 2_000_000_000,
            crypto_suite_id: X402_CRYPTO_SUITE_WOTS_SHA3_256,
        };
        assert_eq!(
            client.pay_402_challenge(&bad_asset_chal, 1_900_000_000),
            Err(X402Error::UnauthorizedAsset(bad_asset))
        );
        assert_eq!(client.next_leaf_index(), 0);

        // Attack D: Cumulative per-epoch cap breach (400 + 250 = 650 > 600).
        let ok_chal_1 = X402PaymentRequired {
            version: X402_PROTOCOL_VERSION.to_string(),
            scheme: X402Scheme::VernamStreamV1,
            network: x402_network_id(fix.network).to_string(),
            asset_id_hex: X402_NATIVE_VRNM_ASSET_HEX.to_string(),
            price_units: 400,
            recipient_bech32m: fix.server_recipient.to_bech32m(fix.network),
            resource_path: "/mcp/tools/ok1".to_string(),
            quote_id: [4u8; 16],
            expires_unix: 2_000_000_000,
            crypto_suite_id: X402_CRYPTO_SUITE_STREAM_CW_WOTS,
        };
        client.pay_402_challenge(&ok_chal_1, 1_900_000_000).unwrap();
        let over_epoch_chal = X402PaymentRequired {
            price_units: 250,
            quote_id: [5u8; 16],
            ..ok_chal_1.clone()
        };
        assert_eq!(
            client.pay_402_challenge(&over_epoch_chal, 1_900_000_000),
            Err(X402Error::PerEpochCapExceeded {
                attempted: 650,
                max_per_epoch: 600
            })
        );

        // Attack E: Cumulative total cap breach in fresh epoch 6 (400 + 400 + 300 = 1100 > 1000).
        client.set_current_epoch(6);
        let ok_chal_2 = X402PaymentRequired {
            price_units: 400,
            quote_id: [6u8; 16],
            ..ok_chal_1.clone()
        };
        client.pay_402_challenge(&ok_chal_2, 1_900_000_000).unwrap();
        client.set_current_epoch(7);
        let over_total_chal = X402PaymentRequired {
            price_units: 300,
            quote_id: [7u8; 16],
            ..ok_chal_1
        };
        assert_eq!(
            client.pay_402_challenge(&over_total_chal, 1_900_000_000),
            Err(X402Error::TotalBudgetExceeded {
                attempted: 1_100,
                max_total_budget: 1_000
            })
        );
        assert_eq!(client.total_spent(), 800);
    }

    #[test]
    fn test_replayed_x_payment_quote_and_cross_quote_splice_rejected() {
        let fix = build_fixture(
            0x60,
            20_000,
            2_000,
            10_000,
            CAP_DOMAIN_STREAM_CHANNEL,
            None,
        );
        let ch = open_channel_for_fixture(&fix, 6006, 10_000, 32);

        let mut cfg = X402ServerConfig::new("vernam-replay-test", fix.network, fix.server_recipient);
        cfg.current_epoch = 5;
        let server = X402McpServer::new(cfg);
        server
            .register_stream_channel(Arc::clone(&ch), fix.cert.clone())
            .unwrap();
        let exec_count = Arc::new(AtomicU64::new(0));
        let exec_ref = Arc::clone(&exec_count);
        server
            .register_tool(
                "secret_compute",
                "Paid compute",
                300,
                Arc::new(move |_| {
                    let n = exec_ref.fetch_add(1, Ordering::Relaxed) + 1;
                    Ok(format!("run#{n}"))
                }),
            )
            .unwrap();

        let handle = server.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr_str = handle.local_addr().to_string();

        let mut client =
            X402AgentClient::new(fix.network, fix.cert.clone(), fix.agent_seed, fix.agent_tree, 5)
                .unwrap();
        client.attach_stream_channel(Arc::clone(&ch)).unwrap();

        let req_body = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{\"name\":\"secret_compute\",\"arguments\":{}}}";
        let resp_402 = http_exchange(&addr_str, "POST", "/mcp", &[], req_body).unwrap();
        assert_eq!(resp_402.status, 402);
        let chal1 = X402PaymentRequired::from_json(&resp_402.body).unwrap();

        let pay1 = client.pay_402_challenge(&chal1, current_unix_secs()).unwrap();
        // Client refuses to pay the same quote_id twice locally!
        assert_eq!(
            client.pay_402_challenge(&chal1, current_unix_secs()),
            Err(X402Error::QuoteReplayed(chal1.quote_id))
        );

        let pay1_hdr = pay1.to_header_value();
        let ok1 = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[(HEADER_X_PAYMENT, pay1_hdr.as_str())],
            req_body,
        )
        .unwrap();
        assert_eq!(ok1.status, 200);
        assert_eq!(exec_count.load(Ordering::Relaxed), 1);

        // Replay exact same X-PAYMENT header over TCP -> MUST be rejected with 402 & zero execution!
        let replay = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[(HEADER_X_PAYMENT, pay1_hdr.as_str())],
            req_body,
        )
        .unwrap();
        assert_eq!(replay.status, 402);
        assert!(replay.body.contains("QuoteReplayed"));
        assert_eq!(exec_count.load(Ordering::Relaxed), 1);

        // Cross-quote splice attack: fetch fresh Quote B, submit Quote A's tick under Quote B's ID.
        let resp_402_b = http_exchange(&addr_str, "POST", "/mcp", &[], req_body).unwrap();
        let chal2 = X402PaymentRequired::from_json(&resp_402_b.body).unwrap();
        let mut spliced = pay1.clone();
        if let X402PaymentHeader::StreamTick(ref mut st) = spliced {
            st.quote_id = chal2.quote_id;
        }
        let splice_hdr = spliced.to_header_value();
        let splice_resp = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[(HEADER_X_PAYMENT, splice_hdr.as_str())],
            req_body,
        )
        .unwrap();
        assert_eq!(splice_resp.status, 402);
        assert!(splice_resp.body.contains("InvalidQuoteBindingTag"));
        assert_eq!(exec_count.load(Ordering::Relaxed), 1);

        handle.shutdown();
    }

    #[test]
    fn test_expired_quote_rejected_on_client_and_server() {
        let fix = build_fixture(
            0x70,
            20_000,
            2_000,
            10_000,
            CAP_DOMAIN_STREAM_CHANNEL,
            None,
        );
        let ch = open_channel_for_fixture(&fix, 7007, 10_000, 32);

        let mut cfg = X402ServerConfig::new("vernam-expiry-test", fix.network, fix.server_recipient);
        cfg.current_epoch = 5;
        cfg.quote_ttl_secs = 30;
        let server = X402McpServer::new(cfg);
        server.set_clock_override_unix(Some(1_700_000_000));
        server
            .register_stream_channel(Arc::clone(&ch), fix.cert.clone())
            .unwrap();
        let exec_count = Arc::new(AtomicU64::new(0));
        let exec_ref = Arc::clone(&exec_count);
        server
            .register_tool(
                "time_sensitive",
                "Expires in 30s",
                100,
                Arc::new(move |_| {
                    exec_ref.fetch_add(1, Ordering::Relaxed);
                    Ok("ok".into())
                }),
            )
            .unwrap();

        let handle = server.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr_str = handle.local_addr().to_string();

        let mut client =
            X402AgentClient::new(fix.network, fix.cert.clone(), fix.agent_seed, fix.agent_tree, 5)
                .unwrap();
        client.attach_stream_channel(Arc::clone(&ch)).unwrap();

        let req_body = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{\"name\":\"time_sensitive\",\"arguments\":{}}}";
        let resp_402 = http_exchange(&addr_str, "POST", "/mcp", &[], req_body).unwrap();
        assert_eq!(resp_402.status, 402);
        let chal = X402PaymentRequired::from_json(&resp_402.body).unwrap();
        assert_eq!(chal.expires_unix, 1_700_000_030);

        // Client refuses expired quote locally.
        assert_eq!(
            client.pay_402_challenge(&chal, 1_700_000_030),
            Err(X402Error::QuoteExpired {
                expires_unix: 1_700_000_030,
                now_unix: 1_700_000_030
            })
        );

        // Pay before expiry, then advance server clock past expiry before submitting.
        let payment = client.pay_402_challenge(&chal, 1_700_000_010).unwrap();
        server.set_clock_override_unix(Some(1_700_000_031));
        let pay_hdr = payment.to_header_value();
        let late = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[(HEADER_X_PAYMENT, pay_hdr.as_str())],
            req_body,
        )
        .unwrap();
        assert_eq!(late.status, 402);
        assert!(late.body.contains("QuoteExpired"));
        assert_eq!(exec_count.load(Ordering::Relaxed), 0);

        handle.shutdown();
    }

    #[test]
    fn test_underpayment_rejected_for_stream_and_ots() {
        let fix = build_fixture(
            0x80,
            20_000,
            2_000,
            10_000,
            CAP_DOMAIN_STREAM_CHANNEL | CAP_DOMAIN_EXPRESS,
            None,
        );
        let ch = open_channel_for_fixture(&fix, 8008, 10_000, 32);

        let mut cfg = X402ServerConfig::new("vernam-underpay-test", fix.network, fix.server_recipient);
        cfg.current_epoch = 5;
        let server = X402McpServer::new(cfg);
        server
            .register_stream_channel(Arc::clone(&ch), fix.cert.clone())
            .unwrap();
        let exec_count = Arc::new(AtomicU64::new(0));
        let exec_ref = Arc::clone(&exec_count);
        server
            .register_tool(
                "expensive_tool",
                "Costs 500",
                500,
                Arc::new(move |_| {
                    exec_ref.fetch_add(1, Ordering::Relaxed);
                    Ok("ran".into())
                }),
            )
            .unwrap();

        let handle = server.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr_str = handle.local_addr().to_string();
        let req_body = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{\"name\":\"expensive_tool\",\"arguments\":{}}}";

        // 1. Stream underpayment (pays 499 instead of 500 with valid CW-MAC & binding tag).
        let r402_s = http_exchange(&addr_str, "POST", "/mcp", &[], req_body).unwrap();
        let chal_s = X402PaymentRequired::from_json(&r402_s.body).unwrap();
        let (tick, cw_r) = {
            let mut g = lock_recover(&ch);
            let t = g.emit_tick(5, 1, 499).unwrap();
            (t, g.cw_r())
        };
        let tag = compute_stream_quote_binding_tag(
            cw_r,
            8008,
            tick.seq,
            tick.cumulative_paid,
            tick.cw_tag,
            &chal_s.quote_id,
            &fix.cert.cert_id,
            &X402_NATIVE_VRNM_ASSET_ID,
            &chal_s.resource_path,
        );
        let under_stream = X402PaymentHeader::StreamTick(StreamTickPayment {
            channel_id: 8008,
            quote_id: chal_s.quote_id,
            tick,
            cert_id: fix.cert.cert_id,
            epoch: 5,
            quote_binding_tag: tag,
        })
        .to_header_value();
        let resp_s = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[(HEADER_X_PAYMENT, under_stream.as_str())],
            req_body,
        )
        .unwrap();
        assert_eq!(resp_s.status, 402);
        assert!(resp_s.body.contains("Underpayment"));
        assert_eq!(exec_count.load(Ordering::Relaxed), 0);

        // 2. Direct WOTS+ SignedTx underpayment (valid signature for 499 < 500).
        let r402_o = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[("X-PAYMENT-SCHEME", X402_SCHEME_OTS_V1)],
            req_body,
        )
        .unwrap();
        let chal_o = X402PaymentRequired::from_json(&r402_o.body).unwrap();
        let mut utx = UnsignedTx::express(
            fix.network,
            fix.agent_tree.address(),
            fix.server_recipient,
            499,
            0,
            1,
            0,
        );
        utx.payload_hash = compute_ots_quote_payload_hash(
            &chal_o.quote_id,
            &X402_NATIVE_VRNM_ASSET_ID,
            &chal_o.resource_path,
            fix.network.chain_id(),
        );
        let msg = utx.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
        let sig = fix
            .agent_tree
            .sign_leaf_raw(&fix.agent_seed, 0, TxDomain::Express, fix.network.chain_id(), &msg)
            .unwrap();
        let under_ots = X402PaymentHeader::DirectOts(DirectOtsPayment {
            quote_id: chal_o.quote_id,
            signed_tx: SignedTx {
                tx: utx,
                auth: TxAuthProof::OtsHash {
                    sender_pubkey: fix.agent_tree.public_key(),
                    sig,
                },
            },
            cert_id: Some(fix.cert.cert_id),
            capability_cert: None,
        })
        .to_header_value();
        let resp_o = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[(HEADER_X_PAYMENT, under_ots.as_str())],
            req_body,
        )
        .unwrap();
        assert_eq!(resp_o.status, 402);
        assert!(resp_o.body.contains("Underpayment"));
        assert_eq!(exec_count.load(Ordering::Relaxed), 0);

        handle.shutdown();
    }

    #[test]
    fn test_detached_payee_stream_channel_zero_shared_memory_over_tcp() {
        let fix = build_fixture(
            0x90,
            20_000,
            1_000,
            10_000,
            CAP_DOMAIN_STREAM_CHANNEL,
            None,
        );
        // Generate pre-shared pads cleanly outside both endpoints so client and server share ZERO Rust memory.
        let pads_vec: Vec<u128> = (1u128..=32).map(|i| (i * 0x1234_5678_9ABC_DEF1) % PRIME_P).collect();
        let payer_ch = ItStreamChannel::open_with_pre_shared_pads(
            9009,
            fix.cert.header,
            5,
            fix.cert.header.session_key_root,
            *fix.server_recipient.as_bytes(),
            10_000,
            5_000,
            ZeroizeU128Vec::new(pads_vec.clone()),
        )
        .unwrap();
        let detached = DetachedPayeeChannel::new(
            payer_ch.channel_id,
            payer_ch.delegation,
            payer_ch.payer_addr,
            payer_ch.payee_addr,
            payer_ch.deposit,
            payer_ch.payer_hash_anchor,
            payer_ch.cw_r(),
            ZeroizeU128Vec::new(pads_vec),
        )
        .unwrap();

        let mut cfg = X402ServerConfig::new("vernam-detached", fix.network, fix.server_recipient);
        cfg.current_epoch = 5;
        let server = X402McpServer::new(cfg);
        server
            .register_detached_stream_channel(detached, fix.cert.clone())
            .unwrap();
        server
            .register_tool(
                "remote_eval",
                "Zero shared-memory stream tool",
                125,
                Arc::new(|args| Ok(format!("detached-ok:{args}"))),
            )
            .unwrap();

        let handle = server.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr_str = handle.local_addr().to_string();

        let mut client =
            X402AgentClient::new(fix.network, fix.cert.clone(), fix.agent_seed, fix.agent_tree, 5)
                .unwrap();
        client
            .attach_stream_channel(Arc::new(Mutex::new(payer_ch)))
            .unwrap();

        for i in 1u64..=10 {
            let out = client
                .call_mcp_tool(&addr_str, i, "remote_eval", &format!("{{\"k\":{i}}}"))
                .unwrap();
            assert_eq!(out.status, 200);
            assert!(out.body.contains("detached-ok"));
            let rec = out.receipt.unwrap();
            assert!(server.verify_receipt(&rec));
            assert_eq!(rec.remaining_channel_balance, 10_000 - i * 125);
        }
        assert_eq!(server.settlement_stats(), (10, 1_250));

        handle.shutdown();
    }

    #[test]
    fn test_tampered_cw_mac_and_ots_signature_rejected_over_tcp() {
        let fix = build_fixture(
            0xA0,
            20_000,
            2_000,
            10_000,
            CAP_DOMAIN_STREAM_CHANNEL | CAP_DOMAIN_EXPRESS,
            None,
        );
        let ch = open_channel_for_fixture(&fix, 9101, 10_000, 32);

        let mut cfg = X402ServerConfig::new("vernam-tamper", fix.network, fix.server_recipient);
        cfg.current_epoch = 5;
        let server = X402McpServer::new(cfg);
        let ledger = Arc::new(InMemoryL1SettlementLedger::new());
        ledger.credit_native(*fix.agent_tree.address().as_bytes(), 10_000);
        server.set_ots_settlement_backend(ledger);
        server
            .register_stream_channel(Arc::clone(&ch), fix.cert.clone())
            .unwrap();
        let exec_count = Arc::new(AtomicU64::new(0));
        let exec_ref = Arc::clone(&exec_count);
        server
            .register_tool(
                "guarded",
                "Strict crypto check",
                200,
                Arc::new(move |_| {
                    exec_ref.fetch_add(1, Ordering::Relaxed);
                    Ok("ran".into())
                }),
            )
            .unwrap();

        let handle = server.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr_str = handle.local_addr().to_string();
        let req_body = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{\"name\":\"guarded\",\"arguments\":{}}}";

        let mut client =
            X402AgentClient::new(fix.network, fix.cert.clone(), fix.agent_seed, fix.agent_tree, 5)
                .unwrap();
        client.attach_stream_channel(Arc::clone(&ch)).unwrap();

        // 1. Flip 1 bit in CW-MAC tag -> MUST fail.
        let r402 = http_exchange(&addr_str, "POST", "/mcp", &[], req_body).unwrap();
        let chal = X402PaymentRequired::from_json(&r402.body).unwrap();
        let mut pay = client.pay_402_challenge(&chal, current_unix_secs()).unwrap();
        if let X402PaymentHeader::StreamTick(ref mut st) = pay {
            st.tick.cw_tag ^= 1;
        }
        let bad_hdr = pay.to_header_value();
        let resp = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[(HEADER_X_PAYMENT, bad_hdr.as_str())],
            req_body,
        )
        .unwrap();
        assert_eq!(resp.status, 402);
        assert_eq!(exec_count.load(Ordering::Relaxed), 0);

        // 2. Flip 1 bit in DirectOts WOTS+ signature -> MUST fail.
        let r402_o = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[("X-PAYMENT-SCHEME", X402_SCHEME_OTS_V1)],
            req_body,
        )
        .unwrap();
        let chal_o = X402PaymentRequired::from_json(&r402_o.body).unwrap();
        let mut pay_o = client.pay_402_challenge(&chal_o, current_unix_secs()).unwrap();
        if let X402PaymentHeader::DirectOts(ref mut d) = pay_o
            && let TxAuthProof::OtsHash { ref mut sig, .. } = d.signed_tx.auth
        {
            sig.wots_sig[0][0] ^= 0x01;
        }
        let bad_ots_hdr = pay_o.to_header_value();
        let resp_o = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[(HEADER_X_PAYMENT, bad_ots_hdr.as_str())],
            req_body,
        )
        .unwrap();
        assert_eq!(resp_o.status, 402);
        assert_eq!(exec_count.load(Ordering::Relaxed), 0);

        handle.shutdown();
    }

    #[test]
    fn test_malformed_http_and_json_dos_resilience() {
        let fix = build_fixture(0xB0, 10_000, 1_000, 5_000, CAP_DOMAIN_STREAM_CHANNEL, None);
        let cfg = X402ServerConfig::new("vernam-dos-test", fix.network, fix.server_recipient);
        let server = X402McpServer::new(cfg);
        server
            .register_resource("echo", "Free echo", 0, Arc::new(|b| Ok(b.to_string())))
            .unwrap();

        let handle = server.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr = handle.local_addr();

        // 1. Oversized Content-Length -> 413 Payload Too Large
        let r1 = raw_tcp_send(
            addr,
            b"POST /mcp HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Length: 999999999\r\n\r\n",
        );
        assert!(r1.starts_with("HTTP/1.1 413"));

        // 2. Transfer-Encoding request smuggling -> 400 Bad Request
        let r2 = raw_tcp_send(
            addr,
            b"POST /mcp HTTP/1.1\r\nHost: 127.0.0.1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
        );
        assert!(r2.starts_with("HTTP/1.1 400"));

        // 3. Duplicate Host header -> 400 Bad Request
        let r3 = raw_tcp_send(
            addr,
            b"GET /x402/catalog HTTP/1.1\r\nHost: 127.0.0.1\r\nHost: localhost\r\n\r\n",
        );
        assert!(r3.starts_with("HTTP/1.1 400"));

        // 4. Missing Host header on HTTP/1.1 -> 400 Bad Request
        let r4 = raw_tcp_send(addr, b"GET /x402/catalog HTTP/1.1\r\n\r\n");
        assert!(r4.starts_with("HTTP/1.1 400"));

        // 5. DNS-rebinding Host header -> 403 Forbidden
        let r5 = raw_tcp_send(
            addr,
            b"GET /x402/catalog HTTP/1.1\r\nHost: evil.attacker.example\r\n\r\n",
        );
        assert!(r5.starts_with("HTTP/1.1 403"));

        // 6. RFC 9112 space before ':' in header name -> 400 Bad Request
        let r6 = raw_tcp_send(
            addr,
            b"GET /x402/catalog HTTP/1.1\r\nHost: 127.0.0.1\r\nBad : val\r\n\r\n",
        );
        assert!(r6.starts_with("HTTP/1.1 400"));

        // 7. Path traversal -> 400 Bad Request
        let r7 = raw_tcp_send(
            addr,
            b"POST /x402/resource/../../etc/passwd HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Length: 2\r\n\r\n{}",
        );
        assert!(r7.starts_with("HTTP/1.1 400"));

        // 8. Deeply nested JSON DoS (depth > MAX_X402_JSON_DEPTH) -> 400 Bad Request
        let deep = format!("{}{}", "[".repeat(48), "]".repeat(48));
        let req_deep = format!(
            "POST /mcp HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Length: {}\r\n\r\n{deep}",
            deep.len()
        );
        let r8 = raw_tcp_send(addr, req_deep.as_bytes());
        assert!(r8.starts_with("HTTP/1.1 400"));

        // 9. Garbage non-UTF-8 bytes -> 400 Bad Request, zero panic
        let r9 = raw_tcp_send(
            addr,
            b"POST /mcp HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Length: 4\r\n\r\n\xff\xfe\xfd\xfc",
        );
        assert!(r9.starts_with("HTTP/1.1 400"));

        // 10. Server remains healthy immediately after DoS barrage
        let ok = http_exchange(&addr.to_string(), "GET", "/x402/catalog", &[], "").unwrap();
        assert_eq!(ok.status, 200);
        assert!(ok.body.contains("\"protocol\":\"x402-v2\""));

        handle.shutdown();
    }

    #[test]
    fn test_server_independently_rejects_over_cap_bypass_from_compromised_client() {
        let fix = build_fixture(
            0xC0,
            1_000, // total cap = 1000
            300,   // per-tx cap = 300
            1_000,
            CAP_DOMAIN_STREAM_CHANNEL,
            None,
        );
        let ch = open_channel_for_fixture(&fix, 9202, 1_000, 32);

        let mut cfg = X402ServerConfig::new("vernam-server-cap", fix.network, fix.server_recipient);
        cfg.current_epoch = 5;
        let server = X402McpServer::new(cfg);
        server
            .register_stream_channel(Arc::clone(&ch), fix.cert.clone())
            .unwrap();
        let exec_count = Arc::new(AtomicU64::new(0));
        let exec_ref = Arc::clone(&exec_count);
        server
            .register_tool(
                "high_cost",
                "Costs 350 > agent max_per_tx 300",
                350,
                Arc::new(move |_| {
                    exec_ref.fetch_add(1, Ordering::Relaxed);
                    Ok("should-never-run".into())
                }),
            )
            .unwrap();

        let handle = server.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr_str = handle.local_addr().to_string();
        let req_body = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{\"name\":\"high_cost\",\"arguments\":{}}}";

        // Even if a compromised host bypasses X402AgentClient and emits a valid 350-unit tick
        // directly from ItStreamChannel, X402McpServer independently enforces cert.max_per_tx!
        let r402 = http_exchange(&addr_str, "POST", "/mcp", &[], req_body).unwrap();
        let chal = X402PaymentRequired::from_json(&r402.body).unwrap();
        let (tick, cw_r) = {
            let mut g = lock_recover(&ch);
            let t = g.emit_tick(5, 1, 350).unwrap();
            (t, g.cw_r())
        };
        let tag = compute_stream_quote_binding_tag(
            cw_r,
            9202,
            tick.seq,
            tick.cumulative_paid,
            tick.cw_tag,
            &chal.quote_id,
            &fix.cert.cert_id,
            &X402_NATIVE_VRNM_ASSET_ID,
            &chal.resource_path,
        );
        let hdr = X402PaymentHeader::StreamTick(StreamTickPayment {
            channel_id: 9202,
            quote_id: chal.quote_id,
            tick,
            cert_id: fix.cert.cert_id,
            epoch: 5,
            quote_binding_tag: tag,
        })
        .to_header_value();

        let resp = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[(HEADER_X_PAYMENT, hdr.as_str())],
            req_body,
        )
        .unwrap();
        assert_eq!(resp.status, 402);
        assert!(resp.body.contains("PerTxCapExceeded"));
        assert_eq!(exec_count.load(Ordering::Relaxed), 0);

        handle.shutdown();
    }

    #[test]
    fn test_c01_direct_ots_fail_closed_and_rejects_zero_balance_ephemeral_key() {
        let fix = build_fixture(0xD1, 10_000, 2_000, 10_000, CAP_DOMAIN_EXPRESS, None);
        let mut cfg = X402ServerConfig::new("vernam-c01", fix.network, fix.server_recipient);
        cfg.current_epoch = 5;
        cfg.default_scheme = X402Scheme::VernamOtsV1;
        let server = X402McpServer::new(cfg);
        let exec_count = Arc::new(AtomicU64::new(0));
        let exec_ref = Arc::clone(&exec_count);
        server
            .register_tool(
                "paid_secret",
                "Paid tool",
                500,
                Arc::new(move |_| {
                    exec_ref.fetch_add(1, Ordering::Relaxed);
                    Ok("SECRET_RESULT".into())
                }),
            )
            .unwrap();

        let handle = server.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr_str = handle.local_addr().to_string();
        let req_body = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{\"name\":\"paid_secret\",\"arguments\":{}}}";

        // Build an unfunded ephemeral WOTS+ keypair with 0 VRNM balance.
        let eph_seed = OtsSecretSeed::from_master_seed(&[0x77; 32]);
        let eph_tree = OtsMerkleTree::from_seed(&eph_seed, eph_seed.derive_pub_seed(), 4).unwrap();

        let sign_ephemeral = |chal: &X402PaymentRequired, leaf: u32, nonce: u64| -> String {
            let mut utx = UnsignedTx::express(
                fix.network,
                eph_tree.address(),
                fix.server_recipient,
                chal.price_units,
                0,
                nonce,
                0,
            );
            utx.payload_hash = compute_ots_quote_payload_hash(
                &chal.quote_id,
                &X402_NATIVE_VRNM_ASSET_ID,
                &chal.resource_path,
                fix.network.chain_id(),
            );
            let msg = utx.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
            let sig = eph_tree
                .sign_leaf_raw(&eph_seed, leaf, TxDomain::Express, fix.network.chain_id(), &msg)
                .unwrap();
            X402PaymentHeader::DirectOts(DirectOtsPayment {
                quote_id: chal.quote_id,
                signed_tx: SignedTx {
                    tx: utx,
                    auth: TxAuthProof::OtsHash {
                        sender_pubkey: eph_tree.public_key(),
                        sig,
                    },
                },
                cert_id: None,
                capability_cert: None,
            })
            .to_header_value()
        };

        // 1. Without a DirectOtsSettlementBackend configured, server MUST fail closed!
        let r402_a = http_exchange(&addr_str, "POST", "/mcp", &[], req_body).unwrap();
        let chal_a = X402PaymentRequired::from_json(&r402_a.body).unwrap();
        let pay_a = sign_ephemeral(&chal_a, 0, 1);
        let resp_a = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[(HEADER_X_PAYMENT, pay_a.as_str())],
            req_body,
        )
        .unwrap();
        assert_eq!(resp_a.status, 402);
        assert!(resp_a.body.contains("SettlementBackendUnconfigured"));
        assert_eq!(exec_count.load(Ordering::Relaxed), 0);

        // 2. With InMemoryL1SettlementLedger attached, zero-balance ephemeral key MUST be rejected!
        let ledger = Arc::new(InMemoryL1SettlementLedger::new());
        server.set_ots_settlement_backend(Arc::clone(&ledger) as Arc<dyn DirectOtsSettlementBackend>);
        let resp_b = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[(HEADER_X_PAYMENT, pay_a.as_str())],
            req_body,
        )
        .unwrap();
        assert_eq!(resp_b.status, 402);
        assert!(resp_b.body.contains("InsufficientL1Balance"));
        assert_eq!(exec_count.load(Ordering::Relaxed), 0);
        assert_eq!(ledger.settled_tx_count(), 0);
        assert_eq!(server.settled_ots_txs().len(), 0);

        handle.shutdown();
    }

    #[test]
    fn test_h01_quote_scheme_binding_and_omitted_cert_id_cap_bypass_blocked() {
        // Owner grants agent ONLY stream lane (no CAP_DOMAIN_EXPRESS) and max_per_tx = 200.
        let fix = build_fixture(
            0xD2,
            1_000,
            200,
            1_000,
            CAP_DOMAIN_STREAM_CHANNEL,
            None,
        );
        let mut cfg = X402ServerConfig::new("vernam-h01", fix.network, fix.server_recipient);
        cfg.current_epoch = 5;
        cfg.default_scheme = X402Scheme::VernamStreamV1;
        let server = X402McpServer::new(cfg);
        let ledger = Arc::new(InMemoryL1SettlementLedger::new());
        ledger.credit_native(*fix.agent_tree.address().as_bytes(), 50_000);
        server.set_ots_settlement_backend(ledger);
        server.register_capability_cert(fix.cert.clone()).unwrap();

        let exec_count = Arc::new(AtomicU64::new(0));
        let exec_ref = Arc::clone(&exec_count);
        server
            .register_tool(
                "restricted_tool",
                "Costs 500 > agent max_per_tx=200",
                500,
                Arc::new(move |_| {
                    exec_ref.fetch_add(1, Ordering::Relaxed);
                    Ok("BYPASSED".into())
                }),
            )
            .unwrap();

        let handle = server.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr_str = handle.local_addr().to_string();
        let req_body = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{\"name\":\"restricted_tool\",\"arguments\":{}}}";

        let make_ots = |chal: &X402PaymentRequired, leaf: u32, nonce: u64, fake_inline: Option<AgentCapabilityCert>| -> String {
            let mut utx = UnsignedTx::express(
                fix.network,
                fix.agent_tree.address(),
                fix.server_recipient,
                chal.price_units,
                0,
                nonce,
                0,
            );
            utx.payload_hash = compute_ots_quote_payload_hash(
                &chal.quote_id,
                &X402_NATIVE_VRNM_ASSET_ID,
                &chal.resource_path,
                fix.network.chain_id(),
            );
            let msg = utx.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
            let sig = fix
                .agent_tree
                .sign_leaf_raw(&fix.agent_seed, leaf, TxDomain::Express, fix.network.chain_id(), &msg)
                .unwrap();
            X402PaymentHeader::DirectOts(DirectOtsPayment {
                quote_id: chal.quote_id,
                signed_tx: SignedTx {
                    tx: utx,
                    auth: TxAuthProof::OtsHash {
                        sender_pubkey: fix.agent_tree.public_key(),
                        sig,
                    },
                },
                cert_id: None,
                capability_cert: fake_inline,
            })
            .to_header_value()
        };

        // 1. Attack A (quote-scheme mismatch): quote is VernamStreamV1, attacker sends DirectOts!
        let r402_stream = http_exchange(&addr_str, "POST", "/mcp", &[], req_body).unwrap();
        let chal_stream = X402PaymentRequired::from_json(&r402_stream.body).unwrap();
        assert_eq!(chal_stream.scheme, X402Scheme::VernamStreamV1);
        let bad_scheme_pay = make_ots(&chal_stream, 0, 1, None);
        let resp_scheme = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[(HEADER_X_PAYMENT, bad_scheme_pay.as_str())],
            req_body,
        )
        .unwrap();
        assert_eq!(resp_scheme.status, 402);
        assert!(resp_scheme.body.contains("SchemeMismatch"));
        assert_eq!(exec_count.load(Ordering::Relaxed), 0);

        // 2. Attack B (omitting cert_id & capability_cert on DirectOts quote): server looks up
        // registered cert by sender_addr and enforces CAP_DOMAIN_EXPRESS / caps unconditionally!
        let r402_ots = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[("X-PAYMENT-SCHEME", X402_SCHEME_OTS_V1)],
            req_body,
        )
        .unwrap();
        let chal_ots = X402PaymentRequired::from_json(&r402_ots.body).unwrap();
        let omitted_cert_pay = make_ots(&chal_ots, 1, 2, None);
        let resp_omit = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[(HEADER_X_PAYMENT, omitted_cert_pay.as_str())],
            req_body,
        )
        .unwrap();
        assert_eq!(resp_omit.status, 402);
        assert!(resp_omit.body.contains("UnauthorizedDomain"));
        assert_eq!(exec_count.load(Ordering::Relaxed), 0);

        // 3. Attack C (forging a self-signed permissive inline cert for the same agent_pubkey):
        // server rejects unrecognized cert override for an already-registered agent!
        let rogue_owner_seed = OtsSecretSeed::from_master_seed(&[0xEE; 32]);
        let rogue_owner_tree =
            OtsMerkleTree::from_seed(&rogue_owner_seed, rogue_owner_seed.derive_pub_seed(), 4)
                .unwrap();
        let rogue_cert = AgentCapabilityCert::issue_signed(
            &rogue_owner_tree,
            &rogue_owner_seed,
            0,
            fix.agent_tree.public_key(),
            fix.network.chain_id(),
            0,
            1,
            100,
            1_000_000,
            1_000_000,
            1_000_000,
            CAP_DOMAIN_EXPRESS | CAP_DOMAIN_STREAM_CHANNEL,
            vec![*fix.server_recipient.as_bytes()],
            999,
        )
        .unwrap();
        let rogue_pay = make_ots(&chal_ots, 2, 3, Some(rogue_cert));
        let resp_rogue = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[(HEADER_X_PAYMENT, rogue_pay.as_str())],
            req_body,
        )
        .unwrap();
        assert_eq!(resp_rogue.status, 402);
        assert!(resp_rogue.body.contains("unrecognized cert_id rejected"));
        assert_eq!(exec_count.load(Ordering::Relaxed), 0);

        handle.shutdown();
    }

    #[test]
    fn test_h02_inline_cert_not_inserted_on_invalid_sig_or_unfunded_tx() {
        let fix = build_fixture(0xD3, 10_000, 2_000, 10_000, CAP_DOMAIN_EXPRESS, None);
        let mut cfg = X402ServerConfig::new("vernam-h02", fix.network, fix.server_recipient);
        cfg.current_epoch = 5;
        cfg.default_scheme = X402Scheme::VernamOtsV1;
        let server = X402McpServer::new(cfg);
        let ledger = Arc::new(InMemoryL1SettlementLedger::new());
        server.set_ots_settlement_backend(ledger);
        server
            .register_tool("paid", "Paid tool", 100, Arc::new(|_| Ok("ok".into())))
            .unwrap();

        let handle = server.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr_str = handle.local_addr().to_string();
        let req_body = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{\"name\":\"paid\",\"arguments\":{}}}";

        let r402 = http_exchange(&addr_str, "POST", "/mcp", &[], req_body).unwrap();
        let chal = X402PaymentRequired::from_json(&r402.body).unwrap();
        assert_eq!(server.registered_cert_count(), 0);

        // Flood 8 unique self-signed inline certs paired with tampered WOTS+ SignedTx signatures.
        for i in 0u8..8 {
            let attacker_fix = build_fixture(
                0xE0u8.wrapping_add(i.wrapping_mul(3)),
                10_000,
                2_000,
                10_000,
                CAP_DOMAIN_EXPRESS,
                Some(vec![*fix.server_recipient.as_bytes()]),
            );
            let mut utx = UnsignedTx::express(
                fix.network,
                attacker_fix.agent_tree.address(),
                fix.server_recipient,
                100,
                0,
                1,
                0,
            );
            utx.payload_hash = compute_ots_quote_payload_hash(
                &chal.quote_id,
                &X402_NATIVE_VRNM_ASSET_ID,
                &chal.resource_path,
                fix.network.chain_id(),
            );
            let msg = utx.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
            let mut sig = attacker_fix
                .agent_tree
                .sign_leaf_raw(
                    &attacker_fix.agent_seed,
                    0,
                    TxDomain::Express,
                    fix.network.chain_id(),
                    &msg,
                )
                .unwrap();
            sig.wots_sig[0][0] ^= 0xFF; // deliberately invalid signature!
            let pay = X402PaymentHeader::DirectOts(DirectOtsPayment {
                quote_id: chal.quote_id,
                signed_tx: SignedTx {
                    tx: utx,
                    auth: TxAuthProof::OtsHash {
                        sender_pubkey: attacker_fix.agent_tree.public_key(),
                        sig,
                    },
                },
                cert_id: Some(attacker_fix.cert.cert_id),
                capability_cert: Some(attacker_fix.cert),
            })
            .to_header_value();
            let resp = http_exchange(
                &addr_str,
                "POST",
                "/mcp",
                &[(HEADER_X_PAYMENT, pay.as_str())],
                req_body,
            )
            .unwrap();
            assert_eq!(resp.status, 402);
        }

        // H-02: Zero certs were retained from the invalid-signature flood!
        assert_eq!(server.registered_cert_count(), 0);
        handle.shutdown();
    }

    #[test]
    fn test_m01_fifo_quote_eviction_and_client_stream_rollback_no_bricking() {
        // 1. FIFO quote eviction: oldest quote is evicted when table is full, never newest.
        let fix = build_fixture(0xD4, 2_000, 500, 2_000, CAP_DOMAIN_STREAM_CHANNEL, None);
        let mut cfg = X402ServerConfig::new("vernam-m01", fix.network, fix.server_recipient);
        cfg.current_epoch = 5;
        cfg.quote_ttl_secs = 10;
        let server = X402McpServer::new(cfg);
        server.set_clock_override_unix(Some(1_700_000_000));
        {
            let mut st = lock_recover(&server.state);
            let first = st
                .issue_quote("/mcp/tools/a".into(), 100, X402_NATIVE_VRNM_ASSET_ID, None, None)
                .unwrap();
            for _ in 1..MAX_ACTIVE_QUOTES {
                let _ = st
                    .issue_quote("/mcp/tools/a".into(), 100, X402_NATIVE_VRNM_ASSET_ID, None, None)
                    .unwrap();
            }
            assert!(st.active_quotes.contains_key(&first.quote_id));
            let newest = st
                .issue_quote("/mcp/tools/a".into(), 100, X402_NATIVE_VRNM_ASSET_ID, None, None)
                .unwrap();
            assert_eq!(st.active_quotes.len(), MAX_ACTIVE_QUOTES);
            // Oldest quote was evicted (FIFO), newest quote MUST survive!
            assert!(!st.active_quotes.contains_key(&first.quote_id));
            assert!(st.active_quotes.contains_key(&newest.quote_id));
        }

        // 2. Client rollback on rejected/expired quote with price (300) > max_per_tx/2 (250):
        // previously permanently bricked the stream channel with PerTxCapExceeded!
        let ch = open_channel_for_fixture(&fix, 9404, 2_000, 32);
        let mut cfg2 = X402ServerConfig::new("vernam-m01-live", fix.network, fix.server_recipient);
        cfg2.current_epoch = 5;
        cfg2.quote_ttl_secs = 20;
        let server2 = X402McpServer::new(cfg2);
        server2.set_clock_override_unix(Some(1_700_000_000));
        server2
            .register_stream_channel(Arc::clone(&ch), fix.cert.clone())
            .unwrap();
        server2
            .register_tool("mid_price", "Costs 300 (> max_per_tx/2)", 300, Arc::new(|_| Ok("ok".into())))
            .unwrap();

        let handle = server2.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr_str = handle.local_addr().to_string();

        let mut client =
            X402AgentClient::new(fix.network, fix.cert.clone(), fix.agent_seed, fix.agent_tree, 5)
                .unwrap();
        client.set_clock_override_unix(Some(1_700_000_005));
        client.attach_stream_channel(Arc::clone(&ch)).unwrap();

        // Simulate quote 1 expiring/being evicted before second HTTP request reaches server.
        let req_body = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{\"name\":\"mid_price\",\"arguments\":{}}}";
        let r402_1 = http_exchange(&addr_str, "POST", "/mcp", &[], req_body).unwrap();
        let chal1 = X402PaymentRequired::from_json(&r402_1.body).unwrap();
        let pay1 = client.pay_402_challenge(&chal1, 1_700_000_005).unwrap();
        // Server advances past expiry and rejects pay1 -> client rolls back cleanly!
        server2.set_clock_override_unix(Some(1_700_000_050));
        let pay1_hdr = pay1.to_header_value();
        let rej = http_exchange(
            &addr_str,
            "POST",
            "/mcp",
            &[(HEADER_X_PAYMENT, pay1_hdr.as_str())],
            req_body,
        )
        .unwrap();
        assert_eq!(rej.status, 402);
        client.rollback_rejected_payment(&chal1, &pay1, Some(0), 300);
        // HIGH-21: Transmitted payment spend is NEVER rolled back on untrusted 402!
        assert_eq!(client.total_spent(), 300);

        // Now execute a normal call at t=1_700_000_050 -> client rebinds unconfirmed tick cleanly
        // with ZERO incremental double-charge, NO PerTxCapExceeded, channel stays 100% healthy!
        client.set_clock_override_unix(Some(1_700_000_050));
        let ok = client.call_mcp_tool(&addr_str, 2, "mid_price", "{}").unwrap();
        assert_eq!(ok.status, 200);
        let rec = ok.receipt.unwrap();
        assert_eq!(rec.paid_units, 300);
        assert_eq!(client.total_spent(), 300);
        assert_eq!(server2.settlement_stats(), (1, 300));

        // Follow-up call also succeeds cleanly.
        let ok2 = client.call_mcp_tool(&addr_str, 3, "mid_price", "{}").unwrap();
        assert_eq!(ok2.status, 200);
        assert_eq!(client.total_spent(), 600);
        assert_eq!(server2.settlement_stats(), (2, 600));

        handle.shutdown();
    }

    #[test]
    fn test_m02_client_challenge_binding_overall_deadline_host_and_per_ip_cap() {
        let fix = build_fixture(
            0xD5,
            10_000,
            1_000,
            10_000,
            CAP_DOMAIN_STREAM_CHANNEL | CAP_DOMAIN_EXPRESS,
            None,
        );
        let ch = open_channel_for_fixture(&fix, 9505, 5_000, 32);

        // 1. Strict validate_host_header rejects [::1]evil.com and malformed IPv6/ports.
        assert!(validate_host_header("[::1]:8080", None, &[]));
        assert!(validate_host_header("[::1]", None, &[]));
        assert!(!validate_host_header("[::1]evil.com", None, &[]));
        assert!(!validate_host_header("[::1]:notaport", None, &[]));
        assert!(!validate_host_header("::1:8080", None, &[]));

        // 2. HTTP/1.0 without Host header is rejected with 400 Bad Request, and per-IP cap sheds
        // connections above MAX_X402_CONNS_PER_IP immediately with 503.
        let cfg = X402ServerConfig::new("vernam-m02", fix.network, fix.server_recipient);
        let server = X402McpServer::new(cfg);
        let handle = server.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr = handle.local_addr();

        let r_http10 = raw_tcp_send(addr, b"GET /x402/catalog HTTP/1.0\r\n\r\n");
        assert!(r_http10.starts_with("HTTP/1.1 400"));
        let r_bad_v6 = raw_tcp_send(
            addr,
            b"GET /x402/catalog HTTP/1.1\r\nHost: [::1]evil.com\r\n\r\n",
        );
        assert!(r_bad_v6.starts_with("HTTP/1.1 403"));

        // Hold MAX_X402_CONNS_PER_IP idle connections open from 127.0.0.1; next must get 503 fast!
        let mut held = Vec::with_capacity(MAX_X402_CONNS_PER_IP);
        for _ in 0..MAX_X402_CONNS_PER_IP {
            held.push(TcpStream::connect(addr).unwrap());
        }
        // Give the accept loop a moment to register all 16 sockets.
        thread::sleep(Duration::from_millis(80));
        let r_503 = raw_tcp_send(addr, b"GET /x402/catalog HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n");
        assert!(r_503.starts_with("HTTP/1.1 503"), "expected 503, got: {r_503}");
        drop(held);
        handle.shutdown();

        // 3. Client challenge binding: malicious server returns a 402 with mismatched resource_path
        // or coerced scheme -> X402AgentClient rejects BEFORE signing or burning any pad/leaf!
        let evil_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let evil_addr = evil_listener.local_addr().unwrap();
        let bad_chal = X402PaymentRequired {
            version: X402_PROTOCOL_VERSION.to_string(),
            scheme: X402Scheme::VernamOtsV1, // coerced away from VernamStreamV1
            network: x402_network_id(fix.network).to_string(),
            asset_id_hex: X402_NATIVE_VRNM_ASSET_HEX.to_string(),
            price_units: 100,
            recipient_bech32m: fix.server_recipient.to_bech32m(fix.network),
            resource_path: "/mcp/tools/wrong_tool".to_string(),
            quote_id: [0x55; 16],
            expires_unix: current_unix_secs() + 120,
            crypto_suite_id: X402_CRYPTO_SUITE_WOTS_SHA3_256,
        };
        let bad_chal_json = bad_chal.to_json();
        let evil_thread = thread::spawn(move || {
            if let Ok((mut s, _)) = evil_listener.accept() {
                let mut tmp = [0u8; 1024];
                let _ = s.read(&mut tmp);
                write_http_response(
                    &mut s,
                    "402 Payment Required",
                    &[(HEADER_X_PAYMENT_REQUIRED, bad_chal_json.clone())],
                    &bad_chal_json,
                );
            }
        });
        let mut client =
            X402AgentClient::new(fix.network, fix.cert.clone(), fix.agent_seed, fix.agent_tree, 5)
                .unwrap();
        client.attach_stream_channel(Arc::clone(&ch)).unwrap();
        let mismatch_err = client
            .call_mcp_tool_with_scheme(
                &evil_addr.to_string(),
                1,
                "expected_tool",
                "{}",
                X402Scheme::VernamStreamV1,
            )
            .unwrap_err();
        assert!(matches!(mismatch_err, X402Error::ResourceMismatch { .. }));
        assert_eq!(client.total_spent(), 0);
        assert_eq!(client.next_leaf_index(), 0);
        let _ = evil_thread.join();

        // 4. Overall deadline in http_exchange_with_deadline defeats slow-trickle servers!
        let trickle_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let trickle_addr = trickle_listener.local_addr().unwrap();
        let trickle_thread = thread::spawn(move || {
            if let Ok((mut s, _)) = trickle_listener.accept() {
                let mut tmp = [0u8; 512];
                let _ = s.read(&mut tmp);
                for _ in 0..20 {
                    if s.write_all(b"H").is_err() {
                        break;
                    }
                    let _ = s.flush();
                    thread::sleep(Duration::from_millis(40));
                }
            }
        });
        let t0 = Instant::now();
        let trickle_res = http_exchange_with_deadline(
            &trickle_addr.to_string(),
            "GET",
            "/x402/catalog",
            &[],
            "",
            Duration::from_millis(200),
        );
        assert!(trickle_res.is_err());
        assert!(t0.elapsed() < Duration::from_secs(1));
        let _ = trickle_thread.join();
    }

    #[test]
    fn test_r14_c05_m05_self_transfer_blocked_and_fee_and_height_enforced() {
        let fix = build_fixture(
            0x88,
            5_000,
            1_000,
            2_000,
            CAP_DOMAIN_STREAM_CHANNEL | CAP_DOMAIN_EXPRESS,
            None,
        );
        let ledger = InMemoryL1SettlementLedger::new();
        let sender = fix.agent_tree.address();
        ledger.credit_native(*sender.as_bytes(), 1_000);

        // C-05: Self-transfer (sender == recipient) MUST be rejected, never inflating balance!
        let self_tx = UnsignedTx::express(fix.network, sender, sender, 500, 10, 1, 0);
        let self_msg = self_tx.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
        let self_sig = fix
            .agent_tree
            .sign_leaf_raw(
                &fix.agent_seed,
                0,
                TxDomain::Express,
                fix.network.chain_id(),
                &self_msg,
            )
            .unwrap();
        let signed_self = SignedTx {
            tx: self_tx,
            auth: TxAuthProof::OtsHash {
                sender_pubkey: fix.agent_tree.public_key(),
                sig: self_sig,
            },
        };
        assert!(matches!(
            ledger.settle_direct_ots([0x01; 16], X402_NATIVE_VRNM_ASSET_ID, 500, &signed_self, 100),
            Err(X402Error::UnauthorizedRecipient(_))
        ));
        assert_eq!(ledger.balance_of(sender.as_bytes(), &X402_NATIVE_VRNM_ASSET_ID), 1_000);

        // M-05: amount + fee exceeding available balance MUST fail!
        let high_fee_tx =
            UnsignedTx::express(fix.network, sender, fix.server_recipient, 950, 100, 1, 0);
        let hf_msg = high_fee_tx.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
        let hf_sig = fix
            .agent_tree
            .sign_leaf_raw(
                &fix.agent_seed,
                1,
                TxDomain::Express,
                fix.network.chain_id(),
                &hf_msg,
            )
            .unwrap();
        let signed_hf = SignedTx {
            tx: high_fee_tx,
            auth: TxAuthProof::OtsHash {
                sender_pubkey: fix.agent_tree.public_key(),
                sig: hf_sig,
            },
        };
        assert!(matches!(
            ledger.settle_direct_ots([0x02; 16], X402_NATIVE_VRNM_ASSET_ID, 950, &signed_hf, 100),
            Err(X402Error::InsufficientL1Balance { required: 1_050, available: 1_000, .. })
        ));

        // M-05: Valid amount (900) + fee (50) debits 950 from sender and credits 900 to recipient.
        let ok_tx =
            UnsignedTx::express(fix.network, sender, fix.server_recipient, 900, 50, 1, 0);
        let ok_msg = ok_tx.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
        let ok_sig = fix
            .agent_tree
            .sign_leaf_raw(
                &fix.agent_seed,
                2,
                TxDomain::Express,
                fix.network.chain_id(),
                &ok_msg,
            )
            .unwrap();
        let signed_ok = SignedTx {
            tx: ok_tx,
            auth: TxAuthProof::OtsHash {
                sender_pubkey: fix.agent_tree.public_key(),
                sig: ok_sig,
            },
        };
        ledger
            .settle_direct_ots([0x03; 16], X402_NATIVE_VRNM_ASSET_ID, 900, &signed_ok, 100)
            .unwrap();
        assert_eq!(ledger.balance_of(sender.as_bytes(), &X402_NATIVE_VRNM_ASSET_ID), 50);
        assert_eq!(
            ledger.balance_of(fix.server_recipient.as_bytes(), &X402_NATIVE_VRNM_ASSET_ID),
            900
        );

        // M-05: Server height setter enforces L1 expiry safety margin!
        let cfg = X402ServerConfig::new("h-test", fix.network, fix.server_recipient);
        let srv = X402McpServer::new(cfg);
        assert_eq!(srv.current_height(), 1);
        srv.set_current_height(500);
        assert_eq!(srv.current_height(), 500);
    }

    #[test]
    fn test_r14_h06_h07_h08_h09_m06_l06_cross_asset_json_500_cert_evict_and_detached_dispute() {
        // 1. H-07: 200 KiB JSON string parses in O(N) (< 1s even in debug builds!)
        let big_str = format!("{{\"payload\":\"{}\"}}", "A".repeat(200_000));
        let t0 = Instant::now();
        let parsed = JsonParser::parse(&big_str).expect("O(N) JSON parse");
        assert!(t0.elapsed() < Duration::from_secs(1));
        assert_eq!(
            parsed.as_obj().unwrap().get("payload").unwrap().as_str().unwrap().len(),
            200_000
        );

        // 2. H-06: Stream channel bound to worthless custom asset CANNOT pay native VRNM tool!
        let fix = build_fixture(
            0x89,
            5_000,
            1_000,
            2_000,
            CAP_DOMAIN_STREAM_CHANNEL | CAP_DOMAIN_EXPRESS,
            None,
        );
        let junk_asset = [0x99u8; 32];
        let pads: Vec<u128> = (1u128..=16)
            .map(|i| (i.wrapping_mul(0x1234_5678_9ABC_DEF1)) % PRIME_P)
            .collect();
        let payer_ch = ItStreamChannel::open_with_pre_shared_pads(
            9901,
            fix.cert.header,
            5,
            fix.cert.header.session_key_root,
            *fix.server_recipient.as_bytes(),
            2_000,
            500,
            ZeroizeU128Vec::new(pads.clone()),
        )
        .unwrap();
        let detached = DetachedPayeeChannel::new_for_asset(
            payer_ch.channel_id,
            junk_asset,
            payer_ch.delegation,
            payer_ch.payer_addr,
            payer_ch.payee_addr,
            payer_ch.deposit,
            payer_ch.payer_hash_anchor,
            payer_ch.cw_r(),
            ZeroizeU128Vec::new(pads),
        )
        .unwrap();
        let mut cfg = X402ServerConfig::new("asset-guard", fix.network, fix.server_recipient);
        cfg.current_epoch = 5;
        let server = X402McpServer::new(cfg);
        server
            .register_detached_stream_channel(detached, fix.cert.clone())
            .unwrap();
        server
            .register_tool("vrnm_tool", "VRNM priced", 100, Arc::new(|_| Ok("ok".into())))
            .unwrap();
        server
            .register_resource_with_asset(
                "fail500",
                "Fails with HTTP 500 after settlement",
                100,
                junk_asset,
                Arc::new(|_| Err("handler crashed".into())),
            )
            .unwrap();
        let handle = server.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr = handle.local_addr().to_string();

        let mut client =
            X402AgentClient::new(fix.network, fix.cert.clone(), fix.agent_seed, fix.agent_tree, 5)
                .unwrap();
        client.allow_asset(junk_asset);
        client.pin_server_receipt_auth_key(
            *fix.server_recipient.as_bytes(),
            server.receipt_auth_key_for_client(client.agent_address().as_bytes()),
        );
        let shared_payer = Arc::new(Mutex::new(payer_ch));
        client
            .attach_stream_channel_for_asset(Arc::clone(&shared_payer), junk_asset)
            .unwrap();

        // Client refuses to use junk_asset stream to pay native VRNM quote (ChannelNotFound for VRNM)
        let err = client
            .call_mcp_tool(&addr, 1, "vrnm_tool", "{}")
            .unwrap_err();
        assert!(matches!(err, X402Error::ChannelNotFound(_)));
        assert_eq!(client.total_spent(), 0);

        // 3. H-08: HTTP 500 after server settlement MUST NOT roll back client spend or brick channel!
        let err500 = client
            .call_paid_resource(&addr, "fail500", "{}", None)
            .unwrap_err();
        assert!(matches!(err500, X402Error::HttpError { status: 500, .. }));
        assert_eq!(client.total_spent(), 100);
        // Subsequent call on a healthy junk_asset resource MUST succeed cleanly (channel NOT bricked!)
        server
            .register_resource_with_asset(
                "ok_junk",
                "Healthy junk_asset resource",
                100,
                junk_asset,
                Arc::new(|_| Ok("delivered".into())),
            )
            .unwrap();
        let ok_res = client
            .call_paid_resource(&addr, "ok_junk", "{}", None)
            .expect("channel must remain healthy after post-settlement 500");
        assert_eq!(ok_res.status, 200);
        assert_eq!(client.total_spent(), 200);
        handle.shutdown();

        // 4. H-09: Unexpired unpinned cert with total_spent > 0 MUST NOT be evicted!
        {
            let mut g = lock_recover(&server.state);
            let mut active_cert = fix.cert.clone();
            active_cert.cert_id = [0xAA; 32];
            g.certs.insert(
                active_cert.cert_id,
                TrackedCertSpend {
                    cert: active_cert.clone(),
                    total_spent: 500,
                    epoch_spent: BTreeMap::new(),
                },
            );
            g.certs_fifo.push_back(active_cert.cert_id);
            // Fill remaining capacity up to MAX_REGISTERED_CERTS with pinned dummy certs
            let mut seq = 1u32;
            while g.certs.len() < MAX_REGISTERED_CERTS {
                let mut cid = [0u8; 32];
                cid[0..4].copy_from_slice(&seq.to_le_bytes());
                cid[31] = 0xEE;
                seq += 1;
                if g.certs.contains_key(&cid) {
                    continue;
                }
                let mut c = fix.cert.clone();
                c.cert_id = cid;
                g.certs.insert(
                    cid,
                    TrackedCertSpend {
                        cert: c,
                        total_spent: 0,
                        epoch_spent: BTreeMap::new(),
                    },
                );
                g.pinned_certs.insert(cid);
                g.certs_fifo.push_back(cid);
            }
            // Attempting to insert one more cert MUST fail closed rather than evicting active_cert!
            let mut extra = fix.cert.clone();
            extra.cert_id = [0xBB; 32];
            assert!(matches!(
                g.check_cert_cache_capacity(&extra.cert_id, 5),
                Err(X402Error::CapacityExceeded(_))
            ));
            assert!(matches!(
                g.insert_cert_bounded(extra, false, 5),
                Err(X402Error::CapacityExceeded(_))
            ));
            assert_eq!(g.certs.get(&[0xAA; 32]).unwrap().total_spent, 500);
        }

        // 5. M-06: DetachedPayeeChannel retains dispute evidence and exports valid ChannelDisputeProof!
        let pads2: Vec<u128> = (1u128..=16)
            .map(|i| (i.wrapping_mul(0x5555_6666_7777_8889)) % PRIME_P)
            .collect();
        let mut payer2 = ItStreamChannel::open_with_pre_shared_pads(
            9902,
            fix.cert.header,
            5,
            fix.cert.header.session_key_root,
            *fix.server_recipient.as_bytes(),
            2_000,
            500,
            ZeroizeU128Vec::new(pads2.clone()),
        )
        .unwrap();
        let mut det2 = DetachedPayeeChannel::new(
            payer2.channel_id,
            payer2.delegation,
            payer2.payer_addr,
            payer2.payee_addr,
            payer2.deposit,
            payer2.payer_hash_anchor,
            payer2.cw_r(),
            ZeroizeU128Vec::new(pads2),
        )
        .unwrap();
        let t1 = payer2.emit_tick(5, 1, 100).unwrap();
        det2.accept_tick(5, t1).unwrap();
        let t2 = payer2.emit_tick(5, 2, 250).unwrap();
        det2.accept_tick(5, t2).unwrap();
        payer2.initiate_unilateral_close(100, t1, 60).unwrap();
        let stale_claim = *payer2.pending_close().unwrap().0;
        let dispute = det2
            .export_dispute_proof(&stale_claim)
            .expect("detached payee must export valid dispute proof");
        assert_eq!(dispute.newer_seq, 2);
        assert_eq!(dispute.newer_cumulative, 250);
        assert_eq!(dispute.stale_cumulative, 100);

        // 6. L-06: verify_for_challenge rejects scheme mismatch or underpaid receipt!
        let fake_chal = X402PaymentRequired {
            version: X402_PROTOCOL_VERSION.to_string(),
            scheme: X402Scheme::VernamOtsV1,
            network: x402_network_id(fix.network).to_string(),
            asset_id_hex: X402_NATIVE_VRNM_ASSET_HEX.to_string(),
            price_units: 500,
            recipient_bech32m: fix.server_recipient.to_bech32m(fix.network),
            resource_path: "/x402/resource/ok_junk".to_string(),
            quote_id: ok_res.receipt.as_ref().unwrap().quote_id,
            expires_unix: current_unix_secs() + 120,
            crypto_suite_id: X402_CRYPTO_SUITE_WOTS_SHA3_256,
        };
        assert!(!ok_res.receipt.as_ref().unwrap().verify_for_challenge(
            &fake_chal,
            None,
            None,
            None
        ));
    }

    #[test]
    fn test_r15_high20_high21_med14_concurrent_ots_no_402_rollback_and_inline_cert_isolation() {
        use std::sync::Barrier;

        // 1. HIGH-20: Concurrent DirectOts settlements with distinct quotes MUST NOT bypass
        // max_per_epoch / max_spend_cap or lose spend updates under concurrent Phase 4 execution!
        struct SlowBarrierBackend {
            barrier: Arc<Barrier>,
            panic_mode: std::sync::atomic::AtomicBool,
        }
        impl DirectOtsSettlementBackend for SlowBarrierBackend {
            fn settle_direct_ots(
                &self,
                quote_id: [u8; 16],
                asset_id: [u8; 32],
                _required_amount: u64,
                signed_tx: &SignedTx,
                settled_unix: u64,
            ) -> Result<SettledOtsRecord, X402Error> {
                if self.panic_mode.load(std::sync::atomic::Ordering::SeqCst) {
                    panic!("simulated Phase 4 backend panic");
                }
                self.barrier.wait();
                Ok(SettledOtsRecord {
                    quote_id,
                    asset_id,
                    sender: *signed_tx.tx.sender.as_bytes(),
                    recipient: *signed_tx.tx.recipient.as_bytes(),
                    amount: signed_tx.tx.amount,
                    tx_nonce: signed_tx.tx.nonce,
                    signed_tx: signed_tx.clone(),
                    settled_unix,
                })
            }

            fn settled_tx_count(&self) -> usize {
                0
            }
        }

        // Cert cap = 200 per epoch & 200 total; price = 100 -> strictly AT MOST 2 of 4 concurrent
        // threads may enter Phase 4 and succeed!
        let fix = build_fixture(0xE8, 200, 100, 200, CAP_DOMAIN_EXPRESS, None);
        let server = Arc::new(X402McpServer::new(X402ServerConfig {
            server_name: "r15-conc".to_string(),
            server_version: "6.1".to_string(),
            network: fix.network,
            recipient_addr: fix.server_recipient,
            current_epoch: 5,
            current_height: 100,
            quote_ttl_secs: 300,
            default_scheme: X402Scheme::VernamOtsV1,
            allowed_hosts: vec![],
        }));
        server.set_clock_override_unix(Some(1_700_000_000));
        server.register_capability_cert(fix.cert.clone()).unwrap();
        let barrier = Arc::new(Barrier::new(2));
        let backend = Arc::new(SlowBarrierBackend {
            barrier: Arc::clone(&barrier),
            panic_mode: std::sync::atomic::AtomicBool::new(false),
        });
        server.set_ots_settlement_backend(Arc::clone(&backend) as Arc<dyn DirectOtsSettlementBackend>);
        server
            .register_resource("conc", "concurrent test", 100, Arc::new(|_| Ok("ok".into())))
            .unwrap();

        // Issue 4 distinct quotes and build 4 distinct valid DirectOts payments (leaves 0..4)
        let mut payments = Vec::new();
        for i in 0u32..4 {
            let q = {
                let mut g = lock_recover(&server.state);
                g.issue_quote(
                    "/x402/resource/conc".to_string(),
                    100,
                    X402_NATIVE_VRNM_ASSET_ID,
                    Some(X402Scheme::VernamOtsV1),
                    None,
                )
                .unwrap()
            };
            let mut utx = UnsignedTx::express(
                fix.network,
                fix.agent_tree.address(),
                fix.server_recipient,
                100,
                0,
                u64::from(i) + 1,
                0,
            );
            utx.payload_hash = compute_ots_quote_payload_hash(
                &q.quote_id,
                &X402_NATIVE_VRNM_ASSET_ID,
                "/x402/resource/conc",
                fix.network.chain_id(),
            );
            let msg = utx.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
            let sig = fix
                .agent_tree
                .sign_leaf_raw(&fix.agent_seed, i, TxDomain::Express, fix.network.chain_id(), &msg)
                .unwrap();
            payments.push(X402PaymentHeader::DirectOts(DirectOtsPayment {
                quote_id: q.quote_id,
                signed_tx: SignedTx {
                    tx: utx,
                    auth: TxAuthProof::OtsHash {
                        sender_pubkey: fix.agent_tree.public_key(),
                        sig,
                    },
                },
                cert_id: Some(fix.cert.cert_id),
                capability_cert: None,
            }));
        }

        let mut handles = Vec::new();
        for pay in payments {
            let srv = Arc::clone(&server);
            handles.push(std::thread::spawn(move || {
                verify_and_settle_payment_unlocked(
                    &srv.state,
                    "/x402/resource/conc",
                    100,
                    X402_NATIVE_VRNM_ASSET_ID,
                    pay,
                )
            }));
        }
        let mut ok_count = 0usize;
        let mut err_count = 0usize;
        for h in handles {
            match h.join().unwrap() {
                Ok(_) => ok_count += 1,
                Err(_) => err_count += 1,
            }
        }
        assert_eq!(ok_count, 2, "HIGH-20: strictly 2 of 4 concurrent DirectOts calls may succeed");
        assert_eq!(err_count, 2);
        {
            let g = lock_recover(&server.state);
            let tr = g.certs.get(&fix.cert.cert_id).unwrap();
            assert_eq!(tr.total_spent, 200, "HIGH-20: zero lost spend updates allowed");
            assert_eq!(tr.epoch_spent.get(&5).copied(), Some(200));
            assert!(g.in_flight_quotes.is_empty());
            assert!(g.in_flight_leaves.is_empty());
        }

        // HIGH-20 (Panic cleanup): A panicking Phase 4 backend MUST release in_flight_quotes,
        // in_flight_leaves, and reserved spend via RAII Drop guard!
        let fix_p = build_fixture(
            0xE9,
            500,
            100,
            500,
            CAP_DOMAIN_EXPRESS,
            Some(vec![*fix.server_recipient.as_bytes()]),
        );
        server.register_capability_cert(fix_p.cert.clone()).unwrap();
        backend
            .panic_mode
            .store(true, std::sync::atomic::Ordering::SeqCst);
        let qp = {
            let mut g = lock_recover(&server.state);
            g.issue_quote(
                "/x402/resource/conc".to_string(),
                100,
                X402_NATIVE_VRNM_ASSET_ID,
                Some(X402Scheme::VernamOtsV1),
                None,
            )
            .unwrap()
        };
        let mut utx_p = UnsignedTx::express(
            fix_p.network,
            fix_p.agent_tree.address(),
            fix.server_recipient,
            100,
            0,
            1,
            0,
        );
        utx_p.payload_hash = compute_ots_quote_payload_hash(
            &qp.quote_id,
            &X402_NATIVE_VRNM_ASSET_ID,
            "/x402/resource/conc",
            fix_p.network.chain_id(),
        );
        let msg_p = utx_p.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
        let sig_p = fix_p
            .agent_tree
            .sign_leaf_raw(
                &fix_p.agent_seed,
                0,
                TxDomain::Express,
                fix_p.network.chain_id(),
                &msg_p,
            )
            .unwrap();
        let pay_p = X402PaymentHeader::DirectOts(DirectOtsPayment {
            quote_id: qp.quote_id,
            signed_tx: SignedTx {
                tx: utx_p,
                auth: TxAuthProof::OtsHash {
                    sender_pubkey: fix_p.agent_tree.public_key(),
                    sig: sig_p,
                },
            },
            cert_id: Some(fix_p.cert.cert_id),
            capability_cert: None,
        });
        let srv_p = Arc::clone(&server);
        let panic_res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
            let _ = verify_and_settle_payment_unlocked(
                &srv_p.state,
                "/x402/resource/conc",
                100,
                X402_NATIVE_VRNM_ASSET_ID,
                pay_p,
            );
        }));
        assert!(panic_res.is_err());
        {
            let g = lock_recover(&server.state);
            assert!(g.in_flight_quotes.is_empty());
            assert!(g.in_flight_leaves.is_empty());
            assert_eq!(g.certs.get(&fix_p.cert.cert_id).unwrap().total_spent, 0);
        }

        // 2. HIGH-21: Client NEVER rolls back total_spent, epoch_spent, or next_tx_nonce on
        // untrusted HTTP 402 after transmitting a signed DirectOts payment!
        let fix_c = build_fixture(0xEA, 200, 100, 200, CAP_DOMAIN_EXPRESS, None);
        let mut client =
            X402AgentClient::new(fix_c.network, fix_c.cert.clone(), fix_c.agent_seed, fix_c.agent_tree, 5)
                .unwrap();
        client.set_clock_override_unix(Some(1_700_000_005));
        let make_ots_chal = |qbyte: u8| X402PaymentRequired {
            version: X402_PROTOCOL_VERSION.to_string(),
            scheme: X402Scheme::VernamOtsV1,
            network: x402_network_id(fix_c.network).to_string(),
            asset_id_hex: X402_NATIVE_VRNM_ASSET_HEX.to_string(),
            price_units: 100,
            recipient_bech32m: fix_c.server_recipient.to_bech32m(fix_c.network),
            resource_path: "/x402/resource/conc".to_string(),
            quote_id: [qbyte; 16],
            expires_unix: 1_700_000_120,
            crypto_suite_id: X402_CRYPTO_SUITE_WOTS_SHA3_256,
        };
        let c1 = make_ots_chal(1);
        let p1 = client.pay_402_challenge(&c1, 1_700_000_005).unwrap();
        client.rollback_rejected_payment(&c1, &p1, None, 100);
        assert_eq!(client.total_spent(), 100, "HIGH-21: DirectOts spend must NEVER roll back");
        let c2 = make_ots_chal(2);
        let p2 = client.pay_402_challenge(&c2, 1_700_000_005).unwrap();
        if let (X402PaymentHeader::DirectOts(d1), X402PaymentHeader::DirectOts(d2)) = (&p1, &p2) {
            assert_eq!(d2.signed_tx.tx.nonce, d1.signed_tx.tx.nonce + 1, "HIGH-21: nonce must NEVER roll back");
        }
        client.rollback_rejected_payment(&c2, &p2, None, 100);
        assert_eq!(client.total_spent(), 200);
        // Third attempt exceeds max_spend_cap=200 and MUST be blocked!
        let c3 = make_ots_chal(3);
        assert!(matches!(
            client.pay_402_challenge(&c3, 1_700_000_005),
            Err(X402Error::PerEpochCapExceeded { .. } | X402Error::TotalBudgetExceeded { .. })
        ));

        // 3. MED-14: Inline cert with `epoch_end = u64::MAX` MUST be rejected, AND exhausting all
        // MAX_INLINE_CERTS slots MUST NOT block operator-pinned cert registration!
        let mut g = lock_recover(&server.state);
        let mut inf_cert = fix.cert.clone();
        inf_cert.cert_id = [0x91; 32];
        inf_cert.header.epoch_end = u64::MAX;
        assert!(g.insert_cert_bounded(inf_cert, false, 5).is_err());

        // Fill MAX_INLINE_CERTS unpinned active-spend certs
        for i in 0..MAX_INLINE_CERTS {
            let mut c = fix.cert.clone();
            let mut cid = [0u8; 32];
            cid[0..4].copy_from_slice(&(i as u32).to_le_bytes());
            cid[31] = 0x77;
            c.cert_id = cid;
            c.header.epoch_end = 50;
            g.insert_cert_bounded(c, false, 5).unwrap();
            g.certs.get_mut(&cid).unwrap().total_spent = 1;
        }
        // Next unpinned inline cert MUST fail closed!
        let mut extra_inline = fix.cert.clone();
        extra_inline.cert_id = [0x88; 32];
        extra_inline.header.epoch_end = 50;
        assert!(matches!(
            g.insert_cert_bounded(extra_inline, false, 5),
            Err(X402Error::CapacityExceeded(_))
        ));
        // Operator-pinned cert MUST STILL SUCCEED despite full inline cache!
        let mut op_pinned = fix.cert.clone();
        op_pinned.cert_id = [0x99; 32];
        op_pinned.header.epoch_end = u64::MAX;
        g.insert_cert_bounded(op_pinned, true, 5)
            .expect("MED-14: full inline cache must NEVER block operator-pinned certs");
    }

    #[test]
    fn test_r17_med03_isolated_per_client_receipt_keys_prevent_forgery() {
        let fix_a = build_fixture(
            0xA1,
            50_000,
            10_000,
            50_000,
            CAP_DOMAIN_STREAM_CHANNEL | CAP_DOMAIN_EXPRESS,
            None,
        );
        let fix_b = build_fixture(
            0xB2,
            50_000,
            10_000,
            50_000,
            CAP_DOMAIN_STREAM_CHANNEL | CAP_DOMAIN_EXPRESS,
            None,
        );
        let mut cfg = X402ServerConfig::new("med03-srv", fix_a.network, fix_a.server_recipient);
        cfg.current_epoch = 5;
        let server = X402McpServer::new(cfg);
        server
            .register_resource("res_a", "Paid resource", 100, Arc::new(|_| Ok("ok".into())))
            .unwrap();
        let ch_a = open_channel_for_fixture(&fix_a, 7701, 5_000, 16);
        server
            .register_stream_channel(Arc::clone(&ch_a), fix_a.cert.clone())
            .unwrap();
        let handle = server.bind_and_spawn("127.0.0.1:0").unwrap();
        let addr = handle.local_addr().to_string();

        let client_a_addr = *fix_a.agent_tree.address().as_bytes();
        let client_b_addr = *fix_b.agent_tree.address().as_bytes();
        assert_ne!(client_a_addr, client_b_addr);

        let key_a = server.receipt_auth_key_for_client(&client_a_addr);
        let key_b = server.receipt_auth_key_for_client(&client_b_addr);
        let raw_global_key = lock_recover(&server.state).receipt_signing_key;

        // 1. Exported per-client keys MUST be isolated from raw global key AND from each other!
        assert_ne!(key_a, raw_global_key, "MED-03: must NEVER export raw global receipt_signing_key");
        assert_ne!(key_b, raw_global_key, "MED-03: must NEVER export raw global receipt_signing_key");
        assert_ne!(key_a, key_b, "MED-03: per-client derived receipt keys must be isolated");
        assert_eq!(
            key_a,
            X402PaymentReceipt::derive_client_receipt_key(&raw_global_key, &client_a_addr)
        );

        // 2. Client A pinning `key_a` completes a live paid call and verifies its receipt!
        let mut client_a = X402AgentClient::new(
            fix_a.network,
            fix_a.cert.clone(),
            fix_a.agent_seed,
            fix_a.agent_tree,
            5,
        )
        .unwrap();
        client_a.attach_stream_channel(ch_a).unwrap();
        client_a.pin_server_receipt_auth_key(*fix_a.server_recipient.as_bytes(), key_a);

        let outcome_a = client_a
            .call_paid_resource(&addr, "res_a", "{}", None)
            .expect("Client A with derived per-client key must verify server receipt");
        let receipt_a = outcome_a.receipt.expect("paid call returns receipt");
        let chal_a = outcome_a.challenge.expect("paid call returns challenge");

        assert!(server.verify_receipt(&receipt_a));
        assert!(server.verify_receipt_for_client(&receipt_a, &client_a_addr));
        assert!(
            !server.verify_receipt_for_client(&receipt_a, &client_b_addr),
            "MED-03: Client A receipt must NOT verify under Client B's derived key"
        );
        assert!(
            !receipt_a.verify_for_challenge(&chal_a, None, None, Some(&key_b)),
            "MED-03: Client A receipt must fail Client B's pinned verification key"
        );

        // 3. Adversarial forgery: Client A holding `key_a` tries to forge an unpaid receipt
        //    for itself (targeting `server.verify_receipt`) AND for Client B (targeting `key_b`).
        let forged_digest = X402PaymentReceipt::compute_digest(
            X402Scheme::VernamOtsV1,
            &[0xEE; 16],
            999_999,
            0,
            0,
            1_899_999_999,
        );
        let forged_receipt = X402PaymentReceipt {
            version: X402_PROTOCOL_VERSION.to_string(),
            scheme: X402Scheme::VernamOtsV1,
            quote_id: [0xEE; 16],
            paid_units: 999_999,
            remaining_channel_balance: 0,
            remaining_agent_cap: 0,
            settled_unix: 1_899_999_999,
            receipt_digest: forged_digest,
            // Attacker attempts to use exported `key_a` as `server_auth_tag` key:
            server_auth_tag: X402PaymentReceipt::compute_server_auth_tag(&key_a, &forged_digest),
            client_auth_tag: Some(X402PaymentReceipt::compute_client_auth_tag(
                &key_a,
                &forged_digest,
            )),
            channel_ack_tag: None,
        };
        assert!(
            !server.verify_receipt(&forged_receipt),
            "MED-03: Client A MUST NEVER forge a receipt accepted by server.verify_receipt"
        );
        assert!(
            !server.verify_receipt_for_client(&forged_receipt, &client_a_addr),
            "MED-03: forged receipt without private server_auth_tag must fail verify_receipt_for_client"
        );
        let mut fake_chal_b = chal_a;
        fake_chal_b.scheme = X402Scheme::VernamOtsV1;
        fake_chal_b.quote_id = [0xEE; 16];
        assert!(
            !forged_receipt.verify_for_challenge(&fake_chal_b, None, None, Some(&key_b)),
            "MED-03: Client A MUST NEVER forge a receipt verifiable by Client B"
        );

        handle.shutdown();
    }
}
