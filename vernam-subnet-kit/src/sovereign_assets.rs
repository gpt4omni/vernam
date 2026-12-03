//! Universal Sovereign Assets (`VernamAsset`): Lattice-Free Post-Quantum Native Tokens
//! without Smart-Contract Bugs (`std`-only, zero external crates, zero `unsafe`).
//!
//! Enables any human or AI agent to permissionlessly deploy, transfer, mint, burn, cap-delegate,
//! and stream-settle custom post-quantum assets on Vernam with:
//! - Deterministic permissionless [`AssetId`] derivation via `SHA3-256("VRNM-ASSET-V1" || ...)`.
//! - Strictly immutable creation-time [`AssetControls`] so every user and AI agent can
//!   cryptographically verify whether an asset is 100% trustless/immutable or issuer-managed.
//! - Canonical bounded binary serialization (zero trailing bytes) and deterministic JSON
//!   export/import.
//! - WOTS+/OTS-authenticated [`MultiAssetLedger`] enforcing exact per-asset supply conservation
//!   (`circulating + stream_escrow + backing_locked + burned == minted <= cap`), zero cross-asset
//!   bleed, anti-replay nonces + spent-leaf tracking, `AgentCapabilityCert`-compatible
//!   asset-scoped AI agent spending caps ([`AssetAgentCap`]), and native multi-asset
//!   [`vernam_rs::it_stream_channel::ItStreamChannel`] settlement hooks.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;

use vernam_rs::address::VernamAddress;
use vernam_rs::agent_capability::{
    AgentCapabilityCert, CAP_DOMAIN_EXPRESS, CAP_DOMAIN_STREAM_CHANNEL, SessionDelegationHeader,
};
use vernam_rs::ct_hardening::ct_eq_bytes;
use vernam_rs::it_stream_channel::ChannelSettlement;
use vernam_rs::keccak::{Sha3_256, ct_eq_32};
use vernam_rs::ots_sig::{
    OtsError, OtsMerkleTree, OtsPublicKey, OtsSecretSeed, OtsSignature, SpentLeafRegistry,
    TxDomain, verify_ots_signature,
};

/// Canonical version byte for [`AssetManifest`].
pub const ASSET_MANIFEST_VERSION: u8 = 1;

/// Strict upper bound on canonical binary [`AssetManifest`] byte length.
pub const MAX_ASSET_MANIFEST_BYTES: usize = 4_096;

/// Strict upper bound on JSON-encoded [`AssetManifest`] byte length.
pub const MAX_ASSET_JSON_BYTES: usize = 8_192;

/// Maximum length in bytes of an asset ticker symbol.
pub const MAX_ASSET_SYMBOL_LEN: usize = 16;

/// Maximum length in bytes of an asset human-readable name.
pub const MAX_ASSET_NAME_LEN: usize = 64;

/// Maximum allowed decimal places (matches 10^18 precision ceiling).
pub const MAX_ASSET_DECIMALS: u8 = 18;

/// Maximum allowed transfer burn rate in basis points (`10_000 = 100%`).
pub const MAX_BURN_BPS: u16 = 10_000;

/// Maximum allowed recipient whitelist entries in an [`AssetAgentCap`].
pub const MAX_CAP_ALLOWED_RECIPIENTS: usize = 256;

/// Domain tag for deterministic [`AssetId`] derivation.
const ASSET_ID_DOMAIN_V1: &[u8] = b"VRNM-ASSET-V1";

/// Domain tag for canonical [`AssetManifest`] hashing.
const ASSET_MANIFEST_HASH_DOMAIN_V1: &[u8] = b"VRNM-ASSET-MANIFEST-V1";

/// Domain tag for WOTS+ signing of [`SignedAssetOp`].
const ASSET_OP_SIGN_DOMAIN_V1: &[u8] = b"VRNM-ASSET-OP-V1";

/// Domain tag for deterministic [`AssetAgentCap`] ID derivation.
const ASSET_CAP_ID_DOMAIN_V1: &[u8] = b"VRNM-ASSET-CAP-V1";

/// Domain tag for WOTS+ owner signature binding an [`AgentCapabilityCert`] to a single [`AssetId`].
const ASSET_CERT_BIND_DOMAIN_V1: &[u8] = b"VRNM-ASSET-CERT-BIND-V1";

/// Domain tag for WOTS+ payer signature authorizing multi-asset stream channel escrow open.
const ASSET_STREAM_OPEN_DOMAIN_V1: &[u8] = b"VRNM-ASSET-STREAM-OPEN-V1";

/// Domain tag for dual WOTS+ payer+payee signature authorizing multi-asset stream settlement.
const ASSET_STREAM_CLOSE_DOMAIN_V1: &[u8] = b"VRNM-ASSET-STREAM-CLOSE-V1";

/// Domain tag for scoped multi-asset stream escrow key derivation (`M-02`).
const ASSET_STREAM_KEY_DOMAIN_V1: &[u8] = b"VRNM-STREAM-KEY-V1";

/// Domain tag for payer-signed multi-asset stream checkpoint (`H-01`).
const ASSET_STREAM_CKPT_DOMAIN_V1: &[u8] = b"VRNM-ASSET-STREAM-CKPT-V1";

/// Domain tag for unilateral multi-asset stream close claim (`H-01`).
const ASSET_STREAM_UNILAT_DOMAIN_V1: &[u8] = b"VRNM-ASSET-STREAM-UNILAT-V1";

/// Magic prefix for canonical binary [`AssetManifest`] encoding.
const ASSET_MANIFEST_MAGIC: &[u8; 4] = b"VAST";

// ============================================================================
// Errors
// ============================================================================

/// Errors returned by sovereign asset manifest validation, serialization, and ledger execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SovereignAssetError {
    InvalidManifest(String),
    InvalidEncoding(String),
    TrailingBytes { remaining: usize },
    SizeLimitExceeded { actual: usize, max: usize },
    InvalidJson(String),
    InvalidHex(String),
    AssetAlreadyExists(AssetId),
    AssetNotFound(AssetId),
    InvalidSignature(String),
    ChainIdMismatch { expected: u64, got: u64 },
    InvalidNonce { expected: u64, got: u64 },
    ReplayDetected(String),
    Unauthorized(String),
    InsufficientBalance { asset_id: AssetId, have: u64, need: u64 },
    SupplyCapExceeded { asset_id: AssetId, attempted: u64, cap: u64 },
    AssetPaused(AssetId),
    NotAllowlisted { asset_id: AssetId, account: VernamAddress },
    ArithmeticOverflow(&'static str),
    InvalidAmount(&'static str),
    PolicyViolation(String),
    CapNotFound([u8; 32]),
    CapViolation(String),
    StreamEscrowError(String),
    ConservationViolation(String),
}

impl fmt::Display for SovereignAssetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidManifest(msg) => write!(f, "invalid asset manifest: {msg}"),
            Self::InvalidEncoding(msg) => write!(f, "invalid canonical encoding: {msg}"),
            Self::TrailingBytes { remaining } => {
                write!(f, "unexpected {remaining} trailing byte(s) after canonical payload")
            }
            Self::SizeLimitExceeded { actual, max } => {
                write!(f, "payload size {actual} exceeds strict limit {max}")
            }
            Self::InvalidJson(msg) => write!(f, "invalid asset JSON: {msg}"),
            Self::InvalidHex(msg) => write!(f, "invalid hex: {msg}"),
            Self::AssetAlreadyExists(id) => write!(f, "asset already exists: {id}"),
            Self::AssetNotFound(id) => write!(f, "asset not found: {id}"),
            Self::InvalidSignature(msg) => write!(f, "invalid OTS signature: {msg}"),
            Self::ChainIdMismatch { expected, got } => {
                write!(f, "chain_id mismatch: expected {expected}, got {got}")
            }
            Self::InvalidNonce { expected, got } => {
                write!(f, "nonce mismatch: expected {expected}, got {got}")
            }
            Self::ReplayDetected(msg) => write!(f, "replay detected: {msg}"),
            Self::Unauthorized(msg) => write!(f, "unauthorized asset operation: {msg}"),
            Self::InsufficientBalance {
                asset_id,
                have,
                need,
            } => write!(
                f,
                "insufficient balance for asset {asset_id}: have {have}, need {need}"
            ),
            Self::SupplyCapExceeded {
                asset_id,
                attempted,
                cap,
            } => write!(
                f,
                "supply cap exceeded for asset {asset_id}: attempted {attempted} > cap {cap}"
            ),
            Self::AssetPaused(id) => write!(f, "asset {id} is currently paused"),
            Self::NotAllowlisted { asset_id, account } => {
                write!(f, "account {account} is not allowlisted for asset {asset_id}")
            }
            Self::ArithmeticOverflow(ctx) => write!(f, "checked arithmetic overflow in {ctx}"),
            Self::InvalidAmount(ctx) => write!(f, "invalid amount: {ctx}"),
            Self::PolicyViolation(msg) => write!(f, "asset policy violation: {msg}"),
            Self::CapNotFound(id) => {
                write!(f, "agent capability cap not found: {}", encode_hex_32(id))
            }
            Self::CapViolation(msg) => write!(f, "agent capability cap violation: {msg}"),
            Self::StreamEscrowError(msg) => write!(f, "multi-asset stream escrow error: {msg}"),
            Self::ConservationViolation(msg) => write!(f, "supply conservation violation: {msg}"),
        }
    }
}

impl Error for SovereignAssetError {}

impl From<OtsError> for SovereignAssetError {
    fn from(e: OtsError) -> Self {
        Self::InvalidSignature(e.to_string())
    }
}

// ============================================================================
// Hex & Constant-Time Helpers
// ============================================================================

pub(crate) fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0F) as usize] as char);
    }
    out
}

pub(crate) fn encode_hex_32(bytes: &[u8; 32]) -> String {
    encode_hex(bytes)
}

#[inline]
fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

pub(crate) fn decode_hex(s: &str, max_bytes: usize) -> Result<Vec<u8>, SovereignAssetError> {
    let hex = s
        .strip_prefix("0x")
        .or_else(|| s.strip_prefix("0X"))
        .unwrap_or(s);
    if !hex.len().is_multiple_of(2) {
        return Err(SovereignAssetError::InvalidHex(
            "odd hex string length".into(),
        ));
    }
    let byte_len = hex.len() / 2;
    if byte_len > max_bytes {
        return Err(SovereignAssetError::SizeLimitExceeded {
            actual: byte_len,
            max: max_bytes,
        });
    }
    let raw = hex.as_bytes();
    let mut out = Vec::with_capacity(byte_len);
    for i in 0..byte_len {
        let hi = hex_nibble(raw[i * 2])
            .ok_or_else(|| SovereignAssetError::InvalidHex("non-hex digit".into()))?;
        let lo = hex_nibble(raw[i * 2 + 1])
            .ok_or_else(|| SovereignAssetError::InvalidHex("non-hex digit".into()))?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

pub(crate) fn decode_hex_32(s: &str) -> Result<[u8; 32], SovereignAssetError> {
    let bytes = decode_hex(s, 32)?;
    if bytes.len() != 32 {
        return Err(SovereignAssetError::InvalidHex(format!(
            "expected 32 bytes (64 hex chars), got {} bytes",
            bytes.len()
        )));
    }
    let mut arr = [0u8; 32];
    arr.copy_from_slice(&bytes);
    Ok(arr)
}

pub(crate) fn is_safe_ascii_name(s: &str, min_len: usize, max_len: usize) -> bool {
    let len = s.len();
    if len < min_len || len > max_len {
        return false;
    }
    s.bytes().all(|b| (0x20..=0x7E).contains(&b))
}

pub(crate) fn is_safe_symbol(s: &str) -> bool {
    let len = s.len();
    if len == 0 || len > MAX_ASSET_SYMBOL_LEN {
        return false;
    }
    s.bytes()
        .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_' || b == b'-')
}

// ============================================================================
// Minimal Strict Zero-Dependency Canonical JSON Codec (shared with sovereign_subnet)
// ============================================================================

pub(crate) mod tiny_json {
    use std::collections::BTreeMap;

    const MAX_JSON_DEPTH: usize = 16;

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub(crate) enum JsonValue {
        Null,
        Bool(bool),
        U64(u64),
        Str(String),
        Object(BTreeMap<String, JsonValue>),
    }

    impl JsonValue {
        pub(crate) fn as_object(&self) -> Result<&BTreeMap<String, JsonValue>, String> {
            match self {
                Self::Object(map) => Ok(map),
                _ => Err("expected JSON object".into()),
            }
        }

        pub(crate) fn as_str(&self) -> Result<&str, String> {
            match self {
                Self::Str(s) => Ok(s.as_str()),
                _ => Err("expected JSON string".into()),
            }
        }

        pub(crate) fn as_u64(&self) -> Result<u64, String> {
            match self {
                Self::U64(v) => Ok(*v),
                _ => Err("expected JSON unsigned integer".into()),
            }
        }

        pub(crate) fn as_bool(&self) -> Result<bool, String> {
            match self {
                Self::Bool(b) => Ok(*b),
                _ => Err("expected JSON boolean".into()),
            }
        }
    }

    pub(crate) fn escape_json_string(s: &str) -> String {
        let mut out = String::with_capacity(s.len() + 2);
        out.push('"');
        for ch in s.chars() {
            match ch {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\t' => out.push_str("\\t"),
                c if (c as u32) < 0x20 => {
                    out.push_str(&format!("\\u{:04x}", c as u32));
                }
                c => out.push(c),
            }
        }
        out.push('"');
        out
    }

    pub(crate) fn parse_strict_json(input: &str, max_bytes: usize) -> Result<JsonValue, String> {
        if input.len() > max_bytes {
            return Err(format!(
                "JSON length {} exceeds strict limit {}",
                input.len(),
                max_bytes
            ));
        }
        let mut p = Parser {
            bytes: input.as_bytes(),
            pos: 0,
            depth: 0,
        };
        let val = p.parse_value()?;
        p.skip_ws();
        if p.pos != p.bytes.len() {
            return Err(format!(
                "unexpected trailing JSON content at byte offset {}",
                p.pos
            ));
        }
        Ok(val)
    }

    pub(crate) fn require_exact_keys(
        obj: &BTreeMap<String, JsonValue>,
        allowed: &[&str],
    ) -> Result<(), String> {
        for k in obj.keys() {
            if !allowed.iter().any(|a| *a == k.as_str()) {
                return Err(format!("unexpected JSON field '{k}'"));
            }
        }
        for &req in allowed {
            if !obj.contains_key(req) {
                return Err(format!("missing required JSON field '{req}'"));
            }
        }
        Ok(())
    }

    struct Parser<'a> {
        bytes: &'a [u8],
        pos: usize,
        depth: usize,
    }

    impl<'a> Parser<'a> {
        fn skip_ws(&mut self) {
            while self.pos < self.bytes.len() {
                match self.bytes[self.pos] {
                    b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                    _ => break,
                }
            }
        }

        fn peek(&self) -> Option<u8> {
            self.bytes.get(self.pos).copied()
        }

        fn parse_value(&mut self) -> Result<JsonValue, String> {
            self.skip_ws();
            let b = self
                .peek()
                .ok_or_else(|| "unexpected end of JSON input".to_string())?;
            match b {
                b'{' => self.parse_object(),
                b'"' => self.parse_string().map(JsonValue::Str),
                b't' => self.expect_literal(b"true", JsonValue::Bool(true)),
                b'f' => self.expect_literal(b"false", JsonValue::Bool(false)),
                b'n' => self.expect_literal(b"null", JsonValue::Null),
                b'0'..=b'9' => self.parse_u64().map(JsonValue::U64),
                _ => Err(format!("unexpected JSON token at offset {}", self.pos)),
            }
        }

        fn expect_literal(&mut self, lit: &[u8], val: JsonValue) -> Result<JsonValue, String> {
            if self.bytes[self.pos..].starts_with(lit) {
                self.pos += lit.len();
                Ok(val)
            } else {
                Err(format!("invalid JSON literal at offset {}", self.pos))
            }
        }

        fn parse_u64(&mut self) -> Result<u64, String> {
            let start = self.pos;
            if self.peek() == Some(b'0') {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err("leading zero not permitted in JSON integer".into());
                }
                return Ok(0);
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
            let slice = core::str::from_utf8(&self.bytes[start..self.pos])
                .map_err(|_| "invalid UTF-8 in integer".to_string())?;
            slice
                .parse::<u64>()
                .map_err(|_| format!("u64 overflow or malformed integer '{slice}'"))
        }

        fn parse_string(&mut self) -> Result<String, String> {
            if self.peek() != Some(b'"') {
                return Err("expected opening quote".into());
            }
            self.pos += 1;
            let mut out = String::new();
            while self.pos < self.bytes.len() {
                let b = self.bytes[self.pos];
                self.pos += 1;
                match b {
                    b'"' => return Ok(out),
                    b'\\' => {
                        let esc = *self
                            .bytes
                            .get(self.pos)
                            .ok_or_else(|| "unterminated JSON escape".to_string())?;
                        self.pos += 1;
                        match esc {
                            b'"' => out.push('"'),
                            b'\\' => out.push('\\'),
                            b'/' => out.push('/'),
                            b'n' => out.push('\n'),
                            b'r' => out.push('\r'),
                            b't' => out.push('\t'),
                            _ => return Err(format!("unsupported JSON escape '\\{}'", esc as char)),
                        }
                    }
                    0x00..=0x1F => {
                        return Err("unescaped control character in JSON string".into());
                    }
                    _ => {
                        if b < 0x80 {
                            out.push(b as char);
                        } else {
                            return Err("non-ASCII byte in canonical JSON string".into());
                        }
                    }
                }
            }
            Err("unterminated JSON string".into())
        }

        fn parse_object(&mut self) -> Result<JsonValue, String> {
            self.depth += 1;
            if self.depth > MAX_JSON_DEPTH {
                return Err("JSON nesting depth limit exceeded".into());
            }
            self.pos += 1; // skip '{'
            let mut map = BTreeMap::new();
            self.skip_ws();
            if self.peek() == Some(b'}') {
                self.pos += 1;
                self.depth -= 1;
                return Ok(JsonValue::Object(map));
            }
            loop {
                self.skip_ws();
                let key = self.parse_string()?;
                self.skip_ws();
                if self.peek() != Some(b':') {
                    return Err(format!("expected ':' after key '{key}'"));
                }
                self.pos += 1;
                let val = self.parse_value()?;
                if map.insert(key.clone(), val).is_some() {
                    return Err(format!("duplicate JSON key '{key}'"));
                }
                self.skip_ws();
                match self.peek() {
                    Some(b',') => {
                        self.pos += 1;
                    }
                    Some(b'}') => {
                        self.pos += 1;
                        self.depth -= 1;
                        return Ok(JsonValue::Object(map));
                    }
                    _ => return Err("expected ',' or '}' in JSON object".into()),
                }
            }
        }
    }
}

// ============================================================================
// Binary Cursor Reader/Writer Helpers (zero trailing bytes, strict bounds)
// ============================================================================

pub(crate) struct ByteReader<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> ByteReader<'a> {
    pub(crate) fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    pub(crate) fn remaining(&self) -> usize {
        self.data.len().saturating_sub(self.pos)
    }

    pub(crate) fn finish(self) -> Result<(), SovereignAssetError> {
        let rem = self.remaining();
        if rem != 0 {
            return Err(SovereignAssetError::TrailingBytes { remaining: rem });
        }
        Ok(())
    }

    pub(crate) fn read_exact(&mut self, len: usize) -> Result<&'a [u8], SovereignAssetError> {
        let end = self
            .pos
            .checked_add(len)
            .ok_or(SovereignAssetError::ArithmeticOverflow("ByteReader::read_exact"))?;
        if end > self.data.len() {
            return Err(SovereignAssetError::InvalidEncoding(format!(
                "unexpected EOF: need {len} byte(s), only {} remaining",
                self.remaining()
            )));
        }
        let slice = &self.data[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    pub(crate) fn read_u8(&mut self) -> Result<u8, SovereignAssetError> {
        Ok(self.read_exact(1)?[0])
    }

    pub(crate) fn read_bool(&mut self) -> Result<bool, SovereignAssetError> {
        match self.read_u8()? {
            0 => Ok(false),
            1 => Ok(true),
            v => Err(SovereignAssetError::InvalidEncoding(format!(
                "non-canonical boolean byte {v}"
            ))),
        }
    }

    pub(crate) fn read_u16(&mut self) -> Result<u16, SovereignAssetError> {
        let b = self.read_exact(2)?;
        Ok(u16::from_le_bytes([b[0], b[1]]))
    }

    pub(crate) fn read_u32(&mut self) -> Result<u32, SovereignAssetError> {
        let b = self.read_exact(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    pub(crate) fn read_u64(&mut self) -> Result<u64, SovereignAssetError> {
        let b = self.read_exact(8)?;
        let mut arr = [0u8; 8];
        arr.copy_from_slice(b);
        Ok(u64::from_le_bytes(arr))
    }

    pub(crate) fn read_bytes32(&mut self) -> Result<[u8; 32], SovereignAssetError> {
        let b = self.read_exact(32)?;
        let mut arr = [0u8; 32];
        arr.copy_from_slice(b);
        Ok(arr)
    }

    pub(crate) fn read_string(&mut self, max_len: usize) -> Result<String, SovereignAssetError> {
        let len = self.read_u16()? as usize;
        if len > max_len {
            return Err(SovereignAssetError::SizeLimitExceeded {
                actual: len,
                max: max_len,
            });
        }
        let raw = self.read_exact(len)?;
        let s = core::str::from_utf8(raw)
            .map_err(|_| SovereignAssetError::InvalidEncoding("invalid UTF-8 string".into()))?;
        Ok(s.to_owned())
    }
}

pub(crate) fn write_len_prefixed_str(
    out: &mut Vec<u8>,
    s: &str,
    max_len: usize,
) -> Result<(), SovereignAssetError> {
    if s.len() > max_len || s.len() > u16::MAX as usize {
        return Err(SovereignAssetError::SizeLimitExceeded {
            actual: s.len(),
            max: max_len,
        });
    }
    out.extend_from_slice(&(s.len() as u16).to_le_bytes());
    out.extend_from_slice(s.as_bytes());
    Ok(())
}

// ============================================================================
// Core Asset Types
// ============================================================================

/// 32-byte deterministic sovereign asset identifier.
///
/// `AssetId::VRNM` (`[0u8; 32]`) is reserved exclusively for native Vernam (`VRNM`).
/// Every custom asset is permissionlessly derived via:
/// `SHA3-256("VRNM-ASSET-V1" || creator_addr || creator_nonce_le || manifest_hash)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AssetId(pub [u8; 32]);

impl AssetId {
    /// Reserved canonical identifier for native `VRNM`.
    pub const VRNM: Self = Self([0u8; 32]);

    /// Construct from 32 raw bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Borrow the underlying 32 bytes.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Returns `true` iff this identifier is native `VRNM`.
    #[inline]
    pub fn is_vrnm(&self) -> bool {
        ct_eq_32(&self.0, &Self::VRNM.0)
    }

    /// Constant-time equality comparison.
    #[inline]
    pub fn ct_eq(&self, other: &Self) -> bool {
        ct_eq_32(&self.0, &other.0)
    }

    /// Deterministic permissionless derivation via `SHA3-256("VRNM-ASSET-V1" || ...)`.
    pub fn derive(
        creator_addr: VernamAddress,
        creator_nonce: u64,
        manifest_hash: [u8; 32],
    ) -> Self {
        let mut h = Sha3_256::new();
        h.update(ASSET_ID_DOMAIN_V1);
        h.update(creator_addr.as_bytes());
        h.update(&creator_nonce.to_le_bytes());
        h.update(&manifest_hash);
        Self(h.finalize())
    }

    /// Encode as a 64-character lowercase hex string.
    pub fn to_hex(&self) -> String {
        encode_hex_32(&self.0)
    }

    /// Decode from a 64-character hex string (optional `0x` prefix).
    pub fn from_hex(s: &str) -> Result<Self, SovereignAssetError> {
        decode_hex_32(s).map(Self)
    }
}

impl fmt::Debug for AssetId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_vrnm() {
            f.write_str("AssetId(VRNM)")
        } else {
            write!(f, "AssetId({})", self.to_hex())
        }
    }
}

impl fmt::Display for AssetId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_vrnm() {
            f.write_str("VRNM")
        } else {
            f.write_str(&self.to_hex())
        }
    }
}

/// Immutable monetary supply schedule for a [`VernamAsset`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AssetSupplyPolicy {
    /// Fixed total supply minted once at genesis; further minting is permanently impossible.
    FixedCap { initial_supply: u64 },
    /// Mintable by a designated `minter` up to a hard `max_supply` ceiling.
    CappedMintable {
        max_supply: u64,
        minter: VernamAddress,
    },
    /// Initial allocation plus deterministic per-epoch tail emission once pre-tail cap is reached
    /// or per epoch schedule.
    TailEmission {
        initial_supply: u64,
        epoch_tail: u64,
        max_pre_tail: u64,
    },
    /// 100% collateral-backed turnstile asset: minting locks `backing_asset` at exact ratio
    /// `ratio_num / ratio_den` (synthetic units per backing unit), and burning releases it.
    BackedTurnstile {
        backing_asset: AssetId,
        ratio_num: u64,
        ratio_den: u64,
    },
}

impl AssetSupplyPolicy {
    /// Validate policy parameters.
    pub fn validate(&self) -> Result<(), SovereignAssetError> {
        match *self {
            Self::FixedCap { initial_supply } => {
                if initial_supply == 0 {
                    return Err(SovereignAssetError::InvalidManifest(
                        "FixedCap initial_supply must be > 0".into(),
                    ));
                }
            }
            Self::CappedMintable { max_supply, minter } => {
                if max_supply == 0 {
                    return Err(SovereignAssetError::InvalidManifest(
                        "CappedMintable max_supply must be > 0".into(),
                    ));
                }
                if minter == VernamAddress::ZERO {
                    return Err(SovereignAssetError::InvalidManifest(
                        "CappedMintable minter cannot be zero address".into(),
                    ));
                }
            }
            Self::TailEmission {
                initial_supply,
                epoch_tail,
                max_pre_tail,
            } => {
                if max_pre_tail == 0 || initial_supply > max_pre_tail {
                    return Err(SovereignAssetError::InvalidManifest(
                        "TailEmission requires max_pre_tail > 0 and initial_supply <= max_pre_tail"
                            .into(),
                    ));
                }
                if epoch_tail == 0 {
                    return Err(SovereignAssetError::InvalidManifest(
                        "TailEmission epoch_tail must be > 0".into(),
                    ));
                }
            }
            Self::BackedTurnstile {
                ratio_num,
                ratio_den,
                ..
            } => {
                if ratio_num == 0 || ratio_den == 0 {
                    return Err(SovereignAssetError::InvalidManifest(
                        "BackedTurnstile requires ratio_num > 0 and ratio_den > 0".into(),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Returns `true` if no discretionary party can unilaterally mint unbacked units.
    pub fn has_no_discretionary_minter(&self) -> bool {
        matches!(
            self,
            Self::FixedCap { .. } | Self::BackedTurnstile { .. }
        )
    }

    fn write_canonical(&self, out: &mut Vec<u8>) {
        match *self {
            Self::FixedCap { initial_supply } => {
                out.push(1);
                out.extend_from_slice(&initial_supply.to_le_bytes());
            }
            Self::CappedMintable { max_supply, minter } => {
                out.push(2);
                out.extend_from_slice(&max_supply.to_le_bytes());
                out.extend_from_slice(minter.as_bytes());
            }
            Self::TailEmission {
                initial_supply,
                epoch_tail,
                max_pre_tail,
            } => {
                out.push(3);
                out.extend_from_slice(&initial_supply.to_le_bytes());
                out.extend_from_slice(&epoch_tail.to_le_bytes());
                out.extend_from_slice(&max_pre_tail.to_le_bytes());
            }
            Self::BackedTurnstile {
                backing_asset,
                ratio_num,
                ratio_den,
            } => {
                out.push(4);
                out.extend_from_slice(backing_asset.as_bytes());
                out.extend_from_slice(&ratio_num.to_le_bytes());
                out.extend_from_slice(&ratio_den.to_le_bytes());
            }
        }
    }

    fn read_canonical(r: &mut ByteReader<'_>) -> Result<Self, SovereignAssetError> {
        match r.read_u8()? {
            1 => Ok(Self::FixedCap {
                initial_supply: r.read_u64()?,
            }),
            2 => Ok(Self::CappedMintable {
                max_supply: r.read_u64()?,
                minter: VernamAddress::from_bytes(r.read_bytes32()?),
            }),
            3 => Ok(Self::TailEmission {
                initial_supply: r.read_u64()?,
                epoch_tail: r.read_u64()?,
                max_pre_tail: r.read_u64()?,
            }),
            4 => Ok(Self::BackedTurnstile {
                backing_asset: AssetId::from_bytes(r.read_bytes32()?),
                ratio_num: r.read_u64()?,
                ratio_den: r.read_u64()?,
            }),
            tag => Err(SovereignAssetError::InvalidEncoding(format!(
                "unknown AssetSupplyPolicy tag {tag}"
            ))),
        }
    }

    fn to_json(&self) -> String {
        match *self {
            Self::FixedCap { initial_supply } => format!(
                "{{\"kind\":\"FixedCap\",\"initial_supply\":{initial_supply}}}"
            ),
            Self::CappedMintable { max_supply, minter } => format!(
                "{{\"kind\":\"CappedMintable\",\"max_supply\":{max_supply},\"minter\":\"{}\"}}",
                minter.to_hex()
            ),
            Self::TailEmission {
                initial_supply,
                epoch_tail,
                max_pre_tail,
            } => format!(
                "{{\"kind\":\"TailEmission\",\"initial_supply\":{initial_supply},\"epoch_tail\":{epoch_tail},\"max_pre_tail\":{max_pre_tail}}}"
            ),
            Self::BackedTurnstile {
                backing_asset,
                ratio_num,
                ratio_den,
            } => format!(
                "{{\"kind\":\"BackedTurnstile\",\"backing_asset\":\"{}\",\"ratio_num\":{ratio_num},\"ratio_den\":{ratio_den}}}",
                backing_asset.to_hex()
            ),
        }
    }

    fn from_json(val: &tiny_json::JsonValue) -> Result<Self, SovereignAssetError> {
        let obj = val.as_object().map_err(SovereignAssetError::InvalidJson)?;
        let kind = obj
            .get("kind")
            .ok_or_else(|| SovereignAssetError::InvalidJson("missing supply_policy.kind".into()))?
            .as_str()
            .map_err(SovereignAssetError::InvalidJson)?;
        match kind {
            "FixedCap" => {
                tiny_json::require_exact_keys(obj, &["kind", "initial_supply"])
                    .map_err(SovereignAssetError::InvalidJson)?;
                let initial_supply = obj["initial_supply"]
                    .as_u64()
                    .map_err(SovereignAssetError::InvalidJson)?;
                Ok(Self::FixedCap { initial_supply })
            }
            "CappedMintable" => {
                tiny_json::require_exact_keys(obj, &["kind", "max_supply", "minter"])
                    .map_err(SovereignAssetError::InvalidJson)?;
                let max_supply = obj["max_supply"]
                    .as_u64()
                    .map_err(SovereignAssetError::InvalidJson)?;
                let minter_hex = obj["minter"]
                    .as_str()
                    .map_err(SovereignAssetError::InvalidJson)?;
                let minter = VernamAddress::from_bytes(decode_hex_32(minter_hex)?);
                Ok(Self::CappedMintable { max_supply, minter })
            }
            "TailEmission" => {
                tiny_json::require_exact_keys(
                    obj,
                    &["kind", "initial_supply", "epoch_tail", "max_pre_tail"],
                )
                .map_err(SovereignAssetError::InvalidJson)?;
                Ok(Self::TailEmission {
                    initial_supply: obj["initial_supply"]
                        .as_u64()
                        .map_err(SovereignAssetError::InvalidJson)?,
                    epoch_tail: obj["epoch_tail"]
                        .as_u64()
                        .map_err(SovereignAssetError::InvalidJson)?,
                    max_pre_tail: obj["max_pre_tail"]
                        .as_u64()
                        .map_err(SovereignAssetError::InvalidJson)?,
                })
            }
            "BackedTurnstile" => {
                tiny_json::require_exact_keys(
                    obj,
                    &["kind", "backing_asset", "ratio_num", "ratio_den"],
                )
                .map_err(SovereignAssetError::InvalidJson)?;
                let backing_hex = obj["backing_asset"]
                    .as_str()
                    .map_err(SovereignAssetError::InvalidJson)?;
                Ok(Self::BackedTurnstile {
                    backing_asset: AssetId::from_hex(backing_hex)?,
                    ratio_num: obj["ratio_num"]
                        .as_u64()
                        .map_err(SovereignAssetError::InvalidJson)?,
                    ratio_den: obj["ratio_den"]
                        .as_u64()
                        .map_err(SovereignAssetError::InvalidJson)?,
                })
            }
            other => Err(SovereignAssetError::InvalidJson(format!(
                "unknown supply_policy.kind '{other}'"
            ))),
        }
    }
}

/// Confidentiality lane selected for a [`VernamAsset`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum AssetPrivacyMode {
    ExpressPublic = 1,
    ClientBlindedVault = 2,
    SpdzShielded = 3,
}

impl AssetPrivacyMode {
    #[inline]
    pub const fn to_u8(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::ExpressPublic),
            2 => Some(Self::ClientBlindedVault),
            3 => Some(Self::SpdzShielded),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ExpressPublic => "ExpressPublic",
            Self::ClientBlindedVault => "ClientBlindedVault",
            Self::SpdzShielded => "SpdzShielded",
        }
    }

    pub fn parse_str(s: &str) -> Result<Self, SovereignAssetError> {
        match s {
            "ExpressPublic" => Ok(Self::ExpressPublic),
            "ClientBlindedVault" => Ok(Self::ClientBlindedVault),
            "SpdzShielded" => Ok(Self::SpdzShielded),
            other => Err(SovereignAssetError::InvalidJson(format!(
                "unknown privacy_mode '{other}'"
            ))),
        }
    }
}

/// Creation-time immutable governance & compliance controls for a [`VernamAsset`].
///
/// Because [`AssetControls`] is hashed directly into [`AssetManifest::manifest_hash`] and
/// [`AssetId`], every human and AI agent can cryptographically verify at a glance whether an
/// asset is 100% trustless/immutable or issuer-managed (e.g., an AI stablecoin or compute credit).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AssetControls {
    pub can_pause: bool,
    pub allowlist_only: bool,
    pub burn_bps: u16,
    pub controller: Option<VernamAddress>,
    /// Immutable opt-in allowing `BackedTurnstile` synthetic wrappers over this asset (`L-03`).
    /// Defaults to `burn_bps == 0` so deflationary assets cannot be permissionlessly wrapped in
    /// 0-burn synthetics to evade secondary-transfer burn fees.
    pub allow_turnstile_wrapping: bool,
}

impl AssetControls {
    /// Canonical 100% trustless, non-pausable, non-allowlisted, controller-free configuration.
    pub const fn trustless_immutable(burn_bps: u16) -> Self {
        Self {
            can_pause: false,
            allowlist_only: false,
            burn_bps,
            controller: None,
            allow_turnstile_wrapping: burn_bps == 0,
        }
    }

    /// Returns `true` iff this asset has no pause switch, no allowlist gate, and no controller.
    #[inline]
    pub const fn is_trustless_immutable(&self) -> bool {
        !self.can_pause && !self.allowlist_only && self.controller.is_none()
    }

    /// Strictly validate control invariants.
    pub fn validate(&self) -> Result<(), SovereignAssetError> {
        if self.burn_bps > MAX_BURN_BPS {
            return Err(SovereignAssetError::InvalidManifest(format!(
                "burn_bps {} exceeds maximum {}",
                self.burn_bps, MAX_BURN_BPS
            )));
        }
        if (self.can_pause || self.allowlist_only) && self.controller.is_none() {
            return Err(SovereignAssetError::InvalidManifest(
                "can_pause or allowlist_only requires an explicit controller address".into(),
            ));
        }
        if let Some(ctrl) = self.controller
            && ctrl == VernamAddress::ZERO
        {
            return Err(SovereignAssetError::InvalidManifest(
                "controller cannot be zero address".into(),
            ));
        }
        Ok(())
    }

    fn write_canonical(&self, out: &mut Vec<u8>) {
        out.push(u8::from(self.can_pause));
        out.push(u8::from(self.allowlist_only));
        out.extend_from_slice(&self.burn_bps.to_le_bytes());
        match self.controller {
            None => out.push(0),
            Some(addr) => {
                out.push(1);
                out.extend_from_slice(addr.as_bytes());
            }
        }
        out.push(u8::from(self.allow_turnstile_wrapping));
    }

    fn read_canonical(r: &mut ByteReader<'_>) -> Result<Self, SovereignAssetError> {
        let can_pause = r.read_bool()?;
        let allowlist_only = r.read_bool()?;
        let burn_bps = r.read_u16()?;
        let controller = match r.read_u8()? {
            0 => None,
            1 => Some(VernamAddress::from_bytes(r.read_bytes32()?)),
            v => {
                return Err(SovereignAssetError::InvalidEncoding(format!(
                    "non-canonical Option<controller> tag {v}"
                )));
            }
        };
        let allow_turnstile_wrapping = r.read_bool()?;
        Ok(Self {
            can_pause,
            allowlist_only,
            burn_bps,
            controller,
            allow_turnstile_wrapping,
        })
    }

    fn to_json(&self) -> String {
        let ctrl = match self.controller {
            None => "null".to_owned(),
            Some(addr) => format!("\"{}\"", addr.to_hex()),
        };
        format!(
            "{{\"can_pause\":{},\"allowlist_only\":{},\"burn_bps\":{},\"controller\":{},\"allow_turnstile_wrapping\":{}}}",
            self.can_pause,
            self.allowlist_only,
            self.burn_bps,
            ctrl,
            self.allow_turnstile_wrapping
        )
    }

    fn from_json(val: &tiny_json::JsonValue) -> Result<Self, SovereignAssetError> {
        let obj = val.as_object().map_err(SovereignAssetError::InvalidJson)?;
        tiny_json::require_exact_keys(
            obj,
            &[
                "can_pause",
                "allowlist_only",
                "burn_bps",
                "controller",
                "allow_turnstile_wrapping",
            ],
        )
        .map_err(SovereignAssetError::InvalidJson)?;
        let can_pause = obj["can_pause"]
            .as_bool()
            .map_err(SovereignAssetError::InvalidJson)?;
        let allowlist_only = obj["allowlist_only"]
            .as_bool()
            .map_err(SovereignAssetError::InvalidJson)?;
        let burn_u64 = obj["burn_bps"]
            .as_u64()
            .map_err(SovereignAssetError::InvalidJson)?;
        let burn_bps = u16::try_from(burn_u64)
            .map_err(|_| SovereignAssetError::InvalidJson("burn_bps out of u16 range".into()))?;
        let controller = match &obj["controller"] {
            tiny_json::JsonValue::Null => None,
            tiny_json::JsonValue::Str(s) => Some(VernamAddress::from_bytes(decode_hex_32(s)?)),
            _ => {
                return Err(SovereignAssetError::InvalidJson(
                    "controller must be null or 64-char hex string".into(),
                ));
            }
        };
        let allow_turnstile_wrapping = obj["allow_turnstile_wrapping"]
            .as_bool()
            .map_err(SovereignAssetError::InvalidJson)?;
        Ok(Self {
            can_pause,
            allowlist_only,
            burn_bps,
            controller,
            allow_turnstile_wrapping,
        })
    }
}

/// Complete declarative, creation-time immutable specification of a [`VernamAsset`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssetManifest {
    pub version: u8,
    pub symbol: String,
    pub name: String,
    pub decimals: u8,
    pub creator: VernamAddress,
    pub creator_nonce: u64,
    pub supply_policy: AssetSupplyPolicy,
    pub privacy_mode: AssetPrivacyMode,
    pub controls: AssetControls,
    pub metadata_hash: [u8; 32],
}

impl AssetManifest {
    /// Validate all structural, length, and policy invariants.
    pub fn validate(&self) -> Result<(), SovereignAssetError> {
        if self.version != ASSET_MANIFEST_VERSION {
            return Err(SovereignAssetError::InvalidManifest(format!(
                "unsupported manifest version {} (expected {})",
                self.version, ASSET_MANIFEST_VERSION
            )));
        }
        if !is_safe_symbol(&self.symbol) {
            return Err(SovereignAssetError::InvalidManifest(
                "symbol must be 1..=16 uppercase ASCII alphanumeric/underscore/hyphen chars".into(),
            ));
        }
        if !is_safe_ascii_name(&self.name, 1, MAX_ASSET_NAME_LEN) {
            return Err(SovereignAssetError::InvalidManifest(
                "name must be 1..=64 printable ASCII chars".into(),
            ));
        }
        if self.decimals > MAX_ASSET_DECIMALS {
            return Err(SovereignAssetError::InvalidManifest(format!(
                "decimals {} exceeds max {}",
                self.decimals, MAX_ASSET_DECIMALS
            )));
        }
        if self.creator == VernamAddress::ZERO {
            return Err(SovereignAssetError::InvalidManifest(
                "creator cannot be zero address".into(),
            ));
        }
        self.supply_policy.validate()?;
        self.controls.validate()?;
        if matches!(self.supply_policy, AssetSupplyPolicy::BackedTurnstile { .. })
            && self.controls.burn_bps > 0
        {
            return Err(SovereignAssetError::InvalidManifest(
                "BackedTurnstile assets must have burn_bps == 0 to avoid stranding backing collateral".into(),
            ));
        }
        Ok(())
    }

    /// Returns `true` iff both controls and supply policy allow zero discretionary issuer power.
    pub fn is_100pct_trustless(&self) -> bool {
        self.controls.is_trustless_immutable() && self.supply_policy.has_no_discretionary_minter()
    }

    /// Serialize to strictly bounded canonical binary format (`<= MAX_ASSET_MANIFEST_BYTES`).
    pub fn to_canonical_bytes(&self) -> Result<Vec<u8>, SovereignAssetError> {
        self.validate()?;
        let mut out = Vec::with_capacity(256);
        out.extend_from_slice(ASSET_MANIFEST_MAGIC);
        out.push(self.version);
        write_len_prefixed_str(&mut out, &self.symbol, MAX_ASSET_SYMBOL_LEN)?;
        write_len_prefixed_str(&mut out, &self.name, MAX_ASSET_NAME_LEN)?;
        out.push(self.decimals);
        out.extend_from_slice(self.creator.as_bytes());
        out.extend_from_slice(&self.creator_nonce.to_le_bytes());
        self.supply_policy.write_canonical(&mut out);
        out.push(self.privacy_mode.to_u8());
        self.controls.write_canonical(&mut out);
        out.extend_from_slice(&self.metadata_hash);
        if out.len() > MAX_ASSET_MANIFEST_BYTES {
            return Err(SovereignAssetError::SizeLimitExceeded {
                actual: out.len(),
                max: MAX_ASSET_MANIFEST_BYTES,
            });
        }
        Ok(out)
    }

    /// Deserialize from canonical binary bytes, strictly rejecting oversized payloads, malformed
    /// fields, invalid policies, or any trailing bytes.
    pub fn from_canonical_bytes(bytes: &[u8]) -> Result<Self, SovereignAssetError> {
        if bytes.len() > MAX_ASSET_MANIFEST_BYTES {
            return Err(SovereignAssetError::SizeLimitExceeded {
                actual: bytes.len(),
                max: MAX_ASSET_MANIFEST_BYTES,
            });
        }
        let mut r = ByteReader::new(bytes);
        let magic = r.read_exact(4)?;
        if !ct_eq_bytes(magic, ASSET_MANIFEST_MAGIC) {
            return Err(SovereignAssetError::InvalidEncoding(
                "invalid AssetManifest magic header".into(),
            ));
        }
        let version = r.read_u8()?;
        let symbol = r.read_string(MAX_ASSET_SYMBOL_LEN)?;
        let name = r.read_string(MAX_ASSET_NAME_LEN)?;
        let decimals = r.read_u8()?;
        let creator = VernamAddress::from_bytes(r.read_bytes32()?);
        let creator_nonce = r.read_u64()?;
        let supply_policy = AssetSupplyPolicy::read_canonical(&mut r)?;
        let privacy_tag = r.read_u8()?;
        let privacy_mode = AssetPrivacyMode::from_u8(privacy_tag).ok_or_else(|| {
            SovereignAssetError::InvalidEncoding(format!(
                "unknown AssetPrivacyMode tag {privacy_tag}"
            ))
        })?;
        let controls = AssetControls::read_canonical(&mut r)?;
        let metadata_hash = r.read_bytes32()?;
        r.finish()?;
        let manifest = Self {
            version,
            symbol,
            name,
            decimals,
            creator,
            creator_nonce,
            supply_policy,
            privacy_mode,
            controls,
            metadata_hash,
        };
        manifest.validate()?;
        Ok(manifest)
    }

    /// Deterministic SHA3-256 hash of this manifest's canonical binary encoding.
    pub fn manifest_hash(&self) -> Result<[u8; 32], SovereignAssetError> {
        let canonical = self.to_canonical_bytes()?;
        let mut h = Sha3_256::new();
        h.update(ASSET_MANIFEST_HASH_DOMAIN_V1);
        h.update(&canonical);
        Ok(h.finalize())
    }

    /// Derive the deterministic permissionless [`AssetId`] for this manifest.
    pub fn derive_asset_id(&self) -> Result<AssetId, SovereignAssetError> {
        let mhash = self.manifest_hash()?;
        let id = AssetId::derive(self.creator, self.creator_nonce, mhash);
        if id.is_vrnm() {
            return Err(SovereignAssetError::InvalidManifest(
                "derived AssetId collided with reserved VRNM identifier".into(),
            ));
        }
        Ok(id)
    }

    /// Export as deterministic canonical JSON (`<= MAX_ASSET_JSON_BYTES`).
    pub fn to_json(&self) -> Result<String, SovereignAssetError> {
        self.validate()?;
        let json = format!(
            "{{\"version\":{},\"symbol\":{},\"name\":{},\"decimals\":{},\"creator\":\"{}\",\"creator_nonce\":{},\"supply_policy\":{},\"privacy_mode\":\"{}\",\"controls\":{},\"metadata_hash\":\"{}\"}}",
            self.version,
            tiny_json::escape_json_string(&self.symbol),
            tiny_json::escape_json_string(&self.name),
            self.decimals,
            self.creator.to_hex(),
            self.creator_nonce,
            self.supply_policy.to_json(),
            self.privacy_mode.as_str(),
            self.controls.to_json(),
            encode_hex_32(&self.metadata_hash),
        );
        if json.len() > MAX_ASSET_JSON_BYTES {
            return Err(SovereignAssetError::SizeLimitExceeded {
                actual: json.len(),
                max: MAX_ASSET_JSON_BYTES,
            });
        }
        Ok(json)
    }

    /// Strictly parse and validate an [`AssetManifest`] from deterministic JSON.
    pub fn from_json(json: &str) -> Result<Self, SovereignAssetError> {
        if json.len() > MAX_ASSET_JSON_BYTES {
            return Err(SovereignAssetError::SizeLimitExceeded {
                actual: json.len(),
                max: MAX_ASSET_JSON_BYTES,
            });
        }
        let val = tiny_json::parse_strict_json(json, MAX_ASSET_JSON_BYTES)
            .map_err(SovereignAssetError::InvalidJson)?;
        let obj = val.as_object().map_err(SovereignAssetError::InvalidJson)?;
        tiny_json::require_exact_keys(
            obj,
            &[
                "version",
                "symbol",
                "name",
                "decimals",
                "creator",
                "creator_nonce",
                "supply_policy",
                "privacy_mode",
                "controls",
                "metadata_hash",
            ],
        )
        .map_err(SovereignAssetError::InvalidJson)?;
        let version = u8::try_from(
            obj["version"]
                .as_u64()
                .map_err(SovereignAssetError::InvalidJson)?,
        )
        .map_err(|_| SovereignAssetError::InvalidJson("version out of u8 range".into()))?;
        let symbol = obj["symbol"]
            .as_str()
            .map_err(SovereignAssetError::InvalidJson)?
            .to_owned();
        let name = obj["name"]
            .as_str()
            .map_err(SovereignAssetError::InvalidJson)?
            .to_owned();
        let decimals = u8::try_from(
            obj["decimals"]
                .as_u64()
                .map_err(SovereignAssetError::InvalidJson)?,
        )
        .map_err(|_| SovereignAssetError::InvalidJson("decimals out of u8 range".into()))?;
        let creator = VernamAddress::from_bytes(decode_hex_32(
            obj["creator"]
                .as_str()
                .map_err(SovereignAssetError::InvalidJson)?,
        )?);
        let creator_nonce = obj["creator_nonce"]
            .as_u64()
            .map_err(SovereignAssetError::InvalidJson)?;
        let supply_policy = AssetSupplyPolicy::from_json(&obj["supply_policy"])?;
        let privacy_mode = AssetPrivacyMode::parse_str(
            obj["privacy_mode"]
                .as_str()
                .map_err(SovereignAssetError::InvalidJson)?,
        )?;
        let controls = AssetControls::from_json(&obj["controls"])?;
        let metadata_hash = decode_hex_32(
            obj["metadata_hash"]
                .as_str()
                .map_err(SovereignAssetError::InvalidJson)?,
        )?;
        let manifest = Self {
            version,
            symbol,
            name,
            decimals,
            creator,
            creator_nonce,
            supply_policy,
            privacy_mode,
            controls,
            metadata_hash,
        };
        manifest.validate()?;
        Ok(manifest)
    }
}

/// Registered on-chain state record for a Vernam sovereign asset.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VernamAsset {
    pub asset_id: AssetId,
    pub manifest: AssetManifest,
    pub total_minted: u64,
    pub total_burned: u64,
    pub paused: bool,
    pub allowlist: BTreeSet<VernamAddress>,
    pub last_tail_epoch: Option<u64>,
    /// Amount of `backing_asset` currently locked in this asset's turnstile collateral pool.
    pub backing_locked: u64,
}

impl VernamAsset {
    /// Hard supply cap implied by this asset's policy (if fixed/capped).
    pub fn hard_supply_cap(&self) -> Option<u64> {
        match self.manifest.supply_policy {
            AssetSupplyPolicy::FixedCap { initial_supply } => Some(initial_supply),
            AssetSupplyPolicy::CappedMintable { max_supply, .. } => Some(max_supply),
            AssetSupplyPolicy::TailEmission { .. } | AssetSupplyPolicy::BackedTurnstile { .. } => {
                None
            }
        }
    }

    /// Net circulating + escrowed supply (`total_minted - total_burned`).
    pub fn active_supply(&self) -> Result<u64, SovereignAssetError> {
        self.total_minted
            .checked_sub(self.total_burned)
            .ok_or(SovereignAssetError::ArithmeticOverflow("active_supply"))
    }
}

// ============================================================================
// Asset-Scoped AI Agent Capability (`AgentCapabilityCert`-Compatible)
// ============================================================================

/// Asset-scoped AI agent spending capability strictly isolated to one [`AssetId`].
///
/// Embeds [`SessionDelegationHeader`] for direct wire/policy compatibility with
/// [`vernam_rs::agent_capability::AgentCapabilityCert`]. An `AssetAgentCap` approved for Asset A
/// can never spend Asset B or `VRNM`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssetAgentCap {
    pub cap_id: [u8; 32],
    pub asset_id: AssetId,
    pub owner: VernamAddress,
    pub owner_pubkey: OtsPublicKey,
    pub agent: VernamAddress,
    pub agent_pubkey: OtsPublicKey,
    pub header: SessionDelegationHeader,
    pub max_per_tx: u64,
    pub max_per_epoch: u64,
    pub allowed_recipients: Vec<VernamAddress>,
    pub linked_cert_id: Option<[u8; 32]>,
    pub spent_total: u64,
    pub spent_by_epoch: BTreeMap<u64, u64>,
    pub revoked: bool,
}

/// Owner-signed cryptographic binding that locks an [`AgentCapabilityCert`] to exactly one
/// [`AssetId`] on a specific `chain_id`, preventing cross-asset capability hijacking and
/// budget multiplication (`CRIT-07`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssetCertBinding {
    pub chain_id: u64,
    pub cert_id: [u8; 32],
    pub asset_id: AssetId,
    pub owner_pubkey: OtsPublicKey,
    pub owner_binding_sig: OtsSignature,
}

impl AssetCertBinding {
    /// Canonical domain-separated SHA3-256 digest binding `(chain_id, cert_id, asset_id, owner_pubkey)`.
    pub fn canonical_digest(
        chain_id: u64,
        cert_id: &[u8; 32],
        asset_id: AssetId,
        owner_pubkey: &OtsPublicKey,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(ASSET_CERT_BIND_DOMAIN_V1);
        h.update(&chain_id.to_le_bytes());
        h.update(cert_id);
        h.update(asset_id.as_bytes());
        h.update(&owner_pubkey.to_bytes());
        h.finalize()
    }

    /// Production constructor consuming a WAL-burned [`vernam_rs::vernam_persist::OneTimeOtsLeaf`].
    pub fn sign_with_verified_leaf(
        owner_tree: &OtsMerkleTree,
        owner_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        cert_id: [u8; 32],
        asset_id: AssetId,
    ) -> Result<Self, SovereignAssetError> {
        let owner_pubkey = owner_tree.public_key();
        let digest = Self::canonical_digest(chain_id, &cert_id, asset_id, &owner_pubkey);
        let owner_binding_sig = owner_tree.sign_with_verified_leaf(
            owner_seed,
            leaf,
            TxDomain::KeyRotate,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            cert_id,
            asset_id,
            owner_pubkey,
            owner_binding_sig,
        })
    }

    /// Test/bench-sim raw leaf signing constructor (gated off on mainnet builds, `MED-03`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub fn sign(
        owner_tree: &OtsMerkleTree,
        owner_seed: &OtsSecretSeed,
        owner_leaf_index: u32,
        chain_id: u64,
        cert_id: [u8; 32],
        asset_id: AssetId,
    ) -> Result<Self, SovereignAssetError> {
        let owner_pubkey = owner_tree.public_key();
        let digest = Self::canonical_digest(chain_id, &cert_id, asset_id, &owner_pubkey);
        let owner_binding_sig = owner_tree.sign_leaf_raw(
            owner_seed,
            owner_leaf_index,
            TxDomain::KeyRotate,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            cert_id,
            asset_id,
            owner_pubkey,
            owner_binding_sig,
        })
    }

    /// Verify chain binding and WOTS+ owner signature, returning the canonical binding digest.
    pub fn verify(&self, expected_chain_id: u64) -> Result<[u8; 32], SovereignAssetError> {
        if self.chain_id != expected_chain_id {
            return Err(SovereignAssetError::ChainIdMismatch {
                expected: expected_chain_id,
                got: self.chain_id,
            });
        }
        let digest = Self::canonical_digest(
            self.chain_id,
            &self.cert_id,
            self.asset_id,
            &self.owner_pubkey,
        );
        verify_ots_signature(
            &self.owner_pubkey,
            TxDomain::KeyRotate,
            expected_chain_id,
            &digest,
            &self.owner_binding_sig,
        )?;
        Ok(digest)
    }
}

impl AssetAgentCap {
    /// Deterministically derive a unique capability identifier binding owner, agent, asset,
    /// delegation header, and per-tx/per-epoch caps.
    #[allow(clippy::too_many_arguments)]
    pub fn derive_cap_id(
        asset_id: AssetId,
        owner: VernamAddress,
        agent: VernamAddress,
        header: &SessionDelegationHeader,
        max_per_tx: u64,
        max_per_epoch: u64,
        nonce_or_revocation: u64,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(ASSET_CAP_ID_DOMAIN_V1);
        h.update(asset_id.as_bytes());
        h.update(owner.as_bytes());
        h.update(agent.as_bytes());
        h.update(&header.to_bytes());
        h.update(&max_per_tx.to_le_bytes());
        h.update(&max_per_epoch.to_le_bytes());
        h.update(&nonce_or_revocation.to_le_bytes());
        h.finalize()
    }

    /// Construct a verified [`AssetAgentCap`] directly from a root-signed
    /// [`vernam_rs::agent_capability::AgentCapabilityCert`] paired with an owner-signed
    /// [`AssetCertBinding`] that cryptographically binds `cert.cert_id` to `binding.asset_id`
    /// (`CRIT-07`).
    pub fn from_agent_capability_cert(
        cert: &AgentCapabilityCert,
        binding: &AssetCertBinding,
        expected_chain_id: u64,
    ) -> Result<Self, SovereignAssetError> {
        cert.verify_structure_and_signature(expected_chain_id)?;
        binding.verify(expected_chain_id)?;
        if (cert.header.allowed_lane & CAP_DOMAIN_EXPRESS) == 0 {
            return Err(SovereignAssetError::CapViolation(
                "AgentCapabilityCert does not authorize CAP_DOMAIN_EXPRESS".into(),
            ));
        }
        if !ct_eq_32(&binding.cert_id, &cert.cert_id) {
            return Err(SovereignAssetError::CapViolation(
                "AssetCertBinding cert_id does not match AgentCapabilityCert".into(),
            ));
        }
        if binding.owner_pubkey != cert.owner_pubkey {
            return Err(SovereignAssetError::Unauthorized(
                "AssetCertBinding owner_pubkey does not match AgentCapabilityCert owner".into(),
            ));
        }
        if cert.allowed_recipients.len() > MAX_CAP_ALLOWED_RECIPIENTS {
            return Err(SovereignAssetError::SizeLimitExceeded {
                actual: cert.allowed_recipients.len(),
                max: MAX_CAP_ALLOWED_RECIPIENTS,
            });
        }
        let asset_id = binding.asset_id;
        let owner = cert.owner_pubkey.address();
        let agent = cert.agent_pubkey.address();
        let cap_id = Self::derive_cap_id(
            asset_id,
            owner,
            agent,
            &cert.header,
            cert.max_per_tx,
            cert.max_per_epoch,
            cert.revocation_nonce,
        );
        let allowed_recipients = cert
            .allowed_recipients
            .iter()
            .copied()
            .map(VernamAddress::from_bytes)
            .collect();
        Ok(Self {
            cap_id,
            asset_id,
            owner,
            owner_pubkey: cert.owner_pubkey,
            agent,
            agent_pubkey: cert.agent_pubkey,
            header: cert.header,
            max_per_tx: cert.max_per_tx,
            max_per_epoch: cert.max_per_epoch,
            allowed_recipients,
            linked_cert_id: Some(cert.cert_id),
            spent_total: 0,
            spent_by_epoch: BTreeMap::new(),
            revoked: false,
        })
    }

    /// Check whether an agent spend complies with all cap invariants (without mutating state).
    pub fn check_spend(
        &self,
        caller: VernamAddress,
        asset_id: AssetId,
        recipient: VernamAddress,
        amount: u64,
        epoch: u64,
    ) -> Result<(u64, u64), SovereignAssetError> {
        if self.revoked {
            return Err(SovereignAssetError::CapViolation(
                "agent capability has been revoked".into(),
            ));
        }
        if !ct_eq_32(caller.as_bytes(), self.agent.as_bytes()) {
            return Err(SovereignAssetError::Unauthorized(
                "caller does not match delegated agent address".into(),
            ));
        }
        if !self.asset_id.ct_eq(&asset_id) {
            return Err(SovereignAssetError::CapViolation(
                "cross-asset capability spend rejected".into(),
            ));
        }
        if epoch < self.header.epoch_start || epoch > self.header.epoch_end {
            return Err(SovereignAssetError::CapViolation(format!(
                "epoch {epoch} outside authorized window {}..={}",
                self.header.epoch_start, self.header.epoch_end
            )));
        }
        if amount == 0 || amount > self.max_per_tx {
            return Err(SovereignAssetError::CapViolation(format!(
                "spend amount {amount} violates max_per_tx {}",
                self.max_per_tx
            )));
        }
        if !self.allowed_recipients.is_empty() && !self.allowed_recipients.contains(&recipient) {
            return Err(SovereignAssetError::CapViolation(format!(
                "recipient {recipient} not in capability whitelist"
            )));
        }
        let next_total = self
            .spent_total
            .checked_add(amount)
            .ok_or(SovereignAssetError::ArithmeticOverflow("cap.spent_total"))?;
        if next_total > self.header.max_spend_cap {
            return Err(SovereignAssetError::CapViolation(format!(
                "total spend {next_total} exceeds cap {}",
                self.header.max_spend_cap
            )));
        }
        let prev_epoch = self.spent_by_epoch.get(&epoch).copied().unwrap_or(0);
        let next_epoch = prev_epoch
            .checked_add(amount)
            .ok_or(SovereignAssetError::ArithmeticOverflow("cap.spent_by_epoch"))?;
        if next_epoch > self.max_per_epoch {
            return Err(SovereignAssetError::CapViolation(format!(
                "epoch spend {next_epoch} exceeds max_per_epoch {}",
                self.max_per_epoch
            )));
        }
        Ok((next_total, next_epoch))
    }
}

// ============================================================================
// WOTS+/OTS-Authenticated Operations
// ============================================================================

/// Operation payload authenticated inside a [`SignedAssetOp`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AssetOpPayload {
    /// Permissionlessly deploy a new [`VernamAsset`] from its immutable [`AssetManifest`].
    CreateAsset {
        manifest: AssetManifest,
        initial_recipient: VernamAddress,
    },
    /// Transfer `amount` of `asset_id` from the signer to `to` (applying immutable `burn_bps`).
    Transfer {
        asset_id: AssetId,
        to: VernamAddress,
        amount: u64,
        memo_hash: [u8; 32],
    },
    /// Mint `amount` of `asset_id` to `to` under the asset's immutable [`AssetSupplyPolicy`].
    Mint {
        asset_id: AssetId,
        to: VernamAddress,
        amount: u64,
        epoch: u64,
    },
    /// Burn `amount` of `asset_id` from the signer (releasing collateral for `BackedTurnstile`).
    Burn { asset_id: AssetId, amount: u64 },
    /// Approve an asset-scoped AI agent spending capability ([`AssetAgentCap`]).
    ApproveAgentCap {
        asset_id: AssetId,
        agent_pubkey: OtsPublicKey,
        max_total_budget: u64,
        max_per_tx: u64,
        max_per_epoch: u64,
        epoch_start: u64,
        epoch_end: u64,
        allowed_recipients: Vec<VernamAddress>,
        linked_cert_id: Option<[u8; 32]>,
    },
    /// Spend from an owner's balance using an active [`AssetAgentCap`], signed by the AI agent.
    AgentTransfer {
        cap_id: [u8; 32],
        asset_id: AssetId,
        to: VernamAddress,
        amount: u64,
        epoch: u64,
        memo_hash: [u8; 32],
    },
    /// Toggle pause state (ONLY allowed if `manifest.controls.can_pause` and signed by controller).
    SetPaused { asset_id: AssetId, paused: bool },
    /// Update allowlist membership (ONLY allowed if `manifest.controls.allowlist_only` and signed by controller).
    SetAllowlist {
        asset_id: AssetId,
        account: VernamAddress,
        allowed: bool,
    },
    /// Owner-signed revocation of an active [`AssetAgentCap`].
    RevokeAgentCap { cap_id: [u8; 32] },
}

impl AssetOpPayload {
    fn write_canonical(&self, out: &mut Vec<u8>) -> Result<(), SovereignAssetError> {
        match self {
            Self::CreateAsset {
                manifest,
                initial_recipient,
            } => {
                out.push(1);
                let mb = manifest.to_canonical_bytes()?;
                out.extend_from_slice(&(mb.len() as u32).to_le_bytes());
                out.extend_from_slice(&mb);
                out.extend_from_slice(initial_recipient.as_bytes());
            }
            Self::Transfer {
                asset_id,
                to,
                amount,
                memo_hash,
            } => {
                out.push(2);
                out.extend_from_slice(asset_id.as_bytes());
                out.extend_from_slice(to.as_bytes());
                out.extend_from_slice(&amount.to_le_bytes());
                out.extend_from_slice(memo_hash);
            }
            Self::Mint {
                asset_id,
                to,
                amount,
                epoch,
            } => {
                out.push(3);
                out.extend_from_slice(asset_id.as_bytes());
                out.extend_from_slice(to.as_bytes());
                out.extend_from_slice(&amount.to_le_bytes());
                out.extend_from_slice(&epoch.to_le_bytes());
            }
            Self::Burn { asset_id, amount } => {
                out.push(4);
                out.extend_from_slice(asset_id.as_bytes());
                out.extend_from_slice(&amount.to_le_bytes());
            }
            Self::ApproveAgentCap {
                asset_id,
                agent_pubkey,
                max_total_budget,
                max_per_tx,
                max_per_epoch,
                epoch_start,
                epoch_end,
                allowed_recipients,
                linked_cert_id,
            } => {
                if allowed_recipients.len() > MAX_CAP_ALLOWED_RECIPIENTS {
                    return Err(SovereignAssetError::SizeLimitExceeded {
                        actual: allowed_recipients.len(),
                        max: MAX_CAP_ALLOWED_RECIPIENTS,
                    });
                }
                out.push(5);
                out.extend_from_slice(asset_id.as_bytes());
                out.extend_from_slice(&agent_pubkey.to_bytes());
                out.extend_from_slice(&max_total_budget.to_le_bytes());
                out.extend_from_slice(&max_per_tx.to_le_bytes());
                out.extend_from_slice(&max_per_epoch.to_le_bytes());
                out.extend_from_slice(&epoch_start.to_le_bytes());
                out.extend_from_slice(&epoch_end.to_le_bytes());
                out.extend_from_slice(&(allowed_recipients.len() as u16).to_le_bytes());
                for r in allowed_recipients {
                    out.extend_from_slice(r.as_bytes());
                }
                match linked_cert_id {
                    None => out.push(0),
                    Some(cid) => {
                        out.push(1);
                        out.extend_from_slice(cid);
                    }
                }
            }
            Self::AgentTransfer {
                cap_id,
                asset_id,
                to,
                amount,
                epoch,
                memo_hash,
            } => {
                out.push(6);
                out.extend_from_slice(cap_id);
                out.extend_from_slice(asset_id.as_bytes());
                out.extend_from_slice(to.as_bytes());
                out.extend_from_slice(&amount.to_le_bytes());
                out.extend_from_slice(&epoch.to_le_bytes());
                out.extend_from_slice(memo_hash);
            }
            Self::SetPaused { asset_id, paused } => {
                out.push(7);
                out.extend_from_slice(asset_id.as_bytes());
                out.push(u8::from(*paused));
            }
            Self::SetAllowlist {
                asset_id,
                account,
                allowed,
            } => {
                out.push(8);
                out.extend_from_slice(asset_id.as_bytes());
                out.extend_from_slice(account.as_bytes());
                out.push(u8::from(*allowed));
            }
            Self::RevokeAgentCap { cap_id } => {
                out.push(9);
                out.extend_from_slice(cap_id);
            }
        }
        Ok(())
    }
}

/// WOTS+/OTS-signed sovereign asset operation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedAssetOp {
    pub chain_id: u64,
    pub nonce: u64,
    pub signer_pubkey: OtsPublicKey,
    pub payload: AssetOpPayload,
    pub signature: OtsSignature,
}

impl SignedAssetOp {
    /// Compute the canonical domain-separated SHA3-256 signing digest.
    pub fn canonical_signing_digest(
        chain_id: u64,
        nonce: u64,
        signer_pubkey: &OtsPublicKey,
        payload: &AssetOpPayload,
    ) -> Result<[u8; 32], SovereignAssetError> {
        let mut buf = Vec::with_capacity(256);
        buf.extend_from_slice(ASSET_OP_SIGN_DOMAIN_V1);
        buf.extend_from_slice(&chain_id.to_le_bytes());
        buf.extend_from_slice(&nonce.to_le_bytes());
        buf.extend_from_slice(&signer_pubkey.to_bytes());
        payload.write_canonical(&mut buf)?;
        let mut h = Sha3_256::new();
        h.update(&buf);
        Ok(h.finalize())
    }

    /// Production constructor signing an [`AssetOpPayload`] with a durably WAL-burned
    /// [`vernam_rs::vernam_persist::OneTimeOtsLeaf`] (`MED-03`).
    pub fn sign_with_verified_leaf(
        tree: &OtsMerkleTree,
        seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        nonce: u64,
        payload: AssetOpPayload,
    ) -> Result<Self, SovereignAssetError> {
        let signer_pubkey = tree.public_key();
        let digest = Self::canonical_signing_digest(chain_id, nonce, &signer_pubkey, &payload)?;
        let signature =
            tree.sign_with_verified_leaf(seed, leaf, TxDomain::Express, chain_id, &digest)?;
        Ok(Self {
            chain_id,
            nonce,
            signer_pubkey,
            payload,
            signature,
        })
    }

    /// Sign an [`AssetOpPayload`] with a raw WOTS+ Merkle tree leaf index
    /// (gated off on mainnet builds, `MED-03`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub fn sign(
        tree: &OtsMerkleTree,
        seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        nonce: u64,
        payload: AssetOpPayload,
    ) -> Result<Self, SovereignAssetError> {
        let signer_pubkey = tree.public_key();
        let digest = Self::canonical_signing_digest(chain_id, nonce, &signer_pubkey, &payload)?;
        let signature = tree.sign_leaf_raw(seed, leaf_index, TxDomain::Express, chain_id, &digest)?;
        Ok(Self {
            chain_id,
            nonce,
            signer_pubkey,
            payload,
            signature,
        })
    }

    /// Statelessly verify chain binding and WOTS+ Merkle signature, returning `(signer_addr, op_digest)`.
    pub fn verify(
        &self,
        expected_chain_id: u64,
    ) -> Result<(VernamAddress, [u8; 32]), SovereignAssetError> {
        if self.chain_id != expected_chain_id {
            return Err(SovereignAssetError::ChainIdMismatch {
                expected: expected_chain_id,
                got: self.chain_id,
            });
        }
        let digest = Self::canonical_signing_digest(
            self.chain_id,
            self.nonce,
            &self.signer_pubkey,
            &self.payload,
        )?;
        verify_ots_signature(
            &self.signer_pubkey,
            TxDomain::Express,
            expected_chain_id,
            &digest,
            &self.signature,
        )?;
        Ok((self.signer_pubkey.address(), digest))
    }
}

/// Execution outcome receipt returned by [`MultiAssetLedger::apply_signed_op`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AssetOpReceipt {
    AssetCreated {
        asset_id: AssetId,
        initial_minted: u64,
    },
    Transferred {
        asset_id: AssetId,
        from: VernamAddress,
        to: VernamAddress,
        net_received: u64,
        burned_fee: u64,
    },
    Minted {
        asset_id: AssetId,
        to: VernamAddress,
        amount: u64,
        backing_locked: u64,
    },
    Burned {
        asset_id: AssetId,
        from: VernamAddress,
        amount: u64,
        backing_released: u64,
    },
    AgentCapApproved {
        cap_id: [u8; 32],
        asset_id: AssetId,
    },
    AgentTransferred {
        cap_id: [u8; 32],
        asset_id: AssetId,
        owner: VernamAddress,
        to: VernamAddress,
        net_received: u64,
        burned_fee: u64,
    },
    PauseUpdated {
        asset_id: AssetId,
        paused: bool,
    },
    AllowlistUpdated {
        asset_id: AssetId,
        account: VernamAddress,
        allowed: bool,
    },
    AgentCapRevoked {
        cap_id: [u8; 32],
    },
}

// ============================================================================
// Multi-Asset ItStreamChannel Settlement Escrow Hook
// ============================================================================

/// Compute the scoped escrow map key `SHA3-256("VRNM-STREAM-KEY-V1" || payer || payee || asset_id || channel_id)`
/// so unprivileged users can never squat another participant's `channel_id` (`M-02`).
pub fn stream_escrow_key(
    payer: VernamAddress,
    payee: VernamAddress,
    asset_id: AssetId,
    channel_id: u64,
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(ASSET_STREAM_KEY_DOMAIN_V1);
    h.update(payer.as_bytes());
    h.update(payee.as_bytes());
    h.update(asset_id.as_bytes());
    h.update(&channel_id.to_le_bytes());
    h.finalize()
}

/// Pending unilateral close state awaiting challenge window maturity (`H-01`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PendingMultiAssetStreamClose {
    pub initiator_is_payer: bool,
    pub claimed_seq: u64,
    pub claimed_payee_payout: u64,
    pub claimed_payer_refund: u64,
    pub initiated_at_epoch: u64,
    pub mature_at_epoch: u64,
}

/// Minimum allowed challenge window for multi-asset stream unilateral closes (epochs, `HIGH-16`).
pub const MIN_STREAM_CHALLENGE_EPOCHS: u64 = 5;

/// Maximum allowed challenge window for multi-asset stream unilateral closes (epochs, `HIGH-16`).
pub const MAX_STREAM_CHALLENGE_EPOCHS: u64 = 10_000;

/// Maximum total chain length (including the base asset) for nested `BackedTurnstile` assets
/// (`MED-10`). A chain of 64 assets (base + 63 wrappers) is valid across create, mint, transfer,
/// and burn; depth 65 (64th wrapper) is rejected at creation time.
pub const MAX_BACKED_TURNSTILE_DEPTH: usize = 64;

/// Active or settled multi-asset [`vernam_rs::it_stream_channel::ItStreamChannel`] L1 escrow record.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MultiAssetStreamEscrow {
    pub channel_id: u64,
    pub asset_id: AssetId,
    pub payer: VernamAddress,
    pub payee: VernamAddress,
    pub deposit: u64,
    pub cheater_bond: u64,
    /// Fixed bounded challenge window pinned at channel open (`HIGH-16`).
    pub challenge_window_epochs: u64,
    pub settled: bool,
    pub pending_unilateral: Option<PendingMultiAssetStreamClose>,
    /// True when a payer-fraud contest checkpoint was verified while the asset (or a backing
    /// ancestor) was paused; cancels `pending_unilateral` and locks 100% of `deposit + cheater_bond`
    /// for `payee` to collect via [`SovereignAssetLedger::claim_slashed_stream_escrow`] once unpaused (`H-09`).
    pub slashed_pending_claim: bool,
}

/// Payer WOTS+-signed streaming checkpoint bound to `(chain_id, channel_id, asset_id, payer, payee, seq, cumulative_paid)`
/// used both for payee unilateral exits and for contesting/slashing a cheating payer (`H-01`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedStreamCheckpoint {
    pub chain_id: u64,
    pub channel_id: u64,
    pub asset_id: AssetId,
    pub payer_pubkey: OtsPublicKey,
    pub payee: VernamAddress,
    pub seq: u64,
    pub cumulative_paid: u64,
    pub payer_sig: OtsSignature,
}

impl SignedStreamCheckpoint {
    /// Canonical domain-separated SHA3-256 digest binding checkpoint payout terms.
    #[allow(clippy::too_many_arguments)]
    pub fn canonical_digest(
        chain_id: u64,
        channel_id: u64,
        asset_id: AssetId,
        payer_pubkey: &OtsPublicKey,
        payee: VernamAddress,
        seq: u64,
        cumulative_paid: u64,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(ASSET_STREAM_CKPT_DOMAIN_V1);
        h.update(&chain_id.to_le_bytes());
        h.update(&channel_id.to_le_bytes());
        h.update(asset_id.as_bytes());
        h.update(&payer_pubkey.to_bytes());
        h.update(payee.as_bytes());
        h.update(&seq.to_le_bytes());
        h.update(&cumulative_paid.to_le_bytes());
        h.finalize()
    }

    /// Production constructor consuming a durably WAL-burned [`vernam_rs::vernam_persist::OneTimeOtsLeaf`].
    #[allow(clippy::too_many_arguments)]
    pub fn sign_with_verified_leaf(
        payer_tree: &OtsMerkleTree,
        payer_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        channel_id: u64,
        asset_id: AssetId,
        payee: VernamAddress,
        seq: u64,
        cumulative_paid: u64,
    ) -> Result<Self, SovereignAssetError> {
        let payer_pubkey = payer_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            channel_id,
            asset_id,
            &payer_pubkey,
            payee,
            seq,
            cumulative_paid,
        );
        let payer_sig = payer_tree.sign_with_verified_leaf(
            payer_seed,
            leaf,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            channel_id,
            asset_id,
            payer_pubkey,
            payee,
            seq,
            cumulative_paid,
            payer_sig,
        })
    }

    /// Test/bench-sim raw leaf signing constructor (gated off on mainnet builds).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        payer_tree: &OtsMerkleTree,
        payer_seed: &OtsSecretSeed,
        payer_leaf_index: u32,
        chain_id: u64,
        channel_id: u64,
        asset_id: AssetId,
        payee: VernamAddress,
        seq: u64,
        cumulative_paid: u64,
    ) -> Result<Self, SovereignAssetError> {
        let payer_pubkey = payer_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            channel_id,
            asset_id,
            &payer_pubkey,
            payee,
            seq,
            cumulative_paid,
        );
        let payer_sig = payer_tree.sign_leaf_raw(
            payer_seed,
            payer_leaf_index,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            channel_id,
            asset_id,
            payer_pubkey,
            payee,
            seq,
            cumulative_paid,
            payer_sig,
        })
    }

    /// Verify chain binding and payer WOTS+ signature, returning `(payer_addr, digest)`.
    pub fn verify(
        &self,
        expected_chain_id: u64,
    ) -> Result<(VernamAddress, [u8; 32]), SovereignAssetError> {
        if self.chain_id != expected_chain_id {
            return Err(SovereignAssetError::ChainIdMismatch {
                expected: expected_chain_id,
                got: self.chain_id,
            });
        }
        let digest = Self::canonical_digest(
            self.chain_id,
            self.channel_id,
            self.asset_id,
            &self.payer_pubkey,
            self.payee,
            self.seq,
            self.cumulative_paid,
        );
        verify_ots_signature(
            &self.payer_pubkey,
            TxDomain::Express,
            expected_chain_id,
            &digest,
            &self.payer_sig,
        )?;
        Ok((self.payer_pubkey.address(), digest))
    }
}

/// Authenticated unilateral close claim for a multi-asset stream escrow (`H-01`).
///
/// Either participant (`payer` or `payee`) may sign a unilateral close claim so an offline or
/// uncooperative counterparty can never permanently lock funds. If the `payee` initiates a
/// unilateral close with `payee_payout > 0`, they must attach a payer-signed
/// [`SignedStreamCheckpoint`] proving `cumulative_paid == payee_payout`. If the `payer` initiates
/// with a stale `payee_payout`, the `payee` can submit a strictly higher payer-signed checkpoint
/// during `challenge_window_epochs` to slash 100% of `deposit + cheater_bond`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedStreamUnilateralCloseAuth {
    pub chain_id: u64,
    pub channel_id: u64,
    pub asset_id: AssetId,
    pub payer: VernamAddress,
    pub payee: VernamAddress,
    pub claimed_seq: u64,
    pub payee_payout: u64,
    pub payer_refund: u64,
    pub challenge_window_epochs: u64,
    pub initiator_pubkey: OtsPublicKey,
    pub initiator_sig: OtsSignature,
    pub backing_checkpoint: Option<SignedStreamCheckpoint>,
}

impl SignedStreamUnilateralCloseAuth {
    /// Canonical domain-separated SHA3-256 digest binding unilateral close terms.
    #[allow(clippy::too_many_arguments)]
    pub fn canonical_digest(
        chain_id: u64,
        channel_id: u64,
        asset_id: AssetId,
        payer: VernamAddress,
        payee: VernamAddress,
        claimed_seq: u64,
        payee_payout: u64,
        payer_refund: u64,
        challenge_window_epochs: u64,
        initiator_pubkey: &OtsPublicKey,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(ASSET_STREAM_UNILAT_DOMAIN_V1);
        h.update(&chain_id.to_le_bytes());
        h.update(&channel_id.to_le_bytes());
        h.update(asset_id.as_bytes());
        h.update(payer.as_bytes());
        h.update(payee.as_bytes());
        h.update(&claimed_seq.to_le_bytes());
        h.update(&payee_payout.to_le_bytes());
        h.update(&payer_refund.to_le_bytes());
        h.update(&challenge_window_epochs.to_le_bytes());
        h.update(&initiator_pubkey.to_bytes());
        h.finalize()
    }

    /// Production constructor consuming a durably WAL-burned [`vernam_rs::vernam_persist::OneTimeOtsLeaf`].
    #[allow(clippy::too_many_arguments)]
    pub fn sign_with_verified_leaf(
        initiator_tree: &OtsMerkleTree,
        initiator_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        channel_id: u64,
        asset_id: AssetId,
        payer: VernamAddress,
        payee: VernamAddress,
        claimed_seq: u64,
        payee_payout: u64,
        payer_refund: u64,
        challenge_window_epochs: u64,
        backing_checkpoint: Option<SignedStreamCheckpoint>,
    ) -> Result<Self, SovereignAssetError> {
        let initiator_pubkey = initiator_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            channel_id,
            asset_id,
            payer,
            payee,
            claimed_seq,
            payee_payout,
            payer_refund,
            challenge_window_epochs,
            &initiator_pubkey,
        );
        let initiator_sig = initiator_tree.sign_with_verified_leaf(
            initiator_seed,
            leaf,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            channel_id,
            asset_id,
            payer,
            payee,
            claimed_seq,
            payee_payout,
            payer_refund,
            challenge_window_epochs,
            initiator_pubkey,
            initiator_sig,
            backing_checkpoint,
        })
    }

    /// Test/bench-sim raw leaf signing constructor (gated off on mainnet builds).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        initiator_tree: &OtsMerkleTree,
        initiator_seed: &OtsSecretSeed,
        initiator_leaf_index: u32,
        chain_id: u64,
        channel_id: u64,
        asset_id: AssetId,
        payer: VernamAddress,
        payee: VernamAddress,
        claimed_seq: u64,
        payee_payout: u64,
        payer_refund: u64,
        challenge_window_epochs: u64,
        backing_checkpoint: Option<SignedStreamCheckpoint>,
    ) -> Result<Self, SovereignAssetError> {
        let initiator_pubkey = initiator_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            channel_id,
            asset_id,
            payer,
            payee,
            claimed_seq,
            payee_payout,
            payer_refund,
            challenge_window_epochs,
            &initiator_pubkey,
        );
        let initiator_sig = initiator_tree.sign_leaf_raw(
            initiator_seed,
            initiator_leaf_index,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            channel_id,
            asset_id,
            payer,
            payee,
            claimed_seq,
            payee_payout,
            payer_refund,
            challenge_window_epochs,
            initiator_pubkey,
            initiator_sig,
            backing_checkpoint,
        })
    }

    /// Verify chain binding and initiator WOTS+ signature, returning `(initiator_addr, digest)`.
    pub fn verify(
        &self,
        expected_chain_id: u64,
    ) -> Result<(VernamAddress, [u8; 32]), SovereignAssetError> {
        if self.chain_id != expected_chain_id {
            return Err(SovereignAssetError::ChainIdMismatch {
                expected: expected_chain_id,
                got: self.chain_id,
            });
        }
        let digest = Self::canonical_digest(
            self.chain_id,
            self.channel_id,
            self.asset_id,
            self.payer,
            self.payee,
            self.claimed_seq,
            self.payee_payout,
            self.payer_refund,
            self.challenge_window_epochs,
            &self.initiator_pubkey,
        );
        verify_ots_signature(
            &self.initiator_pubkey,
            TxDomain::Express,
            expected_chain_id,
            &digest,
            &self.initiator_sig,
        )?;
        Ok((self.initiator_pubkey.address(), digest))
    }
}

/// Payer WOTS+-signed authorization to open a multi-asset streaming channel escrow (`CRIT-08`, `HIGH-16`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedStreamOpenAuth {
    pub chain_id: u64,
    pub channel_id: u64,
    pub asset_id: AssetId,
    pub payer_pubkey: OtsPublicKey,
    pub payee: VernamAddress,
    pub deposit: u64,
    pub cheater_bond: u64,
    /// Bounded unilateral close challenge window pinned immutably at open (`HIGH-16`).
    pub challenge_window_epochs: u64,
    pub payer_sig: OtsSignature,
}

impl SignedStreamOpenAuth {
    /// Canonical domain-separated SHA3-256 signing digest binding all stream-open parameters.
    #[allow(clippy::too_many_arguments)]
    pub fn canonical_digest(
        chain_id: u64,
        channel_id: u64,
        asset_id: AssetId,
        payer_pubkey: &OtsPublicKey,
        payee: VernamAddress,
        deposit: u64,
        cheater_bond: u64,
        challenge_window_epochs: u64,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(ASSET_STREAM_OPEN_DOMAIN_V1);
        h.update(&chain_id.to_le_bytes());
        h.update(&channel_id.to_le_bytes());
        h.update(asset_id.as_bytes());
        h.update(&payer_pubkey.to_bytes());
        h.update(payee.as_bytes());
        h.update(&deposit.to_le_bytes());
        h.update(&cheater_bond.to_le_bytes());
        h.update(&challenge_window_epochs.to_le_bytes());
        h.finalize()
    }

    /// Production constructor consuming a durably WAL-burned [`vernam_rs::vernam_persist::OneTimeOtsLeaf`].
    #[allow(clippy::too_many_arguments)]
    pub fn sign_with_verified_leaf(
        payer_tree: &OtsMerkleTree,
        payer_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        channel_id: u64,
        asset_id: AssetId,
        payee: VernamAddress,
        deposit: u64,
        cheater_bond: u64,
        challenge_window_epochs: u64,
    ) -> Result<Self, SovereignAssetError> {
        if !(MIN_STREAM_CHALLENGE_EPOCHS..=MAX_STREAM_CHALLENGE_EPOCHS)
            .contains(&challenge_window_epochs)
        {
            return Err(SovereignAssetError::StreamEscrowError(format!(
                "challenge_window_epochs {challenge_window_epochs} outside [{MIN_STREAM_CHALLENGE_EPOCHS}, {MAX_STREAM_CHALLENGE_EPOCHS}]"
            )));
        }
        let payer_pubkey = payer_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            channel_id,
            asset_id,
            &payer_pubkey,
            payee,
            deposit,
            cheater_bond,
            challenge_window_epochs,
        );
        let payer_sig = payer_tree.sign_with_verified_leaf(
            payer_seed,
            leaf,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            channel_id,
            asset_id,
            payer_pubkey,
            payee,
            deposit,
            cheater_bond,
            challenge_window_epochs,
            payer_sig,
        })
    }

    /// Test/bench-sim raw leaf signing constructor (gated off on mainnet builds, `MED-03`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        payer_tree: &OtsMerkleTree,
        payer_seed: &OtsSecretSeed,
        payer_leaf_index: u32,
        chain_id: u64,
        channel_id: u64,
        asset_id: AssetId,
        payee: VernamAddress,
        deposit: u64,
        cheater_bond: u64,
        challenge_window_epochs: u64,
    ) -> Result<Self, SovereignAssetError> {
        if !(MIN_STREAM_CHALLENGE_EPOCHS..=MAX_STREAM_CHALLENGE_EPOCHS)
            .contains(&challenge_window_epochs)
        {
            return Err(SovereignAssetError::StreamEscrowError(format!(
                "challenge_window_epochs {challenge_window_epochs} outside [{MIN_STREAM_CHALLENGE_EPOCHS}, {MAX_STREAM_CHALLENGE_EPOCHS}]"
            )));
        }
        let payer_pubkey = payer_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            channel_id,
            asset_id,
            &payer_pubkey,
            payee,
            deposit,
            cheater_bond,
            challenge_window_epochs,
        );
        let payer_sig = payer_tree.sign_leaf_raw(
            payer_seed,
            payer_leaf_index,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            channel_id,
            asset_id,
            payer_pubkey,
            payee,
            deposit,
            cheater_bond,
            challenge_window_epochs,
            payer_sig,
        })
    }

    /// Verify chain binding, bounded challenge window, and payer WOTS+ signature, returning `(payer_addr, digest)`.
    pub fn verify(
        &self,
        expected_chain_id: u64,
    ) -> Result<(VernamAddress, [u8; 32]), SovereignAssetError> {
        if self.chain_id != expected_chain_id {
            return Err(SovereignAssetError::ChainIdMismatch {
                expected: expected_chain_id,
                got: self.chain_id,
            });
        }
        if !(MIN_STREAM_CHALLENGE_EPOCHS..=MAX_STREAM_CHALLENGE_EPOCHS)
            .contains(&self.challenge_window_epochs)
        {
            return Err(SovereignAssetError::StreamEscrowError(format!(
                "challenge_window_epochs {} outside [{MIN_STREAM_CHALLENGE_EPOCHS}, {MAX_STREAM_CHALLENGE_EPOCHS}]",
                self.challenge_window_epochs
            )));
        }
        let digest = Self::canonical_digest(
            self.chain_id,
            self.channel_id,
            self.asset_id,
            &self.payer_pubkey,
            self.payee,
            self.deposit,
            self.cheater_bond,
            self.challenge_window_epochs,
        );
        verify_ots_signature(
            &self.payer_pubkey,
            TxDomain::Express,
            expected_chain_id,
            &digest,
            &self.payer_sig,
        )?;
        Ok((self.payer_pubkey.address(), digest))
    }
}

/// Dual WOTS+-signed cooperative settlement authorization cryptographically bound to
/// `(chain_id, channel_id, asset_id, payer_pubkey, payee_pubkey, final_seq, payee_payout, payer_refund)`
/// (`CRIT-08`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MultiAssetStreamCloseAuth {
    pub chain_id: u64,
    pub channel_id: u64,
    pub asset_id: AssetId,
    pub final_seq: u64,
    pub payee_payout: u64,
    pub payer_refund: u64,
    pub payer_pubkey: OtsPublicKey,
    pub payer_sig: OtsSignature,
    pub payee_pubkey: OtsPublicKey,
    pub payee_sig: OtsSignature,
}

impl MultiAssetStreamCloseAuth {
    /// Canonical domain-separated SHA3-256 digest binding `asset_id` and both payout terms.
    #[allow(clippy::too_many_arguments)]
    pub fn canonical_digest(
        chain_id: u64,
        channel_id: u64,
        asset_id: AssetId,
        payer_pubkey: &OtsPublicKey,
        payee_pubkey: &OtsPublicKey,
        final_seq: u64,
        payee_payout: u64,
        payer_refund: u64,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(ASSET_STREAM_CLOSE_DOMAIN_V1);
        h.update(&chain_id.to_le_bytes());
        h.update(&channel_id.to_le_bytes());
        h.update(asset_id.as_bytes());
        h.update(&payer_pubkey.to_bytes());
        h.update(&payee_pubkey.to_bytes());
        h.update(&final_seq.to_le_bytes());
        h.update(&payee_payout.to_le_bytes());
        h.update(&payer_refund.to_le_bytes());
        h.finalize()
    }

    /// Production dual-signing constructor consuming durably WAL-burned leaves for payer & payee.
    #[allow(clippy::too_many_arguments)]
    pub fn sign_both_with_verified_leaves(
        chain_id: u64,
        channel_id: u64,
        asset_id: AssetId,
        final_seq: u64,
        payee_payout: u64,
        payer_refund: u64,
        payer_tree: &OtsMerkleTree,
        payer_seed: &OtsSecretSeed,
        payer_leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        payee_tree: &OtsMerkleTree,
        payee_seed: &OtsSecretSeed,
        payee_leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
    ) -> Result<Self, SovereignAssetError> {
        let payer_pubkey = payer_tree.public_key();
        let payee_pubkey = payee_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            channel_id,
            asset_id,
            &payer_pubkey,
            &payee_pubkey,
            final_seq,
            payee_payout,
            payer_refund,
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
            chain_id,
            channel_id,
            asset_id,
            final_seq,
            payee_payout,
            payer_refund,
            payer_pubkey,
            payer_sig,
            payee_pubkey,
            payee_sig,
        })
    }

    /// Test/bench-sim dual-signing constructor using raw leaf indices (gated off on mainnet, `MED-03`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn sign_both(
        chain_id: u64,
        channel_id: u64,
        asset_id: AssetId,
        final_seq: u64,
        payee_payout: u64,
        payer_refund: u64,
        payer_tree: &OtsMerkleTree,
        payer_seed: &OtsSecretSeed,
        payer_leaf: u32,
        payee_tree: &OtsMerkleTree,
        payee_seed: &OtsSecretSeed,
        payee_leaf: u32,
    ) -> Result<Self, SovereignAssetError> {
        let payer_pubkey = payer_tree.public_key();
        let payee_pubkey = payee_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            channel_id,
            asset_id,
            &payer_pubkey,
            &payee_pubkey,
            final_seq,
            payee_payout,
            payer_refund,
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
            chain_id,
            channel_id,
            asset_id,
            final_seq,
            payee_payout,
            payer_refund,
            payer_pubkey,
            payer_sig,
            payee_pubkey,
            payee_sig,
        })
    }

    /// Verify chain binding and both payer and payee WOTS+ signatures, returning the close digest.
    pub fn verify(&self, expected_chain_id: u64) -> Result<[u8; 32], SovereignAssetError> {
        if self.chain_id != expected_chain_id {
            return Err(SovereignAssetError::ChainIdMismatch {
                expected: expected_chain_id,
                got: self.chain_id,
            });
        }
        let digest = Self::canonical_digest(
            self.chain_id,
            self.channel_id,
            self.asset_id,
            &self.payer_pubkey,
            &self.payee_pubkey,
            self.final_seq,
            self.payee_payout,
            self.payer_refund,
        );
        verify_ots_signature(
            &self.payer_pubkey,
            TxDomain::Express,
            expected_chain_id,
            &digest,
            &self.payer_sig,
        )?;
        verify_ots_signature(
            &self.payee_pubkey,
            TxDomain::Express,
            expected_chain_id,
            &digest,
            &self.payee_sig,
        )?;
        Ok(digest)
    }
}

/// Per-asset supply conservation audit report.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AssetConservationReport {
    pub asset_id: AssetId,
    pub circulating_balances: u64,
    pub stream_escrow_locked: u64,
    pub turnstile_backing_locked: u64,
    pub total_burned: u64,
    pub total_minted: u64,
    pub supply_cap: Option<u64>,
}

// ============================================================================
// MultiAssetLedger
// ============================================================================

/// Post-quantum multi-asset ledger enforcing exact per-asset supply conservation, zero
/// cross-asset bleed, WOTS+ anti-replay, asset-scoped AI agent caps, and streaming channel hooks.
#[derive(Debug, Clone)]
pub struct MultiAssetLedger {
    chain_id: u64,
    assets: BTreeMap<AssetId, VernamAsset>,
    balances: BTreeMap<(AssetId, VernamAddress), u64>,
    nonces: BTreeMap<VernamAddress, u64>,
    spent_leaves: SpentLeafRegistry,
    agent_caps: BTreeMap<[u8; 32], AssetAgentCap>,
    registered_cert_ids: BTreeSet<[u8; 32]>,
    stream_escrows: BTreeMap<[u8; 32], MultiAssetStreamEscrow>,
    last_observed_epoch: u64,
}

impl MultiAssetLedger {
    /// Create a new [`MultiAssetLedger`] pre-seeded with native immutable `AssetId::VRNM`.
    pub fn new(chain_id: u64) -> Self {
        let mut assets = BTreeMap::new();
        let vrnm_manifest = AssetManifest {
            version: ASSET_MANIFEST_VERSION,
            symbol: "VRNM".to_owned(),
            name: "Vernam Native".to_owned(),
            decimals: 8,
            creator: VernamAddress::ZERO,
            creator_nonce: 0,
            supply_policy: AssetSupplyPolicy::TailEmission {
                initial_supply: 0,
                epoch_tail: 1,
                max_pre_tail: 21_000_000_0000_0000,
            },
            privacy_mode: AssetPrivacyMode::ExpressPublic,
            controls: AssetControls::trustless_immutable(0),
            metadata_hash: [0u8; 32],
        };
        assets.insert(
            AssetId::VRNM,
            VernamAsset {
                asset_id: AssetId::VRNM,
                manifest: vrnm_manifest,
                total_minted: 0,
                total_burned: 0,
                paused: false,
                allowlist: BTreeSet::new(),
                last_tail_epoch: None,
                backing_locked: 0,
            },
        );
        Self {
            chain_id,
            assets,
            balances: BTreeMap::new(),
            nonces: BTreeMap::new(),
            spent_leaves: SpentLeafRegistry::default(),
            agent_caps: BTreeMap::new(),
            registered_cert_ids: BTreeSet::new(),
            stream_escrows: BTreeMap::new(),
            last_observed_epoch: 0,
        }
    }

    #[inline]
    pub const fn chain_id(&self) -> u64 {
        self.chain_id
    }

    /// Credit genesis native `VRNM` balance (preserving exact conservation).
    pub fn genesis_mint_vrnm(
        &mut self,
        to: VernamAddress,
        amount: u64,
    ) -> Result<(), SovereignAssetError> {
        if amount == 0 {
            return Err(SovereignAssetError::InvalidAmount(
                "genesis_mint_vrnm amount must be > 0",
            ));
        }
        let vrnm = self
            .assets
            .get_mut(&AssetId::VRNM)
            .ok_or(SovereignAssetError::AssetNotFound(AssetId::VRNM))?;
        let new_minted = vrnm
            .total_minted
            .checked_add(amount)
            .ok_or(SovereignAssetError::ArithmeticOverflow("vrnm.total_minted"))?;
        let bal = self.balances.get(&(AssetId::VRNM, to)).copied().unwrap_or(0);
        let new_bal = bal
            .checked_add(amount)
            .ok_or(SovereignAssetError::ArithmeticOverflow("vrnm.balance"))?;
        vrnm.total_minted = new_minted;
        self.balances.insert((AssetId::VRNM, to), new_bal);
        Ok(())
    }

    /// Query balance for `(asset_id, account)`.
    pub fn balance_of(&self, asset_id: AssetId, account: VernamAddress) -> u64 {
        self.balances.get(&(asset_id, account)).copied().unwrap_or(0)
    }

    /// Query registered [`VernamAsset`] metadata and live counters.
    pub fn asset(&self, asset_id: AssetId) -> Option<&VernamAsset> {
        self.assets.get(&asset_id)
    }

    /// Query next expected anti-replay nonce for `account`.
    pub fn nonce_of(&self, account: VernamAddress) -> u64 {
        self.nonces.get(&account).copied().unwrap_or(0)
    }

    /// Query registered [`AssetAgentCap`].
    pub fn agent_cap(&self, cap_id: &[u8; 32]) -> Option<&AssetAgentCap> {
        self.agent_caps.get(cap_id)
    }

    /// Query active/settled [`MultiAssetStreamEscrow`] by scoped `(payer, payee, asset_id, channel_id)` (`M-02`).
    pub fn stream_escrow(
        &self,
        payer: VernamAddress,
        payee: VernamAddress,
        asset_id: AssetId,
        channel_id: u64,
    ) -> Option<&MultiAssetStreamEscrow> {
        let key = stream_escrow_key(payer, payee, asset_id, channel_id);
        self.stream_escrows.get(&key)
    }

    /// Register an existing root-signed [`AgentCapabilityCert`] paired with an owner-signed
    /// [`AssetCertBinding`] that cryptographically binds `cert.cert_id` to a single `asset_id`
    /// (`CRIT-07`). Enforces `CAP_DOMAIN_EXPRESS`, tracks both owner OTS leaves in `spent_leaves`,
    /// and prevents registering the same `cert_id` more than once across assets.
    pub fn register_agent_capability_cert(
        &mut self,
        cert: &AgentCapabilityCert,
        binding: &AssetCertBinding,
    ) -> Result<[u8; 32], SovereignAssetError> {
        let asset_id = binding.asset_id;
        if !self.assets.contains_key(&asset_id) {
            return Err(SovereignAssetError::AssetNotFound(asset_id));
        }
        if self.registered_cert_ids.contains(&cert.cert_id) {
            return Err(SovereignAssetError::ReplayDetected(
                "AgentCapabilityCert has already been registered for an asset".into(),
            ));
        }
        let binding_digest = binding.verify(self.chain_id)?;
        let cap = AssetAgentCap::from_agent_capability_cert(cert, binding, self.chain_id)?;
        let cap_id = cap.cap_id;
        if self.agent_caps.contains_key(&cap_id) {
            return Err(SovereignAssetError::ReplayDetected(
                "AssetAgentCap already registered".into(),
            ));
        }
        if cert.owner_sig.leaf_index == binding.owner_binding_sig.leaf_index {
            return Err(SovereignAssetError::ReplayDetected(
                "AgentCapabilityCert and AssetCertBinding must use distinct owner OTS leaves"
                    .into(),
            ));
        }
        self.spent_leaves
            .check_unspent(cap.owner, cert.owner_sig.leaf_index, cert.cert_id)
            .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;
        self.spent_leaves
            .check_unspent(
                cap.owner,
                binding.owner_binding_sig.leaf_index,
                binding_digest,
            )
            .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;

        // All checks passed: burn both owner OTS leaves and register the bound capability.
        self.spent_leaves
            .mark_spent(cap.owner, cert.owner_sig.leaf_index, cert.cert_id)
            .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;
        self.spent_leaves
            .mark_spent(
                cap.owner,
                binding.owner_binding_sig.leaf_index,
                binding_digest,
            )
            .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;
        self.registered_cert_ids.insert(cert.cert_id);
        self.agent_caps.insert(cap_id, cap);
        Ok(cap_id)
    }

    /// Execute a WOTS+/OTS-authenticated [`SignedAssetOp`] atomically against consensus
    /// `current_epoch` (`HIGH-03`).
    pub fn apply_signed_op(
        &mut self,
        op: &SignedAssetOp,
        current_epoch: u64,
    ) -> Result<AssetOpReceipt, SovereignAssetError> {
        if current_epoch < self.last_observed_epoch {
            return Err(SovereignAssetError::PolicyViolation(format!(
                "consensus epoch regression: {current_epoch} < {}",
                self.last_observed_epoch
            )));
        }
        let (signer, op_digest) = op.verify(self.chain_id)?;

        // Anti-replay: verify OTS leaf has not been spent AND monotonic account nonce matches.
        self.spent_leaves
            .check_unspent(signer, op.signature.leaf_index, op_digest)
            .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;

        let expected_nonce = self.nonce_of(signer);
        if op.nonce != expected_nonce {
            return Err(SovereignAssetError::InvalidNonce {
                expected: expected_nonce,
                got: op.nonce,
            });
        }
        let next_nonce = expected_nonce
            .checked_add(1)
            .ok_or(SovereignAssetError::ArithmeticOverflow("account_nonce"))?;

        let receipt = match &op.payload {
            AssetOpPayload::CreateAsset {
                manifest,
                initial_recipient,
            } => self.exec_create_asset(signer, manifest, *initial_recipient)?,
            AssetOpPayload::Transfer {
                asset_id,
                to,
                amount,
                ..
            } => self.exec_transfer(*asset_id, signer, *to, *amount)?,
            AssetOpPayload::Mint {
                asset_id,
                to,
                amount,
                epoch,
            } => self.exec_mint(signer, *asset_id, *to, *amount, *epoch, current_epoch)?,
            AssetOpPayload::Burn { asset_id, amount } => {
                self.exec_burn(signer, *asset_id, *amount)?
            }
            AssetOpPayload::ApproveAgentCap {
                asset_id,
                agent_pubkey,
                max_total_budget,
                max_per_tx,
                max_per_epoch,
                epoch_start,
                epoch_end,
                allowed_recipients,
                linked_cert_id,
            } => self.exec_approve_agent_cap(
                signer,
                op.signer_pubkey,
                op.nonce,
                *asset_id,
                *agent_pubkey,
                *max_total_budget,
                *max_per_tx,
                *max_per_epoch,
                *epoch_start,
                *epoch_end,
                allowed_recipients,
                *linked_cert_id,
            )?,
            AssetOpPayload::AgentTransfer {
                cap_id,
                asset_id,
                to,
                amount,
                epoch,
                ..
            } => self.exec_agent_transfer(
                signer,
                *cap_id,
                *asset_id,
                *to,
                *amount,
                *epoch,
                current_epoch,
            )?,
            AssetOpPayload::SetPaused { asset_id, paused } => {
                self.exec_set_paused(signer, *asset_id, *paused)?
            }
            AssetOpPayload::SetAllowlist {
                asset_id,
                account,
                allowed,
            } => self.exec_set_allowlist(signer, *asset_id, *account, *allowed)?,
            AssetOpPayload::RevokeAgentCap { cap_id } => {
                self.exec_revoke_agent_cap(signer, *cap_id)?
            }
        };

        // Mark OTS leaf permanently spent and advance account nonce + consensus epoch only after execution succeeds.
        self.spent_leaves
            .mark_spent(signer, op.signature.leaf_index, op_digest)
            .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;
        self.nonces.insert(signer, next_nonce);
        self.last_observed_epoch = current_epoch;
        Ok(receipt)
    }

    fn exec_create_asset(
        &mut self,
        signer: VernamAddress,
        manifest: &AssetManifest,
        initial_recipient: VernamAddress,
    ) -> Result<AssetOpReceipt, SovereignAssetError> {
        manifest.validate()?;
        if !ct_eq_32(signer.as_bytes(), manifest.creator.as_bytes()) {
            return Err(SovereignAssetError::Unauthorized(
                "CreateAsset signer must match manifest.creator".into(),
            ));
        }
        let asset_id = manifest.derive_asset_id()?;
        if self.assets.contains_key(&asset_id) {
            return Err(SovereignAssetError::AssetAlreadyExists(asset_id));
        }
        if let AssetSupplyPolicy::BackedTurnstile { backing_asset, .. } = manifest.supply_policy {
            if backing_asset.ct_eq(&asset_id) || !self.assets.contains_key(&backing_asset) {
                return Err(SovereignAssetError::AssetNotFound(backing_asset));
            }
            // L-03 & MED-10: Walk the backing chain, forbidding wrapping any asset whose immutable
            // controls disallow turnstile wrapping AND strictly failing closed if adding this
            // wrapper would exceed MAX_BACKED_TURNSTILE_DEPTH (64 total chain nodes including base).
            let mut cur_backing = backing_asset;
            let mut reached_base = false;
            for _ in 0..(MAX_BACKED_TURNSTILE_DEPTH - 1) {
                let backing = self
                    .assets
                    .get(&cur_backing)
                    .ok_or(SovereignAssetError::AssetNotFound(cur_backing))?;
                if !backing.manifest.controls.allow_turnstile_wrapping {
                    return Err(SovereignAssetError::PolicyViolation(
                        "backing asset disallows BackedTurnstile wrapping (allow_turnstile_wrapping=false)".into(),
                    ));
                }
                match backing.manifest.supply_policy {
                    AssetSupplyPolicy::BackedTurnstile {
                        backing_asset: next_backing,
                        ..
                    } => {
                        cur_backing = next_backing;
                    }
                    _ => {
                        reached_base = true;
                        break;
                    }
                }
            }
            if !reached_base {
                return Err(SovereignAssetError::PolicyViolation(
                    "BackedTurnstile nesting depth exceeds safe limit".into(),
                ));
            }
        }
        let initial_minted = match manifest.supply_policy {
            AssetSupplyPolicy::FixedCap { initial_supply } => initial_supply,
            AssetSupplyPolicy::TailEmission { initial_supply, .. } => initial_supply,
            AssetSupplyPolicy::CappedMintable { .. } | AssetSupplyPolicy::BackedTurnstile { .. } => {
                0
            }
        };
        let mut allowlist = BTreeSet::new();
        if manifest.controls.allowlist_only {
            allowlist.insert(manifest.creator);
            if initial_minted > 0 {
                allowlist.insert(initial_recipient);
            }
            if let Some(ctrl) = manifest.controls.controller {
                allowlist.insert(ctrl);
            }
        }
        let record = VernamAsset {
            asset_id,
            manifest: manifest.clone(),
            total_minted: initial_minted,
            total_burned: 0,
            paused: false,
            allowlist,
            last_tail_epoch: None,
            backing_locked: 0,
        };
        self.assets.insert(asset_id, record);
        if initial_minted > 0 {
            self.balances
                .insert((asset_id, initial_recipient), initial_minted);
        }
        Ok(AssetOpReceipt::AssetCreated {
            asset_id,
            initial_minted,
        })
    }

    fn compute_transfer_split(
        burn_bps: u16,
        amount: u64,
    ) -> Result<(u64, u64), SovereignAssetError> {
        if burn_bps == 0 || amount == 0 {
            return Ok((amount, 0));
        }
        // MED-02: Ceiling division whenever burn_bps > 0 eliminates dust-splitting fee evasion.
        let prod = (u128::from(amount))
            .checked_mul(u128::from(burn_bps))
            .ok_or(SovereignAssetError::ArithmeticOverflow("burn_bps_mul"))?;
        let burned_u128 = prod.div_ceil(u128::from(MAX_BURN_BPS));
        let burned = u64::try_from(burned_u128)
            .map_err(|_| SovereignAssetError::ArithmeticOverflow("burn_bps_cast"))?;
        let net_received = amount
            .checked_sub(burned)
            .ok_or(SovereignAssetError::ArithmeticOverflow("net_received"))?;
        Ok((net_received, burned))
    }

    fn check_asset_participants(
        asset: &VernamAsset,
        participants: &[VernamAddress],
    ) -> Result<(), SovereignAssetError> {
        if asset.paused {
            return Err(SovereignAssetError::AssetPaused(asset.asset_id));
        }
        if asset.manifest.controls.allowlist_only {
            for &acct in participants {
                if !asset.allowlist.contains(&acct) {
                    return Err(SovereignAssetError::NotAllowlisted {
                        asset_id: asset.asset_id,
                        account: acct,
                    });
                }
            }
        }
        Ok(())
    }

    /// Walk `asset_id` and every ancestor `BackedTurnstile` `backing_asset` to enforce `paused`
    /// and `allowlist_only` transitively (`CRIT-09`).
    fn check_backing_chain_controls(
        &self,
        asset_id: AssetId,
        participants: &[VernamAddress],
    ) -> Result<(), SovereignAssetError> {
        let mut cur_id = asset_id;
        for _ in 0..MAX_BACKED_TURNSTILE_DEPTH {
            let asset = self
                .assets
                .get(&cur_id)
                .ok_or(SovereignAssetError::AssetNotFound(cur_id))?;
            Self::check_asset_participants(asset, participants)?;
            match asset.manifest.supply_policy {
                AssetSupplyPolicy::BackedTurnstile { backing_asset, .. } => {
                    cur_id = backing_asset;
                }
                _ => return Ok(()),
            }
        }
        Err(SovereignAssetError::PolicyViolation(
            "BackedTurnstile nesting depth exceeds safe limit".into(),
        ))
    }

    fn exec_transfer_core(
        &mut self,
        asset_id: AssetId,
        from: VernamAddress,
        to: VernamAddress,
        amount: u64,
    ) -> Result<(u64, u64), SovereignAssetError> {
        if amount == 0 {
            return Err(SovereignAssetError::InvalidAmount(
                "transfer amount must be > 0",
            ));
        }
        self.check_backing_chain_controls(asset_id, &[from, to])?;
        let asset = self
            .assets
            .get(&asset_id)
            .ok_or(SovereignAssetError::AssetNotFound(asset_id))?;
        let burn_bps = asset.manifest.controls.burn_bps;
        let (net_received, burned_fee) = Self::compute_transfer_split(burn_bps, amount)?;

        let from_bal = self.balance_of(asset_id, from);
        let next_from_bal = from_bal.checked_sub(amount).ok_or(
            SovereignAssetError::InsufficientBalance {
                asset_id,
                have: from_bal,
                need: amount,
            },
        )?;
        let next_burned = asset
            .total_burned
            .checked_add(burned_fee)
            .ok_or(SovereignAssetError::ArithmeticOverflow("total_burned"))?;

        // Handle self-transfer cleanly without double-counting.
        let to_base = if ct_eq_32(from.as_bytes(), to.as_bytes()) {
            next_from_bal
        } else {
            self.balance_of(asset_id, to)
        };
        let next_to_bal = to_base
            .checked_add(net_received)
            .ok_or(SovereignAssetError::ArithmeticOverflow("recipient_balance"))?;

        if next_from_bal == 0 {
            self.balances.remove(&(asset_id, from));
        } else {
            self.balances.insert((asset_id, from), next_from_bal);
        }
        if next_to_bal > 0 {
            self.balances.insert((asset_id, to), next_to_bal);
        }
        if let Some(a) = self.assets.get_mut(&asset_id) {
            a.total_burned = next_burned;
        }
        Ok((net_received, burned_fee))
    }

    fn exec_transfer(
        &mut self,
        asset_id: AssetId,
        from: VernamAddress,
        to: VernamAddress,
        amount: u64,
    ) -> Result<AssetOpReceipt, SovereignAssetError> {
        let (net_received, burned_fee) = self.exec_transfer_core(asset_id, from, to, amount)?;
        Ok(AssetOpReceipt::Transferred {
            asset_id,
            from,
            to,
            net_received,
            burned_fee,
        })
    }

    fn compute_exact_backing_amount(
        amount: u64,
        ratio_num: u64,
        ratio_den: u64,
    ) -> Result<u64, SovereignAssetError> {
        let numerator = u128::from(amount)
            .checked_mul(u128::from(ratio_den))
            .ok_or(SovereignAssetError::ArithmeticOverflow("backing_ratio_mul"))?;
        let denom = u128::from(ratio_num);
        if !numerator.is_multiple_of(denom) {
            return Err(SovereignAssetError::PolicyViolation(
                "BackedTurnstile amount must convert at an exact integer backing ratio".into(),
            ));
        }
        let req = numerator / denom;
        let backing = u64::try_from(req)
            .map_err(|_| SovereignAssetError::ArithmeticOverflow("backing_amount_u64"))?;
        if backing == 0 {
            return Err(SovereignAssetError::InvalidAmount(
                "backing amount must be > 0",
            ));
        }
        Ok(backing)
    }

    fn exec_mint(
        &mut self,
        signer: VernamAddress,
        asset_id: AssetId,
        to: VernamAddress,
        amount: u64,
        epoch: u64,
        current_epoch: u64,
    ) -> Result<AssetOpReceipt, SovereignAssetError> {
        if amount == 0 {
            return Err(SovereignAssetError::InvalidAmount(
                "mint amount must be > 0",
            ));
        }
        // HIGH-03: Enforce caller-supplied payload epoch matches consensus current_epoch.
        if epoch != current_epoch {
            return Err(SovereignAssetError::PolicyViolation(format!(
                "Mint payload epoch {epoch} does not match consensus current_epoch {current_epoch}"
            )));
        }
        if asset_id.is_vrnm() {
            return Err(SovereignAssetError::PolicyViolation(
                "native VRNM cannot be minted via custom asset Mint op".into(),
            ));
        }
        let asset = self
            .assets
            .get(&asset_id)
            .ok_or(SovereignAssetError::AssetNotFound(asset_id))?
            .clone();
        if asset.paused {
            return Err(SovereignAssetError::AssetPaused(asset_id));
        }
        if asset.manifest.controls.allowlist_only && !asset.allowlist.contains(&to) {
            return Err(SovereignAssetError::NotAllowlisted {
                asset_id,
                account: to,
            });
        }

        let mut backing_to_lock: Option<(AssetId, u64, u64)> = None;
        let mut update_tail_epoch: Option<u64> = None;

        match asset.manifest.supply_policy {
            AssetSupplyPolicy::FixedCap { .. } => {
                return Err(SovereignAssetError::PolicyViolation(
                    "FixedCap asset permanently forbids minting after creation".into(),
                ));
            }
            AssetSupplyPolicy::CappedMintable { max_supply, minter } => {
                if !ct_eq_32(signer.as_bytes(), minter.as_bytes()) {
                    return Err(SovereignAssetError::Unauthorized(
                        "only designated minter can mint CappedMintable asset".into(),
                    ));
                }
                let next_minted = asset
                    .total_minted
                    .checked_add(amount)
                    .ok_or(SovereignAssetError::ArithmeticOverflow("total_minted"))?;
                if next_minted > max_supply {
                    return Err(SovereignAssetError::SupplyCapExceeded {
                        asset_id,
                        attempted: next_minted,
                        cap: max_supply,
                    });
                }
            }
            AssetSupplyPolicy::TailEmission {
                epoch_tail,
                max_pre_tail,
                ..
            } => {
                if !ct_eq_32(signer.as_bytes(), asset.manifest.creator.as_bytes()) {
                    return Err(SovereignAssetError::Unauthorized(
                        "only creator can trigger TailEmission mint".into(),
                    ));
                }
                if asset.total_minted < max_pre_tail {
                    let next_minted = asset
                        .total_minted
                        .checked_add(amount)
                        .ok_or(SovereignAssetError::ArithmeticOverflow("total_minted"))?;
                    if next_minted > max_pre_tail {
                        return Err(SovereignAssetError::SupplyCapExceeded {
                            asset_id,
                            attempted: next_minted,
                            cap: max_pre_tail,
                        });
                    }
                } else {
                    if let Some(prev_ep) = asset.last_tail_epoch
                        && current_epoch <= prev_ep
                    {
                        return Err(SovereignAssetError::PolicyViolation(format!(
                            "TailEmission already claimed for epoch <= {prev_ep}"
                        )));
                    }
                    if amount > epoch_tail {
                        return Err(SovereignAssetError::SupplyCapExceeded {
                            asset_id,
                            attempted: amount,
                            cap: epoch_tail,
                        });
                    }
                    update_tail_epoch = Some(current_epoch);
                }
            }
            AssetSupplyPolicy::BackedTurnstile {
                backing_asset,
                ratio_num,
                ratio_den,
            } => {
                // CRIT-09 & MED-10: Check `asset_id` uniformly across create/mint/transfer/burn
                // so depth-limit enforcement is 100% consistent.
                self.check_backing_chain_controls(asset_id, &[signer, to])?;
                let backing = self
                    .assets
                    .get(&backing_asset)
                    .ok_or(SovereignAssetError::AssetNotFound(backing_asset))?;
                let backing_req =
                    Self::compute_exact_backing_amount(amount, ratio_num, ratio_den)?;
                let (_, backing_burn_fee) =
                    Self::compute_transfer_split(backing.manifest.controls.burn_bps, backing_req)?;
                let total_backing_debit = backing_req
                    .checked_add(backing_burn_fee)
                    .ok_or(SovereignAssetError::ArithmeticOverflow("backing_total_debit"))?;
                let have_backing = self.balance_of(backing_asset, signer);
                if have_backing < total_backing_debit {
                    return Err(SovereignAssetError::InsufficientBalance {
                        asset_id: backing_asset,
                        have: have_backing,
                        need: total_backing_debit,
                    });
                }
                backing_to_lock = Some((backing_asset, backing_req, backing_burn_fee));
            }
        }

        let next_minted = asset
            .total_minted
            .checked_add(amount)
            .ok_or(SovereignAssetError::ArithmeticOverflow("total_minted"))?;
        let next_to_bal = self
            .balance_of(asset_id, to)
            .checked_add(amount)
            .ok_or(SovereignAssetError::ArithmeticOverflow("mint_recipient_bal"))?;

        let mut locked_now = 0u64;
        if let Some((backing_asset, backing_req, backing_burn_fee)) = backing_to_lock {
            let total_backing_debit = backing_req
                .checked_add(backing_burn_fee)
                .ok_or(SovereignAssetError::ArithmeticOverflow("backing_total_debit"))?;
            let next_backing_locked = asset
                .backing_locked
                .checked_add(backing_req)
                .ok_or(SovereignAssetError::ArithmeticOverflow("backing_locked"))?;
            let next_backing_burned = self
                .assets
                .get(&backing_asset)
                .ok_or(SovereignAssetError::AssetNotFound(backing_asset))?
                .total_burned
                .checked_add(backing_burn_fee)
                .ok_or(SovereignAssetError::ArithmeticOverflow("backing_total_burned"))?;
            let next_signer_backing = self
                .balance_of(backing_asset, signer)
                .checked_sub(total_backing_debit)
                .ok_or(SovereignAssetError::ArithmeticOverflow("signer_backing"))?;
            if next_signer_backing == 0 {
                self.balances.remove(&(backing_asset, signer));
            } else {
                self.balances
                    .insert((backing_asset, signer), next_signer_backing);
            }
            if let Some(b) = self.assets.get_mut(&backing_asset) {
                b.total_burned = next_backing_burned;
            }
            if let Some(a) = self.assets.get_mut(&asset_id) {
                a.backing_locked = next_backing_locked;
            }
            locked_now = backing_req;
        }

        if let Some(a) = self.assets.get_mut(&asset_id) {
            a.total_minted = next_minted;
            if let Some(ep) = update_tail_epoch {
                a.last_tail_epoch = Some(ep);
            }
        }
        self.balances.insert((asset_id, to), next_to_bal);

        Ok(AssetOpReceipt::Minted {
            asset_id,
            to,
            amount,
            backing_locked: locked_now,
        })
    }

    fn exec_burn(
        &mut self,
        signer: VernamAddress,
        asset_id: AssetId,
        amount: u64,
    ) -> Result<AssetOpReceipt, SovereignAssetError> {
        if amount == 0 {
            return Err(SovereignAssetError::InvalidAmount(
                "burn amount must be > 0",
            ));
        }
        // CRIT-09: Enforce paused and allowlist_only on the asset AND its backing chain.
        self.check_backing_chain_controls(asset_id, &[signer])?;
        let asset = self
            .assets
            .get(&asset_id)
            .ok_or(SovereignAssetError::AssetNotFound(asset_id))?
            .clone();
        let from_bal = self.balance_of(asset_id, signer);
        let next_from_bal = from_bal.checked_sub(amount).ok_or(
            SovereignAssetError::InsufficientBalance {
                asset_id,
                have: from_bal,
                need: amount,
            },
        )?;
        let next_burned = asset
            .total_burned
            .checked_add(amount)
            .ok_or(SovereignAssetError::ArithmeticOverflow("total_burned"))?;

        let mut released_backing = 0u64;
        if let AssetSupplyPolicy::BackedTurnstile {
            backing_asset,
            ratio_num,
            ratio_den,
        } = asset.manifest.supply_policy
        {
            let backing_out = Self::compute_exact_backing_amount(amount, ratio_num, ratio_den)?;
            let next_locked = asset.backing_locked.checked_sub(backing_out).ok_or(
                SovereignAssetError::ConservationViolation(
                    "BackedTurnstile backing_locked underflow on burn".into(),
                ),
            )?;
            let backing_burn_bps = self
                .assets
                .get(&backing_asset)
                .ok_or(SovereignAssetError::AssetNotFound(backing_asset))?
                .manifest
                .controls
                .burn_bps;
            let (net_backing_out, backing_burn_fee) =
                Self::compute_transfer_split(backing_burn_bps, backing_out)?;
            let next_backing_burned = self
                .assets
                .get(&backing_asset)
                .ok_or(SovereignAssetError::AssetNotFound(backing_asset))?
                .total_burned
                .checked_add(backing_burn_fee)
                .ok_or(SovereignAssetError::ArithmeticOverflow("backing_total_burned"))?;
            let next_signer_backing = self
                .balance_of(backing_asset, signer)
                .checked_add(net_backing_out)
                .ok_or(SovereignAssetError::ArithmeticOverflow(
                    "backing_release_bal",
                ))?;
            if let Some(a) = self.assets.get_mut(&asset_id) {
                a.backing_locked = next_locked;
            }
            if let Some(b) = self.assets.get_mut(&backing_asset) {
                b.total_burned = next_backing_burned;
            }
            if next_signer_backing > 0 {
                self.balances
                    .insert((backing_asset, signer), next_signer_backing);
            }
            released_backing = net_backing_out;
        }

        if next_from_bal == 0 {
            self.balances.remove(&(asset_id, signer));
        } else {
            self.balances.insert((asset_id, signer), next_from_bal);
        }
        if let Some(a) = self.assets.get_mut(&asset_id) {
            a.total_burned = next_burned;
        }

        Ok(AssetOpReceipt::Burned {
            asset_id,
            from: signer,
            amount,
            backing_released: released_backing,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn exec_approve_agent_cap(
        &mut self,
        owner: VernamAddress,
        owner_pubkey: OtsPublicKey,
        nonce: u64,
        asset_id: AssetId,
        agent_pubkey: OtsPublicKey,
        max_total_budget: u64,
        max_per_tx: u64,
        max_per_epoch: u64,
        epoch_start: u64,
        epoch_end: u64,
        allowed_recipients: &[VernamAddress],
        linked_cert_id: Option<[u8; 32]>,
    ) -> Result<AssetOpReceipt, SovereignAssetError> {
        if !self.assets.contains_key(&asset_id) {
            return Err(SovereignAssetError::AssetNotFound(asset_id));
        }
        if epoch_start > epoch_end
            || max_per_tx == 0
            || max_per_tx > max_per_epoch
            || max_per_epoch > max_total_budget
        {
            return Err(SovereignAssetError::CapViolation(
                "invalid capability budget or epoch window monotonicity".into(),
            ));
        }
        if allowed_recipients.len() > MAX_CAP_ALLOWED_RECIPIENTS {
            return Err(SovereignAssetError::SizeLimitExceeded {
                actual: allowed_recipients.len(),
                max: MAX_CAP_ALLOWED_RECIPIENTS,
            });
        }
        let agent = agent_pubkey.address();
        let header = SessionDelegationHeader {
            chain_id: self.chain_id,
            shard_id: 0,
            epoch_start,
            epoch_end,
            max_spend_cap: max_total_budget,
            allowed_lane: CAP_DOMAIN_EXPRESS | CAP_DOMAIN_STREAM_CHANNEL,
            session_key_root: agent_pubkey.root,
        };
        let cap_id = AssetAgentCap::derive_cap_id(
            asset_id,
            owner,
            agent,
            &header,
            max_per_tx,
            max_per_epoch,
            nonce,
        );
        if self.agent_caps.contains_key(&cap_id) {
            return Err(SovereignAssetError::ReplayDetected(
                "duplicate AssetAgentCap id".into(),
            ));
        }
        let mut sorted_recips = allowed_recipients.to_vec();
        sorted_recips.sort();
        sorted_recips.dedup();
        self.agent_caps.insert(
            cap_id,
            AssetAgentCap {
                cap_id,
                asset_id,
                owner,
                owner_pubkey,
                agent,
                agent_pubkey,
                header,
                max_per_tx,
                max_per_epoch,
                allowed_recipients: sorted_recips,
                linked_cert_id,
                spent_total: 0,
                spent_by_epoch: BTreeMap::new(),
                revoked: false,
            },
        );
        Ok(AssetOpReceipt::AgentCapApproved { cap_id, asset_id })
    }

    #[allow(clippy::too_many_arguments)]
    fn exec_agent_transfer(
        &mut self,
        agent_caller: VernamAddress,
        cap_id: [u8; 32],
        asset_id: AssetId,
        to: VernamAddress,
        amount: u64,
        epoch: u64,
        current_epoch: u64,
    ) -> Result<AssetOpReceipt, SovereignAssetError> {
        // HIGH-03: Enforce payload epoch matches consensus current_epoch.
        if epoch != current_epoch {
            return Err(SovereignAssetError::CapViolation(format!(
                "AgentTransfer payload epoch {epoch} does not match consensus current_epoch {current_epoch}"
            )));
        }
        let cap = self
            .agent_caps
            .get(&cap_id)
            .ok_or(SovereignAssetError::CapNotFound(cap_id))?;
        let owner = cap.owner;
        let (next_total, next_epoch) =
            cap.check_spend(agent_caller, asset_id, to, amount, current_epoch)?;
        let (net_received, burned_fee) = self.exec_transfer_core(asset_id, owner, to, amount)?;
        if let Some(c) = self.agent_caps.get_mut(&cap_id) {
            c.spent_total = next_total;
            c.spent_by_epoch.insert(current_epoch, next_epoch);
        }
        Ok(AssetOpReceipt::AgentTransferred {
            cap_id,
            asset_id,
            owner,
            to,
            net_received,
            burned_fee,
        })
    }

    fn exec_set_paused(
        &mut self,
        signer: VernamAddress,
        asset_id: AssetId,
        paused: bool,
    ) -> Result<AssetOpReceipt, SovereignAssetError> {
        let asset = self
            .assets
            .get_mut(&asset_id)
            .ok_or(SovereignAssetError::AssetNotFound(asset_id))?;
        if !asset.manifest.controls.can_pause {
            return Err(SovereignAssetError::PolicyViolation(
                "asset is immutably non-pausable".into(),
            ));
        }
        let Some(ctrl) = asset.manifest.controls.controller else {
            return Err(SovereignAssetError::PolicyViolation(
                "asset has no controller".into(),
            ));
        };
        if !ct_eq_32(signer.as_bytes(), ctrl.as_bytes()) {
            return Err(SovereignAssetError::Unauthorized(
                "only asset controller can pause/unpause".into(),
            ));
        }
        asset.paused = paused;
        Ok(AssetOpReceipt::PauseUpdated { asset_id, paused })
    }

    fn exec_set_allowlist(
        &mut self,
        signer: VernamAddress,
        asset_id: AssetId,
        account: VernamAddress,
        allowed: bool,
    ) -> Result<AssetOpReceipt, SovereignAssetError> {
        let asset = self
            .assets
            .get_mut(&asset_id)
            .ok_or(SovereignAssetError::AssetNotFound(asset_id))?;
        if !asset.manifest.controls.allowlist_only {
            return Err(SovereignAssetError::PolicyViolation(
                "asset does not have allowlist_only enabled".into(),
            ));
        }
        let Some(ctrl) = asset.manifest.controls.controller else {
            return Err(SovereignAssetError::PolicyViolation(
                "asset has no controller".into(),
            ));
        };
        if !ct_eq_32(signer.as_bytes(), ctrl.as_bytes()) {
            return Err(SovereignAssetError::Unauthorized(
                "only asset controller can modify allowlist".into(),
            ));
        }
        if allowed {
            asset.allowlist.insert(account);
        } else {
            asset.allowlist.remove(&account);
        }
        Ok(AssetOpReceipt::AllowlistUpdated {
            asset_id,
            account,
            allowed,
        })
    }

    fn exec_revoke_agent_cap(
        &mut self,
        signer: VernamAddress,
        cap_id: [u8; 32],
    ) -> Result<AssetOpReceipt, SovereignAssetError> {
        let cap = self
            .agent_caps
            .get_mut(&cap_id)
            .ok_or(SovereignAssetError::CapNotFound(cap_id))?;
        if !ct_eq_32(signer.as_bytes(), cap.owner.as_bytes()) {
            return Err(SovereignAssetError::Unauthorized(
                "only capability owner can revoke".into(),
            ));
        }
        cap.revoked = true;
        Ok(AssetOpReceipt::AgentCapRevoked { cap_id })
    }

    // ------------------------------------------------------------------------
    // Native Multi-Asset ItStreamChannel Settlement Hooks
    // ------------------------------------------------------------------------

    /// Lock `deposit + cheater_bond` of ANY [`AssetId`] into an on-chain streaming channel escrow,
    /// requiring a valid payer WOTS+ signature ([`SignedStreamOpenAuth`]) tracked in `spent_leaves`
    /// (`CRIT-08`).
    pub fn open_stream_channel(
        &mut self,
        open_auth: &SignedStreamOpenAuth,
    ) -> Result<(), SovereignAssetError> {
        let (payer, open_digest) = open_auth.verify(self.chain_id)?;
        let channel_id = open_auth.channel_id;
        let asset_id = open_auth.asset_id;
        let payee = open_auth.payee;
        let deposit = open_auth.deposit;
        let cheater_bond = open_auth.cheater_bond;

        let escrow_key = stream_escrow_key(payer, payee, asset_id, channel_id);
        if deposit == 0 {
            return Err(SovereignAssetError::StreamEscrowError(
                "channel deposit must be > 0".into(),
            ));
        }
        if self.stream_escrows.contains_key(&escrow_key) {
            return Err(SovereignAssetError::StreamEscrowError(format!(
                "stream channel {channel_id} already exists for this (payer, payee, asset_id)"
            )));
        }
        self.spent_leaves
            .check_unspent(payer, open_auth.payer_sig.leaf_index, open_digest)
            .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;

        self.check_backing_chain_controls(asset_id, &[payer, payee])?;

        let total_lock = deposit
            .checked_add(cheater_bond)
            .ok_or(SovereignAssetError::ArithmeticOverflow("stream_total_lock"))?;
        let payer_bal = self.balance_of(asset_id, payer);
        let next_payer_bal = payer_bal.checked_sub(total_lock).ok_or(
            SovereignAssetError::InsufficientBalance {
                asset_id,
                have: payer_bal,
                need: total_lock,
            },
        )?;

        self.spent_leaves
            .mark_spent(payer, open_auth.payer_sig.leaf_index, open_digest)
            .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;
        if next_payer_bal == 0 {
            self.balances.remove(&(asset_id, payer));
        } else {
            self.balances.insert((asset_id, payer), next_payer_bal);
        }
        self.stream_escrows.insert(
            escrow_key,
            MultiAssetStreamEscrow {
                channel_id,
                asset_id,
                payer,
                payee,
                deposit,
                cheater_bond,
                challenge_window_epochs: open_auth.challenge_window_epochs,
                settled: false,
                pending_unilateral: None,
                slashed_pending_claim: false,
            },
        );
        Ok(())
    }

    /// Settle a multi-asset [`vernam_rs::it_stream_channel::ItStreamChannel`] using its final
    /// [`ChannelSettlement`] and mandatory dual WOTS+-signed [`MultiAssetStreamCloseAuth`] bound
    /// cryptographically to `escrow.asset_id` (`CRIT-08`).
    ///
    /// Enforces:
    /// - Dual payer + payee WOTS+ signatures over `(chain_id, channel_id, asset_id, ...)` with
    ///   both leaves recorded in `spent_leaves` (no unauthenticated `None` theft path).
    /// - Asset `paused` and `allowlist_only` controls (and transitive backing controls).
    /// - Immutable `burn_bps` transfer fee on `payee_payout` with exact conservation.
    pub fn settle_stream_channel(
        &mut self,
        channel_id: u64,
        settlement: &ChannelSettlement,
        coop_auth: &MultiAssetStreamCloseAuth,
    ) -> Result<(), SovereignAssetError> {
        if settlement.channel_id != channel_id {
            return Err(SovereignAssetError::StreamEscrowError(
                "settlement channel_id mismatch".into(),
            ));
        }
        if settlement.slashed_cheater {
            return Err(SovereignAssetError::StreamEscrowError(
                "cooperative stream settlement cannot set slashed_cheater = true".into(),
            ));
        }
        if coop_auth.channel_id != channel_id {
            return Err(SovereignAssetError::StreamEscrowError(
                "MultiAssetStreamCloseAuth channel_id mismatch".into(),
            ));
        }
        let auth_payer = coop_auth.payer_pubkey.address();
        let auth_payee = coop_auth.payee_pubkey.address();
        let escrow_key = stream_escrow_key(auth_payer, auth_payee, coop_auth.asset_id, channel_id);
        let escrow = self
            .stream_escrows
            .get(&escrow_key)
            .ok_or_else(|| {
                SovereignAssetError::StreamEscrowError(format!(
                    "stream channel {channel_id} not found for (payer, payee, asset_id)"
                ))
            })?
            .clone();
        if escrow.settled || escrow.slashed_pending_claim {
            return Err(SovereignAssetError::StreamEscrowError(format!(
                "stream channel {channel_id} already settled or slashed"
            )));
        }

        // Verify mandatory dual WOTS+ close auth bound to `(chain_id, channel_id, asset_id)`.
        if !coop_auth.asset_id.ct_eq(&escrow.asset_id) {
            return Err(SovereignAssetError::StreamEscrowError(
                "MultiAssetStreamCloseAuth asset_id does not match escrowed asset".into(),
            ));
        }
        if !ct_eq_32(auth_payer.as_bytes(), escrow.payer.as_bytes())
            || !ct_eq_32(auth_payee.as_bytes(), escrow.payee.as_bytes())
        {
            return Err(SovereignAssetError::Unauthorized(
                "MultiAssetStreamCloseAuth signer addresses do not match channel participants"
                    .into(),
            ));
        }
        if coop_auth.final_seq != settlement.final_seq
            || coop_auth.payee_payout != settlement.payee_payout
            || coop_auth.payer_refund != settlement.payer_refund
        {
            return Err(SovereignAssetError::StreamEscrowError(
                "MultiAssetStreamCloseAuth state does not match ChannelSettlement".into(),
            ));
        }
        let close_digest = coop_auth.verify(self.chain_id)?;

        let same_party = ct_eq_32(escrow.payer.as_bytes(), escrow.payee.as_bytes());
        if same_party && coop_auth.payer_sig.leaf_index == coop_auth.payee_sig.leaf_index {
            return Err(SovereignAssetError::ReplayDetected(
                "self-channel close must use distinct WOTS+ leaves for payer and payee".into(),
            ));
        }
        self.spent_leaves
            .check_unspent(escrow.payer, coop_auth.payer_sig.leaf_index, close_digest)
            .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;
        self.spent_leaves
            .check_unspent(escrow.payee, coop_auth.payee_sig.leaf_index, close_digest)
            .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;

        // Enforce paused & allowlist_only on escrowed asset (and any backing chain).
        self.check_backing_chain_controls(escrow.asset_id, &[escrow.payer, escrow.payee])?;

        let total_locked = escrow
            .deposit
            .checked_add(escrow.cheater_bond)
            .ok_or(SovereignAssetError::ArithmeticOverflow("escrow_total_locked"))?;
        let dep_sum = settlement
            .payee_payout
            .checked_add(settlement.payer_refund)
            .ok_or(SovereignAssetError::ArithmeticOverflow("coop_sum"))?;
        if dep_sum != escrow.deposit {
            return Err(SovereignAssetError::StreamEscrowError(format!(
                "settlement payout+refund {dep_sum} != deposit {}",
                escrow.deposit
            )));
        }
        let payer_credit = settlement
            .payer_refund
            .checked_add(escrow.cheater_bond)
            .ok_or(SovereignAssetError::ArithmeticOverflow("payer_bond_return"))?;

        self.distribute_stream_settlement_checked(
            &escrow,
            settlement.payee_payout,
            payer_credit,
            total_locked,
        )?;
        self.spent_leaves
            .mark_spent(escrow.payer, coop_auth.payer_sig.leaf_index, close_digest)
            .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;
        self.spent_leaves
            .mark_spent(escrow.payee, coop_auth.payee_sig.leaf_index, close_digest)
            .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;
        if let Some(e) = self.stream_escrows.get_mut(&escrow_key) {
            e.settled = true;
            e.pending_unilateral = None;
        }
        Ok(())
    }

    /// Internal conservation-checked distribution of escrowed multi-asset funds (`H-01`).
    ///
    /// Enforces `burn_bps` on `gross_payee_payout`, verifies `net_payee + payer_credit + burned == total_locked`,
    /// and updates balances and `total_burned` atomically after all overflow checks succeed.
    fn distribute_stream_settlement_checked(
        &mut self,
        escrow: &MultiAssetStreamEscrow,
        gross_payee_payout: u64,
        payer_credit: u64,
        total_locked: u64,
    ) -> Result<(), SovereignAssetError> {
        let burn_bps = self
            .assets
            .get(&escrow.asset_id)
            .ok_or(SovereignAssetError::AssetNotFound(escrow.asset_id))?
            .manifest
            .controls
            .burn_bps;
        let (net_payee_payout, burned_fee) =
            Self::compute_transfer_split(burn_bps, gross_payee_payout)?;
        let next_burned = self
            .assets
            .get(&escrow.asset_id)
            .ok_or(SovereignAssetError::AssetNotFound(escrow.asset_id))?
            .total_burned
            .checked_add(burned_fee)
            .ok_or(SovereignAssetError::ArithmeticOverflow("stream_total_burned"))?;

        let total_out = net_payee_payout
            .checked_add(payer_credit)
            .and_then(|v| v.checked_add(burned_fee))
            .ok_or(SovereignAssetError::ArithmeticOverflow("settlement_total_out"))?;
        if total_out != total_locked {
            return Err(SovereignAssetError::ConservationViolation(
                "stream settlement payout does not conserve locked escrow".into(),
            ));
        }

        let same_party = ct_eq_32(escrow.payer.as_bytes(), escrow.payee.as_bytes());
        if same_party {
            let cur = self.balance_of(escrow.asset_id, escrow.payee);
            let credited = net_payee_payout
                .checked_add(payer_credit)
                .ok_or(SovereignAssetError::ArithmeticOverflow("self_settle_credit"))?;
            let next = cur
                .checked_add(credited)
                .ok_or(SovereignAssetError::ArithmeticOverflow("self_settle_bal"))?;
            if next > 0 {
                self.balances.insert((escrow.asset_id, escrow.payee), next);
            }
        } else {
            let next_payee = self
                .balance_of(escrow.asset_id, escrow.payee)
                .checked_add(net_payee_payout)
                .ok_or(SovereignAssetError::ArithmeticOverflow("payee_settle_bal"))?;
            let next_payer = self
                .balance_of(escrow.asset_id, escrow.payer)
                .checked_add(payer_credit)
                .ok_or(SovereignAssetError::ArithmeticOverflow("payer_settle_bal"))?;
            if next_payee > 0 {
                self.balances
                    .insert((escrow.asset_id, escrow.payee), next_payee);
            }
            if next_payer > 0 {
                self.balances
                    .insert((escrow.asset_id, escrow.payer), next_payer);
            }
        }

        if let Some(a) = self.assets.get_mut(&escrow.asset_id) {
            a.total_burned = next_burned;
        }
        Ok(())
    }

    /// Initiate an authenticated unilateral close on a multi-asset stream escrow (`H-01`).
    ///
    /// Prevents permanent escrow fund lock when a counterparty disappears or refuses to co-sign.
    /// - Payer may initiate any `(payee_payout, payer_refund)` summing to `deposit` and stakes
    ///   `cheater_bond` during `challenge_window_epochs`.
    /// - Payee may initiate with `payee_payout == 0`, or with `payee_payout > 0` accompanied by
    ///   a valid payer-signed [`SignedStreamCheckpoint`] proving `cumulative_paid == payee_payout`.
    pub fn initiate_unilateral_stream_close(
        &mut self,
        claim: &SignedStreamUnilateralCloseAuth,
        current_epoch: u64,
    ) -> Result<(), SovereignAssetError> {
        if current_epoch < self.last_observed_epoch {
            return Err(SovereignAssetError::PolicyViolation(format!(
                "consensus epoch regression: {current_epoch} < {}",
                self.last_observed_epoch
            )));
        }
        let (initiator, claim_digest) = claim.verify(self.chain_id)?;
        let escrow_key = stream_escrow_key(claim.payer, claim.payee, claim.asset_id, claim.channel_id);
        let escrow = self
            .stream_escrows
            .get(&escrow_key)
            .ok_or_else(|| {
                SovereignAssetError::StreamEscrowError(format!(
                    "stream channel {} not found for (payer, payee, asset_id)",
                    claim.channel_id
                ))
            })?
            .clone();
        if escrow.settled || escrow.slashed_pending_claim {
            return Err(SovereignAssetError::StreamEscrowError(
                "stream channel already settled or slashed".into(),
            ));
        }
        if escrow.pending_unilateral.is_some() {
            return Err(SovereignAssetError::StreamEscrowError(
                "unilateral close already pending on this stream channel".into(),
            ));
        }
        // HIGH-16: Enforce exact match against the bounded challenge window pinned at open.
        if claim.challenge_window_epochs != escrow.challenge_window_epochs {
            return Err(SovereignAssetError::StreamEscrowError(format!(
                "unilateral claim challenge_window_epochs {} does not match channel pinned window {}",
                claim.challenge_window_epochs, escrow.challenge_window_epochs
            )));
        }
        let is_payer = ct_eq_32(initiator.as_bytes(), escrow.payer.as_bytes());
        let is_payee = ct_eq_32(initiator.as_bytes(), escrow.payee.as_bytes());
        if !is_payer && !is_payee {
            return Err(SovereignAssetError::Unauthorized(
                "unilateral close initiator must be channel payer or payee".into(),
            ));
        }
        // H-09: Enforce asset pause and allowlist controls on the initiator (and any backing chain)
        // so paused or delisted payers can NEVER start a unilateral close clock to bypass slashing.
        self.check_backing_chain_controls(escrow.asset_id, &[initiator])?;
        let dep_sum = claim
            .payee_payout
            .checked_add(claim.payer_refund)
            .ok_or(SovereignAssetError::ArithmeticOverflow("unilateral_dep_sum"))?;
        if dep_sum != escrow.deposit {
            return Err(SovereignAssetError::StreamEscrowError(
                "unilateral claim payee_payout + payer_refund != deposit".into(),
            ));
        }
        let mut backing_ckpt_leaf: Option<(VernamAddress, u32, [u8; 32])> = None;
        if !is_payer && claim.payee_payout > 0 {
            let ckpt = claim.backing_checkpoint.as_ref().ok_or_else(|| {
                SovereignAssetError::StreamEscrowError(
                    "payee unilateral close with payee_payout > 0 requires payer-signed SignedStreamCheckpoint".into(),
                )
            })?;
            let (ckpt_payer, ckpt_digest) = ckpt.verify(self.chain_id)?;
            if !ct_eq_32(ckpt_payer.as_bytes(), escrow.payer.as_bytes())
                || !ct_eq_32(ckpt.payee.as_bytes(), escrow.payee.as_bytes())
                || !ckpt.asset_id.ct_eq(&escrow.asset_id)
                || ckpt.channel_id != escrow.channel_id
            {
                return Err(SovereignAssetError::Unauthorized(
                    "backing checkpoint does not match channel participants or asset_id".into(),
                ));
            }
            if ckpt.cumulative_paid != claim.payee_payout || ckpt.seq != claim.claimed_seq {
                return Err(SovereignAssetError::StreamEscrowError(
                    "backing checkpoint terms do not match unilateral claim".into(),
                ));
            }
            // M-04: Enforce SpentLeafRegistry replay protection on SignedStreamCheckpoint leaf.
            if ct_eq_32(initiator.as_bytes(), ckpt_payer.as_bytes())
                && claim.initiator_sig.leaf_index == ckpt.payer_sig.leaf_index
            {
                return Err(SovereignAssetError::ReplayDetected(
                    "backing checkpoint must use a distinct WOTS+ leaf from unilateral close auth"
                        .into(),
                ));
            }
            self.spent_leaves
                .check_unspent(ckpt_payer, ckpt.payer_sig.leaf_index, ckpt_digest)
                .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;
            backing_ckpt_leaf = Some((ckpt_payer, ckpt.payer_sig.leaf_index, ckpt_digest));
        }
        self.spent_leaves
            .check_unspent(initiator, claim.initiator_sig.leaf_index, claim_digest)
            .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;
        let mature_at_epoch = current_epoch
            .checked_add(escrow.challenge_window_epochs)
            .ok_or(SovereignAssetError::ArithmeticOverflow("mature_at_epoch"))?;
        if mature_at_epoch == u64::MAX {
            return Err(SovereignAssetError::ArithmeticOverflow(
                "mature_at_epoch_unreachable",
            ));
        }
        self.spent_leaves
            .mark_spent(initiator, claim.initiator_sig.leaf_index, claim_digest)
            .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;
        if let Some((ckpt_payer, ckpt_leaf, ckpt_digest)) = backing_ckpt_leaf {
            self.spent_leaves
                .mark_spent(ckpt_payer, ckpt_leaf, ckpt_digest)
                .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;
        }
        if let Some(e) = self.stream_escrows.get_mut(&escrow_key) {
            e.pending_unilateral = Some(PendingMultiAssetStreamClose {
                initiator_is_payer: is_payer,
                claimed_seq: claim.claimed_seq,
                claimed_payee_payout: claim.payee_payout,
                claimed_payer_refund: claim.payer_refund,
                initiated_at_epoch: current_epoch,
                mature_at_epoch,
            });
        }
        self.last_observed_epoch = current_epoch;
        Ok(())
    }

    /// Contest a cheating payer's stale unilateral close with a strictly higher payer-signed
    /// [`SignedStreamCheckpoint`] during the inclusive challenge window (`current_epoch <= mature_at_epoch`),
    /// slashing 100% of `deposit + cheater_bond` to the honest payee (`H-01`, `MED-11`, `H-09`, `M-04`).
    ///
    /// Security invariants (`H-09`):
    /// - Checks `allowlist_only` strictly on `escrow.payee` (since `payer_credit == 0`), so a
    ///   delisted payer can NEVER gain slashing immunity.
    /// - If the asset (or a backing ancestor) is currently paused, still accepts the verified fraud
    ///   proof inside the challenge window, cancels `pending_unilateral`, and latches
    ///   `slashed_pending_claim = true` so the payee collects 100% via
    ///   [`Self::claim_slashed_stream_escrow`] once unpaused.
    pub fn contest_unilateral_stream_close_and_slash(
        &mut self,
        channel_id: u64,
        asset_id: AssetId,
        payer: VernamAddress,
        payee: VernamAddress,
        newer_checkpoint: &SignedStreamCheckpoint,
        current_epoch: u64,
    ) -> Result<(), SovereignAssetError> {
        if current_epoch < self.last_observed_epoch {
            return Err(SovereignAssetError::PolicyViolation(format!(
                "consensus epoch regression: {current_epoch} < {}",
                self.last_observed_epoch
            )));
        }
        let escrow_key = stream_escrow_key(payer, payee, asset_id, channel_id);
        let escrow = self
            .stream_escrows
            .get(&escrow_key)
            .ok_or_else(|| {
                SovereignAssetError::StreamEscrowError(format!(
                    "stream channel {channel_id} not found for (payer, payee, asset_id)"
                ))
            })?
            .clone();
        if escrow.settled || escrow.slashed_pending_claim {
            return Err(SovereignAssetError::StreamEscrowError(
                "stream channel already settled or slashed".into(),
            ));
        }
        let pending = escrow.pending_unilateral.as_ref().ok_or_else(|| {
            SovereignAssetError::StreamEscrowError(
                "no pending unilateral close to contest".into(),
            )
        })?;
        if !pending.initiator_is_payer {
            return Err(SovereignAssetError::StreamEscrowError(
                "only a payer-initiated unilateral close can be slashed via cheater_bond".into(),
            ));
        }
        if current_epoch > pending.mature_at_epoch {
            return Err(SovereignAssetError::StreamEscrowError(
                "challenge window has already expired".into(),
            ));
        }
        let (ckpt_payer, ckpt_digest) = newer_checkpoint.verify(self.chain_id)?;
        if !ct_eq_32(ckpt_payer.as_bytes(), escrow.payer.as_bytes())
            || !ct_eq_32(newer_checkpoint.payee.as_bytes(), escrow.payee.as_bytes())
            || !newer_checkpoint.asset_id.ct_eq(&escrow.asset_id)
            || newer_checkpoint.channel_id != escrow.channel_id
        {
            return Err(SovereignAssetError::Unauthorized(
                "contest checkpoint does not match channel participants or asset_id".into(),
            ));
        }
        if newer_checkpoint.cumulative_paid <= pending.claimed_payee_payout
            || newer_checkpoint.cumulative_paid > escrow.deposit
        {
            return Err(SovereignAssetError::StreamEscrowError(
                "contest checkpoint must prove strictly higher cumulative_paid <= deposit".into(),
            ));
        }
        // M-04: Enforce SpentLeafRegistry replay protection on SignedStreamCheckpoint leaf.
        self.spent_leaves
            .check_unspent(ckpt_payer, newer_checkpoint.payer_sig.leaf_index, ckpt_digest)
            .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;

        // H-09: Check allowlist ONLY on the payout recipient (`escrow.payee`, since payer receives 0),
        // and decouple fraud-proof acceptance from token transfer if the asset is paused.
        match self.check_backing_chain_controls(escrow.asset_id, &[escrow.payee]) {
            Ok(()) => {
                let total_locked = escrow
                    .deposit
                    .checked_add(escrow.cheater_bond)
                    .ok_or(SovereignAssetError::ArithmeticOverflow("escrow_total_locked"))?;
                self.distribute_stream_settlement_checked(&escrow, total_locked, 0, total_locked)?;
                self.spent_leaves
                    .mark_spent(ckpt_payer, newer_checkpoint.payer_sig.leaf_index, ckpt_digest)
                    .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;
                if let Some(e) = self.stream_escrows.get_mut(&escrow_key) {
                    e.settled = true;
                    e.pending_unilateral = None;
                    e.slashed_pending_claim = false;
                }
            }
            Err(SovereignAssetError::AssetPaused(_)) => {
                // Accept fraud proof while paused: cancel stale unilateral close and defer
                // settlement payout until unpaused (exact conservation preserved as stream_locked).
                self.spent_leaves
                    .mark_spent(ckpt_payer, newer_checkpoint.payer_sig.leaf_index, ckpt_digest)
                    .map_err(|e| SovereignAssetError::ReplayDetected(e.to_string()))?;
                if let Some(e) = self.stream_escrows.get_mut(&escrow_key) {
                    e.pending_unilateral = None;
                    e.slashed_pending_claim = true;
                }
            }
            Err(e) => return Err(e),
        }
        self.last_observed_epoch = current_epoch;
        Ok(())
    }

    /// Claim a previously accepted slashed stream escrow payout once the asset (and any backing
    /// chain) has been unpaused (`H-09`).
    pub fn claim_slashed_stream_escrow(
        &mut self,
        channel_id: u64,
        asset_id: AssetId,
        payer: VernamAddress,
        payee: VernamAddress,
    ) -> Result<(), SovereignAssetError> {
        let escrow_key = stream_escrow_key(payer, payee, asset_id, channel_id);
        let escrow = self
            .stream_escrows
            .get(&escrow_key)
            .ok_or_else(|| {
                SovereignAssetError::StreamEscrowError(format!(
                    "stream channel {channel_id} not found for (payer, payee, asset_id)"
                ))
            })?
            .clone();
        if escrow.settled {
            return Err(SovereignAssetError::StreamEscrowError(
                "stream channel already settled".into(),
            ));
        }
        if !escrow.slashed_pending_claim {
            return Err(SovereignAssetError::StreamEscrowError(
                "stream channel does not have a pending slashed payout to claim".into(),
            ));
        }
        self.check_backing_chain_controls(escrow.asset_id, &[escrow.payee])?;
        let total_locked = escrow
            .deposit
            .checked_add(escrow.cheater_bond)
            .ok_or(SovereignAssetError::ArithmeticOverflow("escrow_total_locked"))?;
        self.distribute_stream_settlement_checked(&escrow, total_locked, 0, total_locked)?;
        if let Some(e) = self.stream_escrows.get_mut(&escrow_key) {
            e.settled = true;
            e.slashed_pending_claim = false;
        }
        Ok(())
    }

    /// Finalize an uncontested unilateral stream close strictly after the challenge window matures
    /// (`current_epoch > mature_at_epoch`) (`H-01`, `MED-11`).
    pub fn finalize_unilateral_stream_close(
        &mut self,
        channel_id: u64,
        asset_id: AssetId,
        payer: VernamAddress,
        payee: VernamAddress,
        current_epoch: u64,
    ) -> Result<(), SovereignAssetError> {
        if current_epoch < self.last_observed_epoch {
            return Err(SovereignAssetError::PolicyViolation(format!(
                "consensus epoch regression: {current_epoch} < {}",
                self.last_observed_epoch
            )));
        }
        let escrow_key = stream_escrow_key(payer, payee, asset_id, channel_id);
        let escrow = self
            .stream_escrows
            .get(&escrow_key)
            .ok_or_else(|| {
                SovereignAssetError::StreamEscrowError(format!(
                    "stream channel {channel_id} not found for (payer, payee, asset_id)"
                ))
            })?
            .clone();
        if escrow.settled || escrow.slashed_pending_claim {
            return Err(SovereignAssetError::StreamEscrowError(
                "stream channel already settled or slashed".into(),
            ));
        }
        let pending = escrow.pending_unilateral.as_ref().ok_or_else(|| {
            SovereignAssetError::StreamEscrowError(
                "no pending unilateral close to finalize".into(),
            )
        })?;
        if current_epoch <= pending.mature_at_epoch {
            return Err(SovereignAssetError::StreamEscrowError(
                "unilateral close challenge window has not yet matured".into(),
            ));
        }
        self.check_backing_chain_controls(escrow.asset_id, &[escrow.payer, escrow.payee])?;
        let total_locked = escrow
            .deposit
            .checked_add(escrow.cheater_bond)
            .ok_or(SovereignAssetError::ArithmeticOverflow("escrow_total_locked"))?;
        let payer_credit = pending
            .claimed_payer_refund
            .checked_add(escrow.cheater_bond)
            .ok_or(SovereignAssetError::ArithmeticOverflow("payer_bond_return"))?;
        self.distribute_stream_settlement_checked(
            &escrow,
            pending.claimed_payee_payout,
            payer_credit,
            total_locked,
        )?;
        if let Some(e) = self.stream_escrows.get_mut(&escrow_key) {
            e.settled = true;
            e.pending_unilateral = None;
        }
        self.last_observed_epoch = current_epoch;
        Ok(())
    }

    // ------------------------------------------------------------------------
    // Exact Per-Asset Supply Conservation Audits
    // ------------------------------------------------------------------------

    /// Verify exact supply conservation for a single asset:
    /// `sum(balances) + sum(unsettled stream escrows) + sum(turnstile backing locked) + burned == minted <= cap`.
    pub fn verify_asset_conservation(
        &self,
        asset_id: AssetId,
    ) -> Result<AssetConservationReport, SovereignAssetError> {
        let asset = self
            .assets
            .get(&asset_id)
            .ok_or(SovereignAssetError::AssetNotFound(asset_id))?;

        let mut circulating = 0u64;
        for (&(aid, _), &bal) in &self.balances {
            if aid.ct_eq(&asset_id) {
                circulating = circulating
                    .checked_add(bal)
                    .ok_or(SovereignAssetError::ArithmeticOverflow("sum_balances"))?;
            }
        }

        let mut stream_locked = 0u64;
        for esc in self.stream_escrows.values() {
            if !esc.settled && esc.asset_id.ct_eq(&asset_id) {
                let locked = esc
                    .deposit
                    .checked_add(esc.cheater_bond)
                    .ok_or(SovereignAssetError::ArithmeticOverflow("stream_locked"))?;
                stream_locked = stream_locked
                    .checked_add(locked)
                    .ok_or(SovereignAssetError::ArithmeticOverflow("sum_stream_locked"))?;
            }
        }

        let mut backing_locked = 0u64;
        for other in self.assets.values() {
            if let AssetSupplyPolicy::BackedTurnstile { backing_asset, .. } =
                other.manifest.supply_policy
                && backing_asset.ct_eq(&asset_id)
            {
                backing_locked = backing_locked
                    .checked_add(other.backing_locked)
                    .ok_or(SovereignAssetError::ArithmeticOverflow("sum_backing_locked"))?;
            }
        }

        let accounted = circulating
            .checked_add(stream_locked)
            .and_then(|v| v.checked_add(backing_locked))
            .and_then(|v| v.checked_add(asset.total_burned))
            .ok_or(SovereignAssetError::ArithmeticOverflow("conservation_total"))?;

        if accounted != asset.total_minted {
            return Err(SovereignAssetError::ConservationViolation(format!(
                "asset {asset_id}: accounted {accounted} != minted {}",
                asset.total_minted
            )));
        }

        let cap = asset.hard_supply_cap();
        if let Some(c) = cap
            && asset.total_minted > c
        {
            return Err(SovereignAssetError::ConservationViolation(format!(
                "asset {asset_id}: minted {} > cap {c}",
                asset.total_minted
            )));
        }

        Ok(AssetConservationReport {
            asset_id,
            circulating_balances: circulating,
            stream_escrow_locked: stream_locked,
            turnstile_backing_locked: backing_locked,
            total_burned: asset.total_burned,
            total_minted: asset.total_minted,
            supply_cap: cap,
        })
    }

    /// Audit every registered asset in the ledger for exact supply conservation.
    pub fn verify_all_conservation(&self) -> Result<(), SovereignAssetError> {
        for &aid in self.assets.keys() {
            self.verify_asset_conservation(aid)?;
        }
        Ok(())
    }
}

// ============================================================================
// Unit & Adversarial Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use vernam_rs::ots_sig::MIN_TREE_HEIGHT;

    fn make_keypair(seed_byte: u8) -> (OtsSecretSeed, OtsMerkleTree, VernamAddress) {
        let seed = OtsSecretSeed::from_master_seed(&[seed_byte; 32]);
        let tree =
            OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), MIN_TREE_HEIGHT).expect("ots tree");
        let addr = tree.address();
        (seed, tree, addr)
    }

    fn sample_fixed_manifest(creator: VernamAddress, nonce: u64) -> AssetManifest {
        AssetManifest {
            version: ASSET_MANIFEST_VERSION,
            symbol: "AICRED".to_owned(),
            name: "Autonomous Compute Credit".to_owned(),
            decimals: 6,
            creator,
            creator_nonce: nonce,
            supply_policy: AssetSupplyPolicy::FixedCap {
                initial_supply: 1_000_000,
            },
            privacy_mode: AssetPrivacyMode::ClientBlindedVault,
            controls: AssetControls::trustless_immutable(250), // 2.5% burn on transfer
            metadata_hash: [0xAB; 32],
        }
    }

    #[test]
    fn test_permissionless_asset_creation_canonical_binary_and_json_roundtrip() {
        let (creator_seed, creator_tree, creator_addr) = make_keypair(1);
        let manifest = sample_fixed_manifest(creator_addr, 7);
        assert!(manifest.is_100pct_trustless());

        // Canonical binary roundtrip + zero-trailing-bytes enforcement
        let bin = manifest.to_canonical_bytes().expect("canonical bytes");
        let decoded = AssetManifest::from_canonical_bytes(&bin).expect("decode canonical");
        assert_eq!(manifest, decoded);

        let mut with_trailing = bin.clone();
        with_trailing.push(0x00);
        assert!(matches!(
            AssetManifest::from_canonical_bytes(&with_trailing),
            Err(SovereignAssetError::TrailingBytes { remaining: 1 })
        ));

        // Deterministic JSON roundtrip + strict unknown/trailing rejection
        let json = manifest.to_json().expect("to_json");
        let from_json = AssetManifest::from_json(&json).expect("from_json");
        assert_eq!(manifest, from_json);
        assert!(AssetManifest::from_json(&format!("{json} extra")).is_err());

        // Deterministic permissionless AssetId matches SHA3-256("VRNM-ASSET-V1" || ...)
        let expected_id = AssetId::derive(
            creator_addr,
            7,
            manifest.manifest_hash().expect("manifest hash"),
        );
        let derived_id = manifest.derive_asset_id().expect("derive id");
        assert_eq!(expected_id, derived_id);
        assert!(!derived_id.is_vrnm());

        // Permissionless deployment on ledger
        let mut ledger = MultiAssetLedger::new(1);
        let create_op = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            0,
            1,
            0,
            AssetOpPayload::CreateAsset {
                manifest: manifest.clone(),
                initial_recipient: creator_addr,
            },
        )
        .expect("sign create");
        let receipt = ledger.apply_signed_op(&create_op, 1).expect("apply create");
        assert_eq!(
            receipt,
            AssetOpReceipt::AssetCreated {
                asset_id: derived_id,
                initial_minted: 1_000_000,
            }
        );
        assert_eq!(ledger.balance_of(derived_id, creator_addr), 1_000_000);
        ledger.verify_all_conservation().expect("conservation");
    }

    #[test]
    fn test_exact_multi_asset_conservation_and_burn_bps_and_backed_turnstile() {
        let (alice_seed, alice_tree, alice) = make_keypair(2);
        let (bob_seed, bob_tree, bob) = make_keypair(3);
        let mut ledger = MultiAssetLedger::new(1);
        ledger.genesis_mint_vrnm(alice, 50_000).expect("genesis vrnm");

        // 1. Deploy FixedCap asset with 500 bps (5%) transfer burn
        let manifest_a = AssetManifest {
            version: ASSET_MANIFEST_VERSION,
            symbol: "BURN5".to_owned(),
            name: "Deflationary Token".to_owned(),
            decimals: 6,
            creator: alice,
            creator_nonce: 0,
            supply_policy: AssetSupplyPolicy::FixedCap {
                initial_supply: 10_000,
            },
            privacy_mode: AssetPrivacyMode::ExpressPublic,
            controls: AssetControls::trustless_immutable(500),
            metadata_hash: [0x11; 32],
        };
        let asset_a = manifest_a.derive_asset_id().expect("id a");
        let op0 = SignedAssetOp::sign(
            &alice_tree,
            &alice_seed,
            0,
            1,
            0,
            AssetOpPayload::CreateAsset {
                manifest: manifest_a,
                initial_recipient: alice,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&op0, 1).unwrap();

        // Transfer 2_000 -> 100 burned, 1_900 received
        let op1 = SignedAssetOp::sign(
            &alice_tree,
            &alice_seed,
            1,
            1,
            1,
            AssetOpPayload::Transfer {
                asset_id: asset_a,
                to: bob,
                amount: 2_000,
                memo_hash: [0u8; 32],
            },
        )
        .unwrap();
        let rec1 = ledger.apply_signed_op(&op1, 1).unwrap();
        assert_eq!(
            rec1,
            AssetOpReceipt::Transferred {
                asset_id: asset_a,
                from: alice,
                to: bob,
                net_received: 1_900,
                burned_fee: 100,
            }
        );
        assert_eq!(ledger.balance_of(asset_a, alice), 8_000);
        assert_eq!(ledger.balance_of(asset_a, bob), 1_900);
        let rep_a = ledger.verify_asset_conservation(asset_a).unwrap();
        assert_eq!(rep_a.circulating_balances, 9_900);
        assert_eq!(rep_a.total_burned, 100);
        assert_eq!(rep_a.total_minted, 10_000);

        // 2. Deploy VRNM-backed BackedTurnstile synthetic asset (10:1 ratio -> 10 wrapped per 1 VRNM)
        let manifest_b = AssetManifest {
            version: ASSET_MANIFEST_VERSION,
            symbol: "WVRNM10".to_owned(),
            name: "10x Micro VRNM".to_owned(),
            decimals: 8,
            creator: alice,
            creator_nonce: 1,
            supply_policy: AssetSupplyPolicy::BackedTurnstile {
                backing_asset: AssetId::VRNM,
                ratio_num: 10,
                ratio_den: 1,
            },
            privacy_mode: AssetPrivacyMode::SpdzShielded,
            controls: AssetControls::trustless_immutable(0),
            metadata_hash: [0x22; 32],
        };
        let asset_b = manifest_b.derive_asset_id().unwrap();
        let op2 = SignedAssetOp::sign(
            &alice_tree,
            &alice_seed,
            2,
            1,
            2,
            AssetOpPayload::CreateAsset {
                manifest: manifest_b,
                initial_recipient: alice,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&op2, 1).unwrap();

        // Mint 5_000 WVRNM10 -> locks exactly 500 VRNM
        let op3 = SignedAssetOp::sign(
            &alice_tree,
            &alice_seed,
            3,
            1,
            3,
            AssetOpPayload::Mint {
                asset_id: asset_b,
                to: bob,
                amount: 5_000,
                epoch: 1,
            },
        )
        .unwrap();
        let rec3 = ledger.apply_signed_op(&op3, 1).unwrap();
        assert_eq!(
            rec3,
            AssetOpReceipt::Minted {
                asset_id: asset_b,
                to: bob,
                amount: 5_000,
                backing_locked: 500,
            }
        );
        assert_eq!(ledger.balance_of(AssetId::VRNM, alice), 49_500);
        assert_eq!(ledger.balance_of(asset_b, bob), 5_000);
        ledger.verify_all_conservation().unwrap();

        // Bob burns 2_000 WVRNM10 -> receives 200 VRNM back from turnstile
        let op4 = SignedAssetOp::sign(
            &bob_tree,
            &bob_seed,
            0,
            1,
            0,
            AssetOpPayload::Burn {
                asset_id: asset_b,
                amount: 2_000,
            },
        )
        .unwrap();
        let rec4 = ledger.apply_signed_op(&op4, 1).unwrap();
        assert_eq!(
            rec4,
            AssetOpReceipt::Burned {
                asset_id: asset_b,
                from: bob,
                amount: 2_000,
                backing_released: 200,
            }
        );
        assert_eq!(ledger.balance_of(AssetId::VRNM, bob), 200);
        assert_eq!(ledger.balance_of(asset_b, bob), 3_000);
        let vrnm_rep = ledger.verify_asset_conservation(AssetId::VRNM).unwrap();
        assert_eq!(vrnm_rep.circulating_balances, 49_700);
        assert_eq!(vrnm_rep.turnstile_backing_locked, 300);
        assert_eq!(vrnm_rep.total_minted, 50_000);
        ledger.verify_all_conservation().unwrap();
    }

    #[test]
    fn test_immutable_policy_enforcement_rejects_unauthorized_mint_pause_and_replay() {
        let (creator_seed, creator_tree, creator) = make_keypair(4);
        let (attacker_seed, attacker_tree, attacker) = make_keypair(5);
        let mut ledger = MultiAssetLedger::new(1);

        // Trustless FixedCap asset: non-pausable, non-mintable, no allowlist
        let fixed = sample_fixed_manifest(creator, 0);
        let fixed_id = fixed.derive_asset_id().unwrap();
        let create_fixed = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            0,
            1,
            0,
            AssetOpPayload::CreateAsset {
                manifest: fixed,
                initial_recipient: creator,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&create_fixed, 1).unwrap();

        // Replay of the exact same op MUST be rejected (spent OTS leaf + nonce)
        assert!(matches!(
            ledger.apply_signed_op(&create_fixed, 1),
            Err(SovereignAssetError::ReplayDetected(_))
        ));

        // Even creator CANNOT mint more on FixedCap
        let bad_mint = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            1,
            1,
            1,
            AssetOpPayload::Mint {
                asset_id: fixed_id,
                to: creator,
                amount: 1,
                epoch: 1,
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&bad_mint, 1),
            Err(SovereignAssetError::PolicyViolation(_))
        ));

        // Even creator CANNOT pause a trustless immutable asset
        let bad_pause = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            2,
            1,
            1,
            AssetOpPayload::SetPaused {
                asset_id: fixed_id,
                paused: true,
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&bad_pause, 1),
            Err(SovereignAssetError::PolicyViolation(_))
        ));

        // Issuer-managed CappedMintable stablecoin with pause + allowlist
        let stable_manifest = AssetManifest {
            version: ASSET_MANIFEST_VERSION,
            symbol: "AIUSD".to_owned(),
            name: "AI Stablecoin".to_owned(),
            decimals: 6,
            creator,
            creator_nonce: 99,
            supply_policy: AssetSupplyPolicy::CappedMintable {
                max_supply: 5_000,
                minter: creator,
            },
            privacy_mode: AssetPrivacyMode::ExpressPublic,
            controls: AssetControls {
                can_pause: true,
                allowlist_only: true,
                burn_bps: 0,
                controller: Some(creator),
                allow_turnstile_wrapping: true,
            },
            metadata_hash: [0x33; 32],
        };
        assert!(!stable_manifest.is_100pct_trustless());
        let stable_id = stable_manifest.derive_asset_id().unwrap();
        let create_stable = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            3,
            1,
            1,
            AssetOpPayload::CreateAsset {
                manifest: stable_manifest,
                initial_recipient: creator,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&create_stable, 1).unwrap();

        // Attacker cannot mint
        let atk_mint = SignedAssetOp::sign(
            &attacker_tree,
            &attacker_seed,
            0,
            1,
            0,
            AssetOpPayload::Mint {
                asset_id: stable_id,
                to: attacker,
                amount: 100,
                epoch: 1,
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&atk_mint, 1),
            Err(SovereignAssetError::NotAllowlisted { .. })
        ));

        // Creator minting above cap (5_001 > 5_000) MUST fail
        let over_cap = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            4,
            1,
            2,
            AssetOpPayload::Mint {
                asset_id: stable_id,
                to: creator,
                amount: 5_001,
                epoch: 1,
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&over_cap, 1),
            Err(SovereignAssetError::SupplyCapExceeded { .. })
        ));

        // Valid mint up to cap succeeds, then pause blocks transfers
        let ok_mint = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            5,
            1,
            2,
            AssetOpPayload::Mint {
                asset_id: stable_id,
                to: creator,
                amount: 5_000,
                epoch: 1,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&ok_mint, 1).unwrap();

        let pause_op = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            6,
            1,
            3,
            AssetOpPayload::SetPaused {
                asset_id: stable_id,
                paused: true,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&pause_op, 1).unwrap();

        let blocked_tx = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            7,
            1,
            4,
            AssetOpPayload::Transfer {
                asset_id: stable_id,
                to: creator,
                amount: 10,
                memo_hash: [0u8; 32],
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&blocked_tx, 1),
            Err(SovereignAssetError::AssetPaused(id)) if id == stable_id
        ));
        ledger.verify_all_conservation().unwrap();
    }

    #[test]
    fn test_cross_asset_isolation_and_agent_capability_caps() {
        let (owner_seed, owner_tree, owner) = make_keypair(6);
        let (agent_seed, agent_tree, _agent) = make_keypair(7);
        let (_vendor_seed, _vendor_tree, vendor) = make_keypair(8);
        let (_evil_seed, _evil_tree, evil) = make_keypair(9);

        let mut ledger = MultiAssetLedger::new(1);
        ledger.genesis_mint_vrnm(owner, 100_000).unwrap();

        let m_alpha = sample_fixed_manifest(owner, 1);
        let asset_alpha = m_alpha.derive_asset_id().unwrap();
        let m_beta = AssetManifest {
            symbol: "BETA".to_owned(),
            name: "Beta Compute Token".to_owned(),
            creator_nonce: 2,
            ..sample_fixed_manifest(owner, 2)
        };
        let asset_beta = m_beta.derive_asset_id().unwrap();
        assert_ne!(asset_alpha, asset_beta);

        let c1 = SignedAssetOp::sign(
            &owner_tree,
            &owner_seed,
            0,
            1,
            0,
            AssetOpPayload::CreateAsset {
                manifest: m_alpha,
                initial_recipient: owner,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&c1, 1).unwrap();

        let c2 = SignedAssetOp::sign(
            &owner_tree,
            &owner_seed,
            1,
            1,
            1,
            AssetOpPayload::CreateAsset {
                manifest: m_beta,
                initial_recipient: owner,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&c2, 1).unwrap();

        // Approve agent capability strictly scoped to `asset_alpha` and `vendor`
        let approve = SignedAssetOp::sign(
            &owner_tree,
            &owner_seed,
            2,
            1,
            2,
            AssetOpPayload::ApproveAgentCap {
                asset_id: asset_alpha,
                agent_pubkey: agent_tree.public_key(),
                max_total_budget: 5_000,
                max_per_tx: 2_000,
                max_per_epoch: 3_000,
                epoch_start: 10,
                epoch_end: 20,
                allowed_recipients: vec![vendor],
                linked_cert_id: None,
            },
        )
        .unwrap();
        let cap_id = match ledger.apply_signed_op(&approve, 10).unwrap() {
            AssetOpReceipt::AgentCapApproved { cap_id, .. } => cap_id,
            _ => panic!("expected AgentCapApproved"),
        };

        // Cross-asset attack: agent attempts to spend `asset_beta` using `asset_alpha`'s cap -> REJECTED!
        let cross_asset = SignedAssetOp::sign(
            &agent_tree,
            &agent_seed,
            0,
            1,
            0,
            AssetOpPayload::AgentTransfer {
                cap_id,
                asset_id: asset_beta,
                to: vendor,
                amount: 1_000,
                epoch: 12,
                memo_hash: [0u8; 32],
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&cross_asset, 12),
            Err(SovereignAssetError::CapViolation(_))
        ));

        // Cross-asset attack against native VRNM -> REJECTED!
        let cross_vrnm = SignedAssetOp::sign(
            &agent_tree,
            &agent_seed,
            1,
            1,
            0,
            AssetOpPayload::AgentTransfer {
                cap_id,
                asset_id: AssetId::VRNM,
                to: vendor,
                amount: 1_000,
                epoch: 12,
                memo_hash: [0u8; 32],
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&cross_vrnm, 12),
            Err(SovereignAssetError::CapViolation(_))
        ));

        // Prompt-injection attack to unwhitelisted `evil` -> REJECTED!
        let bad_recip = SignedAssetOp::sign(
            &agent_tree,
            &agent_seed,
            2,
            1,
            0,
            AssetOpPayload::AgentTransfer {
                cap_id,
                asset_id: asset_alpha,
                to: evil,
                amount: 1_000,
                epoch: 12,
                memo_hash: [0u8; 32],
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&bad_recip, 12),
            Err(SovereignAssetError::CapViolation(_))
        ));

        // Valid agent spend of `asset_alpha` to `vendor` succeeds and touches ONLY `asset_alpha`
        let ok_spend = SignedAssetOp::sign(
            &agent_tree,
            &agent_seed,
            3,
            1,
            0,
            AssetOpPayload::AgentTransfer {
                cap_id,
                asset_id: asset_alpha,
                to: vendor,
                amount: 2_000,
                epoch: 12,
                memo_hash: [0x55; 32],
            },
        )
        .unwrap();
        ledger.apply_signed_op(&ok_spend, 12).unwrap();
        assert_eq!(ledger.balance_of(asset_beta, owner), 1_000_000);
        assert_eq!(ledger.balance_of(AssetId::VRNM, owner), 100_000);
        assert_eq!(ledger.balance_of(asset_alpha, vendor), 1_950); // 2.5% burn = 50
        ledger.verify_all_conservation().unwrap();
    }

    #[test]
    fn test_agent_capability_cert_interop_and_multi_asset_stream_channel_settlement() {
        let (payer_seed, payer_tree, payer) = make_keypair(10);
        let (payee_seed, payee_tree, payee) = make_keypair(11);
        let (_agent_seed, agent_tree, _agent) = make_keypair(12);

        let mut ledger = MultiAssetLedger::new(1);
        let manifest = AssetManifest {
            controls: AssetControls::trustless_immutable(0),
            ..sample_fixed_manifest(payer, 5)
        };
        let custom_asset = manifest.derive_asset_id().unwrap();
        let create = SignedAssetOp::sign(
            &payer_tree,
            &payer_seed,
            0,
            1,
            0,
            AssetOpPayload::CreateAsset {
                manifest,
                initial_recipient: payer,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&create, 1).unwrap();

        // Direct interop with `AgentCapabilityCert` + owner-signed `AssetCertBinding` (CRIT-07)
        let root_cert = AgentCapabilityCert::issue_signed(
            &payer_tree,
            &payer_seed,
            1,
            agent_tree.public_key(),
            1,
            0,
            1,
            100,
            50_000,
            10_000,
            25_000,
            CAP_DOMAIN_EXPRESS | CAP_DOMAIN_STREAM_CHANNEL,
            vec![*payee.as_bytes()],
            42,
        )
        .expect("issue AgentCapabilityCert");
        let cert_binding = AssetCertBinding::sign(
            &payer_tree,
            &payer_seed,
            2,
            1,
            root_cert.cert_id,
            custom_asset,
        )
        .expect("sign asset binding");
        let cap_id = ledger
            .register_agent_capability_cert(&root_cert, &cert_binding)
            .expect("register cert");
        assert_eq!(
            ledger.agent_cap(&cap_id).unwrap().linked_cert_id,
            Some(root_cert.cert_id)
        );

        // Native multi-asset ItStreamChannel escrow + dual-WOTS+ cooperative settlement (CRIT-08)
        let channel_id = 777u64;
        let open_auth = SignedStreamOpenAuth::sign(
            &payer_tree,
            &payer_seed,
            3,
            1,
            channel_id,
            custom_asset,
            payee,
            10_000,
            1_000,
            5,
        )
        .expect("sign open stream");
        ledger
            .open_stream_channel(&open_auth)
            .expect("open stream channel");
        assert_eq!(ledger.balance_of(custom_asset, payer), 989_000);
        ledger.verify_all_conservation().unwrap();

        let coop_auth = MultiAssetStreamCloseAuth::sign_both(
            1,
            channel_id,
            custom_asset,
            42,
            6_500,
            3_500,
            &payer_tree,
            &payer_seed,
            4,
            &payee_tree,
            &payee_seed,
            0,
        )
        .expect("sign_both");
        let settlement = ChannelSettlement {
            channel_id,
            final_seq: 42,
            payee_payout: 6_500,
            payer_refund: 3_500,
            total_ticks_netted: 42,
            slashed_cheater: false,
        };
        ledger
            .settle_stream_channel(channel_id, &settlement, &coop_auth)
            .expect("settle stream");
        assert_eq!(ledger.balance_of(custom_asset, payee), 6_500);
        assert_eq!(ledger.balance_of(custom_asset, payer), 993_500);

        // Double-settlement MUST be rejected!
        assert!(matches!(
            ledger.settle_stream_channel(channel_id, &settlement, &coop_auth),
            Err(SovereignAssetError::StreamEscrowError(_))
        ));
        ledger.verify_all_conservation().unwrap();
    }

    #[test]
    fn test_tail_emission_schedule_allowlist_and_agent_cap_revocation() {
        let (creator_seed, creator_tree, creator) = make_keypair(13);
        let (agent_seed, agent_tree, _agent) = make_keypair(14);
        let (_bob_seed, _bob_tree, bob) = make_keypair(15);

        let mut ledger = MultiAssetLedger::new(1);
        let tail_manifest = AssetManifest {
            version: ASSET_MANIFEST_VERSION,
            symbol: "TAILC".to_owned(),
            name: "Tail Emission Compute".to_owned(),
            decimals: 8,
            creator,
            creator_nonce: 42,
            supply_policy: AssetSupplyPolicy::TailEmission {
                initial_supply: 800,
                epoch_tail: 50,
                max_pre_tail: 1_000,
            },
            privacy_mode: AssetPrivacyMode::ExpressPublic,
            controls: AssetControls {
                can_pause: false,
                allowlist_only: true,
                burn_bps: 0,
                controller: Some(creator),
                allow_turnstile_wrapping: true,
            },
            metadata_hash: [0x77; 32],
        };
        let tail_id = tail_manifest.derive_asset_id().unwrap();

        // Deploy TailEmission asset (800 initial minted to creator)
        let create = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            0,
            1,
            0,
            AssetOpPayload::CreateAsset {
                manifest: tail_manifest,
                initial_recipient: creator,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&create, 1).unwrap();

        // Pre-tail mint up to 1_000 succeeds
        let pre_mint = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            1,
            1,
            1,
            AssetOpPayload::Mint {
                asset_id: tail_id,
                to: creator,
                amount: 200,
                epoch: 1,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&pre_mint, 1).unwrap();

        // Tail mint > epoch_tail (51 > 50) fails
        let over_tail = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            2,
            1,
            2,
            AssetOpPayload::Mint {
                asset_id: tail_id,
                to: creator,
                amount: 51,
                epoch: 2,
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&over_tail, 2),
            Err(SovereignAssetError::SupplyCapExceeded { .. })
        ));

        // Tail mint of 50 at epoch 2 succeeds, but second tail mint at epoch 2 fails
        let ok_tail = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            3,
            1,
            2,
            AssetOpPayload::Mint {
                asset_id: tail_id,
                to: creator,
                amount: 50,
                epoch: 2,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&ok_tail, 2).unwrap();

        let dup_epoch_tail = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            4,
            1,
            3,
            AssetOpPayload::Mint {
                asset_id: tail_id,
                to: creator,
                amount: 10,
                epoch: 2,
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&dup_epoch_tail, 2),
            Err(SovereignAssetError::PolicyViolation(_))
        ));

        // Allowlist bob, approve agent cap, then revoke agent cap and verify immediate block
        let allow_bob = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            5,
            1,
            3,
            AssetOpPayload::SetAllowlist {
                asset_id: tail_id,
                account: bob,
                allowed: true,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&allow_bob, 2).unwrap();

        let approve = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            6,
            1,
            4,
            AssetOpPayload::ApproveAgentCap {
                asset_id: tail_id,
                agent_pubkey: agent_tree.public_key(),
                max_total_budget: 500,
                max_per_tx: 100,
                max_per_epoch: 200,
                epoch_start: 1,
                epoch_end: 10,
                allowed_recipients: vec![bob],
                linked_cert_id: None,
            },
        )
        .unwrap();
        let cap_id = match ledger.apply_signed_op(&approve, 2).unwrap() {
            AssetOpReceipt::AgentCapApproved { cap_id, .. } => cap_id,
            _ => panic!("expected AgentCapApproved"),
        };

        let revoke = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            7,
            1,
            5,
            AssetOpPayload::RevokeAgentCap { cap_id },
        )
        .unwrap();
        ledger.apply_signed_op(&revoke, 2).unwrap();

        let after_revoke = SignedAssetOp::sign(
            &agent_tree,
            &agent_seed,
            0,
            1,
            0,
            AssetOpPayload::AgentTransfer {
                cap_id,
                asset_id: tail_id,
                to: bob,
                amount: 50,
                epoch: 3,
                memo_hash: [0u8; 32],
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&after_revoke, 3),
            Err(SovereignAssetError::CapViolation(_))
        ));
        ledger.verify_all_conservation().unwrap();
    }

    #[test]
    fn test_forged_signature_chain_id_and_invalid_manifest_controls_rejected() {
        let (alice_seed, alice_tree, alice) = make_keypair(16);
        let (_bob_seed, _bob_tree, bob) = make_keypair(17);

        // Invalid controls: burn_bps > 10_000 and can_pause without controller
        let mut bad_burn = sample_fixed_manifest(alice, 0);
        bad_burn.controls.burn_bps = 10_001;
        assert!(bad_burn.validate().is_err());

        let mut bad_pause = sample_fixed_manifest(alice, 1);
        bad_pause.controls.can_pause = true;
        bad_pause.controls.controller = None;
        assert!(bad_pause.validate().is_err());

        // Oversized binary/JSON payloads rejected strictly
        let huge_bin = vec![0u8; MAX_ASSET_MANIFEST_BYTES + 1];
        assert!(matches!(
            AssetManifest::from_canonical_bytes(&huge_bin),
            Err(SovereignAssetError::SizeLimitExceeded { .. })
        ));
        let huge_json = " ".repeat(MAX_ASSET_JSON_BYTES + 1);
        assert!(matches!(
            AssetManifest::from_json(&huge_json),
            Err(SovereignAssetError::SizeLimitExceeded { .. })
        ));

        // Tampered payload fails WOTS+ verification, wrong chain_id fails chain binding
        let mut ledger = MultiAssetLedger::new(1);
        ledger.genesis_mint_vrnm(alice, 1_000).unwrap();
        let mut op = SignedAssetOp::sign(
            &alice_tree,
            &alice_seed,
            0,
            1,
            0,
            AssetOpPayload::Transfer {
                asset_id: AssetId::VRNM,
                to: bob,
                amount: 100,
                memo_hash: [0u8; 32],
            },
        )
        .unwrap();
        // Tamper transfer amount after signing -> MUST fail WOTS+ verification
        if let AssetOpPayload::Transfer { ref mut amount, .. } = op.payload {
            *amount = 999;
        }
        assert!(matches!(
            ledger.apply_signed_op(&op, 1),
            Err(SovereignAssetError::InvalidSignature(_))
        ));

        // Wrong chain_id op rejected
        let wrong_chain = SignedAssetOp::sign(
            &alice_tree,
            &alice_seed,
            1,
            999,
            0,
            AssetOpPayload::Transfer {
                asset_id: AssetId::VRNM,
                to: bob,
                amount: 10,
                memo_hash: [0u8; 32],
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&wrong_chain, 1),
            Err(SovereignAssetError::ChainIdMismatch {
                expected: 1,
                got: 999
            })
        ));
        assert_eq!(ledger.balance_of(AssetId::VRNM, alice), 1_000);
        ledger.verify_all_conservation().unwrap();
    }

    #[test]
    fn test_crit07_cross_asset_cert_hijack_and_budget_multiplication_blocked() {
        let (owner_seed, owner_tree, owner) = make_keypair(20);
        let (agent_seed, agent_tree, _agent) = make_keypair(21);
        let (_vendor_seed, _vendor_tree, vendor) = make_keypair(22);

        let mut ledger = MultiAssetLedger::new(1);
        ledger.genesis_mint_vrnm(owner, 50_000).unwrap();

        let m_low = AssetManifest {
            controls: AssetControls::trustless_immutable(0),
            ..sample_fixed_manifest(owner, 1)
        };
        let low_asset = m_low.derive_asset_id().unwrap();
        let create_low = SignedAssetOp::sign(
            &owner_tree,
            &owner_seed,
            0,
            1,
            0,
            AssetOpPayload::CreateAsset {
                manifest: m_low,
                initial_recipient: owner,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&create_low, 1).unwrap();

        // Cert without CAP_DOMAIN_EXPRESS must be rejected
        let bad_lane_cert = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            1,
            agent_tree.public_key(),
            1,
            0,
            1,
            50,
            10_000,
            5_000,
            10_000,
            CAP_DOMAIN_STREAM_CHANNEL,
            vec![*vendor.as_bytes()],
            1,
        )
        .unwrap();
        let bad_lane_bind =
            AssetCertBinding::sign(&owner_tree, &owner_seed, 2, 1, bad_lane_cert.cert_id, low_asset)
                .unwrap();
        assert!(matches!(
            ledger.register_agent_capability_cert(&bad_lane_cert, &bad_lane_bind),
            Err(SovereignAssetError::CapViolation(_))
        ));

        // Issue valid cert for low_asset
        let cert = AgentCapabilityCert::issue_signed(
            &owner_tree,
            &owner_seed,
            3,
            agent_tree.public_key(),
            1,
            0,
            1,
            50,
            10_000,
            5_000,
            10_000,
            CAP_DOMAIN_EXPRESS,
            vec![*vendor.as_bytes()],
            2,
        )
        .unwrap();

        // Agent cannot forge binding to VRNM using agent's own key
        let forged_binding =
            AssetCertBinding::sign(&agent_tree, &agent_seed, 0, 1, cert.cert_id, AssetId::VRNM)
                .unwrap();
        assert!(matches!(
            ledger.register_agent_capability_cert(&cert, &forged_binding),
            Err(SovereignAssetError::Unauthorized(_))
        ));

        // Same owner leaf for cert and binding is rejected
        let same_leaf_bind =
            AssetCertBinding::sign(&owner_tree, &owner_seed, 3, 1, cert.cert_id, low_asset)
                .unwrap();
        assert!(matches!(
            ledger.register_agent_capability_cert(&cert, &same_leaf_bind),
            Err(SovereignAssetError::ReplayDetected(_))
        ));

        // Legitimate owner-signed binding for low_asset succeeds
        let ok_bind =
            AssetCertBinding::sign(&owner_tree, &owner_seed, 4, 1, cert.cert_id, low_asset)
                .unwrap();
        ledger
            .register_agent_capability_cert(&cert, &ok_bind)
            .unwrap();

        // Attempting to re-register the same cert_id on VRNM (budget multiplication) is rejected
        let second_bind =
            AssetCertBinding::sign(&owner_tree, &owner_seed, 5, 1, cert.cert_id, AssetId::VRNM)
                .unwrap();
        assert!(matches!(
            ledger.register_agent_capability_cert(&cert, &second_bind),
            Err(SovereignAssetError::ReplayDetected(_))
        ));
    }

    #[test]
    fn test_crit08_stream_auth_asset_binding_burn_bps_and_pause_enforcement() {
        let (payer_seed, payer_tree, payer) = make_keypair(23);
        let (payee_seed, payee_tree, payee) = make_keypair(24);
        let (atk_seed, atk_tree, _atk) = make_keypair(25);

        let mut ledger = MultiAssetLedger::new(1);
        let manifest = AssetManifest {
            version: ASSET_MANIFEST_VERSION,
            symbol: "STRM".to_owned(),
            name: "Streamable Burn Token".to_owned(),
            decimals: 6,
            creator: payer,
            creator_nonce: 1,
            supply_policy: AssetSupplyPolicy::FixedCap {
                initial_supply: 100_000,
            },
            privacy_mode: AssetPrivacyMode::ExpressPublic,
            controls: AssetControls {
                can_pause: true,
                allowlist_only: true,
                burn_bps: 500, // 5%
                controller: Some(payer),
                allow_turnstile_wrapping: false,
            },
            metadata_hash: [0x44; 32],
        };
        let asset_id = manifest.derive_asset_id().unwrap();
        let create = SignedAssetOp::sign(
            &payer_tree,
            &payer_seed,
            0,
            1,
            0,
            AssetOpPayload::CreateAsset {
                manifest,
                initial_recipient: payer,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&create, 1).unwrap();

        // Allowlist payee
        let allow_payee = SignedAssetOp::sign(
            &payer_tree,
            &payer_seed,
            1,
            1,
            1,
            AssetOpPayload::SetAllowlist {
                asset_id,
                account: payee,
                allowed: true,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&allow_payee, 1).unwrap();

        // Attacker cannot open a stream debiting payer (even with attacker's own sig, attacker has 0 balance)
        let atk_open = SignedStreamOpenAuth::sign(
            &atk_tree,
            &atk_seed,
            0,
            1,
            100,
            asset_id,
            payee,
            1_000,
            100,
            5,
        )
        .unwrap();
        assert!(ledger.open_stream_channel(&atk_open).is_err());

        // Payer opens stream channel 100
        let open_auth = SignedStreamOpenAuth::sign(
            &payer_tree,
            &payer_seed,
            2,
            1,
            100,
            asset_id,
            payee,
            10_000,
            1_000,
            5,
        )
        .unwrap();
        ledger.open_stream_channel(&open_auth).unwrap();

        // Cooperative close with slashed_cheater = true MUST fail
        let slashed_settlement = ChannelSettlement {
            channel_id: 100,
            final_seq: 1,
            payee_payout: 11_000,
            payer_refund: 0,
            total_ticks_netted: 1,
            slashed_cheater: true,
        };
        let wrong_asset_auth = MultiAssetStreamCloseAuth::sign_both(
            1,
            100,
            AssetId::VRNM,
            1,
            6_000,
            4_000,
            &payer_tree,
            &payer_seed,
            3,
            &payee_tree,
            &payee_seed,
            0,
        )
        .unwrap();
        assert!(matches!(
            ledger.settle_stream_channel(100, &slashed_settlement, &wrong_asset_auth),
            Err(SovereignAssetError::StreamEscrowError(_))
        ));

        // Wrong asset_id bound in close auth MUST fail
        let settlement = ChannelSettlement {
            channel_id: 100,
            final_seq: 1,
            payee_payout: 6_000,
            payer_refund: 4_000,
            total_ticks_netted: 1,
            slashed_cheater: false,
        };
        assert!(matches!(
            ledger.settle_stream_channel(100, &settlement, &wrong_asset_auth),
            Err(SovereignAssetError::StreamEscrowError(_))
        ));

        // Pause asset -> settlement MUST be blocked while paused
        let pause = SignedAssetOp::sign(
            &payer_tree,
            &payer_seed,
            4,
            1,
            2,
            AssetOpPayload::SetPaused {
                asset_id,
                paused: true,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&pause, 1).unwrap();

        let good_close = MultiAssetStreamCloseAuth::sign_both(
            1,
            100,
            asset_id,
            1,
            6_000,
            4_000,
            &payer_tree,
            &payer_seed,
            5,
            &payee_tree,
            &payee_seed,
            1,
        )
        .unwrap();
        assert!(matches!(
            ledger.settle_stream_channel(100, &settlement, &good_close),
            Err(SovereignAssetError::AssetPaused(id)) if id == asset_id
        ));

        // Unpause -> settlement succeeds and enforces 5% burn_bps on 6_000 (= 300 burned, 5_700 to payee)
        let unpause = SignedAssetOp::sign(
            &payer_tree,
            &payer_seed,
            6,
            1,
            3,
            AssetOpPayload::SetPaused {
                asset_id,
                paused: false,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&unpause, 1).unwrap();

        ledger
            .settle_stream_channel(100, &settlement, &good_close)
            .unwrap();
        assert_eq!(ledger.balance_of(asset_id, payee), 5_700);
        assert_eq!(ledger.balance_of(asset_id, payer), 94_000);
        assert_eq!(ledger.asset(asset_id).unwrap().total_burned, 300);
        ledger.verify_all_conservation().unwrap();
    }

    #[test]
    fn test_crit09_backed_turnstile_enforces_backing_controls_and_burn_bps() {
        let (alice_seed, alice_tree, alice) = make_keypair(26);
        let (bob_seed, bob_tree, bob) = make_keypair(27);
        let mut ledger = MultiAssetLedger::new(1);

        // Regulated backing asset B: pausable, allowlist_only, 5% burn_bps
        let backing_manifest = AssetManifest {
            version: ASSET_MANIFEST_VERSION,
            symbol: "REGB".to_owned(),
            name: "Regulated Backing Asset".to_owned(),
            decimals: 6,
            creator: alice,
            creator_nonce: 1,
            supply_policy: AssetSupplyPolicy::FixedCap {
                initial_supply: 100_000,
            },
            privacy_mode: AssetPrivacyMode::ExpressPublic,
            controls: AssetControls {
                can_pause: true,
                allowlist_only: true,
                burn_bps: 500,
                controller: Some(alice),
                allow_turnstile_wrapping: true,
            },
            metadata_hash: [0x55; 32],
        };
        let backing_id = backing_manifest.derive_asset_id().unwrap();
        let create_b = SignedAssetOp::sign(
            &alice_tree,
            &alice_seed,
            0,
            1,
            0,
            AssetOpPayload::CreateAsset {
                manifest: backing_manifest,
                initial_recipient: alice,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&create_b, 1).unwrap();

        // BackedTurnstile with burn_bps > 0 must be rejected by manifest validation
        let bad_wrapper = AssetManifest {
            version: ASSET_MANIFEST_VERSION,
            symbol: "BADW".to_owned(),
            name: "Bad Burn Wrapper".to_owned(),
            decimals: 6,
            creator: bob,
            creator_nonce: 0,
            supply_policy: AssetSupplyPolicy::BackedTurnstile {
                backing_asset: backing_id,
                ratio_num: 1,
                ratio_den: 1,
            },
            privacy_mode: AssetPrivacyMode::ExpressPublic,
            controls: AssetControls::trustless_immutable(100),
            metadata_hash: [0x56; 32],
        };
        assert!(bad_wrapper.validate().is_err());

        // Permissionless trustless wrapper W over regulated B
        let wrapper_manifest = AssetManifest {
            version: ASSET_MANIFEST_VERSION,
            symbol: "WREGB".to_owned(),
            name: "Wrapped Regulated Asset".to_owned(),
            decimals: 6,
            creator: bob,
            creator_nonce: 1,
            supply_policy: AssetSupplyPolicy::BackedTurnstile {
                backing_asset: backing_id,
                ratio_num: 1,
                ratio_den: 1,
            },
            privacy_mode: AssetPrivacyMode::ExpressPublic,
            controls: AssetControls::trustless_immutable(0),
            metadata_hash: [0x57; 32],
        };
        let wrapper_id = wrapper_manifest.derive_asset_id().unwrap();
        let create_w = SignedAssetOp::sign(
            &bob_tree,
            &bob_seed,
            0,
            1,
            0,
            AssetOpPayload::CreateAsset {
                manifest: wrapper_manifest,
                initial_recipient: bob,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&create_w, 1).unwrap();

        // Alice tries to wrap B and mint W to non-allowlisted Bob -> REJECTED!
        let mint_to_unallowed = SignedAssetOp::sign(
            &alice_tree,
            &alice_seed,
            1,
            1,
            1,
            AssetOpPayload::Mint {
                asset_id: wrapper_id,
                to: bob,
                amount: 1_000,
                epoch: 1,
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&mint_to_unallowed, 1),
            Err(SovereignAssetError::NotAllowlisted { asset_id, account })
                if asset_id == backing_id && account == bob
        ));

        // Allowlist Bob on B, then pause B -> minting W MUST fail while B is paused
        let allow_bob = SignedAssetOp::sign(
            &alice_tree,
            &alice_seed,
            2,
            1,
            1,
            AssetOpPayload::SetAllowlist {
                asset_id: backing_id,
                account: bob,
                allowed: true,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&allow_bob, 1).unwrap();

        let pause_b = SignedAssetOp::sign(
            &alice_tree,
            &alice_seed,
            3,
            1,
            2,
            AssetOpPayload::SetPaused {
                asset_id: backing_id,
                paused: true,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&pause_b, 1).unwrap();

        let mint_while_paused = SignedAssetOp::sign(
            &alice_tree,
            &alice_seed,
            4,
            1,
            3,
            AssetOpPayload::Mint {
                asset_id: wrapper_id,
                to: bob,
                amount: 1_000,
                epoch: 1,
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&mint_while_paused, 1),
            Err(SovereignAssetError::AssetPaused(id)) if id == backing_id
        ));

        // Unpause B -> minting 1_000 W locks 1_000 B + burns 50 B (5% burn_bps)
        let unpause_b = SignedAssetOp::sign(
            &alice_tree,
            &alice_seed,
            5,
            1,
            3,
            AssetOpPayload::SetPaused {
                asset_id: backing_id,
                paused: false,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&unpause_b, 1).unwrap();

        let ok_mint = SignedAssetOp::sign(
            &alice_tree,
            &alice_seed,
            6,
            1,
            4,
            AssetOpPayload::Mint {
                asset_id: wrapper_id,
                to: bob,
                amount: 1_000,
                epoch: 1,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&ok_mint, 1).unwrap();
        assert_eq!(ledger.balance_of(backing_id, alice), 98_950);
        assert_eq!(ledger.balance_of(wrapper_id, bob), 1_000);
        assert_eq!(ledger.asset(backing_id).unwrap().total_burned, 50);

        // Bob redeems 1_000 W -> 5% burn_bps enforced on release (950 B received, 50 B burned)
        let redeem = SignedAssetOp::sign(
            &bob_tree,
            &bob_seed,
            1,
            1,
            1,
            AssetOpPayload::Burn {
                asset_id: wrapper_id,
                amount: 1_000,
            },
        )
        .unwrap();
        let rec = ledger.apply_signed_op(&redeem, 1).unwrap();
        assert_eq!(
            rec,
            AssetOpReceipt::Burned {
                asset_id: wrapper_id,
                from: bob,
                amount: 1_000,
                backing_released: 950,
            }
        );
        assert_eq!(ledger.balance_of(backing_id, bob), 950);
        assert_eq!(ledger.asset(backing_id).unwrap().total_burned, 100);
        ledger.verify_all_conservation().unwrap();
    }

    #[test]
    fn test_high03_epoch_spoofing_and_med02_dust_burn_evasion_blocked() {
        let (creator_seed, creator_tree, creator) = make_keypair(28);
        let (agent_seed, agent_tree, _agent) = make_keypair(29);
        let (_bob_seed, _bob_tree, bob) = make_keypair(30);

        let mut ledger = MultiAssetLedger::new(1);
        // TailEmission + 1 bps burn to test both HIGH-03 and MED-02
        let manifest = AssetManifest {
            version: ASSET_MANIFEST_VERSION,
            symbol: "DUST".to_owned(),
            name: "Dust Proof Tail Token".to_owned(),
            decimals: 8,
            creator,
            creator_nonce: 1,
            supply_policy: AssetSupplyPolicy::TailEmission {
                initial_supply: 1_000,
                epoch_tail: 50,
                max_pre_tail: 1_000,
            },
            privacy_mode: AssetPrivacyMode::ExpressPublic,
            controls: AssetControls::trustless_immutable(1), // 0.01% burn
            metadata_hash: [0x66; 32],
        };
        let asset_id = manifest.derive_asset_id().unwrap();
        let create = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            0,
            1,
            0,
            AssetOpPayload::CreateAsset {
                manifest,
                initial_recipient: creator,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&create, 5).unwrap();

        // MED-02: 1-unit dust transfer with burn_bps=1 MUST burn 1 (ceiling division), not 0!
        let dust_tx = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            1,
            1,
            1,
            AssetOpPayload::Transfer {
                asset_id,
                to: bob,
                amount: 1,
                memo_hash: [0u8; 32],
            },
        )
        .unwrap();
        let dust_rec = ledger.apply_signed_op(&dust_tx, 5).unwrap();
        assert_eq!(
            dust_rec,
            AssetOpReceipt::Transferred {
                asset_id,
                from: creator,
                to: bob,
                net_received: 0,
                burned_fee: 1,
            }
        );

        // HIGH-03: Creator claims TailEmission at consensus epoch 5, then tries to spoof epoch=6 while consensus is still at 5
        let tail_e5 = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            2,
            1,
            2,
            AssetOpPayload::Mint {
                asset_id,
                to: creator,
                amount: 50,
                epoch: 5,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&tail_e5, 5).unwrap();

        let spoof_tail_e6 = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            3,
            1,
            3,
            AssetOpPayload::Mint {
                asset_id,
                to: creator,
                amount: 50,
                epoch: 6,
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&spoof_tail_e6, 5),
            Err(SovereignAssetError::PolicyViolation(_))
        ));

        // HIGH-03: Agent cap valid only for epoch 5..=6 cannot spend at consensus epoch 7 by spoofing payload epoch=5
        let approve = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            4,
            1,
            3,
            AssetOpPayload::ApproveAgentCap {
                asset_id,
                agent_pubkey: agent_tree.public_key(),
                max_total_budget: 200,
                max_per_tx: 100,
                max_per_epoch: 100,
                epoch_start: 5,
                epoch_end: 6,
                allowed_recipients: vec![bob],
                linked_cert_id: None,
            },
        )
        .unwrap();
        let cap_id = match ledger.apply_signed_op(&approve, 5).unwrap() {
            AssetOpReceipt::AgentCapApproved { cap_id, .. } => cap_id,
            _ => panic!("expected AgentCapApproved"),
        };

        let expired_spoof = SignedAssetOp::sign(
            &agent_tree,
            &agent_seed,
            0,
            1,
            0,
            AssetOpPayload::AgentTransfer {
                cap_id,
                asset_id,
                to: bob,
                amount: 50,
                epoch: 5,
                memo_hash: [0u8; 32],
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&expired_spoof, 7),
            Err(SovereignAssetError::CapViolation(_))
        ));

        // Consensus epoch regression (4 < 5) must be rejected
        assert!(matches!(
            ledger.apply_signed_op(&expired_spoof, 4),
            Err(SovereignAssetError::PolicyViolation(_))
        ));
        ledger.verify_all_conservation().unwrap();
    }

    #[test]
    fn test_r14_h01_m02_unilateral_close_slash_and_channel_id_squat_immunity() {
        let (payer_seed, payer_tree, payer) = make_keypair(0xD1);
        let (_payee_seed, _payee_tree, payee) = make_keypair(0xD2);
        let (squatter_seed, squatter_tree, squatter) = make_keypair(0xD3);

        let mut ledger = MultiAssetLedger::new(1);
        ledger.genesis_mint_vrnm(payer, 50_000).unwrap();
        ledger.genesis_mint_vrnm(squatter, 10_000).unwrap();

        // M-02: Squatter opens channel_id = 777 first; honest payer+payee MUST still be able to
        // open their own channel_id = 777 without squatting DoS.
        let squat_open = SignedStreamOpenAuth::sign(
            &squatter_tree,
            &squatter_seed,
            0,
            1,
            777,
            AssetId::VRNM,
            payee,
            1_000,
            100,
            5,
        )
        .unwrap();
        ledger.open_stream_channel(&squat_open).unwrap();

        let honest_open = SignedStreamOpenAuth::sign(
            &payer_tree,
            &payer_seed,
            0,
            1,
            777,
            AssetId::VRNM,
            payee,
            10_000,
            2_000,
            5,
        )
        .unwrap();
        ledger.open_stream_channel(&honest_open).unwrap();
        assert!(ledger.stream_escrow(payer, payee, AssetId::VRNM, 777).is_some());

        // H-01 (Path A): Uncooperative counterparty -> squatter initiates unilateral close and
        // finalizes strictly after challenge window without needing payee co-signature.
        let squat_unilat = SignedStreamUnilateralCloseAuth::sign(
            &squatter_tree,
            &squatter_seed,
            1,
            1,
            777,
            AssetId::VRNM,
            squatter,
            payee,
            0,
            0,
            1_000,
            5,
            None,
        )
        .unwrap();
        ledger.initiate_unilateral_stream_close(&squat_unilat, 10).unwrap();
        // Exact boundary epoch 15 (10 + 5) is still inside inclusive challenge window -> reject!
        assert!(ledger
            .finalize_unilateral_stream_close(777, AssetId::VRNM, squatter, payee, 15)
            .is_err());
        // Epoch 16 (> 15) succeeds and returns full deposit + cheater_bond.
        ledger
            .finalize_unilateral_stream_close(777, AssetId::VRNM, squatter, payee, 16)
            .unwrap();
        assert_eq!(ledger.balance_of(AssetId::VRNM, squatter), 10_000);

        // H-01 (Path B): Cheating payer submits stale unilateral close (payee_payout=1_000) when
        // payee holds a valid payer-signed checkpoint for cumulative_paid=6_000 -> payee slashes
        // 100% of deposit (10_000) + cheater_bond (2_000) = 12_000!
        let newer_ckpt = SignedStreamCheckpoint::sign(
            &payer_tree,
            &payer_seed,
            1,
            1,
            777,
            AssetId::VRNM,
            payee,
            10,
            6_000,
        )
        .unwrap();
        let stale_unilat = SignedStreamUnilateralCloseAuth::sign(
            &payer_tree,
            &payer_seed,
            2,
            1,
            777,
            AssetId::VRNM,
            payer,
            payee,
            1,
            1_000,
            9_000,
            5,
            None,
        )
        .unwrap();
        ledger
            .initiate_unilateral_stream_close(&stale_unilat, 20)
            .unwrap();
        // Payee contests at exact inclusive deadline epoch 25 -> slashes 100%!
        ledger
            .contest_unilateral_stream_close_and_slash(
                777,
                AssetId::VRNM,
                payer,
                payee,
                &newer_ckpt,
                25,
            )
            .unwrap();
        assert_eq!(ledger.balance_of(AssetId::VRNM, payee), 12_000);
        assert_eq!(ledger.balance_of(AssetId::VRNM, payer), 38_000);
        ledger.verify_all_conservation().unwrap();
    }

    #[test]
    fn test_r14_l02_l03_zero_creator_and_deflationary_wrapper_rejected() {
        let (alice_seed, alice_tree, alice) = make_keypair(0xE1);
        let (bob_seed, bob_tree, bob) = make_keypair(0xE2);

        // L-02: Zero-address creator MUST fail manifest validation.
        let mut zero_manifest = sample_fixed_manifest(alice, 1);
        zero_manifest.creator = VernamAddress::ZERO;
        assert!(matches!(
            zero_manifest.validate(),
            Err(SovereignAssetError::InvalidManifest(_))
        ));

        // L-03: Deflationary asset (burn_bps = 250) defaults to allow_turnstile_wrapping = false;
        // permissionless wrapping in a 0-burn BackedTurnstile MUST be rejected.
        let mut ledger = MultiAssetLedger::new(1);
        let defl_manifest = sample_fixed_manifest(alice, 2);
        assert!(!defl_manifest.controls.allow_turnstile_wrapping);
        let defl_id = defl_manifest.derive_asset_id().unwrap();
        let create_defl = SignedAssetOp::sign(
            &alice_tree,
            &alice_seed,
            0,
            1,
            0,
            AssetOpPayload::CreateAsset {
                manifest: defl_manifest,
                initial_recipient: alice,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&create_defl, 1).unwrap();

        let wrapper_manifest = AssetManifest {
            version: ASSET_MANIFEST_VERSION,
            symbol: "WDEFL".to_owned(),
            name: "Fee Evading Wrapper".to_owned(),
            decimals: 6,
            creator: bob,
            creator_nonce: 0,
            supply_policy: AssetSupplyPolicy::BackedTurnstile {
                backing_asset: defl_id,
                ratio_num: 1,
                ratio_den: 1,
            },
            privacy_mode: AssetPrivacyMode::ExpressPublic,
            controls: AssetControls::trustless_immutable(0),
            metadata_hash: [0x99; 32],
        };
        let create_wrap = SignedAssetOp::sign(
            &bob_tree,
            &bob_seed,
            0,
            1,
            0,
            AssetOpPayload::CreateAsset {
                manifest: wrapper_manifest,
                initial_recipient: bob,
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&create_wrap, 1),
            Err(SovereignAssetError::PolicyViolation(_))
        ));
    }

    #[test]
    fn test_r15_high16_med10_med11_bounded_window_nesting_depth_and_epoch_monotonicity() {
        let (payer_seed, payer_tree, payer) = make_keypair(0xF1);
        let (payee_seed, payee_tree, payee) = make_keypair(0xF2);
        let creator_seed = OtsSecretSeed::from_master_seed(&[0xF3; 32]);
        let creator_tree =
            OtsMerkleTree::from_seed(&creator_seed, creator_seed.derive_pub_seed(), 8).unwrap();
        let creator = creator_tree.address();

        let mut ledger = MultiAssetLedger::new(1);
        ledger.genesis_mint_vrnm(payer, 50_000).unwrap();
        ledger.genesis_mint_vrnm(creator, 50_000).unwrap();

        // HIGH-16: Out-of-bounds challenge_window_epochs rejected at open (1 < 5 and > 10_000)
        assert!(SignedStreamOpenAuth::sign(
            &payer_tree,
            &payer_seed,
            0,
            1,
            900,
            AssetId::VRNM,
            payee,
            10_000,
            1_000,
            1,
        )
        .is_err());
        assert!(SignedStreamOpenAuth::sign(
            &payer_tree,
            &payer_seed,
            0,
            1,
            900,
            AssetId::VRNM,
            payee,
            10_000,
            1_000,
            MAX_STREAM_CHALLENGE_EPOCHS + 1,
        )
        .is_err());

        let open = SignedStreamOpenAuth::sign(
            &payer_tree,
            &payer_seed,
            0,
            1,
            900,
            AssetId::VRNM,
            payee,
            10_000,
            1_000,
            10,
        )
        .unwrap();
        ledger.open_stream_channel(&open).unwrap();

        // HIGH-16: Attempting to inflate window to u64::MAX - 50 or compress to 1 MUST fail!
        let lockup_claim = SignedStreamUnilateralCloseAuth::sign(
            &payee_tree,
            &payee_seed,
            0,
            1,
            900,
            AssetId::VRNM,
            payer,
            payee,
            0,
            0,
            10_000,
            u64::MAX - 50,
            None,
        )
        .unwrap();
        assert!(ledger.initiate_unilateral_stream_close(&lockup_claim, 50).is_err());

        let compressed_claim = SignedStreamUnilateralCloseAuth::sign(
            &payer_tree,
            &payer_seed,
            1,
            1,
            900,
            AssetId::VRNM,
            payer,
            payee,
            0,
            0,
            10_000,
            1,
            None,
        )
        .unwrap();
        assert!(ledger.initiate_unilateral_stream_close(&compressed_claim, 50).is_err());

        // Valid pinned window = 10 advances last_observed_epoch to 50
        let valid_claim = SignedStreamUnilateralCloseAuth::sign(
            &payer_tree,
            &payer_seed,
            2,
            1,
            900,
            AssetId::VRNM,
            payer,
            payee,
            0,
            0,
            10_000,
            10,
            None,
        )
        .unwrap();
        ledger.initiate_unilateral_stream_close(&valid_claim, 50).unwrap();

        // MED-11: Regressed epoch 49 (< 50) MUST be rejected on contest and finalize!
        let newer_ckpt = SignedStreamCheckpoint::sign(
            &payer_tree,
            &payer_seed,
            3,
            1,
            900,
            AssetId::VRNM,
            payee,
            1,
            2_000,
        )
        .unwrap();
        assert!(ledger
            .contest_unilateral_stream_close_and_slash(
                900,
                AssetId::VRNM,
                payer,
                payee,
                &newer_ckpt,
                49,
            )
            .is_err());
        assert!(ledger
            .finalize_unilateral_stream_close(900, AssetId::VRNM, payer, payee, 49)
            .is_err());
        ledger
            .finalize_unilateral_stream_close(900, AssetId::VRNM, payer, payee, 61)
            .unwrap();

        // Regressed epoch 60 (< 61) on initiate MUST also be rejected!
        let open2 = SignedStreamOpenAuth::sign(
            &payer_tree,
            &payer_seed,
            4,
            1,
            901,
            AssetId::VRNM,
            payee,
            5_000,
            500,
            10,
        )
        .unwrap();
        ledger.open_stream_channel(&open2).unwrap();
        let claim2 = SignedStreamUnilateralCloseAuth::sign(
            &payer_tree,
            &payer_seed,
            5,
            1,
            901,
            AssetId::VRNM,
            payer,
            payee,
            0,
            0,
            5_000,
            10,
            None,
        )
        .unwrap();
        assert!(ledger.initiate_unilateral_stream_close(&claim2, 60).is_err());

        // MED-10: Chain MAX_BACKED_TURNSTILE_DEPTH - 1 (63) wrappers over VRNM (64 total nodes).
        // 64th node is valid across create/mint/transfer/burn; 65th node fails at CreateAsset!
        let mut cur_backing = AssetId::VRNM;
        let mut nonce = 0u64;
        let mut leaf = 0u32;
        for depth in 1..MAX_BACKED_TURNSTILE_DEPTH {
            let mut controls = AssetControls::trustless_immutable(0);
            controls.allow_turnstile_wrapping = true;
            let m = AssetManifest {
                version: ASSET_MANIFEST_VERSION,
                symbol: format!("W{depth}"),
                name: format!("Wrapped{depth}"),
                decimals: 0,
                creator,
                creator_nonce: depth as u64,
                supply_policy: AssetSupplyPolicy::BackedTurnstile {
                    backing_asset: cur_backing,
                    ratio_num: 1,
                    ratio_den: 1,
                },
                privacy_mode: AssetPrivacyMode::ExpressPublic,
                controls,
                metadata_hash: [depth as u8; 32],
            };
            let op = SignedAssetOp::sign(
                &creator_tree,
                &creator_seed,
                leaf,
                1,
                nonce,
                AssetOpPayload::CreateAsset {
                    manifest: m.clone(),
                    initial_recipient: creator,
                },
            )
            .unwrap();
            ledger.apply_signed_op(&op, 100).unwrap();
            cur_backing = m.derive_asset_id().unwrap();
            nonce += 1;
            leaf += 1;
        }
        // 64th wrapper (65th node) MUST fail closed at creation time!
        let mut deep_controls = AssetControls::trustless_immutable(0);
        deep_controls.allow_turnstile_wrapping = true;
        let too_deep = AssetManifest {
            version: ASSET_MANIFEST_VERSION,
            symbol: "W64".to_owned(),
            name: "Wrapped64".to_owned(),
            decimals: 0,
            creator,
            creator_nonce: 64,
            supply_policy: AssetSupplyPolicy::BackedTurnstile {
                backing_asset: cur_backing,
                ratio_num: 1,
                ratio_den: 1,
            },
            privacy_mode: AssetPrivacyMode::ExpressPublic,
            controls: deep_controls,
            metadata_hash: [64u8; 32],
        };
        let bad_create = SignedAssetOp::sign(
            &creator_tree,
            &creator_seed,
            leaf,
            1,
            nonce,
            AssetOpPayload::CreateAsset {
                manifest: too_deep,
                initial_recipient: creator,
            },
        )
        .unwrap();
        assert!(matches!(
            ledger.apply_signed_op(&bad_create, 100),
            Err(SovereignAssetError::PolicyViolation(_))
        ));
        ledger
            .check_backing_chain_controls(cur_backing, &[creator])
            .unwrap();
        ledger.verify_all_conservation().unwrap();
    }

    #[test]
    fn test_r16_h09_m04_unilateral_stream_pause_delist_and_checkpoint_replay() {
        let mut ledger = MultiAssetLedger::new(1);
        let (issuer_seed, issuer_tree, issuer) = make_keypair(0xA1);
        let (payer_seed, payer_tree, payer) = make_keypair(0xA2);
        let (payee_seed, _payee_tree, payee) = make_keypair(0xA3);
        let _ = payee_seed;

        let controls = AssetControls {
            can_pause: true,
            allowlist_only: true,
            burn_bps: 0,
            controller: Some(issuer),
            allow_turnstile_wrapping: false,
        };
        let manifest = AssetManifest {
            version: ASSET_MANIFEST_VERSION,
            symbol: "H09".to_owned(),
            name: "H09Guard".to_owned(),
            decimals: 0,
            creator: issuer,
            creator_nonce: 1,
            supply_policy: AssetSupplyPolicy::FixedCap {
                initial_supply: 100_000,
            },
            privacy_mode: AssetPrivacyMode::ExpressPublic,
            controls,
            metadata_hash: [0x09; 32],
        };
        let asset_id = manifest.derive_asset_id().unwrap();
        let create_op = SignedAssetOp::sign(
            &issuer_tree,
            &issuer_seed,
            0,
            1,
            0,
            AssetOpPayload::CreateAsset {
                manifest,
                initial_recipient: issuer,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&create_op, 1).unwrap();

        // Allowlist payer and payee and fund payer.
        for (idx, acct) in [payer, payee].into_iter().enumerate() {
            let op = SignedAssetOp::sign(
                &issuer_tree,
                &issuer_seed,
                (idx + 1) as u32,
                1,
                (idx + 1) as u64,
                AssetOpPayload::SetAllowlist {
                    asset_id,
                    account: acct,
                    allowed: true,
                },
            )
            .unwrap();
            ledger.apply_signed_op(&op, 1).unwrap();
        }
        let fund_op = SignedAssetOp::sign(
            &issuer_tree,
            &issuer_seed,
            3,
            1,
            3,
            AssetOpPayload::Transfer {
                asset_id,
                to: payer,
                amount: 50_000,
                memo_hash: [0u8; 32],
            },
        )
        .unwrap();
        ledger.apply_signed_op(&fund_op, 1).unwrap();

        // Open two channels: #1 for pause-window attack, #2 for delisted-payer slashing immunity.
        let open1 = SignedStreamOpenAuth::sign(
            &payer_tree,
            &payer_seed,
            0,
            1,
            1,
            asset_id,
            payee,
            10_000,
            1_000,
            5,
        )
        .unwrap();
        ledger.open_stream_channel(&open1).unwrap();
        let open2 = SignedStreamOpenAuth::sign(
            &payer_tree,
            &payer_seed,
            1,
            1,
            2,
            asset_id,
            payee,
            10_000,
            1_000,
            5,
        )
        .unwrap();
        ledger.open_stream_channel(&open2).unwrap();

        // H-09 vector 1a: Pause asset -> payer CANNOT initiate unilateral close while paused!
        let pause_op = SignedAssetOp::sign(
            &issuer_tree,
            &issuer_seed,
            4,
            1,
            4,
            AssetOpPayload::SetPaused {
                asset_id,
                paused: true,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&pause_op, 2).unwrap();
        let paused_claim = SignedStreamUnilateralCloseAuth::sign(
            &payer_tree,
            &payer_seed,
            2,
            1,
            1,
            asset_id,
            payer,
            payee,
            0,
            0,
            10_000,
            5,
            None,
        )
        .unwrap();
        assert!(matches!(
            ledger.initiate_unilateral_stream_close(&paused_claim, 10),
            Err(SovereignAssetError::AssetPaused(id)) if id == asset_id
        ));

        // H-09 vector 1b: Unpause, payer initiates stale close at epoch 10 (matures 15),
        // then issuer pauses at epoch 11! Payee STILL submits fraud proof at epoch 12 during pause,
        // cancelling the stale close and locking 100% slash claimable after unpause!
        let unpause_op = SignedAssetOp::sign(
            &issuer_tree,
            &issuer_seed,
            5,
            1,
            5,
            AssetOpPayload::SetPaused {
                asset_id,
                paused: false,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&unpause_op, 3).unwrap();
        ledger
            .initiate_unilateral_stream_close(&paused_claim, 10)
            .unwrap();
        let pause_op2 = SignedAssetOp::sign(
            &issuer_tree,
            &issuer_seed,
            6,
            1,
            6,
            AssetOpPayload::SetPaused {
                asset_id,
                paused: true,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&pause_op2, 11).unwrap();
        let ckpt1 = SignedStreamCheckpoint::sign(
            &payer_tree,
            &payer_seed,
            3,
            1,
            1,
            asset_id,
            payee,
            1,
            4_000,
        )
        .unwrap();
        ledger
            .contest_unilateral_stream_close_and_slash(1, asset_id, payer, payee, &ckpt1, 12)
            .expect("H-09: fraud proof MUST be accepted even while asset is paused");
        // Conservation holds while payout awaits unpause.
        ledger.verify_all_conservation().unwrap();
        assert_eq!(ledger.balance_of(asset_id, payee), 0);
        // Payer cannot finalize after maturity because stale close was cancelled!
        assert!(ledger
            .finalize_unilateral_stream_close(1, asset_id, payer, payee, 20)
            .is_err());
        // Unpause -> payee claims 100% of deposit + cheater_bond (11_000)!
        let unpause_op2 = SignedAssetOp::sign(
            &issuer_tree,
            &issuer_seed,
            7,
            1,
            7,
            AssetOpPayload::SetPaused {
                asset_id,
                paused: false,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&unpause_op2, 13).unwrap();
        ledger
            .claim_slashed_stream_escrow(1, asset_id, payer, payee)
            .unwrap();
        assert_eq!(ledger.balance_of(asset_id, payee), 11_000);

        // H-09 vector 2: Payer initiates stale close on #2, THEN gets delisted from allowlist ->
        // allowlisted payee MUST still be able to slash 100% (no delisted-payer immunity)!
        let stale2 = SignedStreamUnilateralCloseAuth::sign(
            &payer_tree,
            &payer_seed,
            4,
            1,
            2,
            asset_id,
            payer,
            payee,
            0,
            0,
            10_000,
            5,
            None,
        )
        .unwrap();
        ledger
            .initiate_unilateral_stream_close(&stale2, 20)
            .unwrap();
        let delist_payer = SignedAssetOp::sign(
            &issuer_tree,
            &issuer_seed,
            8,
            1,
            8,
            AssetOpPayload::SetAllowlist {
                asset_id,
                account: payer,
                allowed: false,
            },
        )
        .unwrap();
        ledger.apply_signed_op(&delist_payer, 20).unwrap();

        // M-04: Reusing already-spent leaf 3 from ckpt1 on channel #2 MUST be rejected!
        let reused_leaf_ckpt = SignedStreamCheckpoint::sign(
            &payer_tree,
            &payer_seed,
            3,
            1,
            2,
            asset_id,
            payee,
            1,
            5_000,
        )
        .unwrap();
        assert!(matches!(
            ledger.contest_unilateral_stream_close_and_slash(
                2,
                asset_id,
                payer,
                payee,
                &reused_leaf_ckpt,
                21,
            ),
            Err(SovereignAssetError::ReplayDetected(_))
        ));

        // Fresh leaf 5 slashes delisted payer cleanly to allowlisted payee!
        let fresh_ckpt2 = SignedStreamCheckpoint::sign(
            &payer_tree,
            &payer_seed,
            5,
            1,
            2,
            asset_id,
            payee,
            1,
            5_000,
        )
        .unwrap();
        ledger
            .contest_unilateral_stream_close_and_slash(
                2,
                asset_id,
                payer,
                payee,
                &fresh_ckpt2,
                21,
            )
            .expect("H-09: delisted payer must NOT have slashing immunity");
        assert_eq!(ledger.balance_of(asset_id, payee), 22_000);
        ledger.verify_all_conservation().unwrap();
    }
}
