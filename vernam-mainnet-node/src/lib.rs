//! Ultra-minimal Vernam (VRNM) v6.2 production mainnet node library.
//!
//! Security boundary:
//! - `#![forbid(unsafe_code)]` across the entire crate.
//! - Zero external crate dependencies.
//! - Strict Nest DAG sealing (`CRIT-R2-01`): depends ONLY on `vernam-primitives`,
//!   `vernam-persist`, `vernam-mem`, and `vernam-rdtsc` (NEVER `vernam-kernel` or `vernam-rs`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use vernam_mem::volatile_zero_bytes;
use vernam_persist::{DurableKernel, PersistError, SafetyFreezeState};
use vernam_primitives::field::PRIME_P;
use vernam_primitives::keccak256::Sha3_256;
use vernam_primitives::supply::{
    BPS_DENOMINATOR, DEFAULT_FEE_BURN_BPS, EPOCHS_PER_HALVING, INITIAL_EPOCH_REWARD, MAX_SUPPLY,
    MIN_ACCOUNT_RESERVE_VERN, MIN_BASE_FEE_VERN, TAIL_EMISSION_FLOOR, VERN_PER_VRNM,
};
use vernam_rdtsc::{rdseed64, read_hw_counter};

/// Crate version string reported by `vernam-node`.
pub const NODE_VERSION: &str = "6.2.0";

/// Maximum genesis file size accepted by `genesis verify` (1 MiB).
pub const MAX_GENESIS_BYTES: usize = 1024 * 1024;

/// Maximum HTTP request buffer size accepted by the minimal status/metrics server (16 KiB).
pub const MAX_HTTP_REQUEST_BYTES: usize = 16 * 1024;

/// Maximum JSON nesting depth accepted while parsing genesis descriptors.
const MAX_JSON_DEPTH: usize = 16;

/// Maximum concurrent HTTP connections served simultaneously.
const MAX_CONCURRENT_CONNS: usize = 32;

/// Socket read/write timeout for bounded HTTP requests.
const HTTP_IO_TIMEOUT: Duration = Duration::from_secs(5);

/// Local persistent manifest seed filename stored with 0600 permissions inside `data_dir`.
const MANIFEST_SEED_FILE: &str = ".manifest_seed.bin";

/// Canonical Lean 4 theorem and digest counts locked for v6.2.
pub const LEAN4_THEOREM_COUNT: usize = 111;
pub const LOCKED_DIGEST_COUNT: usize = 41;

/// Errors returned by `vernam-mainnet-node`.
#[derive(Debug)]
pub enum NodeError {
    Io(std::io::Error),
    Persist(PersistError),
    GenesisTooLarge { limit: usize },
    GenesisInvalid(String),
    SeedMissingForExistingStore,
    SeedCorrupt(String),
    ConfigInvalid(String),
}

impl fmt::Display for NodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "I/O error: {e}"),
            Self::Persist(e) => write!(f, "durable kernel persistence error: {e:?}"),
            Self::GenesisTooLarge { limit } => {
                write!(f, "genesis file exceeds maximum allowed size ({limit} bytes)")
            }
            Self::GenesisInvalid(msg) => write!(f, "invalid genesis descriptor: {msg}"),
            Self::SeedMissingForExistingStore => write!(
                f,
                "existing kernel store detected without {MANIFEST_SEED_FILE}; refusing fail-open reset"
            ),
            Self::SeedCorrupt(msg) => write!(f, "corrupt {MANIFEST_SEED_FILE}: {msg}"),
            Self::ConfigInvalid(msg) => write!(f, "invalid node configuration: {msg}"),
        }
    }
}

impl std::error::Error for NodeError {}

impl From<std::io::Error> for NodeError {
    fn from(err: std::io::Error) -> Self {
        Self::Io(err)
    }
}

impl From<PersistError> for NodeError {
    fn from(err: PersistError) -> Self {
        Self::Persist(err)
    }
}

// ============================================================================
// Pure FIPS 180-4 SHA-256 (Zero External Dependencies)
// ============================================================================

const SHA256_H0: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_compress(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    for (i, chunk) in block.chunks_exact(4).enumerate() {
        w[i] = u32::from_be_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }

    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(SHA256_K[i])
            .wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }

    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

/// Compute the FIPS 180-4 SHA-256 digest of `data`.
pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut state = SHA256_H0;
    let mut chunks = data.chunks_exact(64);
    for chunk in &mut chunks {
        let mut block = [0u8; 64];
        block.copy_from_slice(chunk);
        sha256_compress(&mut state, &block);
    }

    let rem = chunks.remainder();
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut pad = [0u8; 128];
    pad[..rem.len()].copy_from_slice(rem);
    pad[rem.len()] = 0x80;
    let total_pad_len = if rem.len() < 56 { 64 } else { 128 };
    pad[total_pad_len - 8..total_pad_len].copy_from_slice(&bit_len.to_be_bytes());

    let mut b0 = [0u8; 64];
    b0.copy_from_slice(&pad[..64]);
    sha256_compress(&mut state, &b0);
    if total_pad_len == 128 {
        let mut b1 = [0u8; 64];
        b1.copy_from_slice(&pad[64..128]);
        sha256_compress(&mut state, &b1);
    }

    let mut out = [0u8; 32];
    for (i, word) in state.iter().enumerate() {
        out[i * 4..(i + 1) * 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

/// Encode bytes as lowercase hexadecimal.
pub fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

// ============================================================================
// Bounded Zero-Dependency JSON Parser (Rejects Duplicate Keys & Deep Nesting)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum JsonValue {
    Null,
    Bool(bool),
    Uint(u64),
    NegOrFloat(String),
    Str(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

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

    fn expect(&mut self, expected: u8) -> Result<(), String> {
        match self.peek() {
            Some(b) if b == expected => {
                self.pos += 1;
                Ok(())
            }
            _ => Err(format!(
                "expected '{}' at byte offset {}",
                expected as char, self.pos
            )),
        }
    }

    fn parse_root(&mut self) -> Result<JsonValue, String> {
        let val = self.parse_value(0)?;
        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err(format!("unexpected trailing bytes at offset {}", self.pos));
        }
        Ok(val)
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonValue, String> {
        self.skip_ws();
        let b = self
            .peek()
            .ok_or_else(|| format!("unexpected EOF at offset {}", self.pos))?;
        match b {
            b'{' | b'[' if depth >= MAX_JSON_DEPTH => Err(format!(
                "JSON nesting depth exceeds limit ({MAX_JSON_DEPTH})"
            )),
            b'{' => self.parse_object(depth + 1),
            b'[' => self.parse_array(depth + 1),
            b'"' => self.parse_string().map(JsonValue::Str),
            b't' => self.parse_literal(b"true", JsonValue::Bool(true)),
            b'f' => self.parse_literal(b"false", JsonValue::Bool(false)),
            b'n' => self.parse_literal(b"null", JsonValue::Null),
            b'-' | b'0'..=b'9' => self.parse_number(),
            other => Err(format!(
                "unexpected byte 0x{other:02x} at offset {}",
                self.pos
            )),
        }
    }

    fn parse_literal(&mut self, lit: &[u8], val: JsonValue) -> Result<JsonValue, String> {
        if self.bytes.len().saturating_sub(self.pos) >= lit.len()
            && &self.bytes[self.pos..self.pos + lit.len()] == lit
        {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid JSON literal at offset {}", self.pos))
        }
    }

    fn parse_number(&mut self) -> Result<JsonValue, String> {
        let start = self.pos;
        let mut is_plain_uint = true;
        if self.peek() == Some(b'-') {
            is_plain_uint = false;
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(format!("leading zero in JSON number at offset {start}"));
                }
            }
            Some(b'1'..=b'9') => {
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(format!("malformed JSON number at offset {start}")),
        }
        if self.peek() == Some(b'.') {
            is_plain_uint = false;
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!("malformed fractional JSON number at offset {start}"));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_plain_uint = false;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!("malformed exponent in JSON number at offset {start}"));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|e| format!("invalid UTF-8 number: {e}"))?;
        if is_plain_uint {
            let v = s
                .parse::<u64>()
                .map_err(|_| format!("unsigned integer overflow at offset {start}"))?;
            Ok(JsonValue::Uint(v))
        } else {
            Ok(JsonValue::NegOrFloat(s.to_string()))
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        if self.bytes.len().saturating_sub(self.pos) < 4 {
            return Err(format!("truncated unicode escape at offset {}", self.pos));
        }
        let s = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
            .map_err(|e| format!("unicode escape UTF-8 error: {e}"))?;
        // from_str_radix accepts a leading '+', which JSON escapes cannot contain.
        if !s.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!(
                "invalid hex in unicode escape at offset {}",
                self.pos
            ));
        }
        let val = u16::from_str_radix(s, 16)
            .map_err(|e| format!("invalid hex in unicode escape: {e}"))?;
        self.pos += 4;
        Ok(val)
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect(b'"')?;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b < 0x20 {
                return Err(format!(
                    "unescaped control character in JSON string at offset {}",
                    self.pos
                ));
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = self.peek().ok_or("unterminated JSON string escape")?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code)
                            && self.bytes.len().saturating_sub(self.pos) >= 6
                            && &self.bytes[self.pos..self.pos + 2] == b"\\u"
                        {
                            self.pos += 2;
                            let low = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return Err("invalid surrogate pair in JSON string".to_string());
                            }
                            let cp = 0x10000
                                + (((code as u32 - 0xD800) << 10) | (low as u32 - 0xDC00));
                            let ch = char::from_u32(cp)
                                .ok_or("invalid surrogate scalar in JSON string")?;
                            out.push(ch);
                        } else if (0xD800..=0xDFFF).contains(&code) {
                            return Err("unpaired surrogate in JSON string".to_string());
                        } else {
                            let ch = char::from_u32(code as u32)
                                .ok_or("invalid unicode scalar in JSON string")?;
                            out.push(ch);
                        }
                    }
                    other => {
                        return Err(format!(
                            "invalid JSON escape '\\{}' at offset {}",
                            other as char, self.pos
                        ));
                    }
                }
            } else if b < 0x80 {
                out.push(b as char);
                self.pos += 1;
            } else {
                let tail = std::str::from_utf8(&self.bytes[self.pos..])
                    .map_err(|e| format!("invalid UTF-8 string: {e}"))?;
                let ch = tail.chars().next().ok_or("unexpected UTF-8 EOF")?;
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonValue, String> {
        self.expect(b'[')?;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            items.push(self.parse_value(depth)?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(items));
                }
                _ => return Err(format!("expected ',' or ']' at offset {}", self.pos)),
            }
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonValue, String> {
        self.expect(b'{')?;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            self.expect(b':')?;
            let val = self.parse_value(depth)?;
            if map.insert(key.clone(), val).is_some() {
                return Err(format!("duplicate JSON key '{key}'"));
            }
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                _ => return Err(format!("expected ',' or '}}' at offset {}", self.pos)),
            }
        }
    }
}

// ============================================================================
// Canonical Genesis Verification (`vernam-node genesis verify <path>`)
// ============================================================================

/// Verified summary of a canonical Vernam genesis JSON descriptor.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GenesisSummary {
    pub chain_id: u64,
    pub address_hrp: String,
    pub prime_p: u128,
    pub max_supply_vern: u64,
    pub tail_emission_vern: u64,
    pub fee_burn_bps: u16,
    pub min_validators: u64,
    pub sha256_bytes: [u8; 32],
    pub sha256_hex: String,
}

impl GenesisSummary {
    /// Canonical single-line PASS report printed by `vernam-node genesis verify`.
    pub fn pass_line(&self) -> String {
        format!("PASS | chain_id={} | sha256={}", self.chain_id, self.sha256_hex)
    }
}

fn require_u64(obj: &BTreeMap<String, JsonValue>, key: &str) -> Result<u64, NodeError> {
    match obj.get(key) {
        Some(JsonValue::Uint(v)) => Ok(*v),
        Some(_) => Err(NodeError::GenesisInvalid(format!(
            "field '{key}' must be an unsigned integer"
        ))),
        None => Err(NodeError::GenesisInvalid(format!(
            "missing required field '{key}'"
        ))),
    }
}

fn require_str<'a>(obj: &'a BTreeMap<String, JsonValue>, key: &str) -> Result<&'a str, NodeError> {
    match obj.get(key) {
        Some(JsonValue::Str(s)) => Ok(s.as_str()),
        Some(_) => Err(NodeError::GenesisInvalid(format!(
            "field '{key}' must be a string"
        ))),
        None => Err(NodeError::GenesisInvalid(format!(
            "missing required field '{key}'"
        ))),
    }
}

/// Read up to `MAX_GENESIS_BYTES` (1 MiB) from `path` and validate canonical genesis fields.
pub fn verify_genesis_file(path: impl AsRef<Path>) -> Result<GenesisSummary, NodeError> {
    let file = File::open(path.as_ref())?;
    let mut raw = Vec::new();
    let mut limited = file.take((MAX_GENESIS_BYTES as u64) + 1);
    limited.read_to_end(&mut raw)?;
    if raw.len() > MAX_GENESIS_BYTES {
        return Err(NodeError::GenesisTooLarge {
            limit: MAX_GENESIS_BYTES,
        });
    }
    verify_genesis_bytes(&raw)
}

/// Validate canonical genesis JSON bytes and compute their FIPS 180-4 SHA-256 digest.
pub fn verify_genesis_bytes(raw: &[u8]) -> Result<GenesisSummary, NodeError> {
    if raw.is_empty() {
        return Err(NodeError::GenesisInvalid("empty genesis file".to_string()));
    }
    if raw.len() > MAX_GENESIS_BYTES {
        return Err(NodeError::GenesisTooLarge {
            limit: MAX_GENESIS_BYTES,
        });
    }
    let text = std::str::from_utf8(raw)
        .map_err(|e| NodeError::GenesisInvalid(format!("non-UTF-8 genesis bytes: {e}")))?;
    let root = JsonParser::new(text)
        .parse_root()
        .map_err(NodeError::GenesisInvalid)?;
    let obj = match &root {
        JsonValue::Object(m) => m,
        _ => {
            return Err(NodeError::GenesisInvalid(
                "genesis root must be a JSON object".to_string(),
            ));
        }
    };

    let chain_id = require_u64(obj, "chain_id")?;
    if chain_id == 0 {
        return Err(NodeError::GenesisInvalid(
            "chain_id must be non-zero".to_string(),
        ));
    }

    let address_hrp = require_str(obj, "address_hrp")?;
    if address_hrp.is_empty()
        || address_hrp.len() > 16
        || !address_hrp
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
    {
        return Err(NodeError::GenesisInvalid(format!(
            "invalid address_hrp '{address_hrp}'"
        )));
    }
    if chain_id == 1 && address_hrp != "vrnm" {
        return Err(NodeError::GenesisInvalid(format!(
            "mainnet chain_id=1 requires address_hrp 'vrnm', got '{address_hrp}'"
        )));
    }
    if chain_id == 2 && address_hrp != "tvrnm" {
        return Err(NodeError::GenesisInvalid(format!(
            "testnet chain_id=2 requires address_hrp 'tvrnm', got '{address_hrp}'"
        )));
    }
    if obj.contains_key("network") {
        let network = require_str(obj, "network")?;
        match (chain_id, network) {
            (1, "mainnet") | (2, "testnet") => {}
            (1 | 2, _) | (_, "mainnet" | "testnet" | "") => {
                return Err(NodeError::GenesisInvalid(format!(
                    "network '{network}' does not match chain_id={chain_id}"
                )));
            }
            _ => {}
        }
    }

    let prime_p_str = require_str(obj, "prime_p")?;
    let prime_p = prime_p_str
        .parse::<u128>()
        .map_err(|_| NodeError::GenesisInvalid(format!("invalid prime_p '{prime_p_str}'")))?;
    if prime_p != PRIME_P {
        return Err(NodeError::GenesisInvalid(format!(
            "prime_p mismatch: expected {PRIME_P}, got {prime_p}"
        )));
    }

    let max_supply_vern = require_u64(obj, "max_supply_vern")?;
    if max_supply_vern != MAX_SUPPLY {
        return Err(NodeError::GenesisInvalid(format!(
            "max_supply_vern mismatch: expected {MAX_SUPPLY}, got {max_supply_vern}"
        )));
    }

    let tail_emission_vern = require_u64(obj, "tail_emission_vern")?;
    if tail_emission_vern != TAIL_EMISSION_FLOOR {
        return Err(NodeError::GenesisInvalid(format!(
            "tail_emission_vern mismatch: expected {TAIL_EMISSION_FLOOR}, got {tail_emission_vern}"
        )));
    }

    let fee_burn_bps_u64 = require_u64(obj, "fee_burn_bps")?;
    if fee_burn_bps_u64 > BPS_DENOMINATOR as u64 || fee_burn_bps_u64 != DEFAULT_FEE_BURN_BPS as u64
    {
        return Err(NodeError::GenesisInvalid(format!(
            "fee_burn_bps mismatch: expected {DEFAULT_FEE_BURN_BPS}, got {fee_burn_bps_u64}"
        )));
    }

    let min_validators = require_u64(obj, "min_validators")?;
    if min_validators < 4 {
        return Err(NodeError::GenesisInvalid(format!(
            "min_validators must be >= 4 for BFT safety, got {min_validators}"
        )));
    }

    // Optional canonical constants check when present in genesis JSON.
    if obj.contains_key("vern_per_vrnm") && require_u64(obj, "vern_per_vrnm")? != VERN_PER_VRNM {
        return Err(NodeError::GenesisInvalid(format!(
            "vern_per_vrnm mismatch: expected {VERN_PER_VRNM}"
        )));
    }
    if obj.contains_key("initial_epoch_reward_vern")
        && require_u64(obj, "initial_epoch_reward_vern")? != INITIAL_EPOCH_REWARD
    {
        return Err(NodeError::GenesisInvalid(format!(
            "initial_epoch_reward_vern mismatch: expected {INITIAL_EPOCH_REWARD}"
        )));
    }
    if obj.contains_key("epochs_per_halving")
        && require_u64(obj, "epochs_per_halving")? != EPOCHS_PER_HALVING
    {
        return Err(NodeError::GenesisInvalid(format!(
            "epochs_per_halving mismatch: expected {EPOCHS_PER_HALVING}"
        )));
    }
    if obj.contains_key("min_base_fee_vern")
        && require_u64(obj, "min_base_fee_vern")? != MIN_BASE_FEE_VERN
    {
        return Err(NodeError::GenesisInvalid(format!(
            "min_base_fee_vern mismatch: expected {MIN_BASE_FEE_VERN}"
        )));
    }
    if obj.contains_key("account_creation_reserve_vern")
        && require_u64(obj, "account_creation_reserve_vern")? != MIN_ACCOUNT_RESERVE_VERN
    {
        return Err(NodeError::GenesisInvalid(format!(
            "account_creation_reserve_vern mismatch: expected {MIN_ACCOUNT_RESERVE_VERN}"
        )));
    }
    if obj.contains_key("max_committee_size")
        && require_u64(obj, "max_committee_size")? < min_validators
    {
        return Err(NodeError::GenesisInvalid(
            "max_committee_size must be >= min_validators".to_string(),
        ));
    }

    let sha256_bytes = sha256(raw);
    let sha256_hex = encode_hex(&sha256_bytes);
    Ok(GenesisSummary {
        chain_id,
        address_hrp: address_hrp.to_string(),
        prime_p,
        max_supply_vern,
        tail_emission_vern,
        fee_burn_bps: fee_burn_bps_u64 as u16,
        min_validators,
        sha256_bytes,
        sha256_hex,
    })
}

// ============================================================================
// Audit Surface Report (`vernam-node audit-surface`)
// ============================================================================

/// Render the exact audit-surface report for `vernam-mainnet-node`.
pub fn audit_surface_report() -> String {
    let hw_cycle = read_hw_counter();
    format!(
        "Vernam Ultra-Minimal Mainnet Node Audit Surface\n\
         crate: vernam-mainnet-node (bin: vernam-node) v{NODE_VERSION}\n\
         direct_workspace_deps: vernam-primitives, vernam-persist, vernam-mem, vernam-rdtsc\n\
         sealed_ring2_transitive: vernam-kernel (privately encapsulated inside vernam-persist; CRIT-R2-01)\n\
         external_crates: 0\n\
         vernam_rs_rd_modules: 0\n\
         unsafe_policy: #![forbid(unsafe_code)]\n\
         formal_verification: {LEAN4_THEOREM_COUNT} Lean 4 theorems, {LOCKED_DIGEST_COUNT} locked digests\n\
         hw_cycle_probe: {hw_cycle}\n"
    )
}

// ============================================================================
// OS Entropy, Manifest Seed Provisioning & DurableKernel Bootstrap
// ============================================================================

fn read_os_random_32(domain: &[u8]) -> Result<[u8; 32], NodeError> {
    let mut os_bytes = [0u8; 32];
    let mut urandom = File::open("/dev/urandom")?;
    urandom.read_exact(&mut os_bytes)?;

    let mut hasher = Sha3_256::new();
    hasher.update(domain);
    hasher.update(&os_bytes);
    hasher.update(&read_hw_counter().to_le_bytes());
    if let Some(hw) = rdseed64() {
        hasher.update(&hw.to_le_bytes());
    }
    hasher.update(&std::process::id().to_le_bytes());
    let mut out = hasher.finalize();
    volatile_zero_bytes(&mut os_bytes);

    if out == [0u8; 32] {
        out[0] = 1;
    }
    Ok(out)
}

fn dir_has_existing_kernel_artifacts(dir: &Path) -> Result<bool, NodeError> {
    if !dir.exists() {
        return Ok(false);
    }
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        if let Some(name) = entry.file_name().to_str() {
            if name == "MANIFEST.current"
                || name == "MANIFEST.anchor"
                || name.starts_with("MANIFEST.tmp.")
                || name.starts_with("delta_")
                || name.starts_with("hwm_")
                || name.starts_with("state_")
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn open_0600_create_new_file(path: &Path) -> std::io::Result<File> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    opts.open(path)
}

fn load_or_create_manifest_seed(dir: &Path) -> Result<[u8; 32], NodeError> {
    fs::create_dir_all(dir)?;
    let seed_path = dir.join(MANIFEST_SEED_FILE);
    if seed_path.exists() {
        let mut bytes = fs::read(&seed_path)?;
        if bytes.len() != 32 {
            volatile_zero_bytes(&mut bytes);
            return Err(NodeError::SeedCorrupt(format!(
                "expected 32 bytes, found {}",
                bytes.len()
            )));
        }
        let mut seed = [0u8; 32];
        seed.copy_from_slice(&bytes);
        volatile_zero_bytes(&mut bytes);
        if seed == [0u8; 32] {
            return Err(NodeError::SeedCorrupt("all-zero manifest seed".to_string()));
        }
        return Ok(seed);
    }

    if dir_has_existing_kernel_artifacts(dir)? {
        return Err(NodeError::SeedMissingForExistingStore);
    }

    let mut seed = read_os_random_32(b"VRNM-MINIMAL-MANIFEST-SEED-V1")?;
    let mut f = open_0600_create_new_file(&seed_path)?;
    f.write_all(&seed)?;
    f.sync_all()?;
    drop(f);
    File::open(dir)?.sync_all()?;

    let out = seed;
    volatile_zero_bytes(&mut seed);
    Ok(out)
}

/// Configuration for launching a minimal production mainnet node HTTP server.
#[derive(Debug, Clone)]
pub struct ServeConfig {
    pub bind_addr: String,
    pub data_dir: PathBuf,
    pub genesis_path: Option<PathBuf>,
}

/// Snapshot of read-only kernel telemetry exposed by `/ready`, `/status`, and `/metrics`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NodeStatusSnapshot {
    pub chain_id: u64,
    pub height: u64,
    pub epoch: u64,
    pub manifest_seq: u64,
    pub frozen: bool,
    pub boot_sync_pending: bool,
    pub total_minted_vern: u64,
    pub total_burned_vern: u64,
    pub circulating_supply_vern: u64,
    pub uptime_seconds: u64,
}

impl NodeStatusSnapshot {
    /// Capture a consistent status snapshot from a live `DurableKernel`.
    pub fn from_kernel(dk: &DurableKernel, started_at: Instant) -> Self {
        let hdr = dk.header();
        let supply = hdr.supply();
        let frozen =
            matches!(hdr.freeze_state(), SafetyFreezeState::Frozen { .. }) || dk.is_io_halted();
        let boot_sync_pending = !dk.boot_sync_gate().is_active();
        Self {
            chain_id: hdr.chain_id(),
            height: hdr.height(),
            epoch: hdr.epoch(),
            manifest_seq: hdr.manifest_seq(),
            frozen,
            boot_sync_pending,
            total_minted_vern: supply.total_minted,
            total_burned_vern: supply.total_burned,
            circulating_supply_vern: supply.circulating_supply,
            uptime_seconds: started_at.elapsed().as_secs(),
        }
    }

    /// True iff the node is neither safety-frozen nor waiting on Boot Catch-Up Barrier.
    pub const fn is_ready(&self) -> bool {
        !self.frozen && !self.boot_sync_pending
    }

    /// Render the canonical `/status` JSON payload.
    pub fn to_status_json(&self) -> String {
        format!(
            "{{\"version\":\"{NODE_VERSION}\",\"chain_id\":{},\"height\":{},\"epoch\":{},\"manifest_seq\":{},\"frozen\":{},\"boot_sync_pending\":{},\"total_minted_vern\":{},\"total_burned_vern\":{},\"circulating_supply_vern\":{},\"minimal_mainnet_mode\":true}}\n",
            self.chain_id,
            self.height,
            self.epoch,
            self.manifest_seq,
            self.frozen,
            self.boot_sync_pending,
            self.total_minted_vern,
            self.total_burned_vern,
            self.circulating_supply_vern
        )
    }

    /// Render the Prometheus `text/plain; version=0.0.4` `/metrics` payload.
    pub fn to_prometheus_metrics(&self) -> String {
        let frozen_num = u8::from(self.frozen);
        let boot_pending_num = u8::from(self.boot_sync_pending);
        format!(
            "# HELP vernam_block_height Current committed kernel block height.\n\
             # TYPE vernam_block_height gauge\n\
             vernam_block_height {}\n\
             # HELP vernam_safety_frozen Safety freeze latch state (1=frozen, 0=active).\n\
             # TYPE vernam_safety_frozen gauge\n\
             vernam_safety_frozen {}\n\
             # HELP vernam_boot_sync_pending Boot Catch-Up Barrier state (1=pending, 0=active).\n\
             # TYPE vernam_boot_sync_pending gauge\n\
             vernam_boot_sync_pending {}\n\
             # HELP vernam_total_minted_vern Cumulative minted VRNM supply in vern.\n\
             # TYPE vernam_total_minted_vern counter\n\
             vernam_total_minted_vern {}\n\
             # HELP vernam_total_burned_vern Cumulative permanently burned VRNM supply in vern.\n\
             # TYPE vernam_total_burned_vern counter\n\
             vernam_total_burned_vern {}\n\
             # HELP vernam_uptime_seconds Seconds elapsed since vernam-node startup.\n\
             # TYPE vernam_uptime_seconds gauge\n\
             vernam_uptime_seconds {}\n",
            self.height,
            frozen_num,
            boot_pending_num,
            self.total_minted_vern,
            self.total_burned_vern,
            self.uptime_seconds
        )
    }
}

/// Live minimal mainnet node server holding a fail-closed Ring-2 [`DurableKernel`].
pub struct MinimalNodeServer {
    listener: TcpListener,
    local_addr: SocketAddr,
    kernel: Arc<Mutex<DurableKernel>>,
    started_at: Instant,
    shutdown: Arc<AtomicBool>,
    genesis_sha256: Option<String>,
}

impl MinimalNodeServer {
    /// Bind the TCP listener before opening or initializing the Ring-2 [`DurableKernel`].
    pub fn bind_and_open(cfg: &ServeConfig) -> Result<Self, NodeError> {
        let (chain_id, committee_root, genesis_sha256) = if let Some(ref gpath) = cfg.genesis_path {
            let summary = verify_genesis_file(gpath)?;
            let mut h = Sha3_256::new();
            h.update(b"VRNM-MINIMAL-GENESIS-COMMITTEE-V1");
            h.update(&summary.chain_id.to_le_bytes());
            h.update(&summary.sha256_bytes);
            (summary.chain_id, h.finalize(), Some(summary.sha256_hex))
        } else {
            let mut h = Sha3_256::new();
            h.update(b"VRNM-MINIMAL-DEFAULT-MAINNET-COMMITTEE-V1");
            (1u64, h.finalize(), None)
        };

        // A failed bind must not initialize a fresh data directory for this chain.
        let listener = TcpListener::bind(&cfg.bind_addr)?;
        listener.set_nonblocking(true)?;
        let local_addr = listener.local_addr()?;

        let mut manifest_seed = load_or_create_manifest_seed(&cfg.data_dir)?;
        let boot_nonce = read_os_random_32(b"VRNM-MINIMAL-BOOT-NONCE-V1")?;
        let dk_res = DurableKernel::open_or_genesis(
            &cfg.data_dir,
            chain_id,
            committee_root,
            manifest_seed,
            boot_nonce,
            &[],
        );
        volatile_zero_bytes(&mut manifest_seed);
        let dk = dk_res?;

        Ok(Self {
            listener,
            local_addr,
            kernel: Arc::new(Mutex::new(dk)),
            started_at: Instant::now(),
            shutdown: Arc::new(AtomicBool::new(false)),
            genesis_sha256,
        })
    }

    /// Bound local socket address (useful when binding `:0` in tests).
    pub const fn local_addr(&self) -> SocketAddr {
        self.local_addr
    }

    /// Optional verified genesis SHA-256 hex digest when `--genesis` was supplied.
    pub fn genesis_sha256(&self) -> Option<&str> {
        self.genesis_sha256.as_deref()
    }

    /// Clone of the atomic shutdown flag to trigger graceful stop.
    pub fn shutdown_flag(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.shutdown)
    }

    /// Capture the current kernel status snapshot directly.
    pub fn snapshot(&self) -> Result<NodeStatusSnapshot, NodeError> {
        let guard = self
            .kernel
            .lock()
            .map_err(|_| NodeError::ConfigInvalid("kernel mutex poisoned".to_string()))?;
        Ok(NodeStatusSnapshot::from_kernel(&guard, self.started_at))
    }

    /// Serve bounded HTTP requests until the shutdown flag is raised.
    pub fn serve_until_shutdown(&self) -> Result<(), NodeError> {
        let mut workers: Vec<JoinHandle<()>> = Vec::new();
        while !self.shutdown.load(Ordering::Acquire) {
            workers.retain(|h| !h.is_finished());

            match self.listener.accept() {
                Ok((stream, _peer)) => {
                    if workers.len() >= MAX_CONCURRENT_CONNS {
                        let _ = write_http_response(
                            stream,
                            "503 Service Unavailable",
                            "application/json",
                            "{\"error\":\"too many concurrent connections\"}\n",
                            &[],
                        );
                        continue;
                    }
                    let kernel = Arc::clone(&self.kernel);
                    let started_at = self.started_at;
                    let handle = thread::spawn(move || {
                        handle_http_connection(stream, &kernel, started_at);
                    });
                    workers.push(handle);
                }
                Err(e) if e.kind() == ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(10));
                }
                Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                Err(e) => {
                    for h in workers {
                        let _ = h.join();
                    }
                    return Err(NodeError::Io(e));
                }
            }
        }
        for h in workers {
            let _ = h.join();
        }
        Ok(())
    }
}

fn find_header_end(buf: &[u8]) -> Option<usize> {
    if buf.len() >= 4 {
        for i in 0..=buf.len() - 4 {
            if &buf[i..i + 4] == b"\r\n\r\n" {
                return Some(i + 4);
            }
        }
    }
    if buf.len() >= 2 {
        for i in 0..=buf.len() - 2 {
            if &buf[i..i + 2] == b"\n\n" {
                return Some(i + 2);
            }
        }
    }
    None
}

fn write_http_response(
    mut stream: TcpStream,
    status: &str,
    content_type: &str,
    body: &str,
    extra_headers: &[(&str, &str)],
) -> std::io::Result<()> {
    let mut resp = format!(
        "HTTP/1.1 {status}\r\n\
         Content-Type: {content_type}\r\n\
         Content-Length: {}\r\n\
         X-Content-Type-Options: nosniff\r\n\
         Cache-Control: no-store\r\n\
         X-Frame-Options: DENY\r\n\
         Connection: close\r\n",
        body.len()
    );
    for (k, v) in extra_headers {
        resp.push_str(k);
        resp.push_str(": ");
        resp.push_str(v);
        resp.push_str("\r\n");
    }
    resp.push_str("\r\n");
    resp.push_str(body);
    stream.write_all(resp.as_bytes())?;
    stream.flush()
}

fn handle_http_connection(
    mut stream: TcpStream,
    kernel: &Arc<Mutex<DurableKernel>>,
    started_at: Instant,
) {
    let _ = stream.set_nonblocking(false);
    let _ = stream.set_read_timeout(Some(HTTP_IO_TIMEOUT));
    let _ = stream.set_write_timeout(Some(HTTP_IO_TIMEOUT));

    let mut req_buf = Vec::with_capacity(1024);
    let mut chunk = [0u8; 1024];
    loop {
        match stream.read(&mut chunk) {
            Ok(0) => {
                let _ = write_http_response(
                    stream,
                    "400 Bad Request",
                    "application/json",
                    "{\"error\":\"incomplete HTTP headers\"}\n",
                    &[],
                );
                return;
            }
            Ok(n) => {
                if req_buf.len() + n > MAX_HTTP_REQUEST_BYTES {
                    let _ = write_http_response(
                        stream,
                        "413 Payload Too Large",
                        "application/json",
                        "{\"error\":\"request exceeds 16 KiB bound\"}\n",
                        &[],
                    );
                    return;
                }
                req_buf.extend_from_slice(&chunk[..n]);
                if find_header_end(&req_buf).is_some() {
                    break;
                }
            }
            Err(_) => return,
        }
    }

    let Ok(req_str) = std::str::from_utf8(&req_buf) else {
        let _ = write_http_response(
            stream,
            "400 Bad Request",
            "application/json",
            "{\"error\":\"non-UTF-8 HTTP request\"}\n",
            &[],
        );
        return;
    };
    let Some(first_line) = req_str.lines().next() else {
        let _ = write_http_response(
            stream,
            "400 Bad Request",
            "application/json",
            "{\"error\":\"empty HTTP request\"}\n",
            &[],
        );
        return;
    };
    let mut parts = first_line.split_whitespace();
    let Some(method) = parts.next() else {
        let _ = write_http_response(
            stream,
            "400 Bad Request",
            "application/json",
            "{\"error\":\"missing HTTP method\"}\n",
            &[],
        );
        return;
    };
    let Some(target) = parts.next() else {
        let _ = write_http_response(
            stream,
            "400 Bad Request",
            "application/json",
            "{\"error\":\"missing HTTP target\"}\n",
            &[],
        );
        return;
    };
    if !matches!(parts.next(), Some("HTTP/1.0" | "HTTP/1.1")) || parts.next().is_some() {
        let _ = write_http_response(
            stream,
            "400 Bad Request",
            "application/json",
            "{\"error\":\"invalid HTTP request line\"}\n",
            &[],
        );
        return;
    }

    if method != "GET" {
        let _ = write_http_response(
            stream,
            "405 Method Not Allowed",
            "application/json",
            "{\"error\":\"only GET is permitted\"}\n",
            &[("Allow", "GET")],
        );
        return;
    }

    let path = target.split('?').next().unwrap_or(target);
    match path {
        "/healthz" => {
            let _ = write_http_response(
                stream,
                "200 OK",
                "application/json",
                "{\"status\":\"ok\",\"minimal_mainnet_mode\":true}\n",
                &[],
            );
        }
        "/ready" | "/status" | "/metrics" => {
            let snap = match kernel.lock() {
                Ok(guard) => NodeStatusSnapshot::from_kernel(&guard, started_at),
                Err(_) => {
                    let _ = write_http_response(
                        stream,
                        "503 Service Unavailable",
                        "application/json",
                        "{\"error\":\"kernel lock poisoned\"}\n",
                        &[],
                    );
                    return;
                }
            };
            match path {
                "/ready" => {
                    let body = format!(
                        "{{\"ready\":{},\"frozen\":{},\"boot_sync_pending\":{}}}\n",
                        snap.is_ready(),
                        snap.frozen,
                        snap.boot_sync_pending
                    );
                    let status = if snap.is_ready() {
                        "200 OK"
                    } else {
                        "503 Service Unavailable"
                    };
                    let _ = write_http_response(stream, status, "application/json", &body, &[]);
                }
                "/status" => {
                    let body = snap.to_status_json();
                    let _ = write_http_response(stream, "200 OK", "application/json", &body, &[]);
                }
                "/metrics" => {
                    let body = snap.to_prometheus_metrics();
                    let _ = write_http_response(
                        stream,
                        "200 OK",
                        "text/plain; version=0.0.4; charset=utf-8",
                        &body,
                        &[],
                    );
                }
                _ => {}
            }
        }
        _ => {
            let _ = write_http_response(
                stream,
                "404 Not Found",
                "application/json",
                "{\"error\":\"not found\"}\n",
                &[],
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn workspace_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("workspace root")
            .to_path_buf()
    }

    fn temp_data_dir(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "vernam_mainnet_node_test_{}_{}_{}",
            std::process::id(),
            tag,
            read_hw_counter()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    fn http_get(addr: SocketAddr, path: &str) -> (u16, String, String) {
        let req = format!("GET {path} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n");
        http_request(addr, &req)
    }

    fn http_request(addr: SocketAddr, req: &str) -> (u16, String, String) {
        let mut stream = TcpStream::connect(addr).expect("connect test server");
        stream
            .set_read_timeout(Some(Duration::from_secs(5)))
            .expect("set timeout");
        stream.write_all(req.as_bytes()).expect("write request");
        stream
            .shutdown(std::net::Shutdown::Write)
            .expect("finish request");
        let mut resp = String::new();
        stream.read_to_string(&mut resp).expect("read response");
        let (headers, body) = resp
            .split_once("\r\n\r\n")
            .expect("HTTP response header/body separator");
        let status_line = headers.lines().next().expect("status line");
        let code: u16 = status_line
            .split_whitespace()
            .nth(1)
            .expect("status code")
            .parse()
            .expect("numeric status code");
        (code, headers.to_string(), body.to_string())
    }

    #[test]
    fn test_fips_180_4_sha256_vectors() {
        assert_eq!(
            encode_hex(&sha256(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            encode_hex(&sha256(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            encode_hex(&sha256(
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
            )),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }

    #[test]
    fn test_genesis_verify_mainnet_testnet_and_tampered_rejection() {
        let root = workspace_root();
        let mainnet_path = root.join("genesis/mainnet.json");
        let testnet_path = root.join("genesis/testnet.json");

        let mainnet = verify_genesis_file(&mainnet_path).expect("mainnet genesis must verify");
        assert_eq!(mainnet.chain_id, 1);
        assert_eq!(mainnet.address_hrp, "vrnm");
        assert_eq!(mainnet.prime_p, PRIME_P);
        assert_eq!(mainnet.max_supply_vern, MAX_SUPPLY);
        assert_eq!(mainnet.tail_emission_vern, TAIL_EMISSION_FLOOR);
        assert_eq!(mainnet.fee_burn_bps, DEFAULT_FEE_BURN_BPS);
        assert_eq!(mainnet.min_validators, 4);
        assert_eq!(
            mainnet.sha256_hex,
            "41494ba2e9d0f04e77fd61d7267bd13eacfe32e6ad5cc095346f3f11dc37d4b7"
        );
        assert!(mainnet.pass_line().starts_with("PASS | chain_id=1 | sha256="));

        let testnet = verify_genesis_file(&testnet_path).expect("testnet genesis must verify");
        assert_eq!(testnet.chain_id, 2);
        assert_eq!(testnet.address_hrp, "tvrnm");
        assert_eq!(
            testnet.sha256_hex,
            "d1e67dcf88096624bab8f6027ff334f5acfa7413195a30f12228059c885344ee"
        );

        let mainnet_text = fs::read_to_string(&mainnet_path).expect("read mainnet json");

        // Tampered prime_p must be rejected.
        let bad_prime = mainnet_text.replace(
            "170141183460469231731687303715884105727",
            "170141183460469231731687303715884105725",
        );
        assert!(matches!(
            verify_genesis_bytes(bad_prime.as_bytes()),
            Err(NodeError::GenesisInvalid(_))
        ));

        // Tampered max_supply_vern must be rejected.
        let bad_supply = mainnet_text.replace("2100000000000000", "2100000000000001");
        assert!(matches!(
            verify_genesis_bytes(bad_supply.as_bytes()),
            Err(NodeError::GenesisInvalid(_))
        ));

        // Tampered fee_burn_bps must be rejected.
        let bad_burn = mainnet_text.replace("\"fee_burn_bps\": 2000", "\"fee_burn_bps\": 1000");
        assert!(matches!(
            verify_genesis_bytes(bad_burn.as_bytes()),
            Err(NodeError::GenesisInvalid(_))
        ));

        // Tampered min_validators (< 4) must be rejected.
        let bad_vals = mainnet_text.replace("\"min_validators\": 4", "\"min_validators\": 3");
        assert!(matches!(
            verify_genesis_bytes(bad_vals.as_bytes()),
            Err(NodeError::GenesisInvalid(_))
        ));

        // Oversized payload (> 1 MiB) must be rejected without parsing.
        let oversized = vec![b' '; MAX_GENESIS_BYTES + 1];
        assert!(matches!(
            verify_genesis_bytes(&oversized),
            Err(NodeError::GenesisTooLarge { .. })
        ));
    }

    #[test]
    fn test_genesis_json_limits_apply_to_empty_containers_and_escapes() {
        let nested = |n| format!("{}{}", "[".repeat(n), "]".repeat(n));
        assert!(
            JsonParser::new(&nested(MAX_JSON_DEPTH))
                .parse_root()
                .is_ok()
        );
        assert!(
            JsonParser::new(&nested(MAX_JSON_DEPTH + 1))
                .parse_root()
                .is_err()
        );
        assert!(JsonParser::new(r#""\u0041""#).parse_root().is_ok());
        assert!(JsonParser::new(r#""\u+041""#).parse_root().is_err());
    }

    #[test]
    fn test_network_name_matches_chain_when_present() {
        for name in ["mainnet", "testnet"] {
            let path = workspace_root().join(format!("genesis/{name}.json"));
            let json = fs::read_to_string(path).expect("read genesis");
            for replacement in ["false", "null", r#""typo""#] {
                let changed = json.replace(&format!("\"{name}\""), replacement);
                assert!(matches!(
                    verify_genesis_bytes(changed.as_bytes()),
                    Err(NodeError::GenesisInvalid(_))
                ));
            }
        }
    }

    #[test]
    fn test_failed_bind_does_not_initialize_a_store() {
        let occupied = TcpListener::bind("127.0.0.1:0").expect("reserve address");
        let dir = temp_data_dir("bind_failure");
        let cfg = ServeConfig {
            bind_addr: occupied.local_addr().expect("occupied address").to_string(),
            data_dir: dir.clone(),
            genesis_path: None,
        };
        assert!(matches!(
            MinimalNodeServer::bind_and_open(&cfg),
            Err(NodeError::Io(e)) if e.kind() == ErrorKind::AddrInUse
        ));
        let untouched = fs::read_dir(&dir).expect("list data dir").next().is_none();
        fs::remove_dir_all(dir).expect("remove data dir");
        assert!(untouched, "failed bind should not create kernel files");
    }

    #[test]
    fn test_health_checks_require_a_complete_http_request() {
        let dir = temp_data_dir("health_requests");
        let server = MinimalNodeServer::bind_and_open(&ServeConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            data_dir: dir.clone(),
            genesis_path: None,
        })
        .expect("open server");
        let addr = server.local_addr();
        let shutdown = server.shutdown_flag();
        let handle = thread::spawn(move || server.serve_until_shutdown().expect("serve"));
        let codes = [
            "GET /healthz HTTP/1.1\r\nHost: localhost\r\n",
            "GET /healthz invalid\r\n\r\n",
            "GET /ready HTTP/1.1 extra\r\n\r\n",
            "GET /healthz HTTP/1.0\r\n\r\n",
            "POST /healthz HTTP/1.1\r\n\r\n",
        ]
        .map(|req| http_request(addr, req).0);
        shutdown.store(true, Ordering::Release);
        handle.join().expect("shutdown");
        fs::remove_dir_all(dir).expect("remove data dir");
        assert_eq!(codes, [400, 400, 400, 200, 405]);
    }

    #[test]
    fn test_audit_surface_report_contents() {
        let report = audit_surface_report();
        assert!(report.contains("vernam-primitives, vernam-persist, vernam-mem, vernam-rdtsc"));
        assert!(report.contains("external_crates: 0"));
        assert!(report.contains("vernam_rs_rd_modules: 0"));
        assert!(report.contains("#![forbid(unsafe_code)]"));
        assert!(report.contains("111 Lean 4 theorems, 41 locked digests"));
    }

    #[test]
    fn test_live_tcp_server_endpoints_and_reboot_persistence() {
        let dir = temp_data_dir("live_tcp_reboot");
        let genesis_path = workspace_root().join("genesis/mainnet.json");

        // Boot 1: Fresh genesis -> /healthz 200, /ready 200, /status JSON, /metrics Prometheus.
        {
            let cfg = ServeConfig {
                bind_addr: "127.0.0.1:0".to_string(),
                data_dir: dir.clone(),
                genesis_path: Some(genesis_path.clone()),
            };
            let server = MinimalNodeServer::bind_and_open(&cfg).expect("boot 1 bind_and_open");
            let addr = server.local_addr();
            let shutdown = server.shutdown_flag();
            let handle = thread::spawn(move || {
                server.serve_until_shutdown().expect("boot 1 serve");
            });

            let (code, headers, body) = http_get(addr, "/healthz");
            assert_eq!(code, 200);
            assert!(headers.contains("X-Content-Type-Options: nosniff"));
            assert!(headers.contains("Cache-Control: no-store"));
            assert!(headers.contains("X-Frame-Options: DENY"));
            assert!(body.contains("\"status\":\"ok\""));

            let (code, _, body) = http_get(addr, "/ready");
            assert_eq!(code, 200);
            assert!(body.contains("\"ready\":true"));
            assert!(body.contains("\"frozen\":false"));
            assert!(body.contains("\"boot_sync_pending\":false"));

            let (code, _, body) = http_get(addr, "/status");
            assert_eq!(code, 200);
            assert!(body.contains("\"version\":\"6.2.0\""));
            assert!(body.contains("\"height\":0"));
            assert!(body.contains("\"epoch\":0"));
            assert!(body.contains("\"frozen\":false"));
            assert!(body.contains("\"boot_sync_pending\":false"));
            assert!(body.contains("\"total_minted_vern\":0"));
            assert!(body.contains("\"total_burned_vern\":0"));
            assert!(body.contains("\"circulating_supply_vern\":0"));
            assert!(body.contains("\"minimal_mainnet_mode\":true"));

            let (code, headers, body) = http_get(addr, "/metrics");
            assert_eq!(code, 200);
            assert!(headers.contains("text/plain; version=0.0.4"));
            assert!(body.contains("vernam_block_height 0"));
            assert!(body.contains("vernam_safety_frozen 0"));
            assert!(body.contains("vernam_boot_sync_pending 0"));
            assert!(body.contains("vernam_total_minted_vern 0"));
            assert!(body.contains("vernam_total_burned_vern 0"));
            assert!(body.contains("vernam_uptime_seconds "));

            // Oversized request (> 16 KiB) must be rejected with 413.
            let mut big_stream = TcpStream::connect(addr).expect("connect oversized");
            big_stream
                .set_read_timeout(Some(Duration::from_secs(5)))
                .expect("set timeout");
            let big_req = format!(
                "GET /status HTTP/1.1\r\nX-Pad: {}\r\n\r\n",
                "A".repeat(MAX_HTTP_REQUEST_BYTES + 128)
            );
            let _ = big_stream.write_all(big_req.as_bytes());
            let mut big_resp = String::new();
            let _ = big_stream.read_to_string(&mut big_resp);
            assert!(big_resp.starts_with("HTTP/1.1 413"));

            shutdown.store(true, Ordering::Release);
            handle.join().expect("boot 1 shutdown join");
        }

        // Verify durable artifacts exist on disk after clean shutdown.
        assert!(dir.join("MANIFEST.current").exists());
        assert!(dir.join("MANIFEST.anchor").exists());
        assert!(dir.join(MANIFEST_SEED_FILE).exists());

        // Boot 2 at genesis (height=0, seq=0): reopens cleanly from verified MANIFEST.current.
        {
            let cfg = ServeConfig {
                bind_addr: "127.0.0.1:0".to_string(),
                data_dir: dir.clone(),
                genesis_path: Some(genesis_path),
            };
            let server = MinimalNodeServer::bind_and_open(&cfg).expect("boot 2 reboot");
            let addr = server.local_addr();
            let shutdown = server.shutdown_flag();
            let handle = thread::spawn(move || {
                server.serve_until_shutdown().expect("boot 2 serve");
            });

            let (code, _, _) = http_get(addr, "/healthz");
            assert_eq!(code, 200);

            let (code, _, body) = http_get(addr, "/ready");
            assert_eq!(code, 200);
            assert!(body.contains("\"ready\":true"));

            let (code, _, body) = http_get(addr, "/status");
            assert_eq!(code, 200);
            assert!(body.contains("\"height\":0"));
            assert!(body.contains("\"minimal_mainnet_mode\":true"));

            shutdown.store(true, Ordering::Release);
            handle.join().expect("boot 2 shutdown join");
        }

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_reboot_persistence_after_committed_wave_enforces_boot_sync_503() {
        use vernam_persist::{AccountId, WaveProposal};
        use vernam_primitives::bft_sm::compute_bft_params;
        use vernam_primitives::domains::{DomainTag, ReplayContext};
        use vernam_primitives::proof_tokens::{
            PhaseHeaderFinality, PqSignerKey, QuorumVoteInput, VerifiedQuorumCert,
            compute_committee_root,
        };

        let dir = temp_data_dir("committed_wave_reboot");
        let seed = [0x42u8; 32];
        fs::write(dir.join(MANIFEST_SEED_FILE), seed).expect("write manifest seed");

        // Build a 4-validator sorted PQ committee and commit height=1 with epoch-0 mint.
        let mut signers = [
            PqSignerKey::from_seed([1u8; 32], 4).expect("signer 0"),
            PqSignerKey::from_seed([2u8; 32], 4).expect("signer 1"),
            PqSignerKey::from_seed([3u8; 32], 4).expect("signer 2"),
            PqSignerKey::from_seed([4u8; 32], 4).expect("signer 3"),
        ];
        for i in 1..4 {
            let mut j = i;
            while j > 0 && signers[j].public_key() < signers[j - 1].public_key() {
                signers.swap(j, j - 1);
                j -= 1;
            }
        }
        let pubkeys = [
            signers[0].public_key(),
            signers[1].public_key(),
            signers[2].public_key(),
            signers[3].public_key(),
        ];
        let comm_root = compute_committee_root(&pubkeys);

        {
            let mut dk = DurableKernel::open_or_genesis(
                &dir,
                1,
                comm_root,
                seed,
                [0u8; 32],
                &[([1u8; 32], 100_000)],
            )
            .expect("open genesis kernel");
            let mut proposal = WaveProposal {
                proposed_header_hash: [0u8; 32],
                claimed_header_bytes: None,
                new_height: 1,
                new_view: 0,
                slash_actions: &[],
                unbond_txs: &[],
                bond_txs: &[],
                mint_epoch: Some((0, AccountId(0))),
                express_txs: &[],
                create_and_fund_txs: &[],
                fee_recipient: AccountId(0),
                open_pools: &[],
                shield_deposits: &[],
                shield_withdrawals: &[],
                spdz_solvency_anomalies: &[],
                spdz_f1_rotations: &[],
                pop_submission: None,
                circuit_ops: None,
                commit_checkpoint_mst: true,
                epoch_barrier: None,
            };
            let digest = dk
                .preview_candidate_header(&proposal)
                .expect("preview wave 1")
                .compute_header_hash();
            proposal.proposed_header_hash = digest;

            let params = compute_bft_params(4).expect("bft params");
            let ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BftHeaderFinality);
            let votes = [
                QuorumVoteInput {
                    validator_id: 0,
                    signature: signers[0]
                        .sign_qc_vote(0, &ctx, 0, 1, 0, &digest, &comm_root)
                        .expect("vote 0"),
                },
                QuorumVoteInput {
                    validator_id: 1,
                    signature: signers[1]
                        .sign_qc_vote(0, &ctx, 1, 1, 0, &digest, &comm_root)
                        .expect("vote 1"),
                },
                QuorumVoteInput {
                    validator_id: 2,
                    signature: signers[2]
                        .sign_qc_vote(0, &ctx, 2, 1, 0, &digest, &comm_root)
                        .expect("vote 2"),
                },
            ];
            let qc = VerifiedQuorumCert::<PhaseHeaderFinality>::verify_and_mint(
                ctx, 1, 0, digest, comm_root, params, &pubkeys, &votes,
            )
            .expect("mint finality qc");
            let hdr = dk.commit_wave(&proposal, &qc).expect("commit wave 1");
            assert_eq!(hdr.height(), 1);
        }

        // Reboot into MinimalNodeServer: MUST persist height=1 + minted supply AND return 503 on
        // /ready until Boot Catch-Up Barrier completes!
        {
            let cfg = ServeConfig {
                bind_addr: "127.0.0.1:0".to_string(),
                data_dir: dir.clone(),
                genesis_path: Some(workspace_root().join("genesis/mainnet.json")),
            };
            let server = MinimalNodeServer::bind_and_open(&cfg).expect("reboot persisted wave 1");
            let addr = server.local_addr();
            let shutdown = server.shutdown_flag();
            let handle = thread::spawn(move || {
                server.serve_until_shutdown().expect("serve rebooted node");
            });

            let (code, _, _) = http_get(addr, "/healthz");
            assert_eq!(code, 200);

            let (code, _, body) = http_get(addr, "/ready");
            assert_eq!(code, 503);
            assert!(body.contains("\"ready\":false"));
            assert!(body.contains("\"boot_sync_pending\":true"));

            let (code, _, body) = http_get(addr, "/status");
            assert_eq!(code, 200);
            assert!(body.contains("\"height\":1"));
            assert!(body.contains("\"boot_sync_pending\":true"));
            assert!(body.contains("\"total_minted_vern\":5000100000"));
            assert!(body.contains("\"circulating_supply_vern\":5000100000"));
            assert!(body.contains("\"minimal_mainnet_mode\":true"));

            let (code, _, body) = http_get(addr, "/metrics");
            assert_eq!(code, 200);
            assert!(body.contains("vernam_block_height 1"));
            assert!(body.contains("vernam_boot_sync_pending 1"));
            assert!(body.contains("vernam_total_minted_vern 5000100000"));

            shutdown.store(true, Ordering::Release);
            handle.join().expect("shutdown rebooted node");
        }

        // Fail-closed check: corrupting MANIFEST.current MUST prevent server startup!
        let mut corrupt = fs::read(dir.join("MANIFEST.current")).expect("read manifest");
        corrupt[0] ^= 0xFF;
        fs::write(dir.join("MANIFEST.current"), &corrupt).expect("write corrupt manifest");
        let cfg = ServeConfig {
            bind_addr: "127.0.0.1:0".to_string(),
            data_dir: dir.clone(),
            genesis_path: None,
        };
        assert!(MinimalNodeServer::bind_and_open(&cfg).is_err());

        let _ = fs::remove_dir_all(&dir);
    }
}
