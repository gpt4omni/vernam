//! Crash-safe Vernam (VRNM) Basic CLI Wallet and Zero-Dependency HTTP/1.1 RPC Client.
//!
//! Zero external crates, zero computational cryptography (no SHA, RSA, ECDSA, or AES).
//! All security rests purely on information-theoretic primitives:
//! - Crash-safe WAL-backed One-Time Pad books (`WalPadBook`, `fsync` + disk zero-overwrite BEFORE emit)
//! - Fixed 256-byte OTP + Carter-Wegman universal MAC frames over `F_(2^127 - 1)`
//! - 16-bit Shamir-shared confidential range proofs + blinded one-hot selectors (`ConfidentialTransferRequest`)
//! - BB84 + Weak/Vacuum Decoy-State QKD pad replenishment (`Bb84Channel`)

use std::collections::{BTreeSet, HashSet, VecDeque};
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::net::{TcpStream, ToSocketAddrs};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt};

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

/// Maximum validators permitted in a single `VernamWallet` metadata file (M-11).
pub const MAX_WALLET_VALIDATORS: usize = 1024;

/// Maximum serialized `wallet.meta` file size (64 KiB) (M-11).
const MAX_WALLET_META_BYTES: usize = 64 * 1024;

/// Maximum peers extracted from `GET /p2p/peers` for failover (L-11).
const MAX_DISCOVERED_FAILOVER_PEERS: usize = 16;

use crate::address::{Network, VernamAddress};
use crate::field::{
    PRIME_P, add_mod, fill_os_random, mul_mod, random_field_elem, reduce, zeroize_slice,
    zeroize_u128,
};
use crate::keccak::{Sha3_256, ct_eq_32, shake256};
use crate::otp::{
    FRAME_BYTES, MAC_TAG_BYTES, OtpError, PadPage, WalPadBook, open_frame_consuming,
    seal_frame_consuming,
};
use crate::ots_sig::{OtsPublicKey, OtsSignature, SignedTx};
use crate::ots_wal::{
    DEFAULT_KDF_ROUNDS, MAX_KDF_ROUNDS, MIN_KDF_ROUNDS, derive_keystore_keys,
};
use crate::privacy_mpc::{
    ConfidentialTransferRequest, DEFAULT_BUCKET_SIZE, DEFAULT_RANGE_BITS, DEFAULT_THRESHOLD,
    MpcError,
};
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
use crate::qkd::Bb84Channel;
use crate::qkd::{QkdError, QkdKeyProvider};
use crate::uss_it::UssVerifierShare;

/// Default Vernam node RPC endpoint.
pub const DEFAULT_NODE_URL: &str = "http://127.0.0.1:8080";

/// Default TCP connect/read/write timeout for `WalletRpcClient`.
pub const DEFAULT_RPC_TIMEOUT: Duration = Duration::from_secs(5);

/// Maximum HTTP response size accepted by `WalletRpcClient` (4 MiB).
pub const MAX_RPC_RESPONSE_BYTES: usize = 4 * 1024 * 1024;

/// Maximum HTTP response header block size accepted by `WalletRpcClient` (16 KiB).
const MAX_RPC_HEADER_BYTES: usize = 16 * 1024;

/// Maximum HTTP response headers accepted by `WalletRpcClient`.
const MAX_RPC_HEADERS: usize = 64;

/// Maximum JSON nesting depth accepted by wallet JSON helpers.
const MAX_JSON_DEPTH: usize = 32;

/// Maximum permitted wallet name length in ASCII characters.
pub const MAX_WALLET_NAME_LEN: usize = 64;

/// Strictly validate a wallet name: 1..=64 ASCII characters matching `[A-Za-z0-9_-]`.
/// Rejects path separators (`/`, `\`), `.`, `..`, whitespace, control characters, and absolute paths.
pub fn validate_wallet_name(name: &str) -> Result<&str, WalletError> {
    if name.is_empty() || name.len() > MAX_WALLET_NAME_LEN {
        return Err(WalletError::InvalidConfig(format!(
            "wallet name must be 1..={MAX_WALLET_NAME_LEN} ASCII characters"
        )));
    }
    if !name
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
    {
        return Err(WalletError::InvalidConfig(format!(
            "invalid wallet name '{name}': only ASCII [A-Za-z0-9_-] allowed (no path separators or dots)"
        )));
    }
    Ok(name)
}

/// Compact binary express transfer payload length in bytes (v1 legacy):
/// `sender_id (4) + recipient_id (4) + amount (8) + page_id (8) + nonce (8) = 32`.
pub const EXPRESS_PAYLOAD_BYTES: usize = 32;

/// Hardened v2 express transfer payload length in bytes (H-05):
/// `chain_id (8) + sender_id (4) + recipient_id (4) + amount (8) + fee (8) + page_id (8) + nonce (8) + expiry_height (8) = 56`.
pub const EXPRESS_PAYLOAD_V2_BYTES: usize = 56;

const METADATA_FILENAME: &str = "wallet.meta";
const AUTH_KEYS_FILENAME: &str = "auth_keys.bin";
const AUTH_KEYS_MAGIC_V2: &[u8; 8] = b"VRNMAUK2";
const AUTH_KEYS_VERSION_V2: u32 = 2;
const AUTH_KEYS_FLAG_ENCRYPTED: u32 = 0x0000_0001;
const AUTH_KEY_RECORD_BYTES: usize = 40; // pad_id (8) + r (16) + s (16)

/// Domain separator for Express Lane sender Carter-Wegman authentication tags.
pub const AUTH_DOMAIN_EXPRESS: u64 = 1;

/// Domain separator for Shielded Lane sender Carter-Wegman authentication tags.
pub const AUTH_DOMAIN_SHIELDED: u64 = 2;

/// Domain separator for Private Balance query Carter-Wegman authentication tags.
pub const AUTH_DOMAIN_BALANCE: u64 = 3;

/// Domain separator for legacy authenticated key refill (`POST /account/register`, matching
/// `testnet_server::AUTH_DOMAIN_REGISTER = 4`).
pub const AUTH_DOMAIN_REGISTER: u64 = 4;

/// Domain separator for P2P transaction sender Carter-Wegman authentication tags (`5` - strictly
/// disjoint from `AUTH_DOMAIN_REGISTER = 4` to prevent cross-domain tag collisions!).
pub const AUTH_DOMAIN_P2P_TX: u64 = 5;

/// Fallible Carter-Wegman wallet authentication tag over `F_(2^127 - 1)` rejecting degenerate
/// `reduce(r) == 0` or non-canonical `(r, s) >= PRIME_P` without panicking (`LOW-05`).
#[allow(clippy::too_many_arguments)]
pub fn compute_wallet_auth_tag_checked(
    domain: u64,
    account_id: u32,
    arg1: u64,
    arg2: u64,
    arg3: u64,
    pad_id: u64,
    r: u128,
    s: u128,
) -> Result<[u8; 16], WalletError> {
    // L-11: Check canonical range BEFORE reducing so non-canonical r >= PRIME_P fails closed!
    if r == 0 || r >= PRIME_P || s >= PRIME_P {
        return Err(WalletError::InvalidConfig(
            "invalid Carter-Wegman auth key (r must be in (0, PRIME_P), s in [0, PRIME_P))".into(),
        ));
    }
    let mut acc = mul_mod(reduce(domain as u128), r);
    acc = mul_mod(add_mod(acc, reduce(account_id as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(arg1 as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(arg2 as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(arg3 as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(pad_id as u128)), r);
    Ok(add_mod(acc, s).to_le_bytes())
}

/// Compute the canonical 127-bit Carter-Wegman wallet authentication tag over `F_(2^127 - 1)`
/// matching `testnet_server` (`AUTH_DOMAIN_EXPRESS = 1`, `AUTH_DOMAIN_SHIELDED = 2`,
/// `AUTH_DOMAIN_BALANCE = 3`, `AUTH_DOMAIN_REGISTER = 4`) and disjoint `AUTH_DOMAIN_P2P_TX = 5`.
///
/// Panic-free (`LOW-05`): returns `[0u8; 16]` on degenerate `reduce(r) == 0`; prefer
/// [`compute_wallet_auth_tag_bound`] or [`compute_wallet_auth_tag_checked`] for fallible callers.
#[allow(clippy::too_many_arguments)]
pub fn compute_wallet_auth_tag(
    domain: u64,
    account_id: u32,
    arg1: u64,
    arg2: u64,
    arg3: u64,
    pad_id: u64,
    r: u128,
    s: u128,
) -> [u8; 16] {
    compute_wallet_auth_tag_checked(domain, account_id, arg1, arg2, arg3, pad_id, r, s)
        .unwrap_or([0u8; 16])
}

/// H-05: Full context-bound Carter-Wegman wallet authentication tag over `F_(2^127 - 1)` binding
/// `(domain, chain_id, account_id, arg1, arg2, arg3, fee, nonce, expiry_height, commitment_hash,
/// pad_id)`. Fails closed on degenerate `r == 0` or non-canonical `(r, s) >= PRIME_P`.
#[allow(clippy::too_many_arguments)]
pub fn compute_wallet_auth_tag_bound(
    domain: u64,
    chain_id: u64,
    account_id: u32,
    arg1: u64,
    arg2: u64,
    arg3: u64,
    fee: u64,
    nonce: u64,
    expiry_height: u64,
    commitment_hash: &[u8; 32],
    pad_id: u64,
    r: u128,
    s: u128,
) -> Result<[u8; 16], WalletError> {
    if r == 0 || r >= PRIME_P || s >= PRIME_P {
        return Err(WalletError::InvalidConfig(
            "invalid Carter-Wegman auth key (r must be in (0, PRIME_P), s in [0, PRIME_P))".into(),
        ));
    }
    // M-03: Split commitment_hash into four injective 64-bit limbs (< PRIME_P) so zero bits
    // are ever discarded by `& PRIME_P` masking.
    let commit_0 = u64::from_le_bytes(commitment_hash[0..8].try_into().unwrap()) as u128;
    let commit_1 = u64::from_le_bytes(commitment_hash[8..16].try_into().unwrap()) as u128;
    let commit_2 = u64::from_le_bytes(commitment_hash[16..24].try_into().unwrap()) as u128;
    let commit_3 = u64::from_le_bytes(commitment_hash[24..32].try_into().unwrap()) as u128;
    let mut acc = mul_mod(reduce(domain as u128), r);
    for elem in [
        reduce(chain_id as u128),
        reduce(account_id as u128),
        reduce(arg1 as u128),
        reduce(arg2 as u128),
        reduce(arg3 as u128),
        reduce(fee as u128),
        reduce(nonce as u128),
        reduce(expiry_height as u128),
        commit_0,
        commit_1,
        commit_2,
        commit_3,
        reduce(pad_id as u128),
    ] {
        acc = mul_mod(add_mod(acc, elem), r);
    }
    Ok(add_mod(acc, s).to_le_bytes())
}

// ============================================================================
// Errors
// ============================================================================

/// Errors returned by wallet persistence, OTP signing, shielded MPC, QKD, and RPC operations.
#[derive(Debug)]
pub enum WalletError {
    /// Filesystem or socket I/O error.
    Io(io::Error),
    /// Underlying OTP, MAC, or crash-safe WAL pad book error.
    Otp(OtpError),
    /// Underlying IT-MPC confidential transfer error.
    Mpc(MpcError),
    /// Underlying BB84 QKD channel error.
    Qkd(QkdError),
    /// Invalid wallet configuration, argument, or URL.
    InvalidConfig(String),
    /// Wallet metadata file is missing required fields or malformed.
    CorruptMetadata(String),
    /// Local balance is insufficient for the requested transfer.
    InsufficientBalance {
        lane: &'static str,
        required: u64,
        available: u64,
    },
    /// At least one validator's one-time pad book has no unused pages left.
    PadExhausted { validator_id: usize },
    /// Local one-time Carter-Wegman authentication key pool is exhausted.
    AuthKeysExhausted,
    /// Malformed hexadecimal input.
    InvalidHex(String),
    /// Malformed binary express payload.
    InvalidPayload(String),
    /// HTTP/1.1 transport or protocol error.
    RpcError(String),
    /// Remote node returned a non-2xx HTTP status code.
    HttpStatus { status: u16, body: String },
}

impl fmt::Display for WalletError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            WalletError::Io(err) => write!(f, "wallet I/O error: {err}"),
            WalletError::Otp(err) => write!(f, "wallet OTP error: {err}"),
            WalletError::Mpc(err) => write!(f, "wallet shielded MPC error: {err}"),
            WalletError::Qkd(err) => write!(f, "wallet QKD error: {err}"),
            WalletError::InvalidConfig(msg) => write!(f, "invalid wallet configuration: {msg}"),
            WalletError::CorruptMetadata(msg) => write!(f, "corrupt wallet metadata: {msg}"),
            WalletError::InsufficientBalance {
                lane,
                required,
                available,
            } => write!(
                f,
                "insufficient {lane} balance: need {required}, available {available}"
            ),
            WalletError::PadExhausted { validator_id } => write!(
                f,
                "validator {validator_id} pad book exhausted; replenish pads via QKD"
            ),
            WalletError::AuthKeysExhausted => write!(
                f,
                "wallet one-time auth key pool exhausted; register fresh auth keys via /account/register"
            ),
            WalletError::InvalidHex(msg) => write!(f, "invalid hex string: {msg}"),
            WalletError::InvalidPayload(msg) => write!(f, "invalid express payload: {msg}"),
            WalletError::RpcError(msg) => write!(f, "wallet RPC error: {msg}"),
            WalletError::HttpStatus { status, body } => {
                write!(f, "node returned HTTP {status}: {body}")
            }
        }
    }
}

impl std::error::Error for WalletError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            WalletError::Io(err) => Some(err),
            WalletError::Otp(err) => Some(err),
            WalletError::Mpc(err) => Some(err),
            WalletError::Qkd(err) => Some(err),
            _ => None,
        }
    }
}

impl From<io::Error> for WalletError {
    fn from(err: io::Error) -> Self {
        WalletError::Io(err)
    }
}

impl From<OtpError> for WalletError {
    fn from(err: OtpError) -> Self {
        WalletError::Otp(err)
    }
}

impl From<MpcError> for WalletError {
    fn from(err: MpcError) -> Self {
        WalletError::Mpc(err)
    }
}

impl From<QkdError> for WalletError {
    fn from(err: QkdError) -> Self {
        WalletError::Qkd(err)
    }
}

// ============================================================================
// Hex & Payload Encoding Helpers
// ============================================================================

/// Encode raw bytes as lowercase hexadecimal.
pub fn bytes_to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0F) as usize] as char);
    }
    out
}

/// Decode a hexadecimal string (uppercase or lowercase) into raw bytes.
pub fn hex_to_bytes(hex: &str) -> Result<Vec<u8>, WalletError> {
    let raw = hex.as_bytes();
    if !raw.len().is_multiple_of(2) {
        return Err(WalletError::InvalidHex(format!(
            "odd hex length: {}",
            raw.len()
        )));
    }

    let mut out = Vec::with_capacity(raw.len() / 2);
    for pair in raw.chunks_exact(2) {
        let hi = decode_nibble(pair[0])?;
        let lo = decode_nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

#[inline]
fn decode_nibble(byte: u8) -> Result<u8, WalletError> {
    match byte {
        b'0'..=b'9' => Ok(byte - b'0'),
        b'a'..=b'f' => Ok(byte - b'a' + 10),
        b'A'..=b'F' => Ok(byte - b'A' + 10),
        other => Err(WalletError::InvalidHex(format!(
            "unexpected byte 0x{other:02x}"
        ))),
    }
}

/// Hardened 56-byte express transfer payload binding `(chain_id, sender_id, recipient_id, amount,
/// fee, page_id, nonce, expiry_height)` inside every validator OTP frame (H-05).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExpressPayloadV2 {
    pub chain_id: u64,
    pub sender_id: u32,
    pub recipient_id: u32,
    pub amount: u64,
    pub fee: u64,
    pub page_id: u64,
    pub nonce: u64,
    pub expiry_height: u64,
}

impl ExpressPayloadV2 {
    pub fn to_bytes(&self) -> [u8; EXPRESS_PAYLOAD_V2_BYTES] {
        let mut out = [0u8; EXPRESS_PAYLOAD_V2_BYTES];
        out[0..8].copy_from_slice(&self.chain_id.to_be_bytes());
        out[8..12].copy_from_slice(&self.sender_id.to_be_bytes());
        out[12..16].copy_from_slice(&self.recipient_id.to_be_bytes());
        out[16..24].copy_from_slice(&self.amount.to_be_bytes());
        out[24..32].copy_from_slice(&self.fee.to_be_bytes());
        out[32..40].copy_from_slice(&self.page_id.to_be_bytes());
        out[40..48].copy_from_slice(&self.nonce.to_be_bytes());
        out[48..56].copy_from_slice(&self.expiry_height.to_be_bytes());
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WalletError> {
        if bytes.len() != EXPRESS_PAYLOAD_V2_BYTES {
            return Err(WalletError::InvalidPayload(format!(
                "expected {EXPRESS_PAYLOAD_V2_BYTES} bytes for ExpressPayloadV2, got {}",
                bytes.len()
            )));
        }
        Ok(Self {
            chain_id: u64::from_be_bytes(bytes[0..8].try_into().unwrap()),
            sender_id: u32::from_be_bytes(bytes[8..12].try_into().unwrap()),
            recipient_id: u32::from_be_bytes(bytes[12..16].try_into().unwrap()),
            amount: u64::from_be_bytes(bytes[16..24].try_into().unwrap()),
            fee: u64::from_be_bytes(bytes[24..32].try_into().unwrap()),
            page_id: u64::from_be_bytes(bytes[32..40].try_into().unwrap()),
            nonce: u64::from_be_bytes(bytes[40..48].try_into().unwrap()),
            expiry_height: u64::from_be_bytes(bytes[48..56].try_into().unwrap()),
        })
    }
}

/// Compact 32-byte express transfer payload sealed inside every validator OTP frame.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExpressPayload {
    pub sender_id: u32,
    pub recipient_id: u32,
    pub amount: u64,
    pub page_id: u64,
    pub nonce: u64,
}

impl ExpressPayload {
    /// Encode into the canonical 32-byte big-endian binary payload.
    pub fn to_bytes(&self) -> [u8; EXPRESS_PAYLOAD_BYTES] {
        encode_express_payload(
            self.sender_id,
            self.recipient_id,
            self.amount,
            self.page_id,
            self.nonce,
        )
    }

    /// Decode from the canonical 32-byte big-endian binary payload.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WalletError> {
        decode_express_payload(bytes)
    }
}

/// Encode `(sender_id, recipient_id, amount, page_id, nonce)` into 32 big-endian bytes.
pub fn encode_express_payload(
    sender_id: u32,
    recipient_id: u32,
    amount: u64,
    page_id: u64,
    nonce: u64,
) -> [u8; EXPRESS_PAYLOAD_BYTES] {
    let mut out = [0u8; EXPRESS_PAYLOAD_BYTES];
    out[0..4].copy_from_slice(&sender_id.to_be_bytes());
    out[4..8].copy_from_slice(&recipient_id.to_be_bytes());
    out[8..16].copy_from_slice(&amount.to_be_bytes());
    out[16..24].copy_from_slice(&page_id.to_be_bytes());
    out[24..32].copy_from_slice(&nonce.to_be_bytes());
    out
}

/// Decode a canonical 32-byte big-endian express transfer payload.
pub fn decode_express_payload(bytes: &[u8]) -> Result<ExpressPayload, WalletError> {
    if bytes.len() != EXPRESS_PAYLOAD_BYTES {
        return Err(WalletError::InvalidPayload(format!(
            "expected {EXPRESS_PAYLOAD_BYTES} bytes, got {}",
            bytes.len()
        )));
    }
    Ok(ExpressPayload {
        sender_id: u32::from_be_bytes(bytes[0..4].try_into().unwrap()),
        recipient_id: u32::from_be_bytes(bytes[4..8].try_into().unwrap()),
        amount: u64::from_be_bytes(bytes[8..16].try_into().unwrap()),
        page_id: u64::from_be_bytes(bytes[16..24].try_into().unwrap()),
        nonce: u64::from_be_bytes(bytes[24..32].try_into().unwrap()),
    })
}

/// One validator's fixed 256-byte OTP ciphertext frame and 128-bit Carter-Wegman MAC tag.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatorSealedFrame {
    pub validator_id: usize,
    pub page_id: u64,
    pub frame: [u8; FRAME_BYTES],
    pub tag: [u8; MAC_TAG_BYTES],
}

impl ValidatorSealedFrame {
    /// Hex-encoded 256-byte OTP ciphertext frame.
    pub fn frame_hex(&self) -> String {
        bytes_to_hex(&self.frame)
    }

    /// Hex-encoded 16-byte Carter-Wegman MAC tag.
    pub fn tag_hex(&self) -> String {
        bytes_to_hex(&self.tag)
    }

    /// Verify the Carter-Wegman MAC and decrypt either a 32-byte legacy `ExpressPayload` or a
    /// 56-byte hardened `ExpressPayloadV2`, consuming and volatile-zeroizing the single-use `page`
    /// (`H-14`, `L-23`).
    pub fn open_with_page(&self, page: PadPage) -> Result<ExpressPayload, WalletError> {
        let mut plaintext = open_frame_consuming(page, &self.frame, &self.tag)?;
        let res = if plaintext.len() == EXPRESS_PAYLOAD_V2_BYTES {
            ExpressPayloadV2::from_bytes(&plaintext).map(|p2| ExpressPayload {
                sender_id: p2.sender_id,
                recipient_id: p2.recipient_id,
                amount: p2.amount,
                page_id: p2.page_id,
                nonce: p2.nonce,
            })
        } else {
            decode_express_payload(&plaintext)
        };
        zeroize_slice(&mut plaintext);
        res
    }

    /// Verify the Carter-Wegman MAC and decrypt a full 56-byte context-bound [`ExpressPayloadV2`]
    /// (`chain_id`, `fee`, `expiry_height`, `nonce`, `page_id`, `H-14`), consuming and
    /// volatile-zeroizing the single-use `page` (`L-23`).
    pub fn open_v2_with_page(&self, page: PadPage) -> Result<ExpressPayloadV2, WalletError> {
        let mut plaintext = open_frame_consuming(page, &self.frame, &self.tag)?;
        let res = ExpressPayloadV2::from_bytes(&plaintext);
        zeroize_slice(&mut plaintext);
        res
    }
}

/// Complete express transfer bundle containing one WAL-burned OTP+MAC frame per validator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedExpressBundle {
    pub chain_id: u64,
    pub sender_id: u32,
    pub recipient_id: u32,
    pub amount: u64,
    pub fee: u64,
    pub page_id: u64,
    pub nonce: u64,
    pub expiry_height: u64,
    pub validator_frames: Vec<ValidatorSealedFrame>,
}

impl SignedExpressBundle {
    /// Return validator 0's sealed frame (primary frame for single-node RPC submission).
    pub fn primary_frame(&self) -> Option<&ValidatorSealedFrame> {
        self.validator_frames.first()
    }

    /// Hex-encoded primary 256-byte OTP frame.
    pub fn primary_frame_hex(&self) -> Option<String> {
        self.primary_frame().map(ValidatorSealedFrame::frame_hex)
    }

    /// Hex-encoded primary 16-byte Carter-Wegman MAC tag.
    pub fn primary_tag_hex(&self) -> Option<String> {
        self.primary_frame().map(ValidatorSealedFrame::tag_hex)
    }
}

// ============================================================================
// WalletConfig & WalletMetadata
// ============================================================================

/// Protocol and client defaults for `VernamWallet`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WalletConfig {
    /// Default node RPC base URL (`http://127.0.0.1:8080`).
    pub default_node_url: String,
    /// Sharded anonymity bucket size `K` for shielded transfers (default: 16).
    pub bucket_size: usize,
    /// Bit width `W` for confidential range proofs (default: 16).
    pub range_bits: usize,
    /// Shamir reconstruction threshold `t` (default: 3).
    pub shamir_threshold: usize,
    /// Network timeout for `WalletRpcClient` (default: 5 seconds).
    pub rpc_timeout: Duration,
}

impl Default for WalletConfig {
    fn default() -> Self {
        Self {
            default_node_url: DEFAULT_NODE_URL.to_string(),
            bucket_size: DEFAULT_BUCKET_SIZE,
            range_bits: DEFAULT_RANGE_BITS,
            shamir_threshold: DEFAULT_THRESHOLD,
            rpc_timeout: DEFAULT_RPC_TIMEOUT,
        }
    }
}

/// Persistent wallet state stored in `<wallet_dir>/wallet.meta` (`key=value`, `0600` on Unix).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WalletMetadata {
    pub name: String,
    pub account_id: u32,
    pub bucket_id: usize,
    pub slot_in_bucket: usize,
    pub num_validators: usize,
    pub next_nonce: u64,
    pub local_express_balance: u64,
    pub local_shielded_balance: u64,
    pub burned_pages: u64,
    pub node_url: String,
    /// HIGH-05: Persistent 32-byte Balloon-KDF salt for deriving per-validator `WalPadBook` KEKs
    /// when the wallet is passphrase-protected (`None` for devnet-only unencrypted wallets).
    pub pad_kek_salt: Option<[u8; 32]>,
    /// HIGH-05: Balloon-KDF rounds used for deriving `WalPadBook` KEKs (`MIN_KDF_ROUNDS..=MAX_KDF_ROUNDS`).
    pub pad_kdf_rounds: Option<u32>,
}

impl WalletMetadata {
    /// Serialize metadata to a deterministic `key=value` text representation.
    pub fn to_kv_string(&self) -> String {
        let mut s = format!(
            "name={}\naccount_id={}\nbucket_id={}\nslot_in_bucket={}\nnum_validators={}\nnext_nonce={}\nlocal_express_balance={}\nlocal_shielded_balance={}\nburned_pages={}\nnode_url={}\n",
            self.name,
            self.account_id,
            self.bucket_id,
            self.slot_in_bucket,
            self.num_validators,
            self.next_nonce,
            self.local_express_balance,
            self.local_shielded_balance,
            self.burned_pages,
            self.node_url,
        );
        if let Some(salt) = self.pad_kek_salt {
            s.push_str("pad_kek_salt=");
            s.push_str(&bytes_to_hex(&salt));
            s.push('\n');
        }
        if let Some(rounds) = self.pad_kdf_rounds {
            s.push_str(&format!("pad_kdf_rounds={rounds}\n"));
        }
        s
    }

    /// Compute the SHA3-256 authentication tag over canonical `wallet.meta` fields (M-11).
    pub fn compute_meta_mac(&self, mac_key: Option<&[u8; 32]>) -> [u8; 32] {
        let canonical = self.to_kv_string();
        let mut h = Sha3_256::new();
        if let Some(k) = mac_key {
            h.update(b"VRNM_WALLET_META_TAG_KEK_V1");
            h.update(k);
        } else {
            h.update(b"VRNM_WALLET_META_TAG_DEVNET_V1");
        }
        h.update(canonical.as_bytes());
        h.finalize()
    }

    /// Parse metadata and any trailing `meta_mac` tag from `key=value` text (M-11).
    pub fn from_kv_str_with_mac(text: &str) -> Result<(Self, Option<[u8; 32]>), WalletError> {
        let mut name: Option<String> = None;
        let mut account_id: Option<u32> = None;
        let mut bucket_id: Option<usize> = None;
        let mut slot_in_bucket: Option<usize> = None;
        let mut num_validators: Option<usize> = None;
        let mut next_nonce: Option<u64> = None;
        let mut local_express_balance: Option<u64> = None;
        let mut local_shielded_balance: Option<u64> = None;
        let mut burned_pages: Option<u64> = None;
        let mut node_url: Option<String> = None;
        let mut pad_kek_salt: Option<[u8; 32]> = None;
        let mut pad_kdf_rounds: Option<u32> = None;
        let mut meta_mac: Option<[u8; 32]> = None;

        for (line_no, raw_line) in text.lines().enumerate() {
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let Some((key, val)) = line.split_once('=') else {
                return Err(WalletError::CorruptMetadata(format!(
                    "malformed line {}: expected key=value",
                    line_no + 1
                )));
            };
            let key = key.trim();
            let val = val.trim();

            match key {
                "name" => name = Some(val.to_string()),
                "account_id" => account_id = Some(parse_field(key, val)?),
                "bucket_id" => bucket_id = Some(parse_field(key, val)?),
                "slot_in_bucket" => slot_in_bucket = Some(parse_field(key, val)?),
                "num_validators" => num_validators = Some(parse_field(key, val)?),
                "next_nonce" => next_nonce = Some(parse_field(key, val)?),
                "local_express_balance" => local_express_balance = Some(parse_field(key, val)?),
                "local_shielded_balance" => local_shielded_balance = Some(parse_field(key, val)?),
                "burned_pages" => burned_pages = Some(parse_field(key, val)?),
                "node_url" => node_url = Some(val.to_string()),
                "pad_kek_salt" => {
                    let bytes = hex_to_bytes(val).map_err(|_| {
                        WalletError::CorruptMetadata("invalid hex for pad_kek_salt".into())
                    })?;
                    let arr: [u8; 32] = bytes.try_into().map_err(|_| {
                        WalletError::CorruptMetadata("pad_kek_salt must be exactly 32 bytes".into())
                    })?;
                    pad_kek_salt = Some(arr);
                }
                "pad_kdf_rounds" => pad_kdf_rounds = Some(parse_field(key, val)?),
                "meta_mac" => {
                    let bytes = hex_to_bytes(val).map_err(|_| {
                        WalletError::CorruptMetadata("invalid hex for meta_mac".into())
                    })?;
                    let arr: [u8; 32] = bytes.try_into().map_err(|_| {
                        WalletError::CorruptMetadata("meta_mac must be exactly 32 bytes".into())
                    })?;
                    meta_mac = Some(arr);
                }
                _ => {
                    // Ignore unknown future keys for forward compatibility.
                }
            }
        }

        let name = name.ok_or_else(|| WalletError::CorruptMetadata("missing key: name".into()))?;
        validate_wallet_name(&name)
            .map_err(|e| WalletError::CorruptMetadata(format!("invalid wallet name: {e}")))?;
        let num_validators = num_validators
            .ok_or_else(|| WalletError::CorruptMetadata("missing key: num_validators".into()))?;
        if num_validators == 0 || num_validators > MAX_WALLET_VALIDATORS {
            return Err(WalletError::CorruptMetadata(format!(
                "num_validators {num_validators} outside 1..={MAX_WALLET_VALIDATORS}"
            )));
        }
        if let Some(rounds) = pad_kdf_rounds
            && !(MIN_KDF_ROUNDS..=MAX_KDF_ROUNDS).contains(&rounds)
        {
            return Err(WalletError::CorruptMetadata(format!(
                "pad_kdf_rounds {rounds} outside {MIN_KDF_ROUNDS}..={MAX_KDF_ROUNDS}"
            )));
        }

        let node_url = node_url
            .filter(|u| !u.is_empty())
            .unwrap_or_else(|| DEFAULT_NODE_URL.to_string());

        Ok((
            Self {
                name,
                account_id: account_id.ok_or_else(|| {
                    WalletError::CorruptMetadata("missing key: account_id".into())
                })?,
                bucket_id: bucket_id.ok_or_else(|| {
                    WalletError::CorruptMetadata("missing key: bucket_id".into())
                })?,
                slot_in_bucket: slot_in_bucket.ok_or_else(|| {
                    WalletError::CorruptMetadata("missing key: slot_in_bucket".into())
                })?,
                num_validators,
                next_nonce: next_nonce.ok_or_else(|| {
                    WalletError::CorruptMetadata("missing key: next_nonce".into())
                })?,
                local_express_balance: local_express_balance.ok_or_else(|| {
                    WalletError::CorruptMetadata("missing key: local_express_balance".into())
                })?,
                local_shielded_balance: local_shielded_balance.ok_or_else(|| {
                    WalletError::CorruptMetadata("missing key: local_shielded_balance".into())
                })?,
                burned_pages: burned_pages.ok_or_else(|| {
                    WalletError::CorruptMetadata("missing key: burned_pages".into())
                })?,
                node_url,
                pad_kek_salt,
                pad_kdf_rounds,
            },
            meta_mac,
        ))
    }

    /// Parse metadata from the `key=value` text representation.
    pub fn from_kv_str(text: &str) -> Result<Self, WalletError> {
        let (meta, _) = Self::from_kv_str_with_mac(text)?;
        Ok(meta)
    }

    /// Atomically write authenticated metadata with `0600` permissions (Unix) via unique
    /// `create_new` + `O_NOFOLLOW` temp file + `fsync` + `rename` + parent dir `fsync` (M-10, M-11).
    pub fn save_atomic_authenticated(
        &self,
        path: &Path,
        mac_key: Option<&[u8; 32]>,
    ) -> Result<(), WalletError> {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            create_owner_dir_all(parent)?;
        }

        let tmp_path = temp_metadata_path(path);
        let mut serialized = self.to_kv_string();
        let tag = self.compute_meta_mac(mac_key);
        serialized.push_str("meta_mac=");
        serialized.push_str(&bytes_to_hex(&tag));
        serialized.push('\n');

        let write_res: io::Result<()> = (|| {
            let mut file = open_owner_only_write(&tmp_path)?;
            file.write_all(serialized.as_bytes())?;
            file.sync_all()?;
            drop(file);
            fs::rename(&tmp_path, path)?;
            Ok(())
        })();
        if let Err(err) = write_res {
            let _ = fs::remove_file(&tmp_path);
            return Err(WalletError::Io(err));
        }

        // L-09: `open_owner_only_write` already enforced FD-level 0600 pre-rename; omit
        // redundant post-rename path-based `fs::set_permissions` to eliminate symlink races.
        #[cfg(unix)]
        sync_parent_dir(path)?;

        Ok(())
    }

    /// Atomically write metadata with `0600` permissions (Unix) via unique temp file + `fsync` + `rename` + parent dir `fsync`.
    pub fn save_atomic(&self, path: &Path) -> Result<(), WalletError> {
        self.save_atomic_authenticated(path, None)
    }

    /// Bounded regular-file (`O_NOFOLLOW`) load of metadata and its stored `meta_mac` (M-11).
    pub fn load_with_mac(path: &Path) -> Result<(Self, Option<[u8; 32]>), WalletError> {
        let mut opts = OpenOptions::new();
        opts.read(true);
        #[cfg(unix)]
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
        let file = opts.open(path)?;
        let meta = file.metadata()?;
        if !meta.file_type().is_file() {
            return Err(WalletError::CorruptMetadata(
                "wallet.meta must be a regular file".into(),
            ));
        }
        #[cfg(unix)]
        {
            let mode = meta.permissions().mode();
            if (mode & 0o077) != 0 {
                return Err(WalletError::CorruptMetadata(format!(
                    "L-17: wallet.meta has insecure permissions {:04o} (must be 0600, no group/other access)",
                    mode & 0o777
                )));
            }
        }
        let mut raw = Vec::new();
        file.take((MAX_WALLET_META_BYTES as u64) + 1)
            .read_to_end(&mut raw)?;
        if raw.len() > MAX_WALLET_META_BYTES {
            return Err(WalletError::CorruptMetadata(format!(
                "wallet.meta exceeds maximum size of {MAX_WALLET_META_BYTES} bytes"
            )));
        }
        let content = String::from_utf8(raw).map_err(|_| {
            WalletError::CorruptMetadata("wallet.meta is not valid UTF-8".into())
        })?;
        Self::from_kv_str_with_mac(&content)
    }

    /// Load and parse metadata from `<wallet_dir>/wallet.meta` (`L-12`, `LOW-3`: requires valid
    /// `meta_mac`, and rejects passphrase-protected metadata without passphrase authentication!).
    pub fn load(path: &Path) -> Result<Self, WalletError> {
        Self::load_authenticated(path, None)
    }

    /// Load, authenticate `meta_mac`, and parse metadata from `<wallet_dir>/wallet.meta` (`LOW-3`).
    ///
    /// Passphrase-protected metadata (`pad_kek_salt.is_some() || pad_kdf_rounds.is_some()`) MUST
    /// supply the wallet passphrase so `meta_mac` is cryptographically verified before returning!
    pub fn load_authenticated(path: &Path, passphrase: Option<&[u8]>) -> Result<Self, WalletError> {
        let (meta, stored_mac) = Self::load_with_mac(path)?;
        let mac = stored_mac.ok_or_else(|| {
            WalletError::CorruptMetadata(
                "L-12: wallet.meta missing required meta_mac integrity tag".into(),
            )
        })?;
        let is_encrypted = meta.pad_kek_salt.is_some() || meta.pad_kdf_rounds.is_some();
        if is_encrypted {
            let pw = passphrase.ok_or_else(|| {
                WalletError::CorruptMetadata(
                    "LOW-3: WalletMetadata::load refuses unauthenticated passphrase-protected wallet.meta; call load_authenticated with passphrase".into(),
                )
            })?;
            if pw.is_empty() {
                return Err(WalletError::InvalidConfig(
                    "passphrase must not be empty".into(),
                ));
            }
            let salt = meta.pad_kek_salt.ok_or_else(|| {
                WalletError::CorruptMetadata(
                    "LOW-3: missing pad_kek_salt in encrypted wallet.meta".into(),
                )
            })?;
            let rounds = meta.pad_kdf_rounds.ok_or_else(|| {
                WalletError::CorruptMetadata(
                    "LOW-3: missing pad_kdf_rounds in encrypted wallet.meta".into(),
                )
            })?;
            if !(MIN_KDF_ROUNDS..=MAX_KDF_ROUNDS).contains(&rounds) {
                return Err(WalletError::CorruptMetadata(format!(
                    "LOW-3: pad_kdf_rounds {rounds} outside [{MIN_KDF_ROUNDS}, {MAX_KDF_ROUNDS}]"
                )));
            }
            let mut master_kek = derive_wallet_pad_master_kek(pw, &salt, rounds);
            let mut mac_key = derive_wallet_meta_mac_key(&master_kek);
            zeroize_slice(&mut master_kek);
            let expected = meta.compute_meta_mac(Some(&mac_key));
            zeroize_slice(&mut mac_key);
            if !ct_eq_32(&mac, &expected) {
                return Err(WalletError::CorruptMetadata(
                    "LOW-3: encrypted wallet.meta authentication MAC verification failed".into(),
                ));
            }
        } else {
            // L-15: Refuse unencrypted wallet.meta on mainnet or whenever a passphrase was supplied
            // (prevents metadata MAC downgrade by stripping pad_kek_salt / pad_kdf_rounds).
            if cfg!(feature = "mainnet") {
                return Err(WalletError::CorruptMetadata(
                    "L-15: mainnet forbids unencrypted wallet.meta".into(),
                ));
            }
            if passphrase.is_some() {
                return Err(WalletError::CorruptMetadata(
                    "L-15: passphrase supplied for unencrypted wallet.meta".into(),
                ));
            }
            let expected = meta.compute_meta_mac(None);
            if !ct_eq_32(&mac, &expected) {
                return Err(WalletError::CorruptMetadata(
                    "wallet.meta integrity MAC verification failed".into(),
                ));
            }
        }
        Ok(meta)
    }
}

fn parse_field<T: std::str::FromStr>(key: &str, val: &str) -> Result<T, WalletError> {
    val.parse::<T>()
        .map_err(|_| WalletError::CorruptMetadata(format!("invalid value for {key}: '{val}'")))
}

fn temp_metadata_path(path: &Path) -> PathBuf {
    let pid = std::process::id();
    let rnd = random_field_elem() as u64;
    let mut os = path.as_os_str().to_os_string();
    os.push(format!(".{pid}.{rnd:016x}.tmp"));
    PathBuf::from(os)
}

#[cfg(unix)]
fn sync_parent_dir(path: &Path) -> io::Result<()> {
    if let Some(parent) = path.parent() {
        let dir = if parent.as_os_str().is_empty() {
            Path::new(".")
        } else {
            parent
        };
        let d = File::open(dir)?;
        d.sync_all()?;
    }
    Ok(())
}

fn create_owner_dir_all(dir: &Path) -> io::Result<()> {
    let mut builder = fs::DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    builder.mode(0o700);
    builder.create(dir)?;
    Ok(())
}

/// L-09: Validate `dir` is not a symlink/non-directory before creating with `0o700` and
/// optionally tighten pre-existing directory permissions via `O_NOFOLLOW` FD `set_permissions`.
fn ensure_owner_dir_no_symlink(dir: &Path, tighten_existing: bool) -> io::Result<()> {
    if dir.as_os_str().is_empty() {
        return Ok(());
    }
    match fs::symlink_metadata(dir) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!("L-09: refusing symlink wallet directory {}", dir.display()),
                ));
            }
            if !meta.file_type().is_dir() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!("L-09: wallet path is not a directory {}", dir.display()),
                ));
            }
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            create_owner_dir_all(dir)?;
        }
        Err(e) => return Err(e),
    }
    #[cfg(unix)]
    if tighten_existing {
        let mut opts = OpenOptions::new();
        opts.read(true);
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
        let d = opts.open(dir)?;
        let meta = d.metadata()?;
        if !meta.file_type().is_dir() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("L-09: wallet path is not a directory {}", dir.display()),
            ));
        }
        if (meta.permissions().mode() & 0o077) != 0 {
            d.set_permissions(fs::Permissions::from_mode(0o700))?;
        }
    }
    #[cfg(not(unix))]
    let _ = tighten_existing;
    Ok(())
}

fn open_owner_only_write(path: &Path) -> io::Result<File> {
    let mut opts = OpenOptions::new();
    // M-10: Use create_new(true) + O_NOFOLLOW to prevent symlink-following or pre-created temp races.
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        opts.mode(0o600);
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
    }
    let file = opts.open(path)?;
    let meta = file.metadata()?;
    if !meta.file_type().is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "temp wallet file must be a regular file",
        ));
    }
    #[cfg(unix)]
    {
        file.set_permissions(fs::Permissions::from_mode(0o600))?;
    }
    Ok(file)
}

fn validate_single_line(field_name: &str, value: &str) -> Result<(), WalletError> {
    if value.contains('\n') || value.contains('\r') {
        return Err(WalletError::InvalidConfig(format!(
            "{field_name} must not contain newline characters"
        )));
    }
    Ok(())
}

// ============================================================================
// Crash-Safe One-Time Carter-Wegman Auth Key Storage
// ============================================================================

/// Single one-time Carter-Wegman authentication key `(pad_id, r, s)` with redacted `Debug`
/// and volatile zeroization of `(r, s)` on `Drop`.
struct WalletAuthKey {
    pad_id: u64,
    r: u128,
    s: u128,
}

impl fmt::Debug for WalletAuthKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WalletAuthKey")
            .field("pad_id", &self.pad_id)
            .field("r", &"[REDACTED]")
            .field("s", &"[REDACTED]")
            .finish()
    }
}

impl Drop for WalletAuthKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.s);
    }
}

fn auth_keys_stream_xor(data: &mut [u8], enc_key: &[u8; 32], salt: &[u8; 32]) {
    if data.is_empty() {
        return;
    }
    let mut input = Vec::with_capacity(24 + 32 + 32);
    input.extend_from_slice(b"VRNM_AUTHKEYS_KS_V2");
    input.extend_from_slice(enc_key);
    input.extend_from_slice(salt);
    let mut ks = vec![0u8; data.len()];
    shake256(&input, &mut ks);
    zeroize_slice(&mut input);
    for (b, k) in data.iter_mut().zip(ks.iter()) {
        *b ^= *k;
    }
    zeroize_slice(&mut ks);
}

fn auth_keys_mac(mac_key: &[u8; 32], header_and_ct: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_AUTHKEYS_MAC_V2");
    h.update(mac_key);
    h.update(header_and_ct);
    h.finalize()
}

const AUTH_KEYS_HWM_MAGIC: &[u8; 8] = b"VRNMAHW1";
const AUTH_KEYS_HWM_LEN: usize = 8 + 4 + 4 + 32 + 8 + 8 + 32 + 32;

fn auth_keys_hwm_path(path: &Path) -> PathBuf {
    let mut os = path.as_os_str().to_os_string();
    os.push(".hwm");
    PathBuf::from(os)
}

fn compute_burned_set_hash(burned_ids: &BTreeSet<u64>) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_AUTHKEYS_BURNED_SET_V1");
    h.update(&(burned_ids.len() as u64).to_le_bytes());
    for &bid in burned_ids {
        h.update(&bid.to_le_bytes());
    }
    h.finalize()
}

fn auth_keys_hwm_mac(mac_key: &[u8; 32], body: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_AUTHKEYS_HWM_MAC_V1");
    h.update(mac_key);
    h.update(body);
    h.finalize()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct AuthKeysHwm {
    burned_count: u64,
    max_burned_plus_one: u64,
    burned_set_hash: [u8; 32],
}

fn load_auth_keys_hwm(
    auth_path: &Path,
    passphrase: Option<&[u8]>,
) -> Result<AuthKeysHwm, WalletError> {
    let hwm_path = auth_keys_hwm_path(auth_path);
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    if UNIX_O_NOFOLLOW != 0 {
        opts.custom_flags(UNIX_O_NOFOLLOW);
    }
    let mut file = match opts.open(&hwm_path) {
        Ok(f) => f,
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            return Err(WalletError::CorruptMetadata(
                "MED-6: missing auth_keys.bin.hwm monotonic anchor (fail closed against auth_keys.bin rollback)".into(),
            ));
        }
        Err(e) => return Err(e.into()),
    };
    let meta = file.metadata()?;
    if !meta.file_type().is_file() {
        return Err(WalletError::CorruptMetadata(
            "MED-6: auth_keys.bin.hwm is not a regular file".into(),
        ));
    }
    #[cfg(unix)]
    {
        let mode = meta.permissions().mode();
        if (mode & 0o077) != 0 {
            return Err(WalletError::CorruptMetadata(format!(
                "MED-6: auth_keys.bin.hwm has insecure permissions {:04o} (must be 0600)",
                mode & 0o777
            )));
        }
    }
    if meta.len() != AUTH_KEYS_HWM_LEN as u64 {
        return Err(WalletError::CorruptMetadata(
            "MED-6: auth_keys.bin.hwm has unexpected size".into(),
        ));
    }
    let mut raw = [0u8; AUTH_KEYS_HWM_LEN];
    file.read_exact(&mut raw)?;
    if &raw[0..8] != AUTH_KEYS_HWM_MAGIC {
        return Err(WalletError::CorruptMetadata(
            "MED-6: invalid auth_keys.bin.hwm magic".into(),
        ));
    }
    let flags = u32::from_le_bytes(raw[8..12].try_into().unwrap());
    let kdf_rounds = u32::from_le_bytes(raw[12..16].try_into().unwrap());
    let mut salt = [0u8; 32];
    salt.copy_from_slice(&raw[16..48]);
    // H-01: Reject unknown flag bits, refuse unencrypted HWM on mainnet, and NEVER drop the
    // caller's passphrase when an untrusted on-disk flags word clears AUTH_KEYS_FLAG_ENCRYPTED!
    if (flags & !AUTH_KEYS_FLAG_ENCRYPTED) != 0 {
        return Err(WalletError::CorruptMetadata(format!(
            "H-01: auth_keys.bin.hwm contains unknown flags 0x{flags:08x}"
        )));
    }
    let is_enc = (flags & AUTH_KEYS_FLAG_ENCRYPTED) != 0;
    if cfg!(feature = "mainnet") && (!is_enc || passphrase.is_none()) {
        return Err(WalletError::CorruptMetadata(
            "H-01: mainnet requires passphrase-encrypted auth_keys.bin.hwm".into(),
        ));
    }
    if is_enc {
        if passphrase.is_none() {
            return Err(WalletError::CorruptMetadata(
                "MED-6: encrypted auth_keys.bin.hwm requires passphrase".into(),
            ));
        }
        if !(MIN_KDF_ROUNDS..=MAX_KDF_ROUNDS).contains(&kdf_rounds) {
            return Err(WalletError::CorruptMetadata(
                "MED-6: auth_keys.bin.hwm kdf_rounds out of range".into(),
            ));
        }
    } else {
        if passphrase.is_some() {
            return Err(WalletError::CorruptMetadata(
                "H-01: passphrase supplied for unencrypted auth_keys.bin.hwm (MAC downgrade rejected)".into(),
            ));
        }
        if kdf_rounds != 1 {
            return Err(WalletError::CorruptMetadata(format!(
                "H-01: unencrypted auth_keys.bin.hwm must have kdf_rounds == 1, got {kdf_rounds}"
            )));
        }
    }
    let (raw_enc, raw_mac) = derive_keystore_keys(passphrase, &salt, kdf_rounds);
    let _enc_zero = crate::ct_hardening::ZeroizeBuf::new(raw_enc);
    let mac_key = crate::ct_hardening::ZeroizeBuf::new(raw_mac);
    let expected_mac = auth_keys_hwm_mac(mac_key.as_bytes(), &raw[0..96]);
    drop(mac_key);
    let stored_mac: [u8; 32] = raw[96..128].try_into().unwrap();
    if !ct_eq_32(&expected_mac, &stored_mac) {
        return Err(WalletError::CorruptMetadata(
            "MED-6: auth_keys.bin.hwm MAC verification failed".into(),
        ));
    }
    let burned_count = u64::from_le_bytes(raw[48..56].try_into().unwrap());
    let max_burned_plus_one = u64::from_le_bytes(raw[56..64].try_into().unwrap());
    let mut burned_set_hash = [0u8; 32];
    burned_set_hash.copy_from_slice(&raw[64..96]);
    Ok(AuthKeysHwm {
        burned_count,
        max_burned_plus_one,
        burned_set_hash,
    })
}

fn save_auth_keys_hwm_atomic(
    auth_path: &Path,
    burned_ids: &BTreeSet<u64>,
    passphrase: Option<&[u8]>,
) -> Result<(), WalletError> {
    let hwm_path = auth_keys_hwm_path(auth_path);
    let burned_count = burned_ids.len() as u64;
    let max_burned_plus_one = burned_ids
        .iter()
        .next_back()
        .map_or(0, |&id| id.saturating_add(1));
    let burned_set_hash = compute_burned_set_hash(burned_ids);

    // MED-6: Enforce strictly monotonic non-decreasing HWM against any existing anchor on disk!
    if fs::symlink_metadata(&hwm_path).is_ok() {
        let prev = load_auth_keys_hwm(auth_path, passphrase)?;
        if burned_count < prev.burned_count || max_burned_plus_one < prev.max_burned_plus_one {
            return Err(WalletError::CorruptMetadata(format!(
                "MED-6: refusing monotonic regression of auth_keys.bin.hwm (burned_count {burned_count} < {} or max+1 {max_burned_plus_one} < {})",
                prev.burned_count, prev.max_burned_plus_one
            )));
        }
    }

    let mut salt = [0u8; 32];
    fill_os_random(&mut salt);
    let (flags, kdf_rounds) = if passphrase.is_some() {
        (AUTH_KEYS_FLAG_ENCRYPTED, DEFAULT_KDF_ROUNDS)
    } else {
        (0u32, 1u32)
    };
    let (raw_enc, raw_mac) = derive_keystore_keys(passphrase, &salt, kdf_rounds);
    let _enc_zero = crate::ct_hardening::ZeroizeBuf::new(raw_enc);
    let mac_key = crate::ct_hardening::ZeroizeBuf::new(raw_mac);

    let mut buf = [0u8; AUTH_KEYS_HWM_LEN];
    buf[0..8].copy_from_slice(AUTH_KEYS_HWM_MAGIC);
    buf[8..12].copy_from_slice(&flags.to_le_bytes());
    buf[12..16].copy_from_slice(&kdf_rounds.to_le_bytes());
    buf[16..48].copy_from_slice(&salt);
    buf[48..56].copy_from_slice(&burned_count.to_le_bytes());
    buf[56..64].copy_from_slice(&max_burned_plus_one.to_le_bytes());
    buf[64..96].copy_from_slice(&burned_set_hash);
    let mac = auth_keys_hwm_mac(mac_key.as_bytes(), &buf[0..96]);
    drop(mac_key);
    buf[96..128].copy_from_slice(&mac);

    let tmp_path = temp_metadata_path(&hwm_path);
    let write_res: io::Result<()> = (|| {
        let mut f = open_owner_only_write(&tmp_path)?;
        f.write_all(&buf)?;
        f.sync_all()?;
        drop(f);
        fs::rename(&tmp_path, &hwm_path)?;
        Ok(())
    })();
    if let Err(err) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(WalletError::Io(err));
    }
    #[cfg(unix)]
    sync_parent_dir(&hwm_path)?;
    Ok(())
}

fn save_auth_keys_atomic(
    path: &Path,
    keys: &VecDeque<WalletAuthKey>,
    burned_ids: &BTreeSet<u64>,
    passphrase: Option<&[u8]>,
) -> Result<(), WalletError> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        ensure_owner_dir_no_symlink(parent, false)?;
    }

    // M-17: Validate monotonic non-regression against any existing HWM anchor BEFORE writing
    // `auth_keys.bin`, then commit `auth_keys.bin` FIRST and advance `auth_keys.bin.hwm` SECOND
    // (still strictly before emitting any CW-MAC tag!). A crash between the two renames leaves
    // `auth_keys.bin` 1 burn ahead of `auth_keys.bin.hwm`, which `load_auth_keys` safely
    // forward-heals without ever bricking the wallet or allowing two-time-pad reuse!
    let hwm_path = auth_keys_hwm_path(path);
    if fs::symlink_metadata(&hwm_path).is_ok() {
        let prev = load_auth_keys_hwm(path, passphrase)?;
        let new_burned_count = burned_ids.len() as u64;
        let new_max_plus_one = burned_ids
            .iter()
            .next_back()
            .map_or(0, |&id| id.saturating_add(1));
        if new_burned_count < prev.burned_count || new_max_plus_one < prev.max_burned_plus_one {
            return Err(WalletError::CorruptMetadata(format!(
                "MED-6: refusing monotonic regression of auth_keys.bin.hwm (burned_count {new_burned_count} < {} or max+1 {new_max_plus_one} < {})",
                prev.burned_count, prev.max_burned_plus_one
            )));
        }
    }

    let count = u32::try_from(keys.len())
        .map_err(|_| WalletError::InvalidConfig("too many auth keys to persist".into()))?;
    let burned_count = u32::try_from(burned_ids.len())
        .map_err(|_| WalletError::InvalidConfig("too many burned auth pad_ids to persist".into()))?;

    let mut plain = crate::ct_hardening::ZeroizeBytes::with_capacity(
        8 + keys.len() * AUTH_KEY_RECORD_BYTES + burned_ids.len() * 8,
    );
    plain.extend_from_slice(&count.to_le_bytes());
    for k in keys {
        plain.extend_from_slice(&k.pad_id.to_le_bytes());
        plain.extend_from_slice(&k.r.to_le_bytes());
        plain.extend_from_slice(&k.s.to_le_bytes());
    }
    plain.extend_from_slice(&burned_count.to_le_bytes());
    for &bid in burned_ids {
        plain.extend_from_slice(&bid.to_le_bytes());
    }

    let mut salt = [0u8; 32];
    fill_os_random(&mut salt);
    let (flags, kdf_rounds) = if passphrase.is_some() {
        (AUTH_KEYS_FLAG_ENCRYPTED, DEFAULT_KDF_ROUNDS)
    } else {
        (0u32, 1u32)
    };
    // L-10: Wrap enc_key, mac_key, and ct in RAII zeroizers so early error paths never leak secrets.
    let (raw_enc, raw_mac) = derive_keystore_keys(passphrase, &salt, kdf_rounds);
    let enc_key = crate::ct_hardening::ZeroizeBuf::new(raw_enc);
    let mac_key = crate::ct_hardening::ZeroizeBuf::new(raw_mac);
    let mut ct = plain;
    auth_keys_stream_xor(ct.as_mut_slice(), enc_key.as_bytes(), &salt);
    drop(enc_key);

    let payload_len = u32::try_from(ct.len())
        .map_err(|_| WalletError::InvalidConfig("auth_keys payload too large".into()))?;
    // Header: magic(8) + version(4) + flags(4) + kdf_rounds(4) + salt(32) + payload_len(4) = 56 B
    let mut buf = crate::ct_hardening::ZeroizeBytes::with_capacity(56 + ct.len() + 32);
    buf.extend_from_slice(AUTH_KEYS_MAGIC_V2);
    buf.extend_from_slice(&AUTH_KEYS_VERSION_V2.to_le_bytes());
    buf.extend_from_slice(&flags.to_le_bytes());
    buf.extend_from_slice(&kdf_rounds.to_le_bytes());
    buf.extend_from_slice(&salt);
    buf.extend_from_slice(&payload_len.to_le_bytes());
    buf.extend_from_slice(ct.as_slice());
    drop(ct);
    let tag = auth_keys_mac(mac_key.as_bytes(), buf.as_slice());
    drop(mac_key);
    buf.extend_from_slice(&tag);

    let tmp_path = temp_metadata_path(path);
    // H-09 / M-10: Hold a write descriptor to any existing regular `auth_keys.bin` inode using
    // O_NOFOLLOW + regular-file (dev, ino) verification BEFORE atomic rename so a symlink can
    // NEVER cause zero-overwrite of an arbitrary target file.
    let old_inode_info: Option<(File, u64, Option<(u64, u64)>)> = (|| {
        let mut opts = OpenOptions::new();
        opts.write(true);
        #[cfg(unix)]
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
        let f = opts.open(path).ok()?;
        let meta = f.metadata().ok()?;
        if !meta.file_type().is_file() {
            return None;
        }
        #[cfg(unix)]
        let dev_ino = Some((meta.dev(), meta.ino()));
        #[cfg(not(unix))]
        let dev_ino = None;
        Some((f, meta.len(), dev_ino))
    })();

    let write_res: io::Result<()> = (|| {
        let mut file = open_owner_only_write(&tmp_path)?;
        file.write_all(buf.as_slice())?;
        file.sync_all()?;
        drop(file);
        fs::rename(&tmp_path, path)?;
        Ok(())
    })();
    drop(buf);

    if let Err(err) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(WalletError::Io(err));
    }

    // L-06 / L-09: `open_owner_only_write` already set FD-level 0600 pre-rename; fsync parent
    // directory STRICTLY BEFORE zero-wiping the previous inode (without path-based chmod).
    #[cfg(unix)]
    sync_parent_dir(path)?;

    if let Some((mut old_f, old_len, old_dev_ino)) = old_inode_info
        && old_len > 0
    {
        // M-10: Verify the renamed target path now points to a different (dev, ino) before wiping.
        let safe_to_wipe = {
            #[cfg(unix)]
            {
                match (old_dev_ino, fs::symlink_metadata(path).ok()) {
                    (Some((od, oi)), Some(new_m)) => {
                        new_m.file_type().is_file() && (new_m.dev() != od || new_m.ino() != oi)
                    }
                    _ => false,
                }
            }
            #[cfg(not(unix))]
            {
                let _ = old_dev_ino;
                true
            }
        };
        if safe_to_wipe {
            use std::io::{Seek, SeekFrom};
            let zeros = [0u8; 64 * 1024];
            if old_f.seek(SeekFrom::Start(0)).is_ok() {
                let mut rem = old_len;
                while rem > 0 {
                    let n = usize::try_from(rem.min(zeros.len() as u64)).unwrap_or(zeros.len());
                    if old_f.write_all(&zeros[..n]).is_err() {
                        break;
                    }
                    rem -= n as u64;
                }
                let _ = old_f.sync_all();
            }
        }
    }

    // M-17: Commit monotonic MAC-authenticated `auth_keys.bin.hwm` AFTER `auth_keys.bin` is
    // durably renamed + fsynced, and still strictly BEFORE any caller emits a CW-MAC tag.
    save_auth_keys_hwm_atomic(path, burned_ids, passphrase)?;

    Ok(())
}

/// Maximum `auth_keys.bin` size read into RAM (`M-19`: prevents OOM DoS on untrusted files).
const MAX_AUTH_KEYS_BYTES: u64 = 16 * 1024 * 1024;

fn load_auth_keys(
    path: &Path,
    passphrase: Option<&[u8]>,
) -> Result<(VecDeque<WalletAuthKey>, BTreeSet<u64>), WalletError> {
    // H-05 / M-19: Open directly without TOCTOU `exists()`, enforcing O_NOFOLLOW, regular-file
    // fstat, and bounded read cap (`MAX_AUTH_KEYS_BYTES`).
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    if UNIX_O_NOFOLLOW != 0 {
        opts.custom_flags(UNIX_O_NOFOLLOW);
    }
    let file = match opts.open(path) {
        Ok(f) => f,
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            return Err(WalletError::CorruptMetadata(
                "missing auth_keys.bin (fail closed: refusing to reset burned pad_id history)"
                    .into(),
            ));
        }
        Err(e) => return Err(e.into()),
    };
    let meta = file.metadata()?;
    if !meta.file_type().is_file() {
        return Err(WalletError::CorruptMetadata(
            "M-19: auth_keys.bin is not a regular file".into(),
        ));
    }
    #[cfg(unix)]
    {
        let mode = meta.permissions().mode();
        if (mode & 0o077) != 0 {
            return Err(WalletError::CorruptMetadata(format!(
                "L-17: auth_keys.bin has insecure permissions {:04o} (must be 0600, no group/other access)",
                mode & 0o777
            )));
        }
    }
    if meta.len() > MAX_AUTH_KEYS_BYTES {
        return Err(WalletError::CorruptMetadata(format!(
            "M-19: auth_keys.bin exceeds MAX_AUTH_KEYS_BYTES ({MAX_AUTH_KEYS_BYTES})"
        )));
    }
    let mut raw = Vec::new();
    file.take(MAX_AUTH_KEYS_BYTES + 1).read_to_end(&mut raw)?;
    if (raw.len() as u64) > MAX_AUTH_KEYS_BYTES {
        zeroize_slice(&mut raw);
        return Err(WalletError::CorruptMetadata(format!(
            "M-19: auth_keys.bin exceeds MAX_AUTH_KEYS_BYTES ({MAX_AUTH_KEYS_BYTES})"
        )));
    }
    let parsed: Result<(VecDeque<WalletAuthKey>, BTreeSet<u64>), WalletError> = (|| {
        const HEADER_LEN: usize = 8 + 4 + 4 + 4 + 32 + 4; // 56 B
        if raw.len() < HEADER_LEN + 8 + 32 {
            return Err(WalletError::CorruptMetadata(
                "auth_keys.bin truncated header or MAC".into(),
            ));
        }
        if &raw[0..8] != AUTH_KEYS_MAGIC_V2 {
            return Err(WalletError::CorruptMetadata(
                "auth_keys.bin invalid magic header (unauthenticated v1 plaintext files rejected)"
                    .into(),
            ));
        }
        let version = u32::from_le_bytes(raw[8..12].try_into().unwrap());
        if version != AUTH_KEYS_VERSION_V2 {
            return Err(WalletError::CorruptMetadata(format!(
                "unsupported auth_keys.bin version {version}"
            )));
        }
        let flags = u32::from_le_bytes(raw[12..16].try_into().unwrap());
        let kdf_rounds = u32::from_le_bytes(raw[16..20].try_into().unwrap());
        let mut salt = [0u8; 32];
        salt.copy_from_slice(&raw[20..52]);
        let payload_len = u32::from_le_bytes(raw[52..56].try_into().unwrap()) as usize;
        let expected_total = HEADER_LEN
            .checked_add(payload_len)
            .and_then(|v| v.checked_add(32))
            .ok_or_else(|| WalletError::CorruptMetadata("auth_keys.bin length overflow".into()))?;
        if raw.len() != expected_total {
            return Err(WalletError::CorruptMetadata(format!(
                "auth_keys.bin length mismatch: expected {expected_total}, got {}",
                raw.len()
            )));
        }

        let encrypted = (flags & AUTH_KEYS_FLAG_ENCRYPTED) != 0;
        if encrypted {
            if passphrase.is_none() {
                return Err(WalletError::CorruptMetadata(
                    "passphrase required to unlock encrypted auth_keys.bin".into(),
                ));
            }
            if !(MIN_KDF_ROUNDS..=MAX_KDF_ROUNDS).contains(&kdf_rounds) {
                return Err(WalletError::CorruptMetadata(format!(
                    "auth_keys.bin kdf_rounds {kdf_rounds} outside [{MIN_KDF_ROUNDS}, {MAX_KDF_ROUNDS}]"
                )));
            }
        } else {
            if passphrase.is_some() {
                return Err(WalletError::CorruptMetadata(
                    "passphrase supplied for unencrypted auth_keys.bin".into(),
                ));
            }
            if kdf_rounds != 1 {
                return Err(WalletError::CorruptMetadata(format!(
                    "unencrypted auth_keys.bin must have kdf_rounds == 1, got {kdf_rounds}"
                )));
            }
        }

        let body_end = HEADER_LEN + payload_len;
        let stored_mac: [u8; 32] = raw[body_end..].try_into().unwrap();
        let (mut enc_key, mut mac_key) = derive_keystore_keys(passphrase, &salt, kdf_rounds);
        let expected_mac = auth_keys_mac(&mac_key, &raw[..body_end]);
        zeroize_slice(&mut mac_key);
        if !ct_eq_32(&stored_mac, &expected_mac) {
            zeroize_slice(&mut enc_key);
            return Err(WalletError::CorruptMetadata(
                "auth_keys.bin MAC verification failed (wrong passphrase or tampered file)".into(),
            ));
        }

        let mut plain = raw[HEADER_LEN..body_end].to_vec();
        auth_keys_stream_xor(&mut plain, &enc_key, &salt);
        zeroize_slice(&mut enc_key);

        let parse_plain = (|| -> Result<(VecDeque<WalletAuthKey>, BTreeSet<u64>), WalletError> {
            if plain.len() < 8 {
                return Err(WalletError::CorruptMetadata(
                    "auth_keys.bin decrypted payload truncated".into(),
                ));
            }
            let count = u32::from_le_bytes(plain[0..4].try_into().unwrap()) as usize;
            let keys_bytes = count
                .checked_mul(AUTH_KEY_RECORD_BYTES)
                .ok_or_else(|| WalletError::CorruptMetadata("auth_keys.bin count overflow".into()))?;
            let burned_hdr_off = 4usize
                .checked_add(keys_bytes)
                .ok_or_else(|| WalletError::CorruptMetadata("auth_keys.bin offset overflow".into()))?;
            if burned_hdr_off + 4 > plain.len() {
                return Err(WalletError::CorruptMetadata(
                    "auth_keys.bin truncated active keys".into(),
                ));
            }
            let burned_count =
                u32::from_le_bytes(plain[burned_hdr_off..burned_hdr_off + 4].try_into().unwrap())
                    as usize;
            let expected_plain = burned_hdr_off
                .checked_add(4)
                .and_then(|v| {
                    burned_count
                        .checked_mul(8)
                        .and_then(|b| v.checked_add(b))
                })
                .ok_or_else(|| {
                    WalletError::CorruptMetadata("auth_keys.bin burned count overflow".into())
                })?;
            if plain.len() != expected_plain {
                return Err(WalletError::CorruptMetadata(format!(
                    "auth_keys.bin payload mismatch: expected {expected_plain}, got {}",
                    plain.len()
                )));
            }

            let mut burned = BTreeSet::new();
            let burned_base = burned_hdr_off + 4;
            for i in 0..burned_count {
                let off = burned_base + i * 8;
                let bid = u64::from_le_bytes(plain[off..off + 8].try_into().unwrap());
                burned.insert(bid);
            }

            let mut keys = VecDeque::with_capacity(count);
            let mut seen_active = BTreeSet::new();
            for i in 0..count {
                let base = 4 + i * AUTH_KEY_RECORD_BYTES;
                let pad_id = u64::from_le_bytes(plain[base..base + 8].try_into().unwrap());
                let r = u128::from_le_bytes(plain[base + 8..base + 24].try_into().unwrap());
                let s = u128::from_le_bytes(plain[base + 24..base + 40].try_into().unwrap());
                if r == 0 || r >= PRIME_P || s >= PRIME_P {
                    return Err(WalletError::CorruptMetadata(format!(
                        "auth_keys.bin record {i} has out-of-field Carter-Wegman key"
                    )));
                }
                if burned.contains(&pad_id) {
                    return Err(WalletError::CorruptMetadata(format!(
                        "auth_keys.bin active pad_id {pad_id} conflicts with burned history"
                    )));
                }
                // M-19: Reject duplicate active pad_id entries to prevent CW-MAC key reuse!
                if !seen_active.insert(pad_id) {
                    return Err(WalletError::CorruptMetadata(format!(
                        "M-19: auth_keys.bin contains duplicate active pad_id {pad_id}"
                    )));
                }
                keys.push_back(WalletAuthKey { pad_id, r, s });
            }
            // MED-6: Verify `auth_keys.bin` burned pad_id set against companion MAC-authenticated
            // monotonic anchor `auth_keys.bin.hwm` so rolling back `auth_keys.bin` to an older
            // snapshot NEVER permits Carter-Wegman `(r, s)` two-time-pad reuse!
            let hwm = load_auth_keys_hwm(path, passphrase)?;
            let loaded_burned_count = burned.len() as u64;
            let loaded_max_plus_one = burned
                .iter()
                .next_back()
                .map_or(0, |&id| id.saturating_add(1));
            if loaded_burned_count < hwm.burned_count
                || loaded_max_plus_one < hwm.max_burned_plus_one
            {
                return Err(WalletError::CorruptMetadata(format!(
                    "MED-6: auth_keys.bin rollback detected against auth_keys.bin.hwm (burned_count {loaded_burned_count} < {} or max+1 {loaded_max_plus_one} < {})",
                    hwm.burned_count, hwm.max_burned_plus_one
                )));
            }
            if loaded_burned_count == hwm.burned_count {
                let loaded_hash = compute_burned_set_hash(&burned);
                if !ct_eq_32(&loaded_hash, &hwm.burned_set_hash) {
                    return Err(WalletError::CorruptMetadata(
                        "MED-6: auth_keys.bin burned pad_id set diverges from auth_keys.bin.hwm"
                            .into(),
                    ));
                }
            } else {
                // M-17: `auth_keys.bin` is strictly ahead of `auth_keys.bin.hwm` (crash between
                // committing `auth_keys.bin` and advancing HWM). Forward-heal the HWM anchor so
                // future restarts enforce the higher watermark.
                save_auth_keys_hwm_atomic(path, &burned, passphrase)?;
            }
            Ok((keys, burned))
        })();
        zeroize_slice(&mut plain);
        parse_plain
    })();
    zeroize_slice(&mut raw);
    parsed
}

// ============================================================================
// VernamWallet
// ============================================================================

/// Crash-safe Vernam (VRNM) wallet holding metadata, one `WalPadBook` per validator,
/// and authenticated crash-safe one-time Carter-Wegman authentication keys (`auth_keys.bin`, `0600`)
/// with monotonic burned `pad_id` tracking (H-05).
pub struct VernamWallet {
    dir: PathBuf,
    config: WalletConfig,
    metadata: WalletMetadata,
    pad_books: Vec<WalPadBook>,
    auth_keys: VecDeque<WalletAuthKey>,
    burned_auth_pad_ids: BTreeSet<u64>,
    auth_passphrase: Option<Vec<u8>>,
    /// M-11: KEK-derived MAC key authenticating `wallet.meta` (`None` for devnet unencrypted).
    meta_mac_key: Option<[u8; 32]>,
    _lock: File,
}

impl fmt::Debug for VernamWallet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VernamWallet")
            .field("dir", &self.dir)
            .field("metadata", &self.metadata)
            .field("pad_books_len", &self.pad_books.len())
            .field("auth_keys_len", &self.auth_keys.len())
            .field("burned_auth_pad_ids_len", &self.burned_auth_pad_ids.len())
            .field("encrypted", &self.auth_passphrase.is_some())
            .finish()
    }
}

impl Drop for VernamWallet {
    fn drop(&mut self) {
        if let Some(ref mut pw) = self.auth_passphrase {
            zeroize_slice(pw);
        }
        if let Some(ref mut mk) = self.meta_mac_key {
            zeroize_slice(mk);
        }
    }
}

fn derive_wallet_meta_mac_key(master_pad_kek: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_WALLET_META_MAC_KEK_V1");
    h.update(master_pad_kek);
    h.finalize()
}

fn acquire_wallet_lock(dir: &Path) -> Result<File, WalletError> {
    ensure_owner_dir_no_symlink(dir, false)?;
    let lock_path = dir.join(".wallet.lock");
    let mut opts = OpenOptions::new();
    opts.read(true).write(true).create(true);
    #[cfg(unix)]
    {
        opts.mode(0o600);
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
    }
    let file = opts.open(&lock_path)?;
    // L-09: Enforce regular-file check and FD-level 0o600 on `.wallet.lock`!
    if !file.metadata()?.file_type().is_file() {
        return Err(WalletError::Io(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("L-09: wallet lock {} is not a regular file", lock_path.display()),
        )));
    }
    #[cfg(unix)]
    file.set_permissions(fs::Permissions::from_mode(0o600))?;
    file.try_lock().map_err(|_| {
        WalletError::Io(io::Error::new(
            io::ErrorKind::WouldBlock,
            format!(
                "wallet lock {} is already held by another active process",
                lock_path.display()
            ),
        ))
    })?;
    Ok(file)
}

impl VernamWallet {
    /// Create a new crash-safe `VernamWallet` in `dir`, initializing `wallet.meta` (`0600`)
    /// and one `WalPadBook` (`pad_v0.bin`, `pad_v1.bin`, ...) per validator with `initial_pages`
    /// fresh 256-byte OTP + Carter-Wegman MAC pages.
    pub fn create(
        dir: &Path,
        name: &str,
        account_id: u32,
        num_validators: usize,
        initial_pages: usize,
        node_url: &str,
    ) -> Result<Self, WalletError> {
        Self::create_with_config(
            dir,
            name,
            account_id,
            num_validators,
            initial_pages,
            node_url,
            WalletConfig::default(),
        )
    }

    /// Create a new crash-safe `VernamWallet` with custom [`WalletConfig`] parameters.
    pub fn create_with_config(
        dir: &Path,
        name: &str,
        account_id: u32,
        num_validators: usize,
        initial_pages: usize,
        node_url: &str,
        config: WalletConfig,
    ) -> Result<Self, WalletError> {
        Self::create_with_passphrase(
            dir,
            name,
            account_id,
            num_validators,
            initial_pages,
            node_url,
            config,
            None,
        )
    }
}

/// HIGH-05: Derive a memory-hard Balloon-KDF master KEK for encrypting all validator `WalPadBook`
/// files inside a passphrase-protected `VernamWallet`.
fn derive_wallet_pad_master_kek(
    passphrase: &[u8],
    salt: &[u8; 32],
    kdf_rounds: u32,
) -> [u8; 32] {
    let (mut enc, mut mac) = derive_keystore_keys(Some(passphrase), salt, kdf_rounds);
    let mut h = Sha3_256::new();
    h.update(b"VRNM_WALLET_PAD_MASTER_KEK_V1");
    h.update(salt);
    h.update(&enc);
    h.update(&mac);
    let out = h.finalize();
    zeroize_slice(&mut enc);
    zeroize_slice(&mut mac);
    out
}

/// HIGH-05: Domain-separate per-validator 32-byte `WalPadBook` KEK from the master pad KEK.
fn derive_validator_pad_kek(master_kek: &[u8; 32], validator_idx: usize) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_WALLET_PAD_KEK_V1");
    h.update(master_kek);
    h.update(&(validator_idx as u64).to_be_bytes());
    h.finalize()
}

impl VernamWallet {
    /// H-05 / HIGH-05: Create a new crash-safe `VernamWallet` with optional passphrase Balloon-KDF
    /// encryption for `auth_keys.bin` AND all validator `WalPadBook`s (mandatory on `mainnet` builds).
    #[allow(clippy::too_many_arguments)]
    pub fn create_with_passphrase(
        dir: &Path,
        name: &str,
        account_id: u32,
        num_validators: usize,
        initial_pages: usize,
        node_url: &str,
        config: WalletConfig,
        passphrase: Option<&[u8]>,
    ) -> Result<Self, WalletError> {
        #[cfg(feature = "mainnet")]
        if passphrase.is_none() {
            return Err(WalletError::InvalidConfig(
                "HIGH-05: mainnet builds require a non-empty passphrase for VernamWallet".into(),
            ));
        }
        if let Some(pw) = passphrase
            && pw.is_empty()
        {
            return Err(WalletError::InvalidConfig(
                "passphrase must not be empty".into(),
            ));
        }
        let trimmed_name = validate_wallet_name(name.trim())?;

        if num_validators == 0 || num_validators > MAX_WALLET_VALIDATORS {
            return Err(WalletError::InvalidConfig(format!(
                "num_validators {num_validators} must be in 1..={MAX_WALLET_VALIDATORS}"
            )));
        }
        if config.shamir_threshold < 2 {
            return Err(WalletError::InvalidConfig(
                "shamir_threshold must be >= 2 (threshold 1 leaks plaintext shares)".into(),
            ));
        }
        if config.bucket_size == 0 || config.range_bits == 0 || config.range_bits > 64 {
            return Err(WalletError::InvalidConfig(
                "bucket_size must be >= 1 and range_bits in 1..=64".into(),
            ));
        }

        let resolved_url = if node_url.trim().is_empty() {
            config.default_node_url.clone()
        } else {
            node_url.trim().to_string()
        };
        validate_single_line("node_url", &resolved_url)?;

        // L-09: Reject symlink dir and tighten permissions via O_NOFOLLOW FD (never path chmod).
        ensure_owner_dir_no_symlink(dir, true)?;
        let lock = acquire_wallet_lock(dir)?;

        // M-06: Fail closed if wallet.meta, auth_keys.bin, or any pad_v*.bin/.wal/.hwm already exists in dir
        // so recreating a wallet can NEVER overwrite existing pad books or mix stale auth keys.
        if Self::metadata_path(dir).exists()
            || Self::auth_keys_path(dir).exists()
            || auth_keys_hwm_path(&Self::auth_keys_path(dir)).exists()
        {
            return Err(WalletError::Io(io::Error::new(
                io::ErrorKind::AlreadyExists,
                format!(
                    "wallet metadata or auth_keys.bin already exists in {} (refusing to overwrite)",
                    dir.display()
                ),
            )));
        }
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let fname = entry.file_name();
            let s = fname.to_string_lossy();
            if s.starts_with("pad_v")
                && (s.ends_with(".bin") || s.ends_with(".bin.wal") || s.ends_with(".bin.hwm"))
            {
                return Err(WalletError::Io(io::Error::new(
                    io::ErrorKind::AlreadyExists,
                    format!(
                        "existing pad file '{}' found in {} (refusing to overwrite)",
                        s,
                        dir.display()
                    ),
                )));
            }
        }

        // HIGH-05: When passphrase is provided, derive a Balloon-KDF master KEK and encrypt
        // EVERY validator's WalPadBook with a unique external KEK + mandatory HWM anchor!
        let (pad_kek_salt, pad_kdf_rounds, mut master_pad_kek) = if let Some(pw) = passphrase {
            let mut salt = [0u8; 32];
            fill_os_random(&mut salt);
            let rounds = DEFAULT_KDF_ROUNDS;
            let mk = derive_wallet_pad_master_kek(pw, &salt, rounds);
            (Some(salt), Some(rounds), Some(mk))
        } else {
            (None, None, None)
        };

        let mut pad_books = Vec::with_capacity(num_validators);
        let pad_init_res: Result<(), WalletError> = (|| {
            for v in 0..num_validators {
                let pages: Vec<PadPage> = (0..initial_pages)
                    .map(|idx| PadPage::generate(idx as u64, FRAME_BYTES))
                    .collect();
                let path = Self::pad_book_path(dir, v);
                let book = if let Some(ref mk) = master_pad_kek {
                    let mut kek_v = derive_validator_pad_kek(mk, v);
                    let res = WalPadBook::create_with_kek(path, FRAME_BYTES, pages, &kek_v);
                    zeroize_slice(&mut kek_v);
                    res?
                } else {
                    WalPadBook::create(path, FRAME_BYTES, pages)?
                };
                pad_books.push(book);
            }
            Ok(())
        })();
        // L-10: Wrap meta_mac_key in RAII ZeroizeBuf so intermediate errors never leak key bytes!
        let meta_mac_key_guard = master_pad_kek
            .as_ref()
            .map(|mk| crate::ct_hardening::ZeroizeBuf::new(derive_wallet_meta_mac_key(mk)));
        if let Some(ref mut mk) = master_pad_kek {
            zeroize_slice(mk);
        }
        pad_init_res?;

        let account_usize = account_id as usize;
        let metadata = WalletMetadata {
            name: trimmed_name.to_string(),
            account_id,
            bucket_id: account_usize / config.bucket_size,
            slot_in_bucket: account_usize % config.bucket_size,
            num_validators,
            next_nonce: 0,
            local_express_balance: 0,
            local_shielded_balance: 0,
            burned_pages: 0,
            node_url: resolved_url,
            pad_kek_salt,
            pad_kdf_rounds,
        };

        let auth_keys = VecDeque::new();
        let burned_auth_pad_ids = BTreeSet::new();
        // H-05: Always initialize authenticated auth_keys.bin on creation so missing auth_keys.bin
        // on reopen fails closed!
        save_auth_keys_atomic(
            &Self::auth_keys_path(dir),
            &auth_keys,
            &burned_auth_pad_ids,
            passphrase,
        )?;
        metadata.save_atomic_authenticated(
            &Self::metadata_path(dir),
            meta_mac_key_guard.as_ref().map(|g| g.as_bytes()),
        )?;
        let meta_mac_key = meta_mac_key_guard.as_ref().map(|g| *g.as_bytes());
        drop(meta_mac_key_guard);

        Ok(Self {
            dir: dir.to_path_buf(),
            config,
            metadata,
            pad_books,
            auth_keys,
            burned_auth_pad_ids,
            auth_passphrase: passphrase.map(|p| p.to_vec()),
            meta_mac_key,
            _lock: lock,
        })
    }

    /// Reopen an existing `VernamWallet` from disk, replaying every validator's WAL so all
    /// previously burned pages remain permanently burned and wiped, and loading authenticated
    /// one-time Carter-Wegman auth keys and burned `pad_id` history from `auth_keys.bin`.
    pub fn open(dir: &Path) -> Result<Self, WalletError> {
        Self::open_with_passphrase(dir, WalletConfig::default(), None)
    }

    /// Reopen an existing `VernamWallet` from disk with custom [`WalletConfig`] parameters.
    pub fn open_with_config(dir: &Path, config: WalletConfig) -> Result<Self, WalletError> {
        Self::open_with_passphrase(dir, config, None)
    }

    /// H-05 / HIGH-05: Reopen an existing (optionally passphrase-encrypted) `VernamWallet` from
    /// disk, failing closed if `auth_keys.bin` is missing/tampered, if any validator `.hwm` anchor
    /// is missing/rolled back, or if the passphrase is missing/wrong.
    pub fn open_with_passphrase(
        dir: &Path,
        config: WalletConfig,
        passphrase: Option<&[u8]>,
    ) -> Result<Self, WalletError> {
        #[cfg(feature = "mainnet")]
        if passphrase.is_none() {
            return Err(WalletError::InvalidConfig(
                "HIGH-05: mainnet builds require a non-empty passphrase for VernamWallet".into(),
            ));
        }
        // L-10: Reject empty passphrase on open across all builds (matching create_with_passphrase).
        if let Some(pw) = passphrase
            && pw.is_empty()
        {
            return Err(WalletError::InvalidConfig(
                "passphrase must not be empty".into(),
            ));
        }
        let lock = acquire_wallet_lock(dir)?;
        let (metadata, stored_meta_mac) = WalletMetadata::load_with_mac(&Self::metadata_path(dir))?;
        let (auth_keys, burned_auth_pad_ids) =
            load_auth_keys(&Self::auth_keys_path(dir), passphrase)?;

        let mut master_pad_kek = if let Some(pw) = passphrase {
            let salt = metadata.pad_kek_salt.ok_or_else(|| {
                WalletError::CorruptMetadata(
                    "HIGH-05: missing pad_kek_salt in wallet.meta for encrypted wallet".into(),
                )
            })?;
            let rounds = metadata.pad_kdf_rounds.ok_or_else(|| {
                WalletError::CorruptMetadata(
                    "HIGH-05: missing pad_kdf_rounds in wallet.meta for encrypted wallet".into(),
                )
            })?;
            if !(MIN_KDF_ROUNDS..=MAX_KDF_ROUNDS).contains(&rounds) {
                return Err(WalletError::CorruptMetadata(format!(
                    "HIGH-05: pad_kdf_rounds {rounds} outside [{MIN_KDF_ROUNDS}, {MAX_KDF_ROUNDS}]"
                )));
            }
            Some(derive_wallet_pad_master_kek(pw, &salt, rounds))
        } else {
            if metadata.pad_kek_salt.is_some() || metadata.pad_kdf_rounds.is_some() {
                return Err(WalletError::CorruptMetadata(
                    "HIGH-05: passphrase required to unlock encrypted wallet pad books".into(),
                ));
            }
            None
        };

        // M-11: Verify wallet.meta SHA3-256 MAC strictly BEFORE allocating or opening pad books!
        let mut meta_mac_key = master_pad_kek.as_ref().map(derive_wallet_meta_mac_key);
        let expected_meta_mac = metadata.compute_meta_mac(meta_mac_key.as_ref());
        let mac_ok = stored_meta_mac
            .as_ref()
            .is_some_and(|got| ct_eq_32(got, &expected_meta_mac));
        if !mac_ok {
            if let Some(ref mut mk) = master_pad_kek {
                zeroize_slice(mk);
            }
            if let Some(ref mut mmk) = meta_mac_key {
                zeroize_slice(mmk);
            }
            return Err(WalletError::CorruptMetadata(
                "M-11: wallet.meta authentication MAC missing or invalid (tampered metadata)"
                    .into(),
            ));
        }

        let mut pad_books = Vec::with_capacity(metadata.num_validators);
        let open_res: Result<(), WalletError> = (|| {
            for v in 0..metadata.num_validators {
                let path = Self::pad_book_path(dir, v);
                let book = if let Some(ref mk) = master_pad_kek {
                    let mut kek_v = derive_validator_pad_kek(mk, v);
                    let res = WalPadBook::open_with_kek(&path, &kek_v);
                    zeroize_slice(&mut kek_v);
                    res?
                } else {
                    // HIGH-05: Strictly require companion .hwm anchor on every wallet reopen!
                    WalPadBook::open_strict(&path)?
                };
                if book.enc_key_bytes() != FRAME_BYTES {
                    return Err(WalletError::CorruptMetadata(format!(
                        "validator {v} pad book enc_key_bytes={} != expected {FRAME_BYTES}",
                        book.enc_key_bytes()
                    )));
                }
                pad_books.push(book);
            }
            Ok(())
        })();
        if let Some(ref mut mk) = master_pad_kek {
            zeroize_slice(mk);
        }
        if let Err(e) = open_res {
            if let Some(ref mut mmk) = meta_mac_key {
                zeroize_slice(mmk);
            }
            return Err(e);
        }

        Ok(Self {
            dir: dir.to_path_buf(),
            config,
            metadata,
            pad_books,
            auth_keys,
            burned_auth_pad_ids,
            auth_passphrase: passphrase.map(|p| p.to_vec()),
            meta_mac_key,
            _lock: lock,
        })
    }

    /// Path to the wallet metadata file (`<wallet_dir>/wallet.meta`).
    pub fn metadata_path(dir: &Path) -> PathBuf {
        dir.join(METADATA_FILENAME)
    }

    /// Path to the crash-safe one-time Carter-Wegman auth key file (`<wallet_dir>/auth_keys.bin`).
    pub fn auth_keys_path(dir: &Path) -> PathBuf {
        dir.join(AUTH_KEYS_FILENAME)
    }

    /// Path to validator `validator_id`'s crash-safe pad book (`<wallet_dir>/pad_v<id>.bin`).
    pub fn pad_book_path(dir: &Path, validator_id: usize) -> PathBuf {
        dir.join(format!("pad_v{validator_id}.bin"))
    }

    /// Wallet directory path on disk.
    pub fn dir(&self) -> &Path {
        &self.dir
    }

    /// Borrow the wallet configuration.
    pub fn config(&self) -> &WalletConfig {
        &self.config
    }

    /// Borrow the persisted wallet metadata.
    pub fn metadata(&self) -> &WalletMetadata {
        &self.metadata
    }

    /// Borrow validator `validator_id`'s `WalPadBook`, if in range.
    pub fn pad_book(&self, validator_id: usize) -> Option<&WalPadBook> {
        self.pad_books.get(validator_id)
    }

    /// Returns `true` if `page_id` is permanently burned in validator `validator_id`'s WAL book.
    pub fn is_page_burned(&self, validator_id: usize, page_id: u64) -> bool {
        self.pad_books
            .get(validator_id)
            .is_some_and(|book| book.is_burned(page_id))
    }

    /// Minimum number of unused one-time pad pages remaining across all validator pad books.
    pub fn remaining_pages(&self) -> usize {
        self.pad_books
            .iter()
            .map(WalPadBook::remaining)
            .min()
            .unwrap_or(0)
    }

    /// Construct a [`WalletRpcClient`] configured for this wallet's `node_url` and timeout.
    pub fn rpc_client(&self) -> Result<WalletRpcClient, WalletError> {
        WalletRpcClient::with_timeout(&self.metadata.node_url, self.config.rpc_timeout)
    }

    /// Persist freshly registered one-time Carter-Wegman auth keys `(pad_id, r, s)` into
    /// crash-safe `<wallet_dir>/auth_keys.bin` (`0600` on Unix, atomic `fsync` + `rename`).
    pub fn store_auth_keys(&mut self, keys: &[(u64, u128, u128)]) -> Result<(), WalletError> {
        for &(pad_id, r, s) in keys {
            if r == 0 || r >= PRIME_P {
                return Err(WalletError::InvalidConfig(format!(
                    "auth key pad_id={pad_id} has invalid r (must be in (0, PRIME_P))"
                )));
            }
            if s >= PRIME_P {
                return Err(WalletError::InvalidConfig(format!(
                    "auth key pad_id={pad_id} has invalid s (must be in [0, PRIME_P))"
                )));
            }
            if self.burned_auth_pad_ids.contains(&pad_id) {
                return Err(WalletError::InvalidConfig(format!(
                    "auth key pad_id={pad_id} was already burned (two-time CW key reuse forbidden)"
                )));
            }
            if self.auth_keys.iter().any(|existing| existing.pad_id == pad_id) {
                return Err(WalletError::InvalidConfig(format!(
                    "duplicate auth key pad_id={pad_id} already stored in wallet"
                )));
            }
        }
        // Check for duplicate pad_ids within the incoming slice.
        for i in 0..keys.len() {
            for j in (i + 1)..keys.len() {
                if keys[i].0 == keys[j].0 {
                    return Err(WalletError::InvalidConfig(format!(
                        "duplicate auth key pad_id={} in input batch",
                        keys[i].0
                    )));
                }
            }
        }

        let prev_len = self.auth_keys.len();
        for &(pad_id, r, s) in keys {
            self.auth_keys.push_back(WalletAuthKey { pad_id, r, s });
        }

        if let Err(err) = save_auth_keys_atomic(
            &Self::auth_keys_path(&self.dir),
            &self.auth_keys,
            &self.burned_auth_pad_ids,
            self.auth_passphrase.as_deref(),
        ) {
            self.auth_keys.truncate(prev_len);
            return Err(err);
        }
        Ok(())
    }

    /// Number of unused one-time Carter-Wegman authentication keys remaining in this wallet.
    pub fn remaining_auth_keys(&self) -> usize {
        self.auth_keys.len()
    }

    /// Returns `true` if `pad_id` has been permanently burned by this wallet (H-05).
    pub fn is_auth_pad_burned(&self, pad_id: u64) -> bool {
        self.burned_auth_pad_ids.contains(&pad_id)
    }

    /// Crash-safely pop and burn one auth key (`fsync` removal + monotonic burned `pad_id` record
    /// to authenticated `auth_keys.bin` BEFORE emitting any tag), compute the canonical CW-MAC tag,
    /// and volatile-zeroize `(r, s)` immediately on drop (H-05).
    fn sign_and_burn_auth(
        &mut self,
        domain: u64,
        arg1: u64,
        arg2: u64,
        arg3: u64,
    ) -> Result<(u64, String), WalletError> {
        let key = self
            .auth_keys
            .pop_front()
            .ok_or(WalletError::AuthKeysExhausted)?;

        let pad_id = key.pad_id;
        let inserted = self.burned_auth_pad_ids.insert(pad_id);
        // Burn-before-emit: durably remove key AND record burned pad_id BEFORE computing the tag.
        if let Err(err) = save_auth_keys_atomic(
            &Self::auth_keys_path(&self.dir),
            &self.auth_keys,
            &self.burned_auth_pad_ids,
            self.auth_passphrase.as_deref(),
        ) {
            if inserted {
                self.burned_auth_pad_ids.remove(&pad_id);
            }
            self.auth_keys.push_front(key);
            return Err(err);
        }

        let tag = compute_wallet_auth_tag_checked(
            domain,
            self.metadata.account_id,
            arg1,
            arg2,
            arg3,
            pad_id,
            key.r,
            key.s,
        )?;
        // Explicitly drop key now so volatile zeroize_u128 runs on r and s immediately.
        drop(key);

        Ok((pad_id, bytes_to_hex(&tag)))
    }

    /// H-05: Crash-safely burn one auth key and emit a full context-bound Carter-Wegman tag binding
    /// `(domain, chain_id, account_id, arg1, arg2, arg3, fee, nonce, expiry_height, commitment_hash,
    /// pad_id)` so cross-chain replay or fee/expiry/proof mutation is cryptographically rejected.
    #[allow(clippy::too_many_arguments)]
    fn sign_and_burn_auth_bound(
        &mut self,
        domain: u64,
        chain_id: u64,
        arg1: u64,
        arg2: u64,
        arg3: u64,
        fee: u64,
        nonce: u64,
        expiry_height: u64,
        commitment_hash: &[u8; 32],
    ) -> Result<(u64, String), WalletError> {
        let key = self
            .auth_keys
            .pop_front()
            .ok_or(WalletError::AuthKeysExhausted)?;

        let pad_id = key.pad_id;
        let inserted = self.burned_auth_pad_ids.insert(pad_id);
        if let Err(err) = save_auth_keys_atomic(
            &Self::auth_keys_path(&self.dir),
            &self.auth_keys,
            &self.burned_auth_pad_ids,
            self.auth_passphrase.as_deref(),
        ) {
            if inserted {
                self.burned_auth_pad_ids.remove(&pad_id);
            }
            self.auth_keys.push_front(key);
            return Err(err);
        }

        let tag = compute_wallet_auth_tag_bound(
            domain,
            chain_id,
            self.metadata.account_id,
            arg1,
            arg2,
            arg3,
            fee,
            nonce,
            expiry_height,
            commitment_hash,
            pad_id,
            key.r,
            key.s,
        );
        drop(key);
        let tag = tag?;
        Ok((pad_id, bytes_to_hex(&tag)))
    }

    /// H-05: Context-bound Express Lane auth tag binding `(chain_id, recipient, amount, fee, nonce, expiry_height)`.
    pub fn sign_express_auth_bound(
        &mut self,
        chain_id: u64,
        recipient: u32,
        amount: u64,
        fee: u64,
        nonce: u64,
        expiry_height: u64,
    ) -> Result<(u64, String), WalletError> {
        self.sign_and_burn_auth_bound(
            AUTH_DOMAIN_EXPRESS,
            chain_id,
            recipient as u64,
            amount,
            0,
            fee,
            nonce,
            expiry_height,
            &[0u8; 32],
        )
    }

    /// H-05: Context-bound Shielded Lane auth tag binding `(chain_id, bucket, slot, amount, fee, nonce,
    /// expiry_height, proof_commitment)`.
    #[allow(clippy::too_many_arguments)]
    pub fn sign_shielded_auth_bound(
        &mut self,
        chain_id: u64,
        bucket: usize,
        slot: usize,
        amount: u64,
        fee: u64,
        nonce: u64,
        expiry_height: u64,
        proof_commitment: &[u8; 32],
    ) -> Result<(u64, String), WalletError> {
        self.sign_and_burn_auth_bound(
            AUTH_DOMAIN_SHIELDED,
            chain_id,
            bucket as u64,
            slot as u64,
            amount,
            fee,
            nonce,
            expiry_height,
            proof_commitment,
        )
    }

    /// H-05: Context-bound P2P transfer auth tag binding `(chain_id, recipient, amount, fee, nonce, expiry_height)`.
    pub fn sign_p2p_tx_auth_bound(
        &mut self,
        chain_id: u64,
        recipient: u32,
        amount: u64,
        fee: u64,
        nonce: u64,
        expiry_height: u64,
    ) -> Result<(u64, String), WalletError> {
        self.sign_and_burn_auth_bound(
            AUTH_DOMAIN_P2P_TX,
            chain_id,
            recipient as u64,
            amount,
            nonce,
            fee,
            nonce,
            expiry_height,
            &[0u8; 32],
        )
    }

    /// H-14: Context-bound Private Balance query auth tag binding `(chain_id, nonce, expiry_height)`.
    pub fn sign_balance_auth_bound(
        &mut self,
        chain_id: u64,
        nonce: u64,
        expiry_height: u64,
    ) -> Result<(u64, String), WalletError> {
        self.sign_and_burn_auth_bound(
            AUTH_DOMAIN_BALANCE,
            chain_id,
            0,
            0,
            0,
            0,
            nonce,
            expiry_height,
            &[0u8; 32],
        )
    }

    /// H-14: Context-bound key refill auth tag binding `(chain_id, count_or_pad_id, nonce, expiry_height)`.
    pub fn sign_register_auth_bound(
        &mut self,
        chain_id: u64,
        count_or_pad_id: u64,
        nonce: u64,
        expiry_height: u64,
    ) -> Result<(u64, String), WalletError> {
        self.sign_and_burn_auth_bound(
            AUTH_DOMAIN_REGISTER,
            chain_id,
            count_or_pad_id,
            0,
            0,
            0,
            nonce,
            expiry_height,
            &[0u8; 32],
        )
    }

    /// Pop and burn 1 one-time auth key to authenticate an Express Lane transfer
    /// (`AUTH_DOMAIN_EXPRESS = 1`), returning `(pad_id, 32-char lowercase hex tag)`.
    /// Prefer [`Self::sign_express_auth_bound`] for full `(chain_id, fee, nonce, expiry_height)` binding.
    pub fn sign_express_auth(
        &mut self,
        recipient: u32,
        amount: u64,
    ) -> Result<(u64, String), WalletError> {
        self.sign_and_burn_auth(AUTH_DOMAIN_EXPRESS, recipient as u64, amount, 0)
    }

    /// Pop and burn 1 one-time auth key to authenticate a Shielded IT-MPC transfer
    /// (`AUTH_DOMAIN_SHIELDED = 2`), returning `(pad_id, 32-char lowercase hex tag)`.
    pub fn sign_shielded_auth(
        &mut self,
        bucket: usize,
        slot: usize,
        amount: u64,
    ) -> Result<(u64, String), WalletError> {
        self.sign_and_burn_auth(AUTH_DOMAIN_SHIELDED, bucket as u64, slot as u64, amount)
    }

    /// Pop and burn 1 one-time auth key to authenticate a Private Balance query
    /// (`AUTH_DOMAIN_BALANCE = 3`), returning `(pad_id, 32-char lowercase hex tag)`.
    pub fn sign_balance_auth(&mut self) -> Result<(u64, String), WalletError> {
        self.sign_and_burn_auth(AUTH_DOMAIN_BALANCE, 0, 0, 0)
    }

    /// Pop and burn 1 one-time auth key to authenticate a legacy key refill
    /// (`AUTH_DOMAIN_REGISTER = 4`), returning `(pad_id, 32-char lowercase hex tag)`.
    pub fn sign_register_auth(&mut self, count_or_pad_id: u64) -> Result<(u64, String), WalletError> {
        self.sign_and_burn_auth(AUTH_DOMAIN_REGISTER, count_or_pad_id, 0, 0)
    }

    /// Pop and burn 1 one-time auth key to authenticate a P2P transfer
    /// (`AUTH_DOMAIN_P2P_TX = 5`, disjoint from `AUTH_DOMAIN_REGISTER = 4`), returning
    /// `(pad_id, 32-char lowercase hex tag)`.
    pub fn sign_p2p_tx_auth(
        &mut self,
        recipient: u32,
        amount: u64,
        nonce: u64,
    ) -> Result<(u64, String), WalletError> {
        self.sign_and_burn_auth(AUTH_DOMAIN_P2P_TX, recipient as u64, amount, nonce)
    }

    /// Find the lowest common unused `target_page_id` present in EVERY validator pad book without
    /// burning any pages yet (`M-11` / `M-20`: searches upward across misaligned burned holes or
    /// staggered QKD replenishments instead of deadlocking at `max(min_id)`).
    fn find_common_unused_page_id(&self) -> Result<u64, WalletError> {
        if self.pad_books.is_empty() {
            return Err(WalletError::PadExhausted { validator_id: 0 });
        }
        let mut candidate = 0u64;
        loop {
            let mut advanced = false;
            for (v, book) in self.pad_books.iter().enumerate() {
                let next_id = book
                    .next_unused_page_id_from(candidate)
                    .ok_or(WalletError::PadExhausted { validator_id: v })?;
                if next_id > candidate {
                    candidate = next_id;
                    advanced = true;
                }
            }
            if !advanced {
                return Ok(candidate);
            }
        }
    }

    /// Prepare a crash-safe express lane transfer bundle:
    /// 1. Pre-verifies `amount <= local_express_balance` BEFORE popping any pads (M-11).
    /// 2. Aligns a common unused `target_page_id` across ALL validator pad books BEFORE popping (M-11).
    /// 3. Pops `target_page_id` from every validator book (`fsync` WAL + zeroed disk slot BEFORE emit).
    /// 4. Encodes the 32-byte payload `(sender_id, recipient_id, amount, page_id, nonce)` and seals
    ///    a fixed 256-byte OTP + Carter-Wegman MAC frame per validator, wiping key material on drop.
    /// 5. Increments `next_nonce` and `burned_pages` and persists `wallet.meta` atomically.
    pub fn prepare_express_transfer(
        &mut self,
        recipient_id: u32,
        amount: u64,
    ) -> Result<SignedExpressBundle, WalletError> {
        if amount > self.metadata.local_express_balance {
            return Err(WalletError::InsufficientBalance {
                lane: "express",
                required: amount,
                available: self.metadata.local_express_balance,
            });
        }
        let target_page_id = self.find_common_unused_page_id()?;

        let sender_id = self.metadata.account_id;
        let nonce = self.metadata.next_nonce;
        let mut validator_frames = Vec::with_capacity(self.pad_books.len());

        for (v, book) in self.pad_books.iter_mut().enumerate() {
            // Durability FIRST: WalPadBook::pop_page fsyncs the WAL burn record and overwrites
            // the disk slot with zeros + fsync BEFORE returning the PadPage.
            let page = book.pop_page(target_page_id)?;
            let page_id = page.page_id;

            let mut payload =
                encode_express_payload(sender_id, recipient_id, amount, page_id, nonce);
            let sealed = seal_frame_consuming(page, &payload);
            zeroize_slice(&mut payload);

            let (frame, tag) = sealed?;
            validator_frames.push(ValidatorSealedFrame {
                validator_id: v,
                page_id,
                frame,
                tag,
            });
        }

        self.metadata.next_nonce = self.metadata.next_nonce.saturating_add(1);
        self.metadata.burned_pages = self.metadata.burned_pages.saturating_add(1);
        self.metadata.local_express_balance =
            self.metadata.local_express_balance.saturating_sub(amount);
        self.persist_metadata()?;

        Ok(SignedExpressBundle {
            chain_id: 0,
            sender_id,
            recipient_id,
            amount,
            fee: 0,
            page_id: target_page_id,
            nonce,
            expiry_height: 0,
            validator_frames,
        })
    }

    /// H-05 / M-11: Prepare a hardened v2 Express transfer bundle sealing [`ExpressPayloadV2`]
    /// (`chain_id`, `sender_id`, `recipient_id`, `amount`, `fee`, `page_id`, `nonce`, `expiry_height`),
    /// enforcing `amount + fee <= local_express_balance` and aligned `target_page_id` across all
    /// validator pad books before burning any pad.
    pub fn prepare_express_transfer_v2(
        &mut self,
        chain_id: u64,
        recipient_id: u32,
        amount: u64,
        fee: u64,
        expiry_height: u64,
    ) -> Result<SignedExpressBundle, WalletError> {
        let total_cost = amount.checked_add(fee).ok_or(WalletError::InsufficientBalance {
            lane: "express",
            required: u64::MAX,
            available: self.metadata.local_express_balance,
        })?;
        if total_cost > self.metadata.local_express_balance {
            return Err(WalletError::InsufficientBalance {
                lane: "express",
                required: total_cost,
                available: self.metadata.local_express_balance,
            });
        }
        let target_page_id = self.find_common_unused_page_id()?;
        let sender_id = self.metadata.account_id;
        let nonce = self.metadata.next_nonce;
        let mut validator_frames = Vec::with_capacity(self.pad_books.len());

        for (v, book) in self.pad_books.iter_mut().enumerate() {
            let page = book.pop_page(target_page_id)?;
            let page_id = page.page_id;
            let mut payload = ExpressPayloadV2 {
                chain_id,
                sender_id,
                recipient_id,
                amount,
                fee,
                page_id,
                nonce,
                expiry_height,
            }
            .to_bytes();
            let sealed = seal_frame_consuming(page, &payload);
            zeroize_slice(&mut payload);
            let (frame, tag) = sealed?;
            validator_frames.push(ValidatorSealedFrame {
                validator_id: v,
                page_id,
                frame,
                tag,
            });
        }

        self.metadata.next_nonce = self.metadata.next_nonce.saturating_add(1);
        self.metadata.burned_pages = self.metadata.burned_pages.saturating_add(1);
        self.metadata.local_express_balance =
            self.metadata.local_express_balance.saturating_sub(total_cost);
        self.persist_metadata()?;

        Ok(SignedExpressBundle {
            chain_id,
            sender_id,
            recipient_id,
            amount,
            fee,
            page_id: target_page_id,
            nonce,
            expiry_height,
            validator_frames,
        })
    }

    /// Build a 16-bit Shamir-shared range proof and blinded one-hot recipient selector for a
    /// shielded lane transfer using `local_shielded_balance` (fails cleanly on overdraft).
    pub fn prepare_shielded_transfer(
        &mut self,
        recipient_bucket: usize,
        recipient_slot: usize,
        amount: u64,
    ) -> Result<ConfidentialTransferRequest, WalletError> {
        let available = self.metadata.local_shielded_balance;
        if amount > available {
            return Err(WalletError::InsufficientBalance {
                lane: "shielded",
                required: amount,
                available,
            });
        }

        // M-10: Never silently clamp shamir_threshold down to 1 (which emits unblinded plaintext
        // bits!). Strictly require 2 <= shamir_threshold < num_validators.
        let threshold = self.config.shamir_threshold;
        if threshold < 2 || threshold >= self.metadata.num_validators {
            return Err(WalletError::InvalidConfig(format!(
                "shielded transfers require 2 <= shamir_threshold < num_validators (got threshold={threshold}, num_validators={})",
                self.metadata.num_validators
            )));
        }

        let req = ConfidentialTransferRequest::new(
            self.metadata.account_id as usize,
            available as u128,
            recipient_bucket,
            recipient_slot,
            amount as u128,
            self.config.bucket_size,
            self.config.range_bits,
            threshold,
            self.metadata.num_validators,
        )?;

        self.metadata.local_shielded_balance = available - amount;
        self.persist_metadata()?;

        Ok(req)
    }

    /// Production ETSI GS QKD 014 pad replenishment via an authenticated hardware
    /// [`QkdKeyProvider`] (`HIGH-16`).
    ///
    /// Rejects any simulation-only provider (`provider.is_simulation_only() == true`) so
    /// production wallets can never silently substitute local software PRNG pads or desync from
    /// validator KME peers.
    pub fn replenish_pads_via_qkd_provider(
        &mut self,
        provider: &mut dyn QkdKeyProvider,
        validator_peer_ids: &[&str],
        num_pages: usize,
    ) -> Result<usize, WalletError> {
        if provider.is_simulation_only() {
            return Err(WalletError::InvalidConfig(
                "refusing simulation-only QKD provider in production replenishment (HIGH-16): configure an authenticated ETSI GS QKD 014 hardware KME endpoint"
                    .into(),
            ));
        }
        if validator_peer_ids.len() != self.pad_books.len() {
            return Err(WalletError::InvalidConfig(format!(
                "validator_peer_ids len {} != pad_books len {}",
                validator_peer_ids.len(),
                self.pad_books.len()
            )));
        }
        if num_pages == 0 {
            return Ok(0);
        }
        for (book, &peer_id) in self.pad_books.iter_mut().zip(validator_peer_ids.iter()) {
            let start_id = book.next_page_id();
            let mut new_pages = Vec::with_capacity(num_pages);
            for i in 0..num_pages {
                // L-11: Wrap QKD key material in ZeroizeBytes so early error paths wipe RAM.
                let enc_key_guard =
                    crate::ct_hardening::ZeroizeBytes::new(provider.get_key(peer_id, FRAME_BYTES)?);
                if enc_key_guard.as_slice().len() != FRAME_BYTES {
                    return Err(WalletError::InvalidConfig(format!(
                        "QKD provider returned {} enc_key bytes (expected {FRAME_BYTES})",
                        enc_key_guard.as_slice().len()
                    )));
                }
                let mut mac_r = 0u128;
                for _ in 0..16 {
                    let cand = provider.get_field_element(peer_id)?;
                    if cand != 0 {
                        mac_r = cand;
                        break;
                    }
                }
                if mac_r == 0 {
                    zeroize_u128(&mut mac_r);
                    return Err(WalletError::InvalidConfig(
                        "QKD provider failed to deliver non-zero mac_r".into(),
                    ));
                }
                let mut mac_s = match provider.get_field_element(peer_id) {
                    Ok(v) => v,
                    Err(e) => {
                        zeroize_u128(&mut mac_r);
                        return Err(e.into());
                    }
                };
                let page_id = match start_id.checked_add(i as u64) {
                    Some(id) => id,
                    None => {
                        zeroize_u128(&mut mac_r);
                        zeroize_u128(&mut mac_s);
                        return Err(WalletError::InvalidConfig("page_id overflow".into()));
                    }
                };
                let mut enc_key_owned = Vec::with_capacity(FRAME_BYTES);
                enc_key_owned.extend_from_slice(enc_key_guard.as_slice());
                drop(enc_key_guard);
                let page_res = PadPage::from_raw_checked(page_id, enc_key_owned, mac_r, mac_s);
                zeroize_u128(&mut mac_r);
                zeroize_u128(&mut mac_s);
                new_pages.push(page_res?);
            }
            book.append_pages(new_pages)?;
        }
        Ok(num_pages)
    }

    /// Production fail-closed QKD replenishment entrypoint (`HIGH-16`).
    ///
    /// Local software-simulated `Bb84Channel::default_channel()` is strictly forbidden in
    /// production because it provides zero physical QKD security and discards peer validator
    /// pads. Call [`Self::replenish_pads_via_qkd_provider`] with a real ETSI GS QKD 014
    /// hardware KME client (or [`Self::replenish_pads_via_qkd_simulated`] in test/sim builds).
    pub fn replenish_pads_via_qkd(&mut self, _num_pages: usize) -> Result<usize, WalletError> {
        Err(WalletError::InvalidConfig(
            "production replenish_pads_via_qkd failed closed (HIGH-16): software-simulated local BB84 is disabled; use replenish_pads_via_qkd_provider with a real ETSI GS QKD 014 KME endpoint"
                .into(),
        ))
    }

    /// Explicitly test/simulation-only BB84 QKD replenishment (`HIGH-16`), returning BOTH the
    /// number of pages appended locally AND the synchronized per-validator peer `PadPage`s
    /// (instead of discarding `bob_key`). Unavailable in `mainnet` builds.
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub fn replenish_pads_via_qkd_simulated(
        &mut self,
        num_pages: usize,
    ) -> Result<(usize, Vec<Vec<PadPage>>), WalletError> {
        if num_pages == 0 {
            return Ok((0, (0..self.pad_books.len()).map(|_| Vec::new()).collect()));
        }

        const MAC_BYTES_PER_PAGE: usize = 32; // 16 bytes for mac_r + 16 bytes for mac_s
        let bytes_per_page = FRAME_BYTES + MAC_BYTES_PER_PAGE;
        let total_bytes = num_pages
            .checked_mul(bytes_per_page)
            .ok_or_else(|| WalletError::InvalidConfig("QKD page count overflow".into()))?;

        let mut channel = Bb84Channel::default_channel();
        let mut peer_validator_pages = Vec::with_capacity(self.pad_books.len());

        for book in &mut self.pad_books {
            let mut ex = channel.exchange_key(total_bytes)?;
            let start_id = book.next_page_id();
            let mut new_pages = Vec::with_capacity(num_pages);
            let mut peer_pages = Vec::with_capacity(num_pages);

            let build_res: Result<(), WalletError> = (|| {
                for i in 0..num_pages {
                    let base = i * bytes_per_page;
                    let enc_end = base + FRAME_BYTES;
                    let r_end = enc_end + 16;
                    let s_end = r_end + 16;

                    let enc_key_a = ex.alice_key[base..enc_end].to_vec();
                    let enc_key_b = ex.bob_key[base..enc_end].to_vec();
                    let mac_r = qkd_field_elem_from_slice(
                        &ex.alice_key[enc_end..r_end],
                        &mut channel,
                        true,
                    )?;
                    let mac_s = qkd_field_elem_from_slice(
                        &ex.alice_key[r_end..s_end],
                        &mut channel,
                        false,
                    )?;

                    let page_id = start_id
                        .checked_add(i as u64)
                        .ok_or_else(|| WalletError::InvalidConfig("page_id overflow".into()))?;
                    new_pages.push(PadPage::from_raw_checked(page_id, enc_key_a, mac_r, mac_s)?);
                    peer_pages.push(PadPage::from_raw_checked(page_id, enc_key_b, mac_r, mac_s)?);
                }
                Ok(())
            })();

            // Zeroize transient QKD key buffers immediately regardless of outcome.
            zeroize_slice(&mut ex.alice_key);
            zeroize_slice(&mut ex.bob_key);
            build_res?;

            book.append_pages(new_pages)?;
            peer_validator_pages.push(peer_pages);
        }

        Ok((num_pages, peer_validator_pages))
    }

    /// Update cached express and shielded balances and persist `wallet.meta` atomically.
    pub fn sync_balances(&mut self, express: u64, shielded: u64) -> Result<(), WalletError> {
        self.metadata.local_express_balance = express;
        self.metadata.local_shielded_balance = shielded;
        self.persist_metadata()
    }

    /// Update the configured node RPC URL and persist `wallet.meta` atomically.
    pub fn set_node_url(&mut self, node_url: &str) -> Result<(), WalletError> {
        let trimmed = node_url.trim();
        if trimmed.is_empty() {
            return Err(WalletError::InvalidConfig(
                "node_url must not be empty".into(),
            ));
        }
        validate_single_line("node_url", trimmed)?;
        self.metadata.node_url = trimmed.to_string();
        self.persist_metadata()
    }

    /// Render a crisp, human-readable CLI status summary for this wallet.
    pub fn status_report(&self) -> String {
        let m = &self.metadata;
        let remaining = self.remaining_pages();
        let per_val: Vec<String> = self
            .pad_books
            .iter()
            .enumerate()
            .map(|(v, b)| format!("V{v}:{}", b.remaining()))
            .collect();

        format!(
            "Vernam (VRNM) Wallet Status\n\
             ----------------------------------------\n\
             Name             : {}\n\
             Account ID       : {} (bucket {}, slot {})\n\
             Wallet Dir       : {}\n\
             Node URL         : {}\n\
             Express Balance  : {} VRNM (cached)\n\
             Shielded Balance : {} VRNM (cached)\n\
             Validators       : {}\n\
             Remaining Pads   : {} min [{}]\n\
             Auth Keys        : {}\n\
             Burned Pages     : {}\n\
             Next Nonce       : {}\n",
            m.name,
            m.account_id,
            m.bucket_id,
            m.slot_in_bucket,
            self.dir.display(),
            m.node_url,
            m.local_express_balance,
            m.local_shielded_balance,
            m.num_validators,
            remaining,
            per_val.join(", "),
            self.auth_keys.len(),
            m.burned_pages,
            m.next_nonce,
        )
    }

    fn persist_metadata(&self) -> Result<(), WalletError> {
        self.metadata
            .save_atomic_authenticated(&Self::metadata_path(&self.dir), self.meta_mac_key.as_ref())
    }
}

/// Convert a 16-byte QKD slice into a uniform element in `[0, PRIME_P)` (or `(0, PRIME_P)` when
/// `require_nonzero` is true, e.g. Carter-Wegman key `mac_r`, closing M-11) with zero modulo bias.
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
fn qkd_field_elem_from_slice(
    bytes: &[u8],
    channel: &mut Bb84Channel,
    require_nonzero: bool,
) -> Result<u128, WalletError> {
    let mut arr = [0u8; 16];
    arr.copy_from_slice(bytes);
    let candidate = u128::from_le_bytes(arr) & PRIME_P;
    zeroize_slice(&mut arr);
    if candidate < PRIME_P && (!require_nonzero || candidate != 0) {
        return Ok(candidate);
    }

    // Rejection fallback: draw fresh 16 bytes from BB84 until in valid canonical range.
    loop {
        let mut ex = channel.exchange_key(16)?;
        let mut retry = [0u8; 16];
        retry.copy_from_slice(&ex.alice_key[..16]);
        zeroize_slice(&mut ex.alice_key);
        zeroize_slice(&mut ex.bob_key);
        let v = u128::from_le_bytes(retry) & PRIME_P;
        zeroize_slice(&mut retry);
        if v < PRIME_P && (!require_nonzero || v != 0) {
            return Ok(v);
        }
    }
}

// ============================================================================
// Zero-Dependency HTTP/1.1 RPC Client (`WalletRpcClient`)
// ============================================================================

/// Zero-dependency HTTP/1.1 JSON RPC client over `std::net::TcpStream`.
#[derive(Debug, Clone)]
pub struct WalletRpcClient {
    host: String,
    port: u16,
    base_path: String,
    timeout: Duration,
}

impl WalletRpcClient {
    /// Parse `http://host:port` (or `host:port`) with the default 5-second timeout.
    pub fn new(node_url: &str) -> Result<Self, WalletError> {
        Self::with_timeout(node_url, DEFAULT_RPC_TIMEOUT)
    }

    /// Parse `http://host:port` (or `host:port`) with a custom connect/read/write timeout.
    pub fn with_timeout(node_url: &str, timeout: Duration) -> Result<Self, WalletError> {
        let (host, port, base_path) = parse_http_endpoint(node_url)?;
        Ok(Self {
            host,
            port,
            base_path,
            timeout,
        })
    }

    /// Target host string (without port).
    pub fn host(&self) -> &str {
        &self.host
    }

    /// Target TCP port.
    pub fn port(&self) -> u16 {
        self.port
    }

    /// Configured I/O timeout.
    pub fn timeout(&self) -> Duration {
        self.timeout
    }

    /// `GET /health`
    pub fn health(&self) -> Result<String, WalletError> {
        self.request("GET", "/health", None)
    }

    /// `GET /status`
    pub fn status(&self) -> Result<String, WalletError> {
        self.request("GET", "/status", None)
    }

    /// `POST /faucet`
    pub fn faucet(
        &self,
        account_id: u32,
        express_amount: u64,
        shielded_amount: u64,
    ) -> Result<String, WalletError> {
        let body = format!(
            "{{\"account_id\":{account_id},\"express_amount\":{express_amount},\"shielded_amount\":{shielded_amount}}}"
        );
        self.request("POST", "/faucet", Some(&body))
    }

    /// `GET /balance/<id>`
    pub fn get_balance(&self, account_id: u32) -> Result<String, WalletError> {
        self.request("GET", &format!("/balance/{account_id}"), None)
    }

    /// `POST /tx/express` (legacy plaintext HTTP; loopback-only enforced, `MED-09`).
    #[allow(clippy::too_many_arguments)]
    pub fn send_express(
        &self,
        sender: u32,
        recipient: u32,
        amount: u64,
        page_id: u64,
        nonce: u64,
        frame_hex: &str,
        tag_hex: &str,
    ) -> Result<String, WalletError> {
        let escaped_frame = escape_json_str(frame_hex);
        let escaped_tag = escape_json_str(tag_hex);
        let body = format!(
            "{{\"sender\":{sender},\"recipient\":{recipient},\"amount\":{amount},\"page_id\":{page_id},\"nonce\":{nonce},\"frame_hex\":\"{escaped_frame}\",\"tag_hex\":\"{escaped_tag}\"}}"
        );
        self.request_with_loopback_check("POST", "/tx/express", Some(&body), true)
    }

    /// `POST /tx/shielded` (legacy plaintext route; strictly restricted to loopback `http://`
    /// so shielded amounts and recipient slots can NEVER leak over non-loopback links, `H-14`).
    pub fn send_shielded(
        &self,
        sender: u32,
        recipient_bucket: usize,
        recipient_slot: usize,
        amount: u64,
    ) -> Result<String, WalletError> {
        let body = format!(
            "{{\"sender\":{sender},\"recipient_bucket\":{recipient_bucket},\"recipient_slot\":{recipient_slot},\"amount\":{amount}}}"
        );
        self.request_with_loopback_check("POST", "/tx/shielded", Some(&body), true)
    }

    /// `POST /account/register` - provision `count` fresh one-time Carter-Wegman auth keys for `account_id`.
    ///
    /// Refuses plaintext `http://` transmission to non-loopback hosts (H-12).
    pub fn register_account_auth(
        &self,
        account_id: u32,
        count: usize,
    ) -> Result<String, WalletError> {
        let body = format!("{{\"account_id\":{account_id},\"count\":{count}}}");
        self.request_with_loopback_check("POST", "/account/register", Some(&body), true)
    }

    /// `POST /tx/express` with mandatory one-time Carter-Wegman authentication (`auth_pad_id`, `auth_tag`).
    /// Strictly enforces loopback-only transport (`MED-09`) so legacy CW-MAC auth tags never traverse
    /// non-loopback plaintext HTTP.
    pub fn send_express_authenticated(
        &self,
        sender: u32,
        recipient: u32,
        amount: u64,
        auth_pad_id: u64,
        auth_tag_hex: &str,
    ) -> Result<String, WalletError> {
        let escaped_tag = escape_json_str(auth_tag_hex);
        let body = format!(
            "{{\"sender\":{sender},\"recipient\":{recipient},\"amount\":{amount},\"auth_pad_id\":{auth_pad_id},\"auth_tag\":\"{escaped_tag}\",\"auth_tag_hex\":\"{escaped_tag}\"}}"
        );
        self.request_with_loopback_check("POST", "/tx/express", Some(&body), true)
    }

    /// H-14 / MED-09: Context-bound `POST /tx/express` binding `(chain_id, fee, nonce, expiry_height)`
    /// with a bound Carter-Wegman tag from [`VernamWallet::sign_express_auth_bound`].
    /// Strictly enforces loopback-only transport over plaintext HTTP.
    #[allow(clippy::too_many_arguments)]
    pub fn send_express_bound(
        &self,
        chain_id: u64,
        sender: u32,
        recipient: u32,
        amount: u64,
        fee: u64,
        nonce: u64,
        expiry_height: u64,
        auth_pad_id: u64,
        auth_tag_hex: &str,
    ) -> Result<String, WalletError> {
        let escaped_tag = escape_json_str(auth_tag_hex);
        let body = format!(
            "{{\"chain_id\":{chain_id},\"sender\":{sender},\"recipient\":{recipient},\"amount\":{amount},\"fee\":{fee},\"nonce\":{nonce},\"expiry_height\":{expiry_height},\"auth_pad_id\":{auth_pad_id},\"auth_tag\":\"{escaped_tag}\",\"auth_tag_hex\":\"{escaped_tag}\"}}"
        );
        self.request_with_loopback_check("POST", "/tx/express", Some(&body), true)
    }

    /// MED-09: Context-bound `POST /tx/express` transmitting the full sealed validator OTP frames
    /// (`validator_frames`) and `frames_digest` alongside `(chain_id, fee, nonce, expiry_height,
    /// auth_pad_id, auth_tag)` over loopback-checked HTTP so sealed OTP frames are never discarded.
    pub fn send_express_bound_with_frames(
        &self,
        bundle: &SignedExpressBundle,
        frames_digest_hex: &str,
        auth_pad_id: u64,
        auth_tag_hex: &str,
    ) -> Result<String, WalletError> {
        let escaped_tag = escape_json_str(auth_tag_hex);
        let escaped_digest = escape_json_str(frames_digest_hex);
        let mut frames_json = String::from("[");
        for (i, vf) in bundle.validator_frames.iter().enumerate() {
            if i > 0 {
                frames_json.push(',');
            }
            frames_json.push_str(&format!(
                "{{\"validator_id\":{},\"page_id\":{},\"frame_hex\":\"{}\",\"tag_hex\":\"{}\"}}",
                vf.validator_id,
                vf.page_id,
                bytes_to_hex(&vf.frame),
                bytes_to_hex(&vf.tag),
            ));
        }
        frames_json.push(']');
        let body = format!(
            "{{\"chain_id\":{},\"sender\":{},\"recipient\":{},\"amount\":{},\"fee\":{},\"nonce\":{},\"expiry_height\":{},\"page_id\":{},\"frames_digest\":\"{}\",\"validator_frames\":{},\"auth_pad_id\":{},\"auth_tag\":\"{}\",\"auth_tag_hex\":\"{}\"}}",
            bundle.chain_id,
            bundle.sender_id,
            bundle.recipient_id,
            bundle.amount,
            bundle.fee,
            bundle.nonce,
            bundle.expiry_height,
            bundle.page_id,
            escaped_digest,
            frames_json,
            auth_pad_id,
            escaped_tag,
            escaped_tag,
        );
        self.request_with_loopback_check("POST", "/tx/express", Some(&body), true)
    }

    /// `POST /tx/shielded` with mandatory one-time Carter-Wegman authentication (`auth_pad_id`, `auth_tag`).
    /// Strictly enforces loopback-only transport (`H-14`) so plaintext shielded fields never leave localhost.
    pub fn send_shielded_authenticated(
        &self,
        sender: u32,
        recipient_bucket: usize,
        recipient_slot: usize,
        amount: u64,
        auth_pad_id: u64,
        auth_tag_hex: &str,
    ) -> Result<String, WalletError> {
        let escaped_tag = escape_json_str(auth_tag_hex);
        let body = format!(
            "{{\"sender\":{sender},\"recipient_bucket\":{recipient_bucket},\"recipient_slot\":{recipient_slot},\"amount\":{amount},\"auth_pad_id\":{auth_pad_id},\"auth_tag\":\"{escaped_tag}\",\"auth_tag_hex\":\"{escaped_tag}\"}}"
        );
        self.request_with_loopback_check("POST", "/tx/shielded", Some(&body), true)
    }

    /// H-14: Privacy-preserving context-bound `POST /tx/shielded` transmitting ONLY the blinded
    /// `proof_commitment_hex` plus `(chain_id, fee, nonce, expiry_height, auth_pad_id, auth_tag)`
    /// (zero plaintext shielded amount or recipient slot on the wire).
    #[allow(clippy::too_many_arguments)]
    pub fn send_shielded_bound(
        &self,
        chain_id: u64,
        sender: u32,
        proof_commitment_hex: &str,
        fee: u64,
        nonce: u64,
        expiry_height: u64,
        auth_pad_id: u64,
        auth_tag_hex: &str,
    ) -> Result<String, WalletError> {
        let escaped_comm = escape_json_str(proof_commitment_hex);
        let escaped_tag = escape_json_str(auth_tag_hex);
        let body = format!(
            "{{\"chain_id\":{chain_id},\"sender\":{sender},\"proof_commitment\":\"{escaped_comm}\",\"fee\":{fee},\"nonce\":{nonce},\"expiry_height\":{expiry_height},\"auth_pad_id\":{auth_pad_id},\"auth_tag\":\"{escaped_tag}\",\"auth_tag_hex\":\"{escaped_tag}\"}}"
        );
        self.request_with_loopback_check("POST", "/tx/shielded", Some(&body), true)
    }

    /// `POST /balance/private` - authenticated private shielded balance query (`AUTH_DOMAIN_BALANCE = 3`).
    /// Strictly enforces loopback-only transport (`H-14`) so private balances never traverse plaintext remote HTTP.
    pub fn get_private_balance(
        &self,
        account_id: u32,
        auth_pad_id: u64,
        auth_tag_hex: &str,
    ) -> Result<String, WalletError> {
        let escaped_tag = escape_json_str(auth_tag_hex);
        let body = format!(
            "{{\"account_id\":{account_id},\"auth_pad_id\":{auth_pad_id},\"auth_tag\":\"{escaped_tag}\",\"auth_tag_hex\":\"{escaped_tag}\"}}"
        );
        self.request_with_loopback_check("POST", "/balance/private", Some(&body), true)
    }

    /// H-14: Context-bound private balance query enforcing loopback-only transport.
    pub fn get_private_balance_bound(
        &self,
        chain_id: u64,
        account_id: u32,
        nonce: u64,
        expiry_height: u64,
        auth_pad_id: u64,
        auth_tag_hex: &str,
    ) -> Result<String, WalletError> {
        let escaped_tag = escape_json_str(auth_tag_hex);
        let body = format!(
            "{{\"chain_id\":{chain_id},\"account_id\":{account_id},\"nonce\":{nonce},\"expiry_height\":{expiry_height},\"auth_pad_id\":{auth_pad_id},\"auth_tag\":\"{escaped_tag}\",\"auth_tag_hex\":\"{escaped_tag}\"}}"
        );
        self.request_with_loopback_check("POST", "/balance/private", Some(&body), true)
    }

    /// `POST /tx/signed` - broadcast a self-authenticating offline-signed [`SignedTx`]
    /// (`AuthTier::ItUss`, `AuthTier::OtsHash`, or `AuthTier::HybridDual`) through any untrusted node.
    pub fn submit_signed_tx(&self, signed: &SignedTx) -> Result<String, WalletError> {
        let hex = bytes_to_hex(&signed.to_bytes());
        let tx_hash_hex = bytes_to_hex(&signed.tx_hash());
        let body = format!(
            "{{\"auth_tier\":{},\"tx_hash\":\"{}\",\"signed_tx_hex\":\"{}\"}}",
            signed.auth_tier().to_u8(),
            tx_hash_hex,
            hex
        );
        self.request("POST", "/tx/signed", Some(&body))
    }

    /// `GET /account/<bech32m_addr>` - query public balance, nonce, and `min_unused_leaf` high-water
    /// mark for a deterministic offline [`VernamAddress`] without holding any spend secret.
    pub fn get_account_state(
        &self,
        address: &VernamAddress,
        network: Network,
    ) -> Result<String, WalletError> {
        let encoded = address.to_bech32m(network);
        self.request("GET", &format!("/account/{encoded}"), None)
    }

    /// `POST /uss/share` - deliver ONE verifier's independent Pure-IT [`UssVerifierShare`] directly
    /// pairwise to that specific validator, authenticated by the account owner's OTS signature
    /// (`owner_pubkey` + `owner_sig` over `uss_share_enrollment_message`).
    ///
    /// NEVER send this through a multi-broadcast relay or shared RPC gateway!
    /// Refuses plaintext `http://` transmission to non-loopback hosts (H-12).
    pub fn submit_uss_verifier_share(
        &self,
        account: &VernamAddress,
        share: &UssVerifierShare,
        owner_pubkey: &OtsPublicKey,
        owner_sig: &OtsSignature,
    ) -> Result<String, WalletError> {
        let acct_hex = account.to_hex();
        let share_bytes = crate::ct_hardening::ZeroizeBuf::new(share.to_bytes());
        let share_hex = crate::ct_hardening::ZeroizeBytes::new(
            bytes_to_hex(share_bytes.as_bytes()).into_bytes(),
        );
        let pk_hex = bytes_to_hex(&owner_pubkey.to_bytes());
        let sig_hex = bytes_to_hex(&owner_sig.to_bytes());
        let share_hex_str = std::str::from_utf8(share_hex.as_slice()).unwrap_or("");
        let body = crate::ct_hardening::ZeroizeBytes::new(
            format!(
                "{{\"account_hex\":\"{}\",\"verifier_x\":{},\"slot_id\":{},\"share_hex\":\"{}\",\"owner_pubkey_hex\":\"{}\",\"owner_sig_hex\":\"{}\"}}",
                acct_hex, share.verifier_x, share.slot_id, share_hex_str, pk_hex, sig_hex
            )
            .into_bytes(),
        );
        let body_str = std::str::from_utf8(body.as_slice()).unwrap_or("");
        self.request_with_loopback_check("POST", "/uss/share", Some(body_str), true)
    }

    /// `POST /pop/commit` - submit a Proof-of-Pad (PoP) miner commitment to receive a challenge.
    pub fn pop_commit(&self, commit_json: &str) -> Result<String, WalletError> {
        self.request("POST", "/pop/commit", Some(commit_json))
    }

    /// `POST /pop/submit` - submit a Proof-of-Pad (PoP) challenge response proof.
    pub fn pop_submit(&self, submit_json: &str) -> Result<String, WalletError> {
        self.request("POST", "/pop/submit", Some(submit_json))
    }

    /// `POST /epoch/refresh`
    pub fn trigger_pss_refresh(&self) -> Result<String, WalletError> {
        self.request("POST", "/epoch/refresh", Some("{}"))
    }

    /// `POST /pop/mine` - trigger a verified Proof-of-Pad (PoP) entropy & Beaver-triple audit epoch.
    pub fn mine_pop_epoch(&self) -> Result<String, WalletError> {
        self.request("POST", "/pop/mine", Some("{}"))
    }

    /// `GET /p2p/peers` - auto-discover all active peer node addresses from a single seed node.
    pub fn discover_peers(&self) -> Result<Vec<String>, WalletError> {
        let raw = self.request("GET", "/p2p/peers", None)?;
        Ok(extract_peer_addrs_from_json(&raw))
    }

    /// Query `GET /status` with automatic bounded peer failover across discovered P2P nodes (`H-11`, `M-13`).
    pub fn status_with_failover(&self) -> Result<(String, String), WalletError> {
        if let Ok(body) = self.status() {
            return Ok((format!("http://{}:{}", self.host, self.port), body));
        }
        // M-13: Never trust `"localhost"` pre-DNS resolution; verify post-DNS loopback!
        let seed_is_loopback = resolve_seed_is_loopback(&self.host, self.port);
        let per_peer_timeout = self.timeout.min(Duration::from_secs(2));
        if let Ok(peers) = self.discover_peers() {
            for peer in peers.into_iter().take(8) {
                // H-11: Reject discovered peers with query strings, fragments, or non-empty paths!
                if peer.contains('?') || peer.contains('#') {
                    continue;
                }
                let Ok((peer_host, peer_port, peer_base_path)) = parse_http_endpoint(&peer) else {
                    continue;
                };
                if !peer_base_path.is_empty() {
                    continue;
                }
                // H-11 / M-13: Resolve ONCE and pin the validated SocketAddr (zero DNS-rebinding TOCTOU).
                // Even for loopback-tunneled seeds, NEVER allow IMDS (169.254.169.254), RFC1918 LAN,
                // CGNAT, 0.0.0.0/8, link-local, or ULA targets -- only loopback or public IPs!
                let pinned_addr = if seed_is_loopback {
                    let Some(sa) = resolve_safe_loopback_seed_failover_target(&peer_host, peer_port)
                    else {
                        continue;
                    };
                    sa
                } else {
                    let Some(sa) = resolve_safe_remote_failover_target(&peer_host, peer_port) else {
                        continue;
                    };
                    sa
                };
                let client = WalletRpcClient {
                    host: peer_host,
                    port: peer_port,
                    base_path: String::new(),
                    timeout: per_peer_timeout,
                };
                if let Ok(body) = client.request_to_resolved_addr(pinned_addr, "GET", "/status", None)
                {
                    return Ok((peer, body));
                }
            }
        }
        self.status()
            .map(|body| (format!("http://{}:{}", self.host, self.port), body))
    }

    /// Perform a raw HTTP/1.1 request over `TcpStream` with `Connection: close`.
    fn request(
        &self,
        method: &str,
        path: &str,
        json_body: Option<&str>,
    ) -> Result<String, WalletError> {
        self.request_with_loopback_check(method, path, json_body, false)
    }

    /// Perform a raw HTTP/1.1 request, enforcing POST-DNS resolution `sock_addr.ip().is_loopback()`
    /// when `require_loopback` is true (closing M-10 pre-resolution `"localhost"` bypass).
    fn request_with_loopback_check(
        &self,
        method: &str,
        path: &str,
        json_body: Option<&str>,
        require_loopback: bool,
    ) -> Result<String, WalletError> {
        let addr_host = if self.host.contains(':') && !self.host.starts_with('[') {
            format!("[{}]:{}", self.host, self.port)
        } else {
            format!("{}:{}", self.host, self.port)
        };

        if require_loopback && !is_loopback_host(&self.host) {
            // If host is a non-loopback literal IP or non-localhost hostname, fail immediately
            // before any DNS lookup; for "localhost" we STILL verify post-resolution IP below!
            if !self.host.eq_ignore_ascii_case("localhost") {
                return Err(WalletError::InvalidConfig(format!(
                    "refusing to transmit secrets over plaintext http:// to remote host '{}'; use a loopback TLS/QKD/OTP tunnel",
                    self.host
                )));
            }
        }

        let addrs: Vec<std::net::SocketAddr> = addr_host
            .to_socket_addrs()
            .map_err(|e| WalletError::RpcError(format!("failed to resolve '{addr_host}': {e}")))?
            .collect();
        let sock_addr = *addrs.first().ok_or_else(|| {
            WalletError::RpcError(format!("no addresses resolved for '{addr_host}'"))
        })?;
        if require_loopback && !addrs.iter().all(|a| a.ip().is_loopback()) {
            return Err(WalletError::InvalidConfig(format!(
                "refusing plaintext secret transmission: resolved address '{}' for '{}' is not loopback",
                sock_addr.ip(),
                self.host
            )));
        }
        self.request_to_resolved_addr(sock_addr, method, path, json_body)
    }

    /// Execute an HTTP/1.1 request directly against an already-resolved and validated `SocketAddr`
    /// (`H-11`: eliminates second-lookup DNS-rebinding TOCTOU).
    fn request_to_resolved_addr(
        &self,
        sock_addr: std::net::SocketAddr,
        method: &str,
        path: &str,
        json_body: Option<&str>,
    ) -> Result<String, WalletError> {
        let mut stream = TcpStream::connect_timeout(&sock_addr, self.timeout).map_err(|e| {
            WalletError::RpcError(format!("failed to connect to {sock_addr}: {e}"))
        })?;
        stream.set_read_timeout(Some(self.timeout))?;
        stream.set_write_timeout(Some(self.timeout))?;

        let full_path = if self.base_path.is_empty() {
            path.to_string()
        } else {
            format!("{}{}", self.base_path, path)
        };

        let host_header = if self.host.contains(':') && !self.host.starts_with('[') {
            format!("[{}]:{}", self.host, self.port)
        } else {
            format!("{}:{}", self.host, self.port)
        };

        let req = crate::ct_hardening::ZeroizeBytes::new(
            match json_body {
                Some(body) => format!(
                    "{method} {full_path} HTTP/1.1\r\n\
                     Host: {host_header}\r\n\
                     User-Agent: vernam-wallet/0.2\r\n\
                     Accept: application/json\r\n\
                     Content-Type: application/json\r\n\
                     Content-Length: {}\r\n\
                     Connection: close\r\n\
                     \r\n\
                     {body}",
                    body.len()
                ),
                None => format!(
                    "{method} {full_path} HTTP/1.1\r\n\
                     Host: {host_header}\r\n\
                     User-Agent: vernam-wallet/0.2\r\n\
                     Accept: application/json\r\n\
                     Connection: close\r\n\
                     \r\n"
                ),
            }
            .into_bytes(),
        );

        stream.write_all(req.as_slice())?;
        stream.flush()?;
        drop(req);

        let deadline = Instant::now() + self.timeout;
        let mut raw_resp = crate::ct_hardening::ZeroizeBytes::with_capacity(4096);
        let mut buf = crate::ct_hardening::ZeroizeBuf::new([0u8; 4096]);
        loop {
            let Some(remaining) = deadline.checked_duration_since(Instant::now()) else {
                return Err(WalletError::RpcError(
                    "HTTP response read deadline exceeded".into(),
                ));
            };
            if remaining.is_zero() {
                return Err(WalletError::RpcError(
                    "HTTP response read deadline exceeded".into(),
                ));
            }
            let _ = stream.set_read_timeout(Some(remaining));
            let n = stream.read(buf.as_mut_bytes())?;
            if n == 0 {
                break;
            }
            if raw_resp.as_slice().len().saturating_add(n) > MAX_RPC_RESPONSE_BYTES {
                return Err(WalletError::RpcError(format!(
                    "HTTP response exceeded maximum size ({MAX_RPC_RESPONSE_BYTES} bytes)"
                )));
            }
            raw_resp.extend_from_slice(&buf.as_bytes()[..n]);
        }

        parse_http_response(raw_resp.as_slice())
    }
}

fn parse_http_endpoint(raw_url: &str) -> Result<(String, u16, String), WalletError> {
    if raw_url.chars().any(|c| c.is_control()) {
        return Err(WalletError::InvalidConfig(
            "node URL must not contain CR/LF or control characters".into(),
        ));
    }
    let trimmed = raw_url.trim();
    if trimmed.is_empty() {
        return Err(WalletError::InvalidConfig("empty node URL".into()));
    }
    if trimmed.chars().any(|c| c.is_whitespace() || c.is_control()) {
        return Err(WalletError::InvalidConfig(
            "node URL must not contain whitespace or control characters".into(),
        ));
    }

    let without_scheme = if let Some(rest) = trimmed.strip_prefix("http://") {
        rest
    } else if trimmed.contains("://") {
        return Err(WalletError::InvalidConfig(format!(
            "unsupported URL scheme in '{trimmed}' (only http:// is supported)"
        )));
    } else {
        trimmed
    };

    let (authority, base_path) = match without_scheme.find('/') {
        Some(idx) => {
            let p = without_scheme[idx..].trim_end_matches('/');
            (&without_scheme[..idx], p.to_string())
        }
        None => (without_scheme, String::new()),
    };

    if authority.is_empty() {
        return Err(WalletError::InvalidConfig(format!(
            "missing host in node URL '{trimmed}'"
        )));
    }

    // Handle IPv6 bracketed form `[::1]:8080` or `[::1]`
    let (host, port) = if let Some(rest) = authority.strip_prefix('[') {
        let Some(end_bracket) = rest.find(']') else {
            return Err(WalletError::InvalidConfig(format!(
                "unclosed IPv6 bracket in '{trimmed}'"
            )));
        };
        let host = &rest[..end_bracket];
        let after = &rest[end_bracket + 1..];
        let port = if after.is_empty() {
            80u16
        } else if let Some(port_str) = after.strip_prefix(':') {
            port_str.parse::<u16>().map_err(|_| {
                WalletError::InvalidConfig(format!("invalid port '{port_str}' in '{trimmed}'"))
            })?
        } else {
            return Err(WalletError::InvalidConfig(format!(
                "invalid authority '{authority}'"
            )));
        };
        (host.to_string(), port)
    } else if let Some((h, p)) = authority.rsplit_once(':') {
        if h.is_empty() {
            return Err(WalletError::InvalidConfig(format!(
                "missing host before port in '{trimmed}'"
            )));
        }
        let port = p.parse::<u16>().map_err(|_| {
            WalletError::InvalidConfig(format!("invalid port '{p}' in '{trimmed}'"))
        })?;
        (h.to_string(), port)
    } else {
        (authority.to_string(), 80u16)
    };

    if host.is_empty() {
        return Err(WalletError::InvalidConfig(format!(
            "empty host in '{trimmed}'"
        )));
    }

    Ok((host, port, base_path))
}

fn is_loopback_host(host: &str) -> bool {
    // M-10: Never blindly trust `"localhost"` pre-resolution; only literal loopback IPs pass
    // static host checks, while `"localhost"` must ALSO pass post-DNS `ip().is_loopback()`!
    host.parse::<std::net::IpAddr>()
        .is_ok_and(|ip| ip.is_loopback())
}

fn parse_http_response(raw: &[u8]) -> Result<String, WalletError> {
    let (header_bytes, body_bytes) = if let Some(pos) = find_subslice(raw, b"\r\n\r\n") {
        (&raw[..pos], &raw[pos + 4..])
    } else if let Some(pos) = find_subslice(raw, b"\n\n") {
        (&raw[..pos], &raw[pos + 2..])
    } else {
        return Err(WalletError::RpcError(
            "malformed HTTP response: missing header/body delimiter".into(),
        ));
    };

    if header_bytes.len() > MAX_RPC_HEADER_BYTES {
        return Err(WalletError::RpcError(
            "HTTP response headers exceed maximum allowed size".into(),
        ));
    }
    if header_bytes.contains(&0) {
        return Err(WalletError::RpcError(
            "HTTP response headers contain NUL byte".into(),
        ));
    }

    let header_str = std::str::from_utf8(header_bytes)
        .map_err(|_| WalletError::RpcError("HTTP response headers are not valid UTF-8".into()))?;

    let mut lines = header_str.lines();
    let status_line = lines
        .next()
        .ok_or_else(|| WalletError::RpcError("empty HTTP status line".into()))?;
    if status_line.bytes().any(|b| b < 0x20 || b == 0x7f) {
        return Err(WalletError::RpcError(
            "HTTP status line contains disallowed control bytes".into(),
        ));
    }
    let status: u16 = status_line
        .split_whitespace()
        .nth(1)
        .ok_or_else(|| WalletError::RpcError(format!("malformed status line: '{status_line}'")))?
        .parse()
        .map_err(|_| WalletError::RpcError(format!("invalid HTTP status in '{status_line}'")))?;

    let mut is_chunked = false;
    let mut expected_content_length: Option<usize> = None;
    let mut seen_transfer_encoding = false;
    let mut header_count: usize = 0;
    for line in lines {
        header_count += 1;
        if header_count > MAX_RPC_HEADERS {
            return Err(WalletError::RpcError(
                "HTTP response has too many headers".into(),
            ));
        }
        if line
            .bytes()
            .any(|b| b == 0 || (b < 0x20 && b != b'\t') || b == 0x7f)
        {
            return Err(WalletError::RpcError(
                "HTTP response header contains disallowed control bytes".into(),
            ));
        }
        let Some((k, v)) = line.split_once(':') else {
            return Err(WalletError::RpcError(
                "malformed HTTP response header: missing colon".into(),
            ));
        };
        let key = k.trim();
        if key.eq_ignore_ascii_case("content-length") {
            if expected_content_length.is_some() {
                return Err(WalletError::RpcError(
                    "duplicate Content-Length header in HTTP response".into(),
                ));
            }
            let trimmed = v.trim();
            if trimmed.is_empty() || !trimmed.bytes().all(|b| b.is_ascii_digit()) {
                return Err(WalletError::RpcError(
                    "invalid Content-Length header in HTTP response".into(),
                ));
            }
            let parsed_cl = trimmed.parse::<usize>().map_err(|_| {
                WalletError::RpcError("invalid Content-Length header in HTTP response".into())
            })?;
            expected_content_length = Some(parsed_cl);
        } else if key.eq_ignore_ascii_case("transfer-encoding") {
            seen_transfer_encoding = true;
            if v.to_ascii_lowercase().contains("chunked") {
                is_chunked = true;
            }
        }
    }
    if seen_transfer_encoding && expected_content_length.is_some() {
        return Err(WalletError::RpcError(
            "conflicting Transfer-Encoding and Content-Length in HTTP response".into(),
        ));
    }

    let mut decoded_body = if is_chunked {
        decode_chunked_body(body_bytes)?
    } else {
        // L-04: Enforce exact `body.len() == Content-Length` when Content-Length is declared.
        if let Some(cl) = expected_content_length
            && body_bytes.len() != cl
        {
            return Err(WalletError::RpcError(format!(
                "HTTP response body length {} != Content-Length {cl}",
                body_bytes.len()
            )));
        }
        body_bytes.to_vec()
    };

    let body_text = String::from_utf8_lossy(&decoded_body).into_owned();
    // L-13: Volatile-zeroize heap `decoded_body` buffer so secret CW-MAC keys returned by
    // `/account/register` are not left behind on the heap.
    zeroize_slice(&mut decoded_body);
    if (200..300).contains(&status) {
        Ok(body_text)
    } else {
        Err(WalletError::HttpStatus {
            status,
            body: body_text,
        })
    }
}

fn decode_chunked_body(mut data: &[u8]) -> Result<Vec<u8>, WalletError> {
    let mut out = Vec::new();
    loop {
        let Some(crlf) = find_subslice(data, b"\r\n") else {
            return Err(WalletError::RpcError(
                "truncated chunked HTTP response".into(),
            ));
        };
        let size_line = std::str::from_utf8(&data[..crlf])
            .map_err(|_| WalletError::RpcError("invalid chunk size line".into()))?;
        let size_hex = size_line.split(';').next().unwrap_or("").trim();
        let chunk_len = usize::from_str_radix(size_hex, 16).map_err(|_| {
            WalletError::RpcError(format!("invalid chunk size hex '{size_hex}'"))
        })?;
        data = &data[crlf + 2..];
        if chunk_len == 0 {
            break;
        }
        let needed = chunk_len.checked_add(2).ok_or_else(|| {
            WalletError::RpcError("chunked HTTP body length overflow".into())
        })?;
        if data.len() < needed {
            return Err(WalletError::RpcError(
                "chunked HTTP body shorter than declared chunk length".into(),
            ));
        }
        if &data[chunk_len..needed] != b"\r\n" {
            return Err(WalletError::RpcError(
                "missing CRLF chunk terminator in chunked HTTP response".into(),
            ));
        }
        if out.len().saturating_add(chunk_len) > MAX_RPC_RESPONSE_BYTES {
            return Err(WalletError::RpcError(format!(
                "decoded chunked HTTP body exceeded maximum size ({MAX_RPC_RESPONSE_BYTES} bytes)"
            )));
        }
        out.extend_from_slice(&data[..chunk_len]);
        data = &data[needed..];
    }
    Ok(out)
}

fn scan_json_string(bytes: &[u8], start: usize) -> Option<usize> {
    let len = bytes.len();
    if start >= len || bytes[start] != b'"' {
        return None;
    }
    let mut i = start + 1;
    while i < len {
        let b = bytes[i];
        if b < 0x20 {
            return None;
        }
        if b == b'\\' {
            i += 1;
            if i >= len {
                return None;
            }
            match bytes[i] {
                b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => i += 1,
                b'u' => {
                    if i + 5 > len {
                        return None;
                    }
                    for &hx in &bytes[i + 1..i + 5] {
                        if !hx.is_ascii_hexdigit() {
                            return None;
                        }
                    }
                    i += 5;
                }
                _ => return None,
            }
            continue;
        }
        if b == b'"' {
            return Some(i + 1);
        }
        i += 1;
    }
    None
}

fn unescape_json_string_literal(raw: &str) -> Option<String> {
    let bytes = raw.as_bytes();
    let end = scan_json_string(bytes, 0)?;
    let inner = &raw[1..end - 1];
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if (ch as u32) < 0x20 {
            return None;
        }
        if ch != '\\' {
            out.push(ch);
            continue;
        }
        match chars.next()? {
            '"' => out.push('"'),
            '\\' => out.push('\\'),
            '/' => out.push('/'),
            'b' => out.push('\u{0008}'),
            'f' => out.push('\u{000c}'),
            'n' => out.push('\n'),
            'r' => out.push('\r'),
            't' => out.push('\t'),
            'u' => {
                let mut hex = [0u8; 4];
                for slot in &mut hex {
                    let c = chars.next()?;
                    if !c.is_ascii_hexdigit() {
                        return None;
                    }
                    *slot = c as u8;
                }
                let hex_str = std::str::from_utf8(&hex).ok()?;
                let code = u32::from_str_radix(hex_str, 16).ok()?;
                out.push(char::from_u32(code)?);
            }
            _ => return None,
        }
    }
    Some(out)
}

fn skip_json_value(bytes: &[u8], start: usize) -> Option<usize> {
    let len = bytes.len();
    if start >= len {
        return None;
    }
    match bytes[start] {
        b'"' => scan_json_string(bytes, start),
        b'{' | b'[' => {
            let mut stack = [0u8; MAX_JSON_DEPTH];
            let mut depth = 0usize;
            let mut i = start;
            while i < len {
                match bytes[i] {
                    b'"' => i = scan_json_string(bytes, i)?,
                    b'{' => {
                        if depth >= MAX_JSON_DEPTH {
                            return None;
                        }
                        stack[depth] = b'}';
                        depth += 1;
                        i += 1;
                    }
                    b'[' => {
                        if depth >= MAX_JSON_DEPTH {
                            return None;
                        }
                        stack[depth] = b']';
                        depth += 1;
                        i += 1;
                    }
                    b'}' | b']' => {
                        if depth == 0 || stack[depth - 1] != bytes[i] {
                            return None;
                        }
                        depth -= 1;
                        i += 1;
                        if depth == 0 {
                            return Some(i);
                        }
                    }
                    b if b < 0x20 && !matches!(b, b' ' | b'\t' | b'\r' | b'\n') => return None,
                    _ => i += 1,
                }
            }
            None
        }
        _ => {
            let mut i = start;
            while i < len && !matches!(bytes[i], b',' | b'}' | b']' | b' ' | b'\t' | b'\r' | b'\n')
            {
                if bytes[i] < 0x20 {
                    return None;
                }
                i += 1;
            }
            if i == start { None } else { Some(i) }
        }
    }
}

/// M-10: Strict full-object top-level JSON key lookup that scans the ENTIRE JSON object,
/// rejects duplicate top-level keys (blocking parser-differential smuggling such as duplicate
/// `min_unused_leaf`), and rejects malformed trailing bytes after the closing `}`!
fn find_json_value_start<'a>(json: &'a str, key: &str) -> Option<&'a str> {
    let bytes = json.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    while i < len && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    if i >= len || bytes[i] != b'{' {
        return None;
    }
    i += 1;
    let mut seen_keys: HashSet<String> = HashSet::new();
    let mut found: Option<&'a str> = None;
    let mut first_entry = true;
    loop {
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len {
            return None;
        }
        if bytes[i] == b'}' {
            if !first_entry {
                // Reject trailing comma before `}` (e.g. `{"a":1,}`).
                return None;
            }
            i += 1;
            break;
        }
        if bytes[i] != b'"' {
            return None;
        }
        first_entry = false;
        let key_end = scan_json_string(bytes, i)?;
        let parsed_key = if !json[i + 1..key_end - 1].contains('\\') {
            json[i + 1..key_end - 1].to_string()
        } else {
            unescape_json_string_literal(&json[i..key_end])?
        };
        if !seen_keys.insert(parsed_key.clone()) {
            // M-10: Duplicate top-level key rejected fail-closed!
            return None;
        }
        let matched = parsed_key == key;
        i = key_end;
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len || bytes[i] != b':' {
            return None;
        }
        i += 1;
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len {
            return None;
        }
        if matched {
            found = Some(&json[i..]);
        }
        i = skip_json_value(bytes, i)?;
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len {
            return None;
        }
        if bytes[i] == b'}' {
            i += 1;
            break;
        }
        if bytes[i] != b',' {
            return None;
        }
        i += 1;
    }
    // Reject any non-whitespace trailing garbage after the root JSON object.
    while i < len && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    if i != len {
        return None;
    }
    found
}

/// Hardened top-level JSON unsigned 64-bit integer extractor (immune to key-substring spoofing,
/// escaped-quote edge cases, deep nesting, and u64 overflow).
pub fn parse_json_u64(json: &str, key: &str) -> Option<u64> {
    let rest = find_json_value_start(json, key)?;
    let bytes = rest.as_bytes();
    if bytes.is_empty() || !bytes[0].is_ascii_digit() {
        return None;
    }
    let mut end = 0;
    while end < bytes.len() && bytes[end].is_ascii_digit() {
        end += 1;
    }
    if end < bytes.len() {
        let next = bytes[end];
        if !matches!(next, b',' | b'}' | b']' | b' ' | b'\t' | b'\r' | b'\n') {
            return None;
        }
    }
    rest[..end].parse::<u64>().ok()
}

/// Hardened top-level JSON string extractor (immune to key-substring spoofing, escaped quotes,
/// and deep nesting).
pub fn parse_json_str(json: &str, key: &str) -> Option<String> {
    let rest = find_json_value_start(json, key)?;
    let bytes = rest.as_bytes();
    let end = scan_json_string(bytes, 0)?;
    let mut k = end;
    while k < bytes.len() && bytes[k].is_ascii_whitespace() {
        k += 1;
    }
    if k < bytes.len() && !matches!(bytes[k], b',' | b'}' | b']') {
        return None;
    }
    unescape_json_string_literal(&rest[..end])
}

/// Check whether an IP address is safe for remote peer failover (`H-11`: unwraps IPv4-mapped
/// and IPv4-compatible IPv6 addresses, and blocks `0.0.0.0/8`, `100.64.0.0/10` CGNAT, loopback,
/// link-local/IMDS, RFC1918, broadcast, multicast, and IPv6 ULA/link-local).
fn is_safe_remote_failover_ip(ip: std::net::IpAddr) -> bool {
    match ip {
        std::net::IpAddr::V4(v4) => {
            let oct = v4.octets();
            let is_this_network = oct[0] == 0;
            let is_cgnat = oct[0] == 100 && (oct[1] & 0xC0) == 64;
            !v4.is_loopback()
                && !v4.is_private()
                && !v4.is_link_local()
                && !v4.is_unspecified()
                && !v4.is_broadcast()
                && !v4.is_multicast()
                && !is_this_network
                && !is_cgnat
        }
        std::net::IpAddr::V6(v6) => {
            if let Some(mapped_v4) = v6.to_ipv4_mapped() {
                return is_safe_remote_failover_ip(std::net::IpAddr::V4(mapped_v4));
            }
            // Reject deprecated IPv4-compatible IPv6 (`::a.b.c.d`) targeting non-public IPv4 too.
            let segs = v6.segments();
            if segs[0..6] == [0, 0, 0, 0, 0, 0] && (segs[6] != 0 || segs[7] > 1) {
                let compat_v4 = std::net::Ipv4Addr::new(
                    (segs[6] >> 8) as u8,
                    (segs[6] & 0xff) as u8,
                    (segs[7] >> 8) as u8,
                    (segs[7] & 0xff) as u8,
                );
                return is_safe_remote_failover_ip(std::net::IpAddr::V4(compat_v4));
            }
            !v6.is_loopback()
                && !v6.is_unspecified()
                && !v6.is_multicast()
                && !v6.is_unique_local()
                && !v6.is_unicast_link_local()
        }
    }
}

/// Return `true` iff `ip` is a loopback address (including IPv4-mapped IPv6 `::ffff:127.x.y.z`).
fn is_loopback_ip(ip: std::net::IpAddr) -> bool {
    match ip {
        std::net::IpAddr::V4(v4) => v4.is_loopback(),
        std::net::IpAddr::V6(v6) => {
            if let Some(mapped_v4) = v6.to_ipv4_mapped() {
                return mapped_v4.is_loopback();
            }
            v6.is_loopback()
        }
    }
}

/// M-13: Determine whether a seed host is loopback strictly post-DNS resolution (never trusting
/// `"localhost"` blindly before verifying every resolved IP is loopback).
fn resolve_seed_is_loopback(host: &str, port: u16) -> bool {
    if is_loopback_host(host) {
        return true;
    }
    if host.eq_ignore_ascii_case("localhost") {
        let addr_str = format!("{host}:{port}");
        if let Ok(iter) = addr_str.to_socket_addrs() {
            let resolved: Vec<std::net::SocketAddr> = iter.collect();
            return !resolved.is_empty() && resolved.iter().all(|sa| is_loopback_ip(sa.ip()));
        }
    }
    false
}

/// M-13: Resolve a failover candidate for a loopback-tunneled seed ONCE and accept it iff EVERY
/// resolved IP is either loopback OR a safe public remote IP (strictly blocking IMDS
/// `169.254.169.254`, RFC1918 LAN, CGNAT, `0.0.0.0/8`, link-local, ULA, and mapped internal IPs).
fn resolve_safe_loopback_seed_failover_target(
    host: &str,
    port: u16,
) -> Option<std::net::SocketAddr> {
    let addr_str = if host.contains(':') && !host.starts_with('[') {
        format!("[{host}]:{port}")
    } else {
        format!("{host}:{port}")
    };
    let resolved: Vec<std::net::SocketAddr> = addr_str.to_socket_addrs().ok()?.collect();
    if resolved.is_empty() {
        return None;
    }
    if resolved
        .iter()
        .all(|sa| is_loopback_ip(sa.ip()) || is_safe_remote_failover_ip(sa.ip()))
    {
        Some(resolved[0])
    } else {
        None
    }
}

/// Resolve a remote failover candidate ONCE and return its validated `SocketAddr` iff EVERY
/// resolved IP passes [`is_safe_remote_failover_ip`] (`H-11`: eliminates DNS-rebinding TOCTOU).
fn resolve_safe_remote_failover_target(host: &str, port: u16) -> Option<std::net::SocketAddr> {
    if host.eq_ignore_ascii_case("localhost") || is_loopback_host(host) {
        return None;
    }
    let addr_str = if host.contains(':') && !host.starts_with('[') {
        format!("[{host}]:{port}")
    } else {
        format!("{host}:{port}")
    };
    let resolved: Vec<std::net::SocketAddr> = addr_str.to_socket_addrs().ok()?.collect();
    if resolved.is_empty() {
        return None;
    }
    if resolved.iter().all(|sa| is_safe_remote_failover_ip(sa.ip())) {
        Some(resolved[0])
    } else {
        None
    }
}

/// Verify a remote failover candidate does not resolve to loopback, link-local, RFC1918, CGNAT,
/// `0.0.0.0/8`, IPv4-mapped IPv6 internal, or unspecified addresses (`H-11` SSRF prevention).
#[cfg(test)]
fn is_safe_remote_failover_target(host: &str, port: u16) -> bool {
    resolve_safe_remote_failover_target(host, port).is_some()
}

/// Structurally parse a JSON array of peer objects (`[{"addr":"..."}, ...]`), ignoring
/// spoofed keys like `"fake_addr"`, embedded strings, and malformed entries, capped at
/// `MAX_DISCOVERED_FAILOVER_PEERS` (L-11).
fn extract_peer_addrs_from_json(raw: &str) -> Vec<String> {
    let mut addrs = Vec::new();
    let bytes = raw.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    while i < len && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    if i >= len || bytes[i] != b'[' {
        return addrs;
    }
    i += 1;
    loop {
        if addrs.len() >= MAX_DISCOVERED_FAILOVER_PEERS {
            break;
        }
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len || bytes[i] == b']' {
            break;
        }
        let Some(elem_end) = skip_json_value(bytes, i) else {
            break;
        };
        if bytes[i] == b'{'
            && let Some(addr_val) = parse_json_str(&raw[i..elem_end], "addr")
        {
            let addr = addr_val.trim();
            let valid_peer = !addr.is_empty()
                && addr.len() <= 256
                && !addr.chars().any(|c| c.is_whitespace() || c.is_control())
                && parse_http_endpoint(addr).is_ok();
            if valid_peer && !addrs.iter().any(|a| a == addr) {
                addrs.push(addr.to_string());
            }
        }
        i = elem_end;
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len || bytes[i] == b']' {
            break;
        }
        if bytes[i] != b',' {
            break;
        }
        i += 1;
    }
    addrs
}

fn find_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || haystack.len() < needle.len() {
        return None;
    }
    haystack
        .windows(needle.len())
        .position(|window| window == needle)
}

fn escape_json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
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
    out
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::TcpListener;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::thread;

    static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

    struct TempWalletDir(PathBuf);

    impl TempWalletDir {
        fn new(label: &str) -> Self {
            let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "vernam_wallet_test_{}_{}_{}",
                label,
                std::process::id(),
                seq
            ));
            let _ = fs::remove_dir_all(&dir);
            Self(dir)
        }

        fn path(&self) -> &Path {
            &self.0
        }
    }

    impl Drop for TempWalletDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn test_create_express_transfer_reopen_and_burn_persistence() {
        let tmp = TempWalletDir::new("express_persist");
        let num_validators = 4;
        let initial_pages = 5;

        let bundle0 = {
            let mut wallet = VernamWallet::create(
                tmp.path(),
                "alice",
                17,
                num_validators,
                initial_pages,
                DEFAULT_NODE_URL,
            )
            .expect("create wallet");

            // Verify bucket/slot derivation (17 = bucket 1, slot 1 for K=16)
            assert_eq!(wallet.metadata().bucket_id, 1);
            assert_eq!(wallet.metadata().slot_in_bucket, 1);
            assert_eq!(wallet.remaining_pages(), initial_pages);
            assert_eq!(wallet.metadata().next_nonce, 0);
            assert_eq!(wallet.metadata().burned_pages, 0);

            // Verify 0600 permissions on Unix
            #[cfg(unix)]
            {
                let meta_mode = fs::metadata(VernamWallet::metadata_path(tmp.path()))
                    .expect("stat wallet.meta")
                    .permissions()
                    .mode()
                    & 0o777;
                assert_eq!(meta_mode, 0o600, "wallet.meta must be owner-only 0600");
            }

            wallet.sync_balances(10_000, 5_000).expect("sync balances");
            let bundle = wallet
                .prepare_express_transfer(42, 1_250)
                .expect("prepare express transfer");

            assert_eq!(bundle.sender_id, 17);
            assert_eq!(bundle.recipient_id, 42);
            assert_eq!(bundle.amount, 1_250);
            assert_eq!(bundle.page_id, 0);
            assert_eq!(bundle.nonce, 0);
            assert_eq!(bundle.validator_frames.len(), num_validators);
            assert_eq!(wallet.remaining_pages(), initial_pages - 1);
            assert_eq!(wallet.metadata().next_nonce, 1);
            assert_eq!(wallet.metadata().burned_pages, 1);
            assert_eq!(wallet.metadata().local_express_balance, 8_750);
            bundle
        };

        // Close and reopen from disk: page 0 MUST remain permanently burned across all validators!
        let mut reopened = VernamWallet::open(tmp.path()).expect("reopen wallet");
        assert_eq!(reopened.metadata().name, "alice");
        assert_eq!(reopened.metadata().account_id, 17);
        assert_eq!(reopened.metadata().bucket_id, 1);
        assert_eq!(reopened.metadata().slot_in_bucket, 1);
        assert_eq!(reopened.metadata().next_nonce, 1);
        assert_eq!(reopened.metadata().burned_pages, 1);
        assert_eq!(reopened.metadata().local_express_balance, 8_750);
        assert_eq!(reopened.metadata().local_shielded_balance, 5_000);
        assert_eq!(reopened.remaining_pages(), initial_pages - 1);

        for v in 0..num_validators {
            assert!(
                reopened.is_page_burned(v, 0),
                "page 0 must remain burned on validator {v} after reopen"
            );
            assert!(
                reopened.pad_book(v).unwrap().peek_unused(0).is_none(),
                "page 0 must not be unused on validator {v}"
            );
        }

        // Next transfer must automatically consume page 1 with nonce 1.
        let bundle1 = reopened
            .prepare_express_transfer(99, 500)
            .expect("second express transfer");
        assert_eq!(bundle1.page_id, 1);
        assert_eq!(bundle1.nonce, 1);
        assert_ne!(
            bundle0.primary_frame_hex().unwrap(),
            bundle1.primary_frame_hex().unwrap()
        );
        assert_eq!(reopened.remaining_pages(), initial_pages - 2);
    }

    #[test]
    fn test_express_frame_seal_and_open_roundtrip() {
        let tmp = TempWalletDir::new("seal_open");
        let mut wallet = VernamWallet::create(tmp.path(), "bob", 5, 2, 2, DEFAULT_NODE_URL)
            .expect("create wallet");
        wallet.sync_balances(50_000, 0).expect("fund express balance");

        // Duplicate validator 0's page 0 before sealing (simulating validator's paired pad copy).
        let validator0_page = wallet
            .pad_book(0)
            .unwrap()
            .peek_unused(0)
            .expect("page 0 present")
            .duplicate_for_peer();

        let bundle = wallet
            .prepare_express_transfer(12, 7_777)
            .expect("prepare express");
        let v0_frame = &bundle.validator_frames[0];
        assert_eq!(v0_frame.frame.len(), FRAME_BYTES);
        assert_eq!(v0_frame.tag.len(), MAC_TAG_BYTES);

        let decoded = v0_frame
            .open_with_page(validator0_page.duplicate_for_peer())
            .expect("open validator 0 frame");
        assert_eq!(
            decoded,
            ExpressPayload {
                sender_id: 5,
                recipient_id: 12,
                amount: 7_777,
                page_id: 0,
                nonce: 0,
            }
        );

        // Flip a single ciphertext bit and confirm Carter-Wegman MAC rejects forgery.
        let mut tampered = v0_frame.clone();
        tampered.frame[13] ^= 0x01;
        assert!(matches!(
            tampered.open_with_page(validator0_page),
            Err(WalletError::Otp(OtpError::AuthenticationFailed))
        ));
    }

    #[test]
    fn test_express_pad_exhaustion_leaves_metadata_clean() {
        let tmp = TempWalletDir::new("exhausted");
        let mut wallet =
            VernamWallet::create(tmp.path(), "exhaust", 1, 3, 1, DEFAULT_NODE_URL)
                .expect("create wallet");
        wallet.sync_balances(1_000, 0).expect("fund express balance");

        wallet
            .prepare_express_transfer(2, 10)
            .expect("consume last page");
        assert_eq!(wallet.remaining_pages(), 0);
        assert_eq!(wallet.metadata().next_nonce, 1);

        let err = wallet
            .prepare_express_transfer(2, 10)
            .expect_err("must fail when pad exhausted");
        assert!(matches!(err, WalletError::PadExhausted { validator_id: 0 }));
        assert_eq!(wallet.metadata().next_nonce, 1);
        assert_eq!(wallet.metadata().burned_pages, 1);
    }

    #[test]
    fn test_shielded_transfer_and_overdraft_rejection() {
        let tmp = TempWalletDir::new("shielded");
        let mut wallet =
            VernamWallet::create(tmp.path(), "shield", 3, 4, 2, DEFAULT_NODE_URL)
                .expect("create wallet");

        // Fresh wallet has 0 shielded balance -> overdraft rejected cleanly.
        let overdraft0 = wallet.prepare_shielded_transfer(0, 2, 1);
        assert!(matches!(
            overdraft0,
            Err(WalletError::InsufficientBalance {
                lane: "shielded",
                required: 1,
                available: 0
            })
        ));

        // Fund local shielded balance and construct a valid 16-bit confidential transfer.
        wallet.sync_balances(0, 10_000).expect("sync shielded");
        let req = wallet
            .prepare_shielded_transfer(1, 5, 2_750)
            .expect("build confidential transfer");
        assert_eq!(req.sender, 3);
        assert_eq!(req.recipient_bucket, 1);
        assert_eq!(req.v_bits.len(), DEFAULT_RANGE_BITS);
        assert_eq!(req.r_bits.len(), DEFAULT_RANGE_BITS);
        assert_eq!(req.selector_shares.len(), DEFAULT_BUCKET_SIZE);
        assert_eq!(req.v_bits[0].len(), 4);
        assert_eq!(wallet.metadata().local_shielded_balance, 7_250);

        // Overdraft above remaining 7_250 must fail cleanly without mutating balance.
        let overdraft1 = wallet.prepare_shielded_transfer(1, 5, 7_251);
        assert!(matches!(
            overdraft1,
            Err(WalletError::InsufficientBalance {
                lane: "shielded",
                required: 7_251,
                available: 7_250
            })
        ));
        assert_eq!(wallet.metadata().local_shielded_balance, 7_250);

        // H-09 regression: concurrent VernamWallet::open while live handle holds lock MUST fail!
        assert!(VernamWallet::open(tmp.path()).is_err());
        drop(wallet);

        // Reopen from disk and confirm updated shielded balance persisted.
        let reopened = VernamWallet::open(tmp.path()).expect("reopen shielded wallet");
        assert_eq!(reopened.metadata().local_shielded_balance, 7_250);
    }

    #[test]
    fn test_qkd_pad_replenishment_increases_remaining_pages() {
        let tmp = TempWalletDir::new("qkd_replenish");
        let mut wallet =
            VernamWallet::create(tmp.path(), "quantum", 4, 4, 2, DEFAULT_NODE_URL)
                .expect("create wallet");
        wallet.sync_balances(10_000, 0).expect("fund express balance");

        wallet
            .prepare_express_transfer(8, 100)
            .expect("burn page 0");
        assert_eq!(wallet.remaining_pages(), 1);

        // HIGH-16: Production replenish_pads_via_qkd MUST fail closed instead of invoking local sim!
        assert!(
            wallet.replenish_pads_via_qkd(3).is_err(),
            "HIGH-16: production replenish_pads_via_qkd must fail closed without ETSI 014 KME"
        );
        // Reject simulation-only Bb84Channel through replenish_pads_via_qkd_provider too!
        let mut sim_chan = Bb84Channel::default_channel();
        assert!(
            wallet
                .replenish_pads_via_qkd_provider(&mut sim_chan, &["v0", "v1", "v2", "v3"], 2)
                .is_err(),
            "HIGH-16: simulation-only provider must be rejected by replenish_pads_via_qkd_provider"
        );

        let (added, peer_pages) = wallet
            .replenish_pads_via_qkd_simulated(3)
            .expect("replenish 3 pages via explicit simulated BB84 QKD");
        assert_eq!(added, 3);
        assert_eq!(peer_pages.len(), 4);
        assert!(peer_pages.iter().all(|v| v.len() == 3));
        assert_eq!(wallet.remaining_pages(), 4);

        drop(wallet);

        // Reopen from disk to confirm replenished QKD pages were fsynced durably.
        let mut reopened = VernamWallet::open(tmp.path()).expect("reopen after QKD");
        assert_eq!(reopened.remaining_pages(), 4);
        for v in 0..4 {
            assert!(reopened.is_page_burned(v, 0));
        }

        // Consume all 4 remaining pages (IDs 1, 2, 3, 4).
        for expected_pid in 1..=4u64 {
            let bundle = reopened
                .prepare_express_transfer(8, 50)
                .expect("consume QKD-replenished page");
            assert_eq!(bundle.page_id, expected_pid);
        }
        assert_eq!(reopened.remaining_pages(), 0);
    }

    #[test]
    fn test_rpc_client_mock_server_roundtrip() {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind mock RPC listener");
        let addr = listener.local_addr().expect("local addr");

        // Serve 7 sequential requests (health, status, faucet, balance, express, shielded, refresh).
        let server = thread::spawn(move || {
            for _ in 0..7 {
                let (mut stream, _) = listener.accept().expect("accept client");
                let mut req_buf = Vec::new();
                let mut tmp = [0u8; 2048];
                loop {
                    let n = stream.read(&mut tmp).expect("read request");
                    if n == 0 {
                        break;
                    }
                    req_buf.extend_from_slice(&tmp[..n]);
                    if let Some(hdr_end) = find_subslice(&req_buf, b"\r\n\r\n") {
                        let headers = std::str::from_utf8(&req_buf[..hdr_end]).unwrap();
                        let content_len: usize = headers
                            .lines()
                            .find_map(|l| {
                                let (k, v) = l.split_once(':')?;
                                if k.trim().eq_ignore_ascii_case("content-length") {
                                    v.trim().parse().ok()
                                } else {
                                    None
                                }
                            })
                            .unwrap_or(0);
                        if req_buf.len() >= hdr_end + 4 + content_len {
                            break;
                        }
                    }
                }

                let req_str = String::from_utf8_lossy(&req_buf);
                let first_line = req_str.lines().next().unwrap_or("");
                let body_part = req_str.split("\r\n\r\n").nth(1).unwrap_or("");

                let (status_line, resp_body) = match first_line {
                    l if l.starts_with("GET /health ") => {
                        ("HTTP/1.1 200 OK", "{\"ok\":true,\"status\":\"healthy\"}".to_string())
                    }
                    l if l.starts_with("GET /status ") => {
                        ("HTTP/1.1 200 OK", "{\"height\":12,\"validators\":4}".to_string())
                    }
                    l if l.starts_with("POST /faucet ") => {
                        assert!(body_part.contains("\"account_id\":7"));
                        assert!(body_part.contains("\"express_amount\":5000"));
                        assert!(body_part.contains("\"shielded_amount\":2000"));
                        ("HTTP/1.1 200 OK", "{\"funded\":true}".to_string())
                    }
                    l if l.starts_with("GET /balance/7 ") => (
                        "HTTP/1.1 200 OK",
                        "{\"account_id\":7,\"express\":5000,\"shielded\":2000}".to_string(),
                    ),
                    l if l.starts_with("POST /tx/express ") => {
                        assert!(body_part.contains("\"sender\":7"));
                        assert!(body_part.contains("\"recipient\":9"));
                        assert!(body_part.contains("\"amount\":250"));
                        assert!(body_part.contains("\"page_id\":0"));
                        assert!(body_part.contains("\"nonce\":0"));
                        assert!(body_part.contains("\"frame_hex\":\"deadbeef\""));
                        assert!(body_part.contains("\"tag_hex\":\"cafebabe\""));
                        ("HTTP/1.1 200 OK", "{\"finalized\":true,\"block\":13}".to_string())
                    }
                    l if l.starts_with("POST /tx/shielded ") => {
                        assert!(body_part.contains("\"sender\":7"));
                        assert!(body_part.contains("\"recipient_bucket\":1"));
                        assert!(body_part.contains("\"recipient_slot\":4"));
                        assert!(body_part.contains("\"amount\":300"));
                        ("HTTP/1.1 200 OK", "{\"shielded_ok\":true}".to_string())
                    }
                    l if l.starts_with("POST /epoch/refresh ") => {
                        ("HTTP/1.1 200 OK", "{\"epoch\":2}".to_string())
                    }
                    other => (
                        "HTTP/1.1 404 Not Found",
                        format!("{{\"error\":\"unexpected request: {other}\"}}"),
                    ),
                };

                let response = format!(
                    "{status_line}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                    resp_body.len()
                );
                stream.write_all(response.as_bytes()).expect("write response");
                stream.flush().expect("flush response");
            }
        });

        let client = WalletRpcClient::new(&format!("http://{addr}")).expect("create RPC client");

        let h = client.health().expect("health");
        assert!(h.contains("\"healthy\""));

        let s = client.status().expect("status");
        assert!(s.contains("\"height\":12"));

        let f = client.faucet(7, 5000, 2000).expect("faucet");
        assert!(f.contains("\"funded\":true"));

        let b = client.get_balance(7).expect("get_balance");
        assert!(b.contains("\"express\":5000"));

        let ex = client
            .send_express(7, 9, 250, 0, 0, "deadbeef", "cafebabe")
            .expect("send_express");
        assert!(ex.contains("\"finalized\":true"));

        let sh = client
            .send_shielded(7, 1, 4, 300)
            .expect("send_shielded");
        assert!(sh.contains("\"shielded_ok\":true"));

        let ep = client.trigger_pss_refresh().expect("trigger_pss_refresh");
        assert!(ep.contains("\"epoch\":2"));

        server.join().expect("mock server thread finished");
    }

    #[test]
    fn test_hex_helpers_and_status_report() {
        let sample = [0x00u8, 0x0f, 0x10, 0xab, 0xff];
        let hex = bytes_to_hex(&sample);
        assert_eq!(hex, "000f10abff");
        assert_eq!(hex_to_bytes(&hex).unwrap(), sample);
        assert_eq!(hex_to_bytes("000F10ABFF").unwrap(), sample);
        assert!(matches!(hex_to_bytes("abc"), Err(WalletError::InvalidHex(_))));
        assert!(matches!(hex_to_bytes("zz"), Err(WalletError::InvalidHex(_))));

        let tmp = TempWalletDir::new("status_report");
        let mut wallet = VernamWallet::create(
            tmp.path(),
            "status_demo",
            20,
            4,
            3,
            "http://127.0.0.1:9090",
        )
        .expect("create wallet");
        wallet.sync_balances(4_200, 1_800).expect("sync");
        let report = wallet.status_report();
        assert!(report.contains("status_demo"));
        assert!(report.contains("20 (bucket 1, slot 4)"));
        assert!(report.contains("4200 VRNM"));
        assert!(report.contains("1800 VRNM"));
        assert!(report.contains("3 min"));
        assert!(report.contains("http://127.0.0.1:9090"));
    }

    #[test]
    fn test_wallet_security_name_validation_endpoint_crlf_and_chunked_overflow() {
        // Strict wallet name validation blocks path traversal and bad characters.
        assert!(validate_wallet_name("alice_01-main").is_ok());
        assert!(validate_wallet_name("").is_err());
        assert!(validate_wallet_name(".").is_err());
        assert!(validate_wallet_name("..").is_err());
        assert!(validate_wallet_name("../evil").is_err());
        assert!(validate_wallet_name("a/b").is_err());
        assert!(validate_wallet_name("a\\b").is_err());
        assert!(validate_wallet_name("/etc/passwd").is_err());
        assert!(validate_wallet_name(&"a".repeat(65)).is_err());

        // Endpoint parser rejects CR/LF header injection and whitespace.
        assert!(parse_http_endpoint("http://127.0.0.1:8080/api\r\nX-Injected: 1").is_err());
        assert!(parse_http_endpoint("http://127.0.0.1:8080/a b").is_err());
        assert!(parse_http_endpoint("http://127.0.0.1:8080").is_ok());

        // decode_chunked_body rejects usize::MAX overflow cleanly without panicking.
        let overflow_chunk = format!("{:x}\r\nabcd\r\n0\r\n\r\n", usize::MAX);
        assert!(decode_chunked_body(overflow_chunk.as_bytes()).is_err());

        // Wallet directory is created with 0700 permissions on Unix.
        let tmp = TempWalletDir::new("dir_perms");
        let _w = VernamWallet::create(tmp.path(), "secure_01", 2, 2, 1, DEFAULT_NODE_URL)
            .expect("create wallet");
        #[cfg(unix)]
        {
            let dir_mode = fs::metadata(tmp.path()).unwrap().permissions().mode() & 0o777;
            assert_eq!(dir_mode, 0o700, "wallet directory must be 0700 on Unix");
        }
    }

    #[test]
    fn test_wallet_adversarial_json_and_http_response_hardening() {
        // 1. JSON key-substring spoofing, embedded strings, nested objects, escaped quotes, overflow.
        assert_eq!(parse_json_u64(r#"{"not_account_id": 1}"#, "account_id"), None);
        assert_eq!(
            parse_json_u64(r#"{"not_account_id": 1, "account_id": 2}"#, "account_id"),
            Some(2)
        );
        assert_eq!(
            parse_json_u64(r#"{"memo": "\"account_id\": 99", "account_id": 5}"#, "account_id"),
            Some(5)
        );
        assert_eq!(
            parse_json_u64(r#"{"nested": {"account_id": 99}}"#, "account_id"),
            None
        );
        let escaped = r#"{"a": "foo\\", "b": "bar\\\"baz", "account_id": 77}"#;
        assert_eq!(parse_json_str(escaped, "a").as_deref(), Some(r"foo\"));
        assert_eq!(parse_json_str(escaped, "b").as_deref(), Some("bar\\\"baz"));
        assert_eq!(parse_json_u64(escaped, "account_id"), Some(77));
        assert_eq!(
            parse_json_u64(r#"{"account_id": 99999999999999999999999}"#, "account_id"),
            None
        );
        let deep = format!(
            "{{\"nested\": {}{}, \"account_id\": 1}}",
            "{".repeat(128),
            "}".repeat(128)
        );
        assert_eq!(parse_json_u64(&deep, "account_id"), None);

        // 2. Peer discovery JSON extractor resists key-substring and string-embedded spoofing.
        let peers_raw = r#"[
            {"fake_addr": "1.2.3.4:8080", "memo": "\"addr\":\"5.6.7.8:8080\""},
            {"node_id": 0, "addr": "127.0.0.1:8080"},
            {"node_id": 1, "addr": "127.0.0.1:8081"}
        ]"#;
        let peers = extract_peer_addrs_from_json(peers_raw);
        assert_eq!(peers, vec!["127.0.0.1:8080", "127.0.0.1:8081"]);

        // 3. HTTP response parser rejects smuggling (duplicate Content-Length, TE+CL, NUL, > 64 headers).
        assert!(parse_http_response(
            b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: 2\r\n\r\n{}"
        )
        .is_err());
        assert!(parse_http_response(
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nContent-Length: 2\r\n\r\n0\r\n\r\n"
        )
        .is_err());
        assert!(parse_http_response(b"HTTP/1.1 200 OK\r\nX-Null: a\x00b\r\n\r\n{}").is_err());
        let mut too_many = String::from("HTTP/1.1 200 OK\r\n");
        for i in 0..65 {
            too_many.push_str(&format!("X-H-{i}: v\r\n"));
        }
        too_many.push_str("\r\n{}");
        assert!(parse_http_response(too_many.as_bytes()).is_err());
        // Missing CRLF after chunk payload rejected.
        assert!(decode_chunked_body(b"4\r\nabcdXX0\r\n\r\n").is_err());
    }

    #[test]
    fn test_wallet_one_time_auth_keys_burn_on_use_and_never_replay() {
        let tmp = TempWalletDir::new("one_time_auth");
        let mut wallet = VernamWallet::create(tmp.path(), "auth_alice", 9, 4, 4, DEFAULT_NODE_URL)
            .expect("create wallet");
        assert_eq!(wallet.remaining_auth_keys(), 0);

        // Signing before storing keys must fail cleanly with AuthKeysExhausted.
        assert!(matches!(
            wallet.sign_express_auth(12, 100),
            Err(WalletError::AuthKeysExhausted)
        ));

        // Provision 3 distinct one-time CW-MAC auth keys.
        let k1 = (101u64, 0x1234_5678_9abc_def1u128, 0xfedc_ba98_7654_3210u128);
        let k2 = (102u64, 0x2234_5678_9abc_def2u128, 0x0edc_ba98_7654_3211u128);
        let k3 = (103u64, 0x3234_5678_9abc_def3u128, 0x1edc_ba98_7654_3212u128);
        wallet
            .store_auth_keys(&[k1, k2, k3])
            .expect("store 3 auth keys");
        assert_eq!(wallet.remaining_auth_keys(), 3);

        // Duplicate pad_id or out-of-field r/s must be rejected.
        assert!(wallet.store_auth_keys(&[k1]).is_err());
        assert!(wallet.store_auth_keys(&[(200, 0, 1)]).is_err());
        assert!(wallet.store_auth_keys(&[(201, PRIME_P, 1)]).is_err());
        assert!(wallet.store_auth_keys(&[(202, 1, PRIME_P)]).is_err());

        // Verify auth_keys.bin has 0600 permissions on Unix.
        #[cfg(unix)]
        {
            let mode = fs::metadata(VernamWallet::auth_keys_path(tmp.path()))
                .expect("stat auth_keys.bin")
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(mode, 0o600, "auth_keys.bin must be owner-only 0600");
        }

        // 1. Express auth burns k1 (pad_id=101) and matches canonical compute_wallet_auth_tag.
        let (exp_pad, exp_tag) = wallet
            .sign_express_auth(42, 750)
            .expect("sign_express_auth");
        assert_eq!(exp_pad, 101);
        assert_eq!(exp_tag.len(), 32);
        let expected_exp = bytes_to_hex(&compute_wallet_auth_tag(
            AUTH_DOMAIN_EXPRESS,
            9,
            42,
            750,
            0,
            101,
            k1.1,
            k1.2,
        ));
        assert_eq!(exp_tag, expected_exp);
        assert_eq!(wallet.remaining_auth_keys(), 2);

        // Simulate crash + restart: reopen wallet from disk and verify k1 is permanently gone!
        drop(wallet);
        let mut reopened = VernamWallet::open(tmp.path()).expect("reopen wallet");
        assert_eq!(reopened.remaining_auth_keys(), 2);

        // 2. Shielded auth burns k2 (pad_id=102) - never replays pad_id=101.
        let (sh_pad, sh_tag) = reopened
            .sign_shielded_auth(1, 5, 300)
            .expect("sign_shielded_auth");
        assert_eq!(sh_pad, 102);
        let expected_sh = bytes_to_hex(&compute_wallet_auth_tag(
            AUTH_DOMAIN_SHIELDED,
            9,
            1,
            5,
            300,
            102,
            k2.1,
            k2.2,
        ));
        assert_eq!(sh_tag, expected_sh);
        assert_eq!(reopened.remaining_auth_keys(), 1);

        // 3. Balance auth burns k3 (pad_id=103).
        let (bal_pad, bal_tag) = reopened.sign_balance_auth().expect("sign_balance_auth");
        assert_eq!(bal_pad, 103);
        let expected_bal = bytes_to_hex(&compute_wallet_auth_tag(
            AUTH_DOMAIN_BALANCE,
            9,
            0,
            0,
            0,
            103,
            k3.1,
            k3.2,
        ));
        assert_eq!(bal_tag, expected_bal);
        assert_eq!(reopened.remaining_auth_keys(), 0);

        // 4. Exhausted pool must fail closed both before and after reopen (zero replay!).
        assert!(matches!(
            reopened.sign_balance_auth(),
            Err(WalletError::AuthKeysExhausted)
        ));
        drop(reopened);
        let mut reopened2 = VernamWallet::open(tmp.path()).expect("reopen exhausted wallet");
        assert_eq!(reopened2.remaining_auth_keys(), 0);
        assert!(matches!(
            reopened2.sign_express_auth(42, 1),
            Err(WalletError::AuthKeysExhausted)
        ));

        // 5. Mock HTTP roundtrip for all 6 new authenticated & remote PoP WalletRpcClient methods.
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind mock auth RPC listener");
        let addr = listener.local_addr().expect("local addr");
        let exp_tag_srv = exp_tag.clone();
        let sh_tag_srv = sh_tag.clone();
        let bal_tag_srv = bal_tag.clone();

        let server = thread::spawn(move || {
            for _ in 0..6 {
                let (mut stream, _) = listener.accept().expect("accept auth RPC client");
                let mut req_buf = Vec::new();
                let mut tmp_buf = [0u8; 2048];
                loop {
                    let n = stream.read(&mut tmp_buf).expect("read request");
                    if n == 0 {
                        break;
                    }
                    req_buf.extend_from_slice(&tmp_buf[..n]);
                    if let Some(hdr_end) = find_subslice(&req_buf, b"\r\n\r\n") {
                        let headers = std::str::from_utf8(&req_buf[..hdr_end]).unwrap();
                        let content_len: usize = headers
                            .lines()
                            .find_map(|l| {
                                let (k, v) = l.split_once(':')?;
                                if k.trim().eq_ignore_ascii_case("content-length") {
                                    v.trim().parse().ok()
                                } else {
                                    None
                                }
                            })
                            .unwrap_or(0);
                        if req_buf.len() >= hdr_end + 4 + content_len {
                            break;
                        }
                    }
                }
                let req_str = String::from_utf8_lossy(&req_buf);
                let first_line = req_str.lines().next().unwrap_or("");
                let body_part = req_str.split("\r\n\r\n").nth(1).unwrap_or("");

                let (status_line, resp_body) = match first_line {
                    l if l.starts_with("POST /account/register ") => {
                        assert!(body_part.contains("\"account_id\":9"));
                        assert!(body_part.contains("\"count\":8"));
                        ("HTTP/1.1 200 OK", "{\"registered\":8}".to_string())
                    }
                    l if l.starts_with("POST /tx/express ") => {
                        assert!(body_part.contains("\"sender\":9"));
                        assert!(body_part.contains("\"recipient\":42"));
                        assert!(body_part.contains("\"amount\":750"));
                        assert!(body_part.contains("\"auth_pad_id\":101"));
                        assert!(body_part.contains(&format!("\"auth_tag\":\"{exp_tag_srv}\"")));
                        ("HTTP/1.1 200 OK", "{\"express_authed\":true}".to_string())
                    }
                    l if l.starts_with("POST /tx/shielded ") => {
                        assert!(body_part.contains("\"sender\":9"));
                        assert!(body_part.contains("\"recipient_bucket\":1"));
                        assert!(body_part.contains("\"recipient_slot\":5"));
                        assert!(body_part.contains("\"amount\":300"));
                        assert!(body_part.contains("\"auth_pad_id\":102"));
                        assert!(body_part.contains(&format!("\"auth_tag\":\"{sh_tag_srv}\"")));
                        ("HTTP/1.1 200 OK", "{\"shielded_authed\":true}".to_string())
                    }
                    l if l.starts_with("POST /balance/private ") => {
                        assert!(body_part.contains("\"account_id\":9"));
                        assert!(body_part.contains("\"auth_pad_id\":103"));
                        assert!(body_part.contains(&format!("\"auth_tag\":\"{bal_tag_srv}\"")));
                        ("HTTP/1.1 200 OK", "{\"shielded_balance\":5000}".to_string())
                    }
                    l if l.starts_with("POST /pop/commit ") => {
                        assert!(body_part.contains("\"validator_id\":0"));
                        ("HTTP/1.1 200 OK", "{\"challenge_id\":1}".to_string())
                    }
                    l if l.starts_with("POST /pop/submit ") => {
                        assert!(body_part.contains("\"challenge_id\":1"));
                        ("HTTP/1.1 200 OK", "{\"accepted\":true}".to_string())
                    }
                    other => (
                        "HTTP/1.1 404 Not Found",
                        format!("{{\"error\":\"unexpected: {other}\"}}"),
                    ),
                };

                let response = format!(
                    "{status_line}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                    resp_body.len()
                );
                stream.write_all(response.as_bytes()).expect("write resp");
                stream.flush().expect("flush resp");
            }
        });

        let rpc = WalletRpcClient::new(&format!("http://{addr}")).expect("create rpc client");
        assert!(rpc.register_account_auth(9, 8).unwrap().contains("\"registered\":8"));
        assert!(
            rpc.send_express_authenticated(9, 42, 750, exp_pad, &exp_tag)
                .unwrap()
                .contains("\"express_authed\":true")
        );
        assert!(
            rpc.send_shielded_authenticated(9, 1, 5, 300, sh_pad, &sh_tag)
                .unwrap()
                .contains("\"shielded_authed\":true")
        );
        assert!(
            rpc.get_private_balance(9, bal_pad, &bal_tag)
                .unwrap()
                .contains("\"shielded_balance\":5000")
        );
        assert!(
            rpc.pop_commit(r#"{"validator_id":0,"epoch":1}"#)
                .unwrap()
                .contains("\"challenge_id\":1")
        );
        assert!(
            rpc.pop_submit(r#"{"challenge_id":1,"proof":"ok"}"#)
                .unwrap()
                .contains("\"accepted\":true")
        );

        server.join().expect("mock auth server finished");
    }

    #[test]
    fn test_auth_domain_separation_and_signed_tx_rpc_methods() {
        use crate::ots_sig::{OtsMerkleTree, OtsSecretSeed, TxAuthProof, UnsignedTx};
        use crate::uss_it::{UssParams, UssSigningSlot};

        // Historical domain collision MUST remain permanently eliminated:
        // AUTH_DOMAIN_REGISTER (4) != AUTH_DOMAIN_P2P_TX (5).
        assert_eq!(AUTH_DOMAIN_REGISTER, 4);
        assert_eq!(AUTH_DOMAIN_P2P_TX, 5);
        assert_ne!(AUTH_DOMAIN_REGISTER, AUTH_DOMAIN_P2P_TX);
        let reg_tag = compute_wallet_auth_tag(AUTH_DOMAIN_REGISTER, 7, 16, 0, 0, 1, 12345, 67890);
        let p2p_tag = compute_wallet_auth_tag(AUTH_DOMAIN_P2P_TX, 7, 16, 0, 0, 1, 12345, 67890);
        assert_ne!(reg_tag, p2p_tag, "register and p2p_tx domains must never collide");

        let seed = OtsSecretSeed::from_master_seed(&[0x5Au8; 32]);
        let tree = OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), 4).unwrap();
        let sender = tree.address();
        let recip = VernamAddress::from_bytes([0x6Bu8; 32]);
        let tx = UnsignedTx::express(Network::Testnet, sender, recip, 500, 10_000, 0, 0);
        let sig = tree
            .sign_leaf_raw(&seed, 0, tx.domain, tx.chain_id, &tx.canonical_signing_bytes())
            .unwrap();
        let signed = SignedTx {
            tx,
            auth: TxAuthProof::OtsHash {
                sender_pubkey: tree.public_key(),
                sig,
            },
        };

        let uss_params = UssParams::full_dishonest_majority(4).unwrap();
        let uss_slot = UssSigningSlot::generate(0, uss_params).unwrap();
        let uss_share = uss_slot.derive_verifier_share(0).unwrap();
        let enroll_msg = crate::ots_sig::uss_share_enrollment_message(
            uss_share.verifier_x,
            &uss_share.to_bytes(),
        );
        let enroll_sig = tree
            .sign_leaf_raw(
                &seed,
                1,
                crate::ots_sig::TxDomain::KeyRotate,
                Network::Testnet.chain_id(),
                &enroll_msg,
            )
            .unwrap();
        let owner_pk = tree.public_key();

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let expected_addr_path = format!("GET /account/{} ", sender.to_bech32m(Network::Testnet));

        let server = thread::spawn(move || {
            for _ in 0..3 {
                let (mut stream, _) = listener.accept().unwrap();
                let mut req_buf = Vec::new();
                let mut tmp_buf = [0u8; 4096];
                loop {
                    let n = stream.read(&mut tmp_buf).unwrap();
                    if n == 0 {
                        break;
                    }
                    req_buf.extend_from_slice(&tmp_buf[..n]);
                    if let Some(hdr_end) = find_subslice(&req_buf, b"\r\n\r\n") {
                        let headers = std::str::from_utf8(&req_buf[..hdr_end]).unwrap();
                        let content_len: usize = headers
                            .lines()
                            .find_map(|l| {
                                let (k, v) = l.split_once(':')?;
                                if k.trim().eq_ignore_ascii_case("content-length") {
                                    v.trim().parse().ok()
                                } else {
                                    None
                                }
                            })
                            .unwrap_or(0);
                        if req_buf.len() >= hdr_end + 4 + content_len {
                            break;
                        }
                    }
                }
                let req_str = String::from_utf8_lossy(&req_buf);
                let first_line = req_str.lines().next().unwrap_or("");
                let body_part = req_str.split("\r\n\r\n").nth(1).unwrap_or("");

                let (status_line, resp_body) = if first_line.starts_with("POST /tx/signed ") {
                    assert!(body_part.contains("\"auth_tier\":2"));
                    assert!(body_part.contains("\"signed_tx_hex\":\""));
                    ("HTTP/1.1 200 OK", "{\"accepted\":true}".to_string())
                } else if first_line.starts_with(&expected_addr_path) {
                    (
                        "HTTP/1.1 200 OK",
                        "{\"balance\":5000,\"min_unused_leaf\":1}".to_string(),
                    )
                } else if first_line.starts_with("POST /uss/share ") {
                    assert!(body_part.contains("\"verifier_x\":1"));
                    assert!(body_part.contains("\"slot_id\":0"));
                    assert!(body_part.contains("\"owner_pubkey_hex\":\""));
                    assert!(body_part.contains("\"owner_sig_hex\":\""));
                    ("HTTP/1.1 200 OK", "{\"installed\":true}".to_string())
                } else {
                    ("HTTP/1.1 404 Not Found", "{\"error\":\"unexpected\"}".to_string())
                };
                let response = format!(
                    "{status_line}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                    resp_body.len()
                );
                stream.write_all(response.as_bytes()).unwrap();
                stream.flush().unwrap();
            }
        });

        let rpc = WalletRpcClient::new(&format!("http://{addr}")).unwrap();
        assert!(rpc.submit_signed_tx(&signed).unwrap().contains("\"accepted\":true"));
        assert!(
            rpc.get_account_state(&sender, Network::Testnet)
                .unwrap()
                .contains("\"min_unused_leaf\":1")
        );
        assert!(
            rpc.submit_uss_verifier_share(&sender, &uss_share, &owner_pk, &enroll_sig)
                .unwrap()
                .contains("\"installed\":true")
        );
        server.join().unwrap();
    }

    #[test]
    fn test_m10_shamir_threshold_no_downgrade_and_loopback_host_check() {
        let tmp = TempWalletDir::new("m10_threshold");
        let mut cfg = WalletConfig::default();
        cfg.shamir_threshold = 1;
        assert!(matches!(
            VernamWallet::create_with_config(tmp.path(), "bad_t", 1, 4, 2, DEFAULT_NODE_URL, cfg),
            Err(WalletError::InvalidConfig(_))
        ));

        // 2 validators with threshold 3 (or 2 >= num_validators) MUST fail closed on shielded
        // transfer instead of clamping threshold down to 1!
        let tmp2 = TempWalletDir::new("m10_small_n");
        let mut w2 = VernamWallet::create(tmp2.path(), "small_n", 1, 2, 2, DEFAULT_NODE_URL)
            .expect("create express wallet with 2 validators");
        w2.metadata.local_shielded_balance = 1_000;
        assert!(matches!(
            w2.prepare_shielded_transfer(0, 1, 100),
            Err(WalletError::InvalidConfig(_))
        ));

        // M-10: Pre-resolution `"localhost"` string is NOT blindly trusted by `is_loopback_host`.
        assert!(!is_loopback_host("localhost"));
        assert!(is_loopback_host("127.0.0.1"));
        assert!(is_loopback_host("::1"));
        assert!(!is_loopback_host("10.0.0.1"));
    }

    #[test]
    fn test_r5_h05_m10_m11_wallet_regressions() {
        let tmp = TempWalletDir::new("r5_h05_m10_m11");
        let pw = b"wallet-auth-passphrase";
        let mut w = VernamWallet::create_with_passphrase(
            tmp.path(),
            "r5_wallet",
            7,
            3,
            3,
            DEFAULT_NODE_URL,
            WalletConfig::default(),
            Some(pw),
        )
        .expect("create encrypted wallet");

        // H-05 #1: Provision, burn, and verify re-importing a previously burned pad_id is REJECTED
        // across restarts (prevents two-time CW key recovery!).
        let k1 = (501u64, 0x1111_2222_3333_4444u128, 0x5555_6666_7777_8888u128);
        let k2 = (502u64, 0x2222_3333_4444_5555u128, 0x6666_7777_8888_9999u128);
        w.store_auth_keys(&[k1, k2]).unwrap();
        let (p1, t1) = w
            .sign_express_auth_bound(1, 99, 1000, 10, 0, 500)
            .unwrap();
        assert_eq!(p1, 501);
        assert!(w.is_auth_pad_burned(501));
        assert!(w.store_auth_keys(&[k1]).is_err());

        // Bound tag changes if chain_id, fee, nonce, expiry, or proof_commitment changes!
        let t_chain1 = compute_wallet_auth_tag_bound(
            AUTH_DOMAIN_EXPRESS, 1, 7, 99, 1000, 0, 10, 0, 500, &[0u8; 32], 501, k1.1, k1.2,
        )
        .unwrap();
        assert_eq!(bytes_to_hex(&t_chain1), t1);
        let t_chain2 = compute_wallet_auth_tag_bound(
            AUTH_DOMAIN_EXPRESS, 2, 7, 99, 1000, 0, 10, 0, 500, &[0u8; 32], 501, k1.1, k1.2,
        )
        .unwrap();
        let t_fee2 = compute_wallet_auth_tag_bound(
            AUTH_DOMAIN_EXPRESS, 1, 7, 99, 1000, 0, 999, 0, 500, &[0u8; 32], 501, k1.1, k1.2,
        )
        .unwrap();
        assert_ne!(t_chain1, t_chain2);
        assert_ne!(t_chain1, t_fee2);

        // H-05 #2: Reopen requires right passphrase and preserves burned pad_id=501; deleting
        // auth_keys.bin fails closed!
        drop(w);
        assert!(VernamWallet::open_with_passphrase(
            tmp.path(),
            WalletConfig::default(),
            Some(b"wrong-pw"),
        )
        .is_err());
        let mut reopened = VernamWallet::open_with_passphrase(
            tmp.path(),
            WalletConfig::default(),
            Some(pw),
        )
        .expect("reopen encrypted wallet");
        assert!(reopened.is_auth_pad_burned(501));
        assert!(reopened.store_auth_keys(&[k1]).is_err());

        // M-11: Express overdraft fails closed BEFORE popping any pad pages!
        assert_eq!(reopened.remaining_pages(), 3);
        assert!(matches!(
            reopened.prepare_express_transfer(99, 500),
            Err(WalletError::InsufficientBalance { lane: "express", .. })
        ));
        assert_eq!(reopened.remaining_pages(), 3);

        // H-05 / H-14 ExpressPayloadV2 roundtrip, open_with_page / open_v2_with_page & loopback enforcement:
        reopened.sync_balances(1_000, 0).unwrap();
        let v0_page0 = reopened
            .pad_book(0)
            .unwrap()
            .peek_unused(0)
            .unwrap()
            .duplicate_for_peer();
        assert!(matches!(
            reopened.prepare_express_transfer_v2(1, 99, 950, 100, 500),
            Err(WalletError::InsufficientBalance { lane: "express", .. })
        ));
        let b2 = reopened
            .prepare_express_transfer_v2(1, 99, 900, 50, 500)
            .unwrap();
        assert_eq!(b2.chain_id, 1);
        assert_eq!(b2.fee, 50);
        assert_eq!(b2.expiry_height, 500);
        let p2 = b2.validator_frames[0]
            .open_v2_with_page(v0_page0.duplicate_for_peer())
            .unwrap();
        assert_eq!(p2.chain_id, 1);
        assert_eq!(p2.fee, 50);
        assert_eq!(p2.expiry_height, 500);
        let p1_compat = b2.validator_frames[0].open_with_page(v0_page0).unwrap();
        assert_eq!(p1_compat.amount, 900);
        assert_eq!(reopened.metadata().local_express_balance, 50);

        // H-14 / MED-09 regression: legacy CW-MAC express & private RPC calls MUST reject non-loopback plaintext HTTP!
        let remote_rpc = WalletRpcClient::new("http://192.0.2.10:8080").unwrap();
        assert!(remote_rpc.send_express(0, 1, 100, 0, 0, "aa", "bb").is_err());
        assert!(remote_rpc.send_express_authenticated(0, 1, 100, 1, "aa").is_err());
        assert!(remote_rpc.send_express_bound(1, 0, 1, 100, 0, 0, 0, 1, "aa").is_err());
        assert!(remote_rpc.send_express_bound_with_frames(&b2, "deadbeef", 1, "aa").is_err());
        assert!(remote_rpc.send_shielded(0, 0, 1, 100).is_err());
        assert!(remote_rpc.send_shielded_authenticated(0, 0, 1, 100, 1, "aa").is_err());
        assert!(remote_rpc.get_private_balance(0, 1, "aa").is_err());
        assert!(remote_rpc.get_private_balance_bound(1, 0, 1, 100, 1, "aa").is_err());

        drop(reopened);

        // HIGH-05 regression: passphrase-encrypted VernamWallet MUST encrypt pad_v*.bin with
        // external KEK (opening pad_v0.bin without KEK via WalPadBook::open MUST fail closed,
        // and deleting pad_v0.bin.hwm MUST fail closed on VernamWallet::open_with_passphrase!).
        let pad0_path = VernamWallet::pad_book_path(tmp.path(), 0);
        assert!(
            WalPadBook::open(&pad0_path).is_err(),
            "HIGH-05: encrypted wallet pad_v0.bin must NOT open without external KEK"
        );
        let pad0_hwm = WalPadBook::hwm_path_for(&pad0_path);
        let saved_hwm = fs::read(&pad0_hwm).unwrap();
        fs::remove_file(&pad0_hwm).unwrap();
        assert!(
            VernamWallet::open_with_passphrase(tmp.path(), WalletConfig::default(), Some(pw))
                .is_err(),
            "HIGH-05: missing pad_v0.bin.hwm must fail closed on wallet reopen"
        );
        fs::write(&pad0_hwm, &saved_hwm).unwrap();
        // Restoring .hwm allows clean reopen with the right passphrase!
        let ok_again =
            VernamWallet::open_with_passphrase(tmp.path(), WalletConfig::default(), Some(pw))
                .expect("restoring hwm permits clean reopen");
        drop(ok_again);

        // Deleting auth_keys.bin MUST fail closed on reopen!
        fs::remove_file(VernamWallet::auth_keys_path(tmp.path())).unwrap();
        assert!(VernamWallet::open_with_passphrase(
            tmp.path(),
            WalletConfig::default(),
            Some(pw),
        )
        .is_err());

        // M-10: Duplicate JSON keys and trailing garbage MUST be rejected by parse_json_u64/str!
        assert_eq!(
            parse_json_u64("{\"min_unused_leaf\":0,\"min_unused_leaf\":99}", "min_unused_leaf"),
            None
        );
        assert_eq!(
            parse_json_u64("{\"min_unused_leaf\":5} trailing", "min_unused_leaf"),
            None
        );
        assert_eq!(
            parse_json_u64("{\"min_unused_leaf\":5,\"other\":1}", "min_unused_leaf"),
            Some(5)
        );
    }

    #[test]
    fn test_r10_m10_m11_l11_wallet_regressions() {
        // L-11: compute_wallet_auth_tag_checked MUST reject non-canonical r >= PRIME_P!
        assert!(
            compute_wallet_auth_tag_checked(AUTH_DOMAIN_EXPRESS, 1, 2, 3, 4, 5, PRIME_P, 1).is_err(),
            "L-11: r == PRIME_P must fail closed"
        );
        assert!(
            compute_wallet_auth_tag_checked(AUTH_DOMAIN_EXPRESS, 1, 2, 3, 4, 5, PRIME_P + 7, 1)
                .is_err(),
            "L-11: r > PRIME_P must fail closed"
        );

        // L-11: extract_peer_addrs_from_json must cap discovered peers at MAX_DISCOVERED_FAILOVER_PEERS.
        let mut many_peers = String::from("[");
        for i in 0..40 {
            if i > 0 {
                many_peers.push(',');
            }
            many_peers.push_str(&format!("{{\"addr\":\"http://127.0.0.1:{}\"}}", 9000 + i));
        }
        many_peers.push(']');
        let extracted = extract_peer_addrs_from_json(&many_peers);
        assert_eq!(extracted.len(), MAX_DISCOVERED_FAILOVER_PEERS);

        // M-11: Tampering with wallet.meta (e.g. changing num_validators or node_url) MUST fail MAC check!
        let tmp = TempWalletDir::new("r10_m11_meta_mac");
        let pw = b"meta-mac-passphrase";
        let w = VernamWallet::create_with_passphrase(
            tmp.path(),
            "meta_mac_w",
            9,
            4,
            2,
            DEFAULT_NODE_URL,
            WalletConfig::default(),
            Some(pw),
        )
        .expect("create wallet");
        drop(w);
        let meta_path = VernamWallet::metadata_path(tmp.path());
        let orig_meta = fs::read_to_string(&meta_path).unwrap();
        assert!(orig_meta.contains("meta_mac="));
        let tampered_meta = orig_meta.replace("num_validators=4", "num_validators=1");
        fs::write(&meta_path, &tampered_meta).unwrap();
        assert!(
            VernamWallet::open_with_passphrase(tmp.path(), WalletConfig::default(), Some(pw))
                .is_err(),
            "M-11: tampered wallet.meta must fail MAC verification"
        );
        // Oversized num_validators must be rejected before Vec::with_capacity OOM!
        let oom_meta = orig_meta.replace("num_validators=4", "num_validators=999999999999");
        assert!(WalletMetadata::from_kv_str(&oom_meta).is_err());

        // Restore valid meta and verify M-10 symlink protection on auth_keys.bin!
        fs::write(&meta_path, &orig_meta).unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            let victim = tmp.path().join("innocent_target.txt");
            fs::write(&victim, b"KEEP_INTACT_12345").unwrap();
            let ak_path = VernamWallet::auth_keys_path(tmp.path());
            let mut reopened =
                VernamWallet::open_with_passphrase(tmp.path(), WalletConfig::default(), Some(pw))
                    .unwrap();
            fs::remove_file(&ak_path).unwrap();
            symlink(&victim, &ak_path).unwrap();
            reopened
                .store_auth_keys(&[(777, 12345, 67890)])
                .expect("atomic rename replaces symlink safely");
            assert_eq!(
                fs::read(&victim).unwrap(),
                b"KEEP_INTACT_12345",
                "M-10: symlink target must NOT be zero-overwritten by save_auth_keys_atomic"
            );
        }
    }

    #[test]
    fn test_r11_h11_m19_m20_l12_l13_wallet_regressions() {
        // H-11: IPv4-mapped IPv6, IPv4-compatible IPv6, CGNAT 100.64.0.0/10, and 0.0.0.0/8
        // MUST all be rejected by remote failover SSRF guard!
        assert!(!is_safe_remote_failover_target("::ffff:127.0.0.1", 8080));
        assert!(!is_safe_remote_failover_target("::ffff:169.254.169.254", 80));
        assert!(!is_safe_remote_failover_target("::ffff:10.0.0.1", 8080));
        assert!(!is_safe_remote_failover_target("::ffff:100.64.0.1", 8080));
        assert!(!is_safe_remote_failover_target("::127.0.0.1", 8080));
        assert!(!is_safe_remote_failover_target("100.64.0.1", 8080));
        assert!(!is_safe_remote_failover_target("100.127.255.254", 8080));
        assert!(!is_safe_remote_failover_target("0.0.0.1", 8080));
        assert!(is_safe_remote_failover_target("1.1.1.1", 8080));
        assert!(is_safe_remote_failover_target("2606:4700:4700::1111", 8080));

        // L-12: WalletMetadata::load MUST fail closed when meta_mac= line is stripped!
        let tmp = TempWalletDir::new("r11_wallet_reg");
        let w = VernamWallet::create(
            tmp.path(),
            "r11_w",
            1,
            4,
            4,
            DEFAULT_NODE_URL,
        )
        .expect("create dev wallet");
        drop(w);
        let meta_path = VernamWallet::metadata_path(tmp.path());
        let orig_meta = fs::read_to_string(&meta_path).unwrap();
        let stripped_meta: String = orig_meta
            .lines()
            .filter(|l| !l.starts_with("meta_mac="))
            .map(|l| format!("{l}\n"))
            .collect();
        fs::write(&meta_path, &stripped_meta).unwrap();
        assert!(
            WalletMetadata::load(&meta_path).is_err(),
            "L-12: WalletMetadata::load must reject wallet.meta missing meta_mac"
        );
        fs::write(&meta_path, &orig_meta).unwrap();
        WalletMetadata::load(&meta_path).expect("restored wallet.meta with valid MAC loads");

        // M-19: Symlink at auth_keys.bin MUST fail closed via O_NOFOLLOW in load_auth_keys!
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            let ak_path = VernamWallet::auth_keys_path(tmp.path());
            let ak_backup = tmp.path().join("ak_backup.bin");
            fs::rename(&ak_path, &ak_backup).unwrap();
            symlink(&ak_backup, &ak_path).unwrap();
            assert!(
                load_auth_keys(&ak_path, None).is_err(),
                "M-19: symlink auth_keys.bin must be rejected by O_NOFOLLOW"
            );
            fs::remove_file(&ak_path).unwrap();
            fs::rename(&ak_backup, &ak_path).unwrap();
        }

        // M-20: Misaligned burned holes across validator pad books MUST advance to the lowest
        // common unused page_id instead of deadlocking with PadExhausted!
        let mut w_m20 = VernamWallet::open(tmp.path()).expect("reopen wallet");
        // Burn page 0 on validator 0, and burn page 1 on validator 1 -> lowest common unused is 2!
        w_m20.pad_books[0].burn(0).unwrap();
        w_m20.pad_books[1].burn(1).unwrap();
        assert_eq!(
            w_m20.find_common_unused_page_id().expect("M-20 must find common page 2"),
            2
        );
    }

    #[test]
    fn test_r12_m13_l09_l10_wallet_regressions() {
        // M-13: Loopback-seed failover target filter MUST allow loopback & public IPs while
        // strictly blocking cloud IMDS (169.254.169.254), RFC1918 LAN, CGNAT, 0.0.0.0/8,
        // IPv6 ULA/link-local, and IPv4-mapped internal IPv6!
        assert!(
            resolve_safe_loopback_seed_failover_target("127.0.0.1", 8081).is_some(),
            "M-13: loopback peer must remain allowed for loopback seed"
        );
        assert!(
            resolve_safe_loopback_seed_failover_target("::1", 8081).is_some(),
            "M-13: IPv6 loopback peer must remain allowed for loopback seed"
        );
        assert!(
            resolve_safe_loopback_seed_failover_target("1.1.1.1", 8080).is_some(),
            "M-13: public remote peer must remain allowed for loopback seed"
        );
        for blocked in [
            "169.254.169.254",
            "10.0.0.5",
            "172.16.0.10",
            "192.168.1.1",
            "100.64.0.1",
            "0.0.0.0",
            "fc00::1",
            "fe80::1",
            "::ffff:169.254.169.254",
            "::ffff:10.0.0.1",
        ] {
            assert!(
                resolve_safe_loopback_seed_failover_target(blocked, 80).is_none(),
                "M-13: loopback-seed failover must block SSRF target {blocked}"
            );
        }

        // L-10: VernamWallet::open_with_passphrase MUST reject empty passphrase on all builds.
        let tmp = TempWalletDir::new("r12_l09_l10");
        let w = VernamWallet::create_with_passphrase(
            tmp.path(),
            "r12wallet",
            1,
            4,
            4,
            "http://127.0.0.1:8080",
            WalletConfig::default(),
            Some(b"r12-wallet-pw"),
        )
        .unwrap();
        drop(w);
        assert!(
            VernamWallet::open_with_passphrase(
                tmp.path(),
                WalletConfig::default(),
                Some(b""),
            )
            .is_err(),
            "L-10: open_with_passphrase must reject empty passphrase"
        );

        // L-09: Symlink wallet directory MUST be rejected without modifying target dir permissions,
        // and `.wallet.lock` must be enforced as a regular file with mode 0o600!
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            let lock_mode = fs::metadata(tmp.path().join(".wallet.lock"))
                .unwrap()
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(lock_mode, 0o600, "L-09: .wallet.lock must have mode 0o600");

            // Symlink at .wallet.lock -> must fail closed!
            let lock_path = tmp.path().join(".wallet.lock");
            let victim = tmp.path().join("victim_lock.txt");
            fs::write(&victim, b"UNTOUCHED").unwrap();
            fs::set_permissions(&victim, fs::Permissions::from_mode(0o644)).unwrap();
            fs::remove_file(&lock_path).unwrap();
            symlink(&victim, &lock_path).unwrap();
            assert!(
                acquire_wallet_lock(tmp.path()).is_err(),
                "L-09: symlink .wallet.lock must fail closed"
            );
            assert_eq!(
                fs::metadata(&victim).unwrap().permissions().mode() & 0o777,
                0o644,
                "L-09: symlink target permissions must not be modified"
            );
            fs::remove_file(&lock_path).unwrap();

            // Symlink wallet dir -> must fail closed without chmodding target dir!
            let target_dir = tmp.path().join("target_dir_755");
            fs::create_dir_all(&target_dir).unwrap();
            fs::set_permissions(&target_dir, fs::Permissions::from_mode(0o755)).unwrap();
            let link_dir = tmp.path().join("symlink_wallet_dir");
            symlink(&target_dir, &link_dir).unwrap();
            assert!(
                VernamWallet::create_with_passphrase(
                    &link_dir,
                    "symwallet",
                    2,
                    4,
                    2,
                    "http://127.0.0.1:8080",
                    WalletConfig::default(),
                    Some(b"r12-wallet-pw"),
                )
                .is_err(),
                "L-09: create_with_passphrase must reject symlink wallet dir"
            );
            assert_eq!(
                fs::metadata(&target_dir).unwrap().permissions().mode() & 0o777,
                0o755,
                "L-09: symlink wallet dir target permissions must remain unchanged"
            );
        }
    }

    #[test]
    fn test_r14_l17_rejects_loose_unix_permissions_on_auth_keys_and_wallet_meta() {
        #[cfg(unix)]
        {
            let tmp = TempWalletDir::new("r14_l17_perms");
            let pw = b"r14-l17-passphrase";
            let wallet = VernamWallet::create_with_passphrase(
                tmp.path(),
                "l17",
                2,
                4,
                1,
                DEFAULT_NODE_URL,
                WalletConfig::default(),
                Some(pw),
            )
            .expect("create wallet");
            drop(wallet);

            // 1. Group/world-readable auth_keys.bin -> must fail closed!
            let ak_path = VernamWallet::auth_keys_path(tmp.path());
            fs::set_permissions(&ak_path, fs::Permissions::from_mode(0o644)).unwrap();
            assert!(
                VernamWallet::open_with_passphrase(tmp.path(), WalletConfig::default(), Some(pw))
                    .is_err(),
                "L-17: group/world-readable auth_keys.bin must fail closed"
            );
            fs::set_permissions(&ak_path, fs::Permissions::from_mode(0o600)).unwrap();

            // 2. Group/world-readable wallet.meta -> must fail closed!
            let meta_path = VernamWallet::metadata_path(tmp.path());
            fs::set_permissions(&meta_path, fs::Permissions::from_mode(0o640)).unwrap();
            assert!(
                WalletMetadata::load_with_mac(&meta_path).is_err(),
                "L-17: group-readable wallet.meta must fail closed"
            );
            fs::set_permissions(&meta_path, fs::Permissions::from_mode(0o600)).unwrap();

            // 3. Restored 0600 permissions open cleanly!
            VernamWallet::open_with_passphrase(tmp.path(), WalletConfig::default(), Some(pw))
                .expect("0600 permissions must open cleanly");
        }
    }

    #[test]
    fn test_r15_med6_low3_wallet_security() {
        let tmp = TempWalletDir::new("r15_med6_low3");
        let pw = b"r15-wallet-passphrase";
        let mut w = VernamWallet::create_with_passphrase(
            tmp.path(),
            "r15w",
            3,
            4,
            2,
            DEFAULT_NODE_URL,
            WalletConfig::default(),
            Some(pw),
        )
        .expect("create encrypted wallet");
        w.store_auth_keys(&[(10, 111, 222), (11, 333, 444)])
            .expect("store auth keys");
        drop(w);

        // LOW-3: Unauthenticated `WalletMetadata::load` MUST reject passphrase-protected wallet.meta!
        let meta_path = VernamWallet::metadata_path(tmp.path());
        let err_low3 = WalletMetadata::load(&meta_path)
            .expect_err("LOW-3: WalletMetadata::load must reject encrypted metadata without passphrase");
        assert!(
            err_low3.to_string().contains("LOW-3"),
            "unexpected LOW-3 error: {err_low3}"
        );
        assert!(
            WalletMetadata::load_authenticated(&meta_path, Some(b"wrong-pass")).is_err(),
            "LOW-3: load_authenticated must reject wrong passphrase"
        );
        let auth_meta = WalletMetadata::load_authenticated(&meta_path, Some(pw))
            .expect("LOW-3: load_authenticated with valid passphrase must succeed");
        assert_eq!(auth_meta.account_id, 3);

        // MED-6: Snapshot `auth_keys.bin` BEFORE burning pad_id=10, then burn pad_id=10, then
        // roll back ONLY `auth_keys.bin` to the pre-burn snapshot -> MUST fail closed on reopen!
        let ak_path = VernamWallet::auth_keys_path(tmp.path());
        let ak_snapshot = fs::read(&ak_path).unwrap();
        {
            let mut w2 =
                VernamWallet::open_with_passphrase(tmp.path(), WalletConfig::default(), Some(pw))
                    .unwrap();
            let (used_id, _tag) = w2.sign_express_auth_bound(1, 7, 100, 1, 0, 100).unwrap();
            assert_eq!(used_id, 10);
        }
        // Roll back `auth_keys.bin` to pre-burn snapshot while `auth_keys.bin.hwm` remains at burned=1!
        fs::write(&ak_path, &ak_snapshot).unwrap();
        let err_rb =
            VernamWallet::open_with_passphrase(tmp.path(), WalletConfig::default(), Some(pw))
                .expect_err("MED-6: auth_keys.bin snapshot rollback must fail closed against .hwm!");
        assert!(
            err_rb.to_string().contains("MED-6"),
            "expected MED-6 rollback error, got: {err_rb}"
        );
        // Deleting `auth_keys.bin.hwm` also fails closed!
        fs::remove_file(auth_keys_hwm_path(&ak_path)).unwrap();
        let err_no_hwm =
            VernamWallet::open_with_passphrase(tmp.path(), WalletConfig::default(), Some(pw))
                .expect_err("MED-6: deleting auth_keys.bin.hwm must fail closed");
        assert!(
            err_no_hwm.to_string().contains("MED-6"),
            "expected MED-6 missing hwm error, got: {err_no_hwm}"
        );
    }

    #[test]
    fn test_r16_h01_m17_l15_hwm_downgrade_crash_heal_and_meta_guard() {
        let tmp = TempWalletDir::new("r16_h01_m17_l15");
        let pw: &[u8] = b"strong-mainnet-passphrase-r16";
        let mut w = VernamWallet::create_with_passphrase(
            tmp.path(),
            "r16-test",
            42,
            4,
            8,
            "http://127.0.0.1:8080",
            WalletConfig::default(),
            Some(pw),
        )
        .unwrap();
        w.store_auth_keys(&[(1, 111, 222), (2, 333, 444)]).unwrap();

        let ak_path = tmp.path().join("auth_keys.bin");
        let hwm_path = auth_keys_hwm_path(&ak_path);
        let snap_ak_0 = fs::read(&ak_path).unwrap();
        let snap_hwm_0 = fs::read(&hwm_path).unwrap();

        // Burn 1 auth key -> auth_keys.bin & auth_keys.bin.hwm now record 1 burned key.
        let _ = w.sign_balance_auth().unwrap();
        let snap_ak_1 = fs::read(&ak_path).unwrap();
        drop(w);

        // 1. H-01: Attacker without knowing `pw` rolls back `auth_keys.bin` to 0 burns and writes
        //    a forged `flags = 0, kdf_rounds = 1` HWM MAC'd under `derive_keystore_keys(None, ...)`.
        fs::write(&ak_path, &snap_ak_0).unwrap();
        {
            let empty_burned = BTreeSet::<u64>::new();
            let burned_hash = compute_burned_set_hash(&empty_burned);
            let salt = [0x5Au8; 32];
            let (_, raw_mac) = derive_keystore_keys(None, &salt, 1);
            let mut forged = [0u8; AUTH_KEYS_HWM_LEN];
            forged[0..8].copy_from_slice(AUTH_KEYS_HWM_MAGIC);
            forged[8..12].copy_from_slice(&0u32.to_le_bytes()); // flags = 0 (unencrypted!)
            forged[12..16].copy_from_slice(&1u32.to_le_bytes()); // kdf_rounds = 1
            forged[16..48].copy_from_slice(&salt);
            forged[48..56].copy_from_slice(&0u64.to_le_bytes());
            forged[56..64].copy_from_slice(&0u64.to_le_bytes());
            forged[64..96].copy_from_slice(&burned_hash);
            let mac = auth_keys_hwm_mac(&raw_mac, &forged[0..96]);
            forged[96..128].copy_from_slice(&mac);
            fs::write(&hwm_path, &forged).unwrap();
        }
        let err_h01 =
            VernamWallet::open_with_passphrase(tmp.path(), WalletConfig::default(), Some(pw))
                .expect_err("H-01: forged unencrypted HWM MUST fail closed when passphrase supplied");
        assert!(
            err_h01.to_string().contains("H-01"),
            "expected H-01 downgrade rejection, got: {err_h01}"
        );

        // 2. M-17: Simulate crash AFTER committing `auth_keys.bin` (1 burn) and BEFORE updating
        //    `auth_keys.bin.hwm` (still at 0 burns) -> open MUST succeed and forward-heal HWM!
        fs::write(&ak_path, &snap_ak_1).unwrap();
        fs::write(&hwm_path, &snap_hwm_0).unwrap();
        let w_healed =
            VernamWallet::open_with_passphrase(tmp.path(), WalletConfig::default(), Some(pw))
                .expect("M-17: crash after auth_keys.bin commit must forward-heal HWM cleanly");
        assert_eq!(w_healed.remaining_auth_keys(), 1);
        drop(w_healed);

        // After forward-healing, rolling `auth_keys.bin` back to 0 burns MUST now fail closed!
        fs::write(&ak_path, &snap_ak_0).unwrap();
        let err_rb =
            VernamWallet::open_with_passphrase(tmp.path(), WalletConfig::default(), Some(pw))
                .expect_err("M-17: rollback after HWM forward-heal must fail closed");
        assert!(
            err_rb.to_string().contains("MED-6"),
            "expected MED-6 rollback error after heal, got: {err_rb}"
        );

        // 3. L-15: `WalletMetadata::load_authenticated` refuses unencrypted metadata when a
        //    passphrase is supplied!
        let tmp_plain = TempWalletDir::new("r16_l15_plain");
        let _w_plain = VernamWallet::create(
            tmp_plain.path(),
            "plain",
            7,
            4,
            8,
            "http://127.0.0.1:8080",
        )
        .unwrap();
        let plain_meta_path = tmp_plain.path().join("wallet.meta");
        let err_l15 = WalletMetadata::load_authenticated(&plain_meta_path, Some(pw))
            .expect_err("L-15: unencrypted wallet.meta must reject supplied passphrase");
        assert!(
            err_l15.to_string().contains("L-15"),
            "expected L-15 rejection, got: {err_l15}"
        );
    }
}
