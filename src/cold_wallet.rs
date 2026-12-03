//! 100% Air-Gapped Cold-Wallet Workflow, Watch-Only Wallets, and Transferable TX Envelopes
//! for Vernam (`VRNM`).
//!
//! Zero external crates, zero `unsafe` code.
//!
//! # End-to-End Air-Gapped Flow
//! 1. **Offline Keygen (air-gapped machine, 0 network)**:
//!    - [`airgapped_keygen_ots`] or [`airgapped_keygen_hybrid`] generates keys using hardware QRNG /
//!      OS entropy, creates `OtsKeystoreWal` (+ `UssWalBook` in Hybrid mode), writes
//!      `watch_only.json` (zero spend secrets!), and exports per-verifier `UssVerifierExportBundle`
//!      files so each validator receives ONLY its own independent Pure-IT share.
//!    - Prints the deterministic `vrnm1...` address - ready to receive funds immediately!
//! 2. **Online Watch-Only Preparation (online machine, 0 spend secrets)**:
//!    - [`WatchOnlyWallet::load_json`] imports `watch_only.json` and builds an [`UnsignedTxFile`]
//!      containing the canonical [`UnsignedTx`] plus the on-chain `min_unused_leaf` high-water mark.
//! 3. **Offline Air-Gapped Signing (air-gapped machine, 0 network)**:
//!    - [`airgapped_sign_tx_file`] / [`airgapped_sign_hybrid_tx_file`] loads `unsigned_tx.json`,
//!      runs the backup-restore fast-forward guard, WAL-burns the leaf (`fsync` BEFORE emit), and
//!      writes a self-authenticating [`SignedTxFile`] (`signed_tx.json`).
//! 4. **Untrusted Online Broadcast & Universal Verification**:
//!    - Any online node broadcasts `signed_tx.json`. Even a 100% malicious RPC node cannot alter
//!      recipient/amount/fee/nonce, replay the leaf, or steal future funds.

use std::fs::{self, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};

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

/// Maximum JSON transfer envelope size (`watch_only.json`, `unsigned_tx.json`, `signed_tx.json`,
/// `session_delegation.json`) to prevent OOM on untrusted files (M-9).
const MAX_TRANSFER_JSON_BYTES: usize = 1024 * 1024; // 1 MiB

/// Maximum encrypted per-verifier USS share export file size (`uss_vk_v*.bin`) (M-9).
const MAX_USS_VERIFIER_EXPORT_BYTES: usize = 16 * 1024 * 1024; // 16 MiB

/// Bounded regular-file read refusing symlinks (`O_NOFOLLOW`) and files exceeding `max_bytes` (M-9).
fn read_file_bounded(path: &Path, max_bytes: usize) -> Result<Vec<u8>, OtsError> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    if UNIX_O_NOFOLLOW != 0 {
        opts.custom_flags(UNIX_O_NOFOLLOW);
    }
    let file = opts.open(path)?;
    let meta = file.metadata()?;
    if !meta.file_type().is_file() {
        return Err(OtsError::InvalidEncoding(format!(
            "transfer file {} must be a regular file",
            path.display()
        )));
    }
    let limit_u64 = (max_bytes as u64).saturating_add(1);
    let mut buf = Vec::new();
    file.take(limit_u64).read_to_end(&mut buf)?;
    if buf.len() > max_bytes {
        return Err(OtsError::InvalidEncoding(format!(
            "transfer file {} exceeds maximum allowed size of {} bytes",
            path.display(),
            max_bytes
        )));
    }
    Ok(buf)
}

fn read_string_bounded(path: &Path, max_bytes: usize) -> Result<String, OtsError> {
    let bytes = read_file_bounded(path, max_bytes)?;
    String::from_utf8(bytes)
        .map_err(|_| OtsError::InvalidEncoding("transfer file is not valid UTF-8".into()))
}

/// Returns `true` if `ch` is a Unicode control character (including ASCII C0, DEL, C1 CSI `\u009b`)
/// or a BiDi override/isolate control character that can spoof terminal displays (L-10).
#[inline]
fn is_forbidden_control_or_bidi(ch: char) -> bool {
    ch.is_control()
        || matches!(
            ch,
            '\u{061C}'
                | '\u{200E}'
                | '\u{200F}'
                | '\u{202A}'..='\u{202E}'
                | '\u{2066}'..='\u{2069}'
        )
}

/// Validate a displayable watch-only wallet name (L-10).
pub fn validate_watch_wallet_name(name: &str) -> Result<(), OtsError> {
    if name.is_empty() || name.len() > 128 {
        return Err(OtsError::InvalidEncoding(
            "watch-only wallet 'name' must be 1..=128 bytes".into(),
        ));
    }
    if name.chars().any(is_forbidden_control_or_bidi) {
        return Err(OtsError::InvalidEncoding(
            "watch-only wallet 'name' contains forbidden control or BiDi characters".into(),
        ));
    }
    Ok(())
}

use crate::address::{Network, VernamAddress};
use crate::ots_session::{SessionDelegationCert, SessionDelegationHeader, SessionLane};
use crate::ots_sig::{
    AuthTier, OtsError, OtsPublicKey, SignedTx, UnsignedTx,
};
use crate::ots_wal::OtsKeystoreWal;
use crate::uss_it::{UssParams, UssVerifierShare, UssWalBook};

// ============================================================================
// Hex & Minimal JSON Helpers (Zero External Crates)
// ============================================================================

fn bytes_to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn hex_to_bytes(hex: &str) -> Result<Vec<u8>, OtsError> {
    let trimmed = hex.trim().strip_prefix("0x").unwrap_or(hex.trim());
    let raw = trimmed.as_bytes();
    if !raw.len().is_multiple_of(2) {
        return Err(OtsError::InvalidEncoding("odd hex length".into()));
    }
    let mut out = Vec::with_capacity(raw.len() / 2);
    for pair in raw.chunks_exact(2) {
        let hi = nibble(pair[0])?;
        let lo = nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

#[inline]
fn nibble(b: u8) -> Result<u8, OtsError> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(OtsError::InvalidEncoding("invalid hex character".into())),
    }
}

fn escape_json(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

#[derive(Debug, Clone)]
enum JsonVal {
    Str(String),
    U64(u64),
    Null,
    Bool,
}

/// Structural pure-std JSON object parser (no substring `.find()` spoofing, M-04).
fn parse_json_object(json: &str) -> Result<std::collections::BTreeMap<String, JsonVal>, OtsError> {
    let bytes = json.as_bytes();
    let mut pos = 0usize;

    let skip_ws = |p: &mut usize| {
        while *p < bytes.len() && bytes[*p].is_ascii_whitespace() {
            *p += 1;
        }
    };

    let parse_string = |p: &mut usize| -> Result<String, OtsError> {
        if *p >= bytes.len() || bytes[*p] != b'"' {
            return Err(OtsError::InvalidEncoding("expected JSON string".into()));
        }
        *p += 1;
        let mut out = String::new();
        while *p < bytes.len() {
            let b = bytes[*p];
            if b == b'"' {
                *p += 1;
                return Ok(out);
            }
            if b == b'\\' {
                *p += 1;
                if *p >= bytes.len() {
                    return Err(OtsError::InvalidEncoding("unterminated JSON escape".into()));
                }
                match bytes[*p] {
                    b'"' => {
                        out.push('"');
                        *p += 1;
                    }
                    b'\\' => {
                        out.push('\\');
                        *p += 1;
                    }
                    b'/' => {
                        out.push('/');
                        *p += 1;
                    }
                    b'n' => {
                        out.push('\n');
                        *p += 1;
                    }
                    b'r' => {
                        out.push('\r');
                        *p += 1;
                    }
                    b't' => {
                        out.push('\t');
                        *p += 1;
                    }
                    b'u' => {
                        if *p + 5 > bytes.len() {
                            return Err(OtsError::InvalidEncoding("truncated \\u escape".into()));
                        }
                        let hex_str = std::str::from_utf8(&bytes[*p + 1..*p + 5])
                            .map_err(|_| OtsError::InvalidEncoding("invalid utf8 in \\u".into()))?;
                        let code = u32::from_str_radix(hex_str, 16)
                            .map_err(|_| OtsError::InvalidEncoding("invalid hex in \\u".into()))?;
                        let ch = char::from_u32(code)
                            .ok_or_else(|| OtsError::InvalidEncoding("invalid unicode scalar".into()))?;
                        // L-10: Reject control chars (including \u001b ESC, \u009b CSI) and BiDi overrides.
                        if is_forbidden_control_or_bidi(ch) {
                            return Err(OtsError::InvalidEncoding(format!(
                                "forbidden control or BiDi character U+{:04X} in JSON \\u escape",
                                ch as u32
                            )));
                        }
                        out.push(ch);
                        *p += 5;
                    }
                    _ => return Err(OtsError::InvalidEncoding("unknown JSON escape".into())),
                }
            } else {
                // M-10 / L-10: Reject raw ASCII/C1 control characters and BiDi overrides
                // and slice `json[*p..]` directly in O(1) per char instead of O(N^2) UTF-8 re-scan!
                if b < 0x20 {
                    return Err(OtsError::InvalidEncoding(format!(
                        "unescaped control character 0x{b:02x} in JSON string"
                    )));
                }
                let ch = json[*p..].chars().next().ok_or_else(|| {
                    OtsError::InvalidEncoding("invalid UTF-8 boundary in JSON".into())
                })?;
                if is_forbidden_control_or_bidi(ch) {
                    return Err(OtsError::InvalidEncoding(format!(
                        "forbidden control or BiDi character U+{:04X} in JSON string",
                        ch as u32
                    )));
                }
                out.push(ch);
                *p += ch.len_utf8();
            }
        }
        Err(OtsError::InvalidEncoding("unterminated JSON string".into()))
    };

    skip_ws(&mut pos);
    if pos >= bytes.len() || bytes[pos] != b'{' {
        return Err(OtsError::InvalidEncoding("expected JSON object '{'".into()));
    }
    pos += 1;
    let mut map = std::collections::BTreeMap::new();
    skip_ws(&mut pos);
    if pos < bytes.len() && bytes[pos] == b'}' {
        pos += 1;
        skip_ws(&mut pos);
        if pos != bytes.len() {
            return Err(OtsError::InvalidEncoding("trailing data after JSON object".into()));
        }
        return Ok(map);
    }

    loop {
        skip_ws(&mut pos);
        let key = parse_string(&mut pos)?;
        skip_ws(&mut pos);
        if pos >= bytes.len() || bytes[pos] != b':' {
            return Err(OtsError::InvalidEncoding("expected ':' in JSON object".into()));
        }
        pos += 1;
        skip_ws(&mut pos);
        if pos >= bytes.len() {
            return Err(OtsError::InvalidEncoding("unexpected EOF in JSON value".into()));
        }
        let val = match bytes[pos] {
            b'"' => JsonVal::Str(parse_string(&mut pos)?),
            b'0'..=b'9' => {
                let start = pos;
                while pos < bytes.len() && bytes[pos].is_ascii_digit() {
                    pos += 1;
                }
                let s = std::str::from_utf8(&bytes[start..pos]).unwrap();
                let n = s
                    .parse::<u64>()
                    .map_err(|_| OtsError::InvalidEncoding("JSON u64 overflow".into()))?;
                JsonVal::U64(n)
            }
            b'n' if bytes[pos..].starts_with(b"null") => {
                pos += 4;
                JsonVal::Null
            }
            b't' if bytes[pos..].starts_with(b"true") => {
                pos += 4;
                JsonVal::Bool
            }
            b'f' if bytes[pos..].starts_with(b"false") => {
                pos += 5;
                JsonVal::Bool
            }
            _ => return Err(OtsError::InvalidEncoding("unsupported JSON value token".into())),
        };
        if map.insert(key, val).is_some() {
            return Err(OtsError::InvalidEncoding("duplicate JSON object key".into()));
        }
        skip_ws(&mut pos);
        if pos >= bytes.len() {
            return Err(OtsError::InvalidEncoding("unterminated JSON object".into()));
        }
        match bytes[pos] {
            b',' => pos += 1,
            b'}' => {
                pos += 1;
                break;
            }
            _ => return Err(OtsError::InvalidEncoding("expected ',' or '}' in JSON".into())),
        }
    }
    skip_ws(&mut pos);
    if pos != bytes.len() {
        return Err(OtsError::InvalidEncoding("trailing data after JSON object".into()));
    }
    Ok(map)
}

/// M-02: Strict type-checked optional string extractor that FAILS CLOSED if `key` is present with
/// a non-string JSON type (preventing JSON type-confusion bypass of human-readable cross-checks!).
fn json_opt_str_strict(
    map: &std::collections::BTreeMap<String, JsonVal>,
    key: &str,
) -> Result<Option<String>, OtsError> {
    match map.get(key) {
        None => Ok(None),
        Some(JsonVal::Str(s)) => Ok(Some(s.clone())),
        Some(_) => Err(OtsError::InvalidEncoding(format!(
            "JSON field '{key}' has wrong type (expected string)"
        ))),
    }
}

/// M-02: Strict type-checked optional `u64` extractor that FAILS CLOSED if `key` is present with
/// a non-integer JSON type (e.g. `"amount": "10"` or `"fee": null`).
fn json_opt_u64_strict(
    map: &std::collections::BTreeMap<String, JsonVal>,
    key: &str,
) -> Result<Option<u64>, OtsError> {
    match map.get(key) {
        None => Ok(None),
        Some(JsonVal::U64(n)) => Ok(Some(*n)),
        Some(_) => Err(OtsError::InvalidEncoding(format!(
            "JSON field '{key}' has wrong type (expected unsigned integer)"
        ))),
    }
}

/// M-02 / H-13: Strict type-checked optional nullable `u64` extractor (unsigned integer or `null`).
fn json_opt_nullable_u64_strict(
    map: &std::collections::BTreeMap<String, JsonVal>,
    key: &str,
) -> Result<Option<u64>, OtsError> {
    match map.get(key) {
        None | Some(JsonVal::Null) => Ok(None),
        Some(JsonVal::U64(n)) => Ok(Some(*n)),
        Some(_) => Err(OtsError::InvalidEncoding(format!(
            "JSON field '{key}' has wrong type (expected unsigned integer or null)"
        ))),
    }
}

/// M-02: Strict type-checked optional nullable string extractor (for `note`: string or `null`).
fn json_opt_nullable_str_strict(
    map: &std::collections::BTreeMap<String, JsonVal>,
    key: &str,
) -> Result<Option<String>, OtsError> {
    match map.get(key) {
        None | Some(JsonVal::Null) => Ok(None),
        Some(JsonVal::Str(s)) => Ok(Some(s.clone())),
        Some(_) => Err(OtsError::InvalidEncoding(format!(
            "JSON field '{key}' has wrong type (expected string or null)"
        ))),
    }
}

fn sync_dir_strict(dir: &Path) -> Result<(), OtsError> {
    #[cfg(unix)]
    {
        let target = if dir.as_os_str().is_empty() {
            Path::new(".")
        } else {
            dir
        };
        let d = fs::File::open(target)?;
        d.sync_all()?;
    }
    #[cfg(not(unix))]
    let _ = dir;
    Ok(())
}

/// L-08: RAII guard volatile-zeroizing all string values in a parsed JSON map on drop
/// (ensuring sensitive fields like `view_key_hex` are scrubbed on both normal and error paths).
struct ZeroizeJsonMap(std::collections::BTreeMap<String, JsonVal>);

impl Drop for ZeroizeJsonMap {
    fn drop(&mut self) {
        for val in self.0.values_mut() {
            if let JsonVal::Str(s) = val {
                let mut bytes = std::mem::take(s).into_bytes();
                crate::field::zeroize_slice(&mut bytes);
            }
        }
    }
}

/// L-08: RAII guard volatile-zeroizing accumulated per-verifier transport keys on early error.
struct ZeroizeVerifierKeys(Vec<(usize, [u8; 32])>);

impl ZeroizeVerifierKeys {
    fn with_capacity(cap: usize) -> Self {
        Self(Vec::with_capacity(cap))
    }

    fn push(&mut self, item: (usize, [u8; 32])) {
        self.0.push(item);
    }

    fn into_inner(mut self) -> Vec<(usize, [u8; 32])> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ZeroizeVerifierKeys {
    fn drop(&mut self) {
        for (_, key) in &mut self.0 {
            crate::field::zeroize_slice(key);
        }
        self.0.clear();
    }
}

/// L-07: Create a directory atomically with `0700` when `owner_only` (no `0755 -> 0700` race)
/// and fail closed if the target path is an existing symlink or non-directory.
fn ensure_dir_no_symlink(dir: &Path, owner_only: bool, tighten_existing: bool) -> Result<(), OtsError> {
    if dir.as_os_str().is_empty() {
        return Ok(());
    }
    match fs::symlink_metadata(dir) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(OtsError::Io(std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    format!("L-07: refusing symlink directory {}", dir.display()),
                )));
            }
            if !meta.file_type().is_dir() {
                return Err(OtsError::Io(std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    format!("L-07: path is not a directory {}", dir.display()),
                )));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let mut db = fs::DirBuilder::new();
            db.recursive(true);
            #[cfg(unix)]
            if owner_only {
                db.mode(0o700);
            }
            db.create(dir)?;
        }
        Err(e) => return Err(e.into()),
    }
    #[cfg(unix)]
    if owner_only && tighten_existing {
        let mut opts = OpenOptions::new();
        opts.read(true);
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
        let d = opts.open(dir)?;
        let meta = d.metadata()?;
        if !meta.file_type().is_dir() {
            return Err(OtsError::Io(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("L-07: refusing non-directory {}", dir.display()),
            )));
        }
        if (meta.permissions().mode() & 0o077) != 0 {
            d.set_permissions(fs::Permissions::from_mode(0o700))?;
        }
    }
    #[cfg(not(unix))]
    let _ = (owner_only, tighten_existing);
    Ok(())
}

fn write_file_atomic(path: &Path, content: &[u8], owner_only: bool) -> Result<(), OtsError> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        ensure_dir_no_symlink(parent, owner_only, false)?;
    }
    let mut nonce = [0u8; 8];
    crate::field::fill_os_random(&mut nonce);
    let rand_u64 = u64::from_le_bytes(nonce);
    let tmp = path.with_extension(format!("tmp.{}.{rand_u64:016x}", std::process::id()));
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        opts.mode(if owner_only { 0o600 } else { 0o644 });
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
    }
    let mut f = opts.open(&tmp)?;
    let write_res = (|| -> std::io::Result<()> {
        // L-08: Enforce owner-only permissions on the open FD pre-rename (zero path TOCTOU).
        #[cfg(unix)]
        if owner_only {
            f.set_permissions(fs::Permissions::from_mode(0o600))?;
        }
        f.write_all(content)?;
        f.sync_all()?;
        Ok(())
    })();
    drop(f);
    if let Err(e) = write_res {
        let _ = fs::remove_file(&tmp);
        return Err(e.into());
    }
    if let Err(e) = fs::rename(&tmp, path) {
        // L-08: Clean up temp file if atomic rename fails.
        let _ = fs::remove_file(&tmp);
        return Err(e.into());
    }
    if let Some(parent) = path.parent() {
        sync_dir_strict(parent)?;
    }
    Ok(())
}

// ============================================================================
// Watch-Only Wallet (Online Machine - ZERO Spend Keys)
// ============================================================================

/// Watch-only public wallet profile safe to keep on an internet-connected machine.
///
/// Structurally incapable of holding `sk_seed`, `sk_prf`, or USS signing polynomials!
#[derive(Clone, PartialEq, Eq)]
pub struct WatchOnlyWallet {
    pub name: String,
    pub network: Network,
    pub auth_tier: AuthTier,
    pub address: VernamAddress,
    pub pubkey: OtsPublicKey,
    /// Optional domain-isolated view key for shielded scanning (grants ZERO spend rights).
    pub view_key: Option<[u8; 32]>,
    pub node_url: String,
}

impl std::fmt::Debug for WatchOnlyWallet {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WatchOnlyWallet")
            .field("name", &self.name)
            .field("network", &self.network)
            .field("auth_tier", &self.auth_tier)
            .field("address", &self.address)
            .field("pubkey", &self.pubkey)
            .field(
                "view_key",
                &self.view_key.as_ref().map(|_| "[REDACTED]"),
            )
            .field("node_url", &self.node_url)
            .finish()
    }
}

impl Drop for WatchOnlyWallet {
    fn drop(&mut self) {
        if let Some(ref mut vk) = self.view_key {
            crate::field::zeroize_slice(vk);
        }
    }
}

impl WatchOnlyWallet {
    /// Serialize to portable JSON (`watch_only.json`).
    pub fn to_json_string(&self) -> String {
        let vk_field = match &self.view_key {
            Some(vk) => format!("\"{}\"", bytes_to_hex(vk)),
            None => "null".to_string(),
        };
        format!(
            concat!(
                "{{\n",
                "  \"format\": \"vernam-watch-only-v1\",\n",
                "  \"name\": \"{}\",\n",
                "  \"network\": \"{}\",\n",
                "  \"auth_tier\": {},\n",
                "  \"threat_model\": \"{}\",\n",
                "  \"address\": \"{}\",\n",
                "  \"pubkey_hex\": \"{}\",\n",
                "  \"tree_height\": {},\n",
                "  \"total_leaves\": {},\n",
                "  \"view_key_hex\": {},\n",
                "  \"node_url\": \"{}\"\n",
                "}}\n"
            ),
            escape_json(&self.name),
            self.network,
            self.auth_tier.to_u8(),
            escape_json(self.auth_tier.threat_model_label()),
            self.address.to_bech32m(self.network),
            bytes_to_hex(&self.pubkey.to_bytes()),
            self.pubkey.tree_height,
            self.pubkey.max_signatures(),
            vk_field,
            escape_json(&self.node_url),
        )
    }

    /// Parse and cryptographically verify that `pubkey_hex` hashes to `address`.
    ///
    /// M-10: Uses strict type-checked JSON extractors so malformed/wrong-type `auth_tier` or
    /// other fields fail closed instead of silently downgrading to `AuthTier::OtsHash`.
    pub fn from_json_str(json: &str) -> Result<Self, OtsError> {
        // L-08: Wrap parsed JSON map in RAII ZeroizeJsonMap so `view_key_hex` is volatile-zeroized
        // even on early validation error, and remove it directly without cloning!
        let mut map_guard = ZeroizeJsonMap(parse_json_object(json)?);
        let map = &map_guard.0;
        let name = json_opt_str_strict(map, "name")?
            .ok_or_else(|| OtsError::InvalidEncoding("missing 'name'".into()))?;
        validate_watch_wallet_name(&name)?;
        let addr_str = json_opt_str_strict(map, "address")?
            .ok_or_else(|| OtsError::InvalidEncoding("missing 'address'".into()))?;
        let (network, address) = VernamAddress::from_bech32m(&addr_str)?;
        let pk_hex = json_opt_str_strict(map, "pubkey_hex")?
            .ok_or_else(|| OtsError::InvalidEncoding("missing 'pubkey_hex'".into()))?;
        let pk_bytes = hex_to_bytes(&pk_hex)?;
        let pubkey = OtsPublicKey::from_bytes(&pk_bytes)?;
        if pubkey.address() != address {
            return Err(OtsError::AddressMismatch);
        }
        // M-10: Cross-validate optional metadata fields (`network`, `tree_height`, `total_leaves`)
        // against the cryptographically decoded address & pubkey whenever present!
        if let Some(net_str) = json_opt_str_strict(map, "network")? {
            let expected_net = match network {
                Network::Mainnet => "mainnet",
                Network::Testnet => "testnet",
            };
            if !net_str.eq_ignore_ascii_case(expected_net) {
                return Err(OtsError::InvalidEncoding(format!(
                    "watch-only metadata 'network' ({net_str}) disagrees with address HRP ({expected_net})"
                )));
            }
        }
        if let Some(th) = json_opt_u64_strict(map, "tree_height")?
            && th != pubkey.tree_height as u64
        {
            return Err(OtsError::InvalidEncoding(format!(
                "watch-only metadata 'tree_height' ({th}) disagrees with pubkey ({})",
                pubkey.tree_height
            )));
        }
        if let Some(tl) = json_opt_u64_strict(map, "total_leaves")?
            && tl != (1u64 << pubkey.tree_height)
        {
            return Err(OtsError::InvalidEncoding(format!(
                "watch-only metadata 'total_leaves' ({tl}) disagrees with pubkey ({})",
                1u64 << pubkey.tree_height
            )));
        }
        let tier_raw = json_opt_u64_strict(map, "auth_tier")?.unwrap_or(AuthTier::OtsHash as u64);
        let tier_u8 = u8::try_from(tier_raw)
            .map_err(|_| OtsError::InvalidEncoding("out-of-range 'auth_tier'".into()))?;
        let auth_tier = AuthTier::from_u8(tier_u8)
            .ok_or_else(|| OtsError::InvalidEncoding("invalid 'auth_tier'".into()))?;
        let node_url = json_opt_str_strict(map, "node_url")?
            .unwrap_or_else(|| "http://127.0.0.1:8080".to_string());
        // L-08: Remove `view_key_hex` directly from `map_guard.0` (zero cloning) and volatile-zeroize
        // its owned buffer immediately after decoding!
        let view_key = match map_guard.0.remove("view_key_hex") {
            None | Some(JsonVal::Null) => None,
            Some(JsonVal::Str(hex)) => {
                if hex.is_empty() {
                    None
                } else {
                    let raw_res = hex_to_bytes(&hex);
                    let mut hex_bytes = hex.into_bytes();
                    crate::field::zeroize_slice(&mut hex_bytes);
                    let mut raw = raw_res?;
                    if raw.len() != 32 {
                        crate::field::zeroize_slice(&mut raw);
                        return Err(OtsError::InvalidEncoding(
                            "view_key_hex must be 32 bytes".into(),
                        ));
                    }
                    let mut arr = [0u8; 32];
                    arr.copy_from_slice(&raw);
                    crate::field::zeroize_slice(&mut raw);
                    Some(arr)
                }
            }
            Some(_) => {
                return Err(OtsError::InvalidEncoding(
                    "JSON field 'view_key_hex' must be a string or null".into(),
                ));
            }
        };
        Ok(Self {
            name,
            network,
            auth_tier,
            address,
            pubkey,
            view_key,
            node_url,
        })
    }

    /// Persist watch-only wallet JSON to disk.
    pub fn save_json(&self, path: impl AsRef<Path>) -> Result<(), OtsError> {
        let owner_only = self.view_key.is_some();
        let mut json_bytes = self.to_json_string().into_bytes();
        let res = write_file_atomic(path.as_ref(), &json_bytes, owner_only);
        // L-09: Zeroize transient JSON buffer (may hold view_key_hex).
        crate::field::zeroize_slice(&mut json_bytes);
        res
    }

    /// Load and verify watch-only wallet JSON from disk (bounded + O_NOFOLLOW, M-9).
    pub fn load_json(path: impl AsRef<Path>) -> Result<Self, OtsError> {
        let content = read_string_bounded(path.as_ref(), MAX_TRANSFER_JSON_BYTES)?;
        let res = Self::from_json_str(&content);
        let mut content_bytes = content.into_bytes();
        crate::field::zeroize_slice(&mut content_bytes);
        res
    }
}

// ============================================================================
// Transferable Air-Gapped Envelopes (`UnsignedTxFile` & `SignedTxFile`)
// ============================================================================

/// Portable unsigned transaction envelope transferred from an online watch-only device to an
/// air-gapped offline signer via USB / QR code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnsignedTxFile {
    pub tx: UnsignedTx,
    /// Required signing [`AuthTier`] declared by the watch-only wallet header (H-02).
    pub auth_tier: AuthTier,
    /// On-chain `min_unused_leaf` observed by the online watch node (backup-restore safety guard).
    pub min_unused_leaf: u32,
    /// On-chain `min_unused_uss_slot` observed by the online watch node for `HybridDual`
    /// backup-restore fast-forward (prevents two-time Pure-IT USS slot reuse, H-13).
    pub min_unused_uss_slot: Option<u64>,
    pub note: Option<String>,
}

impl UnsignedTxFile {
    pub fn to_json_string(&self) -> String {
        let note_json = match &self.note {
            Some(n) => format!("\"{}\"", escape_json(n)),
            None => "null".to_string(),
        };
        let min_uss_json = match self.min_unused_uss_slot {
            Some(s) => s.to_string(),
            None => "null".to_string(),
        };
        let net = if self.tx.chain_id == Network::Mainnet.chain_id() {
            Network::Mainnet
        } else {
            Network::Testnet
        };
        format!(
            concat!(
                "{{\n",
                "  \"format\": \"vernam-unsigned-tx-v1\",\n",
                "  \"auth_tier\": {},\n",
                "  \"chain_id\": {},\n",
                "  \"domain\": {},\n",
                "  \"sender\": \"{}\",\n",
                "  \"recipient\": \"{}\",\n",
                "  \"amount\": {},\n",
                "  \"fee\": {},\n",
                "  \"nonce\": {},\n",
                "  \"expiry_height\": {},\n",
                "  \"min_unused_leaf\": {},\n",
                "  \"min_unused_uss_slot\": {},\n",
                "  \"tx_hex\": \"{}\",\n",
                "  \"note\": {}\n",
                "}}\n"
            ),
            self.auth_tier.to_u8(),
            self.tx.chain_id,
            self.tx.domain.to_u8(),
            self.tx.sender.to_bech32m(net),
            self.tx.recipient.to_bech32m(net),
            self.tx.amount,
            self.tx.fee,
            self.tx.nonce,
            self.tx.expiry_height,
            self.min_unused_leaf,
            min_uss_json,
            bytes_to_hex(&self.tx.canonical_signing_bytes()),
            note_json,
        )
    }

    pub fn from_json_str(json: &str) -> Result<Self, OtsError> {
        let map = parse_json_object(json)?;
        let tx_hex = json_opt_str_strict(&map, "tx_hex")?
            .ok_or_else(|| OtsError::InvalidEncoding("missing 'tx_hex'".into()))?;
        let raw = hex_to_bytes(&tx_hex)?;
        let tx = UnsignedTx::from_signing_bytes(&raw)?;
        let min_unused_raw = json_opt_u64_strict(&map, "min_unused_leaf")?
            .ok_or_else(|| OtsError::InvalidEncoding("missing 'min_unused_leaf'".into()))?;
        // H-08: Never silently truncate `u64 as u32` (prevents 2^32 -> 0 backup-guard bypass!).
        let min_unused_leaf = u32::try_from(min_unused_raw).map_err(|_| {
            OtsError::InvalidEncoding("min_unused_leaf exceeds u32::MAX".into())
        })?;
        // H-02 & M-02: Parse & strictly type-check `auth_tier` (defaults to OtsHash only if absent).
        let auth_tier = match json_opt_u64_strict(&map, "auth_tier")? {
            Some(t) => AuthTier::from_u8(u8::try_from(t).map_err(|_| {
                OtsError::InvalidEncoding("JSON 'auth_tier' out of range".into())
            })?)
            .ok_or_else(|| OtsError::InvalidEncoding("invalid JSON 'auth_tier'".into()))?,
            None => AuthTier::OtsHash,
        };

        // M-02 / M-04: Strictly type-check and cross-validate ALL human-readable JSON fields
        // against decoded `UnsignedTx` so wrong-typed deceptive values NEVER slip past validation!
        if let Some(cid) = json_opt_u64_strict(&map, "chain_id")?
            && cid != tx.chain_id
        {
            return Err(OtsError::InvalidEncoding("JSON 'chain_id' mismatches 'tx_hex'".into()));
        }
        if let Some(dom) = json_opt_u64_strict(&map, "domain")?
            && dom != tx.domain.to_u8() as u64
        {
            return Err(OtsError::InvalidEncoding("JSON 'domain' mismatches 'tx_hex'".into()));
        }
        if let Some(amt) = json_opt_u64_strict(&map, "amount")?
            && amt != tx.amount
        {
            return Err(OtsError::InvalidEncoding("JSON 'amount' mismatches 'tx_hex'".into()));
        }
        if let Some(fee) = json_opt_u64_strict(&map, "fee")?
            && fee != tx.fee
        {
            return Err(OtsError::InvalidEncoding("JSON 'fee' mismatches 'tx_hex'".into()));
        }
        if let Some(nonce) = json_opt_u64_strict(&map, "nonce")?
            && nonce != tx.nonce
        {
            return Err(OtsError::InvalidEncoding("JSON 'nonce' mismatches 'tx_hex'".into()));
        }
        if let Some(exp) = json_opt_u64_strict(&map, "expiry_height")?
            && exp != tx.expiry_height
        {
            return Err(OtsError::InvalidEncoding(
                "JSON 'expiry_height' mismatches 'tx_hex'".into(),
            ));
        }
        if let Some(sender_s) = json_opt_str_strict(&map, "sender")? {
            let (s_net, s_addr) = VernamAddress::from_bech32m(&sender_s)?;
            if s_net.chain_id() != tx.chain_id {
                return Err(OtsError::InvalidEncoding(
                    "JSON 'sender' Bech32m HRP network mismatches 'tx_hex' chain_id".into(),
                ));
            }
            if s_addr != tx.sender {
                return Err(OtsError::InvalidEncoding("JSON 'sender' mismatches 'tx_hex'".into()));
            }
        }
        if let Some(recip_s) = json_opt_str_strict(&map, "recipient")? {
            let (r_net, r_addr) = VernamAddress::from_bech32m(&recip_s)?;
            if r_net.chain_id() != tx.chain_id {
                return Err(OtsError::InvalidEncoding(
                    "JSON 'recipient' Bech32m HRP network mismatches 'tx_hex' chain_id".into(),
                ));
            }
            if r_addr != tx.recipient {
                return Err(OtsError::InvalidEncoding(
                    "JSON 'recipient' mismatches 'tx_hex'".into(),
                ));
            }
        }

        let min_unused_uss_slot = json_opt_nullable_u64_strict(&map, "min_unused_uss_slot")?;
        // H-08: HybridDual envelopes MUST carry an explicit non-null `min_unused_uss_slot` so
        // a malicious online watch-only/RPC node cannot strip it and trigger USS slot reuse on
        // a backup-restored cold wallet.
        if auth_tier == AuthTier::HybridDual && min_unused_uss_slot.is_none() {
            return Err(OtsError::InvalidEncoding(
                "H-08: HybridDual UnsignedTxFile requires explicit non-null 'min_unused_uss_slot'"
                    .into(),
            ));
        }
        let note = json_opt_nullable_str_strict(&map, "note")?;
        Ok(Self {
            tx,
            auth_tier,
            min_unused_leaf,
            min_unused_uss_slot,
            note,
        })
    }

    pub fn save_json(&self, path: impl AsRef<Path>) -> Result<(), OtsError> {
        write_file_atomic(path.as_ref(), self.to_json_string().as_bytes(), false)
    }

    pub fn load_json(path: impl AsRef<Path>) -> Result<Self, OtsError> {
        let content = read_string_bounded(path.as_ref(), MAX_TRANSFER_JSON_BYTES)?;
        Self::from_json_str(&content)
    }

    /// Human-readable verification summary shown on the air-gapped screen before signing.
    pub fn human_summary(&self) -> String {
        let net = if self.tx.chain_id == Network::Mainnet.chain_id() {
            Network::Mainnet
        } else {
            Network::Testnet
        };
        let min_uss_str = match self.min_unused_uss_slot {
            Some(s) => s.to_string(),
            None => "none".to_string(),
        };
        format!(
            "=== Vernam Air-Gapped Signing Review ===\n\
             Chain ID        : {} ({})\n\
             Auth Tier       : {:?} ({})\n\
             Domain          : {:?}\n\
             From            : {}\n\
             To              : {}\n\
             Amount (vern)   : {}\n\
             Fee (vern)      : {}\n\
             Nonce           : {}\n\
             Expiry Height   : {}\n\
             Min OnChain Leaf: {}\n\
             Min OnChain USS : {}\n\
             Payload Hash    : {}\n\
             Tx Hash         : {}\n",
            self.tx.chain_id,
            net,
            self.auth_tier,
            self.auth_tier.threat_model_label(),
            self.tx.domain,
            self.tx.sender.to_bech32m(net),
            self.tx.recipient.to_bech32m(net),
            self.tx.amount,
            self.tx.fee,
            self.tx.nonce,
            self.tx.expiry_height,
            self.min_unused_leaf,
            min_uss_str,
            bytes_to_hex(&self.tx.payload_hash),
            bytes_to_hex(&self.tx.tx_hash()),
        )
    }
}

/// Portable signed transaction envelope transferred back to any untrusted online node for broadcast.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedTxFile {
    pub signed_tx: SignedTx,
}

impl SignedTxFile {
    pub fn to_json_string(&self) -> String {
        let net = if self.signed_tx.tx.chain_id == Network::Mainnet.chain_id() {
            Network::Mainnet
        } else {
            Network::Testnet
        };
        format!(
            concat!(
                "{{\n",
                "  \"format\": \"vernam-signed-tx-v1\",\n",
                "  \"auth_tier\": {},\n",
                "  \"threat_model\": \"{}\",\n",
                "  \"tx_hash\": \"{}\",\n",
                "  \"sender\": \"{}\",\n",
                "  \"recipient\": \"{}\",\n",
                "  \"amount\": {},\n",
                "  \"fee\": {},\n",
                "  \"signed_tx_hex\": \"{}\"\n",
                "}}\n"
            ),
            self.signed_tx.auth_tier().to_u8(),
            escape_json(self.signed_tx.auth_tier().threat_model_label()),
            bytes_to_hex(&self.signed_tx.tx_hash()),
            self.signed_tx.tx.sender.to_bech32m(net),
            self.signed_tx.tx.recipient.to_bech32m(net),
            self.signed_tx.tx.amount,
            self.signed_tx.tx.fee,
            bytes_to_hex(&self.signed_tx.to_bytes()),
        )
    }

    pub fn from_json_str(json: &str) -> Result<Self, OtsError> {
        let map = parse_json_object(json)?;
        let hex = json_opt_str_strict(&map, "signed_tx_hex")?
            .ok_or_else(|| OtsError::InvalidEncoding("missing 'signed_tx_hex'".into()))?;
        let raw = hex_to_bytes(&hex)?;
        let signed_tx = SignedTx::from_bytes(&raw)?;
        // M-02 / M-04: Strictly type-check and cross-validate JSON metadata fields against SignedTx.
        if let Some(tier) = json_opt_u64_strict(&map, "auth_tier")?
            && tier != signed_tx.auth_tier().to_u8() as u64
        {
            return Err(OtsError::InvalidEncoding(
                "JSON 'auth_tier' mismatches 'signed_tx_hex'".into(),
            ));
        }
        if let Some(tx_hash_s) = json_opt_str_strict(&map, "tx_hash")?
            && tx_hash_s.to_ascii_lowercase() != bytes_to_hex(&signed_tx.tx_hash())
        {
            return Err(OtsError::InvalidEncoding(
                "JSON 'tx_hash' mismatches 'signed_tx_hex'".into(),
            ));
        }
        if let Some(sender_s) = json_opt_str_strict(&map, "sender")? {
            let (s_net, s_addr) = VernamAddress::from_bech32m(&sender_s)?;
            if s_net.chain_id() != signed_tx.tx.chain_id || s_addr != signed_tx.tx.sender {
                return Err(OtsError::InvalidEncoding(
                    "JSON 'sender' mismatches 'signed_tx_hex'".into(),
                ));
            }
        }
        if let Some(recip_s) = json_opt_str_strict(&map, "recipient")? {
            let (r_net, r_addr) = VernamAddress::from_bech32m(&recip_s)?;
            if r_net.chain_id() != signed_tx.tx.chain_id || r_addr != signed_tx.tx.recipient {
                return Err(OtsError::InvalidEncoding(
                    "JSON 'recipient' mismatches 'signed_tx_hex'".into(),
                ));
            }
        }
        if let Some(amt) = json_opt_u64_strict(&map, "amount")?
            && amt != signed_tx.tx.amount
        {
            return Err(OtsError::InvalidEncoding(
                "JSON 'amount' mismatches 'signed_tx_hex'".into(),
            ));
        }
        if let Some(fee) = json_opt_u64_strict(&map, "fee")?
            && fee != signed_tx.tx.fee
        {
            return Err(OtsError::InvalidEncoding(
                "JSON 'fee' mismatches 'signed_tx_hex'".into(),
            ));
        }
        Ok(Self { signed_tx })
    }

    pub fn save_json(&self, path: impl AsRef<Path>) -> Result<(), OtsError> {
        write_file_atomic(path.as_ref(), self.to_json_string().as_bytes(), false)
    }

    pub fn load_json(path: impl AsRef<Path>) -> Result<Self, OtsError> {
        let content = read_string_bounded(path.as_ref(), MAX_TRANSFER_JSON_BYTES)?;
        Self::from_json_str(&content)
    }
}

// ============================================================================
// Split-Verifier Pure-IT USS Air-Gapped Export Bundle
// ============================================================================

const USS_EXPORT_ENC_MAGIC: &[u8; 9] = b"VRNMUSSV2";
const USS_EXPORT_ENC_MAGIC_V3: &[u8; 9] = b"VRNMUSSV3";

fn derive_verifier_export_keys(
    verifier_key: &[u8; 32],
    passphrase: Option<&[u8]>,
    salt: &[u8; 16],
    vid: u32,
    kdf_rounds: u32,
) -> ([u8; 32], [u8; 32]) {
    // H-04: Derive a domain-separated 32-byte salt binding `(verifier_key, salt, vid)` and invoke
    // the shared memory-hard Balloon KDF (`ots_wal::derive_keystore_keys`).
    let mut hs = crate::keccak::Sha3_256::new();
    hs.update(b"VRNM_USS_VSHARE_BALLOON_SALT_V2");
    hs.update(verifier_key);
    hs.update(salt);
    hs.update(&vid.to_be_bytes());
    let mut kdf_salt = hs.finalize();
    let rounds = if passphrase.is_some() { kdf_rounds } else { 1 };
    let (enc_key, mac_key) = crate::ots_wal::derive_keystore_keys(passphrase, &kdf_salt, rounds);
    crate::field::zeroize_slice(&mut kdf_salt);
    (enc_key, mac_key)
}

fn xor_sha3_ctr_verifier(data: &mut [u8], enc_key: &[u8; 32], salt: &[u8; 16], vid: u32) {
    let mut ctr = 0u64;
    for chunk in data.chunks_mut(32) {
        let mut h = crate::keccak::Sha3_256::new();
        h.update(b"VRNM_USS_VSHARE_CTR");
        h.update(enc_key);
        h.update(salt);
        h.update(&vid.to_be_bytes());
        h.update(&ctr.to_be_bytes());
        let mut ks = h.finalize();
        for (b, k) in chunk.iter_mut().zip(ks.iter()) {
            *b ^= *k;
        }
        crate::field::zeroize_slice(&mut ks);
        ctr += 1;
    }
}

fn compute_verifier_export_mac(mac_key: &[u8; 32], header_and_ct: &[u8]) -> [u8; 32] {
    let mut h = crate::keccak::Sha3_256::new();
    h.update(b"VRNM_USS_VSHARE_TAG_V2");
    h.update(mac_key);
    h.update(header_and_ct);
    h.finalize()
}

/// Per-verifier encrypted export bundle written during offline `ItUss` / `HybridDual` keygen (C-08).
///
/// Every file `uss_vk_v<j>.bin` (`0600`) is encrypted on disk with an independent OS-random
/// 256-bit per-verifier transport key (mixed with `passphrase` when supplied) and authenticated
/// with SHA3-256 MAC. Plaintext `N`-of-`N` verifier shares are NEVER written to `cold_dir`, and
/// transient per-verifier keys are volatile-zeroized on `Drop`.
pub struct UssVerifierExportBundle {
    pub account: VernamAddress,
    /// Enrolled account authentication tier persisted in every exported verifier envelope (H-03).
    pub auth_tier: AuthTier,
    pub verifier_files: Vec<(usize, PathBuf)>,
    per_verifier_keys: Vec<(usize, [u8; 32])>,
}

impl std::fmt::Debug for UssVerifierExportBundle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("UssVerifierExportBundle")
            .field("account", &self.account)
            .field("auth_tier", &self.auth_tier)
            .field("verifier_files", &self.verifier_files)
            .field("per_verifier_keys", &"<redacted>")
            .finish()
    }
}

impl Drop for UssVerifierExportBundle {
    fn drop(&mut self) {
        for (_, key) in &mut self.per_verifier_keys {
            crate::field::zeroize_slice(key);
        }
        self.per_verifier_keys.clear();
    }
}

impl UssVerifierExportBundle {
    /// Retrieve the ephemeral per-verifier 32-byte transport decryption key for verifier `vid`.
    pub fn verifier_key(&self, vid: usize) -> Option<[u8; 32]> {
        self.per_verifier_keys
            .iter()
            .find(|(id, _)| *id == vid)
            .map(|(_, k)| *k)
    }

    /// Export encrypted, MAC-authenticated per-verifier binary share envelopes into `out_dir`
    /// with an explicit pinned `auth_tier` (H-03 / C-08).
    ///
    /// Each verifier's file is encrypted under its own fresh OS-random 32-byte key (plus optional
    /// passphrase KDF), tags every exported [`UssVerifierShare`] with `auth_tier`, and binds
    /// `auth_tier` under the envelope MAC so pre-first-spend `HybridDual -> ItUss` downgrades
    /// fail closed!
    pub fn export_split_files_encrypted_with_tier(
        account: VernamAddress,
        auth_tier: AuthTier,
        per_verifier_shares: &[Vec<UssVerifierShare>],
        out_dir: impl AsRef<Path>,
        passphrase: Option<&[u8]>,
    ) -> Result<Self, OtsError> {
        let out_dir = out_dir.as_ref();
        // L-07: Atomically create out_dir with mode 0o700 and reject symlinks (no 0755 -> 0700 race
        // or symlink-following path-based chmod).
        ensure_dir_no_symlink(out_dir, true, true)?;
        let mut verifier_files = Vec::with_capacity(per_verifier_shares.len());
        // L-08: Guard accumulated per-verifier keys with RAII zeroization on any early error!
        let mut per_verifier_keys = ZeroizeVerifierKeys::with_capacity(per_verifier_shares.len());
        let kdf_rounds = if passphrase.is_some() {
            crate::ots_wal::DEFAULT_KDF_ROUNDS
        } else {
            1
        };

        for (vid, shares) in per_verifier_shares.iter().enumerate() {
            let vid_u32 = u32::try_from(vid)
                .map_err(|_| OtsError::InvalidEncoding("verifier index overflow".into()))?;
            let mut plain = crate::ct_hardening::ZeroizeBytes::with_capacity(
                37 + shares.len() * UssVerifierShare::BYTE_LEN,
            );
            plain.extend_from_slice(account.as_bytes());
            plain.extend_from_slice(&[auth_tier.to_u8()]);
            plain.extend_from_slice(&(shares.len() as u32).to_be_bytes());
            for s in shares {
                let mut tagged = s.clone();
                tagged.set_required_auth_tier_u8(auth_tier.to_u8())?;
                let mut share_bytes = tagged.to_bytes();
                plain.extend_from_slice(&share_bytes);
                // L-09: Zeroize stack plaintext verifier evaluation bytes immediately.
                crate::field::zeroize_slice(&mut share_bytes);
            }

            let mut verifier_key = crate::ct_hardening::ZeroizeBuf::new([0u8; 32]);
            let mut salt = [0u8; 16];
            crate::field::fill_os_random(verifier_key.as_mut_bytes());
            crate::field::fill_os_random(&mut salt);

            let (raw_enc, raw_mac) = derive_verifier_export_keys(
                verifier_key.as_bytes(),
                passphrase,
                &salt,
                vid_u32,
                kdf_rounds,
            );
            let enc_key = crate::ct_hardening::ZeroizeBuf::new(raw_enc);
            let mac_key = crate::ct_hardening::ZeroizeBuf::new(raw_mac);
            let mut ct = plain.as_slice().to_vec();
            xor_sha3_ctr_verifier(&mut ct, enc_key.as_bytes(), &salt, vid_u32);
            drop(enc_key);

            let mut env = Vec::with_capacity(9 + 4 + 16 + 4 + ct.len() + 32);
            env.extend_from_slice(USS_EXPORT_ENC_MAGIC_V3);
            env.extend_from_slice(&vid_u32.to_be_bytes());
            env.extend_from_slice(&salt);
            env.extend_from_slice(&kdf_rounds.to_be_bytes());
            env.extend_from_slice(&ct);
            let mac = compute_verifier_export_mac(mac_key.as_bytes(), &env);
            drop(mac_key);
            env.extend_from_slice(&mac);

            let file_path = out_dir.join(format!("uss_vk_v{vid}.bin"));
            write_file_atomic(&file_path, &env, true)?;
            verifier_files.push((vid, file_path));
            per_verifier_keys.push((vid, *verifier_key.as_bytes()));
        }
        Ok(Self {
            account,
            auth_tier,
            verifier_files,
            per_verifier_keys: per_verifier_keys.into_inner(),
        })
    }

    /// Export encrypted, MAC-authenticated per-verifier binary share envelopes into `out_dir`,
    /// defaulting to `AuthTier::HybridDual` (H-03 / C-08).
    pub fn export_split_files_encrypted(
        account: VernamAddress,
        per_verifier_shares: &[Vec<UssVerifierShare>],
        out_dir: impl AsRef<Path>,
        passphrase: Option<&[u8]>,
    ) -> Result<Self, OtsError> {
        Self::export_split_files_encrypted_with_tier(
            account,
            AuthTier::HybridDual,
            per_verifier_shares,
            out_dir,
            passphrase,
        )
    }

    /// Decrypt, MAC-verify, and load a single verifier's encrypted share envelope produced by
    /// [`Self::export_split_files_encrypted`] (C-08 / H-03), preserving the MAC-authenticated
    /// `AuthTier` tag on every returned [`UssVerifierShare`].
    pub fn load_verifier_file_encrypted(
        path: impl AsRef<Path>,
        verifier_key: &[u8; 32],
        passphrase: Option<&[u8]>,
    ) -> Result<(VernamAddress, Vec<UssVerifierShare>), OtsError> {
        let raw = crate::ct_hardening::ZeroizeBytes::new(read_file_bounded(
            path.as_ref(),
            MAX_USS_VERIFIER_EXPORT_BYTES,
        )?);
        let raw_slice = raw.as_slice();
        const HEADER_LEN: usize = 9 + 4 + 16 + 4;
        if raw_slice.len() < HEADER_LEN + 36 + 32 {
            return Err(OtsError::InvalidEncoding(
                "truncated encrypted USS verifier export file".into(),
            ));
        }
        let is_v3 = if &raw_slice[0..9] == USS_EXPORT_ENC_MAGIC_V3 {
            true
        } else if &raw_slice[0..9] == USS_EXPORT_ENC_MAGIC {
            false
        } else {
            return Err(OtsError::InvalidEncoding(
                "invalid USS verifier export magic (unencrypted exports are rejected)".into(),
            ));
        };
        let vid_u32 = u32::from_be_bytes(raw_slice[9..13].try_into().unwrap());
        let mut salt = [0u8; 16];
        salt.copy_from_slice(&raw_slice[13..29]);
        let kdf_rounds = u32::from_be_bytes(raw_slice[29..33].try_into().unwrap());
        // H-04: Bound untrusted `kdf_rounds` STRICTLY BEFORE executing KDF (prevents 4.29B-iter CPU DoS!).
        if passphrase.is_some() {
            if !(crate::ots_wal::MIN_KDF_ROUNDS..=crate::ots_wal::MAX_KDF_ROUNDS)
                .contains(&kdf_rounds)
            {
                return Err(OtsError::InvalidEncoding(format!(
                    "USS verifier export kdf_rounds {kdf_rounds} outside [{}, {}]",
                    crate::ots_wal::MIN_KDF_ROUNDS,
                    crate::ots_wal::MAX_KDF_ROUNDS
                )));
            }
        } else if kdf_rounds != 1 {
            return Err(OtsError::InvalidEncoding(format!(
                "unencrypted USS verifier export must have kdf_rounds == 1, got {kdf_rounds}"
            )));
        }
        let body_end = raw_slice.len() - 32;
        let stored_mac: [u8; 32] = raw_slice[body_end..].try_into().unwrap();
        let (mut enc_key, mut mac_key) =
            derive_verifier_export_keys(verifier_key, passphrase, &salt, vid_u32, kdf_rounds);
        let expected_mac = compute_verifier_export_mac(&mac_key, &raw_slice[..body_end]);
        crate::field::zeroize_slice(&mut mac_key);
        if !crate::keccak::ct_eq_32(&stored_mac, &expected_mac) {
            crate::field::zeroize_slice(&mut enc_key);
            return Err(OtsError::InvalidEncoding(
                "USS verifier export MAC verification failed (wrong key/passphrase or tampered file)"
                    .into(),
            ));
        }

        let mut plain = crate::ct_hardening::ZeroizeBytes::new(raw_slice[HEADER_LEN..body_end].to_vec());
        xor_sha3_ctr_verifier(plain.as_mut_slice(), &enc_key, &salt, vid_u32);
        crate::field::zeroize_slice(&mut enc_key);

        let p = plain.as_slice();
        let meta_len = if is_v3 { 37 } else { 36 };
        if p.len() < meta_len {
            return Err(OtsError::InvalidEncoding("truncated decrypted USS verifier payload".into()));
        }
        let mut acct_bytes = [0u8; 32];
        acct_bytes.copy_from_slice(&p[..32]);
        let (envelope_tier, count) = if is_v3 {
            let tier = AuthTier::from_u8(p[32]).ok_or_else(|| {
                OtsError::InvalidEncoding("invalid auth_tier in USS verifier export".into())
            })?;
            let count = u32::from_be_bytes(p[33..37].try_into().unwrap()) as usize;
            (Some(tier), count)
        } else {
            let count = u32::from_be_bytes(p[32..36].try_into().unwrap()) as usize;
            (None, count)
        };
        let expected = meta_len
            .checked_add(
                count
                    .checked_mul(UssVerifierShare::BYTE_LEN)
                    .ok_or_else(|| OtsError::InvalidEncoding("USS share count overflow".into()))?,
            )
            .ok_or_else(|| OtsError::InvalidEncoding("USS share file size overflow".into()))?;
        if p.len() != expected {
            return Err(OtsError::InvalidEncoding(format!(
                "USS verifier export len {} != expected {expected}",
                p.len()
            )));
        }
        let expected_verifier_x = (vid_u32 as u64)
            .checked_add(1)
            .ok_or_else(|| OtsError::InvalidEncoding("verifier_x overflow".into()))?;
        let mut shares = Vec::with_capacity(count);
        for i in 0..count {
            let start = meta_len + i * UssVerifierShare::BYTE_LEN;
            let mut share =
                UssVerifierShare::from_bytes(&p[start..start + UssVerifierShare::BYTE_LEN])?;
            // H-04: Enforce every decrypted share matches the file's authenticated verifier coordinate!
            if share.verifier_x != expected_verifier_x {
                return Err(OtsError::InvalidEncoding(format!(
                    "USS verifier share verifier_x {} != expected {expected_verifier_x}",
                    share.verifier_x
                )));
            }
            // H-03: Stamp or verify the MAC-authenticated envelope auth_tier on every loaded share.
            if let Some(tier) = envelope_tier {
                share.set_required_auth_tier_u8(tier.to_u8())?;
            }
            shares.push(share);
        }
        Ok((VernamAddress::from_bytes(acct_bytes), shares))
    }

    /// Overwrite every exported encrypted verifier file on disk with zeros (bounded 64 KiB chunks,
    /// `O_NOFOLLOW` + regular-file `fstat` verification, M-9), `fsync`, remove it, propagate I/O
    /// errors, and unconditionally zeroize all in-memory per-verifier transport keys.
    pub fn wipe_files(&mut self) -> Result<(), OtsError> {
        const WIPE_CHUNK_BYTES: usize = 64 * 1024;
        let zeros = [0u8; WIPE_CHUNK_BYTES];
        let mut first_err: Option<OtsError> = None;

        for (_, path) in &self.verifier_files {
            let wipe_one = (|| -> Result<(), OtsError> {
                let mut opts = OpenOptions::new();
                opts.write(true);
                #[cfg(unix)]
                if UNIX_O_NOFOLLOW != 0 {
                    opts.custom_flags(UNIX_O_NOFOLLOW);
                }
                let mut f = match opts.open(path) {
                    Ok(f) => f,
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
                    Err(e) => return Err(e.into()),
                };
                let meta = f.metadata()?;
                if !meta.file_type().is_file() {
                    return Err(OtsError::InvalidEncoding(format!(
                        "refusing to wipe non-regular file {}",
                        path.display()
                    )));
                }
                let mut remaining = meta.len();
                f.seek(SeekFrom::Start(0))?;
                while remaining > 0 {
                    let chunk = usize::try_from(remaining.min(WIPE_CHUNK_BYTES as u64))
                        .unwrap_or(WIPE_CHUNK_BYTES);
                    f.write_all(&zeros[..chunk])?;
                    remaining -= chunk as u64;
                }
                f.sync_all()?;
                drop(f);
                fs::remove_file(path)?;
                Ok(())
            })();
            if let Err(e) = wipe_one
                && first_err.is_none()
            {
                first_err = Some(e);
            }
        }
        for (_, key) in &mut self.per_verifier_keys {
            crate::field::zeroize_slice(key);
        }
        self.per_verifier_keys.clear();
        if let Some(err) = first_err {
            return Err(err);
        }
        Ok(())
    }
}

// ============================================================================
// High-Level Air-Gapped Workflow Entry Points
// ============================================================================

/// H-05 / H-14: Enforce mandatory non-empty passphrase on mainnet builds and reject empty
/// passphrases on all builds across every air-gapped keygen, signing, and delegation entrypoint.
fn validate_cold_wallet_passphrase(passphrase: Option<&[u8]>, op: &str) -> Result<(), OtsError> {
    #[cfg(feature = "mainnet")]
    if passphrase.is_none() {
        return Err(OtsError::InvalidEncoding(format!(
            "H-05: mainnet builds require a non-empty passphrase for {op}; plaintext cold wallets are forbidden on mainnet"
        )));
    }
    if let Some(pw) = passphrase
        && pw.is_empty()
    {
        return Err(OtsError::InvalidEncoding(
            "cold-wallet passphrase must not be empty".into(),
        ));
    }
    let _ = op;
    Ok(())
}

/// Step 1A (Air-Gapped): Generate a zero-setup offline `AuthTier::OtsHash` cold wallet + watch-only file.
///
/// H-14: Mainnet builds fail closed if `passphrase` is `None`, and all builds reject empty passphrases.
pub fn airgapped_keygen_ots(
    cold_dir: impl AsRef<Path>,
    name: &str,
    network: Network,
    tree_height: u8,
    passphrase: Option<&[u8]>,
    include_view_key_in_watch: bool,
) -> Result<(WatchOnlyWallet, PathBuf), OtsError> {
    validate_cold_wallet_passphrase(passphrase, "airgapped_keygen_ots")?;
    validate_watch_wallet_name(name)?;
    let cold_dir = cold_dir.as_ref();
    let ks = OtsKeystoreWal::create_offline_with_tier(
        cold_dir,
        network,
        tree_height,
        AuthTier::OtsHash,
        passphrase,
    )?;
    let export = ks.export_watch_only(include_view_key_in_watch);
    let watch = WatchOnlyWallet {
        name: name.to_string(),
        network,
        auth_tier: AuthTier::OtsHash,
        address: export.address,
        pubkey: export.pubkey,
        view_key: export.view_key,
        node_url: "http://127.0.0.1:8080".to_string(),
    };
    let watch_path = cold_dir.join("watch_only.json");
    watch.save_json(&watch_path)?;
    Ok((watch, watch_path))
}

/// Step 1B (Air-Gapped): Generate a defense-in-depth `AuthTier::HybridDual` cold wallet
/// (Pure-IT `P = NP`-proof `ItUss` + Zero-Setup PQ `OtsHash`) + split per-verifier share files.
///
/// H-14: Mainnet builds fail closed if `passphrase` is `None`, and all builds reject empty passphrases.
#[allow(clippy::too_many_arguments)]
pub fn airgapped_keygen_hybrid(
    cold_dir: impl AsRef<Path>,
    name: &str,
    network: Network,
    tree_height: u8,
    uss_params: UssParams,
    uss_slot_count: usize,
    passphrase: Option<&[u8]>,
    include_view_key_in_watch: bool,
) -> Result<(WatchOnlyWallet, PathBuf, UssVerifierExportBundle), OtsError> {
    validate_cold_wallet_passphrase(passphrase, "airgapped_keygen_hybrid")?;
    validate_watch_wallet_name(name)?;
    let cold_dir = cold_dir.as_ref();
    // H-02: Persist `AuthTier::HybridDual` inside the MAC-authenticated header of `ots_keystore.bin`
    // so even a restored backup missing `uss_slots.bin` can NEVER silently downgrade to `OtsHash`!
    let ks = OtsKeystoreWal::create_offline_with_tier(
        cold_dir,
        network,
        tree_height,
        AuthTier::HybridDual,
        passphrase,
    )?;
    let export = ks.export_watch_only(include_view_key_in_watch);

    let uss_book_path = cold_dir.join("uss_slots.bin");
    // C-17: Encrypt `uss_slots.bin` under the same passphrase KDF as `ots_keystore.bin`!
    let (_uss_book, per_verifier) = UssWalBook::create_offline_encrypted(
        &uss_book_path,
        uss_params,
        uss_slot_count,
        passphrase,
        crate::ots_wal::DEFAULT_KDF_ROUNDS,
    )?;

    // C-08: Encrypt every per-verifier share envelope under a fresh OS-random per-verifier key
    // (plus passphrase KDF when supplied) so ZERO plaintext verifier shares are written to cold_dir!
    let uss_bundle = UssVerifierExportBundle::export_split_files_encrypted(
        export.address,
        &per_verifier,
        cold_dir.join("uss_verifier_shares"),
        passphrase,
    )?;

    let watch = WatchOnlyWallet {
        name: name.to_string(),
        network,
        auth_tier: AuthTier::HybridDual,
        address: export.address,
        pubkey: export.pubkey,
        view_key: export.view_key,
        node_url: "http://127.0.0.1:8080".to_string(),
    };
    let watch_path = cold_dir.join("watch_only.json");
    watch.save_json(&watch_path)?;
    Ok((watch, watch_path, uss_bundle))
}

/// Step 2 (Online Watch-Only): Prepare an unsigned transaction file carrying on-chain `min_unused_leaf`.
///
/// For `AuthTier::HybridDual` wallets, callers MUST use [`online_prepare_unsigned_tx_with_uss_hwm`]
/// with an explicit `Some(min_unused_uss_slot)` (`H-08`).
#[allow(clippy::too_many_arguments)]
pub fn online_prepare_unsigned_tx(
    watch: &WatchOnlyWallet,
    recipient: VernamAddress,
    amount: u64,
    fee: u64,
    nonce: u64,
    expiry_height: u64,
    min_unused_leaf: u32,
    note: Option<String>,
    out_path: impl AsRef<Path>,
) -> Result<UnsignedTxFile, OtsError> {
    if watch.auth_tier == AuthTier::HybridDual {
        return Err(OtsError::InvalidEncoding(
            "H-08: HybridDual watch-only wallets must call online_prepare_unsigned_tx_with_uss_hwm with an explicit Some(min_unused_uss_slot)"
                .into(),
        ));
    }
    online_prepare_unsigned_tx_with_uss_hwm(
        watch,
        recipient,
        amount,
        fee,
        nonce,
        expiry_height,
        min_unused_leaf,
        None,
        note,
        out_path,
    )
}

/// Step 2 (Online Watch-Only, H-08 / H-13): Prepare an unsigned transaction file carrying both
/// on-chain `min_unused_leaf` AND `min_unused_uss_slot` for backup-restore fast-forward safety.
#[allow(clippy::too_many_arguments)]
pub fn online_prepare_unsigned_tx_with_uss_hwm(
    watch: &WatchOnlyWallet,
    recipient: VernamAddress,
    amount: u64,
    fee: u64,
    nonce: u64,
    expiry_height: u64,
    min_unused_leaf: u32,
    min_unused_uss_slot: Option<u64>,
    note: Option<String>,
    out_path: impl AsRef<Path>,
) -> Result<UnsignedTxFile, OtsError> {
    if watch.auth_tier == AuthTier::HybridDual && min_unused_uss_slot.is_none() {
        return Err(OtsError::InvalidEncoding(
            "H-08: HybridDual UnsignedTxFile requires explicit Some(min_unused_uss_slot)".into(),
        ));
    }
    let tx = UnsignedTx::express(
        watch.network,
        watch.address,
        recipient,
        amount,
        fee,
        nonce,
        expiry_height,
    );
    let env = UnsignedTxFile {
        tx,
        auth_tier: watch.auth_tier,
        min_unused_leaf,
        min_unused_uss_slot,
        note,
    };
    env.save_json(out_path)?;
    Ok(env)
}

/// Maximum automatic leaf fast-forward allowed from an untrusted `unsigned_tx.json` file before
/// requiring an explicit operator override (`airgapped_sign_tx_file_with_leaf_override`, H-06).
pub const MAX_AUTO_RPC_LEAF_FAST_FORWARD: u32 = 16;

/// Maximum automatic Pure-IT USS slot fast-forward allowed from an untrusted `unsigned_tx.json`
/// before requiring an explicit operator override (H-13).
pub const MAX_AUTO_RPC_USS_SLOT_FAST_FORWARD: u64 = 16;

/// Step 3A (Air-Gapped, TOCTOU-free in-memory signer, H-15): Sign an already-parsed
/// [`UnsignedTxFile`] offline (`AuthTier::OtsHash`) without re-reading disk.
pub fn airgapped_sign_tx_in_memory(
    cold_dir: impl AsRef<Path>,
    passphrase: Option<&[u8]>,
    unsigned: &UnsignedTxFile,
    signed_out_path: impl AsRef<Path>,
    allow_large_leaf_jump: bool,
) -> Result<SignedTxFile, OtsError> {
    validate_cold_wallet_passphrase(passphrase, "airgapped_sign_tx_in_memory")?;
    let cold_dir = cold_dir.as_ref();
    if cold_dir.join("uss_slots.bin").exists() {
        return Err(OtsError::AuthTierDowngrade {
            required: AuthTier::HybridDual,
            provided: AuthTier::OtsHash,
        });
    }
    // M-09: Reject ANY non-OtsHash tier (`ItUss` or `HybridDual`)!
    if unsigned.auth_tier != AuthTier::OtsHash {
        return Err(OtsError::AuthTierDowngrade {
            required: unsigned.auth_tier,
            provided: AuthTier::OtsHash,
        });
    }
    let mut ks = OtsKeystoreWal::open(cold_dir, passphrase)?;
    if ks.auth_tier() != AuthTier::OtsHash {
        return Err(OtsError::AuthTierDowngrade {
            required: ks.auth_tier(),
            provided: AuthTier::OtsHash,
        });
    }
    // H-06: Guard against malicious/MITM RPC `min_unused_leaf` cold-wallet leaf exhaustion!
    if !allow_large_leaf_jump
        && unsigned.min_unused_leaf
            > ks.next_leaf_index()
                .saturating_add(MAX_AUTO_RPC_LEAF_FAST_FORWARD)
    {
        return Err(OtsError::InvalidEncoding(format!(
            "untrusted min_unused_leaf {} exceeds local next_leaf {} + MAX_AUTO_RPC_LEAF_FAST_FORWARD ({}); use explicit operator override",
            unsigned.min_unused_leaf,
            ks.next_leaf_index(),
            MAX_AUTO_RPC_LEAF_FAST_FORWARD
        )));
    }
    let signed_tx = ks.sign_tx_crash_safe(&unsigned.tx, Some(unsigned.min_unused_leaf))?;
    let file = SignedTxFile { signed_tx };
    file.save_json(signed_out_path)?;
    Ok(file)
}

/// Step 3A (Air-Gapped): Sign an `UnsignedTxFile` offline (`AuthTier::OtsHash`, WAL burn-before-sign).
///
/// Enforces strict downgrade protection (M-09) and bounds untrusted RPC `min_unused_leaf` jumps to
/// `<= MAX_AUTO_RPC_LEAF_FAST_FORWARD` (`16`) so a malicious RPC cannot burn an entire cold wallet
/// in one signature (H-06). Use [`airgapped_sign_tx_file_with_leaf_override`] for deliberate
/// backup-restore jumps exceeding 16 leaves.
pub fn airgapped_sign_tx_file(
    cold_dir: impl AsRef<Path>,
    passphrase: Option<&[u8]>,
    unsigned_path: impl AsRef<Path>,
    signed_out_path: impl AsRef<Path>,
) -> Result<SignedTxFile, OtsError> {
    validate_cold_wallet_passphrase(passphrase, "airgapped_sign_tx_file")?;
    let unsigned = UnsignedTxFile::load_json(unsigned_path)?;
    airgapped_sign_tx_in_memory(cold_dir, passphrase, &unsigned, signed_out_path, false)
}

/// Step 3A (Air-Gapped, explicit operator leaf-jump override): Same as [`airgapped_sign_tx_file`]
/// but explicitly permits `unsigned.min_unused_leaf` jumps exceeding `MAX_AUTO_RPC_LEAF_FAST_FORWARD`.
pub fn airgapped_sign_tx_file_with_leaf_override(
    cold_dir: impl AsRef<Path>,
    passphrase: Option<&[u8]>,
    unsigned_path: impl AsRef<Path>,
    signed_out_path: impl AsRef<Path>,
) -> Result<SignedTxFile, OtsError> {
    validate_cold_wallet_passphrase(passphrase, "airgapped_sign_tx_file_with_leaf_override")?;
    let unsigned = UnsignedTxFile::load_json(unsigned_path)?;
    airgapped_sign_tx_in_memory(cold_dir, passphrase, &unsigned, signed_out_path, true)
}

/// Step 3B (Air-Gapped, TOCTOU-free in-memory signer, H-13 + H-15): Sign an already-parsed
/// [`UnsignedTxFile`] offline (`AuthTier::HybridDual`: Pure-IT USS + PQ OTS), enforcing BOTH
/// `min_unused_leaf` AND `min_unused_uss_slot` fast-forward guards so restored backups can NEVER
/// reuse Pure-IT USS polynomial slots.
pub fn airgapped_sign_hybrid_tx_in_memory(
    cold_dir: impl AsRef<Path>,
    passphrase: Option<&[u8]>,
    unsigned: &UnsignedTxFile,
    signed_out_path: impl AsRef<Path>,
    allow_large_leaf_jump: bool,
) -> Result<SignedTxFile, OtsError> {
    validate_cold_wallet_passphrase(passphrase, "airgapped_sign_hybrid_tx_in_memory")?;
    let cold_dir = cold_dir.as_ref();
    if unsigned.auth_tier == AuthTier::ItUss {
        return Err(OtsError::AuthTierDowngrade {
            required: unsigned.auth_tier,
            provided: AuthTier::HybridDual,
        });
    }
    let mut ks = OtsKeystoreWal::open(cold_dir, passphrase)?;
    if !allow_large_leaf_jump
        && unsigned.min_unused_leaf
            > ks.next_leaf_index()
                .saturating_add(MAX_AUTO_RPC_LEAF_FAST_FORWARD)
    {
        return Err(OtsError::InvalidEncoding(format!(
            "untrusted min_unused_leaf {} exceeds local next_leaf {} + MAX_AUTO_RPC_LEAF_FAST_FORWARD ({}); use explicit operator override",
            unsigned.min_unused_leaf,
            ks.next_leaf_index(),
            MAX_AUTO_RPC_LEAF_FAST_FORWARD
        )));
    }
    let mut uss_book = UssWalBook::open_encrypted(cold_dir.join("uss_slots.bin"), passphrase)?;
    // H-08: Require explicit `min_unused_uss_slot` for every HybridDual signature so backup
    // restores can NEVER fast-forward OTS leaves while reusing an already-spent USS slot.
    let min_uss = unsigned.min_unused_uss_slot.ok_or_else(|| {
        OtsError::InvalidEncoding(
            "H-08: HybridDual air-gapped signing requires explicit min_unused_uss_slot".into(),
        )
    })?;
    let local_next_uss = uss_book
        .peek_next_slot_id()
        .unwrap_or_else(|| uss_book.next_slot_id());
    if !allow_large_leaf_jump
        && min_uss > local_next_uss.saturating_add(MAX_AUTO_RPC_USS_SLOT_FAST_FORWARD)
    {
        return Err(OtsError::InvalidEncoding(format!(
            "untrusted min_unused_uss_slot {min_uss} exceeds local next_uss_slot {local_next_uss} + MAX_AUTO_RPC_USS_SLOT_FAST_FORWARD ({MAX_AUTO_RPC_USS_SLOT_FAST_FORWARD}); use explicit operator override"
        )));
    }
    let signed_tx = ks.sign_hybrid_tx_crash_safe_with_uss_hwm(
        &unsigned.tx,
        &mut uss_book,
        Some(unsigned.min_unused_leaf),
        Some(min_uss),
    )?;
    let file = SignedTxFile { signed_tx };
    file.save_json(signed_out_path)?;
    Ok(file)
}

/// Step 3B (Air-Gapped): Sign an `UnsignedTxFile` offline (`AuthTier::HybridDual`: Pure-IT USS + PQ OTS).
pub fn airgapped_sign_hybrid_tx_file(
    cold_dir: impl AsRef<Path>,
    passphrase: Option<&[u8]>,
    unsigned_path: impl AsRef<Path>,
    signed_out_path: impl AsRef<Path>,
) -> Result<SignedTxFile, OtsError> {
    validate_cold_wallet_passphrase(passphrase, "airgapped_sign_hybrid_tx_file")?;
    let unsigned = UnsignedTxFile::load_json(unsigned_path)?;
    airgapped_sign_hybrid_tx_in_memory(cold_dir, passphrase, &unsigned, signed_out_path, false)
}

/// Step 3B (Air-Gapped, explicit operator leaf-jump override) for `AuthTier::HybridDual`.
pub fn airgapped_sign_hybrid_tx_file_with_leaf_override(
    cold_dir: impl AsRef<Path>,
    passphrase: Option<&[u8]>,
    unsigned_path: impl AsRef<Path>,
    signed_out_path: impl AsRef<Path>,
) -> Result<SignedTxFile, OtsError> {
    validate_cold_wallet_passphrase(
        passphrase,
        "airgapped_sign_hybrid_tx_file_with_leaf_override",
    )?;
    let unsigned = UnsignedTxFile::load_json(unsigned_path)?;
    airgapped_sign_hybrid_tx_in_memory(cold_dir, passphrase, &unsigned, signed_out_path, true)
}

/// Portable JSON envelope carrying an air-gapped offline-signed [`SessionDelegationCert`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SessionDelegationFile {
    pub cert: SessionDelegationCert,
}

impl SessionDelegationFile {
    pub fn to_json_string(&self) -> String {
        let net = if self.cert.header.chain_id == Network::Mainnet.chain_id() {
            Network::Mainnet
        } else {
            Network::Testnet
        };
        format!(
            concat!(
                "{{\n",
                "  \"format\": \"vernam-session-delegation-v1\",\n",
                "  \"chain_id\": {},\n",
                "  \"shard_id\": {},\n",
                "  \"epoch_start\": {},\n",
                "  \"epoch_end\": {},\n",
                "  \"max_spend_cap\": {},\n",
                "  \"max_seq\": {},\n",
                "  \"allowed_lane\": {},\n",
                "  \"owner\": \"{}\",\n",
                "  \"cert_id\": \"{}\",\n",
                "  \"cert_hex\": \"{}\"\n",
                "}}\n"
            ),
            self.cert.header.chain_id,
            self.cert.header.shard_id,
            self.cert.header.epoch_start,
            self.cert.header.epoch_end,
            self.cert.header.max_spend_cap,
            self.cert.header.max_seq,
            self.cert.header.allowed_lane.to_u8(),
            self.cert.header.owner_address.to_bech32m(net),
            bytes_to_hex(&self.cert.cert_id()),
            bytes_to_hex(&self.cert.to_bytes()),
        )
    }

    pub fn from_json_str(json: &str) -> Result<Self, OtsError> {
        let map = parse_json_object(json)?;
        let hex = json_opt_str_strict(&map, "cert_hex")?
            .ok_or_else(|| OtsError::InvalidEncoding("missing 'cert_hex'".into()))?;
        let raw = hex_to_bytes(&hex)?;
        let cert = SessionDelegationCert::from_bytes(&raw)
            .map_err(|e| OtsError::InvalidEncoding(e.to_string()))?;
        // M-02 / M-04: Strictly type-check and cross-validate JSON metadata fields against cert.
        if let Some(cid) = json_opt_u64_strict(&map, "chain_id")?
            && cid != cert.header.chain_id
        {
            return Err(OtsError::InvalidEncoding(
                "JSON 'chain_id' mismatches 'cert_hex'".into(),
            ));
        }
        if let Some(sid) = json_opt_u64_strict(&map, "shard_id")?
            && sid != cert.header.shard_id as u64
        {
            return Err(OtsError::InvalidEncoding(
                "JSON 'shard_id' mismatches 'cert_hex'".into(),
            ));
        }
        if let Some(es) = json_opt_u64_strict(&map, "epoch_start")?
            && es != cert.header.epoch_start
        {
            return Err(OtsError::InvalidEncoding(
                "JSON 'epoch_start' mismatches 'cert_hex'".into(),
            ));
        }
        if let Some(ee) = json_opt_u64_strict(&map, "epoch_end")?
            && ee != cert.header.epoch_end
        {
            return Err(OtsError::InvalidEncoding(
                "JSON 'epoch_end' mismatches 'cert_hex'".into(),
            ));
        }
        if let Some(cap) = json_opt_u64_strict(&map, "max_spend_cap")?
            && cap != cert.header.max_spend_cap
        {
            return Err(OtsError::InvalidEncoding(
                "JSON 'max_spend_cap' mismatches 'cert_hex'".into(),
            ));
        }
        if let Some(mseq) = json_opt_u64_strict(&map, "max_seq")?
            && mseq != cert.header.max_seq
        {
            return Err(OtsError::InvalidEncoding(
                "JSON 'max_seq' mismatches 'cert_hex'".into(),
            ));
        }
        if let Some(lane) = json_opt_u64_strict(&map, "allowed_lane")?
            && lane != cert.header.allowed_lane.to_u8() as u64
        {
            return Err(OtsError::InvalidEncoding(
                "JSON 'allowed_lane' mismatches 'cert_hex'".into(),
            ));
        }
        if let Some(owner_s) = json_opt_str_strict(&map, "owner")? {
            let (o_net, o_addr) = VernamAddress::from_bech32m(&owner_s)?;
            if o_net.chain_id() != cert.header.chain_id || o_addr != cert.header.owner_address {
                return Err(OtsError::InvalidEncoding(
                    "JSON 'owner' mismatches 'cert_hex'".into(),
                ));
            }
        }
        if let Some(cert_id_s) = json_opt_str_strict(&map, "cert_id")?
            && cert_id_s.to_ascii_lowercase() != bytes_to_hex(&cert.cert_id())
        {
            return Err(OtsError::InvalidEncoding(
                "JSON 'cert_id' mismatches 'cert_hex'".into(),
            ));
        }
        Ok(Self { cert })
    }

    pub fn save_json(&self, path: impl AsRef<Path>) -> Result<(), OtsError> {
        write_file_atomic(path.as_ref(), self.to_json_string().as_bytes(), false)
    }

    pub fn load_json(path: impl AsRef<Path>) -> Result<Self, OtsError> {
        let content = read_string_bounded(path.as_ref(), MAX_TRANSFER_JSON_BYTES)?;
        Self::from_json_str(&content)
    }
}

/// Step 3C (Air-Gapped): Sign a bounded epoch [`SessionDelegationCert`] 100% offline on an
/// air-gapped [`OtsKeystoreWal`] (enforcing `min_onchain_leaf`, WAL-burning one regular OTS leaf,
/// preserving the reserved emergency `KeyRotate` leaf, H-22, and binding `owner_account_idx` for
/// Express `CompactFastTx` spends, MED-12) and write a portable [`SessionDelegationFile`] JSON
/// envelope for the hot shard/agent/channel node.
#[allow(clippy::too_many_arguments)]
pub fn airgapped_sign_session_delegation_offline(
    cold_dir: impl AsRef<Path>,
    passphrase: Option<&[u8]>,
    shard_id: u16,
    epoch_start: u64,
    epoch_end: u64,
    max_spend_cap: u64,
    max_seq: u64,
    allowed_lane: SessionLane,
    owner_account_idx: Option<u32>,
    session_key_root: [u8; 32],
    min_onchain_leaf: Option<u32>,
    out_path: impl AsRef<Path>,
) -> Result<SessionDelegationFile, OtsError> {
    validate_cold_wallet_passphrase(passphrase, "airgapped_sign_session_delegation_offline")?;
    // MED-12: Express lane CompactFastTx spends strictly require a bound owner_account_idx;
    // fail closed BEFORE opening/burning any cold OTS leaf if omitted!
    if allowed_lane == SessionLane::Express && owner_account_idx.is_none() {
        return Err(OtsError::InvalidEncoding(
            "SessionLane::Express delegation requires Some(owner_account_idx) for CompactFastTx spends"
                .into(),
        ));
    }
    let mut ks = OtsKeystoreWal::open(cold_dir, passphrase)?;
    // M-02: Bound untrusted RPC min_onchain_leaf fast-forward so a malicious RPC cannot burn all
    // cold-wallet leaves in a single session-delegation call.
    if let Some(min_leaf) = min_onchain_leaf {
        let local_next = ks.next_leaf_index();
        let max_allowed = local_next.saturating_add(MAX_AUTO_RPC_LEAF_FAST_FORWARD);
        if min_leaf > max_allowed {
            return Err(OtsError::InvalidEncoding(format!(
                "untrusted min_onchain_leaf {min_leaf} exceeds local next_leaf {local_next} + MAX_AUTO_RPC_LEAF_FAST_FORWARD ({MAX_AUTO_RPC_LEAF_FAST_FORWARD})"
            )));
        }
    }
    let mut header = SessionDelegationHeader::new(
        ks.network().chain_id(),
        shard_id,
        epoch_start,
        epoch_end,
        max_spend_cap,
        max_seq,
        allowed_lane,
        ks.address(),
        session_key_root,
    )
    .map_err(|e| OtsError::InvalidEncoding(e.to_string()))?;
    if let Some(acct_idx) = owner_account_idx {
        header = header.with_owner_account_idx(acct_idx);
    }
    let cert = SessionDelegationCert::sign_offline(&mut ks, header, min_onchain_leaf)
        .map_err(|e| OtsError::InvalidEncoding(e.to_string()))?;
    let file = SessionDelegationFile { cert };
    file.save_json(out_path)?;
    Ok(file)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ots_sig::{MultiTierAuthVerifier, VernamAuthVerifier};
    use crate::uss_it::UssVerifierKeyStore;
    use std::sync::atomic::{AtomicU64, Ordering};

    static COLD_SEQ: AtomicU64 = AtomicU64::new(0);

    struct TempDir(PathBuf);
    impl TempDir {
        fn new(label: &str) -> Self {
            let seq = COLD_SEQ.fetch_add(1, Ordering::Relaxed);
            let p = std::env::temp_dir().join(format!(
                "vernam_cold_{}_{}_{}",
                label,
                std::process::id(),
                seq
            ));
            let _ = fs::remove_dir_all(&p);
            Self(p)
        }
        fn path(&self) -> &Path {
            &self.0
        }
    }
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn test_end_to_end_airgapped_hybrid_cold_wallet_flow() {
        let cold = TempDir::new("cold_box");
        let online = TempDir::new("online_box");
        let pw = b"airgap-vault-secret";

        // 1. AIR-GAPPED KEYGEN (HybridDual: 4-verifier N-1/N Pure-IT USS + H=4 WOTS+ Merkle).
        let params = UssParams::full_dishonest_majority(4).unwrap();
        let (watch_orig, watch_path, uss_bundle) = airgapped_keygen_hybrid(
            cold.path(),
            "treasury-cold",
            Network::Mainnet,
            4,
            params,
            4,
            Some(pw),
            true,
        )
        .expect("airgapped hybrid keygen");

        // Verify watch_only.json contains valid vrnm1... address and ZERO spend secrets.
        let watch_json = fs::read_to_string(&watch_path).unwrap();
        assert!(watch_json.contains("\"address\": \"vrnm1p"));
        assert!(!watch_json.contains("sk_seed"));
        assert!(!watch_json.contains("sk_prf"));
        assert_eq!(uss_bundle.verifier_files.len(), 4);

        // Deliver ONLY verifier 3's independent encrypted share file + transport key to honest Validator 3 (x=4).
        let v3_key = uss_bundle.verifier_key(3).expect("V3 transport key");
        let v0_key = uss_bundle.verifier_key(0).expect("V0 transport key");
        // C-08: Wrong verifier key OR wrong passphrase MUST fail MAC verification (no plaintext dump on disk!).
        assert!(UssVerifierExportBundle::load_verifier_file_encrypted(
            &uss_bundle.verifier_files[3].1,
            &v0_key,
            Some(pw),
        )
        .is_err());
        assert!(UssVerifierExportBundle::load_verifier_file_encrypted(
            &uss_bundle.verifier_files[3].1,
            &v3_key,
            None,
        )
        .is_err());
        let (acct_v3, shares_v3) = UssVerifierExportBundle::load_verifier_file_encrypted(
            &uss_bundle.verifier_files[3].1,
            &v3_key,
            Some(pw),
        )
        .expect("load V3 encrypted USS share file");
        assert_eq!(acct_v3, watch_orig.address);
        assert_eq!(shares_v3.len(), 4);
        let mut v3_store = UssVerifierKeyStore::new(4).unwrap();
        for s in shares_v3 {
            v3_store.install_share(*acct_v3.as_bytes(), s).unwrap();
        }
        let mut honest_node = MultiTierAuthVerifier::with_uss_store(v3_store);

        // 2. ONLINE WATCH-ONLY TX PREP (0 spend keys on online machine).
        let watch = WatchOnlyWallet::load_json(&watch_path).expect("import watch-only");
        assert_eq!(watch, watch_orig);

        let recipient = VernamAddress::from_bytes([0x9Au8; 32]);
        let unsigned_path = online.path().join("unsigned_tx.json");
        let unsigned = online_prepare_unsigned_tx_with_uss_hwm(
            &watch,
            recipient,
            50_000,
            10_000,
            1,
            500,
            0,
            Some(0),
            Some("cold-payment-1".to_string()),
            &unsigned_path,
        )
        .expect("prepare unsigned tx");
        assert!(unsigned.human_summary().contains("vrnm1p"));

        // 3. AIR-GAPPED OFFLINE SIGNING (burns WAL leaf #0 + USS slot #0).
        let signed_path = online.path().join("signed_tx.json");
        let signed_file = airgapped_sign_hybrid_tx_file(
            cold.path(),
            Some(pw),
            &unsigned_path,
            &signed_path,
        )
        .expect("airgapped hybrid sign");
        assert_eq!(signed_file.signed_tx.auth_tier(), AuthTier::HybridDual);

        // 4. UNTRUSTED ONLINE BROADCAST & HONEST NODE VERIFICATION.
        let loaded_signed = SignedTxFile::load_json(&signed_path).expect("load signed_tx.json");
        assert_eq!(loaded_signed, signed_file);

        // Honest node verifies BOTH Pure-IT USS AND PQ-OTS atomically!
        honest_node
            .verify_signed_tx(&loaded_signed.signed_tx, Network::Mainnet.chain_id(), 100)
            .expect("honest verifier accepts cold-signed HybridDual tx");

        // Replay by malicious RPC node is immediately rejected!
        assert!(honest_node
            .verify_signed_tx(&loaded_signed.signed_tx, Network::Mainnet.chain_id(), 101)
            .is_err());
    }

    #[test]
    fn test_airgapped_sign_session_delegation_offline_roundtrip() {
        let cold = TempDir::new("sess_cold");
        let out_dir = TempDir::new("sess_out");
        let pw = b"offline-delegation-pass";

        let (watch, _wp) =
            airgapped_keygen_ots(cold.path(), "alice_cold", Network::Mainnet, 4, Some(pw), false)
                .expect("offline keygen");

        let deleg_path = out_dir.path().join("session_delegation.json");
        // MED-12: Omitting owner_account_idx on Express lane MUST fail closed without burning a leaf.
        assert!(
            airgapped_sign_session_delegation_offline(
                cold.path(),
                Some(pw),
                5,
                100,
                200,
                500_000,
                10_000,
                SessionLane::Express,
                None,
                [0xEEu8; 32],
                Some(3),
                &deleg_path,
            )
            .is_err()
        );
        let file = airgapped_sign_session_delegation_offline(
            cold.path(),
            Some(pw),
            5,       // shard 5
            100,     // epoch_start
            200,     // epoch_end
            500_000, // max_spend_cap
            10_000,  // max_seq
            SessionLane::Express,
            Some(42), // MED-12: owner_account_idx bound for Express CompactFastTx spends
            [0xEEu8; 32],
            Some(3), // H-22: backup-restore min_onchain_leaf guard
            &deleg_path,
        )
        .expect("airgapped offline session delegation");
        assert_eq!(file.cert.owner_sig.leaf_index, 3);
        assert_eq!(file.cert.header.owner_account_idx, Some(42));

        let reloaded = SessionDelegationFile::load_json(&deleg_path).expect("reload json");
        assert_eq!(reloaded, file);
        assert_eq!(reloaded.cert.header.owner_address, watch.address);
        reloaded
            .cert
            .verify_offline(Network::Mainnet.chain_id(), 150)
            .expect("verify inside epoch window");
        assert!(reloaded
            .cert
            .verify_offline(Network::Mainnet.chain_id(), 201)
            .is_err());
    }

    #[test]
    fn test_h02_m02_cold_wallet_hybrid_downgrade_block_and_strict_json_types() {
        let cold = TempDir::new("h02_cold");
        let xfer = TempDir::new("h02_xfer");
        let pw = b"hybrid-cold-pw";

        let (watch, _wp, _uss_bundle) = airgapped_keygen_hybrid(
            cold.path(),
            "hyb_cold",
            Network::Mainnet,
            4,
            UssParams::new(4, 3).unwrap(),
            2,
            Some(pw),
            false,
        )
        .expect("hybrid keygen");

        // Even if `uss_slots.bin` is deleted from a stale backup, `ots_keystore.bin` still pins
        // AuthTier::HybridDual so `airgapped_sign_tx_file` MUST refuse to downgrade to OtsHash!
        let _ = fs::remove_file(cold.path().join("uss_slots.bin"));

        let recip = VernamAddress::from_bytes([0x88u8; 32]);
        let uns_path = xfer.path().join("unsigned.json");
        let sig_path = xfer.path().join("signed.json");
        let uns = online_prepare_unsigned_tx_with_uss_hwm(
            &watch,
            recip,
            100,
            10,
            0,
            500,
            0,
            Some(0),
            None,
            &uns_path,
        )
        .expect("prepare unsigned");
        assert_eq!(uns.auth_tier, AuthTier::HybridDual);

        assert!(matches!(
            airgapped_sign_tx_file(cold.path(), Some(pw), &uns_path, &sig_path),
            Err(OtsError::AuthTierDowngrade { .. })
        ));

        // M-02: JSON type confusion (string where integer expected) MUST fail closed!
        let raw_json = fs::read_to_string(&uns_path).unwrap();
        let confused_json = raw_json.replace("\"amount\": 100", "\"amount\": \"100\"");
        assert_ne!(raw_json, confused_json);
        assert!(matches!(
            UnsignedTxFile::from_json_str(&confused_json),
            Err(OtsError::InvalidEncoding(_))
        ));

        // M-10: WatchOnlyWallet::from_json_str MUST fail closed on malformed auth_tier (never
        // silently downgrade to AuthTier::OtsHash)!
        let watch_json = watch.to_json_string();
        let bad_tier_json = watch_json.replace("\"auth_tier\": 3", "\"auth_tier\": \"HybridDual\"");
        assert_ne!(watch_json, bad_tier_json);
        assert!(matches!(
            WatchOnlyWallet::from_json_str(&bad_tier_json),
            Err(OtsError::InvalidEncoding(_))
        ));
    }

    #[test]
    fn test_r5_h04_h06_m09_m10_cold_wallet_regressions() {
        let dir = TempDir::new("r5_cold_reg");
        fs::create_dir_all(dir.path()).unwrap();

        // H-04: Crafted 73-byte USS verifier export with kdf_rounds = u32::MAX MUST fail instantly
        // BEFORE executing KDF!
        let mut forged = Vec::new();
        forged.extend_from_slice(USS_EXPORT_ENC_MAGIC);
        forged.extend_from_slice(&0u32.to_be_bytes());
        forged.extend_from_slice(&[0x11u8; 16]);
        forged.extend_from_slice(&u32::MAX.to_be_bytes());
        forged.extend_from_slice(&[0u8; 36 + 32]);
        let forged_path = dir.path().join("dos_vk.bin");
        fs::write(&forged_path, &forged).unwrap();
        let start = std::time::Instant::now();
        let res = UssVerifierExportBundle::load_verifier_file_encrypted(
            &forged_path,
            &[0x22u8; 32],
            Some(b"pw"),
        );
        assert!(res.is_err(), "H-04: u32::MAX kdf_rounds must be rejected immediately");
        assert!(
            start.elapsed() < std::time::Duration::from_secs(1),
            "H-04: kdf_rounds check must happen BEFORE KDF execution"
        );

        // M-10: Raw control char (< 0x20) in JSON string and mismatched network/tree_height MUST fail!
        let bad_ctrl = "{\"name\":\"alice\x1b[31m\"}";
        assert!(parse_json_object(bad_ctrl).is_err());

        let cold = TempDir::new("r5_ots_cold");
        let (watch, _wp) =
            airgapped_keygen_ots(cold.path(), "ots_cold", Network::Mainnet, 6, None, false)
                .unwrap();
        let bad_net = watch.to_json_string().replace("\"mainnet\"", "\"testnet\"");
        assert!(WatchOnlyWallet::from_json_str(&bad_net).is_err());
        let bad_height = watch.to_json_string().replace("\"tree_height\": 6", "\"tree_height\": 10");
        assert!(WatchOnlyWallet::from_json_str(&bad_height).is_err());

        // H-06: Malicious RPC returning `min_unused_leaf = 63` (> MAX_AUTO_RPC_LEAF_FAST_FORWARD)
        // MUST fail closed in airgapped_sign_tx_file without burning leaves!
        let uns_path = dir.path().join("jump_unsigned.json");
        let sig_path = dir.path().join("jump_signed.json");
        let recip = VernamAddress::from_bytes([0x55u8; 32]);
        online_prepare_unsigned_tx(&watch, recip, 100, 10, 1, 500, 60, None, &uns_path).unwrap();
        assert!(
            airgapped_sign_tx_file(cold.path(), None, &uns_path, &sig_path).is_err(),
            "H-06: unbounded min_unused_leaf jump must fail closed"
        );
        // Verify local leaf was NOT burned!
        let ks_check = OtsKeystoreWal::open(cold.path(), None).unwrap();
        assert_eq!(ks_check.next_leaf_index(), 0);
        drop(ks_check);

        // M-09: AuthTier::ItUss keystore MUST refuse OtsHash downgrade AND reject spend-domain
        // `sign_message_crash_safe_with_min_leaf`!
        let it_dir = TempDir::new("r5_ituss_cold");
        let mut it_ks = OtsKeystoreWal::create_offline_with_tier(
            it_dir.path(),
            Network::Mainnet,
            4,
            AuthTier::ItUss,
            None,
        )
        .unwrap();
        let utx = UnsignedTx::express(Network::Mainnet, it_ks.address(), recip, 100, 10, 1, 500);
        assert!(matches!(
            it_ks.sign_tx_crash_safe(&utx, None),
            Err(OtsError::AuthTierDowngrade { .. })
        ));
        assert!(matches!(
            it_ks.sign_message_crash_safe_with_min_leaf(
                crate::ots_sig::TxDomain::Express,
                Network::Mainnet.chain_id(),
                b"spend",
                None
            ),
            Err(OtsError::AuthTierDowngrade { .. })
        ));
        // M-02 regression: KeyRotate on non-OtsHash keystore rejected unless VRNM_USS_ENROLL_V1.
        assert!(matches!(
            it_ks.sign_message_crash_safe_with_min_leaf(
                crate::ots_sig::TxDomain::KeyRotate,
                Network::Mainnet.chain_id(),
                b"VRNM_SESS_DELEG_V1_fake",
                None
            ),
            Err(OtsError::AuthTierDowngrade { .. })
        ));
        // M-02 regression: airgapped_sign_session_delegation_offline rejects large min_onchain_leaf jump.
        let deleg_out = dir.path().join("deleg_jump.json");
        assert!(
            airgapped_sign_session_delegation_offline(
                cold.path(),
                None,
                0,
                1,
                10,
                1000,
                10,
                crate::ots_session::SessionLane::Express,
                Some(7),
                [0xABu8; 32],
                Some(MAX_AUTO_RPC_LEAF_FAST_FORWARD + 1),
                &deleg_out,
            )
            .is_err()
        );

        // H-03 regression: Air-gapped HybridDual wallet provisioned via UssVerifierExportBundle
        // MUST reject pre-first-spend ItUss downgrade even when SpentLeafRegistry is empty!
        let hyb_dir = TempDir::new("r6_h03_hybrid");
        let hyb_params = crate::uss_it::UssParams::full_dishonest_majority(4).unwrap();
        let (hyb_watch, _wp, hyb_bundle) = airgapped_keygen_hybrid(
            hyb_dir.path(),
            "hyb_treasury",
            Network::Mainnet,
            4,
            hyb_params,
            2,
            None,
            false,
        )
        .unwrap();
        assert_eq!(hyb_bundle.auth_tier, AuthTier::HybridDual);
        let v0_key = hyb_bundle.verifier_key(0).unwrap();
        let (acct_v0, shares_v0) = UssVerifierExportBundle::load_verifier_file_encrypted(
            &hyb_bundle.verifier_files[0].1,
            &v0_key,
            None,
        )
        .unwrap();
        assert_eq!(acct_v0, hyb_watch.address);
        let mut v0_store = UssVerifierKeyStore::new(1).unwrap();
        for s in shares_v0 {
            v0_store.install_share(*acct_v0.as_bytes(), s).unwrap();
        }
        // Roundtrip persistence must keep HybridDual pin!
        let store_bytes = v0_store.to_bytes();
        let mut v0_restored = UssVerifierKeyStore::from_bytes(&store_bytes).unwrap();
        assert_eq!(
            v0_restored.required_auth_tier_u8(*acct_v0.as_bytes()),
            Some(AuthTier::HybridDual.to_u8())
        );
        // Attempt pre-first-spend ItUss downgrade with an empty SpentLeafRegistry:
        let mut empty_reg = crate::ots_sig::SpentLeafRegistry::default();
        let drain_tx = UnsignedTx::express(
            Network::Mainnet,
            hyb_watch.address,
            recip,
            999,
            10,
            1,
            500,
        );
        let mut uss_book =
            crate::uss_it::UssWalBook::open_encrypted(hyb_dir.path().join("uss_slots.bin"), None)
                .unwrap();
        let limbs = drain_tx.to_uss_limbs_for_tier(0, AuthTier::ItUss);
        let forged_uss_sig = uss_book.sign_next_crash_safe(&limbs).unwrap();
        let downgraded_tx = crate::ots_sig::SignedTx {
            tx: drain_tx,
            auth: crate::ots_sig::TxAuthProof::ItUss {
                sig: forged_uss_sig,
            },
        };
        assert!(matches!(
            downgraded_tx.verify_full(
                Network::Mainnet.chain_id(),
                10,
                Some(&mut v0_restored),
                Some(&mut empty_reg),
            ),
            Err(OtsError::AuthTierDowngrade {
                required: AuthTier::HybridDual,
                provided: AuthTier::ItUss,
            })
        ));
    }

    #[test]
    fn test_r10_h13_h14_m9_l10_cold_wallet_regressions() {
        let cold = TempDir::new("r10_h13_hybrid");
        let xfer = TempDir::new("r10_h13_xfer");
        let pw = b"r10-hybrid-passphrase";
        let params = crate::uss_it::UssParams::full_dishonest_majority(4).unwrap();

        // H-14: Empty passphrase must be rejected across all builds.
        assert!(airgapped_keygen_ots(cold.path(), "empty_pw", Network::Mainnet, 4, Some(b""), false).is_err());
        assert!(airgapped_keygen_hybrid(cold.path(), "empty_pw", Network::Mainnet, 4, params, 4, Some(b""), false).is_err());

        // H-13: HybridDual backup-restore MUST fast-forward USS slots via `min_unused_uss_slot`!
        let (watch, _wp, mut bundle) = airgapped_keygen_hybrid(
            cold.path(),
            "r10_hyb",
            Network::Mainnet,
            4,
            params,
            6,
            Some(pw),
            false,
        )
        .expect("keygen hybrid");
        let recip = VernamAddress::from_bytes([0x99u8; 32]);
        let uns_path = xfer.path().join("u_h13.json");
        let sig_path = xfer.path().join("s_h13.json");
        let env = online_prepare_unsigned_tx_with_uss_hwm(
            &watch,
            recip,
            500,
            10,
            3,
            1000,
            3,
            Some(3),
            None,
            &uns_path,
        )
        .expect("prepare with min_unused_uss_slot=3");
        assert_eq!(env.min_unused_uss_slot, Some(3));
        let loaded = UnsignedTxFile::load_json(&uns_path).expect("reload unsigned tx");
        assert_eq!(loaded.min_unused_uss_slot, Some(3));

        // Sign in-memory (H-15 TOCTOU-free API) -> must fast-forward BOTH OTS leaf to 3 AND USS slot to 3!
        let signed = airgapped_sign_hybrid_tx_in_memory(
            cold.path(),
            Some(pw),
            &loaded,
            &sig_path,
            false,
        )
        .expect("sign hybrid with fast-forward");
        match &signed.signed_tx.auth {
            crate::ots_sig::TxAuthProof::HybridDual { uss_sig, ots_sig, .. } => {
                assert_eq!(ots_sig.leaf_index, 3, "OTS leaf must fast-forward to 3");
                assert_eq!(uss_sig.slot_id, 3, "H-13: USS slot must fast-forward to 3 (never reuse 0..2)");
            }
            other => panic!("expected HybridDual proof, got {other:?}"),
        }
        // Verify slots 0..=3 are all burned in uss_slots.bin!
        let uss_check = UssWalBook::open_encrypted(cold.path().join("uss_slots.bin"), Some(pw)).unwrap();
        for sid in 0..=3 {
            assert!(uss_check.is_burned(sid), "H-13: USS slot {sid} must be burned");
        }
        assert_eq!(uss_check.peek_next_slot_id(), Some(4));

        // L-10: Escaped control chars (\u001b, \u009b) and BiDi override (\u202e) MUST be rejected!
        assert!(parse_json_object("{\"name\":\"evil\\u001b[31m\"}").is_err());
        assert!(parse_json_object("{\"name\":\"evil\\u009b31m\"}").is_err());
        assert!(parse_json_object("{\"name\":\"evil\\u202etest\"}").is_err());

        // M-9: Symlink replacing a verifier export file MUST fail wipe_files without destroying target!
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            let victim = xfer.path().join("precious_victim.txt");
            fs::write(&victim, b"DO NOT WIPE ME").unwrap();
            let v0_path = bundle.verifier_files[0].1.clone();
            fs::remove_file(&v0_path).unwrap();
            symlink(&victim, &v0_path).unwrap();
            assert!(
                bundle.wipe_files().is_err(),
                "M-9: wipe_files must fail closed on symlink"
            );
            assert_eq!(
                fs::read(&victim).unwrap(),
                b"DO NOT WIPE ME",
                "M-9: symlink target must remain untouched"
            );
        }
    }

    #[test]
    fn test_r11_h08_l08_l09_cold_wallet_regressions() {
        let cold = TempDir::new("r11_h08_cold");
        let xfer = TempDir::new("r11_h08_xfer");
        let pw = b"r11-h08-passphrase";
        let params = crate::uss_it::UssParams::full_dishonest_majority(4).unwrap();
        let (watch, _wp, _bundle) = airgapped_keygen_hybrid(
            cold.path(),
            "r11_hyb",
            Network::Mainnet,
            4,
            params,
            4,
            Some(pw),
            false,
        )
        .expect("hybrid keygen");

        // L-09: Debug formatting MUST redact view_key secret material.
        let mut watch_with_vk = watch.clone();
        watch_with_vk.view_key = Some([0xABu8; 32]);
        let dbg_str = format!("{watch_with_vk:?}");
        assert!(dbg_str.contains("[REDACTED]"), "L-09: Debug must redact view_key");
        assert!(!dbg_str.contains("171, 171"), "L-09: raw view_key bytes must not leak in Debug");

        // H-08: online_prepare_unsigned_tx MUST fail closed for HybridDual wallets.
        let recip = VernamAddress::from_bytes([0x44u8; 32]);
        let uns_path = xfer.path().join("u_h08.json");
        assert!(
            online_prepare_unsigned_tx(&watch, recip, 100, 10, 0, 500, 2, None, &uns_path).is_err(),
            "H-08: online_prepare_unsigned_tx must reject HybridDual without min_unused_uss_slot"
        );
        assert!(
            online_prepare_unsigned_tx_with_uss_hwm(
                &watch, recip, 100, 10, 0, 500, 2, None, None, &uns_path
            )
            .is_err(),
            "H-08: online_prepare_unsigned_tx_with_uss_hwm must reject HybridDual with None"
        );

        // H-08: Stripping min_unused_uss_slot to null in JSON MUST be rejected by from_json_str.
        let env = online_prepare_unsigned_tx_with_uss_hwm(
            &watch,
            recip,
            100,
            10,
            0,
            500,
            2,
            Some(2),
            None,
            &uns_path,
        )
        .expect("prepare valid hybrid envelope");
        let stripped_json = env
            .to_json_string()
            .replace("\"min_unused_uss_slot\": 2", "\"min_unused_uss_slot\": null");
        assert!(
            UnsignedTxFile::from_json_str(&stripped_json).is_err(),
            "H-08: HybridDual UnsignedTxFile with null min_unused_uss_slot must fail closed"
        );

        // H-08: In-memory UnsignedTxFile with min_unused_uss_slot: None MUST fail closed in
        // airgapped_sign_hybrid_tx_in_memory without burning OTS leaves or USS slots!
        let mut forged = env.clone();
        forged.min_unused_uss_slot = None;
        let sig_path = xfer.path().join("s_h08.json");
        assert!(
            airgapped_sign_hybrid_tx_in_memory(cold.path(), Some(pw), &forged, &sig_path, false)
                .is_err(),
            "H-08: airgapped_sign_hybrid_tx_in_memory must reject None min_unused_uss_slot"
        );
        let ks_check = OtsKeystoreWal::open(cold.path(), Some(pw)).unwrap();
        assert_eq!(ks_check.next_leaf_index(), 0, "H-08: OTS leaf must not be burned");
        let uss_check =
            UssWalBook::open_encrypted(cold.path().join("uss_slots.bin"), Some(pw)).unwrap();
        assert_eq!(uss_check.peek_next_slot_id(), Some(0), "H-08: USS slot must not be burned");

        // L-08: write_file_atomic cleans up temp file when rename fails (e.g., target is a dir).
        let dir_target = xfer.path().join("target_is_dir");
        fs::create_dir_all(&dir_target).unwrap();
        assert!(write_file_atomic(&dir_target, b"payload", true).is_err());
        let leftover_tmps: Vec<_> = fs::read_dir(xfer.path())
            .unwrap()
            .filter_map(|e| e.ok())
            .filter(|e| e.file_name().to_string_lossy().contains(".tmp."))
            .collect();
        assert!(
            leftover_tmps.is_empty(),
            "L-08: failed atomic rename must clean up temp file, found {leftover_tmps:?}"
        );
    }

    #[test]
    fn test_r12_h05_l07_l08_cold_wallet_regressions() {
        let cold = TempDir::new("r12_cold");
        let xfer = TempDir::new("r12_xfer");
        fs::create_dir_all(xfer.path()).unwrap();

        let pw = b"r12-cold-secret";
        let (watch, _wpath) =
            airgapped_keygen_ots(cold.path(), "r12-ots", Network::Mainnet, 4, Some(pw), true)
                .unwrap();

        let recipient = VernamAddress([0x55u8; 32]);
        let unsigned_path = xfer.path().join("unsigned.json");
        let signed_path = xfer.path().join("signed.json");
        let unsigned = online_prepare_unsigned_tx(
            &watch,
            recipient,
            1_000,
            10,
            0,
            0,
            0,
            None,
            &unsigned_path,
        )
        .unwrap();

        // H-05: Empty passphrase MUST be rejected across ALL airgapped signing/delegation paths.
        assert!(
            airgapped_sign_tx_in_memory(cold.path(), Some(b""), &unsigned, &signed_path, false)
                .is_err(),
            "H-05: airgapped_sign_tx_in_memory must reject empty passphrase"
        );
        assert!(
            airgapped_sign_tx_file(cold.path(), Some(b""), &unsigned_path, &signed_path).is_err(),
            "H-05: airgapped_sign_tx_file must reject empty passphrase"
        );
        assert!(
            airgapped_sign_tx_file_with_leaf_override(
                cold.path(),
                Some(b""),
                &unsigned_path,
                &signed_path
            )
            .is_err(),
            "H-05: airgapped_sign_tx_file_with_leaf_override must reject empty passphrase"
        );
        assert!(
            airgapped_sign_hybrid_tx_in_memory(
                cold.path(),
                Some(b""),
                &unsigned,
                &signed_path,
                false
            )
            .is_err(),
            "H-05: airgapped_sign_hybrid_tx_in_memory must reject empty passphrase"
        );
        assert!(
            airgapped_sign_session_delegation_offline(
                cold.path(),
                Some(b""),
                0,
                1,
                10,
                5_000,
                16,
                SessionLane::Express,
                Some(1),
                [0xAAu8; 32],
                Some(0),
                xfer.path().join("deleg.json"),
            )
            .is_err(),
            "H-05: airgapped_sign_session_delegation_offline must reject empty passphrase"
        );

        #[cfg(feature = "mainnet")]
        {
            assert!(
                airgapped_sign_tx_in_memory(cold.path(), None, &unsigned, &signed_path, false)
                    .is_err(),
                "H-05: mainnet airgapped_sign_tx_in_memory must reject None passphrase"
            );
            assert!(
                airgapped_sign_tx_file(cold.path(), None, &unsigned_path, &signed_path).is_err(),
                "H-05: mainnet airgapped_sign_tx_file must reject None passphrase"
            );
            assert!(
                airgapped_sign_hybrid_tx_in_memory(
                    cold.path(),
                    None,
                    &unsigned,
                    &signed_path,
                    false
                )
                .is_err(),
                "H-05: mainnet airgapped_sign_hybrid_tx_in_memory must reject None passphrase"
            );
            assert!(
                airgapped_sign_session_delegation_offline(
                    cold.path(),
                    None,
                    0,
                    1,
                    10,
                    5_000,
                    16,
                    SessionLane::Express,
                    Some(1),
                    [0xAAu8; 32],
                    Some(0),
                    xfer.path().join("deleg.json"),
                )
                .is_err(),
                "H-05: mainnet airgapped_sign_session_delegation_offline must reject None passphrase"
            );
        }

        // L-07: export_split_files_encrypted_with_tier MUST reject symlink out_dir and create
        // new nested directories atomically with mode 0o700 (never following symlink chmod!).
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            let victim_dir = xfer.path().join("victim_dir");
            fs::create_dir_all(&victim_dir).unwrap();
            fs::set_permissions(&victim_dir, fs::Permissions::from_mode(0o755)).unwrap();
            let link_dir = xfer.path().join("symlink_out");
            symlink(&victim_dir, &link_dir).unwrap();

            assert!(
                UssVerifierExportBundle::export_split_files_encrypted_with_tier(
                    watch.address,
                    AuthTier::HybridDual,
                    &[vec![]],
                    &link_dir,
                    Some(pw),
                )
                .is_err(),
                "L-07: export_split_files_encrypted_with_tier must reject symlink out_dir"
            );
            let victim_mode = fs::metadata(&victim_dir).unwrap().permissions().mode() & 0o777;
            assert_eq!(
                victim_mode, 0o755,
                "L-07: symlink target directory permissions must not be modified"
            );

            // Newly created nested owner-only export directory gets 0o700.
            let nested_out = xfer.path().join("nested_secret_parent").join("uss_exports");
            let _bundle = UssVerifierExportBundle::export_split_files_encrypted_with_tier(
                watch.address,
                AuthTier::HybridDual,
                &[vec![]],
                &nested_out,
                Some(pw),
            )
            .unwrap();
            let out_mode = fs::metadata(&nested_out).unwrap().permissions().mode() & 0o777;
            assert_eq!(out_mode, 0o700, "L-07: created export dir must be 0o700");

            // Symlink parent in write_file_atomic must also be rejected!
            assert!(
                write_file_atomic(&link_dir.join("secret.bin"), b"data", true).is_err(),
                "L-07: write_file_atomic must reject symlink parent directory"
            );
        }

        // L-08: WatchOnlyWallet::from_json_str round-trips view_key cleanly and rejects bad types
        // while zeroizing via RAII ZeroizeJsonMap.
        let json = watch.to_json_string();
        let parsed = WatchOnlyWallet::from_json_str(&json).unwrap();
        assert_eq!(parsed.view_key, watch.view_key);
        let bad_vk_json = json.replace("\"view_key_hex\": \"", "\"view_key_hex\": 12345, \"x\": \"");
        assert!(WatchOnlyWallet::from_json_str(&bad_vk_json).is_err());
    }
}
