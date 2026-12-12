//! Decentralized Multi-VPS P2P Validator Node for Vernam (VRNM).
//!
//! Zero external crates (`std::net`, `std::sync`, `std::thread`, `std::io`, `std::time`).
//! Zero computational cryptography (no SHA-256, RSA, ECDSA, AES, or zk-SNARKs):
//! - Block chain tags use deterministic Carter-Wegman polynomial authentication over
//!   the Mersenne prime field `F_(2^127 - 1)` (`crate::field`).
//! - Live BB84 + Weak/Vacuum Decoy-State QKD link telemetry (`crate::qkd::Bb84Channel`)
//!   with volatile secret zeroization (`crate::field::zeroize_slice`).
//! - Bitcoin Core-style DNS (`std::net::ToSocketAddrs`) + `ip:port` seed bootstrap
//!   and automatic transitive peer gossip (`A <-> B <-> C` self-organizes into a full mesh).
//! - Automatic block gossip with tag deduplication (zero gossip storms) and catch-up sync
//!   for late-joining nodes.

use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::fmt;
use std::fs::{self, OpenOptions};
use std::io::{self, Read, Write};
use std::net::{IpAddr, Ipv4Addr, Shutdown, SocketAddr, TcpListener, TcpStream, ToSocketAddrs};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use crate::address::{Network, VernamAddress};
use crate::field::{
    PRIME_P, add_mod, ct_eq_16, ct_eq_u128, fill_os_random, mul_mod, random_field_elem, reduce,
    zeroize_slice, zeroize_u128,
};
use crate::http_fanout::{
    FanoutLimiter, FirstMatchOutcome, fanout_first_match, fanout_for_each, fanout_map,
};
use crate::ots_sig::{
    AuthTier, OtsMerkleTree, OtsPublicKey, OtsSecretSeed, OtsSignature, SignedTx,
    SpentLeafRegistry, TxAuthProof, TxDomain, uss_share_enrollment_message, verify_ots_signature,
};
use crate::p2p_mesh::{
    AntiEclipsePeerTable, BanReason, DEFAULT_BAN_DURATION_SECS, DEFAULT_BAN_THRESHOLD,
    HandshakeChallenge, HandshakeResponse, MeshPeer, PeerBanManager, SubnetDiversityPolicy,
    cached_or_literal_peer_ip, canonicalize_ip, derive_node_id, resolve_peer_ips_all,
};
use crate::protocol_bridge::{compute_tx_nullifier, signed_tx_slot_index};
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
use crate::qkd::{Bb84Channel, Bb84Config, OsEntropySource};
use crate::safety_finality::{
    BlockHeader, ConsensusAuthVerifier, DEFAULT_MAX_REORG_DEPTH, Digest32, EquivocationProof,
    FinalityGuard, FraudProof, HashOtsPublicKey, HashOtsValidatorKey, QuorumCertificate,
    SubjectiveCheckpoint, ValidatorAuthRegistry, ValidatorVoteSig, domain_digest_256,
};
pub use crate::testnet_server::{DEFAULT_RATE_LIMIT_PER_SEC, IpRateLimiter, MAX_TRACKED_IPS};
use crate::testnet_server::{
    MAX_USS_ENROLLED_ACCOUNTS, MAX_USS_SLOTS_PER_ACCOUNT, MAX_USS_TOTAL_SLOTS,
    devnet_genesis_validator_pubkeys, is_devnet_genesis_validator_pubkey,
};
use crate::tokenomics::{
    BPS_DENOMINATOR, DEFAULT_EXPRESS_FEE, DEFAULT_FEE_BURN_BPS, MAX_SUPPLY,
};
use crate::uss_it::{UssVerifierKeyStore, UssVerifierShare};

/// Dedicated treasury account ID used by `/faucet` so faucet credits flow through
/// real P2P block propagation and consensus validation.
pub const TREASURY_ACCOUNT_ID: u32 = u32::MAX;

/// Initial treasury balance at genesis (10,000,000 VRNM test units), strictly capped within `MAX_SUPPLY`.
pub const TREASURY_INITIAL_BALANCE: u64 = 10_000_000;

/// Strict per-request faucet cap for P2P nodes.
pub const MAX_P2P_FAUCET_PER_REQUEST: u64 = 100_000;

const _: () = assert!(TREASURY_INITIAL_BALANCE <= MAX_SUPPLY);

/// Domain separator for P2P transaction sender Carter-Wegman authentication tags (`F_(2^127 - 1)`).
/// Strictly disjoint from `AUTH_DOMAIN_P2P_TX = 5` (matches `testnet_server::AUTH_DOMAIN_REGISTER = 4`).
pub const AUTH_DOMAIN_REGISTER: u64 = 4;

/// Strictly disjoint from `testnet_server::AUTH_DOMAIN_REGISTER = 4` (matches `wallet::AUTH_DOMAIN_P2P_TX = 5`).
pub const AUTH_DOMAIN_P2P_TX: u64 = 5;

/// Compute the 128-bit Carter-Wegman authentication tag authorizing a `POST /p2p/register` refill
/// for an already-claimed account under `AUTH_DOMAIN_REGISTER = 4` (H-33).
pub fn compute_p2p_register_auth_tag(
    account_id: u32,
    auth_page_id: u64,
    batch_digest: &[u8; 32],
    r: u128,
    s: u128,
) -> [u8; 16] {
    let r = reduce(r);
    let mut acc = mul_mod(reduce(AUTH_DOMAIN_REGISTER as u128), r);
    acc = mul_mod(add_mod(acc, reduce(account_id as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(auth_page_id as u128)), r);
    let lo = u128::from_le_bytes(batch_digest[0..16].try_into().unwrap());
    let hi = u128::from_le_bytes(batch_digest[16..32].try_into().unwrap());
    acc = mul_mod(add_mod(acc, reduce(lo)), r);
    acc = mul_mod(add_mod(acc, reduce(hi)), r);
    add_mod(acc, reduce(s)).to_le_bytes()
}

/// Maximum one-time sender auth keys accepted in a single `POST /p2p/register` call.
const MAX_REGISTER_KEYS_PER_CALL: usize = 256;

/// Maximum total one-time sender auth keys tracked simultaneously by a single P2P node.
const MAX_TOTAL_SENDER_AUTH_KEYS: usize = 65_536;

/// Environment variable for loading a private P2P block-sealing key (`<r_hex>:<s_hex>`).
pub const P2P_SEAL_KEY_ENV: &str = "VRNM_P2P_SEAL_KEY";

/// Maximum number of recent node events retained in `GET /status`.
pub const MAX_RECENT_EVENTS: usize = 32;

/// Default outbound peer HTTP timeout (2 seconds).
pub const DEFAULT_PEER_TIMEOUT: Duration = Duration::from_secs(2);

/// Maximum concurrent outbound peer HTTP requests per `gossip_block_to_peers` fanout.
const P2P_GOSSIP_MAX_CONCURRENCY: usize = 16;

/// Maximum concurrent outbound peer HTTP requests per `run_announce_and_sync` pass.
const P2P_SYNC_MAX_CONCURRENCY: usize = 8;

/// Subsystem-wide hard cap on concurrent outbound P2P block-gossip worker threads.
static P2P_GOSSIP_FANOUT_LIMITER: FanoutLimiter = FanoutLimiter::new(32);

/// Subsystem-wide hard cap on concurrent outbound P2P announce/sync worker threads.
static P2P_SYNC_FANOUT_LIMITER: FanoutLimiter = FanoutLimiter::new(16);

/// Maximum concurrent inbound HTTP/P2P connections permitted before returning HTTP 503.
const MAX_CONCURRENT_CONNS: usize = 64;

/// Maximum simultaneous in-flight TCP connections permitted from a single IP address (`H-6`).
const MAX_CONNS_PER_IP: usize = 8;

/// Maximum number of remote peers retained in the P2P peer table.
const MAX_PEERS: usize = 64;

/// Maximum peers permitted from any single non-loopback IPv4 `/24` (or IPv6 `/48`) subnet
/// to defeat P2P eclipse attacks.
pub const MAX_PEERS_PER_SUBNET: usize = 4;

/// Maximum pending jobs buffered in the asynchronous gossip queue.
const MAX_GOSSIP_QUEUE: usize = 256;

/// Maximum transactions permitted inside a single decoded [`P2pBlock`] (DoS / OOM cap).
pub const MAX_TXS_PER_BLOCK: usize = 4_096;

/// Bounded P2P mempool admission limits preventing per-sender or global memory-exhaustion spam.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MempoolLimits {
    pub max_total_txs: usize,
    pub max_per_sender: usize,
}

impl Default for MempoolLimits {
    fn default() -> Self {
        Self {
            max_total_txs: 65_536,
            max_per_sender: 64,
        }
    }
}

impl MempoolLimits {
    /// Enforce global and per-sender mempool caps before admitting a transaction.
    pub fn admit_check(&self, total_pending: usize, sender_pending: usize) -> Result<(), String> {
        if total_pending >= self.max_total_txs {
            return Err(format!(
                "mempool full: {} >= max_total_txs {}",
                total_pending, self.max_total_txs
            ));
        }
        if sender_pending >= self.max_per_sender {
            return Err(format!(
                "sender mempool cap reached: {} >= max_per_sender {}",
                sender_pending, self.max_per_sender
            ));
        }
        Ok(())
    }
}

/// Poison-resilient mutex lock helper so a panicked worker thread never cascades into node-wide DoS.
#[inline]
pub fn lock_or_recover<T>(m: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Maximum finalized blocks returned per `GET /p2p/blocks` page.
const MAX_BLOCKS_PER_PAGE: usize = 100;

/// Overall wall-clock deadline for reading a single inbound HTTP request (Slowloris defense).
const HTTP_READ_DEADLINE: Duration = Duration::from_secs(5);

/// Socket write timeout for HTTP responses.
const HTTP_WRITE_TIMEOUT: Duration = Duration::from_secs(5);

/// Maximum accepted HTTP request/response header size (16 KiB).
const MAX_HTTP_HEADER_BYTES: usize = 16 * 1024;

/// Maximum accepted HTTP header count per request.
const MAX_HTTP_HEADERS: usize = 64;

/// Maximum accepted HTTP request/response body size (4 MiB).
const MAX_HTTP_BODY_BYTES: usize = 4 * 1024 * 1024;

/// Maximum JSON nesting depth permitted by the built-in parser.
const MAX_JSON_DEPTH: usize = 32;

/// Maximum total JSON elements/values permitted in a single parsed document (CPU/OOM defense).
const MAX_JSON_ELEMENTS: usize = 16_384;

/// Genesis block tag (16 zero bytes, 32 hex zeros).
pub const GENESIS_TAG_HEX: &str = "00000000000000000000000000000000";

/// Private Carter-Wegman block-sealing key `(r, s)` in `F_(2^127 - 1)` (`0 < r < PRIME_P`,
/// `s < PRIME_P`), with redacted `Debug`, constant-time equality, and volatile zeroization on `Drop`.
///
/// There is intentionally NO hardcoded default key in source code: keys must be generated
/// OS-randomly, loaded from `VRNM_P2P_SEAL_KEY` / a `0600` keyfile, or provisioned pairwise per peer.
#[derive(Clone)]
pub struct BlockSealKey {
    r: u128,
    s: u128,
}

impl BlockSealKey {
    /// Generate a fresh OS-random Carter-Wegman block-sealing key via `random_field_elem`
    /// with `0 < r < PRIME_P` and `0 <= s < PRIME_P`.
    pub fn generate() -> Self {
        let r = loop {
            let candidate = random_field_elem();
            if candidate != 0 {
                break candidate;
            }
        };
        let s = random_field_elem();
        Self { r, s }
    }

    /// Construct a [`BlockSealKey`] from raw field elements, validating `0 < r < PRIME_P` and `s < PRIME_P`.
    pub fn from_raw(r: u128, s: u128) -> Result<Self, String> {
        if r == 0 || r >= PRIME_P {
            return Err("invalid BlockSealKey: r must satisfy 0 < r < PRIME_P".to_string());
        }
        if s >= PRIME_P {
            return Err("invalid BlockSealKey: s must satisfy s < PRIME_P".to_string());
        }
        Ok(Self { r, s })
    }

    /// Parse a [`BlockSealKey`] from two hexadecimal strings representing `r` and `s` in `F_(2^127 - 1)`.
    pub fn from_hex_pair(r_hex: &str, s_hex: &str) -> Result<Self, String> {
        let r = parse_field_hex(r_hex, "r")?;
        let s = parse_field_hex(s_hex, "s")?;
        Self::from_raw(r, s)
    }

    /// Encode this key as a `(r_hex, s_hex)` pair of 32-character lowercase hexadecimal strings.
    pub fn to_hex_pair(&self) -> (String, String) {
        (format!("{:032x}", self.r), format!("{:032x}", self.s))
    }

    /// Parse a serialized key string (`"<r_hex>:<s_hex>"`, `"<r_hex>,<s_hex>"`, or 64-char hex).
    pub fn from_env_str(raw: &str) -> Result<Self, String> {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err("empty P2P block-sealing key string".to_string());
        }
        if let Some((r_hex, s_hex)) = trimmed
            .split_once(':')
            .or_else(|| trimmed.split_once(','))
        {
            return Self::from_hex_pair(r_hex, s_hex);
        }
        if trimmed.len() == 64 && trimmed.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Self::from_hex_pair(&trimmed[..32], &trimmed[32..]);
        }
        Err("malformed P2P block-sealing key: expected '<r_hex>:<s_hex>'".to_string())
    }

    /// Serialize this key into `"<r_hex>:<s_hex>"` format suitable for `VRNM_P2P_SEAL_KEY` or a `0600` keyfile.
    pub fn to_env_string(&self) -> String {
        format!("{:032x}:{:032x}", self.r, self.s)
    }

    /// Load a [`BlockSealKey`] from `VRNM_P2P_SEAL_KEY` if set, otherwise load from `path`,
    /// or generate and atomically persist a fresh OS-random keyfile with `0600` permissions at `path`.
    ///
    /// Fails closed if `VRNM_P2P_SEAL_KEY` or the existing keyfile is malformed - NEVER falls back
    /// to any hardcoded constant.
    pub fn from_env_or_file(path: &Path) -> Result<Self, String> {
        if let Ok(mut env_val) = std::env::var(P2P_SEAL_KEY_ENV) {
            if !env_val.trim().is_empty() {
                let res = Self::from_env_str(&env_val);
                // SAFETY: zeroizing raw UTF-8 bytes before dropping the env string.
                zeroize_slice(unsafe { env_val.as_bytes_mut() });
                return res;
            }
        }

        match read_seal_keyfile_strict_0600(path) {
            Ok(mut raw) => {
                let res = std::str::from_utf8(&raw)
                    .map_err(|_| format!("P2P seal keyfile {} is not valid UTF-8", path.display()))
                    .and_then(Self::from_env_str);
                zeroize_slice(&mut raw);
                return res;
            }
            Err(ref e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(format!(
                    "failed to read P2P seal keyfile {}: {e}",
                    path.display()
                ));
            }
        }

        let key = Self::generate();
        write_seal_keyfile_atomic(path, &key)?;
        Ok(key)
    }

    /// Return the Carter-Wegman evaluation point `r` in `(0, PRIME_P)`.
    #[inline]
    pub fn r(&self) -> u128 {
        self.r
    }

    /// Return the Carter-Wegman shift `s` in `[0, PRIME_P)`.
    #[inline]
    pub fn s(&self) -> u128 {
        self.s
    }

    /// Derive a strictly unique per-height one-time Carter-Wegman key `(r_h, s_h)` in
    /// `F_(2^127 - 1)` bound to `(height, proposer_id, prev_tag)` so NO two blocks EVER reuse
    /// static `(r, s)` scalars (defeating algebraic polynomial MAC key recovery across blocks).
    pub fn derive_height_key(
        &self,
        height: u64,
        proposer_id: u64,
        prev_tag: &[u8; 16],
    ) -> BlockSealKey {
        let digest = domain_digest_256(
            b"VRNM_P2P_BLOCK_SEAL_PER_HEIGHT_V1",
            &[
                &self.r.to_le_bytes(),
                &self.s.to_le_bytes(),
                &height.to_le_bytes(),
                &proposer_id.to_le_bytes(),
                prev_tag,
            ],
        );
        let mut r = reduce(u128::from_le_bytes(digest[0..16].try_into().unwrap()));
        if r == 0 {
            r = 1;
        }
        let s = reduce(u128::from_le_bytes(digest[16..32].try_into().unwrap()));
        BlockSealKey { r, s }
    }

    /// C-1: Derive a strictly domain-separated per-height one-time pairwise transport MAC key
    /// `(r_pw, s_pw)` disjoint from [`Self::derive_height_key`] so observing both `block_tag` and
    /// `X-VRNM-Peer-Mac` NEVER reuses `(r, s)` even when `pairwise_key == seal_key`.
    pub fn derive_pairwise_height_key(
        &self,
        height: u64,
        proposer_id: u64,
        prev_tag: &[u8; 16],
    ) -> BlockSealKey {
        let digest = domain_digest_256(
            b"VRNM_P2P_PAIRWISE_BLOCK_MAC_PER_HEIGHT_V1",
            &[
                &self.r.to_le_bytes(),
                &self.s.to_le_bytes(),
                &height.to_le_bytes(),
                &proposer_id.to_le_bytes(),
                prev_tag,
            ],
        );
        let mut r = reduce(u128::from_le_bytes(digest[0..16].try_into().unwrap()));
        if r == 0 {
            r = 1;
        }
        let s = reduce(u128::from_le_bytes(digest[16..32].try_into().unwrap()));
        BlockSealKey { r, s }
    }

    /// Derive a strictly unique one-time Carter-Wegman key `(r_tx, s_tx)` for a single
    /// treasury transaction `(page_id, nonce)` so consecutive faucet/treasury txs never reuse `(r, s)`.
    pub fn derive_treasury_tx_key(&self, page_id: u64, nonce: u64) -> (u128, u128) {
        let digest = domain_digest_256(
            b"VRNM_P2P_TREASURY_TX_KEY_V1",
            &[
                &self.r.to_le_bytes(),
                &self.s.to_le_bytes(),
                &page_id.to_le_bytes(),
                &nonce.to_le_bytes(),
            ],
        );
        let mut r = reduce(u128::from_le_bytes(digest[0..16].try_into().unwrap()));
        if r == 0 {
            r = 1;
        }
        let s = reduce(u128::from_le_bytes(digest[16..32].try_into().unwrap()));
        (r, s)
    }
}

impl fmt::Debug for BlockSealKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BlockSealKey")
            .field("r", &"[REDACTED]")
            .field("s", &"[REDACTED]")
            .finish()
    }
}

impl PartialEq for BlockSealKey {
    fn eq(&self, other: &Self) -> bool {
        ct_eq_u128(self.r, other.r) && ct_eq_u128(self.s, other.s)
    }
}

impl Eq for BlockSealKey {}

impl Drop for BlockSealKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.s);
    }
}

fn parse_field_hex(raw: &str, label: &str) -> Result<u128, String> {
    let trimmed = raw.trim().strip_prefix("0x").unwrap_or(raw.trim());
    if trimmed.is_empty()
        || trimmed.len() > 32
        || !trimmed.bytes().all(|b| b.is_ascii_hexdigit())
    {
        return Err(format!(
            "invalid hex field element '{label}': expected 1..=32 hex digits"
        ));
    }
    u128::from_str_radix(trimmed, 16)
        .map_err(|_| format!("invalid hex field element '{label}'"))
}

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64"
    )
))]
const P2P_UNIX_O_NOFOLLOW: i32 = 0o100000;

#[cfg(all(
    target_os = "linux",
    not(any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64"
    ))
))]
const P2P_UNIX_O_NOFOLLOW: i32 = 0o400000;

#[cfg(any(
    target_os = "macos",
    target_os = "freebsd",
    target_os = "openbsd",
    target_os = "netbsd",
    target_os = "dragonfly"
))]
const P2P_UNIX_O_NOFOLLOW: i32 = 0x0100;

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
const P2P_UNIX_O_NOFOLLOW: i32 = 0;

/// L-01: Single-FD `O_NOFOLLOW` bounded read for secret `BlockSealKey` keyfiles verifying regular
/// file type and owner-only `0600` permissions on Unix.
fn read_seal_keyfile_strict_0600(path: &Path) -> io::Result<Vec<u8>> {
    const MAX_SEAL_KEYFILE_BYTES: usize = 4096;
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    if P2P_UNIX_O_NOFOLLOW != 0 {
        opts.custom_flags(P2P_UNIX_O_NOFOLLOW);
    }
    let file = opts.open(path)?;
    let meta = file.metadata()?;
    if !meta.file_type().is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("L-01: {} is not a regular file", path.display()),
        ));
    }
    #[cfg(unix)]
    {
        let mode = meta.permissions().mode() & 0o777;
        if mode & 0o077 != 0 {
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                format!(
                    "L-01: insecure permissions {:04o} on {} (must be owner-only 0600)",
                    mode,
                    path.display()
                ),
            ));
        }
    }
    if meta.len() > MAX_SEAL_KEYFILE_BYTES as u64 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("L-01: {} exceeds {MAX_SEAL_KEYFILE_BYTES} bytes", path.display()),
        ));
    }
    let mut buf = Vec::with_capacity(meta.len() as usize);
    file.take((MAX_SEAL_KEYFILE_BYTES as u64) + 1)
        .read_to_end(&mut buf)?;
    if buf.len() > MAX_SEAL_KEYFILE_BYTES {
        zeroize_slice(&mut buf);
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("L-01: {} grew past {MAX_SEAL_KEYFILE_BYTES} bytes", path.display()),
        ));
    }
    Ok(buf)
}

/// L-01: Reject symlinked / non-directory paths and ensure owner-only `0700` permissions via
/// `DirBuilder::mode(0o700)` and `O_NOFOLLOW` FD-level `set_permissions`.
fn ensure_p2p_data_dir_0700(dir: &Path) -> io::Result<()> {
    match fs::symlink_metadata(dir) {
        Ok(lmeta) => {
            if lmeta.file_type().is_symlink() || !lmeta.file_type().is_dir() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!("L-01: data_dir {} is a symlink or not a directory", dir.display()),
                ));
            }
        }
        Err(ref e) if e.kind() == io::ErrorKind::NotFound => {
            let mut builder = fs::DirBuilder::new();
            builder.recursive(true);
            #[cfg(unix)]
            builder.mode(0o700);
            match builder.create(dir) {
                Ok(()) => {}
                Err(ref ce) if ce.kind() == io::ErrorKind::AlreadyExists => {}
                Err(ce) => return Err(ce),
            }
        }
        Err(e) => return Err(e),
    }
    #[cfg(unix)]
    {
        let mut opts = OpenOptions::new();
        opts.read(true);
        if P2P_UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(P2P_UNIX_O_NOFOLLOW);
        }
        let f = opts.open(dir)?;
        let meta = f.metadata()?;
        if !meta.file_type().is_dir() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("L-01: {} is not a directory", dir.display()),
            ));
        }
        if (meta.permissions().mode() & 0o077) != 0 {
            f.set_permissions(fs::Permissions::from_mode(0o700))?;
            if (f.metadata()?.permissions().mode() & 0o077) != 0 {
                return Err(io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    format!("L-01: failed to enforce 0700 permissions on {}", dir.display()),
                ));
            }
        }
        let _ = f.sync_all();
    }
    Ok(())
}

fn write_seal_keyfile_atomic(path: &Path, key: &BlockSealKey) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            match fs::symlink_metadata(parent) {
                Ok(lmeta) => {
                    if lmeta.file_type().is_symlink() || !lmeta.file_type().is_dir() {
                        return Err(format!(
                            "L-01: parent directory {} is a symlink or not a directory",
                            parent.display()
                        ));
                    }
                }
                Err(ref e) if e.kind() == io::ErrorKind::NotFound => {
                    ensure_p2p_data_dir_0700(parent).map_err(|e| {
                        format!(
                            "failed to prepare directory {}: {e}",
                            parent.display()
                        )
                    })?;
                }
                Err(e) => {
                    return Err(format!(
                        "failed to stat parent directory {}: {e}",
                        parent.display()
                    ));
                }
            }
        }
    }

    let pid = std::process::id();
    let rnd = random_field_elem() as u64;
    let mut tmp_os = path.as_os_str().to_os_string();
    tmp_os.push(format!(".{pid}.{rnd:016x}.tmp"));
    let tmp_path = PathBuf::from(tmp_os);

    let mut payload = format!("{}\n", key.to_env_string()).into_bytes();
    let write_res: io::Result<()> = (|| {
        let mut opts = OpenOptions::new();
        // L-01: Enforce O_EXCL (`create_new`) and `O_NOFOLLOW` on temp file creation; never call
        // path-based `fs::set_permissions(path, 0o600)` after rename!
        opts.write(true).create_new(true);
        #[cfg(unix)]
        {
            opts.mode(0o600);
            if P2P_UNIX_O_NOFOLLOW != 0 {
                opts.custom_flags(P2P_UNIX_O_NOFOLLOW);
            }
        }
        let mut f = opts.open(&tmp_path)?;
        #[cfg(unix)]
        {
            f.set_permissions(fs::Permissions::from_mode(0o600))?;
        }
        f.write_all(&payload)?;
        f.sync_all()?;
        drop(f);
        fs::rename(&tmp_path, path)?;
        #[cfg(unix)]
        {
            if let Some(parent) = path.parent() {
                let dir = if parent.as_os_str().is_empty() {
                    Path::new(".")
                } else {
                    parent
                };
                let mut dopts = OpenOptions::new();
                dopts.read(true);
                if P2P_UNIX_O_NOFOLLOW != 0 {
                    dopts.custom_flags(P2P_UNIX_O_NOFOLLOW);
                }
                if let Ok(d) = dopts.open(dir) {
                    let _ = d.sync_all();
                }
            }
        }
        Ok(())
    })();
    zeroize_slice(&mut payload);

    if let Err(e) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(format!(
            "failed to persist P2P seal keyfile {}: {e}",
            path.display()
        ));
    }
    Ok(())
}

/// Compute the canonical 127-bit Carter-Wegman sender authentication tag for a [`P2pTx`]
/// over `F_(2^127 - 1)` using domain separator `AUTH_DOMAIN_P2P_TX = 5`.
pub fn compute_p2p_tx_auth_tag(
    sender: u32,
    recipient: u32,
    amount: u64,
    nonce: u64,
    page_id: u64,
    r: u128,
    s: u128,
) -> [u8; 16] {
    let r = reduce(r);
    let mut acc = mul_mod(reduce(AUTH_DOMAIN_P2P_TX as u128), r); // AUTH_DOMAIN_P2P_TX = 5
    acc = mul_mod(add_mod(acc, reduce(sender as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(recipient as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(amount as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(nonce as u128)), r);
    acc = mul_mod(add_mod(acc, reduce(page_id as u128)), r);
    add_mod(acc, reduce(s)).to_le_bytes()
}

// ============================================================================
// 1. Core Data Structures: Peers, Config, Transactions & Blocks
// ============================================================================

/// Metadata tracked for each peer validator in the Vernam P2P mesh.
#[derive(Debug, Clone, PartialEq)]
pub struct PeerInfo {
    pub node_id: u64,
    pub addr: String,
    pub height: u64,
    pub pop_score: u64,
    pub qber: f64,
    pub last_seen_secs: u64,
    pub healthy: bool,
}

/// Configuration for a decentralized Vernam P2P validator node.
#[derive(Debug, Clone)]
pub struct P2pNodeConfig {
    pub node_id: u64,
    pub bind_addr: String,
    pub advertise_addr: String,
    pub seeds: Vec<String>,
    pub gossip_interval_ms: u64,
    /// Optional explicit cluster Carter-Wegman block-sealing key.
    /// When `None`, the node loads `VRNM_P2P_SEAL_KEY` if set (failing closed if malformed)
    /// or generates a fresh node-local OS-random [`BlockSealKey`] (so cross-node blocks
    /// require either a shared cluster key or pairwise per-peer keys in `pairwise_peer_keys`).
    pub cluster_seal_key: Option<BlockSealKey>,
}

impl Default for P2pNodeConfig {
    fn default() -> Self {
        Self {
            node_id: 0,
            bind_addr: "0.0.0.0:8080".to_string(),
            advertise_addr: "127.0.0.1:8080".to_string(),
            seeds: Vec::new(),
            gossip_interval_ms: 2_000,
            cluster_seal_key: None,
        }
    }
}

/// Compact 48-byte binary / JSON authenticated transfer settled on the Vernam P2P ledger.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct P2pTx {
    pub sender: u32,
    pub recipient: u32,
    pub amount: u64,
    pub page_id: u64,
    pub nonce: u64,
    /// Mandatory 128-bit one-time Carter-Wegman sender authentication tag (`F_(2^127 - 1)`).
    pub auth_tag: [u8; 16],
}

/// Structured transaction parsing/validation error distinguishing `401 Unauthorized` auth failures
/// from `400 Bad Request` malformed or ledger errors.
#[derive(Debug, Clone, PartialEq, Eq)]
enum TxReject {
    Unauthorized(String),
    Forbidden(String),
    BadRequest(String),
    InternalError(String),
}

impl TxReject {
    fn into_string(self) -> String {
        match self {
            TxReject::Unauthorized(s)
            | TxReject::Forbidden(s)
            | TxReject::BadRequest(s)
            | TxReject::InternalError(s) => s,
        }
    }

    fn to_http_response(&self) -> HttpResponse {
        match self {
            TxReject::Unauthorized(msg) => HttpResponse::err_json(401, "Unauthorized", msg),
            TxReject::Forbidden(msg) => HttpResponse::err_json(403, "Forbidden", msg),
            TxReject::BadRequest(msg) => HttpResponse::err_json(400, "Bad Request", msg),
            TxReject::InternalError(msg) => {
                HttpResponse::err_json(500, "Internal Server Error", msg)
            }
        }
    }
}

impl P2pTx {
    /// Fixed binary wire length in bytes (`4 + 4 + 8 + 8 + 8 + 16 = 48`).
    pub const WIRE_LEN: usize = 48;

    /// Construct a new [`P2pTx`] with an explicit 16-byte Carter-Wegman `auth_tag`.
    pub const fn new(
        sender: u32,
        recipient: u32,
        amount: u64,
        page_id: u64,
        nonce: u64,
        auth_tag: [u8; 16],
    ) -> Self {
        Self {
            sender,
            recipient,
            amount,
            page_id,
            nonce,
            auth_tag,
        }
    }

    /// Construct a new [`P2pTx`] authenticated with one-time Carter-Wegman key `(r, s)`.
    pub fn new_authenticated(
        sender: u32,
        recipient: u32,
        amount: u64,
        page_id: u64,
        nonce: u64,
        r: u128,
        s: u128,
    ) -> Self {
        let auth_tag = compute_p2p_tx_auth_tag(sender, recipient, amount, nonce, page_id, r, s);
        Self {
            sender,
            recipient,
            amount,
            page_id,
            nonce,
            auth_tag,
        }
    }

    /// Encode this transaction into its 48-byte little-endian binary wire format.
    pub fn to_bytes(&self) -> [u8; Self::WIRE_LEN] {
        let mut out = [0u8; Self::WIRE_LEN];
        out[0..4].copy_from_slice(&self.sender.to_le_bytes());
        out[4..8].copy_from_slice(&self.recipient.to_le_bytes());
        out[8..16].copy_from_slice(&self.amount.to_le_bytes());
        out[16..24].copy_from_slice(&self.page_id.to_le_bytes());
        out[24..32].copy_from_slice(&self.nonce.to_le_bytes());
        out[32..48].copy_from_slice(&self.auth_tag);
        out
    }

    /// Decode a 48-byte little-endian binary transaction (including mandatory 16-byte `auth_tag`).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() != Self::WIRE_LEN {
            return Err(format!(
                "invalid binary tx length: expected {} bytes (including 16-byte auth_tag), got {}",
                Self::WIRE_LEN,
                bytes.len()
            ));
        }
        let sender = u32::from_le_bytes(bytes[0..4].try_into().expect("4-byte slice"));
        let recipient = u32::from_le_bytes(bytes[4..8].try_into().expect("4-byte slice"));
        let amount = u64::from_le_bytes(bytes[8..16].try_into().expect("8-byte slice"));
        let page_id = u64::from_le_bytes(bytes[16..24].try_into().expect("8-byte slice"));
        let nonce = u64::from_le_bytes(bytes[24..32].try_into().expect("8-byte slice"));
        let auth_tag: [u8; 16] = bytes[32..48].try_into().expect("16-byte slice");
        Ok(Self {
            sender,
            recipient,
            amount,
            page_id,
            nonce,
            auth_tag,
        })
    }

    /// Serialize this transaction to JSON (including 32-char lowercase hex `"auth_tag"`).
    pub fn to_json(&self) -> String {
        format!(
            "{{\"sender\":{},\"recipient\":{},\"amount\":{},\"page_id\":{},\"nonce\":{},\"auth_tag\":\"{}\"}}",
            self.sender,
            self.recipient,
            self.amount,
            self.page_id,
            self.nonce,
            hex_encode(&self.auth_tag)
        )
    }

    fn from_json_value_typed(v: &JsonValue) -> Result<Self, TxReject> {
        let sender = v
            .get_u32("sender")
            .ok_or_else(|| TxReject::BadRequest("missing or invalid u32 field 'sender'".to_string()))?;
        let recipient = v
            .get_u32("recipient")
            .ok_or_else(|| TxReject::BadRequest("missing or invalid u32 field 'recipient'".to_string()))?;
        let amount = v
            .get_u64("amount")
            .ok_or_else(|| TxReject::BadRequest("missing or invalid u64 field 'amount'".to_string()))?;
        let page_id = v
            .get_u64("page_id")
            .ok_or_else(|| TxReject::BadRequest("missing or invalid u64 field 'page_id'".to_string()))?;
        let nonce = v.get_u64("nonce").unwrap_or(0);
        let auth_tag_hex = v.get_str("auth_tag").ok_or_else(|| {
            TxReject::Unauthorized(
                "missing mandatory 32-hex Carter-Wegman 'auth_tag'".to_string(),
            )
        })?;
        let auth_tag = hex_decode_16(auth_tag_hex).ok_or_else(|| {
            TxReject::Unauthorized(
                "invalid 'auth_tag': expected 32 lowercase hex characters".to_string(),
            )
        })?;
        Ok(Self {
            sender,
            recipient,
            amount,
            page_id,
            nonce,
            auth_tag,
        })
    }

    fn from_json_value(v: &JsonValue) -> Result<Self, String> {
        Self::from_json_value_typed(v).map_err(TxReject::into_string)
    }
}

/// Maximum number of distinct `tx_id` keys tracked in legacy `POST /uss/share` (H-22 RAM cap).
const MAX_USS_SHARE_TX_ENTRIES: usize = 4_096;

/// Maximum length in bytes of a legacy `POST /uss/share` `share_hex` payload (H-22 RAM cap).
const MAX_USS_SHARE_HEX_LEN: usize = 512;

/// Strict ASCII hex decoder without UTF-8 byte-index slicing (C-13, L-21).
/// Rejects odd lengths, empty strings, and any non-ASCII-hex byte cleanly without panicking.
fn decode_hex_strict(s: &str) -> Option<Vec<u8>> {
    let trimmed = s.trim();
    let trimmed = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
        .unwrap_or(trimmed);
    let bytes = trimmed.as_bytes();
    if bytes.is_empty() || bytes.len() % 2 != 0 {
        return None;
    }
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.chunks_exact(2) {
        let hi = match pair[0] {
            b'0'..=b'9' => pair[0] - b'0',
            b'a'..=b'f' => pair[0] - b'a' + 10,
            b'A'..=b'F' => pair[0] - b'A' + 10,
            _ => return None,
        };
        let lo = match pair[1] {
            b'0'..=b'9' => pair[1] - b'0',
            b'a'..=b'f' => pair[1] - b'a' + 10,
            b'A'..=b'F' => pair[1] - b'A' + 10,
            _ => return None,
        };
        out.push((hi << 4) | lo);
    }
    Some(out)
}

/// Finalized P2P block chained via Carter-Wegman universal authentication over `F_(2^127 - 1)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct P2pBlock {
    pub height: u64,
    pub proposer_id: u64,
    pub prev_tag_hex: String,
    pub block_tag_hex: String,
    pub timestamp_secs: u64,
    pub txs: Vec<P2pTx>,
    /// Cryptographic `SignedTx` payloads (hex-encoded raw bytes) committed in this block (H-19).
    pub signed_txs: Vec<String>,
}

impl P2pBlock {
    /// Construct and seal a new [`P2pBlock`] using an explicit private [`BlockSealKey`]
    /// over `F_(2^127 - 1)`.
    pub fn seal(
        height: u64,
        proposer_id: u64,
        prev_tag: &[u8; 16],
        timestamp_secs: u64,
        txs: Vec<P2pTx>,
        key: &BlockSealKey,
    ) -> Self {
        Self::seal_with_signed_txs(height, proposer_id, prev_tag, timestamp_secs, txs, Vec::new(), key)
    }

    /// Construct and seal a [`P2pBlock`] carrying both legacy `P2pTx` and cryptographic
    /// `SignedTx` entries bound into `block_tag_hex` (H-19).
    pub fn seal_with_signed_txs(
        height: u64,
        proposer_id: u64,
        prev_tag: &[u8; 16],
        timestamp_secs: u64,
        txs: Vec<P2pTx>,
        signed_txs: Vec<String>,
        key: &BlockSealKey,
    ) -> Self {
        let tag = compute_block_tag_with_signed(
            height,
            proposer_id,
            prev_tag,
            timestamp_secs,
            &txs,
            &signed_txs,
            key,
        );
        Self {
            height,
            proposer_id,
            prev_tag_hex: hex_encode(prev_tag),
            block_tag_hex: hex_encode(&tag),
            timestamp_secs,
            txs,
            signed_txs,
        }
    }

    /// Compute the canonical domain-separated SHA3-256 transaction root binding all `txs` and
    /// `signed_txs` in this block (M-24: verified against `BlockHeader::tx_root` in QC block sync).
    pub fn compute_tx_root(&self) -> Digest32 {
        let mut buf = Vec::with_capacity(
            32 + self.txs.len() * P2pTx::WIRE_LEN + self.signed_txs.len() * 64,
        );
        buf.extend_from_slice(b"VRNM_P2P_TX_ROOT_V1");
        buf.extend_from_slice(&(self.txs.len() as u64).to_le_bytes());
        for tx in &self.txs {
            buf.extend_from_slice(&tx.to_bytes());
        }
        buf.extend_from_slice(&(self.signed_txs.len() as u64).to_le_bytes());
        for stx in &self.signed_txs {
            let b = stx.as_bytes();
            buf.extend_from_slice(&(b.len() as u32).to_le_bytes());
            buf.extend_from_slice(b);
        }
        crate::keccak::sha3_256(&buf)
    }

    /// Recompute and verify this block's Carter-Wegman `F_(2^127 - 1)` tag in constant time
    /// against an explicit private [`BlockSealKey`].
    pub fn verify_tag(&self, key: &BlockSealKey) -> Result<[u8; 16], String> {
        let prev_tag = hex_decode_16(&self.prev_tag_hex)
            .ok_or_else(|| "invalid 16-byte hex 'prev_tag'".to_string())?;
        let claimed_tag = hex_decode_16(&self.block_tag_hex)
            .ok_or_else(|| "invalid 16-byte hex 'block_tag'".to_string())?;
        let expected = compute_block_tag_with_signed(
            self.height,
            self.proposer_id,
            &prev_tag,
            self.timestamp_secs,
            &self.txs,
            &self.signed_txs,
            key,
        );
        if !ct_eq_16(&claimed_tag, &expected) {
            return Err(format!(
                "invalid Carter-Wegman block tag at height {}: tag verification failed",
                self.height,
            ));
        }
        Ok(expected)
    }

    /// Serialize this block to JSON.
    pub fn to_json(&self) -> String {
        let mut txs_json = String::from("[");
        for (i, tx) in self.txs.iter().enumerate() {
            if i > 0 {
                txs_json.push(',');
            }
            txs_json.push_str(&tx.to_json());
        }
        txs_json.push(']');

        let mut stxs_json = String::from("[");
        for (i, stx) in self.signed_txs.iter().enumerate() {
            if i > 0 {
                stxs_json.push(',');
            }
            stxs_json.push('"');
            stxs_json.push_str(&json_escape(stx));
            stxs_json.push('"');
        }
        stxs_json.push(']');

        format!(
            "{{\"height\":{},\"proposer_id\":{},\"prev_tag\":\"{}\",\"block_tag\":\"{}\",\"timestamp_secs\":{},\"txs\":{},\"signed_txs\":{}}}",
            self.height,
            self.proposer_id,
            json_escape(&self.prev_tag_hex),
            json_escape(&self.block_tag_hex),
            self.timestamp_secs,
            txs_json,
            stxs_json
        )
    }

    fn from_json_value(v: &JsonValue) -> Result<Self, String> {
        let height = v
            .get_u64("height")
            .ok_or_else(|| "missing or invalid u64 field 'height'".to_string())?;
        let proposer_id = v
            .get_u64("proposer_id")
            .ok_or_else(|| "missing or invalid u64 field 'proposer_id'".to_string())?;
        let prev_tag_hex = v
            .get_str("prev_tag")
            .ok_or_else(|| "missing string field 'prev_tag'".to_string())?
            .to_string();
        let block_tag_hex = v
            .get_str("block_tag")
            .ok_or_else(|| "missing string field 'block_tag'".to_string())?
            .to_string();
        let timestamp_secs = v.get_u64("timestamp_secs").unwrap_or(0);
        let txs_arr = v
            .get_array("txs")
            .ok_or_else(|| "missing array field 'txs'".to_string())?;
        if txs_arr.len() > MAX_TXS_PER_BLOCK {
            return Err(format!(
                "block tx count {} exceeds MAX_TXS_PER_BLOCK ({MAX_TXS_PER_BLOCK})",
                txs_arr.len()
            ));
        }
        let mut txs = Vec::with_capacity(txs_arr.len());
        for item in txs_arr {
            txs.push(P2pTx::from_json_value(item)?);
        }
        let mut signed_txs = Vec::new();
        if let Some(stx_arr) = v.get_array("signed_txs") {
            if stx_arr.len() > MAX_TXS_PER_BLOCK {
                return Err(format!(
                    "block signed_txs count {} exceeds MAX_TXS_PER_BLOCK ({MAX_TXS_PER_BLOCK})",
                    stx_arr.len()
                ));
            }
            for item in stx_arr {
                if let JsonValue::Str(s) = item {
                    signed_txs.push(s.clone());
                } else {
                    return Err("signed_txs elements must be hex strings".to_string());
                }
            }
        }
        Ok(Self {
            height,
            proposer_id,
            prev_tag_hex,
            block_tag_hex,
            timestamp_secs,
            txs,
            signed_txs,
        })
    }
}

/// Summary returned by [`P2pNode::announce_to_seeds_and_peers`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SyncReport {
    pub seeds_contacted: usize,
    pub peers_contacted: usize,
    pub peers_discovered: usize,
    pub blocks_synced: usize,
}

/// Compute a deterministic 127-bit Carter-Wegman universal polynomial chain tag over
/// `F_(2^127 - 1)` binding `prev_tag`, `height`, `proposer_id`, `timestamp_secs`, and all `txs`
/// (including each tx's `auth_tag`) using an explicit private [`BlockSealKey`].
pub fn compute_block_tag(
    height: u64,
    proposer_id: u64,
    prev_tag: &[u8; 16],
    timestamp_secs: u64,
    txs: &[P2pTx],
    key: &BlockSealKey,
) -> [u8; 16] {
    compute_block_tag_with_signed(height, proposer_id, prev_tag, timestamp_secs, txs, &[], key)
}

/// Domain separator for canonical `OneTimeCwKey` block tags (`C-1`, `< PRIME_P`).
const P2P_BLOCK_TAG_CW_DOMAIN: u128 = 0x5652_4E4D_424C_4B54_4147_5632u128;

/// Domain separator for canonical `OneTimeCwKey` pairwise block transport MACs (`C-1`, `< PRIME_P`).
const P2P_PAIRWISE_BLOCK_MAC_CW_DOMAIN: u128 = 0x5652_4E4D_5057_4D41_4356_3221u128;

/// Canonical injective byte encoding of block header + `txs` + `signed_txs` for `OneTimeCwKey` (`C-1`).
fn encode_block_cw_payload(
    height: u64,
    proposer_id: u64,
    prev_tag: &[u8; 16],
    timestamp_secs: u64,
    txs: &[P2pTx],
    signed_txs: &[String],
    claimed_block_tag: Option<&[u8; 16]>,
) -> Vec<u8> {
    let cap = 64 + txs.len() * P2pTx::WIRE_LEN + signed_txs.len() * 32 + 16;
    let mut out = Vec::with_capacity(cap);
    out.extend_from_slice(prev_tag);
    out.extend_from_slice(&height.to_le_bytes());
    out.extend_from_slice(&proposer_id.to_le_bytes());
    out.extend_from_slice(&timestamp_secs.to_le_bytes());
    out.extend_from_slice(&(txs.len() as u64).to_le_bytes());
    for tx in txs {
        out.extend_from_slice(&tx.sender.to_le_bytes());
        out.extend_from_slice(&tx.recipient.to_le_bytes());
        out.extend_from_slice(&tx.amount.to_le_bytes());
        out.extend_from_slice(&tx.page_id.to_le_bytes());
        out.extend_from_slice(&tx.nonce.to_le_bytes());
        out.extend_from_slice(&tx.auth_tag);
    }
    out.extend_from_slice(&(signed_txs.len() as u64).to_le_bytes());
    for stx_hex in signed_txs {
        let h = crate::keccak::sha3_256(stx_hex.as_bytes());
        out.extend_from_slice(&h);
    }
    if let Some(tag) = claimed_block_tag {
        out.extend_from_slice(tag);
    }
    out
}

/// Extended block tag binding both `txs` and `signed_txs`, delegating strictly to
/// `vernam_primitives::cw_mac::OneTimeCwKey` (leading monic sentinel `1`, full Horner with
/// trailing `* r`, final additive `+ s` eliminating additive malleability, `C-1`, `H-19`).
pub fn compute_block_tag_with_signed(
    height: u64,
    proposer_id: u64,
    prev_tag: &[u8; 16],
    timestamp_secs: u64,
    txs: &[P2pTx],
    signed_txs: &[String],
    key: &BlockSealKey,
) -> [u8; 16] {
    let derived = key.derive_height_key(height, proposer_id, prev_tag);
    let payload = encode_block_cw_payload(
        height,
        proposer_id,
        prev_tag,
        timestamp_secs,
        txs,
        signed_txs,
        None,
    );
    vernam_primitives::cw_mac::OneTimeCwKey::new(derived.r(), derived.s())
        .expect("derive_height_key always yields canonical 0 < r < PRIME_P and 0 <= s < PRIME_P")
        .mac_bytes(P2P_BLOCK_TAG_CW_DOMAIN, &payload)
        .expect("canonical OneTimeCwKey mac_bytes cannot fail")
}

/// Compute the pairwise Carter-Wegman block transport MAC (`X-VRNM-Peer-Mac`) binding ALL block
/// fields INCLUDING `claimed_block_tag` (`block.block_tag_hex`) using a strictly disjoint
/// per-height one-time key via `vernam_primitives::cw_mac::OneTimeCwKey` (`C-1`, `C-25`).
pub fn compute_pairwise_block_mac(
    height: u64,
    proposer_id: u64,
    prev_tag: &[u8; 16],
    claimed_block_tag: &[u8; 16],
    timestamp_secs: u64,
    txs: &[P2pTx],
    signed_txs: &[String],
    pairwise_key: &BlockSealKey,
) -> [u8; 16] {
    let derived = pairwise_key.derive_pairwise_height_key(height, proposer_id, prev_tag);
    let payload = encode_block_cw_payload(
        height,
        proposer_id,
        prev_tag,
        timestamp_secs,
        txs,
        signed_txs,
        Some(claimed_block_tag),
    );
    vernam_primitives::cw_mac::OneTimeCwKey::new(derived.r(), derived.s())
        .expect("derive_pairwise_height_key always yields canonical OneTimeCwKey")
        .mac_bytes(P2P_PAIRWISE_BLOCK_MAC_CW_DOMAIN, &payload)
        .expect("canonical OneTimeCwKey mac_bytes cannot fail")
}

// ============================================================================
// 2. Address Normalization & Bitcoin Core-Style DNS Seed Resolution
// ============================================================================

/// Strip optional `http://` / `https://` scheme and trailing path, validating `host:port`.
pub fn normalize_addr(raw: &str) -> Result<String, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err("empty address".to_string());
    }
    let without_scheme = trimmed
        .strip_prefix("http://")
        .or_else(|| trimmed.strip_prefix("https://"))
        .unwrap_or(trimmed);
    let authority = without_scheme
        .split('/')
        .next()
        .unwrap_or(without_scheme)
        .trim();
    let (host, port) = parse_host_port(authority)?;
    if host.contains(':') {
        Ok(format!("[{host}]:{port}"))
    } else {
        Ok(format!("{host}:{port}"))
    }
}

/// Split and validate a `host:port` or `[ipv6]:port` string.
pub fn parse_host_port(authority: &str) -> Result<(String, u16), String> {
    if authority.is_empty() || authority.chars().any(|c| c.is_whitespace() || c.is_control()) {
        return Err(format!("malformed address '{authority}'"));
    }

    let (host, port_str) = if let Some(rest) = authority.strip_prefix('[') {
        let (ipv6, after) = rest
            .split_once("]:")
            .ok_or_else(|| format!("malformed bracketed IPv6 address '{authority}'"))?;
        (ipv6, after)
    } else {
        let (h, p) = authority
            .rsplit_once(':')
            .ok_or_else(|| format!("missing port in address '{authority}'"))?;
        if h.contains(':') {
            return Err(format!(
                "unbracketed IPv6 or extra colon in address '{authority}'"
            ));
        }
        (h, p)
    };

    if host.is_empty() {
        return Err(format!("empty host in address '{authority}'"));
    }
    if host
        .chars()
        .any(|c| !(c.is_ascii_alphanumeric() || matches!(c, '.' | '-' | ':')))
    {
        return Err(format!("invalid character in host '{host}'"));
    }
    let port: u16 = port_str
        .parse()
        .map_err(|_| format!("invalid port '{port_str}' in address '{authority}'"))?;
    if port == 0 {
        return Err(format!("port 0 is invalid for peer address '{authority}'"));
    }
    Ok((host.to_string(), port))
}

/// Returns `true` if `ip` is a forbidden SSRF target.
/// Always blocks cloud metadata / link-local (`169.254.0.0/16`, `100.100.100.200`, `fe80::/10`,
/// `fd00:ec2::254`), site-local (`fec0::/10`), IPv6 transition/tunneling prefixes (NAT64
/// `64:ff9b::/96` & `64:ff9b:1::/48`, IPv4-compatible `::/96`, 6to4 `2002::/16`, Teredo
/// `2001::/32`), reserved IPv4 ranges (`0.0.0.0/8`, `192.0.0.0/24`, `198.18.0.0/15`,
/// `240.0.0.0/4`), multicast, broadcast, and unspecified (`0.0.0.0`/`::`) (`M-12`).
/// When `block_private_and_loopback == true` (hardened mainnet mode), ALSO blocks RFC1918
/// (`10/8`, `172.16/12`, `192.168/16`), CGNAT (`100.64/10`), IPv6 ULA (`fc00::/7`), and
/// loopback (`127/8`, `::1`) (`H-22`).
pub fn is_ssrf_blocked_ip_with_policy(ip: IpAddr, block_private_and_loopback: bool) -> bool {
    match ip {
        IpAddr::V4(v4) => is_ssrf_blocked_v4_with_policy(v4, block_private_and_loopback),
        IpAddr::V6(v6) => {
            if v6.is_multicast() || v6.is_unspecified() {
                return true;
            }
            let seg = v6.segments();
            // Reject IPv6 link-local (fe80::/10) and deprecated site-local (fec0::/10) (M-12).
            if (seg[0] & 0xffc0) == 0xfe80 || (seg[0] & 0xffc0) == 0xfec0 {
                return true;
            }
            // M-12: Unconditionally block AWS IPv6 IMDS (`fd00:ec2::254`) even in non-hardened mode.
            if seg == [0xfd00, 0x0ec2, 0, 0, 0, 0, 0, 0x0254] {
                return true;
            }
            // Reject IPv4-mapped IPv6 addresses (`::ffff:0:0/96`) targeting blocked IPv4 ranges.
            if let Some(mapped) = v6.to_ipv4_mapped() {
                return is_ssrf_blocked_v4_with_policy(mapped, block_private_and_loopback);
            }
            // M-12: Block deprecated IPv4-compatible IPv6 (`::/96`, excluding `::1` loopback which
            // is governed by `block_private_and_loopback` below).
            if !v6.is_loopback() && seg[0..6] == [0, 0, 0, 0, 0, 0] {
                return true;
            }
            // M-12: Block IPv6 translation/tunneling prefixes that can embed arbitrary IPv4 targets:
            // NAT64 well-known (`64:ff9b::/96`), NAT64 local-use (`64:ff9b:1::/48`),
            // 6to4 (`2002::/16`), and Teredo (`2001:0000::/32`).
            let is_nat64_well_known =
                seg[0] == 0x0064 && seg[1] == 0xff9b && seg[2..6] == [0, 0, 0, 0];
            let is_nat64_local = seg[0] == 0x0064 && seg[1] == 0xff9b && seg[2] == 0x0001;
            let is_6to4 = seg[0] == 0x2002;
            let is_teredo = seg[0] == 0x2001 && seg[1] == 0x0000;
            if is_nat64_well_known || is_nat64_local || is_6to4 || is_teredo {
                return true;
            }
            if block_private_and_loopback {
                if v6.is_loopback() {
                    return true;
                }
                // Reject IPv6 Unique Local Addresses (fc00::/7)
                if (seg[0] & 0xfe00) == 0xfc00 {
                    return true;
                }
            }
            false
        }
    }
}

/// Returns `true` if `ip` is a forbidden SSRF target (cloud metadata / link-local `169.254.0.0/16`,
/// Alibaba IMDS `100.100.100.200`, AWS IPv6 IMDS `fd00:ec2::254`, IPv6 link-local `fe80::/10`,
/// transition/tunneling prefixes, reserved IPv4 blocks, multicast, broadcast, or unspecified).
/// Loopback (`127.0.0.1` / `::1`) remains permitted for local multi-node deployments and tests.
pub fn is_ssrf_blocked_ip(ip: IpAddr) -> bool {
    is_ssrf_blocked_ip_with_policy(ip, false)
}

fn is_ssrf_blocked_v4_with_policy(v4: Ipv4Addr, block_private_and_loopback: bool) -> bool {
    let o = v4.octets();
    let is_cgnat = o[0] == 100 && (o[1] & 0xC0) == 64;
    // M-12: Unconditionally block Alibaba IMDS (`100.100.100.200`) and non-routable reserved
    // IPv4 ranges (`192.0.0.0/24` IETF, `198.18.0.0/15` benchmarking, `240.0.0.0/4` Class E).
    let is_alibaba_imds = o == [100, 100, 100, 200];
    let is_ietf_reserved = o[0] == 192 && o[1] == 0 && o[2] == 0;
    let is_benchmark = o[0] == 198 && (o[1] == 18 || o[1] == 19);
    let is_class_e = o[0] >= 240;
    // L-01: Block the entire 0.0.0.0/8 ("this host on this network") range, not only 0.0.0.0.
    let base_blocked = o[0] == 0
        || v4.is_link_local()
        || v4.is_multicast()
        || v4.is_unspecified()
        || v4.is_broadcast()
        || o == [169, 254, 169, 254]
        || is_alibaba_imds
        || is_ietf_reserved
        || is_benchmark
        || is_class_e;
    if base_blocked {
        return true;
    }
    if block_private_and_loopback {
        return v4.is_private() || v4.is_loopback() || is_cgnat;
    }
    false
}

fn reject_ssrf_literal_host_with_policy(
    host: &str,
    block_private_and_loopback: bool,
) -> Result<(), String> {
    if block_private_and_loopback && host.eq_ignore_ascii_case("localhost") {
        return Err(format!(
            "SSRF protection: address '{host}' targets loopback in hardened mode"
        ));
    }
    if let Ok(ip) = host.parse::<IpAddr>() {
        if is_ssrf_blocked_ip_with_policy(ip, block_private_and_loopback) {
            return Err(format!(
                "SSRF protection: address '{host}' targets blocked metadata/link-local/private/loopback IP"
            ));
        }
    }
    Ok(())
}

fn reject_ssrf_literal_host(host: &str) -> Result<(), String> {
    reject_ssrf_literal_host_with_policy(host, false)
}

/// Resolve a Bitcoin Core-style DNS seed or `host:port` peer address into one or more
/// deduplicated [`SocketAddr`] targets using `std::net::ToSocketAddrs`, filtering out SSRF-blocked
/// metadata/link-local/multicast IPs and (when `block_private_and_loopback` is true) private
/// RFC1918 / CGNAT / ULA / loopback IPs (H-31).
pub fn resolve_seed_addrs_with_policy(
    seed: &str,
    block_private_and_loopback: bool,
) -> Result<Vec<SocketAddr>, String> {
    let normalized = normalize_addr(seed)?;
    let (host, port) = parse_host_port(&normalized)?;
    reject_ssrf_literal_host_with_policy(&host, block_private_and_loopback)?;
    let iter = (host.as_str(), port)
        .to_socket_addrs()
        .map_err(|e| format!("DNS/socket resolution failed for '{normalized}': {e}"))?;

    let mut addrs = Vec::new();
    let mut saw_blocked = false;
    for sa in iter {
        if is_ssrf_blocked_ip_with_policy(sa.ip(), block_private_and_loopback) {
            saw_blocked = true;
            continue;
        }
        if !addrs.contains(&sa) {
            addrs.push(sa);
        }
    }
    if addrs.is_empty() {
        if saw_blocked {
            return Err(format!(
                "SSRF protection: seed '{normalized}' resolved only to blocked metadata/link-local/private/loopback/multicast IPs"
            ));
        }
        return Err(format!("seed '{normalized}' resolved to zero addresses"));
    }
    Ok(addrs)
}

/// Resolve a Bitcoin Core-style DNS seed (e.g., `seed.vernam.network:8080`, `localhost:8080`)
/// or plain `ip:port` seed into one or more deduplicated [`SocketAddr`] targets using
/// `std::net::ToSocketAddrs`, filtering out SSRF-blocked metadata/link-local/multicast IPs.
pub fn resolve_seed_addrs(seed: &str) -> Result<Vec<SocketAddr>, String> {
    resolve_seed_addrs_with_policy(seed, false)
}

// ============================================================================
// 3. Thread-Safe P2P Node Ledger & Peer Table State
// ============================================================================

/// Result of attempting to apply an incoming gossiped or synced block.
#[derive(Debug, Clone, PartialEq, Eq)]
enum ApplyBlockOutcome {
    /// Block was validated and appended at `height`; caller should forward once if gossiped.
    Accepted,
    /// Block tag was already seen or already applied at this height; do NOT re-forward.
    Duplicate,
    /// Block height is ahead of `local_height + 1`; node should trigger catch-up sync.
    NeedSync { local_height: u64, incoming_height: u64 },
}

/// Complete thread-safe state of a decentralized Vernam P2P validator node.
pub struct P2pNodeState {
    pub config: P2pNodeConfig,
    /// Actual bound socket address.
    pub local_addr: SocketAddr,
    /// Private Carter-Wegman block-sealing key (never hardcoded; from config, env, or OS-random).
    seal_key: BlockSealKey,
    /// Pairwise per-peer Carter-Wegman block authentication keys keyed by normalized `host:port`.
    pub pairwise_peer_keys: BTreeMap<String, BlockSealKey>,
    /// One-time Carter-Wegman sender authentication keys: `(account_id, page_id) -> (r, s)`.
    /// Every key is verified in constant time (`ct_eq_16`) and burned immediately upon use.
    pub sender_auth_keys: BTreeMap<(u32, u64), (u128, u128)>,
    /// Known peers keyed by normalized `host:port` address.
    pub peers: BTreeMap<String, PeerInfo>,
    /// Permanently stored canonical resolved `IpAddr` per active peer so `peer_ip_cache` TTL
    /// expiration or 4,096-entry eviction NEVER reverts subnet/ban enforcement to hostnames (H-29).
    peer_resolved_ips: BTreeMap<String, IpAddr>,
    /// Cryptographically authenticated validator IDs verified via `HandshakeChallenge`/`HandshakeResponse`
    /// during outbound dial-back (M-25: required before `/p2p/fraud` may ban a peer address).
    /// Cryptographically verified peer validator IDs (`norm_addr -> validator_id`), populated ONLY
    /// via verified `/p2p/handshake` proofs (`ValidatorTransportCert`, `vote_sig`, or explicit
    /// pairwise validator binding) so unauthenticated `/p2p/announce` can never forge `validator_id`.
    verified_peer_validators: BTreeMap<String, u64>,
    /// Explicit operator-registered pairwise-key to validator-ID bindings (`norm_addr -> validator_id`)
    /// so authenticated pairwise handshakes can populate `verified_peer_validators` without burning
    /// any consensus WOTS+ leaves (`H-20`).
    pairwise_peer_validators: BTreeMap<String, u64>,
    /// Optional local validator key (used ONCE during setup to certify `transport_identity`;
    /// NEVER invoked on HTTP `/p2p/handshake` to eliminate remote WOTS+ signing oracle & leaf
    /// exhaustion, `CRIT-05`, `H-20`).
    #[allow(dead_code)]
    local_validator_key: Option<HashOtsValidatorKey>,
    /// Dedicated non-consensus transport WOTS+ identity & optional validator-signed transport cert
    /// behind its own `Mutex` so `/p2p/handshake` proves live key/validator possession without
    /// consuming consensus leaves or holding the global `P2pNodeState` mutex (`H-20`, `H-21`).
    transport_identity: Option<Arc<Mutex<ValidatorTransportIdentity>>>,
    /// Dedicated ephemeral/transport 32-byte SHA3-256 keyed handshake MAC secret (`CRIT-05`),
    /// volatile-zeroized on `Drop`. Zero consensus WOTS+ leaves are ever burned by `/p2p/handshake`.
    handshake_mac_key: [u8; 32],
    /// Finalized P2P blocks (`blocks[h - 1]` has `height == h`).
    pub blocks: Vec<P2pBlock>,
    /// Current committed chain height (`0` at genesis).
    pub height: u64,
    /// Current tip Carter-Wegman 16-byte tag (`[0u8; 16]` at genesis).
    pub tip_tag: [u8; 16],
    /// Account balances (treasury `u32::MAX` starts with `TREASURY_INITIAL_BALANCE`).
    pub balances: BTreeMap<u32, u64>,
    /// Total faucet units distributed from treasury (strictly capped by `TREASURY_INITIAL_BALANCE <= MAX_SUPPLY`).
    pub total_faucet_minted: u64,
    /// Replay protection table: every consumed `(sender, page_id)` OTP page.
    pub used_pages: BTreeSet<(u32, u64)>,
    /// Block tag deduplication set preventing gossip storms.
    pub seen_block_tags: HashSet<String>,
    /// HIGH-3: Full 256-bit `BlockHeader::full_header_hash()` deduplication set (covers view,
    /// proposer_id, and timestamp_secs) so same-view equivocations are NEVER dropped as duplicate!
    seen_qc_full_hashes: HashSet<[u8; 32]>,
    /// HIGH-2: Normalized peer addresses learned solely from unsolicited `POST /p2p/announce`
    /// traffic (routed strictly into `AntiEclipsePeerTable::inbound`, NEVER stealing `outbound` slots).
    unsolicited_inbound_peers: BTreeSet<String>,
    /// Proof-of-Pad validator participation score (incremented on finalized/synced blocks & QKD).
    pub pop_score: u64,
    /// Total settled transactions across all finalized blocks.
    pub tx_count: u64,
    /// Most recently observed BB84 + Decoy-State QKD QBER (`0.0` when disabled in hardened mode).
    pub last_qber: f64,
    /// Optional software-simulated BB84 QKD channel (`None` in hardened mode unless hardware QKD
    /// is attached, MED-05; compiled out on `--features mainnet`, HIGH-15).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    pub qkd_channel: Option<Bb84Channel<OsEntropySource>>,
    /// `true` when `last_qber` telemetry comes from the in-process devnet software BB84 simulator (MED-05).
    pub qkd_simulated: bool,
    /// `true` when `seal_key` came from an explicit `cluster_seal_key` or `VRNM_P2P_SEAL_KEY` (MED-04).
    seal_key_explicit: bool,
    /// Monotonic local sequence for treasury faucet page IDs.
    faucet_seq: u64,
    /// Whether the devnet `/faucet` endpoint is enabled (MUST be `false` on hardened mainnet nodes).
    pub allow_dev_faucet: bool,
    /// Hardened production mode flag (`true` under `bind_hardened`).
    pub hardened_mode: bool,
    /// Kademlia-style anti-eclipse peer table enforcing `/16` coarse & `/24` fine diversity and
    /// `NewTable` vs `TriedTable` isolation.
    pub mesh_peers: AntiEclipsePeerTable,
    /// Misbehavior ban scoring manager automatically evicting equivocating / bad-block peers.
    pub ban_manager: PeerBanManager,
    /// Client-side finality lock, max-reorg depth cap, and Emergency Safety Freeze guard.
    pub finality_guard: FinalityGuard,
    /// Validator public keys for cryptographic QC & fraud proof verification (C-29, C-13).
    pub validator_auth_registry: ValidatorAuthRegistry,
    /// `true` once explicit operator validator keys were installed via `set_validator_pubkeys`.
    pub validator_keys_explicit: bool,
    /// Number of distinct explicit validator keys installed via `set_validator_pubkeys` (`HIGH-05`).
    explicit_validator_count: usize,
    /// Cumulative 20% permanently burned fees from cryptographic `SignedTx`s (H-26).
    pub total_fees_burned: u64,
    /// Cumulative 80% validator fee rewards from cryptographic `SignedTx`s (H-26).
    pub total_fees_rewarded: u64,
    /// Optional explicit spendable payout addresses for validators (`validator_id -> VernamAddress`).
    /// When absent for a proposer, signed-transfer fee rewards credit the deterministic spendable
    /// address [`validator_fee_reward_address`]`(proposer_id)`.
    pub validator_reward_addresses: BTreeMap<u64, VernamAddress>,
    /// Distinct Bech32m accounts with enrolled Pure-IT USS shares (H-26 global cap).
    uss_enrolled_accounts: BTreeSet<[u8; 32]>,
    /// Total active unburned Pure-IT USS verifier slots across all accounts (H-26 global cap).
    uss_active_slots_count: usize,
    /// Deduplication set of already-processed fraud proof IDs (bounded at 4,096, C-29).
    seen_fraud_proof_ids: BTreeSet<Digest32>,
    /// Verified certified block headers + quorum certificates by height.
    pub qc_headers: BTreeMap<u64, (BlockHeader, QuorumCertificate)>,
    /// H-04: Persisted `(epoch, total_minted)` supply anchors by checkpoint height so restarts
    /// preserve exact 1-of-N supply/epoch ceilings across `FinalityGuard::check_and_lock_header`.
    checkpoint_supply_anchors: BTreeMap<u64, (u64, u64)>,
    /// Optional on-disk persistence directory (`peers.json`, `blocks.json`, `address_state.bin`,
    /// and `nest_durable_kernel/MANIFEST.current`).
    data_dir: Option<PathBuf>,
    /// Authoritative Ring 2 sealed [`vernam_persist::DurableKernel`] backing guard (`CRIT-01`).
    durable_kernel: Option<crate::storage::LiveDurableKernelGuard>,
    /// Optional explicit Ring 0 `PqSignerKey` committee public keys for strict `HardenedCommittee`
    /// DurableKernel mode (`C-2`).
    kernel_committee_pubkeys: Option<Vec<[u8; 32]>>,
    /// Normalized peer addresses that passed a cryptographic `/p2p/handshake` verification (`H-1`).
    verified_handshake_peers: HashSet<String>,
    /// H-08: Consecutive outbound failure counts per normalized peer address for unreachable pruning.
    peer_consecutive_failures: BTreeMap<String, u32>,
    /// Optional peer address blocklist for deterministic live-TCP partition/heal testing.
    partition_blocked_peers: BTreeSet<String>,
    /// Deduplicated verified fraud / equivocation proof compact metadata entries.
    pub fraud_proof_log: Vec<String>,
    /// Split-verifier P=NP-proof IT USS shares received via `POST /uss/share`, keyed by `tx_id`.
    pub uss_shares: BTreeMap<String, Vec<String>>,
    /// Real cryptographic spent-OTS leaf bitmap registry (`VernamAddress -> SpentLeafBitmap`).
    pub spent_leaf_registry: SpentLeafRegistry,
    /// Real per-verifier Pure-IT `UssVerifierKeyStore` (independent coordinate `node_id % 1024 + 1`).
    pub uss_verifier_store: UssVerifierKeyStore,
    /// Deterministic offline-address balances (`vrnm1...` / `tvrnm1...` -> vern).
    pub address_balances: BTreeMap<VernamAddress, u64>,
    /// Active network `chain_id` enforced on cryptographic `SignedTx` verification.
    pub chain_id: u64,
    /// Spent cryptographic auth nullifiers (strictly for Path A Bech32m `SignedTx` anti-replay).
    pub spent_nullifiers: BTreeSet<Digest32>,
    /// Disjoint replay-protection namespace for legacy Path B `POST /tx/signed` transfers (`H-4`).
    spent_legacy_path_b_nullifiers: BTreeSet<Digest32>,
    /// Public OTS Merkle roots registered per account ID (`account_id -> 32-byte root`).
    pub ots_auth_roots: BTreeMap<u32, [u8; 32]>,
    /// Accounts whose CW-MAC key ownership has been claimed (blocks unauthenticated takeover, H-33).
    registered_accounts: BTreeSet<u32>,
    /// H-06: Verified peer addresses reloaded from `peers.json` on restart (kept strictly separate
    /// from operator `config.seeds` so discovered peers are NEVER elevated to unevictable anchors!).
    reloaded_peers: BTreeSet<String>,
    /// H-07: Dedicated strict per-IP and global handshake rate limiter preventing unauthenticated
    /// `POST /p2p/handshake` floods from exhausting `ValidatorTransportIdentity`'s WOTS+ budget.
    handshake_rate_limiter: HandshakeRateLimiter,
    /// Monotonic node startup instant for Prometheus `vernam_uptime_seconds` (`Part B`).
    started_at: Instant,
    /// Recent human-readable P2P & consensus events.
    pub recent_events: Vec<String>,
}

impl Drop for P2pNodeState {
    fn drop(&mut self) {
        zeroize_slice(&mut self.handshake_mac_key);
        for (r, s) in self.sender_auth_keys.values_mut() {
            zeroize_u128(r);
            zeroize_u128(s);
        }
        self.sender_auth_keys.clear();
    }
}

/// Derive the deterministic canonical spendable validator fee-reward address for `proposer_id`.
pub fn validator_fee_reward_address(proposer_id: u64) -> VernamAddress {
    let mut h = crate::keccak::Sha3_256::new();
    h.update(b"VRNM_VALIDATOR_FEE_REWARD_ADDR_V1");
    h.update(&proposer_id.to_le_bytes());
    VernamAddress::from_bytes(h.finalize())
}

/// Deterministically commit to all canonical post-state balances and cumulative fee counters so
/// certified BFT `BlockHeader::state_root` values can be reconciled against local execution.
pub fn compute_p2p_state_root(
    legacy_balances: &BTreeMap<u32, u64>,
    address_balances: &BTreeMap<VernamAddress, u64>,
    total_fees_burned: u64,
    total_fees_rewarded: u64,
) -> Digest32 {
    let mut h = crate::keccak::Sha3_256::new();
    h.update(b"VRNM_P2P_STATE_ROOT_V1");
    let legacy_nonzero: Vec<(u32, u64)> = legacy_balances
        .iter()
        .filter(|&(&id, &bal)| id != TREASURY_ACCOUNT_ID && bal > 0)
        .map(|(&id, &bal)| (id, bal))
        .collect();
    h.update(&(legacy_nonzero.len() as u64).to_le_bytes());
    for (id, bal) in legacy_nonzero {
        h.update(&id.to_le_bytes());
        h.update(&bal.to_le_bytes());
    }
    let addr_nonzero: Vec<([u8; 32], u64)> = address_balances
        .iter()
        .filter(|&(_, &bal)| bal > 0)
        .map(|(addr, &bal)| (*addr.as_bytes(), bal))
        .collect();
    h.update(&(addr_nonzero.len() as u64).to_le_bytes());
    for (addr_bytes, bal) in addr_nonzero {
        h.update(&addr_bytes);
        h.update(&bal.to_le_bytes());
    }
    h.update(&total_fees_burned.to_le_bytes());
    h.update(&total_fees_rewarded.to_le_bytes());
    h.finalize()
}

/// Deterministically commit to the canonical sorted set of spent cryptographic tx nullifiers.
pub fn compute_p2p_nullifier_root(spent_nullifiers: &BTreeSet<Digest32>) -> Digest32 {
    let mut h = crate::keccak::Sha3_256::new();
    h.update(b"VRNM_P2P_NULLIFIER_ROOT_V1");
    h.update(&(spent_nullifiers.len() as u64).to_le_bytes());
    for n in spent_nullifiers {
        h.update(n);
    }
    h.finalize()
}

/// Deterministically compute total circulating supply across non-treasury legacy balances and
/// Bech32m address balances (including credited validator fee-reward balances).
pub fn compute_p2p_circulating_supply(
    legacy_balances: &BTreeMap<u32, u64>,
    address_balances: &BTreeMap<VernamAddress, u64>,
) -> u64 {
    let legacy = legacy_balances
        .iter()
        .filter(|&(&id, _)| id != TREASURY_ACCOUNT_ID)
        .fold(0u64, |acc, (_, &v)| acc.saturating_add(v));
    let addr = address_balances
        .values()
        .fold(0u64, |acc, &v| acc.saturating_add(v));
    legacy.saturating_add(addr)
}

/// Dedicated non-consensus transport certificate signed ONCE at node boot by a validator's
/// `HashOtsValidatorKey`, certifying an ephemeral non-consensus `OtsMerkleTree` for permissionless
/// hardened `/p2p/handshake` authentication without consuming consensus WOTS+ leaves per HTTP
/// request (`H-20`, `CRIT-05`).
#[derive(Debug, Clone)]
struct ValidatorTransportCert {
    validator_id: u64,
    responder_id: [u8; 32],
    advertise_addr: String,
    transport_pubkey: OtsPublicKey,
    validator_sig: Vec<u8>,
    /// HIGH-1: Optional 2nd-level sub-tree delegation signed by `transport_pubkey` (root transport
    /// tree), enabling 32,768+ certified handshakes from ONE consensus signature with zero
    /// additional consensus WOTS+ leaves ever consumed!
    sub_delegation: Option<(OtsPublicKey, OtsSignature)>,
}

impl ValidatorTransportCert {
    fn canonical_sign_bytes(
        validator_id: u64,
        responder_id: &[u8; 32],
        advertise_addr: &str,
        transport_pubkey: &OtsPublicKey,
    ) -> Vec<u8> {
        let adv = advertise_addr.as_bytes();
        let mut out = Vec::with_capacity(32 + 8 + 32 + 4 + adv.len() + 66);
        out.extend_from_slice(b"VRNM_P2P_TRANSPORT_CERT_V1");
        out.extend_from_slice(&validator_id.to_le_bytes());
        out.extend_from_slice(responder_id);
        out.extend_from_slice(&(adv.len() as u32).to_le_bytes());
        out.extend_from_slice(adv);
        out.extend_from_slice(&transport_pubkey.to_bytes());
        out
    }

    fn sub_delegation_sign_bytes(
        validator_id: u64,
        responder_id: &[u8; 32],
        advertise_addr: &str,
        sub_pubkey: &OtsPublicKey,
    ) -> Vec<u8> {
        let adv = advertise_addr.as_bytes();
        let mut out = Vec::with_capacity(32 + 8 + 32 + 4 + adv.len() + 66);
        out.extend_from_slice(b"VRNM_P2P_SUB_TRANSPORT_CERT_V2");
        out.extend_from_slice(&validator_id.to_le_bytes());
        out.extend_from_slice(responder_id);
        out.extend_from_slice(&(adv.len() as u32).to_le_bytes());
        out.extend_from_slice(adv);
        out.extend_from_slice(&sub_pubkey.to_bytes());
        out
    }

    fn effective_transport_pubkey(&self) -> &OtsPublicKey {
        match &self.sub_delegation {
            Some((sub_pk, _)) => sub_pk,
            None => &self.transport_pubkey,
        }
    }

    fn to_bytes(&self) -> Vec<u8> {
        let adv = self.advertise_addr.as_bytes();
        let sub_raw = self
            .sub_delegation
            .as_ref()
            .map(|(pk, sig)| (pk.to_bytes(), sig.to_bytes()));
        let sub_extra = sub_raw
            .as_ref()
            .map(|(_, sb)| 66 + 4 + sb.len())
            .unwrap_or(0);
        let mut out = Vec::with_capacity(
            4 + 8 + 32 + 4 + adv.len() + 66 + 4 + self.validator_sig.len() + sub_extra,
        );
        if sub_raw.is_some() {
            out.extend_from_slice(b"VTC2");
        } else {
            out.extend_from_slice(b"VTC1");
        }
        out.extend_from_slice(&self.validator_id.to_le_bytes());
        out.extend_from_slice(&self.responder_id);
        out.extend_from_slice(&(adv.len() as u32).to_le_bytes());
        out.extend_from_slice(adv);
        out.extend_from_slice(&self.transport_pubkey.to_bytes());
        out.extend_from_slice(&(self.validator_sig.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.validator_sig);
        if let Some((sub_pk_bytes, sub_sig_bytes)) = sub_raw {
            out.extend_from_slice(&sub_pk_bytes);
            out.extend_from_slice(&(sub_sig_bytes.len() as u32).to_le_bytes());
            out.extend_from_slice(&sub_sig_bytes);
        }
        out
    }

    fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 4 + 8 + 32 + 4 + 66 + 4
            || (&bytes[0..4] != b"VTC1" && &bytes[0..4] != b"VTC2")
        {
            return None;
        }
        let is_v2 = &bytes[0..4] == b"VTC2";
        let mut off = 4usize;
        let validator_id = u64::from_le_bytes(bytes[off..off + 8].try_into().ok()?);
        off += 8;
        let mut responder_id = [0u8; 32];
        responder_id.copy_from_slice(&bytes[off..off + 32]);
        off += 32;
        let adv_len = u32::from_le_bytes(bytes[off..off + 4].try_into().ok()?) as usize;
        off += 4;
        if adv_len > 256 || off + adv_len + 66 + 4 > bytes.len() {
            return None;
        }
        let advertise_addr = std::str::from_utf8(&bytes[off..off + adv_len])
            .ok()?
            .to_string();
        off += adv_len;
        let transport_pubkey = OtsPublicKey::from_bytes(&bytes[off..off + 66]).ok()?;
        off += 66;
        let sig_len = u32::from_le_bytes(bytes[off..off + 4].try_into().ok()?) as usize;
        off += 4;
        if sig_len == 0 || sig_len > 4096 || off + sig_len > bytes.len() {
            return None;
        }
        let validator_sig = bytes[off..off + sig_len].to_vec();
        off += sig_len;
        let sub_delegation = if is_v2 {
            if off + 66 + 4 > bytes.len() {
                return None;
            }
            let sub_pk = OtsPublicKey::from_bytes(&bytes[off..off + 66]).ok()?;
            off += 66;
            let sub_sig_len = u32::from_le_bytes(bytes[off..off + 4].try_into().ok()?) as usize;
            off += 4;
            if sub_sig_len == 0 || sub_sig_len > 8192 || off + sub_sig_len != bytes.len() {
                return None;
            }
            let sub_sig = OtsSignature::from_bytes(&bytes[off..off + sub_sig_len]).ok()?;
            Some((sub_pk, sub_sig))
        } else {
            if off != bytes.len() {
                return None;
            }
            None
        };
        Some(Self {
            validator_id,
            responder_id,
            advertise_addr,
            transport_pubkey,
            validator_sig,
            sub_delegation,
        })
    }

    fn verify(&self, reg: &ValidatorAuthRegistry) -> bool {
        let sign_msg = Self::canonical_sign_bytes(
            self.validator_id,
            &self.responder_id,
            &self.advertise_addr,
            &self.transport_pubkey,
        );
        let sig = ValidatorVoteSig {
            validator_id: self.validator_id,
            ots_sig_bytes: self.validator_sig.clone(),
            uss_tag: None,
        };
        if !reg.verify_validator_vote_non_repudiable(self.validator_id, &sign_msg, &sig) {
            return false;
        }
        if let Some((ref sub_pk, ref sub_sig)) = self.sub_delegation {
            let sub_msg = Self::sub_delegation_sign_bytes(
                self.validator_id,
                &self.responder_id,
                &self.advertise_addr,
                sub_pk,
            );
            if verify_ots_signature(
                &self.transport_pubkey,
                TxDomain::P2pTx,
                0,
                &sub_msg,
                sub_sig,
            )
            .is_err()
            {
                return false;
            }
        }
        true
    }
}

/// H-07: Strict per-IP (IPv6 `/64`-bucketed) and global sliding-window rate limiter dedicated
/// exclusively to `POST /p2p/handshake` so unauthenticated floods cannot exhaust
/// `ValidatorTransportIdentity`'s WOTS+ leaf budget or trigger continuous sub-tree rebuilds.
const HANDSHAKE_RATE_WINDOW_SECS: u64 = 60;
const HANDSHAKE_MAX_PER_IP_PER_WINDOW: u32 = 10;
const HANDSHAKE_MAX_GLOBAL_PER_WINDOW: u32 = 64;
const HANDSHAKE_LIMITER_MAX_TRACKED_IPS: usize = 4_096;

#[derive(Debug, Default)]
struct HandshakeRateLimiter {
    global_window_start: u64,
    global_count: u32,
    per_ip: BTreeMap<IpAddr, (u64, u32)>,
}

impl HandshakeRateLimiter {
    fn bucket_ip(ip: IpAddr) -> IpAddr {
        match canonicalize_ip(ip) {
            IpAddr::V4(v4) => IpAddr::V4(v4),
            IpAddr::V6(v6) => {
                let segs = v6.segments();
                IpAddr::V6(std::net::Ipv6Addr::new(
                    segs[0], segs[1], segs[2], segs[3], 0, 0, 0, 0,
                ))
            }
        }
    }

    fn allow(&mut self, ip: Option<IpAddr>, now: u64) -> bool {
        if now.saturating_sub(self.global_window_start) >= HANDSHAKE_RATE_WINDOW_SECS {
            self.global_window_start = now;
            self.global_count = 0;
        }
        if self.global_count >= HANDSHAKE_MAX_GLOBAL_PER_WINDOW {
            return false;
        }
        if let Some(raw_ip) = ip {
            let key = Self::bucket_ip(raw_ip);
            if !self.per_ip.contains_key(&key) && self.per_ip.len() >= HANDSHAKE_LIMITER_MAX_TRACKED_IPS {
                self.per_ip
                    .retain(|_, (ws, _)| now.saturating_sub(*ws) < HANDSHAKE_RATE_WINDOW_SECS);
                if self.per_ip.len() >= HANDSHAKE_LIMITER_MAX_TRACKED_IPS
                    && let Some(oldest_ip) = self
                        .per_ip
                        .iter()
                        .min_by_key(|(_, (ws, _))| *ws)
                        .map(|(k, _)| *k)
                {
                    self.per_ip.remove(&oldest_ip);
                }
            }
            let entry = self.per_ip.entry(key).or_insert((now, 0));
            if now.saturating_sub(entry.0) >= HANDSHAKE_RATE_WINDOW_SECS {
                *entry = (now, 0);
            }
            if entry.1 >= HANDSHAKE_MAX_PER_IP_PER_WINDOW {
                return false;
            }
            entry.1 = entry.1.saturating_add(1);
        }
        self.global_count = self.global_count.saturating_add(1);
        true
    }
}

/// Dedicated non-consensus hierarchical WOTS+ identity used exclusively for `/p2p/handshake`
/// challenge signing (isolated from `P2pNodeState` lock and never consuming consensus leaves
/// beyond a single startup root certification, `CRIT-05`, `H-20`, `HIGH-1`, `H-07`).
struct ValidatorTransportIdentity {
    seed: OtsSecretSeed,
    tree: OtsMerkleTree,
    next_leaf: u32,
    root_seed: Option<OtsSecretSeed>,
    root_tree: Option<OtsMerkleTree>,
    root_next_leaf: u32,
    cert: Option<ValidatorTransportCert>,
    /// H-07: Bounded FIFO cache of recently signed challenge digests so repeated/replayed
    /// challenges return the existing signature without burning additional WOTS+ leaves!
    recent_challenges: VecDeque<([u8; 32], OtsPublicKey, OtsSignature, Option<Vec<u8>>)>,
}

impl ValidatorTransportIdentity {
    const CHALLENGE_CACHE_CAP: usize = 64;

    fn new_ephemeral(height: u8) -> Result<Self, String> {
        let mut raw_seed = [0u8; 32];
        fill_os_random(&mut raw_seed);
        let seed = OtsSecretSeed::from_master_seed(&raw_seed);
        zeroize_slice(&mut raw_seed);
        let tree = OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), height)
            .map_err(|e| format!("failed to build non-consensus transport OTS tree: {e}"))?;
        Ok(Self {
            seed,
            tree,
            next_leaf: 0,
            root_seed: None,
            root_tree: None,
            root_next_leaf: 0,
            cert: None,
            recent_challenges: VecDeque::with_capacity(Self::CHALLENGE_CACHE_CAP),
        })
    }

    fn challenge_cache_key(chain_id: u64, msg: &[u8]) -> [u8; 32] {
        let mut h = crate::keccak::Sha3_256::new();
        h.update(b"VRNM_P2P_HS_CACHE_V1");
        h.update(&chain_id.to_le_bytes());
        h.update(msg);
        h.finalize()
    }

    /// H-07: Pre-build a replacement transport sub-tree OUTSIDE the `transport_identity` mutex
    /// whenever the active sub-tree is exhausted, avoiding synchronous keygen stalls under lock!
    fn sign_handshake_challenge_off_lock(
        arc: &Arc<Mutex<Self>>,
        chain_id: u64,
        msg: &[u8],
    ) -> (OtsPublicKey, Option<OtsSignature>, Option<Vec<u8>>) {
        let cache_key = Self::challenge_cache_key(chain_id, msg);
        let needed_height = {
            let tg = lock_or_recover(arc.as_ref());
            if let Some((_, tpk, sig, cert)) = tg
                .recent_challenges
                .iter()
                .find(|(k, _, _, _)| crate::safety_finality::ct_eq_32(k, &cache_key))
            {
                return (tpk.clone(), Some(sig.clone()), cert.clone());
            }
            let max_leaves = tg.tree.public_key().max_signatures();
            if tg.next_leaf >= max_leaves {
                if tg.cert.is_none() {
                    Some(5u8)
                } else if tg
                    .root_tree
                    .as_ref()
                    .is_some_and(|rt| tg.root_next_leaf < rt.public_key().max_signatures())
                {
                    Some(7u8)
                } else {
                    None
                }
            } else {
                None
            }
        };
        let prebuilt = needed_height.and_then(|h| Self::new_ephemeral(h).ok());
        let mut tg = lock_or_recover(arc.as_ref());
        tg.sign_handshake_challenge_with_prebuilt(chain_id, msg, prebuilt)
    }

    fn new_certified(
        key: &mut HashOtsValidatorKey,
        responder_id: [u8; 32],
        advertise_addr: &str,
    ) -> Result<(Self, u32), String> {
        // HIGH-1: 2-level hierarchical transport WOTS+ identity:
        // - Root tree (height 8 = 256 sub-tree delegations), certified ONCE by consensus `key`.
        // - Active sub-tree (height 7 = 128 handshake leaves), auto-rotated on exhaustion
        //   for 256 * 128 = 32,768 certified handshakes with ZERO extra consensus leaves burned!
        let root_ident = Self::new_ephemeral(8)?;
        let mut ident = Self::new_ephemeral(7)?;
        if key.remaining_signatures() == 0 {
            return Err("HashOtsValidatorKey has no remaining WOTS+ leaves for transport certification".to_string());
        }
        let root_pk = root_ident.tree.public_key();
        let sign_msg = ValidatorTransportCert::canonical_sign_bytes(
            key.validator_id,
            &responder_id,
            advertise_addr,
            &root_pk,
        );
        let vsig = key
            .try_sign_message(&sign_msg)
            .map_err(|e| format!("failed to sign validator transport cert: {e}"))?;
        let cert_leaf = HashOtsValidatorKey::parse_sig_leaf_index(&vsig.ots_sig_bytes)
            .ok_or_else(|| "malformed validator transport cert WOTS+ signature".to_string())?;
        let sub_pk = ident.tree.public_key();
        let sub_msg = ValidatorTransportCert::sub_delegation_sign_bytes(
            key.validator_id,
            &responder_id,
            advertise_addr,
            &sub_pk,
        );
        let sub_sig = root_ident
            .tree
            .sign_leaf_raw(&root_ident.seed, 0, TxDomain::P2pTx, 0, &sub_msg)
            .map_err(|e| format!("failed to delegate transport sub-tree: {e}"))?;
        ident.root_seed = Some(root_ident.seed);
        ident.root_tree = Some(root_ident.tree);
        ident.root_next_leaf = 1;
        ident.cert = Some(ValidatorTransportCert {
            validator_id: key.validator_id,
            responder_id,
            advertise_addr: advertise_addr.to_string(),
            transport_pubkey: root_pk,
            validator_sig: vsig.ots_sig_bytes,
            sub_delegation: Some((sub_pk, sub_sig)),
        });
        Ok((ident, cert_leaf))
    }

    fn cert_leaf_index(&self) -> Option<u32> {
        self.cert
            .as_ref()
            .and_then(|c| HashOtsValidatorKey::parse_sig_leaf_index(&c.validator_sig))
    }

    /// Sign a `/p2p/handshake` challenge using the next non-consensus transport leaf.
    /// Automatically rotates the active sub-tree on exhaustion (for both uncertified nodes AND
    /// certified validators via their root transport delegation tree, `HIGH-1`) without ever
    /// touching consensus WOTS+ leaves (`CRIT-05`).
    #[cfg(test)]
    fn sign_handshake_challenge(
        &mut self,
        chain_id: u64,
        msg: &[u8],
    ) -> (OtsPublicKey, Option<OtsSignature>, Option<Vec<u8>>) {
        self.sign_handshake_challenge_with_prebuilt(chain_id, msg, None)
    }

    fn sign_handshake_challenge_with_prebuilt(
        &mut self,
        chain_id: u64,
        msg: &[u8],
        prebuilt: Option<Self>,
    ) -> (OtsPublicKey, Option<OtsSignature>, Option<Vec<u8>>) {
        let cache_key = Self::challenge_cache_key(chain_id, msg);
        if let Some((_, tpk, sig, cert)) = self
            .recent_challenges
            .iter()
            .find(|(k, _, _, _)| crate::safety_finality::ct_eq_32(k, &cache_key))
        {
            return (tpk.clone(), Some(sig.clone()), cert.clone());
        }
        let max_leaves = self.tree.public_key().max_signatures();
        if self.next_leaf >= max_leaves {
            if self.cert.is_none() {
                if let Some(fresh) = prebuilt.or_else(|| Self::new_ephemeral(5).ok()) {
                    self.seed = fresh.seed;
                    self.tree = fresh.tree;
                    self.next_leaf = 0;
                }
            } else if let (Some(rseed), Some(rtree), Some(cert)) = (
                self.root_seed.as_ref(),
                self.root_tree.as_ref(),
                self.cert.as_mut(),
            ) && self.root_next_leaf < rtree.public_key().max_signatures()
                && let Some(fresh_sub) = prebuilt.or_else(|| Self::new_ephemeral(7).ok())
            {
                let sub_pk = fresh_sub.tree.public_key();
                let sub_msg = ValidatorTransportCert::sub_delegation_sign_bytes(
                    cert.validator_id,
                    &cert.responder_id,
                    &cert.advertise_addr,
                    &sub_pk,
                );
                let rleaf = self.root_next_leaf;
                if let Ok(sub_sig) =
                    rtree.sign_leaf_raw(rseed, rleaf, TxDomain::P2pTx, 0, &sub_msg)
                {
                    self.root_next_leaf = self.root_next_leaf.saturating_add(1);
                    self.seed = fresh_sub.seed;
                    self.tree = fresh_sub.tree;
                    self.next_leaf = 0;
                    cert.sub_delegation = Some((sub_pk, sub_sig));
                }
            }
        }
        let tpk = self.tree.public_key();
        let cert_bytes = self.cert.as_ref().map(ValidatorTransportCert::to_bytes);
        if self.next_leaf >= tpk.max_signatures() {
            return (tpk, None, cert_bytes);
        }
        let leaf = self.next_leaf;
        self.next_leaf = self.next_leaf.saturating_add(1);
        let domain_msg = transport_handshake_sign_bytes(msg);
        let sig = self
            .tree
            .sign_leaf_raw(&self.seed, leaf, TxDomain::P2pTx, chain_id, &domain_msg)
            .ok();
        if let Some(ref s) = sig {
            if self.recent_challenges.len() >= Self::CHALLENGE_CACHE_CAP {
                self.recent_challenges.pop_front();
            }
            self.recent_challenges
                .push_back((cache_key, tpk.clone(), s.clone(), cert_bytes.clone()));
        }
        (tpk, sig, cert_bytes)
    }
}

fn transport_handshake_sign_bytes(canonical_challenge_msg: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(28 + canonical_challenge_msg.len());
    out.extend_from_slice(b"VRNM_P2P_TRANSPORT_HS_V1");
    out.extend_from_slice(canonical_challenge_msg);
    out
}

/// Snapshot only the public `HashOtsPublicKey` map from `ValidatorAuthRegistry` so expensive
/// untrusted WOTS+ signature verification runs completely outside the global `P2pNodeState` mutex
/// (`H-21`).
fn snapshot_public_validator_registry(reg: &ValidatorAuthRegistry) -> ValidatorAuthRegistry {
    let mut snap = ValidatorAuthRegistry::new();
    for pk in reg.ots_keys.values() {
        snap.register_public_key(pk.clone());
    }
    snap
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum PeerSubnetKey {
    V4([u8; 3]),
    V6([u16; 3]),
    Host(String),
}

/// Extract a `/24` IPv4 (or `/48` IPv6 / lowercase hostname) eclipse-defense subnet key for
/// `norm_addr`, preferring a permanently stored `resolved_ip` over `peer_ip_cache` (H-29) and
/// returning `None` for loopback (`127.0.0.0/8`, `::1`, `localhost`) when `allow_loopback_multi`.
fn peer_subnet_key_with_ip(
    norm_addr: &str,
    resolved_ip: Option<IpAddr>,
    allow_loopback_multi: bool,
) -> Option<PeerSubnetKey> {
    let (host, _) = parse_host_port(norm_addr).ok()?;
    let eff_ip = resolved_ip
        .map(crate::p2p_mesh::canonicalize_ip)
        .or_else(|| cached_or_literal_peer_ip(norm_addr));
    if let Some(ip) = eff_ip {
        return match ip {
            IpAddr::V4(v4) => {
                if allow_loopback_multi && v4.is_loopback() {
                    None
                } else {
                    let o = v4.octets();
                    Some(PeerSubnetKey::V4([o[0], o[1], o[2]]))
                }
            }
            IpAddr::V6(v6) => {
                if allow_loopback_multi && v6.is_loopback() {
                    None
                } else {
                    let s = v6.segments();
                    Some(PeerSubnetKey::V6([s[0], s[1], s[2]]))
                }
            }
        };
    }
    if allow_loopback_multi && host.eq_ignore_ascii_case("localhost") {
        None
    } else {
        Some(PeerSubnetKey::Host(host.to_ascii_lowercase()))
    }
}

impl P2pNodeState {
    /// Initialize a fresh P2P node state at genesis (devnet mode by default; under `--features
    /// mainnet`, forces hardened mainnet mode per `C-03`).
    pub fn new(config: P2pNodeConfig, local_addr: SocketAddr) -> Result<Self, String> {
        Self::new_with_mode(config, local_addr, cfg!(feature = "mainnet"))
    }

    /// Initialize a fresh P2P node state at genesis with explicit `hardened` policy (`MED-05`, `C-03`).
    ///
    /// Under `--features mainnet`, `hardened` is unconditionally enforced as `true` and `chain_id`
    /// defaults to `Network::Mainnet.chain_id()`.
    pub fn new_with_mode(
        config: P2pNodeConfig,
        local_addr: SocketAddr,
        hardened: bool,
    ) -> Result<Self, String> {
        let default_network = if cfg!(feature = "mainnet") {
            Network::Mainnet
        } else {
            Network::Testnet
        };
        Self::new_with_mode_and_network(config, local_addr, hardened, default_network)
    }

    /// Initialize a fresh P2P node state at genesis with explicit `hardened` policy and `Network`
    /// (`C-03`). Under `--features mainnet`, refuses non-hardened mode and `Network::Testnet`.
    pub fn new_with_mode_and_network(
        config: P2pNodeConfig,
        local_addr: SocketAddr,
        hardened: bool,
        network: Network,
    ) -> Result<Self, String> {
        #[cfg(feature = "mainnet")]
        {
            if !hardened {
                return Err(
                    "C-03: non-hardened devnet P2pNodeState is forbidden in --features mainnet builds"
                        .to_string(),
                );
            }
            if network != Network::Mainnet {
                return Err(
                    "C-03: non-Mainnet network/chain_id is forbidden in --features mainnet builds"
                        .to_string(),
                );
            }
        }
        let chain_id = network.chain_id();
        let (seal_key, seal_key_explicit) = if let Some(ref key) = config.cluster_seal_key {
            (key.clone(), true)
        } else if let Ok(mut env_val) = std::env::var(P2P_SEAL_KEY_ENV) {
            if !env_val.trim().is_empty() {
                let parsed = BlockSealKey::from_env_str(&env_val);
                // SAFETY: zeroizing raw UTF-8 bytes before dropping.
                zeroize_slice(unsafe { env_val.as_bytes_mut() });
                (parsed?, true)
            } else {
                (BlockSealKey::generate(), false)
            }
        } else {
            // Fresh node-local OS-random key (auto-persisted to `<data_dir>/seal.key` on
            // `enable_persistence`, MED-04).
            (BlockSealKey::generate(), false)
        };

        #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
        let (qkd_channel, last_qber, qkd_simulated) = if hardened {
            // MED-05: Never run software BB84 simulator in hardened/production mode.
            (None, 0.0f64, false)
        } else {
            let qkd_cfg = Bb84Config::default();
            let mut ch = Bb84Channel::new(qkd_cfg, OsEntropySource::new())
                .map_err(|e| format!("failed to init BB84 QKD channel: {e}"))?;
            let mut init_qkd = ch
                .exchange_key(32)
                .map_err(|e| format!("genesis BB84 QKD calibration failed: {e}"))?;
            let qber = init_qkd.qber;
            zeroize_slice(&mut init_qkd.alice_key);
            zeroize_slice(&mut init_qkd.bob_key);
            (Some(ch), qber, true)
        };
        #[cfg(not(any(test, all(feature = "bench-sim", not(feature = "mainnet")))))]
        let (last_qber, qkd_simulated) = (0.0f64, false);

        let mut balances = BTreeMap::new();
        balances.insert(
            TREASURY_ACCOUNT_ID,
            if hardened { 0 } else { TREASURY_INITIAL_BALANCE },
        );

        let mut seen_block_tags = HashSet::new();
        seen_block_tags.insert(GENESIS_TAG_HEX.to_string());

        let self_node_id = derive_node_id(b"vernam-p2p-node", config.node_id);
        let mut mesh_policy = if hardened {
            SubnetDiversityPolicy::default()
        } else {
            SubnetDiversityPolicy::loopback_dev()
        };
        mesh_policy.max_inbound_per_v4_24 = MAX_PEERS_PER_SUBNET;
        mesh_policy.max_inbound_per_v6_48 = MAX_PEERS_PER_SUBNET;
        let mesh_peers = AntiEclipsePeerTable::new(self_node_id, mesh_policy);
        let ban_manager = PeerBanManager::new(
            DEFAULT_BAN_THRESHOLD,
            DEFAULT_BAN_DURATION_SECS,
            !hardened,
        );
        let mut finality_guard = FinalityGuard::new(4, DEFAULT_MAX_REORG_DEPTH)
            .map_err(|e| format!("failed to init FinalityGuard: {e}"))?;
        finality_guard.set_chain_id(chain_id);

        let verifier_x = (config.node_id % 1024) + 1;
        let uss_verifier_store = UssVerifierKeyStore::new(verifier_x)
            .map_err(|e| format!("failed to init UssVerifierKeyStore: {e}"))?;

        // C-13: Auto-bootstrap deterministic devnet genesis validator public keys (V0..V3)
        // in devnet mode; hardened mode starts empty until explicit operator keys are installed.
        let mut validator_auth_registry = ValidatorAuthRegistry::new();
        if !hardened {
            for pk in devnet_genesis_validator_pubkeys(4) {
                validator_auth_registry.register_public_key(pk);
            }
        }

        let mut handshake_mac_key = [0u8; 32];
        fill_os_random(&mut handshake_mac_key);

        let mut state = Self {
            config,
            local_addr,
            seal_key,
            seal_key_explicit,
            pairwise_peer_keys: BTreeMap::new(),
            sender_auth_keys: BTreeMap::new(),
            peers: BTreeMap::new(),
            peer_resolved_ips: BTreeMap::new(),
            verified_peer_validators: BTreeMap::new(),
            pairwise_peer_validators: BTreeMap::new(),
            local_validator_key: None,
            transport_identity: None,
            handshake_mac_key,
            blocks: Vec::new(),
            height: 0,
            tip_tag: [0u8; 16],
            balances,
            total_faucet_minted: 0,
            used_pages: BTreeSet::new(),
            seen_block_tags,
            seen_qc_full_hashes: HashSet::new(),
            unsolicited_inbound_peers: BTreeSet::new(),
            pop_score: 100,
            tx_count: 0,
            last_qber,
            #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
            qkd_channel,
            qkd_simulated,
            faucet_seq: 1,
            allow_dev_faucet: !hardened,
            hardened_mode: hardened,
            mesh_peers,
            ban_manager,
            finality_guard,
            validator_auth_registry,
            validator_keys_explicit: false,
            explicit_validator_count: 0,
            total_fees_burned: 0,
            total_fees_rewarded: 0,
            validator_reward_addresses: BTreeMap::new(),
            uss_enrolled_accounts: BTreeSet::new(),
            uss_active_slots_count: 0,
            seen_fraud_proof_ids: BTreeSet::new(),
            qc_headers: BTreeMap::new(),
            checkpoint_supply_anchors: BTreeMap::new(),
            data_dir: None,
            durable_kernel: None,
            kernel_committee_pubkeys: None,
            verified_handshake_peers: HashSet::new(),
            peer_consecutive_failures: BTreeMap::new(),
            partition_blocked_peers: BTreeSet::new(),
            fraud_proof_log: Vec::new(),
            uss_shares: BTreeMap::new(),
            spent_leaf_registry: SpentLeafRegistry::default(),
            uss_verifier_store,
            address_balances: BTreeMap::new(),
            chain_id,
            spent_nullifiers: BTreeSet::new(),
            spent_legacy_path_b_nullifiers: BTreeSet::new(),
            ots_auth_roots: BTreeMap::new(),
            registered_accounts: BTreeSet::new(),
            reloaded_peers: BTreeSet::new(),
            handshake_rate_limiter: HandshakeRateLimiter::default(),
            started_at: Instant::now(),
            recent_events: Vec::with_capacity(MAX_RECENT_EVENTS),
        };

        state.push_event(format!(
            "BOOT: node_id={} addr={} seeds={} qkd_simulated={} QBER={:.4}%",
            state.config.node_id,
            state.config.advertise_addr,
            state.config.seeds.len(),
            state.qkd_simulated,
            state.last_qber * 100.0
        ));

        Ok(state)
    }

    /// Explicitly configure the active network (`chain_id`) on this node state (`C-03`).
    pub fn set_network(&mut self, network: Network) -> Result<(), String> {
        #[cfg(feature = "mainnet")]
        if network != Network::Mainnet {
            return Err(
                "C-03: non-Mainnet network/chain_id is forbidden in --features mainnet builds"
                    .to_string(),
            );
        }
        let cid = network.chain_id();
        self.chain_id = cid;
        self.finality_guard.set_chain_id(cid);
        Ok(())
    }

    /// Replace validator public-key registry with explicit operator keys (`C-13`, `H-06`),
    /// and resize/re-initialize `FinalityGuard` to the actual committee size whenever `N >= 4`
    /// distinct validator keys are installed while preserving checkpoints, supply anchors (`H-04`),
    /// slashed equivocators, and safety freeze status (`H-30`).
    pub fn set_validator_pubkeys(&mut self, keys: Vec<HashOtsPublicKey>) -> Result<(), String> {
        if keys.is_empty() {
            return Err("validator public key registry must not be empty".to_string());
        }
        if self.hardened_mode && keys.iter().any(is_devnet_genesis_validator_pubkey) {
            return Err(
                "H-31: publicly derivable devnet genesis validator keys are forbidden in hardened P2pNode"
                    .to_string(),
            );
        }
        let mut reg = ValidatorAuthRegistry::new();
        let mut committee_ids = BTreeSet::new();
        for pk in keys {
            committee_ids.insert(pk.validator_id);
            reg.register_public_key(pk);
        }
        let explicit_count = committee_ids.len();
        // H-06: Hardened nodes MUST NEVER run with < 4 distinct validator keys (which previously
        // silently skipped FinalityGuard committee pinning and downgraded DurableKernel).
        if self.hardened_mode && explicit_count < 4 {
            return Err(format!(
                "H-06: hardened P2pNode requires at least 4 distinct validator keys (got {explicit_count})"
            ));
        }
        if explicit_count >= 4 {
            let old_fs = self.finality_guard.freeze_status();
            let old_checkpoints: Vec<SubjectiveCheckpoint> = self
                .finality_guard
                .checkpoints()
                .values()
                .cloned()
                .collect();
            let mut new_guard = FinalityGuard::new(explicit_count, DEFAULT_MAX_REORG_DEPTH)
                .map_err(|e| format!("failed to resize FinalityGuard committee: {e}"))?;
            new_guard.set_chain_id(self.chain_id);
            new_guard.set_active_committee(committee_ids);
            // M-03 & LOW-2: Replay verified `qc_headers` in ascending height order BEFORE restoring
            // freeze state so `locked_headers`, `locked_qcs`, and `shard_id` are preserved across
            // committee reloads. If a header was signed by the PREVIOUS committee before rotation
            // and therefore cannot verify against the new `reg`, pin it as a verified checkpoint
            // with its supply anchor so `height + 1` signed by the new committee links cleanly!
            for (hdr, qc) in self.qc_headers.values() {
                if new_guard.check_and_lock_header(hdr, qc, &reg).is_err() {
                    let cp = SubjectiveCheckpoint {
                        height: hdr.height,
                        header_hash: hdr.header_hash(),
                        state_root: hdr.state_root,
                        validator_set_root: hdr.validator_set_root,
                    };
                    let _ = new_guard.pin_checkpoint_with_supply(cp, hdr.epoch, hdr.total_minted);
                }
            }
            for cp in old_checkpoints {
                if new_guard.locked_header(cp.height).is_some() {
                    continue;
                }
                let supply_anchor = self
                    .checkpoint_supply_anchors
                    .get(&cp.height)
                    .copied()
                    .or_else(|| {
                        self.qc_headers
                            .get(&cp.height)
                            .map(|(h, _)| (h.epoch, h.total_minted))
                    })
                    .or_else(|| {
                        self.finality_guard
                            .locked_header(cp.height)
                            .map(|h| (h.epoch, h.total_minted))
                    });
                if let Some((ep, minted)) = supply_anchor {
                    let _ = new_guard.pin_checkpoint_with_supply(cp, ep, minted);
                } else {
                    new_guard.restore_locked_checkpoint(cp);
                }
            }
            if old_fs.frozen || !old_fs.slashed_equivocators.is_empty() {
                new_guard.restore_safety_freeze(
                    old_fs.slashed_equivocators,
                    old_fs.reason,
                    old_fs.frozen,
                );
            }
            self.finality_guard = new_guard;
        }
        self.validator_auth_registry = reg;
        self.validator_keys_explicit = true;
        self.explicit_validator_count = explicit_count;
        Ok(())
    }

    /// Returns `true` whenever BFT quorum certification (`>= quorum` verified validator QC
    /// signatures via `FinalityGuard`) is mandatory before accepting or finalizing any block
    /// (`HIGH-05`: hardened mode OR explicit validator committee of size `>= 4`).
    #[inline]
    pub fn requires_bft_qc(&self) -> bool {
        self.hardened_mode
            || (self.validator_keys_explicit && self.explicit_validator_count >= 4)
    }

    /// Borrow the authoritative Ring 2 [`vernam_persist::DurableKernel`] backing guard (`CRIT-01`).
    #[inline]
    pub fn durable_kernel(&self) -> Option<&crate::storage::LiveDurableKernelGuard> {
        self.durable_kernel.as_ref()
    }

    /// Returns `true` if either `FinalityGuard` or Ring 2 `DurableKernel` has latched a freeze.
    #[inline]
    pub fn is_safety_or_kernel_frozen(&self) -> bool {
        self.finality_guard.is_safety_frozen()
            || self.durable_kernel.as_ref().is_some_and(|dk| dk.is_frozen())
    }

    /// Returns `true` when Ring 2 `DurableKernel` is still awaiting live peer `BootStatusAck`s.
    #[inline]
    pub fn is_boot_sync_pending(&self) -> bool {
        self.durable_kernel
            .as_ref()
            .is_some_and(|dk| dk.is_boot_sync_pending())
    }

    /// Configure explicit Ring 0 `PqSignerKey` committee public keys for strict
    /// `HardenedCommittee` DurableKernel mode (`C-2`).
    pub fn set_kernel_committee_pubkeys(&mut self, mut keys: Vec<[u8; 32]>) -> Result<(), String> {
        if keys.len() < 4 {
            return Err(format!(
                "C-2: kernel committee requires at least 4 distinct keys (got {})",
                keys.len()
            ));
        }
        keys.sort();
        for w in keys.windows(2) {
            if w[0] == w[1] {
                return Err("C-2: duplicate kernel committee public key rejected".to_string());
            }
        }
        if keys.iter().any(|k| k == &[0u8; 32]) {
            return Err("C-2: all-zero kernel committee public key rejected".to_string());
        }
        self.kernel_committee_pubkeys = Some(keys);
        Ok(())
    }

    /// M-02: Read-only DurableKernel preflight check BEFORE mutating RAM or writing disk so
    /// boot-sync, freeze, consensus-mode, or supply-cap rejections fail cleanly without touching
    /// disk OR advancing DurableKernel ahead of RAM/disk.
    fn check_durable_kernel_preflight(
        &self,
        post_block_supply: u64,
        epoch: Option<u64>,
        is_qc_certified: bool,
        has_kernel_votes: bool,
    ) -> Result<(), TxReject> {
        let Some(ref dk) = self.durable_kernel else {
            return Ok(());
        };
        if dk.is_boot_sync_pending() {
            return Err(TxReject::InternalError(
                "H-01: DurableKernel Boot Catch-Up Barrier is active".into(),
            ));
        }
        match dk.consensus_mode() {
            crate::storage::LiveKernelConsensusMode::HardenedCommittee => {
                if !is_qc_certified || !has_kernel_votes {
                    return Err(TxReject::InternalError(
                        "C-2: HardenedCommittee DurableKernel requires external committee PqSignerKey votes".into(),
                    ));
                }
            }
            crate::storage::LiveKernelConsensusMode::HardenedVerifiedQcBridge => {
                if !is_qc_certified {
                    return Err(TxReject::InternalError(
                        "C-2: HardenedVerifiedQcBridge DurableKernel forbids non-QC local commits"
                            .into(),
                    ));
                }
            }
            crate::storage::LiveKernelConsensusMode::LocalSingleNodeTestnet => {}
        }
        let check_res = match epoch {
            Some(ep) => dk.check_supply_and_freeze_at_epoch(post_block_supply, ep),
            None => dk.check_supply_and_freeze(post_block_supply),
        };
        check_res.map_err(|e| TxReject::InternalError(format!("DurableKernel preflight failed: {e}")))
    }

    /// C-2: Commit a BFT QC-certified block checkpoint into Ring 2 `DurableKernel` using verified
    /// committee quorum proofs and exact reconciled post-state commitments instead of empty bypasses.
    fn commit_durable_kernel_qc_checkpoint(
        &mut self,
        header: &BlockHeader,
        qc: &QuorumCertificate,
        reconciled: &crate::storage::ReconciledQcExecution,
        kernel_votes: Option<&[vernam_primitives::proof_tokens::QuorumVoteInput]>,
    ) -> Result<(), TxReject> {
        let supply = reconciled.circulating_supply;
        let active_committee = self
            .finality_guard
            .committees_by_epoch()
            .get(&header.epoch)
            .cloned()
            .or_else(|| {
                if self.validator_auth_registry.ots_keys.len() >= 4 {
                    Some(self.validator_auth_registry.ots_keys.keys().copied().collect())
                } else {
                    None
                }
            });
        let committee_size = active_committee
            .as_ref()
            .map(|c| c.len())
            .unwrap_or_else(|| self.validator_auth_registry.ots_keys.len().max(4));
        let excluded = self.finality_guard.slashed_equivocators().clone();
        let P2pNodeState {
            durable_kernel,
            validator_auth_registry,
            ..
        } = self;
        let Some(dk) = durable_kernel.as_mut() else {
            return Ok(());
        };
        match dk.consensus_mode() {
            crate::storage::LiveKernelConsensusMode::HardenedCommittee => {
                let votes = kernel_votes.ok_or_else(|| {
                    TxReject::InternalError(
                        "C-2: HardenedCommittee DurableKernel requires external committee PqSignerKey votes via certify_and_accept_qc_block_with_kernel_votes".into(),
                    )
                })?;
                dk.commit_block_checkpoint_with_votes(header.view, header.epoch, supply, votes)
                    .map_err(|e| TxReject::InternalError(format!("DurableKernel hardened QC commit failed: {e}")))?;
            }
            crate::storage::LiveKernelConsensusMode::HardenedVerifiedQcBridge => {
                dk.commit_reconciled_hash_ots_qc_checkpoint(
                    header,
                    qc,
                    committee_size,
                    active_committee.as_ref(),
                    &excluded,
                    validator_auth_registry,
                    reconciled,
                )
                .map_err(|e| TxReject::InternalError(format!("DurableKernel QC bridge commit failed: {e}")))?;
            }
            crate::storage::LiveKernelConsensusMode::LocalSingleNodeTestnet => {
                dk.commit_block_checkpoint_at_epoch(header.view, header.epoch, supply)
                    .map_err(|e| TxReject::InternalError(format!("DurableKernel commit failed: {e}")))?;
            }
        }
        Ok(())
    }

    /// Commit a finalized block checkpoint into Ring 2 `DurableKernel` using an explicit
    /// post-block circulating supply value (`CRIT-01`, `M-02`).
    fn commit_durable_kernel_checkpoint_with_supply(
        &mut self,
        post_block_supply: u64,
    ) -> Result<(), TxReject> {
        if let Some(ref mut dk) = self.durable_kernel {
            dk.commit_block_checkpoint(0, post_block_supply)
                .map_err(|e| TxReject::InternalError(format!("DurableKernel commit failed: {e}")))?;
        }
        Ok(())
    }

    /// Register an explicit spendable reward payout address for `validator_id`.
    pub fn set_validator_reward_address(&mut self, validator_id: u64, addr: VernamAddress) {
        self.validator_reward_addresses.insert(validator_id, addr);
    }

    /// Resolve the spendable fee-reward `VernamAddress` for `proposer_id`.
    pub fn fee_reward_address_for_proposer(&self, proposer_id: u64) -> VernamAddress {
        self.validator_reward_addresses
            .get(&proposer_id)
            .copied()
            .unwrap_or_else(|| validator_fee_reward_address(proposer_id))
    }

    /// Current deterministic P2P state root over all canonical balances and cumulative fee counters.
    pub fn current_state_root(&self) -> Digest32 {
        compute_p2p_state_root(
            &self.balances,
            &self.address_balances,
            self.total_fees_burned,
            self.total_fees_rewarded,
        )
    }

    /// Current deterministic P2P nullifier root over all spent cryptographic tx nullifiers.
    pub fn current_nullifier_root(&self) -> Digest32 {
        compute_p2p_nullifier_root(&self.spent_nullifiers)
    }

    /// Current deterministic P2P circulating supply across all spendable accounts.
    pub fn current_circulating_supply(&self) -> u64 {
        compute_p2p_circulating_supply(&self.balances, &self.address_balances)
    }

    /// Preview the exact deterministic post-state commitments
    /// `(state_root, nullifier_root, circulating_supply, total_burned)` produced by executing
    /// `block` against the current state without mutating `self`.
    pub fn preview_qc_post_state_commitments(
        &self,
        block: &P2pBlock,
    ) -> Result<(Digest32, Digest32, u64, u64), String> {
        if block.txs.is_empty() && block.signed_txs.is_empty() {
            return Err("block must contain at least one transaction".to_string());
        }
        let (next_balances, _, _) = if block.txs.is_empty() {
            (
                self.balances.clone(),
                self.used_pages.clone(),
                self.total_faucet_minted,
            )
        } else {
            self.validate_ledger_txs(&block.txs)
                .map_err(TxReject::into_string)?
        };
        let staged_signed = if !block.signed_txs.is_empty() {
            Some(
                self.stage_signed_tx_list(&block.signed_txs, block.proposer_id)
                    .map_err(TxReject::into_string)?,
            )
        } else {
            None
        };
        let (post_state_root, post_nullifier_root, post_circulating_supply, post_total_burned) =
            match staged_signed {
                Some((ref sb, ref sn, _, _, sburn, srew, _)) => (
                    compute_p2p_state_root(&next_balances, sb, sburn, srew),
                    compute_p2p_nullifier_root(sn),
                    compute_p2p_circulating_supply(&next_balances, sb),
                    sburn,
                ),
                None => (
                    compute_p2p_state_root(
                        &next_balances,
                        &self.address_balances,
                        self.total_fees_burned,
                        self.total_fees_rewarded,
                    ),
                    compute_p2p_nullifier_root(&self.spent_nullifiers),
                    compute_p2p_circulating_supply(&next_balances, &self.address_balances),
                    self.total_fees_burned,
                ),
            };
        Ok((
            post_state_root,
            post_nullifier_root,
            post_circulating_supply,
            post_total_burned,
        ))
    }

    /// Install a WAL-backed durable local validator WOTS+ signing key and certify a dedicated
    /// non-consensus transport WOTS+ identity ONCE at setup (burning and `fsync`ing 1 durable
    /// consensus leaf via `OtsWalStore` before returning the cert).
    ///
    /// Fails closed if `key` is NOT backed by an fsync-gated durable `OtsWalStore`!
    pub fn set_durable_local_validator_key(
        &mut self,
        mut key: HashOtsValidatorKey,
    ) -> Result<u32, String> {
        if !key.is_durable_wal_backed() {
            return Err(
                "persistent/hardened validator signing key MUST be WAL-backed (use HashOtsValidatorKey::open_durable)"
                    .to_string(),
            );
        }
        let rid = derive_node_id(b"vernam-p2p-node", self.config.node_id);
        let adv = self.config.advertise_addr.clone();
        let (ident, cert_leaf) = ValidatorTransportIdentity::new_certified(&mut key, rid, &adv)?;
        self.transport_identity = Some(Arc::new(Mutex::new(ident)));
        self.local_validator_key = Some(key);
        Ok(cert_leaf)
    }

    /// Convenience helper for persistent nodes: open the validator's durable `OtsWalStore` under
    /// `<data_dir>/validator_ots_wal_v<validator_id>` and install it via
    /// [`Self::set_durable_local_validator_key`].
    pub fn install_durable_local_validator_key_from_seed(
        &mut self,
        validator_id: u64,
        secret_seed: [u8; 32],
        tree_height: u8,
    ) -> Result<u32, String> {
        let dir = self.data_dir.as_ref().ok_or_else(|| {
            "enable_persistence must be called before install_durable_local_validator_key_from_seed"
                .to_string()
        })?;
        let wal_dir = dir.join(format!("validator_ots_wal_v{validator_id}"));
        let key = HashOtsValidatorKey::open_durable_with_height(
            validator_id,
            secret_seed,
            tree_height,
            self.chain_id,
            wal_dir,
        )
        .map_err(|e| format!("failed to open durable validator OTS WAL key: {e}"))?;
        self.set_durable_local_validator_key(key)
    }

    /// Return the WOTS+ consensus leaf index used to certify the active transport certificate.
    pub fn transport_cert_leaf_index(&self) -> Option<u32> {
        self.transport_identity
            .as_ref()
            .and_then(|arc| lock_or_recover(arc.as_ref()).cert_leaf_index())
    }

    /// Configure this node's local validator WOTS+ signing key and certify a dedicated
    /// non-consensus transport WOTS+ identity ONCE at setup (burning at most 1 consensus leaf
    /// once so `/p2p/handshake` proves validator ownership in hardened mode with ZERO consensus
    /// leaves consumed per HTTP request, `H-20`, `CRIT-05`).
    ///
    /// On a persistent node (`data_dir.is_some()`), non-WAL ephemeral keys are strictly refused
    /// to prevent catastrophic WOTS+ leaf reuse across restarts; use
    /// [`Self::set_durable_local_validator_key`] with `HashOtsValidatorKey::open_durable`.
    pub fn set_local_validator_key(&mut self, mut key: HashOtsValidatorKey) {
        if self.data_dir.is_some() && !key.is_durable_wal_backed() {
            self.push_event(
                "REJECT: refusing to install non-WAL ephemeral HashOtsValidatorKey on persistent P2pNode"
                    .to_string(),
            );
            return;
        }
        let rid = derive_node_id(b"vernam-p2p-node", self.config.node_id);
        let adv = self.config.advertise_addr.clone();
        if let Ok((ident, _leaf)) = ValidatorTransportIdentity::new_certified(&mut key, rid, &adv) {
            self.transport_identity = Some(Arc::new(Mutex::new(ident)));
            self.local_validator_key = Some(key);
        }
    }

    /// Ensure this node has a non-consensus transport WOTS+ identity (lazily creating a 32-leaf
    /// ephemeral RAM tree for non-validator nodes on first `/p2p/handshake`, `H-20`).
    fn ensure_transport_identity(&mut self) -> Option<Arc<Mutex<ValidatorTransportIdentity>>> {
        if self.transport_identity.is_none()
            && let Ok(ident) = ValidatorTransportIdentity::new_ephemeral(5)
        {
            self.transport_identity = Some(Arc::new(Mutex::new(ident)));
        }
        self.transport_identity.as_ref().map(Arc::clone)
    }

    /// Prune stale entries from `peer_resolved_ips`, `unsolicited_inbound_peers`,
    /// `verified_handshake_peers`, and `reloaded_peers` that are no longer tracked in active
    /// `self.peers` or `self.mesh_peers` (`H-17`, `M-15`).
    pub fn prune_peer_resolved_ips(&mut self) {
        let peers = &self.peers;
        let mesh = &self.mesh_peers;
        self.peer_resolved_ips
            .retain(|addr, _| peers.contains_key(addr) || mesh.contains_addr(addr));
        self.unsolicited_inbound_peers
            .retain(|addr| peers.contains_key(addr) || mesh.contains_addr(addr));
        self.verified_handshake_peers
            .retain(|addr| peers.contains_key(addr) || mesh.contains_addr(addr));
        self.reloaded_peers
            .retain(|addr| peers.contains_key(addr) || mesh.contains_addr(addr));
    }

    /// Record a cryptographically verified peer handshake identity (`M-25`, `H-1`, `M-15`).
    pub fn record_verified_peer_handshake(&mut self, addr: &str, validator_id: Option<u64>) {
        if let Ok(norm) = normalize_addr(addr) {
            self.verified_handshake_peers.insert(norm.clone());
            if let Some(vid) = validator_id {
                self.verified_peer_validators.insert(norm.clone(), vid);
                if let Some(p) = self.peers.get_mut(&norm) {
                    p.node_id = vid;
                }
            }
            self.set_peer_health(&norm, true);
            // M-15: If admission into `mesh_peers` failed (`healthy == false`), do NOT leak
            // rejected addresses into `verified_handshake_peers` or `verified_peer_validators`.
            let admitted_healthy = self.peers.get(&norm).is_some_and(|p| p.healthy);
            if !admitted_healthy {
                self.verified_handshake_peers.remove(&norm);
                self.verified_peer_validators.remove(&norm);
            }
        }
    }

    /// Compute a keyed SHA3-256 MAC authenticating persisted P2P state files (`L-20`, `M-19`).
    fn compute_file_mac(&self, domain: &[u8], content: &[u8]) -> [u8; 32] {
        let mut buf = Vec::with_capacity(domain.len() + 32 + content.len());
        buf.extend_from_slice(domain);
        buf.extend_from_slice(&self.seal_key.r().to_le_bytes());
        buf.extend_from_slice(&self.seal_key.s().to_le_bytes());
        buf.extend_from_slice(content);
        crate::keccak::sha3_256(&buf)
    }

    /// Wrap a JSON payload inside a single self-authenticating `VP2PMAC1` envelope (M-19):
    /// `b"VP2PMAC1" (8 B) || mac (32 B) || payload_len (4 B LE) || payload`.
    fn encode_mac_envelope(&self, domain: &[u8], payload: &[u8]) -> Vec<u8> {
        let mac = self.compute_file_mac(domain, payload);
        let mut out = Vec::with_capacity(8 + 32 + 4 + payload.len());
        out.extend_from_slice(b"VP2PMAC1");
        out.extend_from_slice(&mac);
        out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        out.extend_from_slice(payload);
        out
    }

    /// Strictly verify and unwrap a single-file `VP2PMAC1` authenticated envelope (M-19).
    /// Fails closed on missing magic (plain unauthenticated JSON), length mismatch, or bad MAC!
    fn decode_mac_envelope(
        &self,
        domain: &[u8],
        raw: &[u8],
        filename: &str,
    ) -> io::Result<String> {
        if raw.len() < 44 || &raw[0..8] != b"VP2PMAC1" {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("{filename} missing mandatory VP2PMAC1 authenticated envelope (refusing unauthenticated file)"),
            ));
        }
        let mut stored_mac = [0u8; 32];
        stored_mac.copy_from_slice(&raw[8..40]);
        let payload_len = u32::from_le_bytes(raw[40..44].try_into().unwrap()) as usize;
        if raw.len() != 44 + payload_len {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("{filename} VP2PMAC1 length mismatch (truncated or trailing bytes)"),
            ));
        }
        let payload = &raw[44..];
        let expected = self.compute_file_mac(domain, payload);
        if !crate::safety_finality::ct_eq_32(&expected, &stored_mac) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("{filename} MAC verification failed (tampered persistence file)"),
            ));
        }
        String::from_utf8(payload.to_vec()).map_err(|_| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("{filename} payload is not valid UTF-8"),
            )
        })
    }

    fn write_atomic_0600_fsync(dir: &Path, filename: &str, bytes: &[u8]) -> io::Result<()> {
        // MED-06: Use OS-random unpredictable `.tmp` suffix with `create_new(true)` + `0o600`
        // permissions so symlink/TOCTOU races on a predictable `{filename}.tmp` path are impossible.
        let mut rand_bytes = [0u8; 8];
        fill_os_random(&mut rand_bytes);
        let rand_hex = u64::from_le_bytes(rand_bytes);
        let pid = std::process::id();
        let tmp = dir.join(format!(".{filename}.tmp.{pid}.{rand_hex:016x}"));
        let dst = dir.join(filename);
        let mut opts = OpenOptions::new();
        opts.create_new(true).write(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.mode(0o600);
        }
        let write_res = (|| -> io::Result<()> {
            let mut f = opts.open(&tmp)?;
            #[cfg(unix)]
            {
                fs::set_permissions(&tmp, fs::Permissions::from_mode(0o600))?;
            }
            f.write_all(bytes)?;
            f.sync_all()?;
            drop(f);
            fs::rename(&tmp, &dst)?;
            if let Ok(d) = fs::File::open(dir) {
                d.sync_all()?;
            }
            Ok(())
        })();
        if write_res.is_err() {
            let _ = fs::remove_file(&tmp);
        }
        write_res
    }

    /// Enable crash-safe authenticated on-disk persistence (`peers.json`, `blocks.json`,
    /// `address_state.bin`, and Ring 2 `nest_durable_kernel/MANIFEST.current` with `0600` perms,
    /// embedded `VP2PMAC1` keyed MAC, and parent-dir fsync, `CRIT-01`, `H-19`, `L-20`, `M-19`).
    /// NEVER truncates or overwrites a corrupt/tampered file on startup!
    pub fn enable_persistence(&mut self, dir: PathBuf) -> io::Result<()> {
        // L-01: Reject symlinked / non-directory data_dir and enforce owner-only 0700 perms.
        ensure_p2p_data_dir_0700(&dir)?;
        self.data_dir = Some(dir.clone());

        // MED-04 & L-01: Auto-load via O_NOFOLLOW + 0600 check, or atomically create a persistent
        // `0600` `<dir>/seal.key` so restarts always verify `VP2PMAC1` envelopes cleanly.
        if !self.seal_key_explicit {
            let seal_path = dir.join("seal.key");
            match read_seal_keyfile_strict_0600(&seal_path) {
                Ok(mut raw) => {
                    if raw.len() != 32 {
                        zeroize_slice(&mut raw);
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!("MED-04: invalid seal.key length {} (expected 32)", raw.len()),
                        ));
                    }
                    let r = u128::from_le_bytes(raw[0..16].try_into().unwrap());
                    let s = u128::from_le_bytes(raw[16..32].try_into().unwrap());
                    zeroize_slice(&mut raw);
                    self.seal_key = BlockSealKey::from_raw(r, s).map_err(|e| {
                        io::Error::new(io::ErrorKind::InvalidData, format!("invalid seal.key: {e}"))
                    })?;
                }
                Err(ref e) if e.kind() == io::ErrorKind::NotFound => {
                    let mut raw = [0u8; 32];
                    raw[0..16].copy_from_slice(&self.seal_key.r().to_le_bytes());
                    raw[16..32].copy_from_slice(&self.seal_key.s().to_le_bytes());
                    let write_res = Self::write_atomic_0600_fsync(&dir, "seal.key", &raw);
                    zeroize_slice(&mut raw);
                    write_res?;
                }
                Err(e) => return Err(e),
            }
        }

        // Finding 5: Fail closed if an ephemeral non-WAL local validator key was installed prior
        // to enabling disk persistence (would reuse WOTS+ leaf 0 across restarts!).
        if self
            .local_validator_key
            .as_ref()
            .is_some_and(|k| !k.is_durable_wal_backed())
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "refusing to enable persistence with a non-WAL ephemeral local_validator_key; use HashOtsValidatorKey::open_durable and set_durable_local_validator_key",
            ));
        }

        // CRIT-01, CRIT-02 & C-2: Load or atomically create an OS-random `0600` manifest secret key
        // inside `<dir>/kernel_manifest.key` (never hardcoded or derived from `node_id`).
        // - If real `PqSignerKey` committee pubkeys were installed via `set_kernel_committee_pubkeys`,
        //   open strict `HardenedCommittee` mode (commits via `commit_verified_wave_with_votes`).
        // - Else if hardened with `>= 4` explicit `HashOtsPublicKey` validators, open
        //   `HardenedVerifiedQcBridge` (forbids self-minting; commits ONLY via verified `>= 2f+1`
        //   committee `QuorumCertificate`s in `certify_and_accept_qc_block`).
        // Finding 1: Pass exact outer initial allocations (empty `&[]` for zero-premine genesis)
        // so Ring 0 DurableKernel never silently mints 1,000,000,000 vern when outer P2P is 0!
        let kernel_genesis_accounts: Vec<([u8; 32], u64)> = self
            .address_balances
            .iter()
            .map(|(addr, &bal)| (*addr.as_bytes(), bal))
            .collect();
        let mut kernel_seed = crate::storage::load_or_create_node_kernel_seed(&dir)
            .map_err(|e| io::Error::other(format!("load_or_create_node_kernel_seed failed: {e}")))?;
        let dk = if let Some(ref ckeys) = self.kernel_committee_pubkeys {
            crate::storage::LiveDurableKernelGuard::open_or_genesis_hardened(
                &dir,
                self.chain_id,
                kernel_seed,
                ckeys.clone(),
                &kernel_genesis_accounts,
            )
        } else if self.hardened_mode {
            // H-06: Fail closed in hardened mode if < 4 explicit validator keys were installed;
            // NEVER silently downgrade a hardened node to LocalSingleNodeTestnet!
            if !self.validator_keys_explicit || self.explicit_validator_count < 4 {
                zeroize_slice(&mut kernel_seed);
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!(
                        "H-06: hardened P2pNode refuses to downgrade DurableKernel to LocalSingleNodeTestnet with {} < 4 explicit validator keys",
                        self.explicit_validator_count
                    ),
                ));
            }
            crate::storage::LiveDurableKernelGuard::open_or_genesis_qc_bridge(
                &dir,
                self.chain_id,
                kernel_seed,
                &kernel_genesis_accounts,
            )
        } else {
            crate::storage::LiveDurableKernelGuard::open_or_genesis(
                &dir,
                self.chain_id,
                kernel_seed,
                &kernel_genesis_accounts,
            )
        }
        .map_err(|e| io::Error::other(format!("DurableKernel open_or_genesis failed: {e}")))?;
        zeroize_slice(&mut kernel_seed);
        let kernel_height = dk.height();
        self.durable_kernel = Some(dk);

        // 1. Reload persisted address_state.bin FIRST (VP2P_AS6: height, address_balances,
        //    spent_nullifiers, spent_leaf_registry, uss_verifier_store + USS DoS caps (M-22),
        //    finality_guard freeze/slashed/checkpoints, fraud logs, ban_manager (H-28), and
        //    cumulative fee counters + validator reward payout addresses).
        //    Finding 4A: Reconcile strictly against authoritative `DurableKernel` height `kernel_height`!
        let addr_state_path = dir.join("address_state.bin");
        let prev_addr_state_path = dir.join("address_state.prev.bin");
        let mut persisted_addr_height: Option<u64> = if addr_state_path.exists() {
            let raw = fs::read(&addr_state_path)?;
            let h = self.load_address_state_bytes(&raw).map_err(|e| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("address_state.bin load failed: {e}"),
                )
            })?;
            Some(h)
        } else {
            None
        };

        // Finding 4A crash reconciliation: If outer `address_state.bin` recorded a height strictly
        // AHEAD of authoritative `DurableKernel::height()`, recover the last kernel-matched
        // snapshot (`address_state.prev.bin`) or reset outer height/QC/address state to genesis
        // before replaying `blocks.json` strictly up to `kernel_height`.
        if persisted_addr_height.is_some_and(|sh| sh != u64::MAX && sh > kernel_height) {
            let mut recovered_prev = false;
            if prev_addr_state_path.exists() {
                if let Ok(prev_raw) = fs::read(&prev_addr_state_path) {
                    // Reset mutable snapshot fields cleanly before loading `address_state.prev.bin`.
                    self.reset_outer_snapshot_state_for_reconcile();
                    if let Ok(prev_h) = self.load_address_state_bytes(&prev_raw)
                        && prev_h != u64::MAX
                        && prev_h <= kernel_height
                    {
                        persisted_addr_height = Some(prev_h);
                        recovered_prev = true;
                    }
                }
            }
            if !recovered_prev {
                self.reset_outer_snapshot_state_for_reconcile();
                persisted_addr_height = None;
            }
        }
        // Always prune any QC metadata ahead of authoritative `kernel_height`.
        self.prune_qc_state_above_height(kernel_height);

        // 2. Reload persisted peers.json strictly verifying embedded VP2PMAC1 envelope (M-19).
        let peers_path = dir.join("peers.json");
        if peers_path.exists() {
            let raw_bytes = fs::read(&peers_path)?;
            let raw = self.decode_mac_envelope(b"VRNM_P2P_PEERS_V2", &raw_bytes, "peers.json")?;
            let peers = parse_persisted_peers_json(&raw).map_err(|e| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("peers.json parse failed: {e}"),
                )
            })?;
            for p in peers {
                // H-08 / H-06: Never reload unverified `healthy: false` peers, and NEVER append
                // reloaded `peers.json` entries into operator `self.config.seeds` (which would
                // elevate discovered peers into unevictable `AntiEclipsePeerTable` anchors!).
                if !p.healthy {
                    continue;
                }
                let addr = p.addr.clone();
                if self.upsert_peer(p).is_ok() && !self.is_self(None, &addr) {
                    if let Ok(norm) = normalize_addr(&addr)
                        && !self
                            .config
                            .seeds
                            .iter()
                            .any(|s| normalize_addr(s).ok().as_deref() == Some(norm.as_str()))
                    {
                        self.reloaded_peers.insert(norm);
                    }
                }
            }
        }

        // 3. Reload persisted blocks.json strictly verifying embedded VP2PMAC1 envelope (M-19).
        // H-19: NEVER silently truncate/overwrite an existing corrupt or tampered blocks.json!
        let blocks_path = dir.join("blocks.json");
        if blocks_path.exists() {
            let raw_bytes = fs::read(&blocks_path)?;
            let raw =
                self.decode_mac_envelope(b"VRNM_P2P_BLOCKS_V2", &raw_bytes, "blocks.json")?;
            let mut saved_blocks = parse_blocks_json(&raw).map_err(|e| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("blocks.json parse failed (refusing to truncate): {e}"),
                )
            })?;
            saved_blocks.sort_by_key(|b| b.height);
            for blk in saved_blocks {
                // Finding 4A: `DurableKernel` is the single authoritative atomic commit point;
                // NEVER replay uncommitted outer blocks strictly ahead of `kernel_height`!
                if blk.height > kernel_height {
                    break;
                }
                if blk.height == self.height + 1 {
                    // H-18: If a crash interrupted a QC-certified block right after `blocks.json`
                    // was written but BEFORE `address_state.bin` (with `qc_headers[H]` and finality
                    // lock) and `DurableKernel` committed, stop cleanly at the last committed
                    // height instead of bricking on `block.verify_tag(&self.seal_key)`.
                    if self.requires_bft_qc()
                        && !self.qc_headers.contains_key(&blk.height)
                        && persisted_addr_height
                            .is_some_and(|sh| sh != u64::MAX && blk.height > sh)
                        && self
                            .durable_kernel
                            .as_ref()
                            .is_none_or(|dk| blk.height > dk.height())
                    {
                        break;
                    }
                    let replay_signed = match persisted_addr_height {
                        None => true,
                        // Legacy VP2P_AS1 did not record height (returns u64::MAX); VP2P_AS2+
                        // records exact persisted height so tail SignedTx blocks after crash replay cleanly.
                        Some(u64::MAX) => false,
                        Some(saved_h) => blk.height > saved_h,
                    };
                    self.apply_persisted_block(blk, replay_signed)
                        .map_err(|e| {
                            io::Error::new(
                                io::ErrorKind::InvalidData,
                                format!("persisted block replay failed: {e}"),
                            )
                        })?;
                }
            }
        }
        self.try_persist_peers_json()?;
        self.try_persist_blocks_json()?;
        self.try_persist_address_state()?;
        Ok(())
    }

    fn reset_outer_snapshot_state_for_reconcile(&mut self) {
        self.address_balances.clear();
        self.spent_nullifiers.clear();
        self.spent_leaf_registry = SpentLeafRegistry::default();
        self.total_fees_burned = 0;
        self.total_fees_rewarded = 0;
        self.validator_reward_addresses.clear();
        self.qc_headers.clear();
        self.checkpoint_supply_anchors.clear();
        self.seen_qc_full_hashes.clear();
        if let Ok(fresh) = FinalityGuard::new(
            self.finality_guard.committee_size().max(1),
            DEFAULT_MAX_REORG_DEPTH,
        ) {
            self.finality_guard = fresh;
        }
    }

    fn prune_qc_state_above_height(&mut self, max_height: u64) {
        let had_excess = self.qc_headers.keys().any(|&h| h > max_height)
            || self.checkpoint_supply_anchors.keys().any(|&h| h > max_height);
        if !had_excess {
            return;
        }
        self.qc_headers.retain(|&h, _| h <= max_height);
        self.checkpoint_supply_anchors.retain(|&h, _| h <= max_height);
        self.seen_qc_full_hashes.clear();
        for (hdr, _) in self.qc_headers.values() {
            self.seen_qc_full_hashes.insert(hdr.full_header_hash());
        }
        let frozen_status = self.finality_guard.freeze_status();
        if let Ok(mut rebuilt) = FinalityGuard::new(
            self.finality_guard.committee_size().max(1),
            DEFAULT_MAX_REORG_DEPTH,
        ) {
            for (hdr, qc) in self.qc_headers.values() {
                let _ = rebuilt.check_and_lock_header(hdr, qc, &self.validator_auth_registry);
            }
            if frozen_status.frozen || !frozen_status.slashed_equivocators.is_empty() {
                rebuilt.restore_safety_freeze(
                    frozen_status.slashed_equivocators,
                    frozen_status.reason,
                    frozen_status.frozen,
                );
            }
            self.finality_guard = rebuilt;
        }
    }

    fn stage_signed_tx_list(
        &self,
        signed_txs: &[String],
        proposer_id: u64,
    ) -> Result<
        (
            BTreeMap<VernamAddress, u64>,
            BTreeSet<Digest32>,
            SpentLeafRegistry,
            UssVerifierKeyStore,
            u64,
            u64,
            usize,
        ),
        TxReject,
    > {
        // C-01, H-26, H-02, HIGH-14: Stage ALL mutations (balances, nullifiers, spent OTS leaves,
        // USS store, fees) on isolated clones without mutating `self` until DurableKernel AND
        // atomic disk persistence succeed.
        let mut staged_balances = self.address_balances.clone();
        let mut staged_nullifiers = self.spent_nullifiers.clone();
        let mut staged_leaves = SpentLeafRegistry::from_bytes(&self.spent_leaf_registry.to_bytes())
            .map_err(|e| {
                TxReject::BadRequest(format!("internal spent_leaf_registry clone failed: {e}"))
            })?;
        let mut staged_uss = UssVerifierKeyStore::from_bytes(&self.uss_verifier_store.to_bytes())
            .map_err(|e| {
                TxReject::BadRequest(format!("internal uss_verifier_store clone failed: {e}"))
            })?;
        let mut staged_burned = self.total_fees_burned;
        let mut staged_rewarded = self.total_fees_rewarded;
        let mut staged_uss_slots = self.uss_active_slots_count;
        let chain_id = self.chain_id;
        let height = self.height;

        for stx_hex in signed_txs {
            let Some(raw) = decode_hex_strict(stx_hex) else {
                return Err(TxReject::BadRequest(
                    "invalid hex in block signed_txs".to_string(),
                ));
            };
            let signed = SignedTx::from_bytes(&raw)
                .map_err(|e| TxReject::BadRequest(format!("malformed SignedTx in block: {e}")))?;
            let min_fee = match signed.tx.domain {
                TxDomain::Express | TxDomain::P2pTx => {
                    if signed.tx.amount == 0 {
                        return Err(TxReject::BadRequest(
                            "amount must be > 0 in block signed_txs".to_string(),
                        ));
                    }
                    // C-01: Forbid self-transfer (eliminates balance-doubling class outright).
                    if signed.tx.sender == signed.tx.recipient {
                        return Err(TxReject::BadRequest(
                            "self-transfer forbidden in block signed_txs".to_string(),
                        ));
                    }
                    DEFAULT_EXPRESS_FEE
                }
                TxDomain::Shielded => {
                    // HIGH-06: Reject unbacked Shielded SignedTx inside blocks instead of silently burning fees.
                    return Err(TxReject::BadRequest(
                        "TxDomain::Shielded SignedTx settlement is not supported in P2pBlock signed_txs; use the SPDZ shielded endpoint"
                            .to_string(),
                    ));
                }
                _ => {
                    return Err(TxReject::BadRequest(
                        "invalid TxDomain in block signed_txs".to_string(),
                    ));
                }
            };
            if signed.tx.fee < min_fee {
                return Err(TxReject::BadRequest(format!(
                    "insufficient fee in block signed_txs: got {}, minimum is {min_fee}",
                    signed.tx.fee
                )));
            }
            let slot_idx = signed_tx_slot_index(&signed);
            let nullifier = compute_tx_nullifier(signed.tx.sender.as_bytes(), slot_idx);
            if staged_nullifiers.contains(&nullifier) {
                return Err(TxReject::Unauthorized(
                    "replay detected in block signed_txs: nullifier already spent".to_string(),
                ));
            }
            let total_debit = signed
                .tx
                .amount
                .checked_add(signed.tx.fee)
                .ok_or_else(|| {
                    TxReject::BadRequest("signed_tx amount + fee overflow".to_string())
                })?;
            let sender_bal = staged_balances
                .get(&signed.tx.sender)
                .copied()
                .unwrap_or(0);
            if sender_bal < total_debit {
                return Err(TxReject::BadRequest(format!(
                    "insufficient sender balance for block signed_tx: have {sender_bal}, need {total_debit}"
                )));
            }

            // H-02: Always pass `Some(&mut staged_uss)` unconditionally so enrolled HybridDual/ItUss
            // accounts can NEVER silently downgrade to OtsHash when remaining_slots reaches 0.
            signed
                .verify_full(chain_id, height, Some(&mut staged_uss), Some(&mut staged_leaves))
                .map_err(|e| {
                    TxReject::Unauthorized(format!("block SignedTx verify failed: {e}"))
                })?;

            if matches!(
                signed.auth,
                crate::ots_sig::TxAuthProof::ItUss { .. }
                    | crate::ots_sig::TxAuthProof::HybridDual { .. }
            ) {
                staged_uss_slots = staged_uss_slots.saturating_sub(1);
            }
            let burn_share = ((signed.tx.fee as u128 * DEFAULT_FEE_BURN_BPS as u128)
                / BPS_DENOMINATOR as u128) as u64;
            let reward_share = signed
                .tx
                .fee
                .checked_sub(burn_share)
                .ok_or_else(|| TxReject::BadRequest("fee burn underflow in block signed_tx".to_string()))?;
            let accounted = signed
                .tx
                .amount
                .checked_add(reward_share)
                .and_then(|v| v.checked_add(burn_share))
                .ok_or_else(|| TxReject::BadRequest("fee conservation overflow in block signed_tx".to_string()))?;
            if accounted != total_debit {
                return Err(TxReject::InternalError(
                    "signed transfer fee conservation invariant violated".to_string(),
                ));
            }
            staged_burned = staged_burned
                .checked_add(burn_share)
                .ok_or_else(|| TxReject::BadRequest("total_fees_burned overflow".to_string()))?;
            staged_rewarded = staged_rewarded
                .checked_add(reward_share)
                .ok_or_else(|| TxReject::BadRequest("total_fees_rewarded overflow".to_string()))?;

            // C-01 defense-in-depth: debit sender BEFORE crediting recipient and proposer reward account.
            staged_balances.insert(signed.tx.sender, sender_bal - total_debit);
            if signed.tx.domain != TxDomain::Shielded {
                let cur_recip = staged_balances
                    .get(&signed.tx.recipient)
                    .copied()
                    .unwrap_or(0);
                let new_recip_bal = cur_recip.checked_add(signed.tx.amount).ok_or_else(|| {
                    TxReject::BadRequest("recipient balance overflow in block signed_tx".to_string())
                })?;
                staged_balances.insert(signed.tx.recipient, new_recip_bal);
            }
            if reward_share > 0 {
                let reward_addr = self.fee_reward_address_for_proposer(proposer_id);
                let cur_reward = staged_balances.get(&reward_addr).copied().unwrap_or(0);
                let new_reward = cur_reward.checked_add(reward_share).ok_or_else(|| {
                    TxReject::BadRequest("validator reward balance overflow in block signed_tx".to_string())
                })?;
                staged_balances.insert(reward_addr, new_reward);
            }
            staged_nullifiers.insert(nullifier);
        }

        Ok((
            staged_balances,
            staged_nullifiers,
            staged_leaves,
            staged_uss,
            staged_burned,
            staged_rewarded,
            staged_uss_slots,
        ))
    }

    fn apply_signed_tx_list(&mut self, signed_txs: &[String], proposer_id: u64) -> Result<(), TxReject> {
        let (
            staged_balances,
            staged_nullifiers,
            staged_leaves,
            staged_uss,
            staged_burned,
            staged_rewarded,
            staged_uss_slots,
        ) = self.stage_signed_tx_list(signed_txs, proposer_id)?;
        self.address_balances = staged_balances;
        self.spent_nullifiers = staged_nullifiers;
        self.spent_leaf_registry = staged_leaves;
        self.uss_verifier_store = staged_uss;
        self.total_fees_burned = staged_burned;
        self.total_fees_rewarded = staged_rewarded;
        self.uss_active_slots_count = staged_uss_slots;
        Ok(())
    }

    fn apply_persisted_block(&mut self, block: P2pBlock, replay_signed: bool) -> Result<(), String> {
        // C-02 & MED-04: If this height has a persisted QC-certified header in `self.qc_headers`
        // (loaded from `address_state.bin` BEFORE `blocks.json`), authenticate chain linkage and
        // tx_root strictly against that QC header instead of local CW-MAC seal tags.
        let matches_kernel_tip_qc = self
            .durable_kernel
            .as_ref()
            .filter(|dk| dk.height() == block.height)
            .and_then(|dk| dk.last_qc_header_hash())
            .is_some_and(|h| block.block_tag_hex == hex_encode(&h[0..16]));
        if let Some((hdr, _)) = self.qc_headers.get(&block.height) {
            let expected_tx_root = block.compute_tx_root();
            if !crate::safety_finality::ct_eq_32(&hdr.tx_root, &expected_tx_root) {
                return Err("C-02: persisted QC block tx_root mismatch".to_string());
            }
            let expected_tag_hex = hex_encode(&hdr.header_hash()[0..16]);
            let expected_prev_hex = hex_encode(&hdr.prev_header_hash[0..16]);
            if block.block_tag_hex != expected_tag_hex || block.prev_tag_hex != expected_prev_hex {
                return Err("C-02: persisted QC block tag does not match authenticated BlockHeader hash".to_string());
            }
        } else if matches_kernel_tip_qc {
            // Crash-recovery window: DurableKernel already committed this height's QC header hash
            // and `blocks.json` persisted the block before `address_state.bin` wrote `qc_headers`.
        } else if block.proposer_id == self.config.node_id {
            block.verify_tag(&self.seal_key)?;
        } else if hex_decode_16(&block.block_tag_hex).is_none() {
            return Err("invalid persisted remote block_tag_hex".to_string());
        }
        let expected_prev = hex_encode(&self.tip_tag);
        if block.prev_tag_hex != expected_prev {
            return Err("persisted block prev_tag mismatch".to_string());
        }
        // H-25: Allow valid SignedTx-only blocks (`txs.is_empty() && !signed_txs.is_empty()`).
        if block.txs.is_empty() && block.signed_txs.is_empty() {
            return Err("block must contain at least one transaction".to_string());
        }
        let (next_balances, next_pages, next_faucet_minted) = if block.txs.is_empty() {
            (
                self.balances.clone(),
                self.used_pages.clone(),
                self.total_faucet_minted,
            )
        } else {
            self.validate_ledger_txs(&block.txs)
                .map_err(TxReject::into_string)?
        };
        if replay_signed && !block.signed_txs.is_empty() {
            self.apply_signed_tx_list(&block.signed_txs, block.proposer_id)
                .map_err(TxReject::into_string)?;
        }
        let claimed_tag = hex_decode_16(&block.block_tag_hex)
            .ok_or_else(|| "invalid persisted block_tag".to_string())?;
        // L-05: Restore monotonic faucet_seq from persisted treasury txs so restarting a node
        // never collides with already-consumed treasury page_ids in `used_pages`.
        let local_node_prefix = self.config.node_id & 0xFFFF_FFFF;
        for tx in &block.txs {
            if tx.sender == TREASURY_ACCOUNT_ID {
                let seq_from_page = if (tx.page_id >> 32) == local_node_prefix {
                    (tx.page_id & 0xFFFF_FFFF).saturating_add(1)
                } else {
                    0
                };
                self.faucet_seq = self
                    .faucet_seq
                    .max(seq_from_page)
                    .max(tx.nonce.saturating_add(1));
            } else {
                self.registered_accounts.insert(tx.sender);
                // H-3: Burn consumed one-time sender auth keys on replay so restarts NEVER resurrect them!
                self.burn_sender_auth_key(tx.sender, tx.page_id);
            }
        }
        self.balances = next_balances;
        self.total_faucet_minted = next_faucet_minted;
        self.used_pages = next_pages;
        self.height = block.height;
        self.tip_tag = claimed_tag;
        self.tx_count += (block.txs.len() + block.signed_txs.len()) as u64;
        self.seen_block_tags.insert(block.block_tag_hex.clone());
        self.blocks.push(block);
        Ok(())
    }

    /// Atomically persist authenticated height, address balances, spent nullifiers,
    /// `spent_leaf_registry`, `uss_verifier_store`, Pure-IT USS DoS caps (M-22),
    /// `finality_guard` (freeze flag, slashed equivocators, checkpoints + supply anchors `H-04`),
    /// persisted `qc_headers` (`H-04`), fraud proof logs, and `ban_manager` (`VP2P_AS5`).
    pub fn persist_address_state(&self) {
        let _ = self.try_persist_address_state();
    }

    /// Fallible version of [`Self::persist_address_state`] that propagates all I/O errors (`MED-06`, `H-04`).
    pub fn try_persist_address_state(&self) -> io::Result<()> {
        let Some(ref dir) = self.data_dir else {
            return Ok(());
        };
        let leaf_bytes = self.spent_leaf_registry.to_bytes();
        let uss_bytes = self.uss_verifier_store.to_bytes();
        let fs_status = self.finality_guard.freeze_status();
        let reason_bytes = fs_status.reason.as_deref().unwrap_or("").as_bytes();
        let ban_bytes = self.ban_manager.to_bytes();

        let mut all_checkpoints: BTreeMap<u64, SubjectiveCheckpoint> =
            self.finality_guard.checkpoints().clone();
        for (&h, (hdr, _)) in &self.qc_headers {
            all_checkpoints.entry(h).or_insert(SubjectiveCheckpoint {
                height: h,
                header_hash: hdr.header_hash(),
                state_root: hdr.state_root,
                validator_set_root: hdr.validator_set_root,
            });
        }

        // H-04: Collect per-checkpoint `(epoch, total_minted)` supply anchors so restarts preserve
        // exact 1-of-N supply and epoch monotonicity checks in `FinalityGuard::check_and_lock_header`.
        let mut supply_anchors: BTreeMap<u64, (u64, u64)> = self.checkpoint_supply_anchors.clone();
        for (&h, (hdr, _)) in &self.qc_headers {
            supply_anchors.insert(h, (hdr.epoch, hdr.total_minted));
        }
        for &h in all_checkpoints.keys() {
            if let Some(locked_hdr) = self.finality_guard.locked_header(h) {
                supply_anchors.insert(h, (locked_hdr.epoch, locked_hdr.total_minted));
            }
        }

        let mut qc_encoded: Vec<([u8; 226], Vec<u8>)> = Vec::with_capacity(self.qc_headers.len());
        let mut qc_total_bytes = 0usize;
        for (hdr, qc) in self.qc_headers.values() {
            let hb = hdr.to_bytes();
            let qb = qc.to_bytes();
            qc_total_bytes = qc_total_bytes.saturating_add(226 + 4 + qb.len());
            qc_encoded.push((hb, qb));
        }

        let mut body = Vec::with_capacity(
            128 + self.address_balances.len() * 40
                + self.spent_nullifiers.len() * 32
                + leaf_bytes.len()
                + uss_bytes.len()
                + self.uss_enrolled_accounts.len() * 32
                + fs_status.slashed_equivocators.len() * 8
                + all_checkpoints.len() * 104
                + self.seen_fraud_proof_ids.len() * 32
                + ban_bytes.len()
                + self.registered_accounts.len() * 4
                + self.sender_auth_keys.len() * 44
                + supply_anchors.len() * 24
                + qc_total_bytes
                + 64,
        );
        body.extend_from_slice(b"VP2P_AS6");
        body.extend_from_slice(&self.height.to_le_bytes());
        body.extend_from_slice(&(self.address_balances.len() as u64).to_le_bytes());
        for (addr, &bal) in &self.address_balances {
            body.extend_from_slice(addr.as_bytes());
            body.extend_from_slice(&bal.to_le_bytes());
        }
        body.extend_from_slice(&(self.spent_nullifiers.len() as u64).to_le_bytes());
        for n in &self.spent_nullifiers {
            body.extend_from_slice(n);
        }
        body.extend_from_slice(&(leaf_bytes.len() as u64).to_le_bytes());
        body.extend_from_slice(&leaf_bytes);
        body.extend_from_slice(&(uss_bytes.len() as u64).to_le_bytes());
        body.extend_from_slice(&uss_bytes);
        body.extend_from_slice(&(self.uss_enrolled_accounts.len() as u32).to_le_bytes());
        for acct in &self.uss_enrolled_accounts {
            body.extend_from_slice(acct);
        }
        body.extend_from_slice(&(self.uss_active_slots_count as u64).to_le_bytes());
        body.push(u8::from(fs_status.frozen));
        body.extend_from_slice(&(reason_bytes.len() as u32).to_le_bytes());
        body.extend_from_slice(reason_bytes);
        body.extend_from_slice(&(fs_status.slashed_equivocators.len() as u32).to_le_bytes());
        for &vid in &fs_status.slashed_equivocators {
            body.extend_from_slice(&vid.to_le_bytes());
        }
        body.extend_from_slice(&(all_checkpoints.len() as u32).to_le_bytes());
        for cp in all_checkpoints.values() {
            body.extend_from_slice(&cp.height.to_le_bytes());
            body.extend_from_slice(&cp.header_hash);
            body.extend_from_slice(&cp.state_root);
            body.extend_from_slice(&cp.validator_set_root);
        }
        body.extend_from_slice(&(self.seen_fraud_proof_ids.len() as u32).to_le_bytes());
        for pid in &self.seen_fraud_proof_ids {
            body.extend_from_slice(pid);
        }
        body.extend_from_slice(&(self.fraud_proof_log.len() as u32).to_le_bytes());
        for entry in &self.fraud_proof_log {
            let eb = entry.as_bytes();
            body.extend_from_slice(&(eb.len() as u32).to_le_bytes());
            body.extend_from_slice(eb);
        }
        body.extend_from_slice(&(ban_bytes.len() as u64).to_le_bytes());
        body.extend_from_slice(&ban_bytes);
        body.extend_from_slice(&(self.registered_accounts.len() as u32).to_le_bytes());
        for &acct_id in &self.registered_accounts {
            body.extend_from_slice(&acct_id.to_le_bytes());
        }
        body.extend_from_slice(&(self.sender_auth_keys.len() as u32).to_le_bytes());
        for (&(acct_id, page_id), &(r, s)) in &self.sender_auth_keys {
            body.extend_from_slice(&acct_id.to_le_bytes());
            body.extend_from_slice(&page_id.to_le_bytes());
            body.extend_from_slice(&r.to_le_bytes());
            body.extend_from_slice(&s.to_le_bytes());
        }
        // H-04: Persist checkpoint supply anchors `(height, epoch, total_minted)` and QC headers!
        body.extend_from_slice(&(supply_anchors.len() as u32).to_le_bytes());
        for (&h, &(ep, minted)) in &supply_anchors {
            body.extend_from_slice(&h.to_le_bytes());
            body.extend_from_slice(&ep.to_le_bytes());
            body.extend_from_slice(&minted.to_le_bytes());
        }
        body.extend_from_slice(&(qc_encoded.len() as u32).to_le_bytes());
        for (hb, qb) in &qc_encoded {
            body.extend_from_slice(hb);
            body.extend_from_slice(&(qb.len() as u32).to_le_bytes());
            body.extend_from_slice(qb);
        }
        // Finding 3: Persist cumulative fee counters and configured validator reward addresses so
        // payer/recipient/validator reward balances and fee totals survive close + reopen identically!
        body.extend_from_slice(&self.total_fees_burned.to_le_bytes());
        body.extend_from_slice(&self.total_fees_rewarded.to_le_bytes());
        body.extend_from_slice(&(self.validator_reward_addresses.len() as u32).to_le_bytes());
        for (&vid, addr) in &self.validator_reward_addresses {
            body.extend_from_slice(&vid.to_le_bytes());
            body.extend_from_slice(addr.as_bytes());
        }

        let mac = self.compute_file_mac(b"VRNM_P2P_ADDRSTATE_V6", &body);
        body.extend_from_slice(&mac);

        // Finding 4A: Before advancing `address_state.bin` to a strictly higher height, preserve
        // the prior authenticated snapshot in `address_state.prev.bin` for crash reconciliation.
        let current_path = dir.join("address_state.bin");
        if let Ok(prev_bytes) = fs::read(&current_path)
            && prev_bytes.len() >= 16
            && &prev_bytes[0..7] == b"VP2P_AS"
            && prev_bytes[7] >= b'2'
        {
            let prev_h = u64::from_le_bytes(prev_bytes[8..16].try_into().unwrap());
            if prev_h < self.height {
                let _ = Self::write_atomic_0600_fsync(dir, "address_state.prev.bin", &prev_bytes);
            }
        }
        Self::write_atomic_0600_fsync(dir, "address_state.bin", &body)
    }

    /// Reconstruct Pure-IT USS enrolled accounts and active slot count from serialized
    /// `UssVerifierKeyStore` bytes (fallback for legacy `VP2P_AS2` snapshots, M-22).
    fn extract_uss_accounting_from_bytes(
        uss_bytes: &[u8],
        uss_store: &UssVerifierKeyStore,
    ) -> Result<(BTreeSet<[u8; 32]>, usize), String> {
        if uss_bytes.len() < 24 {
            return Err("truncated uss_verifier_store header".to_string());
        }
        let active_count = u32::from_be_bytes(uss_bytes[16..20].try_into().unwrap()) as usize;
        let burned_count = u32::from_be_bytes(uss_bytes[20..24].try_into().unwrap()) as usize;
        let active_entry_len = 32 + UssVerifierShare::BYTE_LEN;
        let burned_entry_len = 32 + 8;
        let min_len = 24usize
            .checked_add(
                active_count
                    .checked_mul(active_entry_len)
                    .ok_or_else(|| "uss active_count overflow".to_string())?,
            )
            .and_then(|v| {
                v.checked_add(
                    burned_count
                        .checked_mul(burned_entry_len)
                        .ok_or_else(|| "uss burned_count overflow".to_string())
                        .ok()?,
                )
            })
            .ok_or_else(|| "uss store size overflow".to_string())?;
        if uss_bytes.len() < min_len {
            return Err("truncated uss_verifier_store body".to_string());
        }
        let mut enrolled = BTreeSet::new();
        let mut cursor = 24usize;
        for _ in 0..active_count {
            let mut acct = [0u8; 32];
            acct.copy_from_slice(&uss_bytes[cursor..cursor + 32]);
            enrolled.insert(acct);
            cursor += active_entry_len;
        }
        for _ in 0..burned_count {
            let mut acct = [0u8; 32];
            acct.copy_from_slice(&uss_bytes[cursor..cursor + 32]);
            enrolled.insert(acct);
            cursor += burned_entry_len;
        }
        let active_slots: usize = enrolled
            .iter()
            .map(|&acct| uss_store.remaining_slots(acct))
            .sum();
        Ok((enrolled, active_slots.max(active_count)))
    }

    fn load_address_state_bytes(&mut self, bytes: &[u8]) -> Result<u64, String> {
        if bytes.len() < 48 {
            return Err("invalid address_state.bin length".to_string());
        }
        let is_v6 = &bytes[0..8] == b"VP2P_AS6";
        let is_v5 = &bytes[0..8] == b"VP2P_AS5";
        let is_v4 = &bytes[0..8] == b"VP2P_AS4";
        let is_v3 = &bytes[0..8] == b"VP2P_AS3";
        let is_v2 = &bytes[0..8] == b"VP2P_AS2";
        let is_v1 = &bytes[0..8] == b"VP2P_AS1";
        if !is_v6 && !is_v5 && !is_v4 && !is_v3 && !is_v2 && !is_v1 {
            return Err("invalid address_state.bin magic".to_string());
        }
        let split = bytes.len() - 32;
        let payload = &bytes[..split];
        let mut got_mac = [0u8; 32];
        got_mac.copy_from_slice(&bytes[split..]);
        let domain: &[u8] = if is_v6 {
            b"VRNM_P2P_ADDRSTATE_V6"
        } else if is_v5 {
            b"VRNM_P2P_ADDRSTATE_V5"
        } else if is_v4 {
            b"VRNM_P2P_ADDRSTATE_V4"
        } else if is_v3 {
            b"VRNM_P2P_ADDRSTATE_V3"
        } else if is_v2 {
            b"VRNM_P2P_ADDRSTATE_V2"
        } else {
            b"VRNM_P2P_ADDRSTATE_V1"
        };
        let exp_mac = self.compute_file_mac(domain, payload);
        if !crate::safety_finality::ct_eq_32(&exp_mac, &got_mac) {
            return Err("address_state.bin MAC verification failed".to_string());
        }
        let mut off = 8usize;
        let saved_height = if is_v2 || is_v3 || is_v4 || is_v5 || is_v6 {
            if off + 8 > payload.len() {
                return Err("truncated address_state height".to_string());
            }
            let h = u64::from_le_bytes(payload[off..off + 8].try_into().unwrap());
            off += 8;
            h
        } else {
            u64::MAX
        };
        if off + 8 > payload.len() {
            return Err("truncated address count".to_string());
        }
        let addr_cnt = u64::from_le_bytes(payload[off..off + 8].try_into().unwrap()) as usize;
        off += 8;
        let mut new_bals = BTreeMap::new();
        for _ in 0..addr_cnt {
            if off + 40 > payload.len() {
                return Err("truncated address balance entry".to_string());
            }
            let mut ab = [0u8; 32];
            ab.copy_from_slice(&payload[off..off + 32]);
            let bal = u64::from_le_bytes(payload[off + 32..off + 40].try_into().unwrap());
            off += 40;
            new_bals.insert(VernamAddress::from_bytes(ab), bal);
        }
        if off + 8 > payload.len() {
            return Err("truncated nullifier count".to_string());
        }
        let null_cnt = u64::from_le_bytes(payload[off..off + 8].try_into().unwrap()) as usize;
        off += 8;
        let mut new_nulls = BTreeSet::new();
        for _ in 0..null_cnt {
            if off + 32 > payload.len() {
                return Err("truncated nullifier entry".to_string());
            }
            let mut n = [0u8; 32];
            n.copy_from_slice(&payload[off..off + 32]);
            off += 32;
            new_nulls.insert(n);
        }
        let mut new_leaves: Option<SpentLeafRegistry> = None;
        let mut new_uss: Option<UssVerifierKeyStore> = None;
        let mut new_uss_enrolled: BTreeSet<[u8; 32]> = BTreeSet::new();
        let mut new_uss_active_slots: usize = 0;

        let mut restored_frozen = false;
        let mut restored_freeze_reason: Option<String> = None;
        let mut restored_slashed: Vec<u64> = Vec::new();
        let mut restored_checkpoints: Vec<SubjectiveCheckpoint> = Vec::new();
        let mut restored_seen_fraud: BTreeSet<Digest32> = BTreeSet::new();
        let mut restored_fraud_log: Vec<String> = Vec::new();
        let mut restored_ban_bytes: Option<&[u8]> = None;
        let mut restored_registered_accounts: BTreeSet<u32> = BTreeSet::new();
        let mut restored_sender_auth_keys: BTreeMap<(u32, u64), (u128, u128)> = BTreeMap::new();
        let mut restored_fees_burned: u64 = 0;
        let mut restored_fees_rewarded: u64 = 0;
        let mut restored_validator_reward_addrs: BTreeMap<u64, VernamAddress> = BTreeMap::new();

        if is_v2 || is_v3 || is_v4 || is_v5 || is_v6 {
            if off + 8 > payload.len() {
                return Err("truncated spent_leaf_registry length".to_string());
            }
            let leaf_len = u64::from_le_bytes(payload[off..off + 8].try_into().unwrap()) as usize;
            off += 8;
            if off + leaf_len > payload.len() {
                return Err("truncated spent_leaf_registry body".to_string());
            }
            let reg = SpentLeafRegistry::from_bytes(&payload[off..off + leaf_len])
                .map_err(|e| format!("invalid spent_leaf_registry in address_state.bin: {e}"))?;
            off += leaf_len;
            new_leaves = Some(reg);

            if off + 8 > payload.len() {
                return Err("truncated uss_verifier_store length".to_string());
            }
            let uss_len = u64::from_le_bytes(payload[off..off + 8].try_into().unwrap()) as usize;
            off += 8;
            if off + uss_len > payload.len() {
                return Err("truncated uss_verifier_store body".to_string());
            }
            let uss_slice = &payload[off..off + uss_len];
            let uss = UssVerifierKeyStore::from_bytes(uss_slice)
                .map_err(|e| format!("invalid uss_verifier_store in address_state.bin: {e}"))?;
            off += uss_len;

            if is_v2 {
                let (enrolled, active_slots) =
                    Self::extract_uss_accounting_from_bytes(uss_slice, &uss)?;
                new_uss_enrolled = enrolled;
                new_uss_active_slots = active_slots;
            }
            new_uss = Some(uss);
        }

        let mut restored_supply_anchors: BTreeMap<u64, (u64, u64)> = BTreeMap::new();
        let mut restored_qc_headers: BTreeMap<u64, (BlockHeader, QuorumCertificate)> =
            BTreeMap::new();
        if is_v3 || is_v4 || is_v5 || is_v6 {
            let read_u32 = |off: &mut usize| -> Result<u32, String> {
                if *off + 4 > payload.len() {
                    return Err("truncated VP2P_AS3 u32".to_string());
                }
                let v = u32::from_le_bytes(payload[*off..*off + 4].try_into().unwrap());
                *off += 4;
                Ok(v)
            };
            let read_u64 = |off: &mut usize| -> Result<u64, String> {
                if *off + 8 > payload.len() {
                    return Err("truncated VP2P_AS3 u64".to_string());
                }
                let v = u64::from_le_bytes(payload[*off..*off + 8].try_into().unwrap());
                *off += 8;
                Ok(v)
            };

            // M-22: Restore Pure-IT USS enrolled accounts & active slot count.
            let enrolled_cnt = read_u32(&mut off)? as usize;
            if enrolled_cnt > MAX_USS_ENROLLED_ACCOUNTS.saturating_mul(2) {
                return Err("VP2P_AS3 uss_enrolled_accounts exceeds bound".to_string());
            }
            for _ in 0..enrolled_cnt {
                if off + 32 > payload.len() {
                    return Err("truncated VP2P_AS3 uss_enrolled account".to_string());
                }
                let mut acct = [0u8; 32];
                acct.copy_from_slice(&payload[off..off + 32]);
                off += 32;
                new_uss_enrolled.insert(acct);
            }
            let persisted_active_slots = read_u64(&mut off)? as usize;
            let computed_active_slots: usize = new_uss
                .as_ref()
                .map(|uss| {
                    new_uss_enrolled
                        .iter()
                        .map(|&acct| uss.remaining_slots(acct))
                        .sum()
                })
                .unwrap_or(0);
            new_uss_active_slots = computed_active_slots.max(persisted_active_slots);

            // H-28: Restore FinalityGuard freeze status, slashed equivocators, checkpoints,
            // fraud proof dedup/log, and PeerBanManager state.
            if off >= payload.len() {
                return Err("truncated VP2P_AS3 safety_frozen flag".to_string());
            }
            restored_frozen = payload[off] != 0;
            off += 1;
            let reason_len = read_u32(&mut off)? as usize;
            if reason_len > 4_096 || off + reason_len > payload.len() {
                return Err("invalid VP2P_AS3 freeze_reason length".to_string());
            }
            if reason_len > 0 {
                let s = std::str::from_utf8(&payload[off..off + reason_len])
                    .map_err(|_| "invalid UTF-8 in VP2P_AS3 freeze_reason".to_string())?;
                restored_freeze_reason = Some(s.to_string());
                off += reason_len;
            }
            let slashed_cnt = read_u32(&mut off)? as usize;
            if slashed_cnt > 65_536 {
                return Err("VP2P_AS3 slashed_equivocators exceeds bound".to_string());
            }
            for _ in 0..slashed_cnt {
                restored_slashed.push(read_u64(&mut off)?);
            }
            let cp_cnt = read_u32(&mut off)? as usize;
            if cp_cnt > 65_536 {
                return Err("VP2P_AS3 finality_checkpoints exceeds bound".to_string());
            }
            for _ in 0..cp_cnt {
                if off + 104 > payload.len() {
                    return Err("truncated VP2P_AS3 finality checkpoint".to_string());
                }
                let cp_h = u64::from_le_bytes(payload[off..off + 8].try_into().unwrap());
                let mut hdr_hash = [0u8; 32];
                hdr_hash.copy_from_slice(&payload[off + 8..off + 40]);
                let mut st_root = [0u8; 32];
                st_root.copy_from_slice(&payload[off + 40..off + 72]);
                let mut vs_root = [0u8; 32];
                vs_root.copy_from_slice(&payload[off + 72..off + 104]);
                off += 104;
                restored_checkpoints.push(SubjectiveCheckpoint {
                    height: cp_h,
                    header_hash: hdr_hash,
                    state_root: st_root,
                    validator_set_root: vs_root,
                });
            }
            let seen_cnt = read_u32(&mut off)? as usize;
            if seen_cnt > 4_096 {
                return Err("VP2P_AS3 seen_fraud_proof_ids exceeds bound".to_string());
            }
            for _ in 0..seen_cnt {
                if off + 32 > payload.len() {
                    return Err("truncated VP2P_AS3 seen_fraud_proof_id".to_string());
                }
                let mut pid = [0u8; 32];
                pid.copy_from_slice(&payload[off..off + 32]);
                off += 32;
                restored_seen_fraud.insert(pid);
            }
            let log_cnt = read_u32(&mut off)? as usize;
            if log_cnt > 4_096 {
                return Err("VP2P_AS3 fraud_proof_log exceeds bound".to_string());
            }
            for _ in 0..log_cnt {
                let entry_len = read_u32(&mut off)? as usize;
                if entry_len > MAX_HTTP_BODY_BYTES || off + entry_len > payload.len() {
                    return Err("invalid VP2P_AS3 fraud_proof_log entry length".to_string());
                }
                let entry_str = std::str::from_utf8(&payload[off..off + entry_len])
                    .map_err(|_| "invalid UTF-8 in VP2P_AS3 fraud_proof_log".to_string())?
                    .to_string();
                off += entry_len;
                restored_fraud_log.push(entry_str);
            }
            let ban_len = read_u64(&mut off)? as usize;
            if off + ban_len > payload.len() {
                return Err("truncated VP2P_AS3 ban_manager bytes".to_string());
            }
            restored_ban_bytes = Some(&payload[off..off + ban_len]);
            off += ban_len;

            if is_v4 || is_v5 || is_v6 {
                let reg_cnt = read_u32(&mut off)? as usize;
                if reg_cnt > MAX_TOTAL_SENDER_AUTH_KEYS {
                    return Err("VP2P_AS4 registered_accounts exceeds bound".to_string());
                }
                for _ in 0..reg_cnt {
                    restored_registered_accounts.insert(read_u32(&mut off)?);
                }
                let auth_cnt = read_u32(&mut off)? as usize;
                if auth_cnt > MAX_TOTAL_SENDER_AUTH_KEYS {
                    return Err("VP2P_AS4 sender_auth_keys exceeds bound".to_string());
                }
                for _ in 0..auth_cnt {
                    if off + 44 > payload.len() {
                        return Err("truncated VP2P_AS4 sender_auth_key entry".to_string());
                    }
                    let acct_id = u32::from_le_bytes(payload[off..off + 4].try_into().unwrap());
                    let page_id = u64::from_le_bytes(payload[off + 4..off + 12].try_into().unwrap());
                    let r = u128::from_le_bytes(payload[off + 12..off + 28].try_into().unwrap());
                    let s = u128::from_le_bytes(payload[off + 28..off + 44].try_into().unwrap());
                    off += 44;
                    if r == 0 || r >= PRIME_P || s >= PRIME_P {
                        return Err("non-canonical sender_auth_key in VP2P_AS4".to_string());
                    }
                    restored_sender_auth_keys.insert((acct_id, page_id), (r, s));
                    restored_registered_accounts.insert(acct_id);
                }
            }
            if is_v5 || is_v6 {
                let sup_cnt = read_u32(&mut off)? as usize;
                if sup_cnt > 65_536 {
                    return Err("VP2P_AS5 checkpoint_supply_anchors exceeds bound".to_string());
                }
                for _ in 0..sup_cnt {
                    let h = read_u64(&mut off)?;
                    let ep = read_u64(&mut off)?;
                    let minted = read_u64(&mut off)?;
                    restored_supply_anchors.insert(h, (ep, minted));
                }
                let qc_cnt = read_u32(&mut off)? as usize;
                if qc_cnt > 65_536 {
                    return Err("VP2P_AS5 qc_headers exceeds bound".to_string());
                }
                for _ in 0..qc_cnt {
                    if off + 226 > payload.len() {
                        return Err("truncated VP2P_AS5 qc_header entry".to_string());
                    }
                    let hdr = BlockHeader::from_slice(&payload[off..off + 226])
                        .ok_or_else(|| "malformed BlockHeader in VP2P_AS5".to_string())?;
                    off += 226;
                    let qb_len = read_u32(&mut off)? as usize;
                    if qb_len > MAX_HTTP_BODY_BYTES || off + qb_len > payload.len() {
                        return Err("invalid VP2P_AS5 QuorumCertificate length".to_string());
                    }
                    let qc = QuorumCertificate::from_bytes(&payload[off..off + qb_len])
                        .ok_or_else(|| "malformed QuorumCertificate in VP2P_AS5".to_string())?;
                    off += qb_len;
                    restored_supply_anchors.insert(hdr.height, (hdr.epoch, hdr.total_minted));
                    restored_qc_headers.insert(hdr.height, (hdr, qc));
                }
            }
            if is_v6 {
                restored_fees_burned = read_u64(&mut off)?;
                restored_fees_rewarded = read_u64(&mut off)?;
                let rew_cnt = read_u32(&mut off)? as usize;
                if rew_cnt > 65_536 {
                    return Err("VP2P_AS6 validator_reward_addresses exceeds bound".to_string());
                }
                for _ in 0..rew_cnt {
                    if off + 40 > payload.len() {
                        return Err("truncated VP2P_AS6 validator_reward_address entry".to_string());
                    }
                    let vid = u64::from_le_bytes(payload[off..off + 8].try_into().unwrap());
                    let mut ab = [0u8; 32];
                    ab.copy_from_slice(&payload[off + 8..off + 40]);
                    off += 40;
                    restored_validator_reward_addrs.insert(vid, VernamAddress::from_bytes(ab));
                }
            }
        }

        if off != payload.len() {
            return Err("trailing bytes in address_state.bin".to_string());
        }
        // Validate PeerBanManager payload before mutating self (atomic fail-closed load).
        if let Some(ban_slice) = restored_ban_bytes {
            let mut staged_bans = self.ban_manager.clone();
            staged_bans.load_from_bytes(ban_slice)?;
            self.ban_manager = staged_bans;
        }
        self.address_balances = new_bals;
        self.spent_nullifiers = new_nulls;
        if let Some(reg) = new_leaves {
            self.spent_leaf_registry = reg;
        }
        if let Some(uss) = new_uss {
            self.uss_verifier_store = uss;
            self.uss_enrolled_accounts = new_uss_enrolled;
            self.uss_active_slots_count = new_uss_active_slots;
        }
        if is_v5 || is_v6 {
            self.checkpoint_supply_anchors.extend(restored_supply_anchors.clone());
            for (hdr, _) in restored_qc_headers.values() {
                self.seen_qc_full_hashes.insert(hdr.full_header_hash());
            }
            self.qc_headers.extend(restored_qc_headers);
        }
        if is_v6 {
            self.total_fees_burned = restored_fees_burned;
            self.total_fees_rewarded = restored_fees_rewarded;
            for (vid, addr) in restored_validator_reward_addrs {
                self.validator_reward_addresses.entry(vid).or_insert(addr);
            }
        }
        if is_v3 || is_v4 || is_v5 || is_v6 {
            // M-03: Replay persisted `qc_headers` into `self.finality_guard` BEFORE restoring
            // Emergency Safety Freeze so `locked_headers`, `locked_qcs`, and `shard_id` survive
            // restarts (preserving intra-epoch mint ceilings, shard pinning, and equivocation proofs).
            if (is_v5 || is_v6) && !self.qc_headers.is_empty() {
                for (hdr, qc) in self.qc_headers.values() {
                    let _ = self.finality_guard.check_and_lock_header(
                        hdr,
                        qc,
                        &self.validator_auth_registry,
                    );
                }
            }
            for cp in restored_checkpoints {
                if self.finality_guard.locked_header(cp.height).is_some() {
                    continue;
                }
                // H-04: Restore checkpoint WITH `(epoch, total_minted)` supply anchor so restart
                // boundary enforces exact epoch monotonicity and smooth_epoch_reward ceilings!
                if let Some(&(ep, minted)) = restored_supply_anchors.get(&cp.height) {
                    if self
                        .finality_guard
                        .pin_checkpoint_with_supply(cp.clone(), ep, minted)
                        .is_err()
                    {
                        self.finality_guard.restore_locked_checkpoint(cp);
                    }
                } else {
                    self.finality_guard.restore_locked_checkpoint(cp);
                }
            }
            if restored_frozen || !restored_slashed.is_empty() {
                self.finality_guard.restore_safety_freeze(
                    restored_slashed,
                    restored_freeze_reason,
                    restored_frozen,
                );
            }
            self.seen_fraud_proof_ids = restored_seen_fraud;
            self.fraud_proof_log = restored_fraud_log;
        }
        if is_v4 || is_v5 || is_v6 {
            self.registered_accounts.extend(restored_registered_accounts);
            for (k, v) in restored_sender_auth_keys {
                if !self.used_pages.contains(&k) {
                    self.sender_auth_keys.insert(k, v);
                }
            }
        }
        Ok(saved_height)
    }

    /// Atomically persist known peers to `<data_dir>/peers.json` as a single self-authenticating
    /// `VP2PMAC1` file with `0600` perms and parent-dir fsync (`L-20`, `M-19`).
    pub fn persist_peers_json(&self) {
        let _ = self.try_persist_peers_json();
    }

    /// Fallible version of [`Self::persist_peers_json`] propagating I/O errors (`MED-06`, `H-08`, `H-06`).
    /// Only persists `healthy == true` verified outbound/tried peers (NEVER unsolicited inbound
    /// `/p2p/announce` peers or unverified tarpits!).
    pub fn try_persist_peers_json(&self) -> io::Result<()> {
        let Some(ref dir) = self.data_dir else {
            return Ok(());
        };
        let outbound_addrs: BTreeSet<&str> = self
            .mesh_peers
            .outbound_peers()
            .into_iter()
            .map(|m| m.addr.as_str())
            .collect();
        let peers: Vec<PeerInfo> = self
            .peers
            .values()
            .filter(|p| {
                p.healthy
                    && !self.unsolicited_inbound_peers.contains(&p.addr)
                    && (outbound_addrs.contains(p.addr.as_str())
                        || self.mesh_peers.contains_tried(&p.addr))
            })
            .cloned()
            .collect();
        let json = peers_to_json(&peers);
        let env = self.encode_mac_envelope(b"VRNM_P2P_PEERS_V2", json.as_bytes());
        Self::write_atomic_0600_fsync(dir, "peers.json", &env)
    }

    /// Atomically persist finalized blocks to `<data_dir>/blocks.json` as a single
    /// self-authenticating `VP2PMAC1` file with `0600` perms and parent-dir fsync (`L-20`, `M-19`).
    pub fn persist_blocks_json(&self) {
        let _ = self.try_persist_blocks_json();
    }

    /// Fallible version of [`Self::persist_blocks_json`] propagating I/O errors (`MED-06`).
    pub fn try_persist_blocks_json(&self) -> io::Result<()> {
        let Some(ref dir) = self.data_dir else {
            return Ok(());
        };
        let json = blocks_to_json(&self.blocks);
        let env = self.encode_mac_envelope(b"VRNM_P2P_BLOCKS_V2", json.as_bytes());
        Self::write_atomic_0600_fsync(dir, "blocks.json", &env)
    }

    /// Check if `addr` is currently isolated by the deterministic partition blocklist.
    pub fn is_partition_blocked(&self, addr: &str) -> bool {
        if self.partition_blocked_peers.is_empty() {
            return false;
        }
        if self.partition_blocked_peers.contains(addr) {
            return true;
        }
        if let Ok(norm) = normalize_addr(addr) {
            return self.partition_blocked_peers.contains(&norm);
        }
        false
    }

    /// Verify a certified `(BlockHeader, QuorumCertificate)` via `FinalityGuard` before accepting
    /// the accompanying `P2pBlock` (certified QC block sync). Enforces full header-to-block binding
    /// (`height`, `proposer_id`, `tx_root`, `prev_header_hash`), rejects `height == 0` (`M-1`),
    /// stages `finality_guard` atomically with `apply_remote_block_inner` (`C-2`), and records
    /// `qc_headers` ONLY when `outcome == ApplyBlockOutcome::Accepted` (M-24).
    pub fn certify_and_accept_qc_block(
        &mut self,
        block: P2pBlock,
        header: BlockHeader,
        qc: QuorumCertificate,
    ) -> Result<bool, String> {
        self.certify_and_accept_qc_block_inner(block, header, qc, None)
    }

    /// Hardened variant supplying external `PqSignerKey` committee votes for strict
    /// `LiveKernelConsensusMode::HardenedCommittee` DurableKernel commits (`C-2`).
    pub fn certify_and_accept_qc_block_with_kernel_votes(
        &mut self,
        block: P2pBlock,
        header: BlockHeader,
        qc: QuorumCertificate,
        kernel_votes: &[vernam_primitives::proof_tokens::QuorumVoteInput],
    ) -> Result<bool, String> {
        self.certify_and_accept_qc_block_inner(block, header, qc, Some(kernel_votes))
    }

    fn certify_and_accept_qc_block_inner(
        &mut self,
        mut block: P2pBlock,
        header: BlockHeader,
        qc: QuorumCertificate,
        kernel_votes: Option<&[vernam_primitives::proof_tokens::QuorumVoteInput]>,
    ) -> Result<bool, String> {
        // M-1: Reject height == 0 upfront before any height arithmetic.
        if header.height == 0 || block.height == 0 {
            return Err("M-1: QC header height and block height must be >= 1".to_string());
        }
        if header.height != block.height {
            return Err(format!(
                "QC header height {} != block height {}",
                header.height, block.height
            ));
        }
        if header.proposer_id != block.proposer_id {
            return Err(format!(
                "M-24: QC header proposer_id {} != block proposer_id {}",
                header.proposer_id, block.proposer_id
            ));
        }
        let expected_tx_root = block.compute_tx_root();
        if !crate::safety_finality::ct_eq_32(&header.tx_root, &expected_tx_root) {
            return Err(
                "M-24: QC header tx_root does not match canonical P2pBlock transaction root"
                    .to_string(),
            );
        }
        // HIGH-3(1): Deduplicate QC blocks strictly on `full_header_hash()` (which binds `view`,
        // `proposer_id`, and `timestamp_secs`), NEVER on truncated `header_hash()[0..16]`, so
        // conflicting same-view headers with different metadata are NEVER dropped as duplicates!
        let full_hdr_hash = header.full_header_hash();
        let canonical_tag_hex = hex_encode(&header.header_hash()[0..16]);
        if self.seen_qc_full_hashes.contains(&full_hdr_hash) {
            return Ok(false);
        }
        let canonical_prev_hex = hex_encode(&header.prev_header_hash[0..16]);
        block.block_tag_hex = canonical_tag_hex;
        block.prev_tag_hex = canonical_prev_hex;

        // H-19: Short-circuit BEFORE `check_and_lock_header` when this node is ALREADY frozen so
        // Pass 3 catch-up sync NEVER misclassifies a local Emergency Safety Freeze as peer QC
        // forgery and self-bans honest sync peers!
        if self.is_safety_or_kernel_frozen() {
            return Err("local safety freeze active: refusing QC block certification".to_string());
        }

        // C-2 & HIGH-3(2)/(3): Stage FinalityGuard verification BEFORE parent-link rejection so
        // diverging-branch conflicting QCs at `H >= 2` ALWAYS hit FinalityGuard Step 3 equivocation
        // extraction! Also, if a conflicting QC at an already-locked height fails quorum strictly
        // because an already-slashed signer reduced unslashed count, still run
        // `extract_equivocation_proofs` so remaining Byzantine co-signers are slashed and Emergency
        // Safety Freeze latches!
        let mut staged_fg = self.finality_guard.clone();
        if let Err(e) =
            staged_fg.check_and_lock_header(&header, &qc, &self.validator_auth_registry)
        {
            if let Some((locked_hdr, locked_qc)) = self.qc_headers.get(&header.height) {
                let extra_proofs = crate::safety_finality::extract_equivocation_proofs(
                    locked_hdr,
                    locked_qc,
                    &header,
                    &qc,
                    &self.validator_auth_registry,
                );
                for ep in extra_proofs {
                    let _ = staged_fg.submit_fraud_proof(
                        FraudProof::Equivocation(ep),
                        &self.validator_auth_registry,
                    );
                }
            }
            if staged_fg.is_safety_frozen()
                || staged_fg.slashed_equivocators().len()
                    > self.finality_guard.slashed_equivocators().len()
            {
                self.finality_guard = staged_fg;
                if self.finality_guard.is_safety_frozen()
                    && let Some(ref mut dk) = self.durable_kernel
                {
                    if let Err(freeze_err) =
                        dk.latch_safety_freeze("FinalityGuard Emergency Safety Freeze")
                    {
                        self.push_event(format!(
                            "CRITICAL: DurableKernel latch_safety_freeze failed: {freeze_err}"
                        ));
                    }
                }
                self.persist_address_state();
            }
            return Err(format!("QC finality verification failed: {e}"));
        }

        // M-24 parent-link & height-contiguity checks (deferred strictly AFTER FinalityGuard
        // equivocation extraction so diverging conflicting QCs at locked heights are caught first!).
        if header.height == 1 {
            if !crate::safety_finality::ct_eq_32(&header.prev_header_hash, &[0u8; 32]) {
                return Err(
                    "M-24: height-1 QC header prev_header_hash must equal genesis zero hash"
                        .to_string(),
                );
            }
        } else if let Some(parent_height) = header.height.checked_sub(1) {
            let parent_hash_opt = self
                .finality_guard
                .locked_header(parent_height)
                .map(|h| h.header_hash())
                .or_else(|| {
                    self.qc_headers
                        .get(&parent_height)
                        .map(|(h, _)| h.header_hash())
                })
                .or_else(|| {
                    self.finality_guard
                        .checkpoints()
                        .get(&parent_height)
                        .map(|cp| cp.header_hash)
                });
            if let Some(expected_parent_hash) = parent_hash_opt
                && !crate::safety_finality::ct_eq_32(
                    &header.prev_header_hash,
                    &expected_parent_hash,
                )
            {
                return Err(format!(
                    "M-24: QC header prev_header_hash at height {} does not match parent header hash",
                    header.height
                ));
            }
        }
        if block.height != self.height + 1 && block.height > self.height {
            return Err(format!(
                "M-24: cannot certify future height {} before syncing parent height {}",
                block.height, self.height
            ));
        }

        // H-18: Stage `finality_guard`, `checkpoint_supply_anchors`, and `qc_headers` into `self`
        // BEFORE `apply_remote_block_inner` persists `blocks.json` and `address_state.bin` so the
        // checked `try_persist_address_state()` inside `apply_remote_block_inner` commits ALL QC
        // locks, supply anchors, and QC headers atomically with `blocks.json` and propagates any
        // I/O failure with full RAM + disk rollback!
        let hdr_height = header.height;
        let prev_fg = std::mem::replace(&mut self.finality_guard, staged_fg);
        let prev_anchor = self
            .checkpoint_supply_anchors
            .insert(hdr_height, (header.epoch, header.total_minted));
        let prev_qc = self.qc_headers.insert(hdr_height, (header.clone(), qc.clone()));
        let apply_res = self
            .apply_remote_block_inner(block, None, None, Some((&header, &qc, kernel_votes)))
            .map_err(TxReject::into_string);
        match apply_res {
            Ok(ApplyBlockOutcome::Accepted) => {
                self.seen_qc_full_hashes.insert(full_hdr_hash);
                Ok(true)
            }
            Ok(_) => {
                self.finality_guard = prev_fg;
                match prev_anchor {
                    Some(a) => {
                        self.checkpoint_supply_anchors.insert(hdr_height, a);
                    }
                    None => {
                        self.checkpoint_supply_anchors.remove(&hdr_height);
                    }
                }
                match prev_qc {
                    Some(q) => {
                        self.qc_headers.insert(hdr_height, q);
                    }
                    None => {
                        self.qc_headers.remove(&hdr_height);
                    }
                }
                Ok(false)
            }
            Err(e) => {
                self.finality_guard = prev_fg;
                match prev_anchor {
                    Some(a) => {
                        self.checkpoint_supply_anchors.insert(hdr_height, a);
                    }
                    None => {
                        self.checkpoint_supply_anchors.remove(&hdr_height);
                    }
                }
                match prev_qc {
                    Some(q) => {
                        self.qc_headers.insert(hdr_height, q);
                    }
                    None => {
                        self.qc_headers.remove(&hdr_height);
                    }
                }
                // Re-persist rolled-back `address_state.bin` so disk never retains rolled-back QC state.
                let _ = self.try_persist_address_state();
                Err(e)
            }
        }
    }

    /// Borrow this node's active private [`BlockSealKey`].
    pub fn seal_key(&self) -> &BlockSealKey {
        &self.seal_key
    }

    /// Register a pairwise Carter-Wegman block authentication key for a specific remote peer address.
    pub fn register_pairwise_peer_key(
        &mut self,
        peer_addr: &str,
        key: BlockSealKey,
    ) -> Result<(), String> {
        let norm = normalize_addr(peer_addr)?;
        let (host, _) = parse_host_port(&norm)?;
        reject_ssrf_literal_host(&host)?;
        self.pairwise_peer_keys.insert(norm, key);
        Ok(())
    }

    /// Register a pairwise Carter-Wegman key explicitly bound to `validator_id` so authenticated
    /// pairwise `/p2p/handshake` dial-back populates `verified_peer_validators` without burning
    /// any consensus WOTS+ leaves (`H-20`).
    pub fn register_pairwise_peer_key_for_validator(
        &mut self,
        peer_addr: &str,
        validator_id: u64,
        key: BlockSealKey,
    ) -> Result<(), String> {
        let norm = normalize_addr(peer_addr)?;
        let (host, _) = parse_host_port(&norm)?;
        reject_ssrf_literal_host(&host)?;
        self.pairwise_peer_keys.insert(norm.clone(), key);
        self.pairwise_peer_validators.insert(norm, validator_id);
        Ok(())
    }

    /// Register one-time Carter-Wegman sender authentication keys `(page_id, r, s)` for `account_id`.
    ///
    /// Rejects `TREASURY_ACCOUNT_ID`, out-of-field `(r, s)` values, duplicate/overwriting keys,
    /// and already-consumed `page_id`s.
    pub fn register_sender_auth_keys(
        &mut self,
        account_id: u32,
        keys: &[(u64, u128, u128)],
    ) -> Result<usize, String> {
        if account_id == TREASURY_ACCOUNT_ID {
            return Err("cannot register external sender auth keys for treasury account".to_string());
        }
        if keys.is_empty() {
            return Err("register_sender_auth_keys requires at least one key".to_string());
        }
        if keys.len() > MAX_REGISTER_KEYS_PER_CALL {
            return Err(format!(
                "too many keys in single registration (max {MAX_REGISTER_KEYS_PER_CALL})"
            ));
        }
        if self.sender_auth_keys.len().saturating_add(keys.len()) > MAX_TOTAL_SENDER_AUTH_KEYS {
            return Err(format!(
                "sender auth key registry full (max {MAX_TOTAL_SENDER_AUTH_KEYS})"
            ));
        }

        // Pre-validate all entries atomically before inserting any.
        let mut batch_pages = BTreeSet::new();
        for &(page_id, r, s) in keys {
            if r == 0 || r >= PRIME_P {
                return Err(format!(
                    "invalid sender auth key for page_id={page_id}: r must be in (0, PRIME_P)"
                ));
            }
            if s >= PRIME_P {
                return Err(format!(
                    "invalid sender auth key for page_id={page_id}: s must be in [0, PRIME_P)"
                ));
            }
            if !batch_pages.insert(page_id) {
                return Err(format!(
                    "duplicate page_id={page_id} in registration batch"
                ));
            }
            if self.used_pages.contains(&(account_id, page_id)) {
                return Err(format!(
                    "cannot re-register already-consumed (account_id={account_id}, page_id={page_id})"
                ));
            }
            if self.sender_auth_keys.contains_key(&(account_id, page_id)) {
                return Err(format!(
                    "auth key already registered for (account_id={account_id}, page_id={page_id})"
                ));
            }
        }

        for &(page_id, r, s) in keys {
            self.sender_auth_keys.insert((account_id, page_id), (r, s));
        }
        self.registered_accounts.insert(account_id);
        Ok(keys.len())
    }

    /// Generate and register `count` fresh OS-random one-time sender auth keys `(page_id, r, s)`
    /// for `account_id`, starting at `start_page_id`.
    pub fn generate_and_register_sender_auth_keys(
        &mut self,
        account_id: u32,
        start_page_id: u64,
        count: usize,
    ) -> Result<Vec<(u64, u128, u128)>, String> {
        if count == 0 || count > MAX_REGISTER_KEYS_PER_CALL {
            return Err(format!(
                "key count must be in 1..={MAX_REGISTER_KEYS_PER_CALL}"
            ));
        }
        let mut generated = Vec::with_capacity(count);
        for i in 0..count {
            let page_id = start_page_id
                .checked_add(i as u64)
                .ok_or_else(|| "page_id overflow during auth key generation".to_string())?;
            let r = loop {
                let candidate = random_field_elem();
                if candidate != 0 {
                    break candidate;
                }
            };
            let s = random_field_elem();
            generated.push((page_id, r, s));
        }
        self.register_sender_auth_keys(account_id, &generated)?;
        Ok(generated)
    }

    /// Append a message into the capped `recent_events` ring buffer.
    pub fn push_event(&mut self, msg: String) {
        if self.recent_events.len() >= MAX_RECENT_EVENTS {
            self.recent_events.remove(0);
        }
        self.recent_events.push(msg);
    }

    /// Return this node's own [`PeerInfo`] descriptor.
    pub fn self_peer_info(&self) -> PeerInfo {
        PeerInfo {
            node_id: self.config.node_id,
            addr: self.config.advertise_addr.clone(),
            height: self.height,
            pop_score: self.pop_score,
            qber: self.last_qber,
            last_seen_secs: now_secs(),
            healthy: true,
        }
    }

    /// Check if `node_id` or `addr` refers to this node itself.
    pub fn is_self(&self, node_id: Option<u64>, addr: &str) -> bool {
        if let Some(id) = node_id {
            if id == self.config.node_id {
                return true;
            }
        }
        if let Ok(norm) = normalize_addr(addr) {
            if let Ok(self_norm) = normalize_addr(&self.config.advertise_addr) {
                if norm == self_norm {
                    return true;
                }
            }
            if norm == self.local_addr.to_string() {
                return true;
            }
        }
        false
    }

    /// Register or update a peer in the local peer table (ignoring self, SSRF targets, and malformed addresses).
    /// Caps the peer table at `MAX_PEERS` (64) and enforces per-`/24` IPv4 (and `/48` IPv6) subnet
    /// diversity (`MAX_PEERS_PER_SUBNET = 4`, exempting loopback) to prevent eclipse attacks.
    /// Returns `Ok(true)` if a brand-new peer was added, `Ok(false)` if updated or self-ignored.
    pub fn upsert_peer(&mut self, mut info: PeerInfo) -> Result<bool, String> {
        let norm_addr = normalize_addr(&info.addr)?;
        let (host, _) = parse_host_port(&norm_addr)?;
        // H-22 & H-31: Block RFC1918/CGNAT/ULA/loopback literals AND resolve DNS hostnames
        // BEFORE subnet/ban admission checks in hardened mode (`!self.allow_dev_faucet`).
        let hardened = !self.allow_dev_faucet;
        reject_ssrf_literal_host_with_policy(&host, hardened)?;
        let resolved_ip = self
            .peer_resolved_ips
            .get(&norm_addr)
            .copied()
            .or_else(|| cached_or_literal_peer_ip(&norm_addr));
        if hardened && host.parse::<IpAddr>().is_err() {
            // M-15 & H-29: Check permanently stored or cached pre-resolved IP inside the lock
            // (NEVER execute blocking DNS while holding the global state Mutex!).
            match resolved_ip {
                Some(ip) => {
                    if is_ssrf_blocked_ip_with_policy(ip, true) {
                        return Err(format!(
                            "SSRF protection: resolved IP {ip} for '{norm_addr}' is forbidden"
                        ));
                    }
                }
                None => {
                    return Err(format!(
                        "hardened mode requires pre-resolved IP for DNS peer '{norm_addr}'"
                    ));
                }
            }
        }
        let now = now_secs();
        if self.ban_manager.is_banned_with_ip(&norm_addr, resolved_ip, now) {
            return Err(format!("peer {norm_addr} is banned due to prior misbehavior"));
        }
        if self.is_self(Some(info.node_id), &norm_addr) {
            return Ok(false);
        }
        info.addr = norm_addr.clone();
        if info.last_seen_secs == 0 {
            info.last_seen_secs = now;
        }
        if !info.qber.is_finite() || info.qber < 0.0 {
            info.qber = 0.0;
        }
        let is_new = !self.peers.contains_key(&norm_addr);
        let allow_loopback = self.allow_dev_faucet;
        if is_new {
            // Eclipse-attack defense (H-29): compute subnet keys using each active peer's
            // permanently stored `resolved_ip` so peer_ip_cache TTL/eviction never bypasses caps!
            if let Some(subnet) = peer_subnet_key_with_ip(&norm_addr, resolved_ip, allow_loopback) {
                let same_subnet_count = self
                    .peers
                    .keys()
                    .filter(|k| {
                        peer_subnet_key_with_ip(
                            k,
                            self.peer_resolved_ips.get(*k).copied(),
                            allow_loopback,
                        )
                        .as_ref()
                            == Some(&subnet)
                    })
                    .count();
                if same_subnet_count >= MAX_PEERS_PER_SUBNET {
                    let stale_in_subnet = self
                        .peers
                        .iter()
                        .filter(|(k, p)| {
                            !p.healthy
                                && peer_subnet_key_with_ip(
                                    k,
                                    self.peer_resolved_ips.get(*k).copied(),
                                    allow_loopback,
                                )
                                .as_ref()
                                    == Some(&subnet)
                        })
                        .min_by_key(|(_, p)| p.last_seen_secs)
                        .map(|(k, _)| k.clone());
                    if let Some(evict_key) = stale_in_subnet {
                        // H-32 / M-15: Evict ONLY this single stale unverified peer and prune sidecar sets.
                        self.peers.remove(&evict_key);
                        self.peer_resolved_ips.remove(&evict_key);
                        self.verified_peer_validators.remove(&evict_key);
                        self.verified_handshake_peers.remove(&evict_key);
                        self.unsolicited_inbound_peers.remove(&evict_key);
                        self.reloaded_peers.remove(&evict_key);
                        self.mesh_peers.remove_unverified_addr(&evict_key);
                    } else {
                        return Err(format!(
                            "eclipse protection: per-subnet peer cap ({MAX_PEERS_PER_SUBNET}) reached"
                        ));
                    }
                }
            }
            if self.peers.len() >= MAX_PEERS {
                // Try evicting the stalest unhealthy peer before rejecting new peers.
                let stale_unhealthy = self
                    .peers
                    .iter()
                    .filter(|(_, p)| !p.healthy)
                    .min_by_key(|(_, p)| p.last_seen_secs)
                    .map(|(k, _)| k.clone());
                if let Some(evict_key) = stale_unhealthy {
                    // H-32 / M-15: Evict ONLY this single stale unverified peer and prune sidecar sets.
                    self.peers.remove(&evict_key);
                    self.peer_resolved_ips.remove(&evict_key);
                    self.verified_peer_validators.remove(&evict_key);
                    self.verified_handshake_peers.remove(&evict_key);
                    self.unsolicited_inbound_peers.remove(&evict_key);
                    self.reloaded_peers.remove(&evict_key);
                    self.mesh_peers.remove_unverified_addr(&evict_key);
                } else {
                    return Err(format!("peer table full (max {MAX_PEERS} peers)"));
                }
            }
        }
        let peer_nid = derive_node_id(b"vernam-p2p-node", info.node_id);
        // H-22, H-29 & H-17: Enforce AntiEclipsePeerTable NewTable subnet/ban admission rules with
        // stored resolved_ip, and remove any evicted unverified address from `peer_resolved_ips`.
        let (_, evicted_addr) = self.mesh_peers.insert_unverified_returning_evicted(
            MeshPeer {
                node_id: peer_nid,
                addr: norm_addr.clone(),
                resolved_ip,
                validator_id: Some(info.node_id),
                verified_height: 0,
                verified_tip_hash: [0u8; 32],
                last_seen_secs: now,
                dialback_verified: false,
                is_anchor: false,
            },
            &self.ban_manager,
            now,
        )?;
        if let Some(evicted) = evicted_addr
            && !self.peers.contains_key(&evicted)
            && !self.mesh_peers.contains_addr(&evicted)
        {
            self.peer_resolved_ips.remove(&evicted);
            self.unsolicited_inbound_peers.remove(&evicted);
            self.verified_handshake_peers.remove(&evicted);
            self.reloaded_peers.remove(&evicted);
        }
        if let Some(ip) = resolved_ip {
            self.peer_resolved_ips.insert(norm_addr.clone(), ip);
        }
        // H-2 & H-36: Never allow third-party gossip/PEX to overwrite `height`, `node_id`,
        // `pop_score`, `qber`, `last_seen_secs`, or `healthy` on an already-known peer!
        if !is_new {
            return Ok(false);
        }
        // H-1: In hardened mode, never accept `healthy = true` without a verified cryptographic handshake.
        if self.hardened_mode && !self.verified_handshake_peers.contains(&norm_addr) {
            info.healthy = false;
        }
        self.peers.insert(norm_addr.clone(), info);
        self.push_event(format!("PEER DISCOVERED: {norm_addr}"));
        Ok(true)
    }

    /// Update an existing peer's liveness/height telemetry ONLY when learned directly from that
    /// peer itself (never third-party gossip/PEX), and NEVER overwrite `node_id` on an already
    /// handshake-verified or healthy peer (`H-2`).
    fn upsert_peer_from_direct(&mut self, mut info: PeerInfo) -> Result<bool, String> {
        let norm_addr = normalize_addr(&info.addr)?;
        if let Some(existing) = self.peers.get_mut(&norm_addr) {
            existing.height = info.height;
            existing.pop_score = info.pop_score;
            existing.qber = info.qber;
            existing.last_seen_secs = now_secs();
            if !self.verified_peer_validators.contains_key(&norm_addr) && !existing.healthy {
                existing.node_id = info.node_id;
            }
            return Ok(false);
        }
        info.healthy = false;
        self.upsert_peer(info)
    }

    /// H-08 & H-09: Admit an unsolicited `POST /p2p/announce` candidate STRICTLY into
    /// `AntiEclipsePeerTable::new_table` (NEVER into active `self.peers` or `peers.json`) until
    /// outbound handshake dial-back succeeds! Checks ALL resolved IPs against SSRF and ban policies.
    pub fn register_unverified_announce_candidate(
        &mut self,
        info: PeerInfo,
        all_resolved_ips: &[IpAddr],
    ) -> Result<bool, String> {
        let norm_addr = normalize_addr(&info.addr)?;
        let (host, _) = parse_host_port(&norm_addr)?;
        let hardened = !self.allow_dev_faucet;
        reject_ssrf_literal_host_with_policy(&host, hardened)?;
        if self.is_self(Some(info.node_id), &norm_addr) {
            return Ok(false);
        }
        // H-33: Never allow unauthenticated /p2p/announce to overwrite an already-active peer.
        if self.peers.contains_key(&norm_addr) {
            return Ok(false);
        }
        let now = now_secs();
        let candidate_ips: Vec<IpAddr> = if !all_resolved_ips.is_empty() {
            all_resolved_ips.iter().copied().map(canonicalize_ip).collect()
        } else if let Some(ip) = self
            .peer_resolved_ips
            .get(&norm_addr)
            .copied()
            .or_else(|| cached_or_literal_peer_ip(&norm_addr))
        {
            vec![canonicalize_ip(ip)]
        } else {
            Vec::new()
        };
        if hardened && host.parse::<IpAddr>().is_err() && candidate_ips.is_empty() {
            return Err(format!(
                "hardened mode requires pre-resolved IP for DNS peer '{norm_addr}'"
            ));
        }
        // H-09: Reject if ANY resolved IP violates SSRF or active IP/subnet ban policies!
        for &ip in &candidate_ips {
            if is_ssrf_blocked_ip_with_policy(ip, hardened) {
                return Err(format!(
                    "SSRF protection: resolved IP {ip} for '{norm_addr}' is forbidden"
                ));
            }
            if self.ban_manager.is_banned_with_ip(&norm_addr, Some(ip), now) {
                return Err(format!("peer {norm_addr} ({ip}) is banned due to prior misbehavior"));
            }
        }
        let pinned_ip = candidate_ips.first().copied();
        if self.ban_manager.is_banned_with_ip(&norm_addr, pinned_ip, now) {
            return Err(format!("peer {norm_addr} is banned due to prior misbehavior"));
        }
        // H-33: Do not overwrite an already-queued candidate in new_table either.
        if self.mesh_peers.contains_new(&norm_addr) {
            return Ok(false);
        }
        let peer_nid = derive_node_id(b"vernam-p2p-node", info.node_id);
        let (inserted, evicted_addr) = self.mesh_peers.insert_unverified_returning_evicted(
            MeshPeer {
                node_id: peer_nid,
                addr: norm_addr.clone(),
                resolved_ip: pinned_ip,
                validator_id: Some(info.node_id),
                verified_height: info.height,
                verified_tip_hash: [0u8; 32],
                last_seen_secs: now,
                dialback_verified: false,
                is_anchor: false,
            },
            &self.ban_manager,
            now,
        )?;
        // H-17 / M-15: Immediately remove any evicted `new_table` key from `peer_resolved_ips`,
        // `unsolicited_inbound_peers`, and `verified_handshake_peers` so unauthenticated floods
        // can NEVER leak memory unboundedly!
        if let Some(evicted) = evicted_addr
            && !self.peers.contains_key(&evicted)
            && !self.mesh_peers.contains_addr(&evicted)
        {
            self.peer_resolved_ips.remove(&evicted);
            self.unsolicited_inbound_peers.remove(&evicted);
            self.verified_handshake_peers.remove(&evicted);
            self.reloaded_peers.remove(&evicted);
        }
        if inserted {
            self.unsolicited_inbound_peers.insert(norm_addr.clone());
            if let Some(ip) = pinned_ip {
                self.peer_resolved_ips.insert(norm_addr, ip);
            }
        }
        if self.peer_resolved_ips.len() > MAX_PEERS * 6
            || self.unsolicited_inbound_peers.len() > MAX_PEERS * 6
            || self.verified_handshake_peers.len() > MAX_PEERS * 6
        {
            self.prune_peer_resolved_ips();
        }
        Ok(inserted)
    }

    /// Register a peer candidate actively discovered via Pass 2b PEX (`GET /p2p/peers`) from a
    /// verified outbound peer: still routed through bounded `new_table` (anti-eclipse), and ONLY
    /// omits `unsolicited_inbound_peers` tagging for genuinely NEW candidates (never laundering an
    /// already-tagged unsolicited inbound peer into outbound slots, `HIGH-2`, `H-05`).
    pub fn register_pex_candidate(&mut self, peer: PeerInfo) -> Result<bool, String> {
        let norm_opt = normalize_addr(&peer.addr).ok();
        let was_unsolicited = norm_opt
            .as_deref()
            .is_some_and(|n| self.unsolicited_inbound_peers.contains(n));
        let inserted = self.register_unverified_announce_candidate(peer, &[])?;
        if inserted
            && !was_unsolicited
            && let Some(norm) = norm_opt
        {
            self.unsolicited_inbound_peers.remove(&norm);
        }
        Ok(inserted)
    }

    /// Record a misbehavior offense against `addr`, attributing strikes/bans to the actual
    /// connected IP (`connected_ip`) when supplied (defeating multi-A-record honest-validator
    /// framing, `H-09`), and evicting the peer once the ban threshold (`>= 100`) is reached.
    pub fn record_peer_offense_with_connected_ip(
        &mut self,
        addr: &str,
        connected_ip: Option<IpAddr>,
        reason: BanReason,
    ) -> bool {
        let Ok(norm) = normalize_addr(addr) else {
            return false;
        };
        let now = now_secs();
        let effective_ip = connected_ip
            .map(canonicalize_ip)
            .or_else(|| self.peer_resolved_ips.get(&norm).copied());
        let banned = self
            .ban_manager
            .record_offense_with_ip(&norm, effective_ip, reason, now);
        if banned {
            self.peers.remove(&norm);
            self.peer_resolved_ips.remove(&norm);
            self.peer_consecutive_failures.remove(&norm);
            self.verified_peer_validators.remove(&norm);
            self.verified_handshake_peers.remove(&norm);
            self.unsolicited_inbound_peers.remove(&norm);
            self.reloaded_peers.remove(&norm);
            // M-03 & L-11: Pass `effective_ip` so alias/subnet eviction catches DNS peers that
            // drifted to a different IP at ban time, while only evicting same-`/24` or `/48`
            // neighbors once `SUBNET_BAN_STRIKE_THRESHOLD` (4 distinct banned peers) is reached.
            self.mesh_peers
                .evict_banned_with_manager_and_ip(&norm, effective_ip, &self.ban_manager, now);
            self.prune_peer_resolved_ips();
            self.push_event(format!("PEER BANNED ({reason:?}): {norm}"));
            self.persist_peers_json();
        }
        // H-28: Durably persist updated ban scores / active peer & subnet bans across restarts.
        self.persist_address_state();
        banned
    }

    /// Record a misbehavior offense against `addr`, evicting it from the active peer table
    /// immediately once the ban threshold (`>= 100`) is reached.
    pub fn record_peer_offense(&mut self, addr: &str, reason: BanReason) -> bool {
        self.record_peer_offense_with_connected_ip(addr, None, reason)
    }

    /// H-08: Record an outbound failure against `addr`; immediately discard unverified `new_table`
    /// candidates and prune persistently unreachable non-seed, non-anchor peers after 3 failures.
    fn record_peer_unreachable(&mut self, addr: &str) {
        let Ok(norm) = normalize_addr(addr) else {
            return;
        };
        let is_seed = self
            .config
            .seeds
            .iter()
            .any(|s| normalize_addr(s).ok().as_deref() == Some(norm.as_str()));
        let is_anchor = self.mesh_peers.is_tried_anchor(&norm);
        if self.mesh_peers.contains_new(&norm) && !self.peers.contains_key(&norm) {
            self.mesh_peers.remove_unverified_addr(&norm);
            self.peer_resolved_ips.remove(&norm);
            self.unsolicited_inbound_peers.remove(&norm);
            self.verified_handshake_peers.remove(&norm);
            self.reloaded_peers.remove(&norm);
            return;
        }
        if let Some(p) = self.peers.get_mut(&norm) {
            p.healthy = false;
        }
        let fails = self
            .peer_consecutive_failures
            .entry(norm.clone())
            .or_insert(0);
        *fails = fails.saturating_add(1);
        if *fails >= 3 && !is_seed && !is_anchor {
            self.peers.remove(&norm);
            self.peer_resolved_ips.remove(&norm);
            self.peer_consecutive_failures.remove(&norm);
            self.verified_peer_validators.remove(&norm);
            self.verified_handshake_peers.remove(&norm);
            self.unsolicited_inbound_peers.remove(&norm);
            self.reloaded_peers.remove(&norm);
            // HIGH-2: Evict dead peers from `outbound`, `inbound`, `new_table`, and `tried` so
            // 12 dead addresses can NEVER permanently wedge all outbound slots and halt gossip!
            self.mesh_peers.remove_unreachable(&norm);
        }
    }

    /// Mark an existing peer healthy or unhealthy after an outbound network attempt.
    ///
    /// HIGH-11, H-1 & HIGH-2: Promotion to `healthy = true` is strictly gated on:
    /// 1. In `hardened_mode`, a prior verified cryptographic `/p2p/handshake` record in
    ///    `self.verified_handshake_peers` (blocking unauthenticated `/p2p/announce` promotion!), and
    /// 2. `AntiEclipsePeerTable::admit_inbound(...)` for unsolicited `/p2p/announce` peers (so
    ///    unsolicited announces NEVER monopolize the 12 `outbound` slots!) OR
    ///    `promote_verified_dialback(...)` + `connect_outbound(...)` for operator seeds/outbound
    ///    peers (pinning operator seeds as anchors!).
    pub fn set_peer_health(&mut self, addr: &str, healthy: bool) {
        if let Ok(norm) = normalize_addr(addr) {
            let now = now_secs();
            let resolved_ip = self
                .peer_resolved_ips
                .get(&norm)
                .copied()
                .or_else(|| cached_or_literal_peer_ip(&norm));
            if !healthy {
                if let Some(p) = self.peers.get_mut(&norm) {
                    p.healthy = false;
                }
                return;
            }
            if self.hardened_mode && !self.verified_handshake_peers.contains(&norm) {
                if let Some(p) = self.peers.get_mut(&norm) {
                    p.healthy = false;
                }
                return;
            }
            let Some(nid_num) = self.peers.get(&norm).map(|p| p.node_id) else {
                return;
            };
            let is_seed = self
                .config
                .seeds
                .iter()
                .any(|s| normalize_addr(s).ok().as_deref() == Some(norm.as_str()));
            let is_unsolicited_inbound = !is_seed && self.unsolicited_inbound_peers.contains(&norm);
            let norm_copy = norm.clone();
            let mesh_peer = MeshPeer {
                node_id: derive_node_id(b"vernam-p2p-node", nid_num),
                addr: norm,
                resolved_ip,
                validator_id: self.verified_peer_validators.get(&norm_copy).copied(),
                verified_height: 0,
                verified_tip_hash: [0u8; 32],
                last_seen_secs: now,
                dialback_verified: true,
                is_anchor: is_seed,
            };
            if is_unsolicited_inbound {
                // HIGH-2: Route unsolicited `/p2p/announce` peers STRICTLY into `inbound` slots so
                // an attacker flooding 12 announcements can NEVER monopolize `outbound` slots!
                let admit_res =
                    self.mesh_peers
                        .admit_inbound(mesh_peer, &self.ban_manager, now);
                if admit_res.is_ok() {
                    if let Some(p) = self.peers.get_mut(&norm_copy) {
                        p.healthy = true;
                        p.last_seen_secs = now;
                    }
                    self.peer_consecutive_failures.remove(&norm_copy);
                } else if let Some(p) = self.peers.get_mut(&norm_copy) {
                    p.healthy = false;
                }
                return;
            }
            if is_seed {
                self.mesh_peers.pin_anchor(mesh_peer.clone());
            }
            let promote_res = self.mesh_peers.promote_verified_dialback(
                mesh_peer,
                &self.ban_manager,
                now,
            );
            if promote_res.is_ok() {
                if let Some(p) = self.peers.get_mut(&norm_copy) {
                    p.healthy = true;
                    p.last_seen_secs = now;
                }
                self.peer_consecutive_failures.remove(&norm_copy);
                let _ = self.mesh_peers.connect_outbound(&norm_copy);
            } else if let Some(p) = self.peers.get_mut(&norm_copy) {
                // HIGH-11: AntiEclipsePeerTable rejected promotion (e.g. /16 cap exceeded).
                p.healthy = false;
            }
        }
    }

    /// Return this node + anti-eclipse-verified healthy peers (for `GET /p2p/peers` and `POST /p2p/announce`).
    pub fn advertised_peers(&self) -> Vec<PeerInfo> {
        let mut list = Vec::with_capacity(1 + self.peers.len());
        list.push(self.self_peer_info());
        let outbound_addrs: BTreeSet<&str> = self
            .mesh_peers
            .outbound_peers()
            .into_iter()
            .map(|m| m.addr.as_str())
            .collect();
        for p in self.peers.values() {
            if p.healthy && (outbound_addrs.is_empty() || outbound_addrs.contains(p.addr.as_str())) {
                list.push(p.clone());
            }
        }
        list
    }

    /// Count of known healthy remote peers (excluding self).
    pub fn healthy_peer_count(&self) -> usize {
        self.peers.values().filter(|p| p.healthy).count()
    }

    /// Return addresses of all known healthy remote peers.
    pub fn healthy_peer_addrs(&self) -> Vec<String> {
        self.peers
            .values()
            .filter(|p| p.healthy)
            .map(|p| p.addr.clone())
            .collect()
    }

    /// Query the current balance of `account_id` (`0` if never credited).
    pub fn balance_of(&self, account_id: u32) -> u64 {
        self.balances.get(&account_id).copied().unwrap_or(0)
    }

    /// Return finalized blocks starting at height `from_height` (inclusive), paginated up to `limit`
    /// (clamped to `1..=MAX_BLOCKS_PER_PAGE`).
    pub fn blocks_from_paginated(&self, from_height: u64, limit: usize) -> Vec<P2pBlock> {
        let start = from_height.max(1);
        let cap = limit.clamp(1, MAX_BLOCKS_PER_PAGE);
        self.blocks
            .iter()
            .filter(|b| b.height >= start)
            .take(cap)
            .cloned()
            .collect()
    }

    /// Return finalized blocks starting at height `from_height` (inclusive), capped at `MAX_BLOCKS_PER_PAGE`.
    pub fn blocks_from(&self, from_height: u64) -> Vec<P2pBlock> {
        self.blocks_from_paginated(from_height, MAX_BLOCKS_PER_PAGE)
    }

    /// Validate ledger invariants (amount > 0, no self-transfer, no replay, no overdraft,
    /// faucet cap within `MAX_SUPPLY`) for a batch of transactions atomically, returning
    /// `(next_balances, next_pages, next_faucet_minted)`.
    fn validate_ledger_txs(
        &self,
        txs: &[P2pTx],
    ) -> Result<(BTreeMap<u32, u64>, BTreeSet<(u32, u64)>, u64), TxReject> {
        if txs.is_empty() {
            return Err(TxReject::BadRequest(
                "block must contain at least one transaction".to_string(),
            ));
        }

        let mut next_balances = self.balances.clone();
        let mut next_pages = self.used_pages.clone();
        let mut next_faucet_minted = self.total_faucet_minted;
        let faucet_hard_cap = TREASURY_INITIAL_BALANCE.min(MAX_SUPPLY);

        for tx in txs {
            if tx.amount == 0 {
                return Err(TxReject::BadRequest(
                    "transaction amount must be > 0".to_string(),
                ));
            }
            if tx.sender == tx.recipient {
                return Err(TxReject::BadRequest("self-transfer forbidden".to_string()));
            }
            if next_pages.contains(&(tx.sender, tx.page_id)) {
                return Err(TxReject::Unauthorized(format!(
                    "replay detected: (sender={}, page_id={}) already consumed",
                    tx.sender, tx.page_id
                )));
            }
            if tx.sender == TREASURY_ACCOUNT_ID {
                if tx.amount > MAX_P2P_FAUCET_PER_REQUEST {
                    return Err(TxReject::BadRequest(format!(
                        "faucet amount {} exceeds per-request cap {}",
                        tx.amount, MAX_P2P_FAUCET_PER_REQUEST
                    )));
                }
                next_faucet_minted = next_faucet_minted
                    .checked_add(tx.amount)
                    .filter(|&tot| tot <= faucet_hard_cap)
                    .ok_or_else(|| {
                        TxReject::BadRequest(format!(
                            "faucet hard supply cap ({faucet_hard_cap} <= MAX_SUPPLY) exceeded"
                        ))
                    })?;
            }
            let sender_bal = next_balances.get(&tx.sender).copied().unwrap_or(0);
            if sender_bal < tx.amount {
                return Err(TxReject::BadRequest(format!(
                    "insufficient balance (overdraft): account {} has {}, needs {}",
                    tx.sender, sender_bal, tx.amount
                )));
            }
            let recip_bal = next_balances.get(&tx.recipient).copied().unwrap_or(0);
            let new_recip = recip_bal
                .checked_add(tx.amount)
                .ok_or_else(|| TxReject::BadRequest("recipient balance overflow".to_string()))?;

            next_balances.insert(tx.sender, sender_bal - tx.amount);
            next_balances.insert(tx.recipient, new_recip);
            next_pages.insert((tx.sender, tx.page_id));
        }

        Ok((next_balances, next_pages, next_faucet_minted))
    }

    /// Burn and volatile-zeroize a one-time sender auth key from `self.sender_auth_keys`.
    fn burn_sender_auth_key(&mut self, sender: u32, page_id: u64) {
        if let Some((mut r, mut s)) = self.sender_auth_keys.remove(&(sender, page_id)) {
            zeroize_u128(&mut r);
            zeroize_u128(&mut s);
        }
    }

    /// Verify a non-treasury transaction's mandatory Carter-Wegman `auth_tag` in constant time
    /// against `self.sender_auth_keys[(tx.sender, tx.page_id)]` without burning yet.
    fn verify_user_tx_auth(&self, tx: &P2pTx) -> Result<(), TxReject> {
        if self.used_pages.contains(&(tx.sender, tx.page_id)) {
            return Err(TxReject::Unauthorized(format!(
                "replay detected: one-time auth key for (sender={}, page_id={}) already burned",
                tx.sender, tx.page_id
            )));
        }
        let Some(&(r, s)) = self.sender_auth_keys.get(&(tx.sender, tx.page_id)) else {
            return Err(TxReject::Unauthorized(format!(
                "unregistered or burned sender auth key for (sender={}, page_id={})",
                tx.sender, tx.page_id
            )));
        };
        let expected = compute_p2p_tx_auth_tag(
            tx.sender,
            tx.recipient,
            tx.amount,
            tx.nonce,
            tx.page_id,
            r,
            s,
        );
        if !ct_eq_16(&tx.auth_tag, &expected) {
            return Err(TxReject::Unauthorized(format!(
                "invalid Carter-Wegman sender auth_tag for (sender={}, page_id={})",
                tx.sender, tx.page_id
            )));
        }
        Ok(())
    }

    /// Verify sender auth, burn and durably persist the one-time key immediately, validate ledger
    /// invariants, commit Ring 2 `DurableKernel` checkpoint, and seal a local block (dev/non-QC
    /// mode only; hardened / committee nodes with `>= 4` validator keys require `2f+1` BFT QCs,
    /// `HIGH-05`, `CRIT-01`, `MED-06`).
    fn commit_local_tx_typed(&mut self, tx: P2pTx) -> Result<P2pBlock, TxReject> {
        // L-06 & CRIT-01: Enforce Emergency Safety Freeze and Ring 2 DurableKernel freeze!
        if self.is_safety_or_kernel_frozen() {
            return Err(TxReject::Forbidden(
                "node is in Emergency Safety Freeze: refusing local transaction commit".to_string(),
            ));
        }
        // HIGH-05: Forbid single-node unilateral block finalization when BFT committee QC is required!
        if self.requires_bft_qc() {
            return Err(TxReject::Forbidden(
                "HIGH-05: hardened/committee P2P node forbids unilateral single-node block finalization; submit a >= quorum BFT QC-certified block via certify_and_accept_qc_block"
                    .to_string(),
            ));
        }
        if tx.sender == TREASURY_ACCOUNT_ID {
            return Err(TxReject::Unauthorized(
                "external /p2p/tx cannot spend treasury account".to_string(),
            ));
        }

        // 1. Constant-time CW-MAC verification of mandatory sender auth_tag.
        self.verify_user_tx_auth(&tx)?;

        // 2. Burn the one-time key immediately once a valid CW-MAC tag has been revealed
        //    AND durably persist the burn BEFORE ledger validation so a failed tx (e.g.,
        //    insufficient balance) can NEVER resurrect the burned (r, s) key on restart (MED-06)!
        self.burn_sender_auth_key(tx.sender, tx.page_id);
        self.try_persist_address_state().map_err(|e| {
            TxReject::InternalError(format!("failed to persist burned CW-MAC key: {e}"))
        })?;

        // 3. Validate ledger balances and replay protection.
        let (next_balances, next_pages, next_faucet_minted) =
            self.validate_ledger_txs(std::slice::from_ref(&tx))?;
        let new_height = self.height + 1;
        let block = P2pBlock::seal(
            new_height,
            self.config.node_id,
            &self.tip_tag,
            now_secs(),
            vec![tx.clone()],
            &self.seal_key,
        );
        let new_tip = hex_decode_16(&block.block_tag_hex)
            .ok_or_else(|| TxReject::InternalError("invalid freshly sealed block tag".into()))?;

        // M-02: Compute post-block circulating supply and run read-only DurableKernel preflight
        // BEFORE mutating RAM or writing disk, then persist blocks.json + address_state.bin, and
        // commit DurableKernel LAST (rolling back RAM/disk if kernel commit fails) so DurableKernel
        // always checks post-block supply and NEVER advances ahead of disk on I/O failure!
        let post_supply = next_balances
            .iter()
            .filter(|&(&id, _)| id != TREASURY_ACCOUNT_ID)
            .fold(0u64, |acc, (_, &v)| acc.saturating_add(v))
            .saturating_add(
                self.address_balances
                    .values()
                    .fold(0u64, |acc, &v| acc.saturating_add(v)),
            );
        self.check_durable_kernel_preflight(post_supply, None, false, false)?;

        // Finding 4A: Commit authoritative DurableKernel FIRST before mutating RAM or writing
        // outer `blocks.json` / `address_state.bin` so outer height can NEVER advance ahead of Ring 0!
        self.commit_durable_kernel_checkpoint_with_supply(post_supply)?;

        self.balances = next_balances;
        self.total_faucet_minted = next_faucet_minted;
        self.used_pages = next_pages;
        self.height = new_height;
        self.tip_tag = new_tip;
        self.tx_count += block.txs.len() as u64;
        self.pop_score += 10;
        self.seen_block_tags.insert(block.block_tag_hex.clone());
        self.blocks.push(block.clone());

        self.try_persist_blocks_json()
            .map_err(|e| TxReject::InternalError(format!("failed to persist blocks.json: {e}")))?;
        self.try_persist_address_state().map_err(|e| {
            TxReject::InternalError(format!("failed to persist address_state.bin: {e}"))
        })?;

        self.push_event(format!(
            "COMMIT Block #{}: {} -> {} ({} VRNM, page={})",
            block.height, tx.sender, tx.recipient, tx.amount, tx.page_id
        ));
        Ok(block)
    }

    /// Commit a locally submitted authenticated transaction into a new finalized block sealed with
    /// this node's private Carter-Wegman [`BlockSealKey`] over `F_(2^127 - 1)`.
    pub fn commit_local_tx(&mut self, tx: P2pTx) -> Result<P2pBlock, String> {
        self.commit_local_tx_typed(tx).map_err(TxReject::into_string)
    }

    /// Credit `account_id` from [`TREASURY_ACCOUNT_ID`] (`u32::MAX`) by committing a real
    /// P2P block ready to be gossiped across the entire mesh.
    ///
    /// Strictly enforces both `MAX_P2P_FAUCET_PER_REQUEST` and the cumulative hard cap
    /// (`TREASURY_INITIAL_BALANCE <= MAX_SUPPLY`) so unlimited minting is impossible.
    pub fn commit_faucet(&mut self, account_id: u32, amount: u64) -> Result<P2pBlock, String> {
        if self.is_safety_or_kernel_frozen() {
            return Err(
                "node is in Emergency Safety Freeze: refusing faucet block commit".to_string(),
            );
        }
        if self.requires_bft_qc() {
            return Err(
                "HIGH-05: faucet unilateral block commit forbidden when BFT QC is required"
                    .to_string(),
            );
        }
        if account_id == TREASURY_ACCOUNT_ID {
            return Err("cannot faucet into treasury account".to_string());
        }
        if amount == 0 {
            return Err("faucet amount must be > 0".to_string());
        }
        if amount > MAX_P2P_FAUCET_PER_REQUEST {
            return Err(format!(
                "faucet amount {amount} exceeds per-request cap {MAX_P2P_FAUCET_PER_REQUEST}"
            ));
        }
        let faucet_hard_cap = TREASURY_INITIAL_BALANCE.min(MAX_SUPPLY);
        if self
            .total_faucet_minted
            .checked_add(amount)
            .is_none_or(|tot| tot > faucet_hard_cap)
        {
            return Err(format!(
                "faucet hard supply cap ({faucet_hard_cap} <= MAX_SUPPLY) exceeded"
            ));
        }

        // Encode node_id in upper 32 bits of treasury page_id so concurrent faucets on
        // distinct nodes never collide on (TREASURY_ACCOUNT_ID, page_id).
        // Derive a strictly unique per-tx (r, s) pair so consecutive treasury txs never reuse CW keys!
        let seq = self.faucet_seq;
        let page_id = ((self.config.node_id & 0xFFFF_FFFF) << 32) | (seq & 0xFFFF_FFFF);
        let (tx_r, tx_s) = self.seal_key.derive_treasury_tx_key(page_id, seq);
        let tx = P2pTx::new_authenticated(
            TREASURY_ACCOUNT_ID,
            account_id,
            amount,
            page_id,
            seq,
            tx_r,
            tx_s,
        );
        let (next_balances, next_pages, next_faucet_minted) = self
            .validate_ledger_txs(std::slice::from_ref(&tx))
            .map_err(TxReject::into_string)?;

        // M-02: Preflight DurableKernel with post-faucet circulating supply BEFORE mutating RAM/disk!
        let post_supply = next_balances
            .iter()
            .filter(|&(&id, _)| id != TREASURY_ACCOUNT_ID)
            .fold(0u64, |acc, (_, &v)| acc.saturating_add(v))
            .saturating_add(
                self.address_balances
                    .values()
                    .fold(0u64, |acc, &v| acc.saturating_add(v)),
            );
        self.check_durable_kernel_preflight(post_supply, None, false, false)
            .map_err(TxReject::into_string)?;

        let new_height = self.height + 1;
        let block = P2pBlock::seal(
            new_height,
            self.config.node_id,
            &self.tip_tag,
            now_secs(),
            vec![tx.clone()],
            &self.seal_key,
        );
        let new_tip = hex_decode_16(&block.block_tag_hex)
            .ok_or_else(|| "invalid freshly sealed faucet block tag".to_string())?;

        // Finding 4A: Commit authoritative DurableKernel FIRST before mutating RAM or writing disk!
        self.commit_durable_kernel_checkpoint_with_supply(post_supply)
            .map_err(TxReject::into_string)?;

        self.balances = next_balances;
        self.total_faucet_minted = next_faucet_minted;
        self.used_pages = next_pages;
        self.faucet_seq += 1;
        self.height = new_height;
        self.tip_tag = new_tip;
        self.tx_count += block.txs.len() as u64;
        self.pop_score += 10;
        self.seen_block_tags.insert(block.block_tag_hex.clone());
        self.blocks.push(block.clone());

        self.try_persist_blocks_json()
            .map_err(|e| format!("failed to persist blocks.json: {e}"))?;

        self.push_event(format!(
            "COMMIT Block #{}: FAUCET -> {} ({} VRNM, page={})",
            block.height, tx.recipient, tx.amount, tx.page_id
        ));
        Ok(block)
    }

    /// Validate and atomically apply an incoming gossiped or catch-up-synced block,
    /// enforcing mandatory BFT QC certification whenever `requires_bft_qc()` is active (`HIGH-05`).
    fn apply_remote_block_with_peer_auth(
        &mut self,
        block: P2pBlock,
        peer_addr_hdr: Option<&str>,
        peer_mac_hdr: Option<&str>,
    ) -> Result<ApplyBlockOutcome, TxReject> {
        self.apply_remote_block_inner(block, peer_addr_hdr, peer_mac_hdr, None)
    }

    fn apply_remote_block_inner(
        &mut self,
        block: P2pBlock,
        peer_addr_hdr: Option<&str>,
        peer_mac_hdr: Option<&str>,
        qc_proof: Option<(
            &BlockHeader,
            &QuorumCertificate,
            Option<&[vernam_primitives::proof_tokens::QuorumVoteInput]>,
        )>,
    ) -> Result<ApplyBlockOutcome, TxReject> {
        let qc_certified = qc_proof.is_some();
        if self.is_safety_or_kernel_frozen() {
            return Err(TxReject::Forbidden(
                "node is in Emergency Safety Freeze after verified equivocation/fraud proof"
                    .to_string(),
            ));
        }
        // HIGH-05: When hardened or explicit BFT committee (>= 4 validator keys) is active,
        // symmetric-seal / single-peer MAC alone is strictly FORBIDDEN! Blocks MUST pass
        // `certify_and_accept_qc_block` with >= quorum verified validator QC signatures!
        if !qc_certified && self.requires_bft_qc() {
            return Err(TxReject::Forbidden(
                "HIGH-05: hardened/committee P2P node rejects uncertified block without >= quorum verified validator QC signatures"
                    .to_string(),
            ));
        }
        if let Some(raw_peer) = peer_addr_hdr
            && let Ok(norm) = normalize_addr(raw_peer)
        {
            // M-13: Pass resolved IP into ban check so DNS-rebinding aliases to banned IPs/subnets are caught.
            let peer_ip = self
                .peer_resolved_ips
                .get(&norm)
                .copied()
                .or_else(|| cached_or_literal_peer_ip(&norm));
            if self.ban_manager.is_banned_with_ip(&norm, peer_ip, now_secs()) {
                return Err(TxReject::Forbidden(format!("peer {norm} is banned")));
            }
        }
        if self.seen_block_tags.contains(&block.block_tag_hex) {
            return Ok(ApplyBlockOutcome::Duplicate);
        }

        if block.height == 0 {
            return Err(TxReject::BadRequest("invalid block height 0".to_string()));
        }

        // C-29 & C-2: Always verify block authentication FIRST (BEFORE checking conflicting heights
        // or recording any peer ban offense). When `qc_certified == true`, the block has ALREADY
        // been authenticated by >= 2f+1 asymmetric committee signatures in `QuorumCertificate`
        // bound to `header.tx_root == block.compute_tx_root()`, so a shared symmetric `BlockSealKey`
        // or `pairwise_peer_keys` entry is NOT required!
        let prev_tag = hex_decode_16(&block.prev_tag_hex)
            .ok_or_else(|| TxReject::BadRequest("invalid 16-byte hex 'prev_tag'".to_string()))?;
        let claimed_block_tag = hex_decode_16(&block.block_tag_hex)
            .ok_or_else(|| TxReject::Unauthorized("invalid 16-byte hex 'block_tag'".to_string()))?;

        // C-18: Track the cryptographically verified sender address (`Option<String>`) instead of
        // a boolean + untrusted `peer_addr_hdr` so a malicious peer holding one pairwise key can
        // NEVER frame and ban an honest validator or `/24` subnet via a spoofed `X-VRNM-Peer-Addr`!
        let verified_sender_addr: Option<String> = if qc_certified {
            None
        } else if let Some(mac_hex) = peer_mac_hdr {
            let raw_peer_addr = peer_addr_hdr.ok_or_else(|| {
                TxReject::Unauthorized(
                    "missing X-VRNM-Peer-Addr header for pairwise block MAC".to_string(),
                )
            })?;
            let norm_peer = normalize_addr(raw_peer_addr)
                .map_err(|e| TxReject::Unauthorized(format!("invalid X-VRNM-Peer-Addr: {e}")))?;
            let pairwise_key = self.pairwise_peer_keys.get(&norm_peer).ok_or_else(|| {
                TxReject::Unauthorized(format!(
                    "no pairwise Carter-Wegman key registered for peer {norm_peer}"
                ))
            })?;
            let claimed_mac = hex_decode_16(mac_hex).ok_or_else(|| {
                TxReject::Unauthorized("invalid 32-hex X-VRNM-Peer-Mac header".to_string())
            })?;
            let expected_mac = compute_pairwise_block_mac(
                block.height,
                block.proposer_id,
                &prev_tag,
                &claimed_block_tag,
                block.timestamp_secs,
                &block.txs,
                &block.signed_txs,
                pairwise_key,
            );
            if !ct_eq_16(&claimed_mac, &expected_mac) {
                return Err(TxReject::Unauthorized(format!(
                    "invalid pairwise Carter-Wegman block MAC at height {} from {}",
                    block.height, norm_peer
                )));
            }
            Some(norm_peer)
        } else if block.verify_tag(&self.seal_key).is_ok() {
            None
        } else {
            // M-01: Check ALL candidate peers matching `proposer_id` (preferring cryptographically
            // verified validator IDs first) whose pairwise key actually verifies `block.verify_tag`,
            // so a rogue peer claiming an honest validator's `node_id` can NEVER shadow its key!
            let matching_proposer = self.pairwise_peer_keys.iter().find_map(|(addr, pk)| {
                let id_matches = self
                    .verified_peer_validators
                    .get(addr)
                    .copied()
                    .map(|vid| vid == block.proposer_id)
                    .unwrap_or_else(|| {
                        self.peers
                            .get(addr)
                            .is_some_and(|p| p.node_id == block.proposer_id)
                    });
                if id_matches && block.verify_tag(pk).is_ok() {
                    Some(addr.clone())
                } else {
                    None
                }
            });
            match matching_proposer {
                Some(proposer_addr) => {
                    // C-18: If X-VRNM-Peer-Addr was provided, verify it matches the authenticated
                    // proposer_key peer BEFORE accepting or attributing any offense!
                    if let Some(raw_peer) = peer_addr_hdr {
                        let norm_hdr = normalize_addr(raw_peer).map_err(|e| {
                            TxReject::Unauthorized(format!("invalid X-VRNM-Peer-Addr: {e}"))
                        })?;
                        if norm_hdr != proposer_addr {
                            return Err(TxReject::Unauthorized(format!(
                                "C-18: X-VRNM-Peer-Addr '{norm_hdr}' does not match authenticated block proposer '{proposer_addr}'"
                            )));
                        }
                    }
                    Some(proposer_addr)
                }
                None => {
                    return Err(TxReject::Unauthorized(format!(
                        "invalid Carter-Wegman block tag at height {}: untrusted or mismatched BlockSealKey",
                        block.height
                    )));
                }
            }
        };

        // C-29: Safe height lookup (never index `self.blocks[height - 1]` which panics on OOB!).
        if block.height <= self.height {
            if let Some(existing) = self.blocks.iter().find(|b| b.height == block.height) {
                let existing_tag = existing.block_tag_hex.clone();
                if existing_tag == block.block_tag_hex {
                    self.seen_block_tags.insert(block.block_tag_hex);
                    return Ok(ApplyBlockOutcome::Duplicate);
                }
                // C-18: ONLY ban the cryptographically verified sender address (NEVER raw peer_addr_hdr)!
                if let Some(ref verified_addr) = verified_sender_addr {
                    self.record_peer_offense(verified_addr, BanReason::Equivocation);
                }
                return Err(TxReject::BadRequest(format!(
                    "conflicting block at height {} (local tag {}, incoming tag {})",
                    block.height, existing_tag, block.block_tag_hex
                )));
            }
            return Ok(ApplyBlockOutcome::Duplicate);
        }

        if block.height > self.height + 1 {
            return Ok(ApplyBlockOutcome::NeedSync {
                local_height: self.height,
                incoming_height: block.height,
            });
        }

        // Verify chain linkage (`prev_tag == local tip_tag`).
        let expected_prev = hex_encode(&self.tip_tag);
        if block.prev_tag_hex != expected_prev {
            return Err(TxReject::BadRequest(format!(
                "prev_tag mismatch at height {}: expected {}, got {}",
                block.height, expected_prev, block.prev_tag_hex
            )));
        }

        // Verify mandatory sender Carter-Wegman auth_tag for EVERY tx in the block before mutating state.
        let mut batch_user_keys: BTreeSet<(u32, u64)> = BTreeSet::new();
        for tx in &block.txs {
            if tx.sender == TREASURY_ACCOUNT_ID {
                // L-05: Hardened mainnet nodes forbid treasury faucet transactions completely.
                if !self.allow_dev_faucet {
                    return Err(TxReject::Unauthorized(
                        "treasury faucet transactions are forbidden on hardened nodes".to_string(),
                    ));
                }
                if verified_sender_addr.is_none() {
                    let (tx_r, tx_s) = self.seal_key.derive_treasury_tx_key(tx.page_id, tx.nonce);
                    let expected = compute_p2p_tx_auth_tag(
                        tx.sender,
                        tx.recipient,
                        tx.amount,
                        tx.nonce,
                        tx.page_id,
                        tx_r,
                        tx_s,
                    );
                    if !ct_eq_16(&tx.auth_tag, &expected) {
                        return Err(TxReject::Unauthorized(
                            "invalid Carter-Wegman treasury auth_tag in block".to_string(),
                        ));
                    }
                }
            } else {
                if !batch_user_keys.insert((tx.sender, tx.page_id)) {
                    return Err(TxReject::Unauthorized(format!(
                        "replay detected within block: duplicate (sender={}, page_id={})",
                        tx.sender, tx.page_id
                    )));
                }
                self.verify_user_tx_auth(tx)?;
            }
        }

        // H-25: Allow valid SignedTx-only blocks (`txs.is_empty() && !signed_txs.is_empty()`).
        if block.txs.is_empty() && block.signed_txs.is_empty() {
            return Err(TxReject::BadRequest(
                "block must contain at least one transaction".to_string(),
            ));
        }

        // Validate all legacy ledger transactions atomically before mutating state.
        let (next_balances, next_pages, next_faucet_minted) = if block.txs.is_empty() {
            (
                self.balances.clone(),
                self.used_pages.clone(),
                self.total_faucet_minted,
            )
        } else {
            self.validate_ledger_txs(&block.txs)?
        };

        // HIGH-14 & Finding 3: Stage ALL `SignedTx` mutations (including spendable validator
        // fee-reward crediting for `block.proposer_id`) on isolated clones BEFORE reconciliation,
        // DurableKernel commit, and disk persistence so failed commits NEVER mutate state!
        let staged_signed = if !block.signed_txs.is_empty() {
            Some(self.stage_signed_tx_list(&block.signed_txs, block.proposer_id)?)
        } else {
            None
        };

        // Finding 2: Compute exact deterministic post-state commitments (`state_root`,
        // `nullifier_root`, `circulating_supply`, `total_burned`) from the locally staged
        // transition and require EXACT equality with the certified BFT header BEFORE committing
        // to DurableKernel or advancing finality!
        let (post_state_root, post_nullifier_root, post_supply, post_total_burned) =
            match staged_signed {
                Some((ref sb, ref sn, _, _, sburn, srew, _)) => (
                    compute_p2p_state_root(&next_balances, sb, sburn, srew),
                    compute_p2p_nullifier_root(sn),
                    compute_p2p_circulating_supply(&next_balances, sb),
                    sburn,
                ),
                None => (
                    compute_p2p_state_root(
                        &next_balances,
                        &self.address_balances,
                        self.total_fees_burned,
                        self.total_fees_rewarded,
                    ),
                    compute_p2p_nullifier_root(&self.spent_nullifiers),
                    compute_p2p_circulating_supply(&next_balances, &self.address_balances),
                    self.total_fees_burned,
                ),
            };
        let reconciled_qc = if let Some((hdr, _, _)) = qc_proof {
            hdr.verify_reconciled_execution(
                &post_state_root,
                &post_nullifier_root,
                post_supply,
                post_total_burned,
            )
            .map_err(|e| {
                TxReject::BadRequest(format!("QC header execution reconciliation failed: {e}"))
            })?;
            Some(crate::storage::ReconciledQcExecution {
                state_root: post_state_root,
                nullifier_root: post_nullifier_root,
                circulating_supply: post_supply,
                total_burned: post_total_burned,
                total_minted: post_supply.saturating_add(post_total_burned),
            })
        } else {
            None
        };

        let preflight_epoch = qc_proof.map(|(hdr, _, _)| hdr.epoch);
        let has_kernel_votes = qc_proof.and_then(|(_, _, kv)| kv).is_some();
        self.check_durable_kernel_preflight(
            post_supply,
            preflight_epoch,
            qc_proof.is_some(),
            has_kernel_votes,
        )?;

        // Finding 4A: Commit authoritative Ring 0 `DurableKernel` FIRST before mutating RAM or
        // persisting outer `blocks.json` / `address_state.bin` so a crash or kernel rejection can
        // NEVER leave outer height ahead of Ring 0!
        if let Some((hdr, qc, kernel_votes)) = qc_proof {
            let rec = reconciled_qc.as_ref().ok_or_else(|| {
                TxReject::InternalError("missing reconciled QC execution commitment".into())
            })?;
            self.commit_durable_kernel_qc_checkpoint(hdr, qc, rec, kernel_votes)?;
        } else {
            self.commit_durable_kernel_checkpoint_with_supply(post_supply)?;
        }

        // Kernel commit succeeded atomically: now apply staged RAM state and persist outer files.
        self.balances = next_balances;
        self.total_faucet_minted = next_faucet_minted;
        self.used_pages = next_pages;
        if let Some((sb, sn, sl, su, sburn, srew, suss_cnt)) = staged_signed {
            self.address_balances = sb;
            self.spent_nullifiers = sn;
            self.spent_leaf_registry = sl;
            self.uss_verifier_store = su;
            self.total_fees_burned = sburn;
            self.total_fees_rewarded = srew;
            self.uss_active_slots_count = suss_cnt;
        }

        // H-3: Remove consumed one-time sender auth keys BEFORE calling `try_persist_address_state()`
        // so persisted `address_state.bin` NEVER contains spent keys that would resurrect on restart!
        let mut removed_user_keys: Vec<((u32, u64), (u128, u128))> =
            Vec::with_capacity(batch_user_keys.len());
        for key_id in &batch_user_keys {
            if let Some(pair) = self.sender_auth_keys.remove(key_id) {
                removed_user_keys.push((*key_id, pair));
            }
        }

        self.height = block.height;
        self.tip_tag = claimed_block_tag;
        self.tx_count += (block.txs.len() + block.signed_txs.len()) as u64;
        self.pop_score += 5;
        self.seen_block_tags.insert(block.block_tag_hex.clone());
        self.blocks.push(block.clone());

        self.try_persist_blocks_json()
            .map_err(|e| TxReject::InternalError(format!("failed to persist blocks.json: {e}")))?;
        self.try_persist_address_state().map_err(|e| {
            TxReject::InternalError(format!("failed to persist address_state.bin: {e}"))
        })?;

        // H-3: Volatile-zeroize the removed one-time sender auth keys now that persistence succeeded.
        for (_, (ref mut r, ref mut s)) in removed_user_keys {
            zeroize_u128(r);
            zeroize_u128(s);
        }

        self.push_event(format!(
            "APPLY Block #{} from node {} ({} tx(s), tag={}..)",
            block.height,
            block.proposer_id,
            block.txs.len() + block.signed_txs.len(),
            &block.block_tag_hex[..12]
        ));

        Ok(ApplyBlockOutcome::Accepted)
    }

    /// Validate and atomically apply an incoming gossiped or catch-up-synced block.
    #[cfg(test)]
    fn apply_remote_block(&mut self, block: P2pBlock) -> Result<ApplyBlockOutcome, String> {
        self.apply_remote_block_with_peer_auth(block, None, None)
            .map_err(TxReject::into_string)
    }

    /// Serialize `GET /health` payload.
    pub fn health_json(&self) -> String {
        format!(
            "{{\"status\":\"ok\",\"version\":\"4.1.0\",\"node_id\":{},\"network\":\"vernam-vrnm-p2p\",\"height\":{},\"peers\":{}}}",
            self.config.node_id,
            self.height,
            self.healthy_peer_count()
        )
    }

    /// Serialize `GET /healthz` Kubernetes/load-balancer liveness probe payload (`Part B`).
    pub fn healthz_json(&self) -> String {
        format!(
            "{{\"status\":\"alive\",\"version\":\"{}\"}}",
            env!("CARGO_PKG_VERSION")
        )
    }

    /// Build `(ready, json_body)` for `GET /ready` readiness probe (`Part B`).
    /// Returns `(true, ...)` ONLY when `!safety_frozen && !boot_sync_pending`.
    pub fn ready_json(&self) -> (bool, String) {
        let safety_frozen = self.is_safety_or_kernel_frozen();
        let boot_sync_pending = self.is_boot_sync_pending();
        if !safety_frozen && !boot_sync_pending {
            (
                true,
                format!(
                    "{{\"ready\":true,\"height\":{},\"peers\":{},\"version\":\"{}\"}}",
                    self.height,
                    self.healthy_peer_count(),
                    env!("CARGO_PKG_VERSION")
                ),
            )
        } else {
            let reason = match (safety_frozen, boot_sync_pending) {
                (true, true) => "safety_frozen and boot_sync_pending",
                (true, false) => "safety_frozen",
                (false, true) => "boot_sync_pending",
                (false, false) => "unknown",
            };
            (
                false,
                format!(
                    "{{\"ready\":false,\"safety_frozen\":{safety_frozen},\"boot_sync_pending\":{boot_sync_pending},\"reason\":\"{reason}\"}}"
                ),
            )
        }
    }

    /// Render Prometheus text exposition format (`text/plain; version=0.0.4; charset=utf-8`)
    /// for `GET /metrics` with zero external crates (`Part B`).
    pub fn metrics_prometheus(&self) -> String {
        let safety_frozen = u8::from(self.is_safety_or_kernel_frozen());
        let boot_sync_pending = u8::from(self.is_boot_sync_pending());
        let peers_total = self.peers.len();
        let mempool_txs = self.uss_shares.len();
        let hardened_mode = u8::from(self.hardened_mode);
        let uptime_seconds = self.started_at.elapsed().as_secs();
        format!(
            concat!(
                "# HELP vernam_block_height Current committed block height.\n",
                "# TYPE vernam_block_height gauge\n",
                "vernam_block_height {}\n",
                "# HELP vernam_safety_frozen Whether Emergency Safety Freeze is latched (1=frozen, 0=active).\n",
                "# TYPE vernam_safety_frozen gauge\n",
                "vernam_safety_frozen {}\n",
                "# HELP vernam_boot_sync_pending Whether Ring 2 DurableKernel boot catch-up sync is pending (1=pending, 0=ready).\n",
                "# TYPE vernam_boot_sync_pending gauge\n",
                "vernam_boot_sync_pending {}\n",
                "# HELP vernam_peers_total Total tracked P2P peers.\n",
                "# TYPE vernam_peers_total gauge\n",
                "vernam_peers_total {}\n",
                "# HELP vernam_mempool_txs Pending mempool / staged transaction entries.\n",
                "# TYPE vernam_mempool_txs gauge\n",
                "vernam_mempool_txs {}\n",
                "# HELP vernam_hardened_mode Whether hardened mainnet/production mode is enabled (1=hardened, 0=dev).\n",
                "# TYPE vernam_hardened_mode gauge\n",
                "vernam_hardened_mode {}\n",
                "# HELP vernam_uptime_seconds Seconds elapsed since P2P node state initialization.\n",
                "# TYPE vernam_uptime_seconds gauge\n",
                "vernam_uptime_seconds {}\n",
            ),
            self.height,
            safety_frozen,
            boot_sync_pending,
            peers_total,
            mempool_txs,
            hardened_mode,
            uptime_seconds,
        )
    }

    /// Serialize `GET /status` payload.
    pub fn status_json(&self) -> String {
        let peers_json = peers_to_json(&self.peers.values().cloned().collect::<Vec<_>>());
        let mut events_json = String::from("[");
        for (i, ev) in self.recent_events.iter().enumerate() {
            if i > 0 {
                events_json.push(',');
            }
            events_json.push('"');
            events_json.push_str(&json_escape(ev));
            events_json.push('"');
        }
        events_json.push(']');

        format!(
            concat!(
                "{{",
                "\"node_id\":{},",
                "\"advertise_addr\":\"{}\",",
                "\"height\":{},",
                "\"tip_tag\":\"{}\",",
                "\"peer_count\":{},",
                "\"peers\":{},",
                "\"pop_score\":{},",
                "\"last_qber\":{:.6},",
                "\"qkd_simulated\":{},",
                "\"tx_count\":{},",
                "\"safety_frozen\":{},",
                "\"fraud_proof_count\":{},",
                "\"banned_peers\":{},",
                "\"allow_dev_faucet\":{},",
                "\"recent_events\":{}",
                "}}"
            ),
            self.config.node_id,
            json_escape(&self.config.advertise_addr),
            self.height,
            hex_encode(&self.tip_tag),
            self.healthy_peer_count(),
            peers_json,
            self.pop_score,
            self.last_qber,
            self.qkd_simulated,
            self.tx_count,
            self.is_safety_or_kernel_frozen(),
            self.fraud_proof_log.len(),
            self.ban_manager.active_ban_count(now_secs()),
            self.allow_dev_faucet,
            events_json
        )
    }
}

// ============================================================================
// 4. Decentralized P2P Node Server, Async Gossip Worker & Background Sync
// ============================================================================

/// Background work items processed by the dedicated non-blocking gossip worker.
enum GossipJob {
    /// Broadcast a newly committed or newly accepted block to all known healthy peers.
    BroadcastBlock {
        block: P2pBlock,
        exclude_proposer_id: Option<u64>,
    },
    /// Trigger an immediate catch-up sync pass because a higher block height was observed.
    CatchUpSync,
    /// Dial-back verify an unsolicited announced peer before marking it healthy/Tried (H-22, M-25).
    VerifyPeerDialback { addr: String },
}

const MAX_DIALBACK_QUEUE: usize = 32;
const MAX_DNS_ANNOUNCE_QUEUE: usize = 16;
const MAX_DNS_ANNOUNCE_PER_MINUTE: usize = 8;
const DNS_RESOLVE_TIMEOUT_MS: u64 = 500;
const MAX_CONCURRENT_DNS_RESOLVERS: usize = 4;
const DIALBACK_COOLDOWN_SECS: u64 = 30;
const DIALBACK_TIMEOUT: Duration = Duration::from_millis(250);

/// Dial-back queue work item: either an already-admitted address or an uncached DNS peer
/// awaiting off-HTTP-thread resolution + admission + handshake dial-back (H-35, M-25, H-05).
enum DialbackWork {
    VerifyAddr(String),
    ResolveAndAdmit(PeerInfo),
}

/// Shared non-blocking gossip queue with strict isolation between:
/// 1. Block/sync gossip (`jobs`),
/// 2. Priority operator-seed / direct-outbound peer dial-back (`priority_dialback_jobs`, `H-05`),
/// 3. Unsolicited inbound literal/cached dial-back (`dialback_jobs`), and
/// 4. Strictly rate-limited, bounded-timeout unsolicited DNS announce resolution (`dns_jobs`, `H-05`).
struct GossipQueue {
    /// Dedicated block-gossip queue (`BroadcastBlock` ONLY; isolated from `CatchUpSync`, `H-08`).
    jobs: Mutex<VecDeque<GossipJob>>,
    cv: Condvar,
    /// H-08: Dedicated isolated `CatchUpSync` worker trigger so slow peer sync passes can NEVER
    /// stall `BroadcastBlock` gossip!
    sync_pending: Mutex<bool>,
    sync_cv: Condvar,
    /// H-05: Dedicated priority queue for `--seed` and direct-outbound peer handshakes,
    /// completely immune to unsolicited `POST /p2p/announce` DNS tarpit flooding!
    priority_dialback_jobs: Mutex<(VecDeque<String>, BTreeSet<String>, BTreeMap<String, u64>)>,
    priority_dialback_cv: Condvar,
    dialback_jobs: Mutex<(VecDeque<DialbackWork>, BTreeSet<String>, BTreeMap<String, u64>)>,
    dialback_cv: Condvar,
    /// H-05: Isolated DNS resolution queue with global per-minute budget (`(queue, in_queue, window_start, window_count)`).
    dns_jobs: Mutex<(VecDeque<PeerInfo>, BTreeSet<String>, u64, usize)>,
    dns_cv: Condvar,
    active_dns_resolvers: Arc<std::sync::atomic::AtomicUsize>,
}

impl GossipQueue {
    fn new() -> Self {
        Self {
            jobs: Mutex::new(VecDeque::new()),
            cv: Condvar::new(),
            sync_pending: Mutex::new(false),
            sync_cv: Condvar::new(),
            priority_dialback_jobs: Mutex::new((VecDeque::new(), BTreeSet::new(), BTreeMap::new())),
            priority_dialback_cv: Condvar::new(),
            dialback_jobs: Mutex::new((VecDeque::new(), BTreeSet::new(), BTreeMap::new())),
            dialback_cv: Condvar::new(),
            dns_jobs: Mutex::new((VecDeque::new(), BTreeSet::new(), 0, 0)),
            dns_cv: Condvar::new(),
            active_dns_resolvers: Arc::new(std::sync::atomic::AtomicUsize::new(0)),
        }
    }

    fn push(&self, job: GossipJob) {
        match job {
            GossipJob::VerifyPeerDialback { addr } => {
                self.push_dialback(addr, None);
                return;
            }
            GossipJob::CatchUpSync => {
                let mut pending = self.sync_pending.lock().unwrap_or_else(|e| e.into_inner());
                if !*pending {
                    *pending = true;
                    self.sync_cv.notify_one();
                }
                return;
            }
            _ => {}
        }
        let mut q = self.jobs.lock().unwrap_or_else(|e| e.into_inner());
        if q.len() >= MAX_GOSSIP_QUEUE {
            return;
        }
        q.push_back(job);
        self.cv.notify_one();
    }

    /// H-05: Enqueue a high-priority seed or direct-outbound peer for handshake dial-back on the
    /// isolated priority worker (never starved by unsolicited inbound `/p2p/announce` traffic).
    fn push_priority_dialback(&self, addr: String) {
        let now = now_secs();
        let mut guard = self
            .priority_dialback_jobs
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let (ref mut queue, ref mut in_queue, ref mut last_attempt) = *guard;
        if in_queue.contains(&addr) || queue.len() >= MAX_DIALBACK_QUEUE {
            return;
        }
        if let Some(&ts) = last_attempt.get(&addr)
            && now.saturating_sub(ts) < DIALBACK_COOLDOWN_SECS
        {
            return;
        }
        if last_attempt.len() >= 1_024 {
            last_attempt.retain(|_, &mut ts| now.saturating_sub(ts) < DIALBACK_COOLDOWN_SECS);
            if last_attempt.len() >= 1_024
                && let Some(first) = last_attempt.keys().next().cloned()
            {
                last_attempt.remove(&first);
            }
        }
        last_attempt.insert(addr.clone(), now);
        in_queue.insert(addr.clone());
        queue.push_back(addr);
        self.priority_dialback_cv.notify_one();
    }

    /// H-05: Enqueue an unsolicited uncached DNS peer announcement with strict global budget cap.
    fn push_dns_announce(&self, peer: PeerInfo) {
        let now = now_secs();
        let key = normalize_addr(&peer.addr).unwrap_or_else(|_| peer.addr.clone());
        let mut guard = self.dns_jobs.lock().unwrap_or_else(|e| e.into_inner());
        let (ref mut queue, ref mut in_queue, ref mut win_start, ref mut win_count) = *guard;
        if now.saturating_sub(*win_start) >= 60 {
            *win_start = now;
            *win_count = 0;
        }
        if *win_count >= MAX_DNS_ANNOUNCE_PER_MINUTE
            || in_queue.contains(&key)
            || queue.len() >= MAX_DNS_ANNOUNCE_QUEUE
        {
            return;
        }
        *win_count += 1;
        in_queue.insert(key);
        queue.push_back(peer);
        self.dns_cv.notify_one();
    }

    fn push_dialback(&self, addr: String, pending_peer: Option<PeerInfo>) {
        let now = now_secs();
        let mut guard = self.dialback_jobs.lock().unwrap_or_else(|e| e.into_inner());
        let (ref mut queue, ref mut in_queue, ref mut last_attempt) = *guard;
        if in_queue.contains(&addr) || queue.len() >= MAX_DIALBACK_QUEUE {
            return;
        }
        if let Some(&ts) = last_attempt.get(&addr)
            && now.saturating_sub(ts) < DIALBACK_COOLDOWN_SECS
        {
            return;
        }
        if last_attempt.len() >= 1_024 {
            last_attempt.retain(|_, &mut ts| now.saturating_sub(ts) < DIALBACK_COOLDOWN_SECS);
            if last_attempt.len() >= 1_024
                && let Some(first) = last_attempt.keys().next().cloned()
            {
                last_attempt.remove(&first);
            }
        }
        last_attempt.insert(addr.clone(), now);
        in_queue.insert(addr.clone());
        let item = match pending_peer {
            Some(p) => DialbackWork::ResolveAndAdmit(p),
            None => DialbackWork::VerifyAddr(addr),
        };
        queue.push_back(item);
        self.dialback_cv.notify_one();
    }

    fn wake_all(&self) {
        self.cv.notify_all();
        self.sync_cv.notify_all();
        self.priority_dialback_cv.notify_all();
        self.dialback_cv.notify_all();
        self.dns_cv.notify_all();
    }
}

/// H-05 & H-09: Perform bounded-timeout DNS resolution in an isolated helper thread capped at
/// `MAX_CONCURRENT_DNS_RESOLVERS` returning ALL resolved canonical IPs so admission can check
/// every A/AAAA record against SSRF and ban policies (defeating multi-A-record TOCTOU!).
fn resolve_peer_ips_bounded(
    addr: &str,
    active_resolvers: &Arc<std::sync::atomic::AtomicUsize>,
) -> Vec<IpAddr> {
    if let Ok((host, _)) = parse_host_port(addr)
        && let Ok(ip) = host.parse::<IpAddr>()
    {
        return vec![canonicalize_ip(ip)];
    }
    let prev = active_resolvers.fetch_add(1, Ordering::AcqRel);
    if prev >= MAX_CONCURRENT_DNS_RESOLVERS {
        active_resolvers.fetch_sub(1, Ordering::AcqRel);
        return Vec::new();
    }
    let (tx, rx) = std::sync::mpsc::channel();
    let addr_owned = addr.to_string();
    let counter = Arc::clone(active_resolvers);
    let spawned = thread::Builder::new()
        .name("vrnm-dns-resolve".into())
        .spawn(move || {
            let resolved = resolve_peer_ips_all(&addr_owned);
            let _ = tx.send(resolved);
            counter.fetch_sub(1, Ordering::AcqRel);
        });
    if spawned.is_err() {
        active_resolvers.fetch_sub(1, Ordering::AcqRel);
        return Vec::new();
    }
    rx.recv_timeout(Duration::from_millis(DNS_RESOLVE_TIMEOUT_MS))
        .unwrap_or_default()
}

/// Decentralized Multi-VPS Vernam (`VRNM`) P2P Validator Node.
///
/// Serves HTTP/1.1 P2P + wallet endpoints over `std::net::TcpListener`, automatically
/// discovers peers transitively via seed/peer announcements, gossips blocks without
/// storms, and cleanly joins every background thread on [`P2pNode::stop`] or `Drop`.
pub struct P2pNode {
    state: Arc<Mutex<P2pNodeState>>,
    listener: Mutex<Option<TcpListener>>,
    local_addr: SocketAddr,
    shutdown: Arc<AtomicBool>,
    gossip_queue: Arc<GossipQueue>,
    rate_limiter: Arc<Mutex<IpRateLimiter>>,
    gossip_worker_started: AtomicBool,
    sync_loop_started: AtomicBool,
    threads: Mutex<Vec<JoinHandle<()>>>,
}

impl P2pNode {
    /// Bind a new [`P2pNode`] on `config.bind_addr` and initialize genesis state + BB84 QKD.
    ///
    /// C-03: In `--features mainnet` builds, devnet `P2pNode::bind` is strictly disabled and
    /// fails closed with `PermissionDenied`; callers must use [`Self::bind_hardened_with_validator_keys`].
    pub fn bind(mut config: P2pNodeConfig) -> io::Result<Self> {
        #[cfg(feature = "mainnet")]
        {
            let _ = &mut config;
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                "C-03: devnet P2pNode::bind is disabled in --features mainnet builds; use P2pNode::bind_hardened_with_validator_keys",
            ));
        }
        #[cfg(not(feature = "mainnet"))]
        {
            let listener = TcpListener::bind(&config.bind_addr)?;
            listener.set_nonblocking(true)?;
            let local_addr = listener.local_addr()?;

            if config.advertise_addr.trim().is_empty() || config.advertise_addr.trim().ends_with(":0") {
                config.advertise_addr = local_addr.to_string();
            } else if let Ok(norm) = normalize_addr(&config.advertise_addr) {
                config.advertise_addr = norm;
            }

            let state = P2pNodeState::new(config, local_addr)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))?;

            Ok(Self {
                state: Arc::new(Mutex::new(state)),
                listener: Mutex::new(Some(listener)),
                local_addr,
                shutdown: Arc::new(AtomicBool::new(false)),
                gossip_queue: Arc::new(GossipQueue::new()),
                rate_limiter: Arc::new(Mutex::new(IpRateLimiter::new(DEFAULT_RATE_LIMIT_PER_SEC))),
                gossip_worker_started: AtomicBool::new(false),
                sync_loop_started: AtomicBool::new(false),
                threads: Mutex::new(Vec::new()),
            })
        }
    }

    /// Bind a hardened mainnet [`P2pNode`] with the devnet `/faucet` disabled (`403 Forbidden`),
    /// strictly requiring `>= 4` distinct explicit operator validator public keys (`H-06`) and
    /// rejecting any publicly derivable devnet genesis validator keys (`C-13`, `H-30`, `H-31`).
    pub fn bind_hardened(
        config: P2pNodeConfig,
        keys: Vec<HashOtsPublicKey>,
    ) -> io::Result<Self> {
        let default_net = if cfg!(feature = "mainnet") {
            Network::Mainnet
        } else {
            Network::Testnet
        };
        Self::bind_hardened_with_network(config, keys, default_net)
    }

    /// Bind a hardened [`P2pNode`] with explicit operator validator keys and explicit [`Network`]
    /// (`C-03`, `H-06`). Under `--features mainnet`, refuses `Network::Testnet`.
    pub fn bind_hardened_with_network(
        mut config: P2pNodeConfig,
        keys: Vec<HashOtsPublicKey>,
        network: Network,
    ) -> io::Result<Self> {
        let distinct_ids: BTreeSet<u64> = keys.iter().map(|k| k.validator_id).collect();
        if distinct_ids.len() < 4 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "H-06: hardened P2pNode::bind_hardened requires at least 4 distinct explicit validator public keys (got {})",
                    distinct_ids.len()
                ),
            ));
        }
        if keys.iter().any(is_devnet_genesis_validator_pubkey) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "H-31: publicly derivable devnet genesis validator keys are forbidden in hardened P2pNode",
            ));
        }
        let listener = TcpListener::bind(&config.bind_addr)?;
        listener.set_nonblocking(true)?;
        let local_addr = listener.local_addr()?;

        if config.advertise_addr.trim().is_empty() || config.advertise_addr.trim().ends_with(":0") {
            config.advertise_addr = local_addr.to_string();
        } else if let Ok(norm) = normalize_addr(&config.advertise_addr) {
            config.advertise_addr = norm;
        }

        // MED-05 & C-03: Construct hardened state directly with software BB84 simulator disabled
        // and explicit network `chain_id`.
        let mut state = P2pNodeState::new_with_mode_and_network(config, local_addr, true, network)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))?;
        state
            .set_validator_pubkeys(keys)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))?;

        Ok(Self {
            state: Arc::new(Mutex::new(state)),
            listener: Mutex::new(Some(listener)),
            local_addr,
            shutdown: Arc::new(AtomicBool::new(false)),
            gossip_queue: Arc::new(GossipQueue::new()),
            rate_limiter: Arc::new(Mutex::new(IpRateLimiter::new(DEFAULT_RATE_LIMIT_PER_SEC))),
            gossip_worker_started: AtomicBool::new(false),
            sync_loop_started: AtomicBool::new(false),
            threads: Mutex::new(Vec::new()),
        })
    }

    /// Bind a hardened P2P node with explicit operator validator public keys (`C-13`, `H-30`, `H-31`).
    pub fn bind_hardened_with_validator_keys(
        config: P2pNodeConfig,
        keys: Vec<HashOtsPublicKey>,
    ) -> io::Result<Self> {
        Self::bind_hardened(config, keys)
    }

    /// Configure the active network (`chain_id`) on this node (`C-03`).
    pub fn set_network(&self, network: Network) -> Result<(), String> {
        lock_or_recover(&self.state).set_network(network)
    }

    /// Replace the node's validator public-key registry with explicit operator keys (`C-13`, `H-30`).
    pub fn set_validator_pubkeys(&self, keys: Vec<HashOtsPublicKey>) -> Result<(), String> {
        lock_or_recover(&self.state).set_validator_pubkeys(keys)
    }

    /// Configure this node's local validator WOTS+ signing key for `/p2p/handshake` responses (`M-25`).
    pub fn set_local_validator_key(&self, key: HashOtsValidatorKey) {
        lock_or_recover(&self.state).set_local_validator_key(key);
    }

    /// Install a WAL-backed durable local validator WOTS+ signing key on this node (Finding 5).
    /// Returns the exact durably burned WOTS+ consensus leaf index used for the transport cert.
    pub fn set_durable_local_validator_key(&self, key: HashOtsValidatorKey) -> Result<u32, String> {
        lock_or_recover(&self.state).set_durable_local_validator_key(key)
    }

    /// Open a persistent node's validator OTS WAL under `<data_dir>/validator_ots_wal_v<validator_id>`
    /// and install the durable signing key, returning the burned transport-cert leaf index.
    pub fn install_durable_local_validator_key_from_seed(
        &self,
        validator_id: u64,
        secret_seed: [u8; 32],
        tree_height: u8,
    ) -> Result<u32, String> {
        lock_or_recover(&self.state).install_durable_local_validator_key_from_seed(
            validator_id,
            secret_seed,
            tree_height,
        )
    }

    /// Return the WOTS+ consensus leaf index used to certify this node's active transport cert.
    pub fn transport_cert_leaf_index(&self) -> Option<u32> {
        lock_or_recover(&self.state).transport_cert_leaf_index()
    }

    /// Perform authenticated peer boot catch-up over configured/known validator peers
    /// (`POST /p2p/boot_ack`), verifying `>= 2f+1` fresh `boot_nonce`-bound
    /// `HashOtsBootStatusAck` attestations and unlocking Ring 0 `DurableKernel`'s Boot Catch-Up
    /// Barrier via `complete_boot_sync_with_verified_qc` (Finding 4B).
    ///
    /// Returns the number of verified quorum attestations applied (or `0` if boot sync is not
    /// pending). Never bypasses quorum verification; latches Emergency Safety Freeze if any
    /// verified peer reports `safety_frozen == true`.
    pub fn run_authenticated_peer_catchup(&self) -> Result<usize, String> {
        run_authenticated_peer_catchup_inner(&self.state, &self.shutdown, self.local_addr)
    }

    /// Complete Ring 0 `DurableKernel` Boot Catch-Up Barrier using externally gathered verified
    /// `(header, qc, peer_acks)` through the production verification path (Finding 4B).
    pub fn complete_authenticated_boot_catchup_with_acks(
        &self,
        header: &BlockHeader,
        qc: &QuorumCertificate,
        peer_acks: &[crate::storage::HashOtsBootStatusAck],
    ) -> Result<(), String> {
        let mut guard = lock_or_recover(&self.state);
        if guard.is_safety_or_kernel_frozen() {
            return Err("Emergency Safety Freeze active: refusing boot catch-up".to_string());
        }
        let active_committee: Option<BTreeSet<u64>> = guard
            .finality_guard
            .committees_by_epoch()
            .get(&header.epoch)
            .cloned()
            .or_else(|| {
                if guard.validator_auth_registry.ots_keys.len() >= 4 {
                    Some(
                        guard
                            .validator_auth_registry
                            .ots_keys
                            .keys()
                            .copied()
                            .collect(),
                    )
                } else {
                    None
                }
            });
        let committee_size = active_committee
            .as_ref()
            .map(|c| c.len())
            .unwrap_or_else(|| guard.validator_auth_registry.ots_keys.len().max(4));
        let excluded = guard.finality_guard.slashed_equivocators().clone();
        let P2pNodeState {
            durable_kernel,
            validator_auth_registry,
            ..
        } = &mut *guard;
        let Some(dk) = durable_kernel.as_mut() else {
            return Ok(());
        };
        if !dk.is_boot_sync_pending() {
            return Ok(());
        }
        dk.complete_boot_sync_with_verified_qc(
            header,
            qc,
            peer_acks,
            committee_size,
            active_committee.as_ref(),
            &excluded,
            validator_auth_registry,
        )
    }

    /// Enable crash-safe on-disk persistence (`peers.json` + `blocks.json`) for this node.
    pub fn enable_persistence(&self, dir: PathBuf) -> io::Result<()> {
        lock_or_recover(&self.state).enable_persistence(dir)
    }

    /// Configure a deterministic partition blocklist (for live TCP partition/heal simulation).
    /// L-01: Gated out of `--features mainnet` production builds.
    #[cfg(not(feature = "mainnet"))]
    pub fn set_partition_blocked_peers(&self, blocked: BTreeSet<String>) {
        lock_or_recover(&self.state).partition_blocked_peers = blocked;
    }

    /// Enable or disable the devnet `/faucet` endpoint (`false` on hardened mainnet nodes).
    /// C-03: Under `--features mainnet`, enabling devnet faucet/mode is strictly refused (forced `false`).
    pub fn set_dev_faucet_enabled(&self, enabled: bool) {
        let enabled = if cfg!(feature = "mainnet") {
            false
        } else {
            enabled
        };
        let mut guard = lock_or_recover(&self.state);
        guard.allow_dev_faucet = enabled;
        guard.hardened_mode = !enabled;
        guard.mesh_peers.set_allow_loopback_multi(enabled);
        guard.ban_manager.set_allow_loopback_multi(enabled);
        if !enabled {
            // MED-05: Disable software BB84 QKD simulation in hardened mode.
            #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
            {
                guard.qkd_channel = None;
            }
            guard.qkd_simulated = false;
            guard.last_qber = 0.0;
        }
        if !enabled && guard.height == 0 {
            guard.balances.insert(TREASURY_ACCOUNT_ID, 0);
        }
        if !enabled && !guard.validator_keys_explicit {
            guard.validator_auth_registry = ValidatorAuthRegistry::new();
        }
    }

    /// Configure the per-IP inbound HTTP/P2P request rate limit (requests per 1-second window).
    pub fn set_rate_limit(&self, max_requests_per_sec: u32) {
        lock_or_recover(&self.rate_limiter).set_limit(max_requests_per_sec);
    }

    /// Return the actual bound local TCP socket address.
    pub fn local_addr(&self) -> SocketAddr {
        self.local_addr
    }

    /// Return this node's advertised `host:port` address.
    pub fn advertise_addr(&self) -> String {
        lock_or_recover(&self.state).config.advertise_addr.clone()
    }

    /// Return this node's numeric validator ID.
    pub fn node_id(&self) -> u64 {
        lock_or_recover(&self.state).config.node_id
    }

    /// Clone a handle to the shared thread-safe [`P2pNodeState`].
    pub fn state(&self) -> Arc<Mutex<P2pNodeState>> {
        Arc::clone(&self.state)
    }

    /// Clone the clean shutdown handle (`Arc<AtomicBool>`).
    pub fn shutdown_handle(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.shutdown)
    }

    /// Start the dedicated asynchronous gossip worker (idempotent).
    fn ensure_gossip_worker(&self) {
        if self
            .gossip_worker_started
            .compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst)
            .is_err()
        {
            return;
        }

        let state = Arc::clone(&self.state);
        let queue = Arc::clone(&self.gossip_queue);
        let shutdown = Arc::clone(&self.shutdown);

        let handle = thread::spawn(move || {
            loop {
                let job = {
                    let mut guard = queue.jobs.lock().unwrap_or_else(|e| e.into_inner());
                    while guard.is_empty() && !shutdown.load(Ordering::Acquire) {
                        let (g, _) = queue
                            .cv
                            .wait_timeout(guard, Duration::from_millis(25))
                            .unwrap_or_else(|e| e.into_inner());
                        guard = g;
                    }
                    if shutdown.load(Ordering::Acquire) {
                        break;
                    }
                    guard.pop_front()
                };

                let Some(job) = job else {
                    continue;
                };

                match job {
                    GossipJob::BroadcastBlock {
                        block,
                        exclude_proposer_id,
                    } => {
                        gossip_block_to_peers(&state, &shutdown, &block, exclude_proposer_id);
                    }
                    GossipJob::CatchUpSync | GossipJob::VerifyPeerDialback { .. } => {}
                }
            }
        });

        // H-08: Dedicated isolated `CatchUpSync` worker thread so slow peer sync passes can NEVER
        // stall `GossipJob::BroadcastBlock`!
        let state_sync = Arc::clone(&self.state);
        let queue_sync = Arc::clone(&self.gossip_queue);
        let shutdown_sync = Arc::clone(&self.shutdown);
        let sync_worker_handle = thread::spawn(move || {
            loop {
                {
                    let mut pending = queue_sync
                        .sync_pending
                        .lock()
                        .unwrap_or_else(|e| e.into_inner());
                    while !*pending && !shutdown_sync.load(Ordering::Acquire) {
                        let (g, _) = queue_sync
                            .sync_cv
                            .wait_timeout(pending, Duration::from_millis(25))
                            .unwrap_or_else(|e| e.into_inner());
                        pending = g;
                    }
                    if shutdown_sync.load(Ordering::Acquire) {
                        break;
                    }
                    *pending = false;
                }
                let _ = run_announce_and_sync(&state_sync, &queue_sync, &shutdown_sync);
            }
        });

        // H-05: Dedicated isolated workers so unsolicited DNS-tarpit floods on POST /p2p/announce
        // can NEVER starve operator seed / direct-outbound peer handshakes!
        let state_prio = Arc::clone(&self.state);
        let queue_prio = Arc::clone(&self.gossip_queue);
        let shutdown_prio = Arc::clone(&self.shutdown);
        let priority_dialback_handle = thread::spawn(move || {
            loop {
                let addr_opt = {
                    let mut guard = queue_prio
                        .priority_dialback_jobs
                        .lock()
                        .unwrap_or_else(|e| e.into_inner());
                    while guard.0.is_empty() && !shutdown_prio.load(Ordering::Acquire) {
                        let (g, _) = queue_prio
                            .priority_dialback_cv
                            .wait_timeout(guard, Duration::from_millis(25))
                            .unwrap_or_else(|e| e.into_inner());
                        guard = g;
                    }
                    if shutdown_prio.load(Ordering::Acquire) {
                        break;
                    }
                    let popped = guard.0.pop_front();
                    if let Some(ref a) = popped {
                        guard.1.remove(a);
                    }
                    popped
                };
                if let Some(addr) = addr_opt {
                    perform_peer_handshake_dialback(&state_prio, &addr);
                }
            }
        });

        let state_db = Arc::clone(&self.state);
        let queue_db = Arc::clone(&self.gossip_queue);
        let shutdown_db = Arc::clone(&self.shutdown);
        let dialback_handle = thread::spawn(move || {
            loop {
                let item_opt = {
                    let mut guard = queue_db
                        .dialback_jobs
                        .lock()
                        .unwrap_or_else(|e| e.into_inner());
                    while guard.0.is_empty() && !shutdown_db.load(Ordering::Acquire) {
                        let (g, _) = queue_db
                            .dialback_cv
                            .wait_timeout(guard, Duration::from_millis(25))
                            .unwrap_or_else(|e| e.into_inner());
                        guard = g;
                    }
                    if shutdown_db.load(Ordering::Acquire) {
                        break;
                    }
                    let popped = guard.0.pop_front();
                    if let Some(ref work) = popped {
                        let key = match work {
                            DialbackWork::VerifyAddr(a) => a.clone(),
                            DialbackWork::ResolveAndAdmit(p) => {
                                normalize_addr(&p.addr).unwrap_or_else(|_| p.addr.clone())
                            }
                        };
                        guard.1.remove(&key);
                    }
                    popped
                };
                let Some(work) = item_opt else {
                    continue;
                };
                let addr = match work {
                    DialbackWork::VerifyAddr(a) => a,
                    DialbackWork::ResolveAndAdmit(mut peer) => {
                        let Ok(norm) = normalize_addr(&peer.addr) else {
                            continue;
                        };
                        let resolved_ips =
                            resolve_peer_ips_bounded(&norm, &queue_db.active_dns_resolvers);
                        if resolved_ips.is_empty() {
                            continue;
                        }
                        peer.addr = norm.clone();
                        peer.healthy = false;
                        let admitted = {
                            let mut guard = lock_or_recover(state_db.as_ref());
                            guard
                                .register_unverified_announce_candidate(peer, &resolved_ips)
                                .unwrap_or(false)
                        };
                        if !admitted {
                            continue;
                        }
                        norm
                    }
                };
                perform_peer_handshake_dialback(&state_db, &addr);
            }
        });

        let state_dns = Arc::clone(&self.state);
        let queue_dns = Arc::clone(&self.gossip_queue);
        let shutdown_dns = Arc::clone(&self.shutdown);
        let dns_handle = thread::spawn(move || {
            loop {
                let peer_opt = {
                    let mut guard = queue_dns.dns_jobs.lock().unwrap_or_else(|e| e.into_inner());
                    while guard.0.is_empty() && !shutdown_dns.load(Ordering::Acquire) {
                        let (g, _) = queue_dns
                            .dns_cv
                            .wait_timeout(guard, Duration::from_millis(25))
                            .unwrap_or_else(|e| e.into_inner());
                        guard = g;
                    }
                    if shutdown_dns.load(Ordering::Acquire) {
                        break;
                    }
                    let popped = guard.0.pop_front();
                    if let Some(ref p) = popped {
                        let key = normalize_addr(&p.addr).unwrap_or_else(|_| p.addr.clone());
                        guard.1.remove(&key);
                    }
                    popped
                };
                let Some(mut peer) = peer_opt else {
                    continue;
                };
                let Ok(norm) = normalize_addr(&peer.addr) else {
                    continue;
                };
                // H-05 & H-09: Bounded-timeout off-thread DNS resolution checking ALL resolved IPs!
                let resolved_ips =
                    resolve_peer_ips_bounded(&norm, &queue_dns.active_dns_resolvers);
                if resolved_ips.is_empty() {
                    continue;
                }
                peer.addr = norm.clone();
                peer.healthy = false;
                let admitted = {
                    let mut guard = lock_or_recover(state_dns.as_ref());
                    guard
                        .register_unverified_announce_candidate(peer, &resolved_ips)
                        .unwrap_or(false)
                };
                if admitted {
                    queue_dns.push_dialback(norm, None);
                }
            }
        });

        let mut threads = self.threads.lock().unwrap_or_else(|e| e.into_inner());
        threads.push(handle);
        threads.push(sync_worker_handle);
        threads.push(priority_dialback_handle);
        threads.push(dialback_handle);
        threads.push(dns_handle);
    }

    /// Start the HTTP/1.1 TCP accept loop on a background thread (and ensure the gossip worker
    /// is running).
    pub fn start_server(&self) -> io::Result<()> {
        self.ensure_gossip_worker();
        let listener = self
            .listener
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take()
            .ok_or_else(|| io::Error::new(io::ErrorKind::AlreadyExists, "server already started"))?;

        let state = Arc::clone(&self.state);
        let queue = Arc::clone(&self.gossip_queue);
        let rate_limiter = Arc::clone(&self.rate_limiter);
        let shutdown = Arc::clone(&self.shutdown);

        let handle = thread::spawn(move || {
            serve_accept_loop(listener, state, queue, rate_limiter, shutdown);
        });

        self.threads
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(handle);
        Ok(())
    }

    /// Start the background peer gossip & block catch-up sync loop (idempotent).
    ///
    /// Periodically calls [`run_announce_and_sync`] every `config.gossip_interval_ms`
    /// while waking promptly on [`P2pNode::stop`].
    pub fn start_background_sync(&self) {
        self.ensure_gossip_worker();
        if self
            .sync_loop_started
            .compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst)
            .is_err()
        {
            return;
        }

        let interval_ms = lock_or_recover(&self.state)
            .config
            .gossip_interval_ms
            .max(20);
        let state = Arc::clone(&self.state);
        let queue = Arc::clone(&self.gossip_queue);
        let shutdown = Arc::clone(&self.shutdown);

        let handle = thread::spawn(move || {
            while !shutdown.load(Ordering::Acquire) {
                let _ = run_announce_and_sync(&state, &queue, &shutdown);

                // Sleep in short slices so `stop()` terminates immediately.
                let mut remaining = interval_ms;
                while remaining > 0 && !shutdown.load(Ordering::Acquire) {
                    let step = remaining.min(15);
                    thread::sleep(Duration::from_millis(step));
                    remaining -= step;
                }
            }
        });

        self.threads
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(handle);
    }

    /// Convenience helper starting both the HTTP/1.1 TCP server and background peer gossip/sync.
    pub fn start(&self) -> io::Result<()> {
        self.start_server()?;
        self.start_background_sync();
        Ok(())
    }

    /// Run background sync + gossip worker and serve HTTP/1.1 requests synchronously on the
    /// current thread until [`P2pNode::stop`] or `shutdown_handle()` is signaled.
    pub fn serve_forever(&self) -> io::Result<()> {
        self.start_background_sync();
        let listener = self
            .listener
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take()
            .ok_or_else(|| io::Error::new(io::ErrorKind::AlreadyExists, "server already started"))?;
        serve_accept_loop(
            listener,
            Arc::clone(&self.state),
            Arc::clone(&self.gossip_queue),
            Arc::clone(&self.rate_limiter),
            Arc::clone(&self.shutdown),
        );
        self.stop();
        Ok(())
    }

    /// Perform one synchronous round of seed/peer announcement, transitive peer table merging,
    /// and catch-up block synchronization from any peer reporting a higher chain height.
    pub fn announce_to_seeds_and_peers(&self) -> SyncReport {
        run_announce_and_sync(&self.state, &self.gossip_queue, &self.shutdown)
    }

    /// Signal clean shutdown and join all background server, sync, and gossip threads
    /// so zero threads leak.
    pub fn stop(&self) {
        self.shutdown.store(true, Ordering::SeqCst);
        self.gossip_queue.wake_all();
        let handles: Vec<JoinHandle<()>> = {
            let mut guard = self.threads.lock().unwrap_or_else(|e| e.into_inner());
            guard.drain(..).collect()
        };
        for h in handles {
            let _ = h.join();
        }
    }
}

impl Drop for P2pNode {
    fn drop(&mut self) {
        self.stop();
    }
}

struct ConnSlotGuard {
    active: Arc<AtomicUsize>,
    per_ip: Arc<Mutex<BTreeMap<IpAddr, usize>>>,
    ip: IpAddr,
}

impl Drop for ConnSlotGuard {
    fn drop(&mut self) {
        {
            let mut map = lock_or_recover(self.per_ip.as_ref());
            if let Some(cnt) = map.get_mut(&self.ip) {
                *cnt = cnt.saturating_sub(1);
                if *cnt == 0 {
                    map.remove(&self.ip);
                }
            }
        }
        self.active.fetch_sub(1, Ordering::AcqRel);
    }
}

/// Acquire both a per-IP active connection slot (`<= MAX_CONNS_PER_IP`, `H-6`) AND a global
/// active connection slot (`<= MAX_CONCURRENT_CONNS`), returning `Err(true)` if per-IP cap was
/// exceeded and `Err(false)` if global saturation was reached.
fn try_acquire_conn_slot(
    active: &Arc<AtomicUsize>,
    per_ip: &Arc<Mutex<BTreeMap<IpAddr, usize>>>,
    ip: IpAddr,
) -> Result<ConnSlotGuard, bool> {
    {
        let mut map = lock_or_recover(per_ip.as_ref());
        let cnt = map.get(&ip).copied().unwrap_or(0);
        if cnt >= MAX_CONNS_PER_IP {
            return Err(true);
        }
        map.insert(ip, cnt + 1);
    }
    let mut current = active.load(Ordering::Acquire);
    loop {
        if current >= MAX_CONCURRENT_CONNS {
            let mut map = lock_or_recover(per_ip.as_ref());
            if let Some(cnt) = map.get_mut(&ip) {
                *cnt = cnt.saturating_sub(1);
                if *cnt == 0 {
                    map.remove(&ip);
                }
            }
            return Err(false);
        }
        match active.compare_exchange_weak(
            current,
            current + 1,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => {
                return Ok(ConnSlotGuard {
                    active: Arc::clone(active),
                    per_ip: Arc::clone(per_ip),
                    ip,
                });
            }
            Err(observed) => current = observed,
        }
    }
}

fn write_early_error_and_close(stream: &mut TcpStream, resp: &[u8]) {
    // M-15: Non-blocking / short-timeout write ONLY; NEVER block the single accept thread
    // waiting on a 20 ms `stream.read()` drain from an idle/malicious client!
    let _ = stream.set_write_timeout(Some(Duration::from_millis(50)));
    let _ = stream.write_all(resp);
    let _ = stream.flush();
    let _ = stream.shutdown(Shutdown::Both);
}

/// Non-blocking accept loop with per-IP rate limiting, per-IP concurrent connection cap
/// (`MAX_CONNS_PER_IP`, `H-6`), and global concurrency cap (`MAX_CONCURRENT_CONNS`), returning
/// HTTP 429 or HTTP 503 immediately instead of spawning unbounded threads.
fn serve_accept_loop(
    listener: TcpListener,
    state: Arc<Mutex<P2pNodeState>>,
    queue: Arc<GossipQueue>,
    rate_limiter: Arc<Mutex<IpRateLimiter>>,
    shutdown: Arc<AtomicBool>,
) {
    let active_conns = Arc::new(AtomicUsize::new(0));
    let per_ip_conns: Arc<Mutex<BTreeMap<IpAddr, usize>>> = Arc::new(Mutex::new(BTreeMap::new()));
    let mut conn_handles: Vec<JoinHandle<()>> = Vec::new();
    while !shutdown.load(Ordering::Acquire) {
        match listener.accept() {
            Ok((mut stream, peer_addr)) => {
                // M-14: Drop stream immediately if restoring blocking mode fails.
                if stream.set_nonblocking(false).is_err() {
                    continue;
                }
                // M-16: Enforce `PeerBanManager` IP & subnet bans immediately on inbound TCP
                // accept so banned IPs/subnets cannot reach `/p2p/handshake`, `/p2p/block_qc`,
                // `/p2p/fraud`, `/tx/signed`, or `/p2p/announce`!
                let is_banned_ip = {
                    let guard = lock_or_recover(state.as_ref());
                    guard
                        .ban_manager
                        .is_banned_with_ip(&peer_addr.to_string(), Some(peer_addr.ip()), now_secs())
                };
                if is_banned_ip {
                    let resp = HttpResponse::err_json(
                        403,
                        "Forbidden",
                        "peer IP or subnet is banned",
                    )
                    .to_http_bytes();
                    write_early_error_and_close(&mut stream, &resp);
                    continue;
                }
                let allowed = lock_or_recover(rate_limiter.as_ref()).allow(peer_addr.ip());
                if !allowed {
                    let resp = HttpResponse::err_json(
                        429,
                        "Too Many Requests",
                        "per-IP rate limit exceeded",
                    )
                    .to_http_bytes();
                    write_early_error_and_close(&mut stream, &resp);
                    continue;
                }
                let slot_guard = match try_acquire_conn_slot(
                    &active_conns,
                    &per_ip_conns,
                    peer_addr.ip(),
                ) {
                    Ok(g) => g,
                    Err(true) => {
                        let resp = HttpResponse::err_json(
                            429,
                            "Too Many Requests",
                            "per-IP concurrent connection limit exceeded",
                        )
                        .to_http_bytes();
                        write_early_error_and_close(&mut stream, &resp);
                        continue;
                    }
                    Err(false) => {
                        let resp = HttpResponse::err_json(
                            503,
                            "Service Unavailable",
                            "server saturated: too many concurrent connections",
                        )
                        .to_http_bytes();
                        write_early_error_and_close(&mut stream, &resp);
                        continue;
                    }
                };
                let st = Arc::clone(&state);
                let q = Arc::clone(&queue);
                let h = thread::spawn(move || {
                    let _guard = slot_guard;
                    handle_http_connection(&st, &q, &mut stream);
                });
                conn_handles.push(h);
                // Opportunistically reap finished connection threads to keep the vec tiny.
                if conn_handles.len() >= 16 {
                    conn_handles.retain(|h| !h.is_finished());
                }
            }
            Err(ref e) if e.kind() == io::ErrorKind::WouldBlock => {
                thread::sleep(Duration::from_millis(8));
            }
            Err(_) => {
                thread::sleep(Duration::from_millis(10));
            }
        }
    }
    for h in conn_handles {
        let _ = h.join();
    }
}

fn handle_http_connection(
    state: &Arc<Mutex<P2pNodeState>>,
    queue: &Arc<GossipQueue>,
    stream: &mut TcpStream,
) {
    let _ = stream.set_write_timeout(Some(HTTP_WRITE_TIMEOUT));
    let peer_ip = stream.peer_addr().ok().map(|a| a.ip());
    let advertise_addr = lock_or_recover(state.as_ref()).config.advertise_addr.clone();
    let response = match read_http_request(stream, Some(&advertise_addr)) {
        Ok(req) => route_p2p_request_with_ip(state, queue, &req, peer_ip),
        Err((code, status, err)) => HttpResponse::err_json(code, status, &err),
    };
    let bytes = response.to_http_bytes();
    let _ = stream.write_all(&bytes);
    let _ = stream.flush();
}

/// Enforce browser CSRF defenses on all mutating HTTP `POST` routes (H-36):
/// 1. Rejects non-JSON `Content-Type` (e.g. `text/plain`, `application/x-www-form-urlencoded`)
///    with `415 Unsupported Media Type` (allows `application/octet-stream` only on `/p2p/tx`).
/// 2. Rejects `Sec-Fetch-Site: cross-site` or unauthorized cross-origin `Origin` headers with `403`.
fn check_p2p_post_csrf(req: &HttpRequest) -> Option<HttpResponse> {
    if req.method != "POST" {
        return None;
    }
    if let Some(ref sfs) = req.sec_fetch_site
        && sfs.trim().eq_ignore_ascii_case("cross-site")
    {
        return Some(HttpResponse::err_json(
            403,
            "Forbidden",
            "cross-site POST request rejected (Sec-Fetch-Site: cross-site)",
        ));
    }
    if let Some(ref origin) = req.origin {
        let orig = origin.trim();
        if !orig.is_empty() {
            let allowed_env = std::env::var("VRNM_CORS_ORIGIN").ok();
            let env_match = allowed_env
                .as_deref()
                .is_some_and(|allowed| allowed == orig);
            let same_host = req.host.as_deref().is_some_and(|h| {
                let h = h.trim();
                orig.eq_ignore_ascii_case(&format!("http://{h}"))
                    || orig.eq_ignore_ascii_case(&format!("https://{h}"))
            });
            if !env_match && !same_host {
                return Some(HttpResponse::err_json(
                    403,
                    "Forbidden",
                    "cross-origin POST request rejected",
                ));
            }
        }
    }
    let ct_media = req
        .content_type
        .as_deref()
        .and_then(|ct| ct.split(';').next())
        .map(|m| m.trim().to_ascii_lowercase());
    let allowed_ct = match ct_media.as_deref() {
        Some("application/json") => true,
        Some("application/octet-stream") if req.path == "/p2p/tx" => true,
        _ => false,
    };
    if !allowed_ct {
        return Some(HttpResponse::err_json(
            415,
            "Unsupported Media Type",
            "POST requests require Content-Type: application/json",
        ));
    }
    None
}

/// Route a parsed [`HttpRequest`] against `state` and enqueue async gossip jobs as needed.
#[cfg(test)]
fn route_p2p_request(
    state: &Arc<Mutex<P2pNodeState>>,
    queue: &Arc<GossipQueue>,
    req: &HttpRequest,
) -> HttpResponse {
    route_p2p_request_with_ip(state, queue, req, None)
}

fn route_p2p_request_with_ip(
    state: &Arc<Mutex<P2pNodeState>>,
    queue: &Arc<GossipQueue>,
    req: &HttpRequest,
    peer_ip: Option<IpAddr>,
) -> HttpResponse {
    if req.method == "OPTIONS" {
        return HttpResponse::no_content();
    }
    if let Some(csrf_err) = check_p2p_post_csrf(req) {
        return csrf_err;
    }

    match (req.method.as_str(), req.path.as_str()) {
        ("GET", "/") => HttpResponse {
            status_code: 200,
            status_text: "OK",
            content_type: "text/html; charset=utf-8",
            body: crate::explorer_ui::VERNAM_EXPLORER_HTML.to_string(),
        },

        ("GET", "/health") => {
            let guard = lock_or_recover(state.as_ref());
            HttpResponse::ok_json(guard.health_json())
        }

        ("GET", "/healthz") => {
            let guard = lock_or_recover(state.as_ref());
            HttpResponse::ok_json(guard.healthz_json())
        }

        ("GET", "/ready") => {
            let guard = lock_or_recover(state.as_ref());
            let (ready, body) = guard.ready_json();
            if ready {
                HttpResponse::ok_json(body)
            } else {
                HttpResponse {
                    status_code: 503,
                    status_text: "Service Unavailable",
                    content_type: "application/json",
                    body,
                }
            }
        }

        ("GET", "/metrics") => {
            let guard = lock_or_recover(state.as_ref());
            HttpResponse {
                status_code: 200,
                status_text: "OK",
                content_type: "text/plain; version=0.0.4; charset=utf-8",
                body: guard.metrics_prometheus(),
            }
        }

        ("GET", "/status") => {
            let guard = lock_or_recover(state.as_ref());
            HttpResponse::ok_json(guard.status_json())
        }

        ("GET", "/p2p/peers") => {
            let guard = lock_or_recover(state.as_ref());
            let peers = guard.advertised_peers();
            HttpResponse::ok_json(peers_to_json(&peers))
        }

        ("POST", "/p2p/handshake") => {
            // CRIT-05, M-25 & H-07: Transport-keyed SHA3-256 challenge-response handshake with
            // dedicated per-IP/global rate limiting, exact-challenge dedup cache, and off-lock
            // sub-tree pre-generation. NEVER invokes consensus WOTS+ signing on HTTP requests.
            let Ok(body_str) = std::str::from_utf8(&req.body) else {
                return HttpResponse::err_json(400, "Bad Request", "body is not valid UTF-8");
            };
            let json = match parse_json(body_str) {
                Ok(v) => v,
                Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
            };
            let Some(ch_hex) = json.get_str("challenger_id_hex") else {
                return HttpResponse::err_json(400, "Bad Request", "missing 'challenger_id_hex'");
            };
            let Some(nonce_hex) = json.get_str("nonce_hex") else {
                return HttpResponse::err_json(400, "Bad Request", "missing 'nonce_hex'");
            };
            let Some(timestamp_secs) = json.get_u64("timestamp_secs") else {
                return HttpResponse::err_json(400, "Bad Request", "missing 'timestamp_secs'");
            };
            // CRIT-05: Enforce timestamp freshness window (+/- 120s) before computing any MAC.
            let now = now_secs();
            if now.abs_diff(timestamp_secs) > 120 {
                return HttpResponse::err_json(
                    400,
                    "Bad Request",
                    "stale or future timestamp_secs in handshake challenge",
                );
            }
            let (Some(ch_bytes), Some(nonce_bytes)) =
                (decode_hex_strict(ch_hex), decode_hex_strict(nonce_hex))
            else {
                return HttpResponse::err_json(400, "Bad Request", "invalid hex in handshake challenge");
            };
            if ch_bytes.len() != 32 || nonce_bytes.len() != 32 {
                return HttpResponse::err_json(
                    400,
                    "Bad Request",
                    "challenger_id_hex and nonce_hex must be 32 bytes each",
                );
            }
            let mut challenger_id = [0u8; 32];
            let mut nonce = [0u8; 32];
            challenger_id.copy_from_slice(&ch_bytes);
            nonce.copy_from_slice(&nonce_bytes);
            let challenge = HandshakeChallenge {
                challenger_id,
                nonce,
                timestamp_secs,
            };
            // CRIT-05, HIGH-12, H-20, H-21 & H-07: Enforce IP ban + strict per-IP/global
            // handshake rate limit BEFORE acquiring `transport_identity` or burning any WOTS+ leaf!
            let (responder_id, advertise_addr, local_vid, chain_id, mut hs_key, transport_arc) = {
                let mut guard = lock_or_recover(state.as_ref());
                if let Some(ip) = peer_ip
                    && guard
                        .ban_manager
                        .is_banned_with_ip(&ip.to_string(), Some(ip), now)
                {
                    return HttpResponse::err_json(
                        403,
                        "Forbidden",
                        "peer IP or subnet is banned",
                    );
                }
                if !guard.handshake_rate_limiter.allow(peer_ip, now) {
                    return HttpResponse::err_json(
                        429,
                        "Too Many Requests",
                        "H-07: /p2p/handshake per-IP or global rate limit exceeded",
                    );
                }
                let rid = derive_node_id(b"vernam-p2p-node", guard.config.node_id);
                let adv = guard.config.advertise_addr.clone();
                let lvid = guard.local_validator_key.as_ref().map(|k| k.validator_id);
                let cid = guard.chain_id;
                let t_arc = guard.ensure_transport_identity();
                let key = req
                    .peer_addr_header
                    .as_deref()
                    .and_then(|a| normalize_addr(a).ok())
                    .and_then(|norm| guard.pairwise_peer_keys.get(&norm))
                    .map(|pk| {
                        let mut h = crate::keccak::Sha3_256::new();
                        h.update(b"VRNM_P2P_PAIRWISE_HS_KEY_V1");
                        h.update(&pk.r().to_le_bytes());
                        h.update(&pk.s().to_le_bytes());
                        h.finalize()
                    })
                    .unwrap_or(guard.handshake_mac_key);
                (rid, adv, lvid, cid, key, t_arc)
            };
            let msg = challenge.canonical_bytes(&responder_id, &advertise_addr);
            let hs_mac = compute_p2p_handshake_mac(&hs_key, &msg, local_vid);
            zeroize_slice(&mut hs_key);
            // H-20 & H-07: Sign with cached-dedup + off-lock sub-tree rotation outside P2pNodeState!
            let transport_bundle = transport_arc.map(|arc| {
                ValidatorTransportIdentity::sign_handshake_challenge_off_lock(&arc, chain_id, &msg)
            });
            let resp = HandshakeResponse::build(
                &challenge,
                responder_id,
                advertise_addr,
                local_vid,
                None,
            );
            HttpResponse::ok_json(handshake_response_to_json_with_transport(
                &resp,
                &hs_mac,
                transport_bundle
                    .as_ref()
                    .map(|(tpk, tsig, tcert)| (tpk, tsig.as_ref(), tcert.as_deref())),
            ))
        }

        ("POST", "/p2p/announce") => {
            let Ok(body_str) = std::str::from_utf8(&req.body) else {
                return HttpResponse::err_json(400, "Bad Request", "body is not valid UTF-8");
            };
            let json = match parse_json(body_str) {
                Ok(v) => v,
                Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
            };
            let mut peer = match peer_info_from_json(&json) {
                Ok(p) => p,
                Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
            };
            let norm_addr = match normalize_addr(&peer.addr) {
                Ok(n) => n,
                Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
            };
            let (host, _) = match parse_host_port(&norm_addr) {
                Ok(hp) => hp,
                Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
            };

            // H-35 & H-05: NEVER call blocking `to_socket_addrs()` on an HTTP worker thread, and
            // NEVER let unsolicited uncached DNS announces bypass `MAX_PEERS` or touch the
            // priority seed/outbound dial-back queue!
            let is_literal_or_cached = host.parse::<IpAddr>().is_ok()
                || cached_or_literal_peer_ip(&norm_addr).is_some();
            if !is_literal_or_cached {
                let (hardened, already_known, table_full, peers) = {
                    let guard = lock_or_recover(state.as_ref());
                    (
                        !guard.allow_dev_faucet,
                        guard.peers.contains_key(&norm_addr),
                        guard.peers.len() >= MAX_PEERS,
                        guard.advertised_peers(),
                    )
                };
                if let Err(e) = reject_ssrf_literal_host_with_policy(&host, hardened) {
                    return HttpResponse::err_json(400, "Bad Request", &e);
                }
                if !already_known && !table_full {
                    peer.addr = norm_addr;
                    peer.healthy = false;
                    queue.push_dns_announce(peer);
                }
                return HttpResponse::ok_json(peers_to_json(&peers));
            }

            let mut guard = lock_or_recover(state.as_ref());
            // H-33: NEVER allow unauthenticated POST /p2p/announce to overwrite `node_id` or
            // `height` of an existing peer (blocks chained /p2p/announce -> /p2p/fraud banning!).
            if guard.peers.contains_key(&norm_addr) {
                let peers = guard.advertised_peers();
                return HttpResponse::ok_json(peers_to_json(&peers));
            }
            // H-08 & H-22: Keep unsolicited inbound announcements strictly in
            // `AntiEclipsePeerTable::new_table` (NEVER in active `guard.peers` or `peers.json`)
            // until outbound handshake dial-back succeeds!
            peer.healthy = false;
            let resolved_ips: Vec<IpAddr> = host
                .parse::<IpAddr>()
                .ok()
                .or_else(|| cached_or_literal_peer_ip(&norm_addr))
                .into_iter()
                .collect();
            let inserted = match guard.register_unverified_announce_candidate(peer, &resolved_ips) {
                Ok(v) => v,
                Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
            };
            let peers = guard.advertised_peers();
            drop(guard);
            if inserted {
                queue.push(GossipJob::VerifyPeerDialback { addr: norm_addr });
            }
            HttpResponse::ok_json(peers_to_json(&peers))
        }

        ("POST", "/p2p/boot_ack") => {
            // Finding 4B: Production authenticated peer boot catch-up attestation endpoint.
            // Rate-limited per peer IP + global bucket to protect validator WOTS+ leaf budget.
            {
                let mut guard = lock_or_recover(state.as_ref());
                if !guard.handshake_rate_limiter.allow(peer_ip, now_secs()) {
                    return HttpResponse::err_json(
                        429,
                        "Too Many Requests",
                        "boot_ack rate limit exceeded",
                    );
                }
            }
            let Ok(body_str) = std::str::from_utf8(&req.body) else {
                return HttpResponse::err_json(400, "Bad Request", "body is not valid UTF-8");
            };
            let json = match parse_json(body_str) {
                Ok(v) => v,
                Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
            };
            let Some(req_chain_id) = json.get_u64("chain_id") else {
                return HttpResponse::err_json(400, "Bad Request", "missing 'chain_id'");
            };
            let Some(nonce_hex) = json.get_str("boot_nonce_hex") else {
                return HttpResponse::err_json(400, "Bad Request", "missing 'boot_nonce_hex'");
            };
            let Some(nonce_raw) = decode_hex_strict(nonce_hex) else {
                return HttpResponse::err_json(400, "Bad Request", "invalid 'boot_nonce_hex'");
            };
            if nonce_raw.len() != 32 {
                return HttpResponse::err_json(
                    400,
                    "Bad Request",
                    "boot_nonce_hex must be exactly 32 bytes (64 hex chars)",
                );
            }
            let mut boot_nonce = [0u8; 32];
            boot_nonce.copy_from_slice(&nonce_raw);
            if boot_nonce == [0u8; 32] {
                return HttpResponse::err_json(400, "Bad Request", "boot_nonce must be non-zero");
            }
            let req_tip_height = json.get_u64("tip_height").unwrap_or(0);

            let guard = lock_or_recover(state.as_ref());
            if req_chain_id != guard.chain_id {
                return HttpResponse::err_json(
                    400,
                    "Bad Request",
                    &format!(
                        "chain_id mismatch: requested {req_chain_id}, local {}",
                        guard.chain_id
                    ),
                );
            }
            let Some(ref vkey) = guard.local_validator_key else {
                return HttpResponse::err_json(
                    503,
                    "Service Unavailable",
                    "local validator signing key is not configured on this peer",
                );
            };
            let target_h = if req_tip_height > 0 {
                req_tip_height
            } else {
                guard.height
            };
            let Some((hdr, qc)) = guard.qc_headers.get(&target_h) else {
                return HttpResponse::err_json(
                    404,
                    "Not Found",
                    &format!("no certified QC header available at height {target_h}"),
                );
            };
            let is_frozen = guard.is_safety_or_kernel_frozen();
            let ack = match crate::storage::HashOtsBootStatusAck::try_sign(
                vkey,
                guard.chain_id,
                boot_nonce,
                hdr.height,
                hdr.header_hash(),
                is_frozen,
            ) {
                Ok(a) => a,
                Err(e) => {
                    return HttpResponse::err_json(
                        503,
                        "Service Unavailable",
                        &format!("failed to sign boot_ack: {e}"),
                    );
                }
            };
            let body = format!(
                "{{\"validator_id\":{},\"chain_id\":{},\"boot_nonce_hex\":\"{}\",\"tip_height\":{},\"tip_header_hash_hex\":\"{}\",\"safety_frozen\":{},\"ots_sig_hex\":\"{}\",\"header_hex\":\"{}\",\"qc_hex\":\"{}\"}}",
                ack.validator_id,
                ack.chain_id,
                hex_encode(&ack.boot_nonce),
                ack.tip_height,
                hex_encode(&ack.tip_header_hash),
                ack.safety_frozen,
                hex_encode(&ack.signature.ots_sig_bytes),
                hex_encode(&hdr.to_bytes()),
                hex_encode(&qc.to_bytes()),
            );
            HttpResponse::ok_json(body)
        }

        ("GET", "/p2p/blocks") => {
            let from_height = req
                .query_param("from")
                .and_then(|s| s.parse::<u64>().ok())
                .unwrap_or(1);
            let limit = req
                .query_param("limit")
                .and_then(|s| s.parse::<usize>().ok())
                .unwrap_or(MAX_BLOCKS_PER_PAGE)
                .clamp(1, MAX_BLOCKS_PER_PAGE);
            let guard = lock_or_recover(state.as_ref());
            let blocks = guard.blocks_from_paginated(from_height, limit);
            HttpResponse::ok_json(blocks_to_json(&blocks))
        }

        ("GET", "/p2p/blocks_qc") => {
            // HIGH-13: Return QC-certified `(block, header_hex, qc_hex)` bundles for hardened/
            // committee catch-up sync so peers can verify full BFT QCs via `certify_and_accept_qc_block`.
            let from_height = req
                .query_param("from")
                .and_then(|s| s.parse::<u64>().ok())
                .unwrap_or(1);
            let limit = req
                .query_param("limit")
                .and_then(|s| s.parse::<usize>().ok())
                .unwrap_or(MAX_BLOCKS_PER_PAGE)
                .clamp(1, MAX_BLOCKS_PER_PAGE);
            let guard = lock_or_recover(state.as_ref());
            let blocks = guard.blocks_from_paginated(from_height, limit);
            let mut out = String::from("[");
            let mut emitted = 0usize;
            for b in &blocks {
                if let Some((hdr, qc)) = guard.qc_headers.get(&b.height) {
                    if emitted > 0 {
                        out.push(',');
                    }
                    out.push_str(&format!(
                        "{{\"block\":{},\"header_hex\":\"{}\",\"qc_hex\":\"{}\"}}",
                        b.to_json(),
                        hex_encode(&hdr.to_bytes()),
                        hex_encode(&qc.to_bytes()),
                    ));
                    emitted += 1;
                }
            }
            out.push(']');
            HttpResponse::ok_json(out)
        }

        ("POST", "/p2p/block_qc") => {
            // HIGH-13: QC-certified block ingress for hardened/committee nodes.
            let Ok(body_str) = std::str::from_utf8(&req.body) else {
                return HttpResponse::err_json(400, "Bad Request", "body is not valid UTF-8");
            };
            let json = match parse_json(body_str) {
                Ok(v) => v,
                Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
            };
            let Some(block_val) = json.get("block") else {
                return HttpResponse::err_json(400, "Bad Request", "missing 'block' object");
            };
            let block = match P2pBlock::from_json_value(block_val) {
                Ok(b) => b,
                Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
            };
            let Some(h_raw) = json.get_str("header_hex").and_then(decode_hex_strict) else {
                return HttpResponse::err_json(400, "Bad Request", "missing or invalid 'header_hex'");
            };
            let Some(q_raw) = json.get_str("qc_hex").and_then(decode_hex_strict) else {
                return HttpResponse::err_json(400, "Bad Request", "missing or invalid 'qc_hex'");
            };
            let Some(header) = BlockHeader::from_slice(&h_raw) else {
                return HttpResponse::err_json(400, "Bad Request", "malformed BlockHeader");
            };
            let Some(qc) = QuorumCertificate::from_bytes(&q_raw) else {
                return HttpResponse::err_json(400, "Bad Request", "malformed QuorumCertificate");
            };
            let full_hdr_hash = header.full_header_hash();
            let canonical_tag_hex = hex_encode(&header.header_hash()[0..16]);
            // H-21 & HIGH-3: Deduplicate strictly on `full_header_hash()` (NOT truncated
            // `header_hash()[0..16]`), snapshot public validator keys under a short lock, and run
            // expensive untrusted WOTS+ QC signature verification OUTSIDE the global mutex!
            let precheck = {
                let guard = lock_or_recover(state.as_ref());
                if guard.seen_qc_full_hashes.contains(&full_hdr_hash) {
                    Ok(None)
                } else if guard.is_safety_or_kernel_frozen() {
                    Err("local safety freeze active: refusing QC block certification".to_string())
                } else if block.height != header.height {
                    Err(format!(
                        "M-24: QC header height {} != block height {}",
                        header.height, block.height
                    ))
                } else {
                    let expected_tx_root = block.compute_tx_root();
                    if !crate::safety_finality::ct_eq_32(&header.tx_root, &expected_tx_root) {
                        Err(format!(
                            "M-24: QC header tx_root does not match block transactions at height {}",
                            header.height
                        ))
                    } else {
                        let reg_snap =
                            snapshot_public_validator_registry(&guard.validator_auth_registry);
                        let active_comm: Option<BTreeSet<u64>> = if guard.validator_keys_explicit {
                            Some(reg_snap.ots_keys.keys().copied().collect())
                        } else {
                            None
                        };
                        let height_already_locked = guard.qc_headers.contains_key(&header.height)
                            || guard.finality_guard.locked_header(header.height).is_some();
                        Ok(Some((
                            reg_snap,
                            guard.finality_guard.quorum(),
                            active_comm,
                            guard.finality_guard.slashed_equivocators().clone(),
                            height_already_locked,
                        )))
                    }
                }
            };
            let Some((reg_snap, quorum, active_comm, slashed_snap, height_already_locked)) =
                (match precheck {
                    Ok(v) => v,
                    Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
                })
            else {
                return HttpResponse::ok_json(format!(
                    "{{\"status\":\"duplicate\",\"height\":{},\"block_tag\":\"{canonical_tag_hex}\"}}",
                    block.height
                ));
            };
            // Verify untrusted WOTS+ QC signatures outside the global mutex (H-21).
            // HIGH-3(3): When `height_already_locked` is true, do NOT let already-slashed signers
            // pre-reject a conflicting QC before `certify_and_accept_qc_block` can extract
            // equivocation proofs against the remaining Byzantine co-signers and latch Freeze!
            let empty_excluded = BTreeSet::new();
            let pre_excluded = if height_already_locked {
                &empty_excluded
            } else {
                &slashed_snap
            };
            if let Err(e) = qc.verify(
                &header,
                quorum,
                active_comm.as_ref(),
                pre_excluded,
                &reg_snap,
            ) {
                return HttpResponse::err_json(
                    400,
                    "Bad Request",
                    &format!("QC finality verification failed: {e}"),
                );
            }
            let accepted = {
                let mut guard = lock_or_recover(state.as_ref());
                match guard.certify_and_accept_qc_block(block.clone(), header, qc) {
                    Ok(acc) => acc,
                    Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
                }
            };
            let status_str = if accepted { "accepted" } else { "duplicate" };
            HttpResponse::ok_json(format!(
                "{{\"status\":\"{status_str}\",\"height\":{},\"block_tag\":\"{canonical_tag_hex}\"}}",
                block.height
            ))
        }

        ("POST", "/p2p/register") => {
            // C-29 & C-03: Disable unauthenticated /p2p/register on hardened and mainnet nodes!
            if cfg!(feature = "mainnet") || !lock_or_recover(state.as_ref()).allow_dev_faucet {
                return HttpResponse::err_json(
                    403,
                    "Forbidden",
                    "unauthenticated POST /p2p/register is disabled on hardened nodes; sign offline and POST /tx/signed",
                );
            }
            let Ok(body_str) = std::str::from_utf8(&req.body) else {
                return HttpResponse::err_json(400, "Bad Request", "body is not valid UTF-8");
            };
            let json = match parse_json(body_str) {
                Ok(v) => v,
                Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
            };
            let Some(account_id) = json.get_u32("account_id") else {
                return HttpResponse::err_json(
                    400,
                    "Bad Request",
                    "missing or invalid u32 field 'account_id'",
                );
            };

            if let Some(keys_arr) = json.get_array("keys") {
                let mut parsed_keys = Vec::with_capacity(keys_arr.len());
                for item in keys_arr {
                    let Some(page_id) = item.get_u64("page_id") else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "each key entry requires u64 'page_id'",
                        );
                    };
                    let Some(r_hex) = item.get_str("r") else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "each key entry requires hex string 'r'",
                        );
                    };
                    let Some(s_hex) = item.get_str("s") else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "each key entry requires hex string 's'",
                        );
                    };
                    let r = match parse_field_hex(r_hex, "r") {
                        Ok(v) => v,
                        Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
                    };
                    let s = match parse_field_hex(s_hex, "s") {
                        Ok(v) => v,
                        Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
                    };
                    parsed_keys.push((page_id, r, s));
                }

                let mut guard = lock_or_recover(state.as_ref());
                if guard.ots_auth_roots.contains_key(&account_id) {
                    return HttpResponse::err_json(
                        403,
                        "Forbidden",
                        "account is protected by non-custodial OTS root; CW-MAC registration forbidden",
                    );
                }
                // H-33: Require balance_of(account_id) == 0 before allowing initial unauthenticated registration!
                let already_claimed = guard.registered_accounts.contains(&account_id)
                    || guard.balance_of(account_id) > 0
                    || guard.sender_auth_keys.keys().any(|&(a, _)| a == account_id)
                    || guard.used_pages.iter().any(|&(a, _)| a == account_id);
                if already_claimed {
                    // H-33: Existing accounts MUST authenticate refills with AUTH_DOMAIN_REGISTER!
                    let Some(auth_page_id) = json.get_u64("auth_page_id") else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "account already registered; refill requires 'auth_page_id' and 'auth_tag'",
                        );
                    };
                    let Some(auth_tag_hex) = json.get_str("auth_tag") else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "account already registered; refill requires 'auth_page_id' and 'auth_tag'",
                        );
                    };
                    let Some(claimed_tag) = hex_decode_16(auth_tag_hex) else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "invalid 32-hex 'auth_tag'",
                        );
                    };
                    // H-3: Reject any auth_page_id already recorded in `used_pages`!
                    if guard.used_pages.contains(&(account_id, auth_page_id)) {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "auth_page_id already consumed",
                        );
                    }
                    let Some(&(auth_r, auth_s)) =
                        guard.sender_auth_keys.get(&(account_id, auth_page_id))
                    else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "unknown or already-consumed auth_page_id for refill",
                        );
                    };
                    let mut batch_buf = Vec::with_capacity(parsed_keys.len() * 40);
                    for &(pid, r, s) in &parsed_keys {
                        batch_buf.extend_from_slice(&pid.to_le_bytes());
                        batch_buf.extend_from_slice(&r.to_le_bytes());
                        batch_buf.extend_from_slice(&s.to_le_bytes());
                    }
                    let batch_digest = crate::keccak::sha3_256(&batch_buf);
                    let expected = compute_p2p_register_auth_tag(
                        account_id,
                        auth_page_id,
                        &batch_digest,
                        auth_r,
                        auth_s,
                    );
                    if !ct_eq_16(&claimed_tag, &expected) {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "invalid AUTH_DOMAIN_REGISTER tag for account refill",
                        );
                    }
                    guard.burn_sender_auth_key(account_id, auth_page_id);
                    guard.used_pages.insert((account_id, auth_page_id));
                    // L-01: Persist burned one-time CW-MAC refill key immediately even if
                    // subsequent key registration fails so restarts never resurrect the burned key!
                    guard.persist_address_state();
                }
                let registered = match guard.register_sender_auth_keys(account_id, &parsed_keys) {
                    Ok(n) => n,
                    Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
                };
                // H-33: Persist registered_accounts & sender_auth_keys in MAC-authenticated address_state.bin!
                guard.persist_address_state();
                HttpResponse::ok_json(format!(
                    "{{\"status\":\"registered\",\"account_id\":{account_id},\"registered\":{registered}}}"
                ))
            } else {
                let count = json.get_u64("count").unwrap_or(16) as usize;
                let mut guard = lock_or_recover(state.as_ref());
                if guard.ots_auth_roots.contains_key(&account_id) {
                    return HttpResponse::err_json(
                        403,
                        "Forbidden",
                        "account is protected by non-custodial OTS root; CW-MAC registration forbidden",
                    );
                }
                // H-33: Require balance_of(account_id) == 0 before allowing initial unauthenticated registration!
                let already_claimed = guard.registered_accounts.contains(&account_id)
                    || guard.balance_of(account_id) > 0
                    || guard.sender_auth_keys.keys().any(|&(a, _)| a == account_id)
                    || guard.used_pages.iter().any(|&(a, _)| a == account_id);
                if already_claimed {
                    let Some(auth_page_id) = json.get_u64("auth_page_id") else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "account already registered; refill requires 'auth_page_id' and 'auth_tag'",
                        );
                    };
                    let Some(auth_tag_hex) = json.get_str("auth_tag") else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "account already registered; refill requires 'auth_page_id' and 'auth_tag'",
                        );
                    };
                    let Some(claimed_tag) = hex_decode_16(auth_tag_hex) else {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            "invalid 32-hex 'auth_tag'",
                        );
                    };
                    // H-3: Reject any auth_page_id already recorded in `used_pages`!
                    if guard.used_pages.contains(&(account_id, auth_page_id)) {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "auth_page_id already consumed",
                        );
                    }
                    let Some(&(auth_r, auth_s)) =
                        guard.sender_auth_keys.get(&(account_id, auth_page_id))
                    else {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "unknown or already-consumed auth_page_id for refill",
                        );
                    };
                    let batch_digest =
                        crate::keccak::sha3_256(&(count as u64).to_le_bytes());
                    let expected = compute_p2p_register_auth_tag(
                        account_id,
                        auth_page_id,
                        &batch_digest,
                        auth_r,
                        auth_s,
                    );
                    if !ct_eq_16(&claimed_tag, &expected) {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "invalid AUTH_DOMAIN_REGISTER tag for account refill",
                        );
                    }
                    guard.burn_sender_auth_key(account_id, auth_page_id);
                    guard.used_pages.insert((account_id, auth_page_id));
                    // L-01: Persist burned one-time CW-MAC refill key immediately even if
                    // subsequent key generation fails so restarts never resurrect the burned key!
                    guard.persist_address_state();
                }
                let start_page_id = json.get_u64("start_page_id").unwrap_or_else(|| {
                    let max_used = guard
                        .used_pages
                        .iter()
                        .filter(|&&(a, _)| a == account_id)
                        .map(|&(_, p)| p)
                        .max()
                        .unwrap_or(0);
                    let max_reg = guard
                        .sender_auth_keys
                        .keys()
                        .filter(|&&(a, _)| a == account_id)
                        .map(|&(_, p)| p)
                        .max()
                        .unwrap_or(0);
                    max_used.max(max_reg).saturating_add(1)
                });
                let generated = match guard.generate_and_register_sender_auth_keys(
                    account_id,
                    start_page_id,
                    count,
                ) {
                    Ok(k) => k,
                    Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
                };
                // H-33: Persist registered_accounts & sender_auth_keys in MAC-authenticated address_state.bin!
                guard.persist_address_state();
                let mut keys_json = String::from("[");
                for (i, &(page_id, r, s)) in generated.iter().enumerate() {
                    if i > 0 {
                        keys_json.push(',');
                    }
                    keys_json.push_str(&format!(
                        "{{\"page_id\":{page_id},\"r\":\"{r:032x}\",\"s\":\"{s:032x}\"}}"
                    ));
                }
                keys_json.push(']');
                HttpResponse::ok_json(format!(
                    "{{\"status\":\"registered\",\"account_id\":{account_id},\"registered\":{},\"keys\":{keys_json}}}",
                    generated.len()
                ))
            }
        }

        ("POST", "/p2p/tx") => {
            let tx = match parse_tx_from_request(req) {
                Ok(t) => t,
                Err(reject) => return reject.to_http_response(),
            };

            let (block, sender_bal, recip_bal, peer_count) = {
                let mut guard = lock_or_recover(state.as_ref());
                match guard.commit_local_tx_typed(tx.clone()) {
                    Ok(blk) => {
                        let s_bal = guard.balance_of(tx.sender);
                        let r_bal = guard.balance_of(tx.recipient);
                        let p_cnt = guard.healthy_peer_count();
                        (blk, s_bal, r_bal, p_cnt)
                    }
                    Err(reject) => return reject.to_http_response(),
                }
            };

            queue.push(GossipJob::BroadcastBlock {
                block: block.clone(),
                exclude_proposer_id: None,
            });

            HttpResponse::ok_json(format!(
                "{{\"status\":\"committed\",\"block_height\":{},\"block_tag\":\"{}\",\"sender\":{},\"recipient\":{},\"amount\":{},\"page_id\":{},\"nonce\":{},\"auth_tag\":\"{}\",\"sender_balance\":{},\"recipient_balance\":{},\"peers_notified\":{}}}",
                block.height,
                block.block_tag_hex,
                tx.sender,
                tx.recipient,
                tx.amount,
                tx.page_id,
                tx.nonce,
                hex_encode(&tx.auth_tag),
                sender_bal,
                recip_bal,
                peer_count
            ))
        }

        ("POST", "/p2p/block") => {
            let Ok(body_str) = std::str::from_utf8(&req.body) else {
                return HttpResponse::err_json(400, "Bad Request", "body is not valid UTF-8");
            };
            let json = match parse_json(body_str) {
                Ok(v) => v,
                Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
            };
            let block = match P2pBlock::from_json_value(&json) {
                Ok(b) => b,
                Err(e) => {
                    if e.contains("auth_tag") {
                        return HttpResponse::err_json(401, "Unauthorized", &e);
                    }
                    return HttpResponse::err_json(400, "Bad Request", &e);
                }
            };

            let outcome = {
                let mut guard = lock_or_recover(state.as_ref());
                match guard.apply_remote_block_with_peer_auth(
                    block.clone(),
                    req.peer_addr_header.as_deref(),
                    req.peer_mac_header.as_deref(),
                ) {
                    Ok(o) => o,
                    Err(reject) => return reject.to_http_response(),
                }
            };

            match outcome {
                ApplyBlockOutcome::Accepted => {
                    queue.push(GossipJob::BroadcastBlock {
                        block: block.clone(),
                        exclude_proposer_id: Some(block.proposer_id),
                    });
                    HttpResponse::ok_json(format!(
                        "{{\"status\":\"accepted\",\"height\":{},\"block_tag\":\"{}\"}}",
                        block.height, block.block_tag_hex
                    ))
                }
                ApplyBlockOutcome::Duplicate => HttpResponse::ok_json(format!(
                    "{{\"status\":\"duplicate\",\"height\":{},\"block_tag\":\"{}\"}}",
                    block.height, block.block_tag_hex
                )),
                ApplyBlockOutcome::NeedSync {
                    local_height,
                    incoming_height,
                } => {
                    queue.push(GossipJob::CatchUpSync);
                    HttpResponse::json(
                        202,
                        "Accepted",
                        format!(
                            "{{\"status\":\"sync_required\",\"local_height\":{},\"incoming_height\":{}}}",
                            local_height, incoming_height
                        ),
                    )
                }
            }
        }

        ("POST", "/faucet") => {
            if cfg!(feature = "mainnet") || !lock_or_recover(state.as_ref()).allow_dev_faucet {
                return HttpResponse::err_json(
                    403,
                    "Forbidden",
                    "devnet /faucet is disabled on hardened P2P nodes",
                );
            }
            let Ok(body_str) = std::str::from_utf8(&req.body) else {
                return HttpResponse::err_json(400, "Bad Request", "body is not valid UTF-8");
            };
            let json = match parse_json(body_str) {
                Ok(v) => v,
                Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
            };
            let Some(account_id) = json
                .get_u32("account_id")
                .or_else(|| json.get_u32("recipient"))
            else {
                return HttpResponse::err_json(
                    400,
                    "Bad Request",
                    "missing or invalid u32 field 'account_id'",
                );
            };
            let Some(amount) = json
                .get_u64("amount")
                .or_else(|| json.get_u64("express"))
                .or_else(|| json.get_u64("express_amount"))
            else {
                return HttpResponse::err_json(
                    400,
                    "Bad Request",
                    "missing or invalid u64 field 'amount'",
                );
            };

            let (block, new_balance, peer_count) = {
                let mut guard = lock_or_recover(state.as_ref());
                match guard.commit_faucet(account_id, amount) {
                    Ok(blk) => {
                        let bal = guard.balance_of(account_id);
                        let p_cnt = guard.healthy_peer_count();
                        (blk, bal, p_cnt)
                    }
                    Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
                }
            };

            queue.push(GossipJob::BroadcastBlock {
                block: block.clone(),
                exclude_proposer_id: None,
            });

            HttpResponse::ok_json(format!(
                "{{\"status\":\"credited\",\"account_id\":{},\"amount\":{},\"balance\":{},\"block_height\":{},\"block_tag\":\"{}\",\"peers_notified\":{}}}",
                account_id, amount, new_balance, block.height, block.block_tag_hex, peer_count
            ))
        }

        ("GET", p) if p.starts_with("/balance/") => {
            let id_str = &p["/balance/".len()..];
            let Ok(account_id) = id_str.parse::<u32>() else {
                return HttpResponse::err_json(400, "Bad Request", "invalid account_id in path");
            };
            let guard = lock_or_recover(state.as_ref());
            let balance = guard.balance_of(account_id);
            HttpResponse::ok_json(format!(
                "{{\"account_id\":{},\"balance\":{},\"height\":{},\"node_id\":{}}}",
                account_id, balance, guard.height, guard.config.node_id
            ))
        }

        ("GET", p) if p.starts_with("/account/") => {
            let id_str = &p["/account/".len()..];
            if let Ok((net, addr)) = VernamAddress::from_bech32m(id_str)
                .or_else(|_| VernamAddress::from_hex(id_str).map(|a| (Network::Testnet, a)))
            {
                let guard = lock_or_recover(state.as_ref());
                let balance = guard.address_balances.get(&addr).copied().unwrap_or(0);
                let min_unused_leaf = guard.spent_leaf_registry.min_unused_leaf(&addr);
                let uss_slots = guard.uss_verifier_store.remaining_slots(*addr.as_bytes());
                return HttpResponse::ok_json(format!(
                    "{{\"address\":\"{}\",\"balance\":{},\"min_unused_leaf\":{},\"next_nonce\":{},\"spent_leaves\":{},\"uss_slots_installed\":{},\"height\":{},\"chain_id\":{},\"node_id\":{}}}",
                    addr.to_bech32m(net),
                    balance,
                    min_unused_leaf,
                    min_unused_leaf,
                    min_unused_leaf,
                    uss_slots,
                    guard.height,
                    guard.chain_id,
                    guard.config.node_id
                ));
            }
            let Ok(account_id) = id_str.parse::<u32>() else {
                return HttpResponse::err_json(
                    400,
                    "Bad Request",
                    "invalid account_id or Bech32m address in path",
                );
            };
            let guard = lock_or_recover(state.as_ref());
            let balance = guard.balance_of(account_id);
            let ots_root_hex = guard
                .ots_auth_roots
                .get(&account_id)
                .map(|r| {
                    let mut s = String::with_capacity(64);
                    for b in r {
                        s.push_str(&format!("{b:02x}"));
                    }
                    format!("\"{s}\"")
                })
                .unwrap_or_else(|| "null".to_string());
            HttpResponse::ok_json(format!(
                "{{\"account_id\":{},\"balance\":{},\"height\":{},\"ots_root\":{},\"node_id\":{}}}",
                account_id, balance, guard.height, ots_root_hex, guard.config.node_id
            ))
        }

        ("GET", "/p2p/headers") => {
            let from_height = req
                .query_param("from")
                .and_then(|s| s.parse::<u64>().ok())
                .unwrap_or(1);
            let limit = req
                .query_param("limit")
                .and_then(|s| s.parse::<usize>().ok())
                .unwrap_or(MAX_BLOCKS_PER_PAGE)
                .clamp(1, MAX_BLOCKS_PER_PAGE);
            let guard = lock_or_recover(state.as_ref());
            let blocks = guard.blocks_from_paginated(from_height, limit);
            let mut out = String::from("[");
            let mut emitted = 0usize;
            if !blocks.is_empty() {
                for b in &blocks {
                    if emitted > 0 {
                        out.push(',');
                    }
                    // H-36: Emit certified `header_hex` and `qc_hex` alongside block metadata so
                    // `StatelessRpcGateway`'s embedded `LightClient` can cryptographically sync!
                    let qc_fields = guard.qc_headers.get(&b.height).map(|(hdr, qc)| {
                        format!(
                            ",\"header_hex\":\"{}\",\"qc_hex\":\"{}\"",
                            hex_encode(&hdr.to_bytes()),
                            hex_encode(&qc.to_bytes())
                        )
                    });
                    out.push_str(&format!(
                        "{{\"height\":{},\"proposer_id\":{},\"prev_tag\":\"{}\",\"block_tag\":\"{}\",\"tx_count\":{},\"timestamp_secs\":{}{}}}",
                        b.height,
                        b.proposer_id,
                        b.prev_tag_hex,
                        b.block_tag_hex,
                        b.txs.len(),
                        b.timestamp_secs,
                        qc_fields.as_deref().unwrap_or(""),
                    ));
                    emitted += 1;
                }
            } else {
                for (&h, (hdr, qc)) in guard.qc_headers.range(from_height..).take(limit) {
                    if emitted > 0 {
                        out.push(',');
                    }
                    out.push_str(&format!(
                        "{{\"height\":{},\"proposer_id\":{},\"prev_tag\":\"{}\",\"block_tag\":\"{}\",\"tx_count\":0,\"timestamp_secs\":{},\"header_hex\":\"{}\",\"qc_hex\":\"{}\"}}",
                        h,
                        hdr.proposer_id,
                        hex_encode(&hdr.prev_header_hash[..16]),
                        hex_encode(&hdr.header_hash()[..16]),
                        hdr.timestamp_secs,
                        hex_encode(&hdr.to_bytes()),
                        hex_encode(&qc.to_bytes()),
                    ));
                    emitted += 1;
                }
            }
            out.push(']');
            HttpResponse::ok_json(out)
        }

        ("GET", "/p2p/checkpoint") => {
            let guard = lock_or_recover(state.as_ref());
            HttpResponse::ok_json(format!(
                "{{\"height\":{},\"tip_tag\":\"{}\",\"max_reorg_depth\":{},\"safety_frozen\":{},\"fraud_proof_count\":{},\"node_id\":{}}}",
                guard.height,
                hex_encode(&guard.tip_tag),
                guard.finality_guard.max_reorg_depth(),
                guard.finality_guard.is_safety_frozen(),
                guard.fraud_proof_log.len(),
                guard.config.node_id
            ))
        }

        ("POST", "/p2p/fraud") => {
            // C-29: Require a cryptographically verified `EquivocationProof` (`proof_hex`) before
            // recording fraud or banning any peer! Never trust unverified `{kind, height, peer_addr}`.
            let Ok(body_str) = std::str::from_utf8(&req.body) else {
                return HttpResponse::err_json(400, "Bad Request", "body is not valid UTF-8");
            };
            let json = match parse_json(body_str) {
                Ok(v) => v,
                Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
            };
            let Some(proof_hex) = json.get_str("proof_hex") else {
                return HttpResponse::err_json(
                    400,
                    "Bad Request",
                    "missing hex field 'proof_hex' (cryptographic EquivocationProof required; unverified peer banning rejected)",
                );
            };
            // C-13: Safe ASCII hex decode (ZERO UTF-8 byte-index slicing panics!).
            let Some(raw) = decode_hex_strict(proof_hex) else {
                return HttpResponse::err_json(400, "Bad Request", "invalid hex 'proof_hex'");
            };
            let Some(proof) = EquivocationProof::from_compact_bytes(&raw) else {
                return HttpResponse::err_json(
                    400,
                    "Bad Request",
                    "malformed compact EquivocationProof in 'proof_hex'",
                );
            };
            let offender_addr = json.get_str("peer_addr").map(|s| s.to_string());
            let pid = proof.proof_id();
            let height = proof.height;
            let offender_vid = proof.validator_id;
            // H-21: Snapshot ONLY the offender's public key under a short lock and execute
            // expensive double-WOTS+ `proof.verify` COMPLETELY OUTSIDE the global mutex!
            let single_reg_opt = {
                let guard = lock_or_recover(state.as_ref());
                if guard.seen_fraud_proof_ids.contains(&pid) {
                    return HttpResponse::ok_json(format!(
                        "{{\"status\":\"duplicate\",\"kind\":\"equivocation\",\"validator_id\":{},\"height\":{},\"fraud_proof_count\":{}}}",
                        offender_vid,
                        height,
                        guard.fraud_proof_log.len()
                    ));
                }
                if guard
                    .finality_guard
                    .slashed_equivocators()
                    .contains(&offender_vid)
                {
                    return HttpResponse::ok_json(format!(
                        "{{\"status\":\"already_slashed\",\"kind\":\"equivocation\",\"validator_id\":{},\"height\":{},\"fraud_proof_count\":{}}}",
                        offender_vid,
                        height,
                        guard.fraud_proof_log.len()
                    ));
                }
                let mut reg = ValidatorAuthRegistry::new();
                if let Some(pk) = guard.validator_auth_registry.ots_keys.get(&offender_vid) {
                    reg.register_public_key(pk.clone());
                    Some(reg)
                } else {
                    None
                }
            };
            let Some(single_reg) = single_reg_opt else {
                return HttpResponse::err_json(
                    401,
                    "Unauthorized",
                    "cryptographic EquivocationProof verification failed: unknown validator_id",
                );
            };
            if let Err(e) = proof.verify(&single_reg) {
                return HttpResponse::err_json(
                    401,
                    "Unauthorized",
                    &format!("cryptographic EquivocationProof verification failed: {e}"),
                );
            }
            let mut guard = lock_or_recover(state.as_ref());
            if guard.seen_fraud_proof_ids.contains(&pid) {
                return HttpResponse::ok_json(format!(
                    "{{\"status\":\"duplicate\",\"kind\":\"equivocation\",\"validator_id\":{},\"height\":{},\"fraud_proof_count\":{}}}",
                    offender_vid,
                    height,
                    guard.fraud_proof_log.len()
                ));
            }
            if guard
                .finality_guard
                .slashed_equivocators()
                .contains(&offender_vid)
            {
                return HttpResponse::ok_json(format!(
                    "{{\"status\":\"already_slashed\",\"kind\":\"equivocation\",\"validator_id\":{},\"height\":{},\"fraud_proof_count\":{}}}",
                    offender_vid,
                    height,
                    guard.fraud_proof_log.len()
                ));
            }
            // M-2: Propagate FinalityGuard::submit_fraud_proof errors instead of discarding them!
            let submit_res = {
                let P2pNodeState {
                    finality_guard,
                    validator_auth_registry,
                    ..
                } = &mut *guard;
                finality_guard.submit_fraud_proof(
                    FraudProof::Equivocation(proof),
                    validator_auth_registry,
                )
            };
            if let Err(e) = submit_res {
                return HttpResponse::err_json(
                    400,
                    "Bad Request",
                    &format!("FinalityGuard rejected fraud proof: {e}"),
                );
            }
            if guard.finality_guard.is_safety_frozen()
                && let Some(ref mut dk) = guard.durable_kernel
            {
                if let Err(freeze_err) =
                    dk.latch_safety_freeze("P2P verified fraud proof Emergency Safety Freeze")
                {
                    guard.push_event(format!(
                        "CRITICAL: DurableKernel latch_safety_freeze failed on fraud proof: {freeze_err}"
                    ));
                }
            }
            if guard.seen_fraud_proof_ids.len() >= 4_096 {
                if let Some(&first) = guard.seen_fraud_proof_ids.iter().next() {
                    guard.seen_fraud_proof_ids.remove(&first);
                }
            }
            guard.seen_fraud_proof_ids.insert(pid);
            if guard.fraud_proof_log.len() >= 4_096 {
                guard.fraud_proof_log.remove(0);
            }
            // M-2: Store compact canonical proof metadata instead of raw untrusted `body_str`
            // (eliminating the up to 16 GiB RAM/disk exhaustion amplification vector).
            let pid_hex = hex_encode(&pid);
            guard.fraud_proof_log.push(format!(
                "{{\"kind\":\"equivocation\",\"validator_id\":{offender_vid},\"height\":{height},\"proof_id\":\"{pid_hex}\"}}"
            ));
            guard.push_event(format!(
                "FRAUD PROOF (equivocation) VERIFIED for V{offender_vid} at height {height}"
            ));
            // M-25 & LOW-1: Auto-ban ALL peer addresses whose cryptographically verified handshake
            // `validator_id` matches `offender_vid` (even when optional `"peer_addr"` is omitted so
            // an equivocator can NEVER evade banning by front-running `/p2p/fraud` without `peer_addr`!).
            let mut matched_addrs: Vec<String> = guard
                .verified_peer_validators
                .iter()
                .filter_map(|(a, &vid)| if vid == offender_vid { Some(a.clone()) } else { None })
                .collect();
            if let Some(addr) = offender_addr
                && let Ok(norm) = normalize_addr(&addr)
                && guard.verified_peer_validators.get(&norm).copied() == Some(offender_vid)
                && !matched_addrs.contains(&norm)
            {
                matched_addrs.push(norm);
            }
            for ban_addr in matched_addrs {
                guard.record_peer_offense(&ban_addr, BanReason::Equivocation);
            }
            // H-28: Atomically persist updated FinalityGuard freeze state, slashed equivocators,
            // fraud proof log, and peer bans so restarts NEVER unfreeze or forget slashed peers!
            guard.persist_address_state();
            HttpResponse::ok_json(format!(
                "{{\"status\":\"accepted\",\"kind\":\"equivocation\",\"validator_id\":{},\"height\":{},\"fraud_proof_count\":{}}}",
                offender_vid,
                height,
                guard.fraud_proof_log.len()
            ))
        }

        ("POST", "/tx/signed") => {
            // Self-verifying signed transaction ingress:
            // Path A: Cryptographic `SignedTx` (`signed_tx_hex`) across AuthTier::ItUss / OtsHash / HybridDual.
            // Path B: Legacy `P2pTx` + optional `nullifier` for backward-compatible tests.
            let Ok(body_str) = std::str::from_utf8(&req.body) else {
                return HttpResponse::err_json(400, "Bad Request", "body is not valid UTF-8");
            };
            let json = match parse_json(body_str) {
                Ok(v) => v,
                Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
            };
            if let Some(signed_hex) = json.get_str("signed_tx_hex") {
                // C-13: Safe ASCII hex decode (ZERO UTF-8 byte-index slicing panics!).
                let Some(raw) = decode_hex_strict(signed_hex) else {
                    return HttpResponse::err_json(400, "Bad Request", "invalid hex 'signed_tx_hex'");
                };
                let signed = match SignedTx::from_bytes(&raw) {
                    Ok(s) => s,
                    Err(e) => {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            &format!("malformed SignedTx: {e}"),
                        );
                    }
                };
                // Enforce strict transaction domain separation, non-zero amount, and minimum fee (H-26).
                let min_fee = match signed.tx.domain {
                    TxDomain::Express | TxDomain::P2pTx => {
                        if signed.tx.amount == 0 {
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                "Express/P2pTx SignedTx must carry amount > 0",
                            );
                        }
                        DEFAULT_EXPRESS_FEE
                    }
                    TxDomain::Shielded => {
                        // HIGH-06: Never silently burn user fees on TxDomain::Shielded SignedTx
                        // without settling shielded notes! Fail closed BEFORE burning OTS/USS
                        // leaves or deducting fees and direct callers to the SPDZ shielded endpoint.
                        return HttpResponse::err_json(
                            501,
                            "Not Implemented",
                            "TxDomain::Shielded SignedTx settlement is not supported on POST /tx/signed (refusing to burn user fees without settling shielded notes); submit shielded transfers via the SPDZ shielded endpoint POST /tx/shielded",
                        );
                    }
                    other => {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            &format!(
                                "invalid TxDomain {:?} for POST /tx/signed balance transfer",
                                other
                            ),
                        );
                    }
                };
                if signed.tx.fee < min_fee {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        &format!(
                            "insufficient fee: got {} vern, minimum lane fee is {min_fee} vern",
                            signed.tx.fee
                        ),
                    );
                }
                if signed.tx.domain != TxDomain::Shielded && signed.tx.sender == signed.tx.recipient
                {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "self-transfer forbidden",
                    );
                }
                let total_debit = match signed.tx.amount.checked_add(signed.tx.fee) {
                    Some(v) => v,
                    None => {
                        return HttpResponse::err_json(400, "Bad Request", "amount + fee overflow");
                    }
                };
                let slot_idx = signed_tx_slot_index(&signed);
                let nullifier = compute_tx_nullifier(signed.tx.sender.as_bytes(), slot_idx);
                // H-21: Read minimal validation inputs under a short lock and execute expensive
                // untrusted WOTS+ signature verification COMPLETELY OUTSIDE the global mutex
                // (and BEFORE any `SpentLeafRegistry` / `UssVerifierKeyStore` serialization clone!).
                let (pre_chain_id, pre_height) = {
                    let guard = lock_or_recover(state.as_ref());
                    if guard.is_safety_or_kernel_frozen() {
                        return HttpResponse::err_json(
                            503,
                            "Service Unavailable",
                            "Emergency Safety Freeze active: rejecting new transactions",
                        );
                    }
                    if guard.requires_bft_qc() {
                        return HttpResponse::err_json(
                            403,
                            "Forbidden",
                            "HIGH-05: hardened/committee P2P node forbids unilateral single-node block finalization on POST /tx/signed; submit a >= quorum BFT QC-certified block via certify_and_accept_qc_block",
                        );
                    }
                    if guard.spent_nullifiers.contains(&nullifier) {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            "replay detected: OTS/USS nullifier already spent",
                        );
                    }
                    let sender_bal = guard
                        .address_balances
                        .get(&signed.tx.sender)
                        .copied()
                        .unwrap_or(0);
                    if sender_bal < total_debit {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            &format!(
                                "insufficient address balance: have {sender_bal}, need {total_debit}"
                            ),
                        );
                    }
                    (guard.chain_id, guard.height)
                };
                if signed.tx.chain_id != pre_chain_id {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        &format!(
                            "cryptographic SignedTx verification failed: chain_id {} != expected {pre_chain_id}",
                            signed.tx.chain_id
                        ),
                    );
                }
                if signed.tx.expiry_height != 0 && pre_height > signed.tx.expiry_height {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "cryptographic SignedTx verification failed: transaction expired",
                    );
                }
                // Verify untrusted WOTS+ signature completely outside the global mutex (H-21).
                match &signed.auth {
                    TxAuthProof::OtsHash { sender_pubkey, sig } => {
                        if !crate::safety_finality::ct_eq_32(
                            sender_pubkey.address().as_bytes(),
                            signed.tx.sender.as_bytes(),
                        ) {
                            return HttpResponse::err_json(
                                401,
                                "Unauthorized",
                                "cryptographic SignedTx verification failed: sender address mismatch",
                            );
                        }
                        let msg = signed
                            .tx
                            .canonical_signing_bytes_for_tier(AuthTier::OtsHash);
                        if let Err(e) = verify_ots_signature(
                            sender_pubkey,
                            signed.tx.domain,
                            pre_chain_id,
                            &msg,
                            sig,
                        ) {
                            return HttpResponse::err_json(
                                401,
                                "Unauthorized",
                                &format!("cryptographic SignedTx verification failed: {e}"),
                            );
                        }
                    }
                    TxAuthProof::HybridDual {
                        sender_pubkey,
                        ots_sig,
                        ..
                    } => {
                        if !crate::safety_finality::ct_eq_32(
                            sender_pubkey.address().as_bytes(),
                            signed.tx.sender.as_bytes(),
                        ) {
                            return HttpResponse::err_json(
                                401,
                                "Unauthorized",
                                "cryptographic SignedTx verification failed: sender address mismatch",
                            );
                        }
                        let msg = signed
                            .tx
                            .canonical_signing_bytes_for_tier(AuthTier::HybridDual);
                        if let Err(e) = verify_ots_signature(
                            sender_pubkey,
                            signed.tx.domain,
                            pre_chain_id,
                            &msg,
                            ots_sig,
                        ) {
                            return HttpResponse::err_json(
                                401,
                                "Unauthorized",
                                &format!("cryptographic SignedTx verification failed: {e}"),
                            );
                        }
                    }
                    TxAuthProof::ItUss { .. } => {}
                }

                let mut guard = lock_or_recover(state.as_ref());
                if guard.is_safety_or_kernel_frozen() {
                    return HttpResponse::err_json(
                        503,
                        "Service Unavailable",
                        "Emergency Safety Freeze active: rejecting new transactions",
                    );
                }
                if guard.requires_bft_qc() {
                    return HttpResponse::err_json(
                        403,
                        "Forbidden",
                        "HIGH-05: hardened/committee P2P node forbids unilateral single-node block finalization on POST /tx/signed; submit a >= quorum BFT QC-certified block via certify_and_accept_qc_block",
                    );
                }
                let chain_id = guard.chain_id;
                let height = guard.height;
                if guard.spent_nullifiers.contains(&nullifier) {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "replay detected: OTS/USS nullifier already spent",
                    );
                }
                let sender_bal = guard
                    .address_balances
                    .get(&signed.tx.sender)
                    .copied()
                    .unwrap_or(0);
                if sender_bal < total_debit {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        &format!(
                            "insufficient address balance: have {sender_bal}, need {total_debit}"
                        ),
                    );
                }
                let new_sender_bal = sender_bal - total_debit;
                // C-01 & L-21: Check recipient overflow using post-debit balance BEFORE burning leaf!
                let new_recip_bal = if signed.tx.domain == TxDomain::Shielded {
                    guard
                        .address_balances
                        .get(&signed.tx.recipient)
                        .copied()
                        .unwrap_or(0)
                } else {
                    let cur_recip = if signed.tx.recipient == signed.tx.sender {
                        new_sender_bal
                    } else {
                        guard
                            .address_balances
                            .get(&signed.tx.recipient)
                            .copied()
                            .unwrap_or(0)
                    };
                    match cur_recip.checked_add(signed.tx.amount) {
                        Some(v) => v,
                        None => {
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                "recipient balance overflow",
                            );
                        }
                    }
                };
                // H-21: Pre-check leaf replay and auth-tier requirements BEFORE cloning registries!
                if let TxAuthProof::OtsHash { ref sig, .. } = signed.auth {
                    if let Err(e) = guard.spent_leaf_registry.check_unspent(
                        signed.tx.sender,
                        sig.leaf_index,
                        signed.tx.tx_hash(),
                    ) {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            &format!("cryptographic SignedTx verification failed: {e}"),
                        );
                    }
                } else if let TxAuthProof::HybridDual { ref ots_sig, .. } = signed.auth {
                    if let Err(e) = guard.spent_leaf_registry.check_unspent(
                        signed.tx.sender,
                        ots_sig.leaf_index,
                        signed.tx.tx_hash(),
                    ) {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            &format!("cryptographic SignedTx verification failed: {e}"),
                        );
                    }
                }
                // HIGH-14: Stage ALL credential burns (`uss_verifier_store`, `spent_leaf_registry`)
                // on clones BEFORE calling `commit_durable_kernel_checkpoint()` and atomic disk
                // persistence so a kernel/disk error NEVER burns user OTS/USS credentials without
                // settlement or diverges memory from disk!
                let mut staged_leaves = match SpentLeafRegistry::from_bytes(
                    &guard.spent_leaf_registry.to_bytes(),
                ) {
                    Ok(r) => r,
                    Err(e) => {
                        return HttpResponse::err_json(
                            500,
                            "Internal Server Error",
                            &format!("internal spent_leaf_registry clone failed: {e}"),
                        );
                    }
                };
                let mut staged_uss =
                    match UssVerifierKeyStore::from_bytes(&guard.uss_verifier_store.to_bytes()) {
                        Ok(s) => s,
                        Err(e) => {
                            return HttpResponse::err_json(
                                500,
                                "Internal Server Error",
                                &format!("internal uss_verifier_store clone failed: {e}"),
                            );
                        }
                    };
                // H-02: Always pass `Some(&mut staged_uss)` unconditionally so enrolled
                // HybridDual/ItUss accounts can NEVER silently downgrade to OtsHash!
                if let Err(e) = signed.verify_full(
                    chain_id,
                    height,
                    Some(&mut staged_uss),
                    Some(&mut staged_leaves),
                ) {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        &format!("cryptographic SignedTx verification failed: {e}"),
                    );
                }

                let next_uss_slots = if matches!(
                    signed.auth,
                    crate::ots_sig::TxAuthProof::ItUss { .. }
                        | crate::ots_sig::TxAuthProof::HybridDual { .. }
                ) {
                    guard.uss_active_slots_count.saturating_sub(1)
                } else {
                    guard.uss_active_slots_count
                };
                // H-26 & Finding 3: Real 20% permanent fee burn + 80% spendable validator fee reward!
                let burn_share = ((signed.tx.fee as u128 * DEFAULT_FEE_BURN_BPS as u128)
                    / BPS_DENOMINATOR as u128) as u64;
                let reward_share = signed.tx.fee.saturating_sub(burn_share);
                let next_fees_burned = guard.total_fees_burned.saturating_add(burn_share);
                let next_fees_rewarded = guard.total_fees_rewarded.saturating_add(reward_share);

                let mut staged_addr_balances = guard.address_balances.clone();
                staged_addr_balances.insert(signed.tx.sender, new_sender_bal);
                if signed.tx.domain != TxDomain::Shielded {
                    let cur_recip = staged_addr_balances
                        .get(&signed.tx.recipient)
                        .copied()
                        .unwrap_or(0);
                    let updated_recip = match cur_recip.checked_add(signed.tx.amount) {
                        Some(v) => v,
                        None => {
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                "recipient balance overflow",
                            );
                        }
                    };
                    staged_addr_balances.insert(signed.tx.recipient, updated_recip);
                }
                if reward_share > 0 {
                    let reward_addr = guard.fee_reward_address_for_proposer(guard.config.node_id);
                    let cur_reward = staged_addr_balances.get(&reward_addr).copied().unwrap_or(0);
                    let updated_reward = match cur_reward.checked_add(reward_share) {
                        Some(v) => v,
                        None => {
                            return HttpResponse::err_json(
                                400,
                                "Bad Request",
                                "validator reward balance overflow",
                            );
                        }
                    };
                    staged_addr_balances.insert(reward_addr, updated_reward);
                }

                // M-02: Preflight DurableKernel with exact post-tx circulating supply BEFORE mutating RAM/disk!
                let post_supply =
                    compute_p2p_circulating_supply(&guard.balances, &staged_addr_balances);
                if let Err(reject) =
                    guard.check_durable_kernel_preflight(post_supply, None, false, false)
                {
                    return reject.to_http_response();
                }

                let new_height = guard.height.saturating_add(1);
                // H-19: Seal the real SignedTx payload inside P2pBlock (NOT empty Vec::new()!),
                // persist blocks + address_state, and gossip the block to peer nodes!
                let blk = P2pBlock::seal_with_signed_txs(
                    new_height,
                    guard.config.node_id,
                    &guard.tip_tag,
                    now_secs(),
                    Vec::new(),
                    vec![hex_encode(&raw)],
                    &guard.seal_key,
                );

                // Finding 4A: Commit authoritative DurableKernel FIRST before mutating RAM or writing disk!
                if let Err(reject) = guard.commit_durable_kernel_checkpoint_with_supply(post_supply)
                {
                    return reject.to_http_response();
                }

                guard.uss_verifier_store = staged_uss;
                guard.spent_leaf_registry = staged_leaves;
                guard.uss_active_slots_count = next_uss_slots;
                guard.total_fees_burned = next_fees_burned;
                guard.total_fees_rewarded = next_fees_rewarded;
                guard.address_balances = staged_addr_balances;
                if let Some(new_tip) = hex_decode_16(&blk.block_tag_hex) {
                    guard.tip_tag = new_tip;
                }
                guard.seen_block_tags.insert(blk.block_tag_hex.clone());
                guard.blocks.push(blk.clone());
                guard.height = new_height;
                guard.tx_count = guard.tx_count.saturating_add(1);
                guard.spent_nullifiers.insert(nullifier);

                if let Err(e) = guard.try_persist_blocks_json() {
                    return HttpResponse::err_json(
                        500,
                        "Internal Server Error",
                        &format!("failed to persist blocks.json: {e}"),
                    );
                }
                if let Err(e) = guard.try_persist_address_state() {
                    return HttpResponse::err_json(
                        500,
                        "Internal Server Error",
                        &format!("failed to persist address_state.bin: {e}"),
                    );
                }
                let min_unused_leaf =
                    guard.spent_leaf_registry.min_unused_leaf(&signed.tx.sender);
                let net = if chain_id == Network::Mainnet.chain_id() {
                    Network::Mainnet
                } else {
                    Network::Testnet
                };
                let tx_hash_hex = hex_encode(&signed.tx_hash());
                let p_cnt = guard.healthy_peer_count();
                let h = guard.height;
                guard.push_event(format!(
                    "SIGNED TX ({:?}) H#{h}: {} -> {} ({} vern, burned {} vern)",
                    signed.auth_tier(),
                    signed.tx.sender.to_bech32m(net),
                    signed.tx.recipient.to_bech32m(net),
                    signed.tx.amount,
                    burn_share,
                ));
                drop(guard);
                queue.push(GossipJob::BroadcastBlock {
                    block: blk,
                    exclude_proposer_id: None,
                });
                return HttpResponse::ok_json(format!(
                    "{{\"status\":\"committed\",\"mode\":\"cryptographic_signed_tx\",\"auth_tier\":{},\"tx_hash\":\"{}\",\"block_height\":{},\"sender\":\"{}\",\"recipient\":\"{}\",\"amount\":{},\"fee\":{},\"burned_vern\":{},\"validator_reward_vern\":{},\"sender_balance\":{},\"recipient_balance\":{},\"min_unused_leaf\":{},\"peers_notified\":{}}}",
                    signed.auth_tier().to_u8(),
                    tx_hash_hex,
                    h,
                    signed.tx.sender.to_bech32m(net),
                    signed.tx.recipient.to_bech32m(net),
                    signed.tx.amount,
                    signed.tx.fee,
                    burn_share,
                    reward_share,
                    new_sender_bal,
                    new_recip_bal,
                    min_unused_leaf,
                    p_cnt,
                ));
            }

            // L-21: Strict 64-char ASCII hex validation on nullifier (no `.filter_map` silent drop!).
            let nullifier = if let Some(n_hex) = json.get_str("nullifier") {
                let Some(bytes) = decode_hex_strict(n_hex) else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "invalid 64-hex 'nullifier' field",
                    );
                };
                if bytes.len() != 32 {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "invalid 64-hex 'nullifier' field",
                    );
                }
                let mut arr = [0u8; 32];
                arr.copy_from_slice(&bytes);
                Some(arr)
            } else {
                None
            };

            let tx = match P2pTx::from_json_value(&json) {
                Ok(t) => t,
                Err(e) => return HttpResponse::err_json(401, "Unauthorized", &e),
            };
            // H-4: Namespace legacy Path B nullifiers separately from Path A Bech32m account
            // `spent_nullifiers` under a disjoint domain separator so untrusted Path B inputs can
            // NEVER poison or freeze any victim Bech32m account!
            let path_b_nullifier = nullifier.map(|n| {
                domain_digest_256(
                    b"VRNM_LEGACY_PATH_B_NULLIFIER_V1",
                    &[&tx.sender.to_le_bytes(), &n],
                )
            });
            let (block, sender_bal, recip_bal, peer_count) = {
                let mut guard = lock_or_recover(state.as_ref());
                if let Some(n) = path_b_nullifier
                    && guard.spent_legacy_path_b_nullifiers.contains(&n)
                {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "replay detected: transaction nullifier already spent",
                    );
                }
                match guard.commit_local_tx_typed(tx.clone()) {
                    Ok(blk) => {
                        if let Some(n) = path_b_nullifier {
                            guard.spent_legacy_path_b_nullifiers.insert(n);
                        }
                        let s_bal = guard.balance_of(tx.sender);
                        let r_bal = guard.balance_of(tx.recipient);
                        let p_cnt = guard.healthy_peer_count();
                        (blk, s_bal, r_bal, p_cnt)
                    }
                    Err(reject) => return reject.to_http_response(),
                }
            };
            queue.push(GossipJob::BroadcastBlock {
                block: block.clone(),
                exclude_proposer_id: None,
            });
            HttpResponse::ok_json(format!(
                "{{\"status\":\"committed\",\"mode\":\"self_verifying_signed\",\"block_height\":{},\"block_tag\":\"{}\",\"sender\":{},\"recipient\":{},\"amount\":{},\"sender_balance\":{},\"recipient_balance\":{},\"peers_notified\":{}}}",
                block.height,
                block.block_tag_hex,
                tx.sender,
                tx.recipient,
                tx.amount,
                sender_bal,
                recip_bal,
                peer_count
            ))
        }

        ("POST", "/uss/share") => {
            // Split-verifier P=NP-proof Information-Theoretic USS share ingress: each validator
            // receives only its own independent share and NEVER sees other verifiers' shares.
            let Ok(body_str) = std::str::from_utf8(&req.body) else {
                return HttpResponse::err_json(400, "Bad Request", "body is not valid UTF-8");
            };
            let json = match parse_json(body_str) {
                Ok(v) => v,
                Err(e) => return HttpResponse::err_json(400, "Bad Request", &e),
            };
            if let (Some(acct_hex), Some(share_hex)) =
                (json.get_str("account_hex"), json.get_str("share_hex"))
            {
                let Ok(acct) = VernamAddress::from_hex(acct_hex) else {
                    return HttpResponse::err_json(
                        400,
                        "Bad Request",
                        "invalid 64-hex 'account_hex'",
                    );
                };
                // C-13: Safe ASCII hex decode (ZERO UTF-8 byte-index slicing panics!).
                let Some(raw) = decode_hex_strict(share_hex) else {
                    return HttpResponse::err_json(400, "Bad Request", "invalid hex 'share_hex'");
                };
                let share = match UssVerifierShare::from_bytes(&raw) {
                    Ok(s) => s,
                    Err(e) => {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            &format!("invalid UssVerifierShare: {e}"),
                        );
                    }
                };
                // Mandatory cryptographic owner authorization: prevents any unauthenticated
                // attacker from installing malicious USS shares under a victim's vrnm1... address!
                let (Some(pk_hex), Some(sig_hex)) = (
                    json.get_str("owner_pubkey_hex"),
                    json.get_str("owner_sig_hex"),
                ) else {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "POST /uss/share requires owner authorization ('owner_pubkey_hex' and 'owner_sig_hex')",
                    );
                };
                let Some(pk_raw) = decode_hex_strict(pk_hex) else {
                    return HttpResponse::err_json(401, "Unauthorized", "invalid hex 'owner_pubkey_hex'");
                };
                let Some(sig_raw) = decode_hex_strict(sig_hex) else {
                    return HttpResponse::err_json(401, "Unauthorized", "invalid hex 'owner_sig_hex'");
                };
                let Ok(owner_pk) = OtsPublicKey::from_bytes(&pk_raw) else {
                    return HttpResponse::err_json(401, "Unauthorized", "malformed 'owner_pubkey_hex'");
                };
                let Ok(owner_sig) = OtsSignature::from_bytes(&sig_raw) else {
                    return HttpResponse::err_json(401, "Unauthorized", "malformed 'owner_sig_hex'");
                };
                if owner_pk.address() != acct {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "owner_pubkey address does not match account_hex",
                    );
                }
                let verifier_x = share.verifier_x;
                let slot_id = share.slot_id;
                let enroll_msg = uss_share_enrollment_message(verifier_x, &raw);
                let acct_bytes = *acct.as_bytes();
                let enroll_hash = crate::keccak::sha3_256(&enroll_msg);
                // H-21: Pre-check caps/freeze/balance and snapshot `chain_id` under a short lock,
                // then execute untrusted WOTS+ `verify_ots_signature` COMPLETELY OUTSIDE the
                // global `P2pNodeState` mutex!
                let chain_id = {
                    let guard = lock_or_recover(state.as_ref());
                    if guard.is_safety_or_kernel_frozen() {
                        return HttpResponse::err_json(
                            503,
                            "Service Unavailable",
                            "EMERGENCY SAFETY FREEZE active: refusing POST /uss/share",
                        );
                    }
                    if verifier_x != guard.uss_verifier_store.verifier_x() {
                        return HttpResponse::err_json(
                            400,
                            "Bad Request",
                            &format!(
                                "share verifier_x {verifier_x} != node verifier_x {}",
                                guard.uss_verifier_store.verifier_x()
                            ),
                        );
                    }
                    if guard.uss_verifier_store.remaining_slots(acct_bytes)
                        >= MAX_USS_SLOTS_PER_ACCOUNT
                    {
                        return HttpResponse::err_json(
                            429,
                            "Too Many Requests",
                            "per-account Pure-IT USS slot capacity reached",
                        );
                    }
                    if guard.uss_active_slots_count >= MAX_USS_TOTAL_SLOTS {
                        return HttpResponse::err_json(
                            429,
                            "Too Many Requests",
                            "global Pure-IT USS slot capacity reached",
                        );
                    }
                    if !guard.uss_verifier_store.has_enrolled_account(acct_bytes) {
                        let acct_balance = guard.address_balances.get(&acct).copied().unwrap_or(0);
                        if acct_balance == 0 {
                            return HttpResponse::err_json(
                                402,
                                "Payment Required",
                                "H-10: new Pure-IT USS account enrollment requires a non-zero on-chain VRNM balance",
                            );
                        }
                        if guard.uss_enrolled_accounts.len() >= MAX_USS_ENROLLED_ACCOUNTS {
                            return HttpResponse::err_json(
                                429,
                                "Too Many Requests",
                                "global Pure-IT USS enrolled account capacity reached",
                            );
                        }
                    }
                    if let Err(e) = guard.spent_leaf_registry.check_unspent(
                        acct,
                        owner_sig.leaf_index,
                        enroll_hash,
                    ) {
                        return HttpResponse::err_json(
                            401,
                            "Unauthorized",
                            &format!("USS enrollment OTS leaf replay rejected: {e}"),
                        );
                    }
                    guard.chain_id
                };
                if let Err(e) = verify_ots_signature(
                    &owner_pk,
                    TxDomain::KeyRotate,
                    chain_id,
                    &enroll_msg,
                    &owner_sig,
                ) {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        &format!("invalid USS enrollment owner signature: {e}"),
                    );
                }
                let mut guard = lock_or_recover(state.as_ref());
                // Re-verify invariants under lock after off-mutex WOTS+ verification (H-21).
                if guard.is_safety_or_kernel_frozen() {
                    return HttpResponse::err_json(
                        503,
                        "Service Unavailable",
                        "EMERGENCY SAFETY FREEZE active: refusing POST /uss/share",
                    );
                }
                if guard.chain_id != chain_id {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        "chain_id changed during USS enrollment verification",
                    );
                }
                if guard.uss_verifier_store.remaining_slots(acct_bytes) >= MAX_USS_SLOTS_PER_ACCOUNT
                {
                    return HttpResponse::err_json(
                        429,
                        "Too Many Requests",
                        "per-account Pure-IT USS slot capacity reached",
                    );
                }
                if guard.uss_active_slots_count >= MAX_USS_TOTAL_SLOTS {
                    return HttpResponse::err_json(
                        429,
                        "Too Many Requests",
                        "global Pure-IT USS slot capacity reached",
                    );
                }
                if !guard.uss_verifier_store.has_enrolled_account(acct_bytes) {
                    let acct_balance = guard.address_balances.get(&acct).copied().unwrap_or(0);
                    if acct_balance == 0 {
                        return HttpResponse::err_json(
                            402,
                            "Payment Required",
                            "H-10: new Pure-IT USS account enrollment requires a non-zero on-chain VRNM balance",
                        );
                    }
                    if guard.uss_enrolled_accounts.len() >= MAX_USS_ENROLLED_ACCOUNTS {
                        return HttpResponse::err_json(
                            429,
                            "Too Many Requests",
                            "global Pure-IT USS enrolled account capacity reached",
                        );
                    }
                }
                // HIGH-14: Stage BOTH `spent_leaf_registry` and `uss_verifier_store` on clones so
                // an `install_share` validation failure or disk persistence error NEVER burns the
                // user's OTS leaf or leaves memory diverged from disk!
                let mut staged_leaves = match SpentLeafRegistry::from_bytes(
                    &guard.spent_leaf_registry.to_bytes(),
                ) {
                    Ok(r) => r,
                    Err(e) => {
                        return HttpResponse::err_json(
                            500,
                            "Internal Server Error",
                            &format!("internal spent_leaf_registry clone failed: {e}"),
                        );
                    }
                };
                let mut staged_uss =
                    match UssVerifierKeyStore::from_bytes(&guard.uss_verifier_store.to_bytes()) {
                        Ok(s) => s,
                        Err(e) => {
                            return HttpResponse::err_json(
                                500,
                                "Internal Server Error",
                                &format!("internal uss_verifier_store clone failed: {e}"),
                            );
                        }
                    };
                if let Err(e) = staged_leaves.mark_spent(acct, owner_sig.leaf_index, enroll_hash) {
                    return HttpResponse::err_json(
                        401,
                        "Unauthorized",
                        &format!("USS enrollment OTS leaf replay rejected: {e}"),
                    );
                }
                if let Err(e) = staged_uss.install_share(acct_bytes, share) {
                    return HttpResponse::err_json(400, "Bad Request", &e.to_string());
                }
                let prev_leaves = std::mem::replace(&mut guard.spent_leaf_registry, staged_leaves);
                let prev_uss = std::mem::replace(&mut guard.uss_verifier_store, staged_uss);
                let was_new_acct = guard.uss_enrolled_accounts.insert(acct_bytes);
                let prev_slots = guard.uss_active_slots_count;
                guard.uss_active_slots_count = guard.uss_active_slots_count.saturating_add(1);
                if let Err(e) = guard.try_persist_address_state() {
                    guard.spent_leaf_registry = prev_leaves;
                    guard.uss_verifier_store = prev_uss;
                    if was_new_acct {
                        guard.uss_enrolled_accounts.remove(&acct_bytes);
                    }
                    guard.uss_active_slots_count = prev_slots;
                    return HttpResponse::err_json(
                        500,
                        "Internal Server Error",
                        &format!("failed to persist address_state.bin: {e}"),
                    );
                }
                let remaining = guard.uss_verifier_store.remaining_slots(acct_bytes);
                return HttpResponse::ok_json(format!(
                    "{{\"status\":\"installed\",\"verifier_x\":{},\"slot_id\":{},\"remaining_slots\":{}}}",
                    verifier_x, slot_id, remaining
                ));
            }

            let Some(tx_id) = json.get_str("tx_id") else {
                return HttpResponse::err_json(
                    400,
                    "Bad Request",
                    "missing string field 'tx_id' or 'account_hex'",
                );
            };
            let Some(share_hex) = json.get_str("share_hex") else {
                return HttpResponse::err_json(
                    400,
                    "Bad Request",
                    "missing string field 'share_hex'",
                );
            };
            // H-22: Strict length & cardinality caps on legacy POST /uss/share prevent RAM OOM!
            if tx_id.is_empty() || tx_id.len() > 128 || share_hex.len() > MAX_USS_SHARE_HEX_LEN {
                return HttpResponse::err_json(
                    400,
                    "Bad Request",
                    "tx_id or share_hex exceeds maximum allowed length",
                );
            }
            let mut guard = lock_or_recover(state.as_ref());
            // H-26 & HIGH-14: Reject Path B under FinalityGuard OR DurableKernel freeze (503)!
            if guard.is_safety_or_kernel_frozen() {
                return HttpResponse::err_json(
                    503,
                    "Service Unavailable",
                    "EMERGENCY SAFETY FREEZE active: refusing POST /uss/share",
                );
            }
            if guard.hardened_mode || !guard.allow_dev_faucet {
                return HttpResponse::err_json(
                    403,
                    "Forbidden",
                    "legacy Path B POST /uss/share is disabled in hardened mode",
                );
            }
            if !guard.uss_shares.contains_key(tx_id)
                && guard.uss_shares.len() >= MAX_USS_SHARE_TX_ENTRIES
            {
                return HttpResponse::err_json(
                    429,
                    "Too Many Requests",
                    "USS share cache capacity reached",
                );
            }
            let shares = guard.uss_shares.entry(tx_id.to_string()).or_default();
            if shares.len() < 64 && !shares.iter().any(|s| s == share_hex) {
                shares.push(share_hex.to_string());
            }
            let count = shares.len();
            HttpResponse::ok_json(format!(
                "{{\"status\":\"accepted\",\"tx_id\":\"{}\",\"shares_received\":{}}}",
                json_escape(tx_id),
                count
            ))
        }

        _ => HttpResponse::err_json(404, "Not Found", "unknown P2P endpoint"),
    }
}

fn parse_tx_from_request(req: &HttpRequest) -> Result<P2pTx, TxReject> {
    let is_binary = req
        .content_type
        .as_deref()
        .map(|ct| ct.to_ascii_lowercase().contains("octet-stream"))
        .unwrap_or(false)
        || (req.body.len() == P2pTx::WIRE_LEN && !req.body.starts_with(b"{"));

    if is_binary {
        if req.body.len() == 32 {
            return Err(TxReject::Unauthorized(
                "binary tx missing mandatory 16-byte Carter-Wegman auth_tag (expected 48 bytes)"
                    .to_string(),
            ));
        }
        return P2pTx::from_bytes(&req.body).map_err(TxReject::BadRequest);
    }

    let body_str = std::str::from_utf8(&req.body)
        .map_err(|_| TxReject::BadRequest("tx body is not valid UTF-8".to_string()))?;
    let json = parse_json(body_str).map_err(TxReject::BadRequest)?;
    P2pTx::from_json_value_typed(&json)
}

// ============================================================================
// 5. Outbound Peer Announcement, Transitive Discovery & Block Catch-Up Sync
// ============================================================================

/// Contact configured seeds + known peers, announce self, merge returned peer lists
/// (achieving transitive peer discovery), and pull any missed blocks from peers with
/// a higher chain height.
fn run_announce_and_sync(
    state: &Arc<Mutex<P2pNodeState>>,
    queue: &Arc<GossipQueue>,
    shutdown: &Arc<AtomicBool>,
) -> SyncReport {
    let mut report = SyncReport::default();

    // Snapshot seeds, verified outbound/reloaded peer addresses, and our announce payload without
    // holding the lock across I/O.
    // H-08 & H-05: Only dial configured seeds, verified `mesh_peers.outbound_peers()`, and
    // non-anchor reloaded peers in Pass 1 (NEVER dial unsolicited inbound `/p2p/announce` peers
    // or unverified `healthy == false` tarpits in Pass 1!).
    let (seeds, known_addrs, announce_body) = {
        let guard = lock_or_recover(state.as_ref());
        let self_info = guard.self_peer_info();
        let body = peer_info_to_json(&self_info);
        let seeds = guard.config.seeds.clone();
        let mut peers: Vec<String> = guard
            .mesh_peers
            .outbound_peers()
            .into_iter()
            .map(|m| m.addr.clone())
            .filter(|addr| !guard.unsolicited_inbound_peers.contains(addr))
            .collect();
        for addr in &guard.reloaded_peers {
            if !guard.unsolicited_inbound_peers.contains(addr)
                && !peers.iter().any(|p| p == addr)
            {
                peers.push(addr.clone());
            }
        }
        (seeds, peers, body)
    };

    // Expand DNS / IP seeds via ToSocketAddrs and combine with healthy known peers.
    let mut targets: Vec<(String, bool)> = Vec::new();
    let mut seen_targets: HashSet<String> = HashSet::new();

    for seed in &seeds {
        if let Ok(resolved) = resolve_seed_addrs(seed) {
            for sa in resolved {
                let s = sa.to_string();
                if seen_targets.insert(s.clone()) {
                    targets.push((s, true));
                }
            }
        } else if let Ok(norm) = normalize_addr(seed) {
            if seen_targets.insert(norm.clone()) {
                targets.push((norm, true));
            }
        }
    }

    for addr in known_addrs {
        if seen_targets.insert(addr.clone()) {
            targets.push((addr, false));
        }
    }

    let mut newly_discovered: Vec<String> = Vec::new();

    let hardened = !lock_or_recover(state.as_ref()).allow_dev_faucet;
    // H-08: Strictly bound Pass 1 wall-clock time so unresponsive peers can NEVER starve Pass 3
    // catch-up block sync!
    const PASS1_MAX_WALL_CLOCK: Duration = Duration::from_secs(12);
    let pass1_start = Instant::now();
    let pass1_deadline = pass1_start + PASS1_MAX_WALL_CLOCK;
    // Pre-filter self/partition-blocked targets and snapshot pinned IPs under a short lock
    // before dispatching Pass 1 announcements concurrently.
    let prepared_targets: Vec<(String, bool, Option<IpAddr>)> = {
        let guard = lock_or_recover(state.as_ref());
        targets
            .into_iter()
            .filter_map(|(target, is_seed)| {
                if guard.is_self(None, &target) || guard.is_partition_blocked(&target) {
                    return None;
                }
                let pinned = normalize_addr(&target)
                    .ok()
                    .and_then(|n| guard.peer_resolved_ips.get(&n).copied());
                Some((target, is_seed, pinned))
            })
            .collect()
    };

    // Pass 1: announce to all seeds and currently healthy peers concurrently under `PASS1_MAX_WALL_CLOCK`.
    let pass1_results = fanout_map(
        &prepared_targets,
        P2P_SYNC_MAX_CONCURRENCY,
        &P2P_SYNC_FANOUT_LIMITER,
        Some(pass1_deadline),
        Some(shutdown.as_ref()),
        "vernam-p2p-ann",
        |(target, _is_seed, pinned_ip), remaining| {
            let timeout = remaining
                .map(|rem| DEFAULT_PEER_TIMEOUT.min(rem))
                .unwrap_or(DEFAULT_PEER_TIMEOUT);
            announce_single_peer_pinned_with_policy(
                target,
                *pinned_ip,
                &announce_body,
                timeout,
                hardened,
            )
        },
    );

    for ((target, is_seed, _), res_opt) in prepared_targets
        .into_iter()
        .zip(pass1_results.into_iter())
    {
        let Some(res) = res_opt else {
            continue;
        };
        match res {
            Ok((returned_peers, connected_ip)) => {
                // H-09: Verify actual connected IP is not banned before accepting response.
                {
                    let guard = lock_or_recover(state.as_ref());
                    if guard
                        .ban_manager
                        .is_banned_with_ip(&target, Some(connected_ip), now_secs())
                    {
                        continue;
                    }
                }
                if is_seed {
                    report.seeds_contacted += 1;
                } else {
                    report.peers_contacted += 1;
                }
                let norm_target = normalize_addr(&target).ok();
                let mut guard = lock_or_recover(state.as_ref());
                if let Some(ref nt) = norm_target {
                    guard.peer_resolved_ips.entry(nt.clone()).or_insert(connected_ip);
                    guard.peer_consecutive_failures.remove(nt);
                }
                // H-16: Strictly cap transitive Pass 2 discoveries per sync cycle (`<= 16`) and
                // route third-party gossiped peers through bounded `new_table` (never mass-evicting
                // `self.peers` via `upsert_peer`!).
                const MAX_PASS2_DISCOVERED: usize = 16;
                for mut peer in returned_peers {
                    // H-36: Remote peers learned via gossip MUST start with `healthy = false`
                    // until a direct outbound request to that peer succeeds!
                    peer.healthy = false;
                    let addr_clone = peer.addr.clone();
                    let is_direct_target = norm_target
                        .as_deref()
                        .is_some_and(|nt| normalize_addr(&addr_clone).ok().as_deref() == Some(nt));
                    // H-2 & H-16: ONLY update active `self.peers` for the directly contacted
                    // `target`; route third-party gossip candidates through bounded `new_table`!
                    let inserted = if is_direct_target {
                        guard.upsert_peer_from_direct(peer)
                    } else {
                        guard.register_pex_candidate(peer)
                    };
                    if let Ok(true) = inserted {
                        report.peers_discovered += 1;
                        if newly_discovered.len() < MAX_PASS2_DISCOVERED
                            && let Ok(norm) = normalize_addr(&addr_clone)
                            && seen_targets.insert(norm.clone())
                        {
                            newly_discovered.push(norm);
                        }
                    }
                }
                // H-1, H-05 & H-05(R16): Reserve `priority_dialback_jobs` STRICTLY for configured
                // operator seeds (`is_seed == true`); route non-seed outbound targets through the
                // regular dialback queue so PEX referrals can never starve seed dial-backs!
                if hardened {
                    let already_verified = norm_target
                        .as_deref()
                        .is_some_and(|nt| guard.verified_handshake_peers.contains(nt));
                    if !already_verified {
                        if is_seed {
                            queue.push_priority_dialback(target.clone());
                        } else {
                            queue.push_dialback(target.clone(), None);
                        }
                    }
                } else {
                    guard.set_peer_health(&target, true);
                }
            }
            Err(_) => {
                let mut guard = lock_or_recover(state.as_ref());
                guard.record_peer_unreachable(&target);
            }
        }
    }

    // Pass 2 (1-hop transitive follow-up): bounded by both `MAX_PASS2_DISCOVERED = 16` and a strict
    // wall-clock deadline (`H-16`), using pinned resolved IPs and connected-IP ban checks (`M-13`)!
    const PASS2_MAX_WALL_CLOCK: Duration = Duration::from_secs(8);
    let pass2_start = Instant::now();
    if !newly_discovered.is_empty() && !shutdown.load(Ordering::Acquire) {
        let fresh_announce = {
            let guard = lock_or_recover(state.as_ref());
            peer_info_to_json(&guard.self_peer_info())
        };
        for target in newly_discovered {
            if shutdown.load(Ordering::Acquire) || pass2_start.elapsed() >= PASS2_MAX_WALL_CLOCK {
                break;
            }
            let (is_self_or_blocked, pinned_ip) = {
                let guard = lock_or_recover(state.as_ref());
                let norm = normalize_addr(&target).ok();
                let pinned = norm
                    .as_deref()
                    .and_then(|n| guard.peer_resolved_ips.get(n).copied());
                (
                    guard.is_self(None, &target) || guard.is_partition_blocked(&target),
                    pinned,
                )
            };
            if is_self_or_blocked {
                continue;
            }
            match announce_single_peer_pinned_with_policy(
                &target,
                pinned_ip,
                &fresh_announce,
                DEFAULT_PEER_TIMEOUT,
                hardened,
            ) {
                Ok((returned_peers, connected_ip)) => {
                    // M-13: Verify actual connected IP is not banned before accepting Pass 2 response.
                    {
                        let guard = lock_or_recover(state.as_ref());
                        if guard
                            .ban_manager
                            .is_banned_with_ip(&target, Some(connected_ip), now_secs())
                        {
                            continue;
                        }
                    }
                    report.peers_contacted += 1;
                    let norm_target = normalize_addr(&target).ok();
                    let mut guard = lock_or_recover(state.as_ref());
                    if let Some(ref nt) = norm_target {
                        guard.peer_resolved_ips.entry(nt.clone()).or_insert(connected_ip);
                        guard.peer_consecutive_failures.remove(nt);
                    }
                    for mut peer in returned_peers {
                        // H-36, H-2 & H-16: Keep newly gossiped peers unhealthy, never let
                        // third-party gossip overwrite active peers, and route third-party entries
                        // through bounded `new_table`!
                        peer.healthy = false;
                        let is_direct_target = norm_target
                            .as_deref()
                            .is_some_and(|nt| normalize_addr(&peer.addr).ok().as_deref() == Some(nt));
                        let inserted = if is_direct_target {
                            guard.upsert_peer_from_direct(peer)
                        } else {
                            guard.register_pex_candidate(peer)
                        };
                        if let Ok(true) = inserted {
                            report.peers_discovered += 1;
                        }
                    }
                    // H-1 & H-05: Never bypass hardened handshake auth in Pass 2 either, and
                    // NEVER push Pass 2 PEX referrals onto `priority_dialback_jobs` (reserved
                    // strictly for configured operator seeds!).
                    if hardened {
                        let already_verified = norm_target
                            .as_deref()
                            .is_some_and(|nt| guard.verified_handshake_peers.contains(nt));
                        if !already_verified {
                            queue.push_dialback(target.clone(), None);
                        }
                    } else {
                        guard.set_peer_health(&target, true);
                    }
                }
                Err(_) => {
                    // H-16: Record unreachable failure so dead gossiped candidates are pruned immediately!
                    let mut guard = lock_or_recover(state.as_ref());
                    guard.record_peer_unreachable(&target);
                }
            }
        }
    }

    // Pass 2b (HIGH-11, H-16 & M-13): Active PEX peer pulling (`GET /p2p/peers`) bounded by a
    // strict wall-clock deadline, using pinned resolved IPs and connected-IP ban checks!
    const PASS2B_MAX_WALL_CLOCK: Duration = Duration::from_secs(8);
    let pass2b_start = Instant::now();
    let pex_sources: Vec<(String, Option<IpAddr>)> = {
        let guard = lock_or_recover(state.as_ref());
        let mut ent = [0u8; 8];
        fill_os_random(&mut ent);
        let seed = u64::from_le_bytes(ent);
        let sampled: Vec<String> = guard
            .mesh_peers
            .sample_pex_subset(8, seed)
            .into_iter()
            .filter(|m| !guard.is_partition_blocked(&m.addr))
            .map(|m| m.addr)
            .collect();
        let addrs = if !sampled.is_empty() {
            sampled
        } else {
            guard
                .mesh_peers
                .outbound_peers()
                .into_iter()
                .filter(|m| !guard.is_partition_blocked(&m.addr))
                .take(8)
                .map(|m| m.addr.clone())
                .collect()
        };
        addrs
            .into_iter()
            .map(|a| {
                let pinned = normalize_addr(&a)
                    .ok()
                    .and_then(|n| guard.peer_resolved_ips.get(&n).copied());
                (a, pinned)
            })
            .collect()
    };
    for (pex_peer, pinned_ip) in pex_sources {
        if shutdown.load(Ordering::Acquire) || pass2b_start.elapsed() >= PASS2B_MAX_WALL_CLOCK {
            break;
        }
        if let Ok((200, body, connected_ip)) = http_request_pinned_ip_with_policy(
            &pex_peer,
            pinned_ip,
            "GET",
            "/p2p/peers",
            None,
            None,
            &[],
            DEFAULT_PEER_TIMEOUT,
            hardened,
        ) && let Ok(pulled) = parse_peers_json(&body)
        {
            let norm_source = normalize_addr(&pex_peer).ok();
            let mut guard = lock_or_recover(state.as_ref());
            if guard
                .ban_manager
                .is_banned_with_ip(&pex_peer, Some(connected_ip), now_secs())
            {
                continue;
            }
            for mut peer in pulled {
                // H-36, H-2 & H-16: Peers pulled from GET /p2p/peers MUST start unhealthy, and
                // third-party PEX entries are routed through bounded `new_table`!
                peer.healthy = false;
                let is_direct_source = norm_source
                    .as_deref()
                    .is_some_and(|ns| normalize_addr(&peer.addr).ok().as_deref() == Some(ns));
                let inserted = if is_direct_source {
                    guard.upsert_peer_from_direct(peer)
                } else {
                    guard.register_pex_candidate(peer)
                };
                if let Ok(true) = inserted {
                    report.peers_discovered += 1;
                }
            }
        }
    }
    {
        let mut guard = lock_or_recover(state.as_ref());
        // H-17: Periodically prune stale `peer_resolved_ips` entries against active peer tables.
        guard.prune_peer_resolved_ips();
        guard.persist_peers_json();
    }

    // Finding 4B: If this node restarted with a pending Ring 0 Boot Catch-Up Barrier, run
    // authenticated peer boot catch-up BEFORE Pass 3 block sync so the barrier clears via real
    // `>= 2f+1` fresh `boot_nonce`-bound peer attestations.
    let boot_catchup_needed = {
        let guard = lock_or_recover(state.as_ref());
        guard
            .durable_kernel
            .as_ref()
            .is_some_and(|dk| dk.is_boot_sync_pending())
            && !guard.is_safety_or_kernel_frozen()
    };
    if boot_catchup_needed {
        let local_sa = lock_or_recover(state.as_ref()).local_addr;
        let _ = run_authenticated_peer_catchup_inner(state, shutdown, local_sa);
    }

    // Pass 3 (HIGH-11, HIGH-13, H-19 & H-21): catch-up block sync from anti-eclipse-verified
    // outbound peers reporting `peer.height > local_height`.
    // H-19: Short-circuit immediately when locally frozen so a frozen node NEVER self-bans honest
    // higher-height sync peers!
    let (is_frozen_now, requires_qc, sync_candidates): (bool, bool, Vec<(String, u64)>) = {
        let guard = lock_or_recover(state.as_ref());
        if guard.is_safety_or_kernel_frozen() {
            (true, guard.requires_bft_qc(), Vec::new())
        } else {
            let local_h = guard.height;
            let req_qc = guard.requires_bft_qc();
            let outbound_set: BTreeSet<&str> = guard
                .mesh_peers
                .outbound_peers()
                .into_iter()
                .map(|m| m.addr.as_str())
                .collect();
            let mut cands: Vec<(String, u64)> = guard
                .peers
                .values()
                .filter(|p| {
                    p.healthy
                        && p.height > local_h
                        && !guard.is_partition_blocked(&p.addr)
                        && (outbound_set.is_empty() || outbound_set.contains(p.addr.as_str()))
                })
                .map(|p| (p.addr.clone(), p.height))
                .collect();
            // Prefer highest-height peers first.
            cands.sort_by(|a, b| b.1.cmp(&a.1));
            (false, req_qc, cands)
        }
    };
    if is_frozen_now {
        return report;
    }

    let mut remaining_candidates = sync_candidates;
    while !remaining_candidates.is_empty() && !shutdown.load(Ordering::Acquire) {
        let (local_h, frozen_now) = {
            let guard = lock_or_recover(state.as_ref());
            (guard.height, guard.is_safety_or_kernel_frozen())
        };
        if frozen_now {
            break;
        }
        remaining_candidates.retain(|(_, h)| *h > local_h);
        if remaining_candidates.is_empty() {
            break;
        }

        // Select a responsive peer and prefetch the first page (`from = local_h + 1`). When
        // multiple candidates exist, race up to `P2P_SYNC_MAX_CONCURRENCY` candidates in parallel
        // so stalled peers are skipped promptly without stalling catch-up sync.
        let (peer_addr, peer_height, mut prefetched_page): (
            String,
            u64,
            Option<(String, IpAddr)>,
        ) = if remaining_candidates.len() == 1 {
            let (addr, height) = remaining_candidates.remove(0);
            (addr, height, None)
        } else {
            let batch_len = remaining_candidates.len().min(P2P_SYNC_MAX_CONCURRENCY);
            let batch_with_ips: Vec<(String, u64, Option<IpAddr>)> = {
                let guard = lock_or_recover(state.as_ref());
                remaining_candidates[..batch_len]
                    .iter()
                    .map(|(addr, height)| {
                        let pinned = normalize_addr(addr)
                            .ok()
                            .and_then(|n| guard.peer_resolved_ips.get(&n).copied());
                        (addr.clone(), *height, pinned)
                    })
                    .collect()
            };
            let first_target_path = if requires_qc {
                format!(
                    "/p2p/blocks_qc?from={}&limit={MAX_BLOCKS_PER_PAGE}",
                    local_h + 1
                )
            } else {
                format!(
                    "/p2p/blocks?from={}&limit={MAX_BLOCKS_PER_PAGE}",
                    local_h + 1
                )
            };
            let deadline = Instant::now() + DEFAULT_PEER_TIMEOUT;
            let outcome = fanout_first_match(
                batch_with_ips,
                P2P_SYNC_MAX_CONCURRENCY,
                &P2P_SYNC_FANOUT_LIMITER,
                Some(deadline),
                Some(Arc::clone(shutdown)),
                "vernam-p2p-sync",
                move |(addr, _, pinned_ip), remaining| {
                    let timeout = remaining
                        .map(|rem| DEFAULT_PEER_TIMEOUT.min(rem))
                        .unwrap_or(DEFAULT_PEER_TIMEOUT);
                    http_request_pinned_ip_with_policy(
                        addr,
                        *pinned_ip,
                        "GET",
                        &first_target_path,
                        None,
                        None,
                        &[],
                        timeout,
                        hardened,
                    )
                },
                |res| matches!(res, Ok((200, _, _))),
            );
            match outcome {
                FirstMatchOutcome::Matched {
                    index,
                    value: Ok((200, body, connected_ip)),
                } => {
                    let (addr, height) = remaining_candidates.remove(index);
                    (addr, height, Some((body, connected_ip)))
                }
                _ => {
                    remaining_candidates.drain(..batch_len);
                    continue;
                }
            }
        };

        // Paginated catch-up sync (up to MAX_BLOCKS_PER_PAGE per page, bounded iterations per pass).
        for _page in 0..64 {
            if shutdown.load(Ordering::Acquire) {
                break;
            }
            let (local_h, frozen_mid_sync, pinned_ip) = {
                let guard = lock_or_recover(state.as_ref());
                let pinned = normalize_addr(&peer_addr)
                    .ok()
                    .and_then(|n| guard.peer_resolved_ips.get(&n).copied());
                (guard.height, guard.is_safety_or_kernel_frozen(), pinned)
            };
            if frozen_mid_sync || peer_height <= local_h {
                break;
            }
            if requires_qc {
                // HIGH-13, H-09, H-19 & H-21: Hardened / BFT-committee nodes MUST sync QC-certified
                // blocks via `GET /p2p/blocks_qc` using the pinned IP, verify untrusted WOTS+ QC
                // signatures OUTSIDE the global mutex, and NEVER self-ban on local safety freeze!
                let (body, connected_ip) = if let Some(prefetched) = prefetched_page.take() {
                    prefetched
                } else {
                    let target_path = format!(
                        "/p2p/blocks_qc?from={}&limit={MAX_BLOCKS_PER_PAGE}",
                        local_h + 1
                    );
                    let Ok((status, body, connected_ip)) = http_request_pinned_ip_with_policy(
                        &peer_addr,
                        pinned_ip,
                        "GET",
                        &target_path,
                        None,
                        None,
                        &[],
                        DEFAULT_PEER_TIMEOUT,
                        hardened,
                    ) else {
                        break;
                    };
                    if status != 200 {
                        break;
                    }
                    (body, connected_ip)
                };
                let Ok(val) = parse_json(&body) else {
                    break;
                };
                let JsonValue::Array(items) = val else {
                    break;
                };
                if items.is_empty() {
                    break;
                }
                let page_len = items.len();
                // Snapshot public validator keys + quorum under a short lock (H-21).
                let snap_opt = {
                    let guard = lock_or_recover(state.as_ref());
                    if guard.is_safety_or_kernel_frozen()
                        || guard
                            .ban_manager
                            .is_banned_with_ip(&peer_addr, Some(connected_ip), now_secs())
                    {
                        None
                    } else {
                        let reg_snap =
                            snapshot_public_validator_registry(&guard.validator_auth_registry);
                        let active_comm: Option<BTreeSet<u64>> = if guard.validator_keys_explicit {
                            Some(reg_snap.ots_keys.keys().copied().collect())
                        } else {
                            None
                        };
                        let locked_heights: BTreeSet<u64> =
                            guard.qc_headers.keys().copied().collect();
                        Some((
                            reg_snap,
                            guard.finality_guard.quorum(),
                            active_comm,
                            guard.finality_guard.slashed_equivocators().clone(),
                            locked_heights,
                        ))
                    }
                };
                let Some((reg_snap, quorum, active_comm, slashed_snap, locked_heights)) = snap_opt
                else {
                    break;
                };
                // Parse and verify WOTS+ QC signatures COMPLETELY OUTSIDE the global mutex (H-21)!
                let mut verified_items: Vec<(P2pBlock, BlockHeader, QuorumCertificate)> =
                    Vec::with_capacity(items.len());
                let mut crypto_forgery_detected = false;
                let empty_excluded = BTreeSet::new();
                for item in &items {
                    let Some(blk_val) = item.get("block") else {
                        break;
                    };
                    let Ok(blk) = P2pBlock::from_json_value(blk_val) else {
                        break;
                    };
                    let Some(h_raw) = item.get_str("header_hex").and_then(decode_hex_strict) else {
                        break;
                    };
                    let Some(q_raw) = item.get_str("qc_hex").and_then(decode_hex_strict) else {
                        break;
                    };
                    let (Some(hdr), Some(qc)) = (
                        BlockHeader::from_slice(&h_raw),
                        QuorumCertificate::from_bytes(&q_raw),
                    ) else {
                        break;
                    };
                    let expected_tx_root = blk.compute_tx_root();
                    let pre_excluded = if locked_heights.contains(&hdr.height) {
                        &empty_excluded
                    } else {
                        &slashed_snap
                    };
                    if !crate::safety_finality::ct_eq_32(&hdr.tx_root, &expected_tx_root)
                        || qc
                            .verify(
                                &hdr,
                                quorum,
                                active_comm.as_ref(),
                                pre_excluded,
                                &reg_snap,
                            )
                            .is_err()
                    {
                        crypto_forgery_detected = true;
                        break;
                    }
                    verified_items.push((blk, hdr, qc));
                }
                let mut applied_in_page = 0usize;
                for (blk, hdr, qc) in verified_items {
                    let mut guard = lock_or_recover(state.as_ref());
                    if guard.is_safety_or_kernel_frozen()
                        || guard
                            .ban_manager
                            .is_banned_with_ip(&peer_addr, Some(connected_ip), now_secs())
                    {
                        break;
                    }
                    match guard.certify_and_accept_qc_block(blk, hdr, qc) {
                        Ok(true) => {
                            report.blocks_synced += 1;
                            applied_in_page += 1;
                        }
                        Ok(false) => {}
                        Err(e) => {
                            // H-19: Only penalize cryptographic QC/header forgery, NEVER local freeze/policy!
                            if !e.contains("local safety freeze active")
                                && (e.contains("QC finality verification failed")
                                    || e.contains("tx_root does not match"))
                            {
                                guard.record_peer_offense_with_connected_ip(
                                    &peer_addr,
                                    Some(connected_ip),
                                    BanReason::InvalidBlockHeader,
                                );
                            }
                            break;
                        }
                    }
                }
                if crypto_forgery_detected {
                    let mut guard = lock_or_recover(state.as_ref());
                    if !guard.is_safety_or_kernel_frozen() {
                        guard.record_peer_offense_with_connected_ip(
                            &peer_addr,
                            Some(connected_ip),
                            BanReason::InvalidBlockHeader,
                        );
                    }
                    break;
                }
                if applied_in_page == 0 || page_len < MAX_BLOCKS_PER_PAGE {
                    break;
                }
                continue;
            }

            let (body, connected_ip) = if let Some(prefetched) = prefetched_page.take() {
                prefetched
            } else {
                let target_path = format!(
                    "/p2p/blocks?from={}&limit={MAX_BLOCKS_PER_PAGE}",
                    local_h + 1
                );
                let Ok((status, body, connected_ip)) = http_request_pinned_ip_with_policy(
                    &peer_addr,
                    pinned_ip,
                    "GET",
                    &target_path,
                    None,
                    None,
                    &[],
                    DEFAULT_PEER_TIMEOUT,
                    hardened,
                ) else {
                    break;
                };
                if status != 200 {
                    break;
                }
                (body, connected_ip)
            };
            let Ok(mut blocks) = parse_blocks_json(&body) else {
                break;
            };
            if blocks.is_empty() {
                break;
            }
            let page_len = blocks.len();
            blocks.sort_by_key(|b| b.height);

            let mut applied_in_page = 0usize;
            {
                let mut guard = lock_or_recover(state.as_ref());
                if guard
                    .ban_manager
                    .is_banned_with_ip(&peer_addr, Some(connected_ip), now_secs())
                {
                    break;
                }
                for blk in blocks {
                    match guard.apply_remote_block_with_peer_auth(blk, None, None) {
                        Ok(ApplyBlockOutcome::Accepted) => {
                            report.blocks_synced += 1;
                            applied_in_page += 1;
                        }
                        Ok(ApplyBlockOutcome::Duplicate) => {}
                        Ok(ApplyBlockOutcome::NeedSync { .. }) => break,
                        Err(TxReject::Forbidden(_)) | Err(TxReject::InternalError(_)) => {
                            // HIGH-13: Never ban honest peers for local policy/freeze/I/O rejections!
                            break;
                        }
                        Err(_) => {
                            // Peer served an invalid or conflicting block during sync -> record strike
                            // strictly against the actual connected IP (H-09).
                            guard.record_peer_offense_with_connected_ip(
                                &peer_addr,
                                Some(connected_ip),
                                BanReason::InvalidBlockHeader,
                            );
                            break;
                        }
                    }
                }
            }
            if applied_in_page == 0 || page_len < MAX_BLOCKS_PER_PAGE {
                break;
            }
        }
    }

    report
}

/// Finding 4B: Production authenticated peer boot catch-up flow.
/// Queries configured operator seeds and verified peers via `POST /p2p/boot_ack` using this
/// boot's fresh OS-random `boot_nonce`, verifies every returned `HashOtsBootStatusAck` against
/// the local `ValidatorAuthRegistry` outside the global state mutex, and unlocks Ring 0
/// `DurableKernel`'s Boot Catch-Up Barrier ONLY when `>= 2f+1` distinct unfrozen attestations
/// are verified.
fn run_authenticated_peer_catchup_inner(
    state: &Arc<Mutex<P2pNodeState>>,
    shutdown: &Arc<AtomicBool>,
    local_addr: SocketAddr,
) -> Result<usize, String> {
    let (
        chain_id,
        boot_nonce,
        local_h,
        mut local_qc,
        hardened,
        reg_snap,
        active_committee,
        committee_size,
        quorum,
        excluded,
        candidates,
    ) = {
        let guard = lock_or_recover(state.as_ref());
        let Some(ref dk) = guard.durable_kernel else {
            return Ok(0);
        };
        if !dk.is_boot_sync_pending() {
            return Ok(0);
        }
        if guard.is_safety_or_kernel_frozen() {
            return Err("Emergency Safety Freeze active: refusing boot catch-up".to_string());
        }
        let local_h = dk.height();
        let local_qc = guard.qc_headers.get(&local_h).cloned();
        let reg_snap = snapshot_public_validator_registry(&guard.validator_auth_registry);
        let active_committee: Option<BTreeSet<u64>> = local_qc
            .as_ref()
            .and_then(|(hdr, _)| guard.finality_guard.committees_by_epoch().get(&hdr.epoch).cloned())
            .or_else(|| {
                if reg_snap.ots_keys.len() >= 4 {
                    Some(reg_snap.ots_keys.keys().copied().collect())
                } else {
                    None
                }
            });
        let committee_size = active_committee
            .as_ref()
            .map(|c| c.len())
            .unwrap_or_else(|| reg_snap.ots_keys.len().max(4));
        let quorum = crate::dynamic_quorum::compute_bft_params(committee_size)
            .map_err(|e| format!("invalid committee_size {committee_size}: {e:?}"))?
            .threshold;
        let excluded = guard.finality_guard.slashed_equivocators().clone();
        let mut seen = BTreeSet::new();
        let mut cands: Vec<(String, Option<IpAddr>, bool)> = Vec::new();
        for seed in &guard.config.seeds {
            if let Ok(norm) = normalize_addr(seed)
                && !guard.is_self(None, &norm)
                && !guard.is_partition_blocked(&norm)
                && seen.insert(norm.clone())
            {
                let pinned = guard.peer_resolved_ips.get(&norm).copied();
                cands.push((norm, pinned, true));
            }
        }
        for addr in guard.peers.keys() {
            if let Ok(norm) = normalize_addr(addr)
                && !guard.is_self(None, &norm)
                && !guard.is_partition_blocked(&norm)
                && seen.insert(norm.clone())
            {
                let pinned = guard.peer_resolved_ips.get(&norm).copied();
                cands.push((norm, pinned, false));
            }
        }
        (
            guard.chain_id,
            dk.boot_nonce(),
            local_h,
            local_qc,
            guard.hardened_mode,
            reg_snap,
            active_committee,
            committee_size,
            quorum,
            excluded,
            cands,
        )
    };

    if candidates.is_empty() {
        return Err(
            "no configured or known validator peers available for authenticated boot catch-up"
                .to_string(),
        );
    }

    let req_body = format!(
        "{{\"chain_id\":{},\"boot_nonce_hex\":\"{}\",\"tip_height\":{}}}",
        chain_id,
        hex_encode(&boot_nonce),
        local_h,
    );
    let mut verified_acks: Vec<crate::storage::HashOtsBootStatusAck> = Vec::new();
    let mut seen_vids: BTreeSet<u64> = BTreeSet::new();
    let mut frozen_alert_ack: Option<crate::storage::HashOtsBootStatusAck> = None;

    for (peer_addr, pinned_ip, is_operator_seed) in candidates {
        if shutdown.load(Ordering::Acquire) {
            break;
        }
        // Preserve strict SSRF blocking for discovered peers and mainnet builds, while permitting
        // loopback multi-node clusters when explicitly configured in operator `config.seeds`.
        let block_private = if is_operator_seed
            && local_addr.ip().is_loopback()
            && cfg!(not(feature = "mainnet"))
        {
            false
        } else {
            hardened
        };
        let Ok((status, resp_body, _connected_ip)) = http_request_pinned_ip_with_policy(
            &peer_addr,
            pinned_ip,
            "POST",
            "/p2p/boot_ack",
            Some(req_body.as_bytes()),
            Some("application/json"),
            &[],
            DEFAULT_PEER_TIMEOUT,
            block_private,
        ) else {
            continue;
        };
        if status != 200 {
            continue;
        }
        let Ok(val) = parse_json(&resp_body) else {
            continue;
        };
        let (
            Some(validator_id),
            Some(ack_chain_id),
            Some(nonce_raw),
            Some(tip_height),
            Some(tip_hash_raw),
            Some(safety_frozen),
            Some(sig_raw),
        ) = (
            val.get_u64("validator_id"),
            val.get_u64("chain_id"),
            val.get_str("boot_nonce_hex").and_then(decode_hex_strict),
            val.get_u64("tip_height"),
            val.get_str("tip_header_hash_hex").and_then(decode_hex_strict),
            val.get_bool("safety_frozen"),
            val.get_str("ots_sig_hex").and_then(decode_hex_strict),
        )
        else {
            continue;
        };
        if ack_chain_id != chain_id
            || nonce_raw.len() != 32
            || tip_hash_raw.len() != 32
            || tip_height != local_h
        {
            continue;
        }
        let mut ack_nonce = [0u8; 32];
        ack_nonce.copy_from_slice(&nonce_raw);
        if !crate::safety_finality::ct_eq_32(&ack_nonce, &boot_nonce) {
            continue;
        }
        let mut tip_header_hash = [0u8; 32];
        tip_header_hash.copy_from_slice(&tip_hash_raw);
        let ack = crate::storage::HashOtsBootStatusAck {
            validator_id,
            chain_id: ack_chain_id,
            boot_nonce: ack_nonce,
            tip_height,
            tip_header_hash,
            safety_frozen,
            signature: crate::safety_finality::ValidatorVoteSig {
                validator_id,
                ots_sig_bytes: sig_raw,
                uss_tag: None,
            },
        };
        if let Some(ref active) = active_committee
            && !active.contains(&validator_id)
        {
            continue;
        }
        if excluded.contains(&validator_id) || !ack.verify(&reg_snap) {
            continue;
        }
        if local_qc.is_none()
            && let (Some(h_raw), Some(q_raw)) = (
                val.get_str("header_hex").and_then(decode_hex_strict),
                val.get_str("qc_hex").and_then(decode_hex_strict),
            )
            && let (Some(hdr), Some(qc)) = (
                BlockHeader::from_slice(&h_raw),
                QuorumCertificate::from_bytes(&q_raw),
            )
            && hdr.height == local_h
            && crate::safety_finality::ct_eq_32(&hdr.header_hash(), &tip_header_hash)
            && qc
                .verify(&hdr, quorum, active_committee.as_ref(), &excluded, &reg_snap)
                .is_ok()
        {
            local_qc = Some((hdr, qc));
        }
        if ack.safety_frozen {
            frozen_alert_ack = Some(ack);
            break;
        }
        if seen_vids.insert(validator_id) {
            verified_acks.push(ack);
            if verified_acks.len() >= quorum && local_qc.is_some() {
                break;
            }
        }
    }

    if let Some(alert_ack) = frozen_alert_ack {
        let mut guard = lock_or_recover(state.as_ref());
        let reason = format!(
            "peer validator {} attested Emergency Safety Freeze during authenticated boot catch-up (height {})",
            alert_ack.validator_id, alert_ack.tip_height
        );
        if let Some(ref mut dk) = guard.durable_kernel {
            let _ = dk.latch_safety_freeze(&reason);
        }
        let existing_slashed = guard.finality_guard.slashed_equivocators().clone();
        guard
            .finality_guard
            .restore_safety_freeze(existing_slashed, Some(reason.clone()), true);
        guard.persist_address_state();
        return Err(reason);
    }

    let Some((hdr, qc)) = local_qc else {
        return Err(format!(
            "cannot complete authenticated boot catch-up: missing certified QC header at height {local_h}"
        ));
    };
    if verified_acks.len() < quorum {
        return Err(format!(
            "insufficient verified live boot_ack peer attestations ({} < quorum {quorum})",
            verified_acks.len()
        ));
    }

    let ack_count = verified_acks.len();
    let mut guard = lock_or_recover(state.as_ref());
    let P2pNodeState {
        durable_kernel,
        validator_auth_registry,
        ..
    } = &mut *guard;
    let Some(dk) = durable_kernel.as_mut() else {
        return Ok(0);
    };
    dk.complete_boot_sync_with_verified_qc(
        &hdr,
        &qc,
        &verified_acks,
        committee_size,
        active_committee.as_ref(),
        &excluded,
        validator_auth_registry,
    )?;
    guard.push_event(format!(
        "BOOT_CATCHUP: unlocked DurableKernel at height {local_h} with {ack_count} verified peer acks"
    ));
    Ok(ack_count)
}

/// M-25, HIGH-12, M-01, H-08 & H-09: Perform authenticated challenge-response dial-back
/// (`POST /p2p/handshake`) against `addr` using its pinned IP, promoting verified `new_table`
/// candidates into active `self.peers` ONLY on success and pruning unreachable unverified peers!
fn perform_peer_handshake_dialback(state: &Arc<Mutex<P2pNodeState>>, addr: &str) {
    let (blocked, hardened, self_node_id, self_adv_addr, pinned_ip, chain_id) = {
        let guard = lock_or_recover(state.as_ref());
        let norm = normalize_addr(addr).ok();
        let pinned = norm
            .as_deref()
            .and_then(|n| guard.peer_resolved_ips.get(n).copied());
        (
            guard.is_self(None, addr) || guard.is_partition_blocked(addr),
            !guard.allow_dev_faucet,
            derive_node_id(b"vernam-p2p-node", guard.config.node_id),
            guard.config.advertise_addr.clone(),
            pinned,
            guard.chain_id,
        )
    };
    if blocked {
        return;
    }
    let mut nonce = [0u8; 32];
    fill_os_random(&mut nonce);
    let challenge = HandshakeChallenge {
        challenger_id: self_node_id,
        nonce,
        timestamp_secs: now_secs(),
    };
    let hs_body = format!(
        "{{\"challenger_id_hex\":\"{}\",\"nonce_hex\":\"{}\",\"timestamp_secs\":{}}}",
        hex_encode(&challenge.challenger_id),
        hex_encode(&challenge.nonce),
        challenge.timestamp_secs
    );
    let hs_headers = [("X-VRNM-Peer-Addr", self_adv_addr.as_str())];
    let hs_result = http_request_pinned_ip_with_policy(
        addr,
        pinned_ip,
        "POST",
        "/p2p/handshake",
        Some(hs_body.as_bytes()),
        Some("application/json"),
        &hs_headers,
        DIALBACK_TIMEOUT,
        hardened,
    );
    let mut verified_success = false;
    if let Ok((200, resp_body, connected_ip)) = hs_result
        && let Ok((resp, resp_mac_opt, transport_hs)) =
            parse_handshake_response_json_with_transport(&resp_body)
    {
        let addr_bound = normalize_addr(&resp.advertise_addr)
            .ok()
            .zip(normalize_addr(addr).ok())
            .is_some_and(|(a, b)| a == b);
        let msg = challenge.canonical_bytes(&resp.responder_id, &resp.advertise_addr);
        let fresh_and_digest_ok = addr_bound
            && now_secs().abs_diff(challenge.timestamp_secs) <= 60
            && crate::safety_finality::ct_eq_32(&resp.challenge_nonce, &challenge.nonce)
            && {
                let expected_digest = crate::p2p_mesh::HandshakeResponse::build(
                    &challenge,
                    resp.responder_id,
                    resp.advertise_addr.clone(),
                    None,
                    None,
                )
                .identity_proof_digest;
                crate::safety_finality::ct_eq_32(&resp.identity_proof_digest, &expected_digest)
                    && !msg.is_empty()
            };
        if fresh_and_digest_ok {
            // H-20 & H-21: Snapshot public validator registry under a short lock and execute all
            // untrusted WOTS+ handshake / transport-cert verification OUTSIDE the global mutex!
            let reg_snap = {
                let guard = lock_or_recover(state.as_ref());
                if guard
                    .ban_manager
                    .is_banned_with_ip(addr, Some(connected_ip), now_secs())
                {
                    drop(guard);
                    lock_or_recover(state.as_ref()).record_peer_unreachable(addr);
                    return;
                }
                snapshot_public_validator_registry(&guard.validator_auth_registry)
            };
            let sig_verified = resp
                .verify_with_freshness(&challenge, Some(&reg_snap), now_secs(), 60)
                .is_ok();
            let transport_sig_ok = match (transport_hs.pubkey.as_ref(), transport_hs.sig.as_ref()) {
                (Some(tpk), Some(tsig)) => {
                    let domain_msg = transport_handshake_sign_bytes(&msg);
                    verify_ots_signature(tpk, TxDomain::P2pTx, chain_id, &domain_msg, tsig).is_ok()
                }
                _ => false,
            };
            let transport_cert_vid = if transport_sig_ok {
                match (transport_hs.pubkey.as_ref(), transport_hs.cert.as_ref()) {
                    (Some(tpk), Some(cert)) => {
                        let cert_addr_ok = normalize_addr(&cert.advertise_addr)
                            .ok()
                            .zip(normalize_addr(addr).ok())
                            .is_some_and(|(a, b)| a == b);
                        let cert_bound = cert_addr_ok
                            && *cert.effective_transport_pubkey() == *tpk
                            && crate::safety_finality::ct_eq_32(&cert.responder_id, &resp.responder_id)
                            && resp.validator_id == Some(cert.validator_id)
                            && reg_snap.has_validator(cert.validator_id)
                            && cert.verify(&reg_snap);
                        if cert_bound {
                            Some(cert.validator_id)
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            } else {
                None
            };

            let mut guard = lock_or_recover(state.as_ref());
            if guard
                .ban_manager
                .is_banned_with_ip(addr, Some(connected_ip), now_secs())
            {
                guard.record_peer_unreachable(addr);
                return;
            }
            let (pairwise_verified, pairwise_vid) =
                if let (Some(resp_mac), Ok(norm_dialed)) = (resp_mac_opt, normalize_addr(addr)) {
                    let ok = guard.pairwise_peer_keys.get(&norm_dialed).is_some_and(|pk| {
                        let mut kh = crate::keccak::Sha3_256::new();
                        kh.update(b"VRNM_P2P_PAIRWISE_HS_KEY_V1");
                        kh.update(&pk.r().to_le_bytes());
                        kh.update(&pk.s().to_le_bytes());
                        let mut hs_key = kh.finalize();
                        let expected_mac =
                            compute_p2p_handshake_mac(&hs_key, &msg, resp.validator_id);
                        zeroize_slice(&mut hs_key);
                        crate::safety_finality::ct_eq_32(&resp_mac, &expected_mac)
                    });
                    let pvid = if ok {
                        guard
                            .pairwise_peer_validators
                            .get(&norm_dialed)
                            .copied()
                            .filter(|&vid| guard.validator_auth_registry.has_validator(vid))
                    } else {
                        None
                    };
                    (ok, pvid)
                } else {
                    (false, None)
                };
            let ensure_peer_promoted = |g: &mut P2pNodeState, a: &str, vid_opt: Option<u64>| {
                if let Ok(norm) = normalize_addr(a) {
                    g.peer_resolved_ips.insert(norm.clone(), connected_ip);
                    if !g.peers.contains_key(&norm) {
                        let (cand_nid, cand_h) = g
                            .mesh_peers
                            .get_new(&norm)
                            .map(|mp| (mp.validator_id.unwrap_or(0), mp.verified_height))
                            .unwrap_or((vid_opt.unwrap_or(0), 0));
                        let _ = g.upsert_peer(PeerInfo {
                            node_id: vid_opt.unwrap_or(cand_nid),
                            addr: norm,
                            height: cand_h,
                            pop_score: 0,
                            qber: 0.0,
                            last_seen_secs: now_secs(),
                            healthy: false,
                        });
                    }
                }
            };
            if sig_verified {
                let verified_vid = resp
                    .validator_id
                    .filter(|&vid| guard.validator_auth_registry.has_validator(vid));
                // L-14: Refuse P2P peer admission for slashed equivocating validators!
                if let Some(vid) = verified_vid
                    && guard.finality_guard.slashed_equivocators().contains(&vid)
                {
                    guard.record_peer_unreachable(addr);
                    return;
                }
                ensure_peer_promoted(&mut guard, addr, verified_vid);
                guard.record_verified_peer_handshake(addr, verified_vid);
                verified_success = true;
            } else if let Some(cert_vid) = transport_cert_vid {
                // L-14: Refuse P2P peer admission for slashed equivocating validators!
                if guard.finality_guard.slashed_equivocators().contains(&cert_vid) {
                    guard.record_peer_unreachable(addr);
                    return;
                }
                // H-20: Permissionless hardened validator handshake verified via ValidatorTransportCert
                // + non-consensus transport WOTS+ signature (zero consensus leaves burned per HTTP
                // handshake!), populating `verified_peer_validators` so `/p2p/fraud` bans equivocators!
                ensure_peer_promoted(&mut guard, addr, Some(cert_vid));
                guard.record_verified_peer_handshake(addr, Some(cert_vid));
                verified_success = true;
            } else if pairwise_verified {
                if let Some(vid) = pairwise_vid
                    && guard.finality_guard.slashed_equivocators().contains(&vid)
                {
                    guard.record_peer_unreachable(addr);
                    return;
                }
                // M-01 & H-20: Pairwise-only handshake NEVER trusts unsigned self-reported
                // `resp.validator_id`; uses ONLY explicit operator-bound `pairwise_peer_validators`.
                ensure_peer_promoted(&mut guard, addr, pairwise_vid);
                guard.record_verified_peer_handshake(addr, pairwise_vid);
                verified_success = true;
            } else if transport_sig_ok {
                // H-20: Permissionless hardened non-validator full-node dial-back proves live
                // control of its non-consensus transport key over the fresh 256-bit challenge nonce
                // without granting any spoofed validator_id (`verified_vid = None`).
                ensure_peer_promoted(&mut guard, addr, None);
                guard.record_verified_peer_handshake(addr, None);
                verified_success = true;
            } else if !hardened {
                ensure_peer_promoted(&mut guard, addr, None);
                guard.set_peer_health(addr, true);
                verified_success = true;
            }
        }
    } else if !hardened {
        if let Ok((200, _, connected_ip)) = http_request_pinned_ip_with_policy(
            addr,
            pinned_ip,
            "GET",
            "/health",
            None,
            None,
            &[],
            DIALBACK_TIMEOUT,
            hardened,
        ) {
            let mut guard = lock_or_recover(state.as_ref());
            if !guard
                .ban_manager
                .is_banned_with_ip(addr, Some(connected_ip), now_secs())
            {
                if let Ok(norm) = normalize_addr(addr) {
                    guard.peer_resolved_ips.insert(norm.clone(), connected_ip);
                    if !guard.peers.contains_key(&norm) {
                        let (cand_nid, cand_h) = guard
                            .mesh_peers
                            .get_new(&norm)
                            .map(|mp| (mp.validator_id.unwrap_or(0), mp.verified_height))
                            .unwrap_or((0, 0));
                        let _ = guard.upsert_peer(PeerInfo {
                            node_id: cand_nid,
                            addr: norm,
                            height: cand_h,
                            pop_score: 0,
                            qber: 0.0,
                            last_seen_secs: now_secs(),
                            healthy: false,
                        });
                    }
                }
                guard.set_peer_health(addr, true);
                verified_success = true;
            }
        }
    }
    if !verified_success {
        lock_or_recover(state.as_ref()).record_peer_unreachable(addr);
    }
}

fn announce_single_peer_pinned_with_policy(
    addr: &str,
    pinned_ip: Option<IpAddr>,
    announce_body: &str,
    timeout: Duration,
    block_private_and_loopback: bool,
) -> Result<(Vec<PeerInfo>, IpAddr), String> {
    let (status, resp_body, connected_ip) = http_request_pinned_ip_with_policy(
        addr,
        pinned_ip,
        "POST",
        "/p2p/announce",
        Some(announce_body.as_bytes()),
        Some("application/json"),
        &[],
        timeout,
        block_private_and_loopback,
    )?;
    if status != 200 {
        return Err(format!("peer {addr} rejected announce with HTTP {status}"));
    }
    Ok((parse_peers_json(&resp_body)?, connected_ip))
}

#[allow(dead_code)]
fn announce_single_peer_with_policy(
    addr: &str,
    announce_body: &str,
    timeout: Duration,
    block_private_and_loopback: bool,
) -> Result<Vec<PeerInfo>, String> {
    announce_single_peer_pinned_with_policy(
        addr,
        None,
        announce_body,
        timeout,
        block_private_and_loopback,
    )
    .map(|(peers, _)| peers)
}

/// Asynchronously gossip a finalized block to anti-eclipse-verified outbound peers (HIGH-11,
/// skipping the proposer when forwarding to save bandwidth; receiver-side tag deduplication
/// prevents storms). When a pairwise key exists in `pairwise_peer_keys` for a target peer,
/// attaches per-link `X-VRNM-Peer-Addr` and `X-VRNM-Peer-Mac` Carter-Wegman auth headers.
fn gossip_block_to_peers(
    state: &Arc<Mutex<P2pNodeState>>,
    shutdown: &Arc<AtomicBool>,
    block: &P2pBlock,
    exclude_proposer_id: Option<u64>,
) {
    let prev_tag = hex_decode_16(&block.prev_tag_hex).unwrap_or([0u8; 16]);
    let (self_addr, hardened, targets): (String, bool, Vec<(String, Option<IpAddr>, Option<String>)>) =
        {
            let guard = lock_or_recover(state.as_ref());
            let adv = guard.config.advertise_addr.clone();
            let hard = !guard.allow_dev_faucet;
            let outbound_set: BTreeSet<&str> = guard
                .mesh_peers
                .outbound_peers()
                .into_iter()
                .map(|m| m.addr.as_str())
                .collect();
            let list = guard
                .peers
                .values()
                .filter(|p| {
                    p.healthy
                        && Some(p.node_id) != exclude_proposer_id
                        && !guard.is_partition_blocked(&p.addr)
                        && (outbound_set.is_empty() || outbound_set.contains(p.addr.as_str()))
                })
                .map(|p| {
                    let pinned_ip = guard.peer_resolved_ips.get(&p.addr).copied();
                    let mac_hdr = guard.pairwise_peer_keys.get(&p.addr).map(|pk| {
                        let claimed_block_tag =
                            hex_decode_16(&block.block_tag_hex).unwrap_or([0u8; 16]);
                        let mac = compute_pairwise_block_mac(
                            block.height,
                            block.proposer_id,
                            &prev_tag,
                            &claimed_block_tag,
                            block.timestamp_secs,
                            &block.txs,
                            &block.signed_txs,
                            pk,
                        );
                        hex_encode(&mac)
                    });
                    (p.addr.clone(), pinned_ip, mac_hdr)
                })
                .collect();
            (adv, hard, list)
        };

    if targets.is_empty() {
        return;
    }

    let body = block.to_json();
    fanout_for_each(
        &targets,
        P2P_GOSSIP_MAX_CONCURRENCY,
        &P2P_GOSSIP_FANOUT_LIMITER,
        None,
        Some(shutdown.as_ref()),
        "vernam-p2p-gossip",
        |(addr, pinned_ip, mac_hdr), _rem| {
            let extra_headers: Vec<(&str, &str)> = match mac_hdr.as_deref() {
                Some(mac) => vec![
                    ("X-VRNM-Peer-Addr", self_addr.as_str()),
                    ("X-VRNM-Peer-Mac", mac),
                ],
                None => Vec::new(),
            };
            // M-13: Pin resolved IP from `peer_resolved_ips` when gossiping blocks so DNS rebinding
            // cannot redirect outbound gossip to banned or private IPs.
            let _ = http_request_pinned_ip_with_policy(
                addr,
                *pinned_ip,
                "POST",
                "/p2p/block",
                Some(body.as_bytes()),
                Some("application/json"),
                &extra_headers,
                DEFAULT_PEER_TIMEOUT,
                hardened,
            );
        },
    );
}

// ============================================================================
// 6. Auto-Discovering Client Helper (`discover_network_peers`) & HTTP Client
// ============================================================================

/// Given ANY single seed node URL or `host:port` (including DNS seeds), query
/// `GET /p2p/peers` and return all active nodes on the Vernam P2P network so wallets
/// and explorers never need a hardcoded list of node IPs.
pub fn discover_network_peers(seed_url: &str) -> Result<Vec<PeerInfo>, String> {
    let (status, body) = http_request(
        seed_url,
        "GET",
        "/p2p/peers",
        None,
        None,
        DEFAULT_PEER_TIMEOUT,
    )?;
    if status != 200 {
        return Err(format!(
            "seed '{seed_url}' returned HTTP {status} for /p2p/peers"
        ));
    }
    parse_peers_json(&body)
}

/// Fetch one bounded response from an operator-configured literal peer.
#[cfg(all(not(feature = "mainnet"), any(feature = "bench-sim", test)))]
pub(crate) fn fetch_mining_peer(addr: SocketAddr, path: &str, hardened: bool) -> Option<String> {
    let (status, body, _) = http_request_pinned_ip_with_policy(
        &addr.to_string(), Some(addr.ip()), "GET", path, None, None, &[],
        Duration::from_secs(1), hardened,
    ).ok()?;
    (status == 200 && body.len() <= 1024).then_some(body)
}

/// Perform a synchronous HTTP/1.1 GET request to a Vernam P2P node.
pub fn http_get(addr: &str, target: &str) -> Result<(u16, String), String> {
    http_request(addr, "GET", target, None, None, DEFAULT_PEER_TIMEOUT)
}

/// Perform a synchronous HTTP/1.1 POST request with a JSON body to a Vernam P2P node.
pub fn http_post_json(addr: &str, target: &str, json_body: &str) -> Result<(u16, String), String> {
    http_request(
        addr,
        "POST",
        target,
        Some(json_body.as_bytes()),
        Some("application/json"),
        DEFAULT_PEER_TIMEOUT,
    )
}

/// Perform a synchronous HTTP/1.1 POST request with raw binary bytes to a Vernam P2P node.
pub fn http_post_binary(addr: &str, target: &str, body: &[u8]) -> Result<(u16, String), String> {
    http_request(
        addr,
        "POST",
        target,
        Some(body),
        Some("application/octet-stream"),
        DEFAULT_PEER_TIMEOUT,
    )
}

/// Low-level zero-dependency HTTP/1.1 client with DNS resolution (`ToSocketAddrs`) and timeout.
pub fn http_request(
    addr: &str,
    method: &str,
    target: &str,
    body: Option<&[u8]>,
    content_type: Option<&str>,
    timeout: Duration,
) -> Result<(u16, String), String> {
    http_request_with_headers(addr, method, target, body, content_type, &[], timeout)
}

fn http_request_with_headers(
    addr: &str,
    method: &str,
    target: &str,
    body: Option<&[u8]>,
    content_type: Option<&str>,
    extra_headers: &[(&str, &str)],
    timeout: Duration,
) -> Result<(u16, String), String> {
    http_request_with_headers_and_policy(
        addr,
        method,
        target,
        body,
        content_type,
        extra_headers,
        timeout,
        false,
    )
}

/// Keep peer callbacks, probes and gossip local in unit tests. Fixtures use
/// documentation addresses to exercise real admission checks, but those peers
/// must behave as unreachable without sending traffic outside the machine.
pub(crate) fn connect_peer_timeout(addr: &SocketAddr, timeout: Duration) -> io::Result<TcpStream> {
    #[cfg(test)]
    if !canonicalize_ip(addr.ip()).is_loopback() {
        return Err(io::Error::new(
            io::ErrorKind::NetworkUnreachable,
            "unit tests only connect to loopback peers",
        ));
    }
    TcpStream::connect_timeout(addr, timeout)
}

/// H-09: Perform an outbound HTTP/1.1 request dialing ONLY the exact pinned `SocketAddr` (when
/// `pinned_ip` is supplied) or the FIRST validated `SocketAddr` (never silently failing over from
/// a decoy A-record #1 to an unvetted/banned attacker A-record #2), returning `(status, body,
/// connected_ip)` verified against `stream.peer_addr()`.
#[allow(clippy::too_many_arguments)]
fn http_request_pinned_ip_with_policy(
    addr: &str,
    pinned_ip: Option<IpAddr>,
    method: &str,
    target: &str,
    body: Option<&[u8]>,
    content_type: Option<&str>,
    extra_headers: &[(&str, &str)],
    timeout: Duration,
    block_private_and_loopback: bool,
) -> Result<(u16, String, IpAddr), String> {
    let host_header = normalize_addr(addr)?;
    let (_, port) = parse_host_port(&host_header)?;
    let target_sa = if let Some(ip) = pinned_ip {
        let canon = canonicalize_ip(ip);
        if is_ssrf_blocked_ip_with_policy(canon, block_private_and_loopback) {
            return Err(format!(
                "H-09 SSRF protection: pinned IP {canon} for '{host_header}' is forbidden"
            ));
        }
        SocketAddr::new(canon, port)
    } else {
        let resolved = resolve_seed_addrs_with_policy(&host_header, block_private_and_loopback)?;
        *resolved
            .first()
            .ok_or_else(|| "no resolved socket addresses".to_string())?
    };

    let mut stream = connect_peer_timeout(&target_sa, timeout)
        .map_err(|e| format!("connect to {target_sa} failed: {e}"))?;
    let connected_ip = stream
        .peer_addr()
        .map(|sa| canonicalize_ip(sa.ip()))
        .map_err(|e| format!("failed to read connected peer_addr: {e}"))?;
    if connected_ip != canonicalize_ip(target_sa.ip())
        || is_ssrf_blocked_ip_with_policy(connected_ip, block_private_and_loopback)
    {
        return Err(format!(
            "H-09: connected IP {connected_ip} violated pinned target {target_sa} or SSRF policy"
        ));
    }
    let _ = stream.set_read_timeout(Some(timeout));
    let _ = stream.set_write_timeout(Some(timeout));

    let payload = body.unwrap_or(&[]);
    let mut req_buf = String::with_capacity(256);
    req_buf.push_str(&format!(
        "{method} {target} HTTP/1.1\r\nHost: {host_header}\r\nConnection: close\r\n"
    ));
    if let Some(ct) = content_type {
        req_buf.push_str(&format!("Content-Type: {ct}\r\n"));
    }
    for &(name, val) in extra_headers {
        req_buf.push_str(&format!("{name}: {val}\r\n"));
    }
    if !payload.is_empty() || method == "POST" {
        req_buf.push_str(&format!("Content-Length: {}\r\n", payload.len()));
    }
    req_buf.push_str("\r\n");

    stream
        .write_all(req_buf.as_bytes())
        .map_err(|e| format!("HTTP write headers failed: {e}"))?;
    if !payload.is_empty() {
        stream
            .write_all(payload)
            .map_err(|e| format!("HTTP write body failed: {e}"))?;
    }
    let _ = stream.flush();

    let deadline = Instant::now() + timeout;
    let mut raw = Vec::with_capacity(1024);
    let mut chunk = [0u8; 4096];
    let max_total = MAX_HTTP_HEADER_BYTES + MAX_HTTP_BODY_BYTES;
    let mut parsed_header_end: Option<usize> = None;
    let mut expected_content_length: Option<usize> = None;
    let mut timed_out = false;

    loop {
        if let (Some(hdr_end), Some(cl)) = (parsed_header_end, expected_content_length)
            && raw.len().saturating_sub(hdr_end + 4) >= cl
        {
            break;
        }
        let Some(remaining) = deadline.checked_duration_since(Instant::now()) else {
            timed_out = true;
            break;
        };
        if remaining.is_zero() {
            timed_out = true;
            break;
        }
        let _ = stream.set_read_timeout(Some(remaining));
        match stream.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                if raw.len() + n > max_total {
                    return Err("HTTP response exceeded maximum size".to_string());
                }
                raw.extend_from_slice(&chunk[..n]);
                if parsed_header_end.is_none()
                    && let Some(hdr_end) = find_header_end(&raw)
                {
                    if hdr_end > MAX_HTTP_HEADER_BYTES {
                        return Err(
                            "HTTP response headers exceed maximum allowed size".to_string(),
                        );
                    }
                    if raw[..hdr_end].contains(&0) {
                        return Err("HTTP response headers contain NUL byte".to_string());
                    }
                    let hdr_str = std::str::from_utf8(&raw[..hdr_end])
                        .map_err(|_| "HTTP response headers are not valid UTF-8".to_string())?;
                    let mut cl_opt: Option<usize> = None;
                    for line in hdr_str.lines().skip(1) {
                        if let Some((k, v)) = line.split_once(':')
                            && k.trim().eq_ignore_ascii_case("content-length")
                        {
                            if cl_opt.is_some() {
                                return Err("duplicate Content-Length in HTTP response".to_string());
                            }
                            let vt = v.trim();
                            if vt.is_empty() || !vt.bytes().all(|b| b.is_ascii_digit()) {
                                return Err("invalid Content-Length in HTTP response".to_string());
                            }
                            let cl = vt.parse::<usize>().map_err(|_| {
                                "invalid Content-Length in HTTP response".to_string()
                            })?;
                            if cl > MAX_HTTP_BODY_BYTES {
                                return Err(
                                    "HTTP response Content-Length exceeds maximum size".to_string(),
                                );
                            }
                            cl_opt = Some(cl);
                        }
                    }
                    parsed_header_end = Some(hdr_end);
                    expected_content_length = cl_opt;
                }
            }
            Err(ref e)
                if e.kind() == io::ErrorKind::WouldBlock || e.kind() == io::ErrorKind::TimedOut =>
            {
                timed_out = true;
                break;
            }
            Err(e) => return Err(format!("HTTP read failed: {e}")),
        }
    }

    let Some(header_end) = parsed_header_end else {
        if timed_out {
            return Err(format!("HTTP read timeout from {host_header}"));
        }
        return Err("malformed HTTP response: missing header terminator".to_string());
    };
    let header_str = std::str::from_utf8(&raw[..header_end])
        .map_err(|_| "HTTP response headers are not valid UTF-8".to_string())?;
    let status_line = header_str
        .lines()
        .next()
        .ok_or_else(|| "missing HTTP status line".to_string())?;
    let status_code = status_line
        .split_whitespace()
        .nth(1)
        .and_then(|s| s.parse::<u16>().ok())
        .ok_or_else(|| format!("invalid HTTP status line: '{status_line}'"))?;

    let body_all = &raw[header_end + 4..];
    // M-26: Strictly enforce Content-Length and fail closed on EOF or timeout before full body arrives!
    let body_bytes = if let Some(cl) = expected_content_length {
        if body_all.len() < cl {
            return Err(format!(
                "M-26: truncated HTTP response from {host_header}: received {} of {cl} Content-Length bytes",
                body_all.len()
            ));
        }
        &body_all[..cl]
    } else if timed_out {
        return Err(format!(
            "M-26: HTTP read timeout before EOF from {host_header}"
        ));
    } else {
        body_all
    };
    let resp_body = String::from_utf8(body_bytes.to_vec())
        .map_err(|_| "HTTP response body is not valid UTF-8".to_string())?;

    Ok((status_code, resp_body, connected_ip))
}

#[allow(clippy::too_many_arguments)]
fn http_request_with_headers_and_policy(
    addr: &str,
    method: &str,
    target: &str,
    body: Option<&[u8]>,
    content_type: Option<&str>,
    extra_headers: &[(&str, &str)],
    timeout: Duration,
    block_private_and_loopback: bool,
) -> Result<(u16, String), String> {
    http_request_pinned_ip_with_policy(
        addr,
        None,
        method,
        target,
        body,
        content_type,
        extra_headers,
        timeout,
        block_private_and_loopback,
    )
    .map(|(status, body, _)| (status, body))
}

// ============================================================================
// 7. Minimal HTTP/1.1 Server Parser & Response Builder
// ============================================================================

#[derive(Debug, Clone)]
struct HttpRequest {
    method: String,
    path: String,
    query: Option<String>,
    host: Option<String>,
    origin: Option<String>,
    sec_fetch_site: Option<String>,
    content_type: Option<String>,
    peer_addr_header: Option<String>,
    peer_mac_header: Option<String>,
    body: Vec<u8>,
}

impl HttpRequest {
    fn query_param<'a>(&'a self, key: &str) -> Option<&'a str> {
        let q = self.query.as_deref()?;
        for pair in q.split('&') {
            if let Some((k, v)) = pair.split_once('=') {
                if k == key {
                    return Some(v);
                }
            }
        }
        None
    }
}

#[derive(Debug, Clone)]
struct HttpResponse {
    status_code: u16,
    status_text: &'static str,
    content_type: &'static str,
    body: String,
}

impl HttpResponse {
    fn json(status_code: u16, status_text: &'static str, body: String) -> Self {
        Self {
            status_code,
            status_text,
            content_type: "application/json; charset=utf-8",
            body,
        }
    }

    fn ok_json(body: String) -> Self {
        Self::json(200, "OK", body)
    }

    fn err_json(status_code: u16, status_text: &'static str, msg: &str) -> Self {
        Self::json(
            status_code,
            status_text,
            format!("{{\"error\":\"{}\"}}", json_escape(msg)),
        )
    }

    fn no_content() -> Self {
        Self {
            status_code: 204,
            status_text: "No Content",
            content_type: "text/plain; charset=utf-8",
            body: String::new(),
        }
    }

    fn to_http_bytes(&self) -> Vec<u8> {
        let cors_header = std::env::var("VRNM_CORS_ORIGIN")
            .ok()
            .filter(|s| !s.is_empty() && !s.contains('\r') && !s.contains('\n'))
            .map(|origin| {
                format!(
                    "Access-Control-Allow-Origin: {origin}\r\n\
                     Access-Control-Allow-Methods: GET, POST, OPTIONS\r\n\
                     Access-Control-Allow-Headers: Content-Type, X-VRNM-Peer-Addr, X-VRNM-Peer-Mac\r\n"
                )
            })
            .unwrap_or_default();
        // M-11: Emit full defensive browser security headers (CSP, clickjacking, referrer, no-store).
        let csp = if self.content_type.starts_with("text/html") {
            "default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'; frame-ancestors 'none'"
        } else {
            "default-src 'none'; frame-ancestors 'none'"
        };
        let header = format!(
            "HTTP/1.1 {} {}\r\n\
             Content-Type: {}\r\n\
             Content-Length: {}\r\n\
             X-Content-Type-Options: nosniff\r\n\
             X-Frame-Options: DENY\r\n\
             Referrer-Policy: no-referrer\r\n\
             Cache-Control: no-store\r\n\
             Content-Security-Policy: {}\r\n\
             {}Connection: close\r\n\r\n",
            self.status_code,
            self.status_text,
            self.content_type,
            self.body.len(),
            csp,
            cors_header,
        );
        let mut buf = Vec::with_capacity(header.len() + self.body.len());
        buf.extend_from_slice(header.as_bytes());
        buf.extend_from_slice(self.body.as_bytes());
        buf
    }
}

fn find_header_end(buf: &[u8]) -> Option<usize> {
    buf.windows(4).position(|w| w == b"\r\n\r\n")
}

fn is_valid_http_header_name(name: &str) -> bool {
    !name.is_empty()
        && name.bytes().all(|b| {
            b > 0x20
                && b < 0x7f
                && !matches!(
                    b,
                    b'(' | b')'
                        | b'<'
                        | b'>'
                        | b'@'
                        | b','
                        | b';'
                        | b':'
                        | b'\\'
                        | b'"'
                        | b'/'
                        | b'['
                        | b']'
                        | b'?'
                        | b'='
                        | b'{'
                        | b'}'
                )
        })
}

fn has_disallowed_header_value_bytes(val: &str) -> bool {
    val.bytes()
        .any(|b| b == 0 || (b < 0x20 && b != b'\t') || b == 0x7f)
}

fn validate_p2p_http_host(
    raw_host: &str,
    local_sock: Option<SocketAddr>,
    advertise_addr: Option<&str>,
) -> bool {
    let h_trim = raw_host.trim();
    if h_trim.is_empty() {
        return false;
    }
    let host_only = if h_trim.starts_with('[') {
        h_trim
            .split_once(']')
            .map(|(inside, _)| &inside[1..])
            .unwrap_or(h_trim)
    } else if let Some((h, _port)) = h_trim.rsplit_once(':') {
        if h.contains(':') {
            h_trim
        } else {
            h
        }
    } else {
        h_trim
    };
    let is_loopback_host = host_only.eq_ignore_ascii_case("localhost")
        || host_only
            .parse::<IpAddr>()
            .is_ok_and(|ip| ip.is_loopback());
    let matches_local_sock = local_sock.is_some_and(|la| {
        host_only
            .parse::<IpAddr>()
            .is_ok_and(|ip| canonicalize_ip(ip) == canonicalize_ip(la.ip()))
    });
    let matches_advertise = advertise_addr
        .and_then(|adv| parse_host_port(adv).ok())
        .is_some_and(|(adv_host, _)| adv_host.eq_ignore_ascii_case(host_only));
    let matches_env_allowlist = ["VRNM_P2P_ALLOWED_HOSTS", "VRNM_GATEWAY_ALLOWED_HOSTS"]
        .iter()
        .any(|var| {
            std::env::var(var).ok().is_some_and(|list| {
                list.split(',')
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .any(|allowed| {
                        allowed.eq_ignore_ascii_case(h_trim)
                            || allowed.eq_ignore_ascii_case(host_only)
                    })
            })
        });
    is_loopback_host || matches_local_sock || matches_advertise || matches_env_allowlist
}

fn read_http_request(
    stream: &mut TcpStream,
    advertise_addr: Option<&str>,
) -> Result<HttpRequest, (u16, &'static str, String)> {
    let bad = |msg: &str| (400u16, "Bad Request", msg.to_string());
    let deadline = Instant::now() + HTTP_READ_DEADLINE;
    let mut raw = Vec::with_capacity(1024);
    let mut chunk = [0u8; 2048];

    let header_end = loop {
        if let Some(pos) = find_header_end(&raw) {
            if pos > MAX_HTTP_HEADER_BYTES {
                return Err(bad("HTTP headers exceed maximum allowed size"));
            }
            break pos;
        }
        if raw.len() > MAX_HTTP_HEADER_BYTES {
            return Err(bad("HTTP headers exceed maximum allowed size"));
        }
        let Some(remaining_time) = deadline.checked_duration_since(Instant::now()) else {
            return Err(bad("HTTP request read deadline exceeded"));
        };
        if remaining_time.is_zero() {
            return Err(bad("HTTP request read deadline exceeded"));
        }
        let _ = stream.set_read_timeout(Some(remaining_time));
        let n = stream
            .read(&mut chunk)
            .map_err(|e| (400, "Bad Request", format!("failed to read HTTP request: {e}")))?;
        if n == 0 {
            return Err(bad("connection closed before HTTP header terminator"));
        }
        raw.extend_from_slice(&chunk[..n]);
    };

    if raw[..header_end].contains(&0) {
        return Err(bad("HTTP headers contain NUL byte"));
    }
    let header_str = std::str::from_utf8(&raw[..header_end])
        .map_err(|_| bad("HTTP headers contain invalid UTF-8"))?;
    let mut lines = header_str.split("\r\n");
    let request_line = lines
        .next()
        .ok_or_else(|| bad("missing HTTP request line"))?;
    if request_line.is_empty()
        || request_line.bytes().any(|b| b < 0x20 || b == 0x7f)
    {
        return Err(bad("malformed HTTP request line"));
    }
    let mut parts = request_line.split(' ');
    let method_str = parts
        .next()
        .ok_or_else(|| bad("missing HTTP method"))?;
    let raw_target = parts
        .next()
        .ok_or_else(|| bad("missing HTTP request target"))?;
    let version = parts
        .next()
        .ok_or_else(|| bad("missing HTTP version"))?;
    if parts.next().is_some() {
        return Err(bad("malformed HTTP request line: unexpected trailing tokens"));
    }
    if method_str.is_empty()
        || method_str.len() > 16
        || !method_str.bytes().all(|b| b.is_ascii_uppercase())
    {
        return Err(bad("invalid HTTP method"));
    }
    if raw_target.is_empty()
        || (!raw_target.starts_with('/') && !(method_str == "OPTIONS" && raw_target == "*"))
    {
        return Err(bad("invalid HTTP request target"));
    }
    if version != "HTTP/1.1" && version != "HTTP/1.0" {
        return Err(bad("unsupported HTTP version"));
    }
    let method = method_str.to_string();
    let (path, query) = match raw_target.split_once('?') {
        Some((p, q)) => (p.to_string(), Some(q.to_string())),
        None => (raw_target.to_string(), None),
    };

    let mut content_length: usize = 0;
    let mut seen_content_length = false;
    let mut seen_transfer_encoding = false;
    let mut header_count: usize = 0;
    let mut host: Option<String> = None;
    let mut origin: Option<String> = None;
    let mut sec_fetch_site: Option<String> = None;
    let mut content_type: Option<String> = None;
    let mut peer_addr_header: Option<String> = None;
    let mut peer_mac_header: Option<String> = None;
    for line in lines {
        header_count += 1;
        if header_count > MAX_HTTP_HEADERS {
            return Err(bad("too many HTTP headers"));
        }
        if line.is_empty() || line.contains('\r') || line.contains('\n') {
            return Err(bad("malformed HTTP header line"));
        }
        let Some((name, val)) = line.split_once(':') else {
            return Err(bad("malformed HTTP header: missing colon"));
        };
        if !is_valid_http_header_name(name) {
            return Err(bad("malformed HTTP header name"));
        }
        if has_disallowed_header_value_bytes(val) {
            return Err(bad("HTTP header contains disallowed control bytes"));
        }
        if name.eq_ignore_ascii_case("content-length") {
            if seen_content_length {
                return Err(bad("duplicate Content-Length header"));
            }
            seen_content_length = true;
            let trimmed_val = val.trim();
            if trimmed_val.is_empty() || !trimmed_val.bytes().all(|b| b.is_ascii_digit()) {
                return Err(bad("invalid Content-Length header"));
            }
            content_length = trimmed_val
                .parse::<usize>()
                .map_err(|_| bad("invalid Content-Length header"))?;
        } else if name.eq_ignore_ascii_case("transfer-encoding") {
            seen_transfer_encoding = true;
        } else if name.eq_ignore_ascii_case("content-type") {
            if content_type.is_some() {
                return Err(bad("M-11: duplicate Content-Type header rejected"));
            }
            content_type = Some(val.trim().to_string());
        } else if name.eq_ignore_ascii_case("host") {
            if host.is_some() {
                return Err(bad("M-11: duplicate Host header rejected"));
            }
            host = Some(val.trim().to_string());
        } else if name.eq_ignore_ascii_case("origin") {
            if origin.is_some() {
                return Err(bad("M-11: duplicate Origin header rejected"));
            }
            origin = Some(val.trim().to_string());
        } else if name.eq_ignore_ascii_case("sec-fetch-site") {
            if sec_fetch_site.is_some() {
                return Err(bad("M-11: duplicate Sec-Fetch-Site header rejected"));
            }
            sec_fetch_site = Some(val.trim().to_string());
        } else if name.eq_ignore_ascii_case("x-vrnm-peer-addr") {
            if peer_addr_header.is_some() {
                return Err(bad("M-11: duplicate X-VRNM-Peer-Addr header rejected"));
            }
            peer_addr_header = Some(val.trim().to_string());
        } else if name.eq_ignore_ascii_case("x-vrnm-peer-mac") {
            if peer_mac_header.is_some() {
                return Err(bad("M-11: duplicate X-VRNM-Peer-Mac header rejected"));
            }
            peer_mac_header = Some(val.trim().to_string());
        }
    }
    if seen_transfer_encoding && seen_content_length {
        return Err(bad("conflicting Transfer-Encoding and Content-Length headers"));
    }
    if seen_transfer_encoding {
        return Err(bad("Transfer-Encoding request header is not supported"));
    }
    if content_length > MAX_HTTP_BODY_BYTES {
        return Err(bad("HTTP body exceeds maximum allowed size"));
    }
    // M-11: Require non-empty Host header on HTTP/1.1 (RFC 9112) and validate against
    // loopback / local socket / advertise_addr / allowlist to block DNS-rebinding CSRF!
    if version == "HTTP/1.1" && host.as_deref().is_none_or(|h| h.is_empty()) {
        return Err(bad("M-11: HTTP/1.1 request missing Host header"));
    }
    if let Some(ref raw_host) = host
        && !validate_p2p_http_host(raw_host, stream.local_addr().ok(), advertise_addr)
    {
        return Err((
            403,
            "Forbidden",
            "M-11: DNS-rebinding protection rejected disallowed Host header".to_string(),
        ));
    }

    let body_start = header_end + 4;
    // Cap initial allocation so a spoofed large Content-Length cannot cause upfront OOM.
    let mut body = Vec::with_capacity(content_length.min(8192));
    if raw.len() > body_start {
        let already = (raw.len() - body_start).min(content_length);
        body.extend_from_slice(&raw[body_start..body_start + already]);
    }
    while body.len() < content_length {
        let Some(remaining_time) = deadline.checked_duration_since(Instant::now()) else {
            return Err(bad("HTTP request body read deadline exceeded"));
        };
        if remaining_time.is_zero() {
            return Err(bad("HTTP request body read deadline exceeded"));
        }
        let _ = stream.set_read_timeout(Some(remaining_time));
        let remaining = content_length - body.len();
        let to_read = remaining.min(chunk.len());
        let n = stream
            .read(&mut chunk[..to_read])
            .map_err(|e| (400, "Bad Request", format!("failed to read HTTP body: {e}")))?;
        if n == 0 {
            return Err(bad("truncated HTTP request body"));
        }
        body.extend_from_slice(&chunk[..n]);
    }

    Ok(HttpRequest {
        method,
        path,
        query,
        host,
        origin,
        sec_fetch_site,
        content_type,
        peer_addr_header,
        peer_mac_header,
        body,
    })
}

// ============================================================================
// 8. Zero-Dependency JSON Serialization & Recursive-Descent Parser
// ============================================================================

fn peer_info_to_json(p: &PeerInfo) -> String {
    format!(
        "{{\"node_id\":{},\"addr\":\"{}\",\"height\":{},\"pop_score\":{},\"qber\":{:.6},\"last_seen_secs\":{},\"healthy\":{}}}",
        p.node_id,
        json_escape(&p.addr),
        p.height,
        p.pop_score,
        p.qber,
        p.last_seen_secs,
        p.healthy
    )
}

fn peers_to_json(peers: &[PeerInfo]) -> String {
    let mut out = String::from("[");
    for (i, p) in peers.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&peer_info_to_json(p));
    }
    out.push(']');
    out
}

fn blocks_to_json(blocks: &[P2pBlock]) -> String {
    let mut out = String::from("[");
    for (i, b) in blocks.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&b.to_json());
    }
    out.push(']');
    out
}

fn peer_info_from_json(v: &JsonValue) -> Result<PeerInfo, String> {
    let node_id = v
        .get_u64("node_id")
        .ok_or_else(|| "missing or invalid u64 field 'node_id'".to_string())?;
    let addr = v
        .get_str("addr")
        .ok_or_else(|| "missing string field 'addr'".to_string())?
        .to_string();
    let height = v.get_u64("height").unwrap_or(0);
    let pop_score = v.get_u64("pop_score").unwrap_or(0);
    let qber = v.get_f64("qber").unwrap_or(0.0);
    let last_seen_secs = v.get_u64("last_seen_secs").unwrap_or_else(now_secs);
    // H-36: Never trust remote peer's self-reported `"healthy": true`; local outbound dial-back
    // must verify liveness before marking any peer healthy!
    Ok(PeerInfo {
        node_id,
        addr,
        height,
        pop_score,
        qber,
        last_seen_secs,
        healthy: false,
    })
}

fn handshake_response_to_json_with_transport(
    resp: &HandshakeResponse,
    hs_mac: &[u8; 32],
    transport: Option<(&OtsPublicKey, Option<&OtsSignature>, Option<&[u8]>)>,
) -> String {
    let vid_json = match resp.validator_id {
        Some(v) => v.to_string(),
        None => "null".to_string(),
    };
    let sig_json = match resp.vote_sig.as_ref() {
        Some(sig) => format!("\"{}\"", hex_encode(&sig.ots_sig_bytes)),
        None => "null".to_string(),
    };
    let tpk_json = match transport {
        Some((tpk, _, _)) => format!("\"{}\"", hex_encode(&tpk.to_bytes())),
        None => "null".to_string(),
    };
    let tsig_json = match transport.and_then(|(_, s, _)| s) {
        Some(sig) => format!("\"{}\"", hex_encode(&sig.to_bytes())),
        None => "null".to_string(),
    };
    let tcert_json = match transport.and_then(|(_, _, c)| c) {
        Some(cert) => format!("\"{}\"", hex_encode(cert)),
        None => "null".to_string(),
    };
    format!(
        "{{\"responder_id_hex\":\"{}\",\"advertise_addr\":\"{}\",\"challenge_nonce_hex\":\"{}\",\"validator_id\":{},\"vote_sig_hex\":{},\"identity_proof_digest_hex\":\"{}\",\"handshake_mac_hex\":\"{}\",\"transport_pubkey_hex\":{},\"transport_sig_hex\":{},\"transport_cert_hex\":{}}}",
        hex_encode(&resp.responder_id),
        json_escape(&resp.advertise_addr),
        hex_encode(&resp.challenge_nonce),
        vid_json,
        sig_json,
        hex_encode(&resp.identity_proof_digest),
        hex_encode(hs_mac),
        tpk_json,
        tsig_json,
        tcert_json,
    )
}

#[allow(dead_code)]
fn handshake_response_to_json_with_mac(resp: &HandshakeResponse, hs_mac: &[u8; 32]) -> String {
    handshake_response_to_json_with_transport(resp, hs_mac, None)
}

#[allow(dead_code)]
fn handshake_response_to_json(resp: &HandshakeResponse) -> String {
    let vid_json = match resp.validator_id {
        Some(v) => v.to_string(),
        None => "null".to_string(),
    };
    let sig_json = match resp.vote_sig.as_ref() {
        Some(sig) => format!("\"{}\"", hex_encode(&sig.ots_sig_bytes)),
        None => "null".to_string(),
    };
    format!(
        "{{\"responder_id_hex\":\"{}\",\"advertise_addr\":\"{}\",\"challenge_nonce_hex\":\"{}\",\"validator_id\":{},\"vote_sig_hex\":{},\"identity_proof_digest_hex\":\"{}\"}}",
        hex_encode(&resp.responder_id),
        json_escape(&resp.advertise_addr),
        hex_encode(&resp.challenge_nonce),
        vid_json,
        sig_json,
        hex_encode(&resp.identity_proof_digest),
    )
}

/// Keyed SHA3-256 handshake MAC binding `msg` AND optional `validator_id` (HIGH-12, CRIT-05).
fn compute_p2p_handshake_mac(
    hs_key: &[u8; 32],
    msg: &[u8],
    validator_id: Option<u64>,
) -> [u8; 32] {
    let mut h = crate::keccak::Sha3_256::new();
    h.update(b"VRNM_P2P_HANDSHAKE_MAC_V2");
    h.update(hs_key);
    h.update(msg);
    match validator_id {
        Some(vid) => {
            h.update(&[1u8]);
            h.update(&vid.to_le_bytes());
        }
        None => {
            h.update(&[0u8]);
        }
    }
    h.finalize()
}

#[derive(Debug, Clone)]
struct ParsedTransportHandshake {
    pubkey: Option<OtsPublicKey>,
    sig: Option<OtsSignature>,
    cert: Option<ValidatorTransportCert>,
}

fn parse_handshake_response_json_with_transport(
    body: &str,
) -> Result<(HandshakeResponse, Option<[u8; 32]>, ParsedTransportHandshake), String> {
    let v = parse_json(body)?;
    let resp_id_bytes = v
        .get_str("responder_id_hex")
        .and_then(decode_hex_strict)
        .filter(|b| b.len() == 32)
        .ok_or_else(|| "missing or invalid responder_id_hex".to_string())?;
    let nonce_bytes = v
        .get_str("challenge_nonce_hex")
        .and_then(decode_hex_strict)
        .filter(|b| b.len() == 32)
        .ok_or_else(|| "missing or invalid challenge_nonce_hex".to_string())?;
    let digest_bytes = v
        .get_str("identity_proof_digest_hex")
        .and_then(decode_hex_strict)
        .filter(|b| b.len() == 32)
        .ok_or_else(|| "missing or invalid identity_proof_digest_hex".to_string())?;
    let advertise_addr = v
        .get_str("advertise_addr")
        .ok_or_else(|| "missing advertise_addr".to_string())?
        .to_string();
    let validator_id = v.get_u64("validator_id");
    let vote_sig = match (validator_id, v.get_str("vote_sig_hex")) {
        (Some(vid), Some(sig_hex)) => {
            let sig_bytes = decode_hex_strict(sig_hex)
                .ok_or_else(|| "invalid vote_sig_hex".to_string())?;
            Some(ValidatorVoteSig {
                validator_id: vid,
                ots_sig_bytes: sig_bytes,
                uss_tag: None,
            })
        }
        (None, Some(_)) => return Err("vote_sig_hex provided without validator_id".to_string()),
        _ => None,
    };
    let hs_mac = match v.get_str("handshake_mac_hex") {
        Some(hex) => {
            let b = decode_hex_strict(hex)
                .filter(|b| b.len() == 32)
                .ok_or_else(|| "invalid 32-byte handshake_mac_hex".to_string())?;
            let mut arr = [0u8; 32];
            arr.copy_from_slice(&b);
            Some(arr)
        }
        None => None,
    };
    let transport_pubkey = v
        .get_str("transport_pubkey_hex")
        .and_then(decode_hex_strict)
        .and_then(|b| OtsPublicKey::from_bytes(&b).ok());
    let transport_sig = v
        .get_str("transport_sig_hex")
        .and_then(decode_hex_strict)
        .and_then(|b| OtsSignature::from_bytes(&b).ok());
    let transport_cert = v
        .get_str("transport_cert_hex")
        .and_then(decode_hex_strict)
        .and_then(|b| ValidatorTransportCert::from_bytes(&b));
    let mut responder_id = [0u8; 32];
    responder_id.copy_from_slice(&resp_id_bytes);
    let mut challenge_nonce = [0u8; 32];
    challenge_nonce.copy_from_slice(&nonce_bytes);
    let mut identity_proof_digest = [0u8; 32];
    identity_proof_digest.copy_from_slice(&digest_bytes);
    Ok((
        HandshakeResponse {
            responder_id,
            advertise_addr,
            challenge_nonce,
            validator_id,
            vote_sig,
            identity_proof_digest,
        },
        hs_mac,
        ParsedTransportHandshake {
            pubkey: transport_pubkey,
            sig: transport_sig,
            cert: transport_cert,
        },
    ))
}

#[allow(dead_code)]
fn parse_handshake_response_json_with_mac(
    body: &str,
) -> Result<(HandshakeResponse, Option<[u8; 32]>), String> {
    parse_handshake_response_json_with_transport(body).map(|(resp, mac, _)| (resp, mac))
}

#[allow(dead_code)]
fn parse_handshake_response_json(body: &str) -> Result<HandshakeResponse, String> {
    parse_handshake_response_json_with_mac(body).map(|(resp, _)| resp)
}

fn parse_peers_json(json_str: &str) -> Result<Vec<PeerInfo>, String> {
    let val = parse_json(json_str)?;
    let JsonValue::Array(items) = val else {
        return Err("expected JSON array of peers".to_string());
    };
    // H-16: Cap parsed gossip peer lists at `MAX_PEERS` (64) to block amplification floods.
    let cap = items.len().min(MAX_PEERS);
    let mut peers = Vec::with_capacity(cap);
    for item in items.iter().take(MAX_PEERS) {
        if let Ok(p) = peer_info_from_json(item) {
            peers.push(p);
        }
    }
    Ok(peers)
}

/// Parse locally MAC-authenticated (`VP2PMAC1`) `peers.json` persisted by THIS node.
/// Preserves the locally verified `healthy` flag written by `try_persist_peers_json` so
/// verified peers survive restarts while still skipping any `healthy: false` entries (H-08),
/// whereas untrusted network gossip (`parse_peers_json`) unconditionally forces `healthy: false` (H-36).
fn parse_persisted_peers_json(json_str: &str) -> Result<Vec<PeerInfo>, String> {
    let val = parse_json(json_str)?;
    let JsonValue::Array(items) = val else {
        return Err("expected JSON array of peers".to_string());
    };
    let mut peers = Vec::with_capacity(items.len());
    for item in &items {
        if let Ok(mut p) = peer_info_from_json(item) {
            p.healthy = item.get_bool("healthy").unwrap_or(false);
            peers.push(p);
        }
    }
    Ok(peers)
}

fn parse_blocks_json(json_str: &str) -> Result<Vec<P2pBlock>, String> {
    let val = parse_json(json_str)?;
    let JsonValue::Array(items) = val else {
        return Err("expected JSON array of blocks".to_string());
    };
    let mut blocks = Vec::with_capacity(items.len());
    for item in &items {
        blocks.push(P2pBlock::from_json_value(item)?);
    }
    Ok(blocks)
}

/// Escape a string for safe inclusion inside a JSON string literal.
pub fn json_escape(input: &str) -> String {
    let mut out = String::with_capacity(input.len() + 8);
    for ch in input.chars() {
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
enum JsonValue {
    Null,
    #[allow(dead_code)]
    Bool(bool),
    Number(String),
    Str(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

impl JsonValue {
    fn get(&self, key: &str) -> Option<&JsonValue> {
        match self {
            JsonValue::Object(map) => map.get(key),
            _ => None,
        }
    }

    fn get_u64(&self, key: &str) -> Option<u64> {
        match self.get(key)? {
            JsonValue::Number(s) => s.parse::<u64>().ok(),
            _ => None,
        }
    }

    fn get_u32(&self, key: &str) -> Option<u32> {
        match self.get(key)? {
            JsonValue::Number(s) => s.parse::<u32>().ok(),
            _ => None,
        }
    }

    fn get_f64(&self, key: &str) -> Option<f64> {
        match self.get(key)? {
            JsonValue::Number(s) => s.parse::<f64>().ok(),
            _ => None,
        }
    }

    fn get_str(&self, key: &str) -> Option<&str> {
        match self.get(key)? {
            JsonValue::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn get_bool(&self, key: &str) -> Option<bool> {
        match self.get(key)? {
            JsonValue::Bool(b) => Some(*b),
            _ => None,
        }
    }

    fn get_array(&self, key: &str) -> Option<&[JsonValue]> {
        match self.get(key)? {
            JsonValue::Array(arr) => Some(arr.as_slice()),
            _ => None,
        }
    }
}

struct JsonParser<'a> {
    src: &'a [u8],
    pos: usize,
    elements: usize,
}

impl<'a> JsonParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            src: input.as_bytes(),
            pos: 0,
            elements: 0,
        }
    }

    fn count_element(&mut self) -> Result<(), String> {
        self.elements += 1;
        if self.elements > MAX_JSON_ELEMENTS {
            return Err(format!(
                "JSON element limit exceeded (max {MAX_JSON_ELEMENTS})"
            ));
        }
        Ok(())
    }

    fn skip_ws(&mut self) {
        while self.pos < self.src.len() && self.src[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonValue, String> {
        if depth > MAX_JSON_DEPTH {
            return Err("JSON nesting depth exceeded".to_string());
        }
        self.count_element()?;
        self.skip_ws();
        let b = self
            .peek()
            .ok_or_else(|| "unexpected end of JSON input".to_string())?;
        match b {
            b'{' => self.parse_object(depth + 1),
            b'[' => self.parse_array(depth + 1),
            b'"' => self.parse_string().map(JsonValue::Str),
            b't' => self.expect_literal(b"true", JsonValue::Bool(true)),
            b'f' => self.expect_literal(b"false", JsonValue::Bool(false)),
            b'n' => self.expect_literal(b"null", JsonValue::Null),
            b'-' | b'0'..=b'9' => self.parse_number(),
            other => Err(format!("unexpected JSON token '{}'", other as char)),
        }
    }

    fn expect_literal(&mut self, lit: &[u8], val: JsonValue) -> Result<JsonValue, String> {
        if self.src[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err("invalid JSON literal".to_string())
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err("expected '\"'".to_string());
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.src.len() {
            let b = self.src[self.pos];
            self.pos += 1;
            if b < 0x20 {
                return Err("unescaped control byte inside JSON string".to_string());
            }
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' {
                if self.pos >= self.src.len() {
                    return Err("unterminated JSON escape".to_string());
                }
                let esc = self.src[self.pos];
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000c}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        if self.pos + 4 > self.src.len() {
                            return Err("truncated \\uXXXX escape".to_string());
                        }
                        let hex = std::str::from_utf8(&self.src[self.pos..self.pos + 4])
                            .map_err(|_| "invalid UTF-8 in \\u escape".to_string())?;
                        // L-10: Require strictly 4 ASCII hex digits (forbid leading '+' in from_str_radix).
                        if !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                            return Err("invalid hex in \\u escape".to_string());
                        }
                        let code = u32::from_str_radix(hex, 16)
                            .map_err(|_| "invalid hex in \\u escape".to_string())?;
                        self.pos += 4;
                        let ch = char::from_u32(code)
                            .ok_or_else(|| "invalid Unicode scalar in \\u escape".to_string())?;
                        out.push(ch);
                    }
                    _ => return Err("invalid JSON escape sequence".to_string()),
                }
            } else {
                // Collect contiguous plain UTF-8 bytes up to next quote/backslash/control byte.
                let start = self.pos - 1;
                while self.pos < self.src.len()
                    && self.src[self.pos] != b'"'
                    && self.src[self.pos] != b'\\'
                    && self.src[self.pos] >= 0x20
                {
                    self.pos += 1;
                }
                let slice = std::str::from_utf8(&self.src[start..self.pos])
                    .map_err(|_| "invalid UTF-8 inside JSON string".to_string())?;
                out.push_str(slice);
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_number(&mut self) -> Result<JsonValue, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let digit_start = self.pos;
        while self.pos < self.src.len() && self.src[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        if self.pos == digit_start {
            return Err("invalid JSON number".to_string());
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            let frac_start = self.pos;
            while self.pos < self.src.len() && self.src[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
            if self.pos == frac_start {
                return Err("invalid JSON fractional number".to_string());
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            let exp_start = self.pos;
            while self.pos < self.src.len() && self.src[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
            if self.pos == exp_start {
                return Err("invalid JSON exponent".to_string());
            }
        }
        let s = std::str::from_utf8(&self.src[start..self.pos])
            .map_err(|_| "invalid UTF-8 in JSON number".to_string())?;
        Ok(JsonValue::Number(s.to_string()))
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonValue, String> {
        self.pos += 1; // '['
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
                _ => return Err("expected ',' or ']' in JSON array".to_string()),
            }
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonValue, String> {
        self.pos += 1; // '{'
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
            if self.peek() != Some(b':') {
                return Err("expected ':' after JSON object key".to_string());
            }
            self.pos += 1;
            let val = self.parse_value(depth)?;
            // L-10: Reject duplicate JSON object keys to eliminate parser ambiguity.
            if map.contains_key(&key) {
                return Err(format!("duplicate JSON object key '{key}'"));
            }
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                _ => return Err("expected ',' or '}' in JSON object".to_string()),
            }
        }
    }
}

fn parse_json(input: &str) -> Result<JsonValue, String> {
    let mut parser = JsonParser::new(input);
    let val = parser.parse_value(0)?;
    parser.skip_ws();
    if parser.pos != parser.src.len() {
        return Err("trailing characters after JSON value".to_string());
    }
    Ok(val)
}

// ============================================================================
// 9. Small Utilities (Hex Encoding, Timestamps)
// ============================================================================

fn now_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn hex_decode_16(s: &str) -> Option<[u8; 16]> {
    if s.len() != 32 {
        return None;
    }
    let bytes = s.as_bytes();
    let mut out = [0u8; 16];
    for i in 0..16 {
        let hi = hex_nibble(bytes[2 * i])?;
        let lo = hex_nibble(bytes[2 * i + 1])?;
        out[i] = (hi << 4) | lo;
    }
    Some(out)
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

// ============================================================================
// 10. Comprehensive Multi-Node Live TCP Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unit_test_peer_connections_stay_on_loopback() {
        let timeout = Duration::from_secs(1);
        for addr in ["198.51.100.55:9999", "[2001:db8::1]:9999", "[::ffff:192.0.2.1]:9999"] {
            let err = connect_peer_timeout(&addr.parse().unwrap(), timeout).unwrap_err();
            assert_eq!(err.kind(), io::ErrorKind::NetworkUnreachable);
            assert_eq!(err.to_string(), "unit tests only connect to loopback peers");
        }
        let local = TcpListener::bind("127.0.0.1:0").unwrap();
        let stream = connect_peer_timeout(&local.local_addr().unwrap(), timeout).unwrap();
        assert_eq!(stream.peer_addr().unwrap(), local.local_addr().unwrap());
    }

    fn spawn_node_with_key(
        node_id: u64,
        seeds: Vec<String>,
        cluster_seal_key: Option<BlockSealKey>,
    ) -> P2pNode {
        let node = P2pNode::bind(P2pNodeConfig {
            node_id,
            bind_addr: "127.0.0.1:0".to_string(),
            advertise_addr: "127.0.0.1:0".to_string(),
            seeds,
            gossip_interval_ms: 40,
            cluster_seal_key,
        })
        .expect("bind P2pNode on 127.0.0.1:0");
        node.start().expect("start P2pNode");
        node
    }

    fn spawn_node(node_id: u64, seeds: Vec<String>) -> P2pNode {
        spawn_node_with_key(node_id, seeds, None)
    }

    fn fresh_auth_key(page_id: u64) -> (u64, u128, u128) {
        let r = loop {
            let v = random_field_elem();
            if v != 0 {
                break v;
            }
        };
        let s = random_field_elem();
        (page_id, r, s)
    }

    fn register_key_on_nodes(nodes: &[&P2pNode], account_id: u32, key: (u64, u128, u128)) {
        for n in nodes {
            n.state()
                .lock()
                .unwrap()
                .register_sender_auth_keys(account_id, &[key])
                .expect("register sender auth key");
        }
    }

    fn wait_until<F>(timeout_ms: u64, mut cond: F) -> bool
    where
        F: FnMut() -> bool,
    {
        let start = std::time::Instant::now();
        let limit = Duration::from_millis(timeout_ms);
        while start.elapsed() < limit {
            if cond() {
                return true;
            }
            thread::sleep(Duration::from_millis(15));
        }
        cond()
    }

    #[test]
    fn test_transitive_peer_discovery_three_nodes() {
        let cluster_key = BlockSealKey::generate();
        // Node 0: seed node with no seeds of its own.
        let node0 = spawn_node_with_key(0, vec![], Some(cluster_key.clone()));
        let addr0 = node0.advertise_addr();

        // Node 1: knows ONLY Node 0.
        let node1 = spawn_node_with_key(1, vec![addr0.clone()], Some(cluster_key.clone()));
        let addr1 = node1.advertise_addr();

        // Node 2: knows ONLY Node 1 (does NOT know Node 0!).
        let node2 = spawn_node_with_key(2, vec![addr1.clone()], Some(cluster_key));
        let addr2 = node2.advertise_addr();

        // Wait for automatic transitive gossip rounds to build a full 3-node mesh.
        let converged = wait_until(3_000, || {
            let n0_has_2 = node0.state().lock().unwrap().peers.contains_key(&addr2);
            let n2_has_0 = node2.state().lock().unwrap().peers.contains_key(&addr0);
            let n1_has_both = {
                let s1 = node1.state();
                let g = s1.lock().unwrap();
                g.peers.contains_key(&addr0) && g.peers.contains_key(&addr2)
            };
            n0_has_2 && n2_has_0 && n1_has_both
        });
        assert!(
            converged,
            "3-node transitive gossip failed to form full mesh A <-> B <-> C"
        );

        // Auto-discovering wallet helper querying ONLY Node 2 must discover all 3 nodes.
        let discovered = discover_network_peers(&addr2).expect("discover_network_peers(node2)");
        let discovered_addrs: BTreeSet<String> = discovered.iter().map(|p| p.addr.clone()).collect();
        assert_eq!(discovered_addrs.len(), 3);
        assert!(discovered_addrs.contains(&addr0));
        assert!(discovered_addrs.contains(&addr1));
        assert!(discovered_addrs.contains(&addr2));

        // Verify /health and /status endpoints on Node 2.
        let (st_health, body_health) = http_get(&addr2, "/health").expect("GET /health");
        assert_eq!(st_health, 200);
        let hj = parse_json(&body_health).expect("parse /health json");
        assert_eq!(hj.get_str("status"), Some("ok"));
        assert_eq!(hj.get_str("network"), Some("vernam-vrnm-p2p"));
        assert_eq!(hj.get_u64("node_id"), Some(2));
        assert_eq!(hj.get_u64("peers"), Some(2));

        let (st_status, body_status) = http_get(&addr2, "/status").expect("GET /status");
        assert_eq!(st_status, 200);
        let sj = parse_json(&body_status).expect("parse /status json");
        assert_eq!(sj.get_u64("node_id"), Some(2));
        assert_eq!(sj.get_str("advertise_addr"), Some(addr2.as_str()));
        assert!(sj.get_array("recent_events").is_some());

        node2.stop();
        node1.stop();
        node0.stop();
    }

    #[test]
    fn test_live_cross_node_tx_gossip_and_consensus_propagation() {
        let cluster_key = BlockSealKey::generate();
        let node0 = spawn_node_with_key(0, vec![], Some(cluster_key.clone()));
        let addr0 = node0.advertise_addr();
        let node1 = spawn_node_with_key(1, vec![addr0.clone()], Some(cluster_key.clone()));
        let addr1 = node1.advertise_addr();
        let node2 = spawn_node_with_key(2, vec![addr1.clone()], Some(cluster_key));
        let addr2 = node2.advertise_addr();

        assert!(
            wait_until(3_000, || {
                node0.state().lock().unwrap().healthy_peer_count() == 2
                    && node1.state().lock().unwrap().healthy_peer_count() == 2
                    && node2.state().lock().unwrap().healthy_peer_count() == 2
            }),
            "mesh should converge to 2 healthy peers each"
        );

        // Register one-time CW-MAC sender auth keys BEFORE funding Account #1 (H-33 forbids
        // unauthenticated initial /p2p/register on already-funded accounts).
        let k_acct1 = fresh_auth_key(7);
        let reg_body = format!(
            "{{\"account_id\":1,\"keys\":[{{\"page_id\":7,\"r\":\"{:032x}\",\"s\":\"{:032x}\"}}]}}",
            k_acct1.1, k_acct1.2
        );
        let (st_reg, body_reg) = http_post_json(&addr0, "/p2p/register", &reg_body)
            .expect("POST /p2p/register");
        assert_eq!(st_reg, 200, "register failed: {body_reg}");
        register_key_on_nodes(&[&node1, &node2], 1, k_acct1);

        let k_acct2 = fresh_auth_key(1);
        register_key_on_nodes(&[&node0, &node1, &node2], 2, k_acct2);

        // 1. Send /faucet to Node 0 crediting Account #1 with 1000 VRNM.
        let (st, body) = http_post_json(&addr0, "/faucet", r#"{"account_id":1,"amount":1000}"#)
            .expect("POST /faucet");
        assert_eq!(st, 200, "faucet failed: {body}");

        assert!(
            wait_until(2_500, || {
                node1.state().lock().unwrap().height == 1
                    && node2.state().lock().unwrap().height == 1
            }),
            "faucet block #1 should gossip to Nodes 1 and 2"
        );

        // 2. Send authenticated JSON /p2p/tx to Node 0: Account #1 -> Account #2 (250 VRNM, page_id=7).
        let json_tx = P2pTx::new_authenticated(1, 2, 250, 7, 1, k_acct1.1, k_acct1.2);
        let (st, body) = http_post_json(&addr0, "/p2p/tx", &json_tx.to_json())
            .expect("POST /p2p/tx json");
        assert_eq!(st, 200, "json tx failed: {body}");

        // Wait for block #2 to propagate across the mesh before submitting binary tx on Node 1.
        assert!(
            wait_until(2_500, || {
                node1.state().lock().unwrap().height == 2
                    && node2.state().lock().unwrap().height == 2
            }),
            "tx block #2 should propagate to Nodes 1 and 2"
        );

        // Verify one-time key (1, 7) was burned on ALL 3 nodes!
        for n in [&node0, &node1, &node2] {
            assert!(!n.state().lock().unwrap().sender_auth_keys.contains_key(&(1, 7)));
        }

        // 3. Send raw 48-byte authenticated binary /p2p/tx to Node 1: Account #2 -> Account #3 (50 VRNM, page_id=1).
        let bin_tx = P2pTx::new_authenticated(2, 3, 50, 1, 1, k_acct2.1, k_acct2.2);
        let (st, body) =
            http_post_binary(&addr1, "/p2p/tx", &bin_tx.to_bytes()).expect("POST /p2p/tx binary");
        assert_eq!(st, 200, "binary tx failed: {body}");

        assert!(
            wait_until(2_500, || {
                node0.state().lock().unwrap().height == 3
                    && node1.state().lock().unwrap().height == 3
                    && node2.state().lock().unwrap().height == 3
            }),
            "binary tx block #3 should propagate across all 3 nodes"
        );

        // Verify identical tip tags and exact balances via GET /balance/<id> on all 3 nodes!
        let tip0 = node0.state().lock().unwrap().tip_tag;
        let tip1 = node1.state().lock().unwrap().tip_tag;
        let tip2 = node2.state().lock().unwrap().tip_tag;
        assert_eq!(tip0, tip1);
        assert_eq!(tip1, tip2);

        for addr in [&addr0, &addr1, &addr2] {
            for (acct, expected) in [(1u32, 750u64), (2, 200), (3, 50)] {
                let (st, b) = http_get(addr, &format!("/balance/{acct}")).expect("GET /balance");
                assert_eq!(st, 200);
                let j = parse_json(&b).expect("balance json");
                assert_eq!(j.get_u64("balance"), Some(expected));
                assert_eq!(j.get_u64("height"), Some(3));
            }
        }

        node2.stop();
        node1.stop();
        node0.stop();
    }

    #[test]
    fn test_late_joining_node_auto_catch_up_sync() {
        let cluster_key = BlockSealKey::generate();
        let node0 = spawn_node_with_key(0, vec![], Some(cluster_key.clone()));
        let addr0 = node0.advertise_addr();
        let node1 = spawn_node_with_key(1, vec![addr0.clone()], Some(cluster_key.clone()));
        let addr1 = node1.advertise_addr();
        let node2 = spawn_node_with_key(2, vec![addr1.clone()], Some(cluster_key.clone()));
        let addr2 = node2.advertise_addr();

        assert!(wait_until(3_000, || {
            node0.state().lock().unwrap().healthy_peer_count() == 2
                && node2.state().lock().unwrap().healthy_peer_count() == 2
        }));

        // Produce blocks 1 and 2 BEFORE Node 3 even exists!
        let (st, _) = http_post_json(&addr0, "/faucet", r#"{"account_id":10,"amount":500}"#)
            .expect("faucet");
        assert_eq!(st, 200);
        assert!(wait_until(2_000, || node2.state().lock().unwrap().height == 1));

        let k_acct10 = fresh_auth_key(42);
        register_key_on_nodes(&[&node0, &node1, &node2], 10, k_acct10);

        let tx = P2pTx::new_authenticated(10, 20, 125, 42, 1, k_acct10.1, k_acct10.2);
        let (st, body) = http_post_json(&addr0, "/p2p/tx", &tx.to_json()).expect("tx");
        assert_eq!(st, 200, "tx failed: {body}");
        assert!(wait_until(2_000, || node2.state().lock().unwrap().height == 2));

        // Now start late-joining Node 3 pointing ONLY at Node 2, provisioned with cluster key + sender auth key.
        let node3 = P2pNode::bind(P2pNodeConfig {
            node_id: 3,
            bind_addr: "127.0.0.1:0".to_string(),
            advertise_addr: "127.0.0.1:0".to_string(),
            seeds: vec![addr2.clone()],
            gossip_interval_ms: 40,
            cluster_seal_key: Some(cluster_key),
        })
        .expect("bind node3");
        node3
            .state()
            .lock()
            .unwrap()
            .register_sender_auth_keys(10, &[k_acct10])
            .expect("register sender auth key on node3");
        node3.start().expect("start node3");
        let addr3 = node3.advertise_addr();

        // Node 3 should automatically discover the network AND sync blocks 1..=2!
        let synced = wait_until(3_000, || {
            let s3 = node3.state();
            let g = s3.lock().unwrap();
            g.height == 2 && g.balance_of(10) == 375 && g.balance_of(20) == 125
        });
        assert!(synced, "late-joining Node 3 failed to auto-sync blocks 1..=2");

        // Exact tip tag match and full peer discovery including Node 0.
        assert_eq!(
            node3.state().lock().unwrap().tip_tag,
            node0.state().lock().unwrap().tip_tag
        );
        let (st, bal_body) = http_get(&addr3, "/balance/20").expect("GET /balance/20 on Node 3");
        assert_eq!(st, 200);
        let bj = parse_json(&bal_body).expect("parse balance json");
        assert_eq!(bj.get_u64("balance"), Some(125));
        assert_eq!(bj.get_u64("height"), Some(2));

        node3.stop();
        node2.stop();
        node1.stop();
        node0.stop();
    }

    #[test]
    fn test_replay_and_overdraft_rejection_across_p2p() {
        let cluster_key = BlockSealKey::generate();
        let node0 = spawn_node_with_key(0, vec![], Some(cluster_key.clone()));
        let addr0 = node0.advertise_addr();
        let node1 = spawn_node_with_key(1, vec![addr0.clone()], Some(cluster_key.clone()));
        let addr1 = node1.advertise_addr();

        assert!(wait_until(2_500, || {
            node0.state().lock().unwrap().healthy_peer_count() == 1
                && node1.state().lock().unwrap().healthy_peer_count() == 1
        }));

        // Fund account 1 with 100 VRNM (Block #1).
        let (st, _) = http_post_json(&addr0, "/faucet", r#"{"account_id":1,"amount":100}"#)
            .expect("faucet");
        assert_eq!(st, 200);
        assert!(wait_until(2_000, || node1.state().lock().unwrap().height == 1));

        let k99 = fresh_auth_key(99);
        let k100 = fresh_auth_key(100);
        let k101 = fresh_auth_key(101);
        register_key_on_nodes(&[&node0, &node1], 1, k99);
        register_key_on_nodes(&[&node0, &node1], 1, k100);
        register_key_on_nodes(&[&node0, &node1], 1, k101);

        // Valid transfer of 40 VRNM using (sender=1, page_id=99) (Block #2).
        let valid_tx = P2pTx::new_authenticated(1, 2, 40, 99, 1, k99.1, k99.2);
        let (st, body) = http_post_json(&addr0, "/p2p/tx", &valid_tx.to_json()).expect("valid tx");
        assert_eq!(st, 200, "valid tx failed: {body}");
        assert!(wait_until(2_000, || node1.state().lock().unwrap().height == 2));

        // Replay attack on Node 1 reusing (sender=1, page_id=99) must be rejected with 401 Unauthorized.
        let replay_tx = P2pTx::new_authenticated(1, 2, 10, 99, 2, k99.1, k99.2);
        let (st_replay, body_replay) =
            http_post_json(&addr1, "/p2p/tx", &replay_tx.to_json()).expect("replay tx");
        assert_eq!(st_replay, 401, "expected 401 on replay, got: {body_replay}");
        assert!(
            body_replay.contains("replay"),
            "expected replay error, got: {body_replay}"
        );

        // Authenticated overdraft attack (account 1 only has 60 left, tries to spend 61) must be rejected with 400.
        let overdraft_tx = P2pTx::new_authenticated(1, 2, 61, 100, 3, k100.1, k100.2);
        let (st_overdraft, body_overdraft) =
            http_post_json(&addr1, "/p2p/tx", &overdraft_tx.to_json()).expect("overdraft tx");
        assert_eq!(st_overdraft, 400, "expected 400 on overdraft, got: {body_overdraft}");
        assert!(
            body_overdraft.contains("overdraft") || body_overdraft.contains("insufficient"),
            "expected overdraft error, got: {body_overdraft}"
        );

        // Forged Carter-Wegman block submitted directly to /p2p/block must be rejected with 401.
        let tip = node1.state().lock().unwrap().tip_tag;
        let mut forged = P2pBlock::seal(
            3,
            999,
            &tip,
            now_secs(),
            vec![P2pTx::new_authenticated(1, 2, 10, 101, 4, k101.1, k101.2)],
            &cluster_key,
        );
        forged.block_tag_hex = "deadbeefdeadbeefdeadbeefdeadbeef".to_string();
        let (st_forged, body_forged) =
            http_post_json(&addr1, "/p2p/block", &forged.to_json()).expect("forged block");
        assert_eq!(st_forged, 401);
        assert!(
            body_forged.contains("Carter-Wegman"),
            "expected Carter-Wegman tag error, got: {body_forged}"
        );

        // Replayed tx inside a validly-tagged P2pBlock must also be rejected atomically with 401.
        let replayed_blk = P2pBlock::seal(
            3,
            999,
            &tip,
            now_secs(),
            vec![P2pTx::new_authenticated(1, 2, 10, 99, 5, k99.1, k99.2)],
            &cluster_key,
        );
        let (st_rblk, body_rblk) =
            http_post_json(&addr1, "/p2p/block", &replayed_blk.to_json()).expect("replayed block");
        assert_eq!(st_rblk, 401);
        assert!(body_rblk.contains("replay"), "got: {body_rblk}");

        // State on both nodes must remain cleanly at height 2 with exact balances.
        assert_eq!(node0.state().lock().unwrap().height, 2);
        assert_eq!(node1.state().lock().unwrap().height, 2);
        assert_eq!(node0.state().lock().unwrap().balance_of(1), 60);
        assert_eq!(node1.state().lock().unwrap().balance_of(1), 60);
        assert_eq!(node0.state().lock().unwrap().balance_of(2), 40);
        assert_eq!(node1.state().lock().unwrap().balance_of(2), 40);

        node1.stop();
        node0.stop();
    }

    #[test]
    fn test_dns_seed_resolution_and_announce_validation() {
        // Start seed node on loopback and connect to it via DNS hostname `localhost:<port>`.
        let seed_node = spawn_node(0, vec![]);
        let port = seed_node.local_addr().port();
        let dns_seed = format!("localhost:{port}");

        let resolved = resolve_seed_addrs(&dns_seed).expect("resolve localhost via ToSocketAddrs");
        assert!(!resolved.is_empty());

        let child = spawn_node(1, vec![dns_seed]);
        let child_addr = child.advertise_addr();

        assert!(
            wait_until(2_500, || {
                seed_node.state().lock().unwrap().peers.contains_key(&child_addr)
                    && child.state().lock().unwrap().healthy_peer_count() == 1
            }),
            "DNS seed 'localhost:<port>' failed to bootstrap peer"
        );

        // Malformed address in /p2p/announce must be rejected with 400.
        let (st_bad, _) = http_post_json(
            &seed_node.advertise_addr(),
            "/p2p/announce",
            r#"{"node_id":77,"addr":"not a valid host","height":0,"pop_score":0,"qber":0.0}"#,
        )
        .expect("bad announce");
        assert_eq!(st_bad, 400);

        // Self-announcement must be silently ignored (never inserts self into remote peer map).
        let (st_self, _) = http_post_json(
            &seed_node.advertise_addr(),
            "/p2p/announce",
            &format!(
                "{{\"node_id\":0,\"addr\":\"{}\",\"height\":0,\"pop_score\":100,\"qber\":0.0}}",
                seed_node.advertise_addr()
            ),
        )
        .expect("self announce");
        assert_eq!(st_self, 200);
        let seed_addr = seed_node.advertise_addr();
        assert!(
            !seed_node
                .state()
                .lock()
                .unwrap()
                .peers
                .contains_key(&seed_addr)
        );

        child.stop();
        seed_node.stop();
    }

    #[test]
    fn test_p2p_security_hardening_peer_cap_ssrf_pagination_json_limit_and_forged_sync() {
        // 1. SSRF protection blocks cloud metadata (169.254.169.254) and multicast (224.0.0.1).
        assert!(resolve_seed_addrs("169.254.169.254:80").is_err());
        assert!(resolve_seed_addrs("224.0.0.1:8080").is_err());
        assert!(resolve_seed_addrs("0.0.0.0:8080").is_err());
        assert!(resolve_seed_addrs("[fe80::1]:8080").is_err());
        assert!(resolve_seed_addrs("127.0.0.1:8080").is_ok());

        // 2. JSON element cap rejects oversized arrays.
        let mut huge_json = String::from("[");
        for i in 0..(MAX_JSON_ELEMENTS + 10) {
            if i > 0 {
                huge_json.push(',');
            }
            huge_json.push('0');
        }
        huge_json.push(']');
        assert!(
            parse_json(&huge_json).is_err(),
            "JSON parser must reject > MAX_JSON_ELEMENTS"
        );

        // 3. Peer table cap (MAX_PEERS = 64), SSRF rejection in upsert_peer,
        //    forged future block rejected BEFORE NeedSync, and /p2p/blocks pagination <= 100.
        let test_key = BlockSealKey::generate();
        let mut st = P2pNodeState::new(
            P2pNodeConfig {
                node_id: 0,
                bind_addr: "127.0.0.1:0".to_string(),
                advertise_addr: "127.0.0.1:18080".to_string(),
                seeds: vec![],
                gossip_interval_ms: 1000,
                cluster_seal_key: Some(test_key.clone()),
            },
            "127.0.0.1:18080".parse().unwrap(),
        )
        .expect("init state");

        assert!(
            st.upsert_peer(PeerInfo {
                node_id: 999,
                addr: "169.254.169.254:80".to_string(),
                height: 0,
                pop_score: 0,
                qber: 0.0,
                last_seen_secs: 1,
                healthy: true,
            })
            .is_err(),
            "metadata IP must be rejected by upsert_peer"
        );

        for i in 1..=(MAX_PEERS as u64) {
            st.upsert_peer(PeerInfo {
                node_id: i,
                addr: format!("127.0.0.1:{}", 20000 + i),
                height: 0,
                pop_score: 10,
                qber: 0.01,
                last_seen_secs: i,
                healthy: true,
            })
            .expect("insert within peer cap");
        }
        assert_eq!(st.peers.len(), MAX_PEERS);
        assert!(
            st.upsert_peer(PeerInfo {
                node_id: 9999,
                addr: "127.0.0.1:30000".to_string(),
                height: 0,
                pop_score: 10,
                qber: 0.01,
                last_seen_secs: 9999,
                healthy: true,
            })
            .is_err(),
            "65th healthy peer must be rejected when table is at MAX_PEERS"
        );

        // Forged block at future height 50 must fail tag verification instead of returning NeedSync.
        let mut forged_future = P2pBlock::seal(
            50,
            7,
            &[0u8; 16],
            now_secs(),
            vec![P2pTx::new(1, 2, 10, 1, 1, [0u8; 16])],
            &test_key,
        );
        forged_future.block_tag_hex = "0000000000000000000000000000dead".to_string();
        assert!(
            st.apply_remote_block(forged_future).is_err(),
            "forged future block must be rejected before NeedSync"
        );

        // Pagination caps returned blocks at MAX_BLOCKS_PER_PAGE (100).
        for i in 1..=110u32 {
            st.commit_faucet(i, 10).expect("commit faucet block");
        }
        assert_eq!(st.blocks_from(1).len(), MAX_BLOCKS_PER_PAGE);
        assert_eq!(st.blocks_from_paginated(1, 500).len(), MAX_BLOCKS_PER_PAGE);
        assert_eq!(st.blocks_from_paginated(101, 50).len(), 10);

        // H-08: GossipQueue isolates CatchUpSync onto its dedicated `sync_pending` signal
        // (deduplicated) without occupying `jobs` (`BroadcastBlock` queue)!
        let q = GossipQueue::new();
        q.push(GossipJob::CatchUpSync);
        q.push(GossipJob::CatchUpSync);
        assert_eq!(q.jobs.lock().unwrap().len(), 0);
        assert!(*q.sync_pending.lock().unwrap());
    }

    fn send_raw_p2p_bytes(addr: SocketAddr, payload: &[u8]) -> (u16, String) {
        let mut stream = TcpStream::connect(addr).expect("connect P2pNode");
        stream
            .set_read_timeout(Some(Duration::from_secs(5)))
            .expect("set read timeout");
        stream.write_all(payload).expect("write raw payload");
        stream.flush().expect("flush");
        let mut resp = Vec::new();
        stream.read_to_end(&mut resp).expect("read response");
        let resp_str = String::from_utf8_lossy(&resp).into_owned();
        let status_line = resp_str.lines().next().unwrap_or("");
        let code = status_line
            .split_whitespace()
            .nth(1)
            .and_then(|s| s.parse::<u16>().ok())
            .unwrap_or(0);
        (code, resp_str)
    }

    #[test]
    fn test_adversarial_p2p_http_smuggling_rate_limit_json_and_subnet_eclipse() {
        // 1. Live TCP HTTP smuggling & malformed header attacks -> 400 Bad Request.
        let node = spawn_node(10, vec![]);
        let addr = node.local_addr();

        let mut many_headers = String::from("GET /health HTTP/1.1\r\nHost: localhost\r\n");
        for i in 0..65 {
            many_headers.push_str(&format!("X-H-{i}: v\r\n"));
        }
        many_headers.push_str("\r\n");

        let hostile: Vec<Vec<u8>> = vec![
            b"POST /faucet HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\nContent-Length: 2\r\n\r\n{}".to_vec(),
            b"POST /faucet HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\nContent-Length: 2\r\n\r\n{}".to_vec(),
            b"GET /health\x00evil HTTP/1.1\r\nHost: localhost\r\n\r\n".to_vec(),
            b"GET /health HTTP/1.1\r\nHost: localhost\r\nX-Bad: \x07\r\n\r\n".to_vec(),
            many_headers.into_bytes(),
            b"GET /health HTTP/1.1 EXTRA\r\nHost: localhost\r\n\r\n".to_vec(),
        ];
        for (i, payload) in hostile.iter().enumerate() {
            let (code, resp) = send_raw_p2p_bytes(addr, payload);
            assert_eq!(code, 400, "hostile P2P request #{i} expected 400, got {code}: {resp}");
        }

        // 2. Per-IP rate limiter returns HTTP 429 when burst exceeded.
        let rl_node = spawn_node(11, vec![]);
        rl_node.set_rate_limit(2);
        let rl_addr = rl_node.advertise_addr();
        assert_eq!(http_get(&rl_addr, "/health").unwrap().0, 200);
        assert_eq!(http_get(&rl_addr, "/health").unwrap().0, 200);
        assert_eq!(http_get(&rl_addr, "/health").unwrap().0, 429);
        rl_node.stop();
        node.stop();

        // 3. JSON parser adversarial checks: key-substring spoofing, escaped quotes, nesting, u64 overflow.
        let v1 = parse_json(r#"{"not_account_id": 1}"#).unwrap();
        assert_eq!(v1.get_u64("account_id"), None);
        let v2 = parse_json(r#"{"not_account_id": 1, "account_id": 2, "a": "foo\\", "b": "x\\\"y"}"#).unwrap();
        assert_eq!(v2.get_u64("account_id"), Some(2));
        assert_eq!(v2.get_str("a"), Some(r"foo\"));
        assert_eq!(v2.get_str("b"), Some("x\\\"y"));
        let v_ov = parse_json(r#"{"account_id": 99999999999999999999999}"#).unwrap();
        assert_eq!(v_ov.get_u64("account_id"), None);
        let deep = format!("{}{}", "[".repeat(MAX_JSON_DEPTH + 5), "]".repeat(MAX_JSON_DEPTH + 5));
        assert!(parse_json(&deep).is_err());
        assert!(parse_json("{\"a\": \"bad\x00str\"}").is_err());

        // 4. P2P /24 subnet eclipse-attack defense on P2pNodeState::upsert_peer.
        let mut st = P2pNodeState::new(
            P2pNodeConfig {
                node_id: 0,
                bind_addr: "127.0.0.1:0".to_string(),
                advertise_addr: "127.0.0.1:18081".to_string(),
                seeds: vec![],
                gossip_interval_ms: 1000,
                cluster_seal_key: None,
            },
            "127.0.0.1:18081".parse().unwrap(),
        )
        .expect("init state");

        for i in 1..=(MAX_PEERS_PER_SUBNET as u64) {
            st.upsert_peer(PeerInfo {
                node_id: i,
                addr: format!("203.0.113.{i}:8080"),
                height: 0,
                pop_score: 10,
                qber: 0.01,
                last_seen_secs: i,
                healthy: true,
            })
            .expect("peer within /24 subnet cap");
        }
        // 5th peer in same /24 MUST be rejected.
        let eclipse_err = st
            .upsert_peer(PeerInfo {
                node_id: 5,
                addr: "203.0.113.5:8080".to_string(),
                height: 0,
                pop_score: 10,
                qber: 0.01,
                last_seen_secs: 5,
                healthy: true,
            })
            .expect_err("5th peer in same /24 must be rejected");
        assert!(eclipse_err.contains("eclipse"), "unexpected error: {eclipse_err}");

        // IPv4-mapped IPv6 in same /24 cannot bypass subnet cap.
        assert!(
            st.upsert_peer(PeerInfo {
                node_id: 6,
                addr: "[::ffff:203.0.113.6]:8080".to_string(),
                height: 0,
                pop_score: 10,
                qber: 0.01,
                last_seen_secs: 6,
                healthy: true,
            })
            .is_err()
        );

        // Peer in a different /24 subnet succeeds.
        assert!(
            st.upsert_peer(PeerInfo {
                node_id: 7,
                addr: "203.0.114.1:8080".to_string(),
                height: 0,
                pop_score: 10,
                qber: 0.01,
                last_seen_secs: 7,
                healthy: true,
            })
            .is_ok()
        );

        // Marking one peer in 203.0.113.0/24 unhealthy allows eviction and replacement.
        st.set_peer_health("203.0.113.1:8080", false);
        assert!(
            st.upsert_peer(PeerInfo {
                node_id: 8,
                addr: "203.0.113.8:8080".to_string(),
                height: 0,
                pop_score: 10,
                qber: 0.01,
                last_seen_secs: 8,
                healthy: true,
            })
            .is_ok()
        );
    }

    #[test]
    fn test_p2p_rejects_unauthenticated_and_forged_tx_theft() {
        let cluster_key = BlockSealKey::generate();
        let node = spawn_node_with_key(0, vec![], Some(cluster_key.clone()));
        let addr = node.advertise_addr();

        // Victim registers one-time auth key for page_id=7 via POST /p2p/register BEFORE funding
        // (H-33 blocks unauthenticated /p2p/register on already-funded accounts).
        let victim_key = fresh_auth_key(7);
        let reg_payload = format!(
            "{{\"account_id\":1,\"keys\":[{{\"page_id\":7,\"r\":\"{:032x}\",\"s\":\"{:032x}\"}}]}}",
            victim_key.1, victim_key.2
        );
        let (st_reg, _) = http_post_json(&addr, "/p2p/register", &reg_payload).expect("register");
        assert_eq!(st_reg, 200);

        // Fund victim Account #1 with 1,000 VRNM.
        let (st, body) = http_post_json(&addr, "/faucet", r#"{"account_id":1,"amount":1000}"#)
            .expect("faucet");
        assert_eq!(st, 200, "faucet failed: {body}");

        // 1. Missing auth_tag in JSON -> 401 Unauthorized.
        let (st_missing, _) = http_post_json(
            &addr,
            "/p2p/tx",
            r#"{"sender":1,"recipient":99,"amount":500,"page_id":7,"nonce":1}"#,
        )
        .expect("missing auth_tag");
        assert_eq!(st_missing, 401, "missing auth_tag must return 401");

        // 2. Truncated 32-byte binary tx without 16-byte auth_tag -> 401 Unauthorized.
        let legacy_32b = [0u8; 32];
        let (st_bin_short, _) =
            http_post_binary(&addr, "/p2p/tx", &legacy_32b).expect("short binary tx");
        assert_eq!(st_bin_short, 401, "32-byte unauthenticated binary tx must return 401");

        // 3. Unregistered page_id -> 401 Unauthorized.
        let unreg_tx = P2pTx::new(1, 99, 500, 999, 1, [0xaa; 16]);
        let (st_unreg, _) =
            http_post_json(&addr, "/p2p/tx", &unreg_tx.to_json()).expect("unregistered key");
        assert_eq!(st_unreg, 401, "unregistered page_id must return 401");

        // 4. Forged/guessed auth_tag on victim's registered page_id=7 -> 401 Unauthorized,
        //    and MUST NOT burn victim's valid key (no DoS-burning by guessing!).
        let forged_tx = P2pTx::new(1, 99, 500, 7, 1, [0xde; 16]);
        let (st_forged, _) =
            http_post_json(&addr, "/p2p/tx", &forged_tx.to_json()).expect("forged tag");
        assert_eq!(st_forged, 401, "forged auth_tag must return 401");

        // 5. Attacker tampers with recipient (changes recipient 2 -> 99) on a real victim tag -> 401!
        let mut tampered_tx =
            P2pTx::new_authenticated(1, 2, 100, 7, 1, victim_key.1, victim_key.2);
        tampered_tx.recipient = 99;
        let (st_tamper, _) =
            http_post_json(&addr, "/p2p/tx", &tampered_tx.to_json()).expect("tampered tx");
        assert_eq!(st_tamper, 401, "tampered recipient must return 401");

        // 6. Forged unauthenticated tx injected directly inside a sealed P2pBlock -> 401!
        let tip = node.state().lock().unwrap().tip_tag;
        let evil_blk = P2pBlock::seal(2, 0, &tip, now_secs(), vec![forged_tx], &cluster_key);
        let (st_blk, _) =
            http_post_json(&addr, "/p2p/block", &evil_blk.to_json()).expect("evil block");
        assert_eq!(st_blk, 401, "block with forged tx auth_tag must return 401");

        // 7. Victim's balance is STILL 1,000 VRNM (attacker stole 0!), and victim's legitimate tx succeeds!
        assert_eq!(node.state().lock().unwrap().balance_of(1), 1000);
        assert_eq!(node.state().lock().unwrap().balance_of(99), 0);

        let legit_tx = P2pTx::new_authenticated(1, 2, 250, 7, 1, victim_key.1, victim_key.2);
        let (st_ok, body_ok) =
            http_post_json(&addr, "/p2p/tx", &legit_tx.to_json()).expect("legit tx");
        assert_eq!(st_ok, 200, "legit victim tx must succeed: {body_ok}");
        assert_eq!(node.state().lock().unwrap().balance_of(1), 750);
        assert_eq!(node.state().lock().unwrap().balance_of(2), 250);

        // 8. Replay of victim's exact legitimate tx -> 401 Unauthorized!
        let (st_rep, _) =
            http_post_json(&addr, "/p2p/tx", &legit_tx.to_json()).expect("replay legit tx");
        assert_eq!(st_rep, 401, "replayed auth_tag must return 401");
        assert_eq!(node.state().lock().unwrap().balance_of(1), 750);

        node.stop();
    }

    #[test]
    fn test_p2p_rejects_block_sealed_with_wrong_or_guessed_key() {
        // 1. BlockSealKey redacts secrets in Debug and roundtrips via 0600 keyfile.
        let key_a = BlockSealKey::generate();
        let dbg_str = format!("{key_a:?}");
        assert!(dbg_str.contains("REDACTED"), "BlockSealKey Debug must redact secrets: {dbg_str}");
        assert!(!dbg_str.contains(&format!("{:x}", key_a.r())));

        let keyfile = std::env::temp_dir().join(format!(
            "vernam_p2p_seal_key_test_{}_{}.key",
            std::process::id(),
            random_field_elem() as u64
        ));
        let _ = fs::remove_file(&keyfile);
        let loaded1 = BlockSealKey::from_env_or_file(&keyfile).expect("generate + persist keyfile");
        #[cfg(unix)]
        {
            let mode = fs::metadata(&keyfile).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o600, "persisted P2P seal keyfile must be 0600");
        }
        let loaded2 = BlockSealKey::from_env_or_file(&keyfile).expect("reload persisted keyfile");
        assert_eq!(loaded1, loaded2, "reloaded keyfile must match generated key");
        let _ = fs::remove_file(&keyfile);

        // 2. Two nodes booted WITHOUT a shared cluster key get independent OS-random keys:
        //    blocks sealed by node_a MUST be rejected by node_b (no hardcoded fallback key!).
        let node_a = spawn_node(0, vec![]);
        let node_b = spawn_node(1, vec![]);
        let addr_b = node_b.advertise_addr();

        assert_ne!(
            node_a.state().lock().unwrap().seal_key().clone(),
            node_b.state().lock().unwrap().seal_key().clone(),
            "independent nodes without shared cluster_seal_key must not share any hardcoded key"
        );

        let block_a = node_a
            .state()
            .lock()
            .unwrap()
            .commit_faucet(5, 100)
            .expect("commit faucet on node_a");

        // Submit node_a's block to node_b without pairwise key -> MUST fail closed with 401!
        let (st_wrong, body_wrong) =
            http_post_json(&addr_b, "/p2p/block", &block_a.to_json()).expect("post wrong-key block");
        assert_eq!(st_wrong, 401, "wrong-key block must fail closed with 401: {body_wrong}");
        assert_eq!(node_b.state().lock().unwrap().height, 0);

        // Also test guessed/old hardcoded constant key -> MUST fail closed with 401!
        let guessed_key = BlockSealKey::from_raw(
            0x5645_524e_414d_5032_505f_424c_4b5f_5201 & PRIME_P,
            0x3141_5926_5358_9793_2384_6264_3383_2795 & PRIME_P,
        )
        .expect("valid field elements");
        let guessed_tx = P2pTx::new_authenticated(
            TREASURY_ACCOUNT_ID,
            5,
            100,
            1,
            1,
            guessed_key.r(),
            guessed_key.s(),
        );
        let guessed_blk = P2pBlock::seal(1, 0, &[0u8; 16], now_secs(), vec![guessed_tx], &guessed_key);
        let (st_guess, _) =
            http_post_json(&addr_b, "/p2p/block", &guessed_blk.to_json()).expect("post guessed block");
        assert_eq!(st_guess, 401, "old hardcoded key guess must be rejected with 401");
        assert_eq!(node_b.state().lock().unwrap().height, 0);

        // 3. Pairwise per-peer CW-MAC key allows authenticated inter-peer block delivery
        //    WITHOUT sharing one global cluster secret!
        let pairwise_ab = BlockSealKey::generate();
        let addr_a = node_a.advertise_addr();
        node_b
            .state()
            .lock()
            .unwrap()
            .register_pairwise_peer_key(&addr_a, pairwise_ab.clone())
            .expect("register pairwise key on node_b");

        // Wrong pairwise MAC header -> 401 Unauthorized.
        let (st_bad_pw, _) = http_request_with_headers(
            &addr_b,
            "POST",
            "/p2p/block",
            Some(block_a.to_json().as_bytes()),
            Some("application/json"),
            &[
                ("X-VRNM-Peer-Addr", addr_a.as_str()),
                ("X-VRNM-Peer-Mac", "00000000000000000000000000000000"),
            ],
            DEFAULT_PEER_TIMEOUT,
        )
        .expect("bad pairwise mac");
        assert_eq!(st_bad_pw, 401, "forged pairwise MAC must return 401");

        // C-25: Legacy MAC omitting block_tag_hex MUST be rejected (401)!
        let legacy_pw_mac = hex_encode(&compute_block_tag(
            block_a.height,
            block_a.proposer_id,
            &[0u8; 16],
            block_a.timestamp_secs,
            &block_a.txs,
            &pairwise_ab,
        ));
        let (st_legacy_pw, _) = http_request_with_headers(
            &addr_b,
            "POST",
            "/p2p/block",
            Some(block_a.to_json().as_bytes()),
            Some("application/json"),
            &[
                ("X-VRNM-Peer-Addr", addr_a.as_str()),
                ("X-VRNM-Peer-Mac", legacy_pw_mac.as_str()),
            ],
            DEFAULT_PEER_TIMEOUT,
        )
        .expect("legacy pairwise mac");
        assert_eq!(st_legacy_pw, 401, "C-25: pairwise MAC without block_tag binding must fail with 401");

        // Valid C-25 pairwise CW-MAC header (binding block_a.block_tag_hex) -> 200 OK!
        let claimed_tag_a =
            crate::testnet_server::parse_hex_16(&block_a.block_tag_hex).expect("block_a tag hex");
        let valid_pw_mac = hex_encode(&compute_pairwise_block_mac(
            block_a.height,
            block_a.proposer_id,
            &[0u8; 16],
            &claimed_tag_a,
            block_a.timestamp_secs,
            &block_a.txs,
            &block_a.signed_txs,
            &pairwise_ab,
        ));
        let (st_ok_pw, body_ok_pw) = http_request_with_headers(
            &addr_b,
            "POST",
            "/p2p/block",
            Some(block_a.to_json().as_bytes()),
            Some("application/json"),
            &[
                ("X-VRNM-Peer-Addr", addr_a.as_str()),
                ("X-VRNM-Peer-Mac", valid_pw_mac.as_str()),
            ],
            DEFAULT_PEER_TIMEOUT,
        )
        .expect("valid pairwise mac");
        assert_eq!(st_ok_pw, 200, "valid pairwise MAC must succeed: {body_ok_pw}");
        assert_eq!(node_b.state().lock().unwrap().height, 1);
        assert_eq!(node_b.state().lock().unwrap().balance_of(5), 100);

        // 4. Faucet strictly enforces per-request and cumulative MAX_SUPPLY hard caps.
        let (st_cap, body_cap) = http_post_json(
            &addr_b,
            "/faucet",
            &format!("{{\"account_id\":7,\"amount\":{}}}", MAX_P2P_FAUCET_PER_REQUEST + 1),
        )
        .expect("over-cap faucet");
        assert_eq!(st_cap, 400, "faucet exceeding per-request cap must fail: {body_cap}");
        assert!(node_b.state().lock().unwrap().total_faucet_minted <= MAX_SUPPLY);

        node_b.stop();
        node_a.stop();
    }

    #[test]
    fn test_per_height_and_treasury_cw_keys_never_reuse_r_s() {
        let master = BlockSealKey::generate();
        let prev = [0x11u8; 16];
        let k1 = master.derive_height_key(1, 0, &prev);
        let k2 = master.derive_height_key(2, 0, &prev);
        let k3 = master.derive_height_key(1, 1, &prev);
        assert_ne!(k1.r(), k2.r(), "consecutive heights must never reuse CW r");
        assert_ne!(k1.s(), k2.s(), "consecutive heights must never reuse CW s");
        assert_ne!(k1.r(), k3.r(), "distinct proposers must derive distinct CW r");
        assert_ne!(k1.r(), master.r(), "derived key must differ from master r");

        let (tr1, ts1) = master.derive_treasury_tx_key(1, 1);
        let (tr2, ts2) = master.derive_treasury_tx_key(2, 2);
        assert_ne!(tr1, tr2, "consecutive treasury txs must never reuse CW r");
        assert_ne!(ts1, ts2, "consecutive treasury txs must never reuse CW s");
        assert!(tr1 > 0 && tr1 < PRIME_P && ts1 < PRIME_P);
        assert!(tr2 > 0 && tr2 < PRIME_P && ts2 < PRIME_P);
    }

    #[test]
    fn test_hardened_p2p_node_blocks_dev_faucet_and_enforces_ban_scoring_and_fraud_gossip() {
        let evil_key = crate::safety_finality::HashOtsValidatorKey::from_seed(666, [0x66u8; 32]);
        let mut op_keys: Vec<HashOtsPublicKey> = (0..4u64)
            .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0x90 + vid as u8; 32], 4).public_key())
            .collect();
        op_keys.push(evil_key.public_key());
        let node = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 77,
                bind_addr: "127.0.0.1:0".to_string(),
                advertise_addr: "127.0.0.1:0".to_string(),
                seeds: Vec::new(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(BlockSealKey::generate()),
            },
            op_keys,
        )
        .expect("bind hardened node");
        node.start_server().expect("start server");
        let addr = node.advertise_addr();

        // 1. Hardened mainnet node MUST reject devnet /faucet with 403 Forbidden.
        let (st_faucet, _) =
            http_post_json(&addr, "/faucet", r#"{"account_id":1,"amount":1000}"#).expect("faucet");
        assert_eq!(st_faucet, 403, "hardened node must block /faucet with 403");

        // 2. C-29 & M-25: Unverified /p2p/fraud MUST be rejected without banning any peer, while a
        //    cryptographically signed EquivocationProof ingests and bans ONLY a peer whose
        //    validator_id was cryptographically authenticated via handshake!
        let evil_peer = "198.51.100.42:8080";
        {
            let st_arc = node.state();
            let mut st = st_arc.lock().unwrap();
            st.upsert_peer(PeerInfo {
                node_id: 666,
                addr: evil_peer.to_string(),
                height: 5,
                pop_score: 0,
                qber: 0.01,
                last_seen_secs: now_secs(),
                healthy: true,
            })
            .expect("insert evil peer");
            st.record_verified_peer_handshake(evil_peer, Some(666));
        }
        // Unverified bare JSON is rejected with 400 and does NOT ban the peer!
        let (st_unverified, _) = http_post_json(
            &addr,
            "/p2p/fraud",
            &format!(
                "{{\"kind\":\"equivocation\",\"height\":5,\"peer_addr\":\"{evil_peer}\"}}"
            ),
        )
        .expect("post unverified fraud");
        assert_eq!(st_unverified, 400, "unverified /p2p/fraud must be rejected");
        assert!(!node.state().lock().unwrap().ban_manager.is_banned(evil_peer, now_secs()));

        // Real cryptographically verified EquivocationProof succeeds and bans the offender!
        let h_a = BlockHeader {
            shard_id: 0,
            height: 5,
            view: 0,
            epoch: 0,
            proposer_id: 666,
            timestamp_secs: now_secs(),
            prev_header_hash: [0x01; 32],
            state_root: [0xAA; 32],
            tx_root: [0x10; 32],
            nullifier_root: [0x20; 32],
            validator_set_root: [0x30; 32],
            total_minted: 1_000,
            total_burned: 0,
            circulating_supply: 1_000,
        };
        let mut h_b = h_a.clone();
        h_b.state_root = [0xBB; 32];
        let eq_proof = EquivocationProof {
            validator_id: 666,
            height: 5,
            view_a: 0,
            view_b: 0,
            phase: crate::safety_finality::VotePhase::Commit,
            phase_b: None,
            sig_a: evil_key.sign_message(&h_a.vote_sign_bytes(crate::safety_finality::VotePhase::Commit)),
            header_a: h_a,
            sig_b: evil_key.sign_message(&h_b.vote_sign_bytes(crate::safety_finality::VotePhase::Commit)),
            header_b: h_b,
        };
        let proof_hex: String = eq_proof
            .to_compact_bytes()
            .unwrap()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let (st_fraud, body_fraud) = http_post_json(
            &addr,
            "/p2p/fraud",
            &format!(
                "{{\"kind\":\"equivocation\",\"height\":5,\"peer_addr\":\"{evil_peer}\",\"proof_hex\":\"{proof_hex}\"}}"
            ),
        )
        .expect("post fraud");
        assert_eq!(st_fraud, 200, "fraud ingest failed: {body_fraud}");
        assert!(body_fraud.contains("\"fraud_proof_count\":1"));

        // Hardened node ALSO blocks unauthenticated POST /p2p/register with 403!
        let (st_reg, _) = http_post_json(&addr, "/p2p/register", r#"{"account_id":1,"count":4}"#)
            .expect("register on hardened");
        assert_eq!(st_reg, 403, "hardened node must block /p2p/register with 403");

        // Offending peer must now be evicted and rejected on re-announce!
        let re_add = node.state().lock().unwrap().upsert_peer(PeerInfo {
            node_id: 666,
            addr: evil_peer.to_string(),
            height: 6,
            pop_score: 0,
            qber: 0.01,
            last_seen_secs: now_secs(),
            healthy: true,
        });
        assert!(re_add.is_err(), "banned equivocating peer must be rejected");

        // 3. New decentralized read & USS endpoints respond cleanly.
        let (st_hdr, body_hdr) = http_get(&addr, "/p2p/headers").expect("headers");
        assert_eq!(st_hdr, 200);
        assert!(body_hdr.starts_with('['));

        let (st_cp, body_cp) = http_get(&addr, "/p2p/checkpoint").expect("checkpoint");
        assert_eq!(st_cp, 200);
        assert!(body_cp.contains("\"max_reorg_depth\":"));
        assert!(body_cp.contains("\"fraud_proof_count\":1"));

        let (st_acc, body_acc) = http_get(&addr, "/account/1").expect("account");
        assert_eq!(st_acc, 200);
        assert!(body_acc.contains("\"account_id\":1"));

        // H-26: Legacy Path B POST /uss/share is strictly disabled in hardened mode (403)!
        let (st_uss, body_uss) = http_post_json(
            &addr,
            "/uss/share",
            r#"{"tx_id":"tx-it-001","share_hex":"deadbeef"}"#,
        )
        .expect("uss share");
        assert_eq!(st_uss, 403, "H-26: hardened node must reject legacy Path B /uss/share: {body_uss}");

        node.stop();
    }

    #[test]
    fn test_p2p_hardening_max_txs_cap_mempool_limits_and_poison_recovery() {
        // 1. Bounded MempoolLimits enforcement
        let limits = MempoolLimits {
            max_total_txs: 100,
            max_per_sender: 4,
        };
        assert!(limits.admit_check(99, 3).is_ok());
        assert!(limits.admit_check(100, 0).is_err());
        assert!(limits.admit_check(10, 4).is_err());

        // 2. MAX_TXS_PER_BLOCK cap rejected before allocating oversized Vec
        let mut fake_txs = String::from("[");
        for i in 0..=MAX_TXS_PER_BLOCK {
            if i > 0 {
                fake_txs.push(',');
            }
            fake_txs.push_str("{}");
        }
        fake_txs.push(']');
        let block_json = format!(
            "{{\"height\":1,\"proposer_id\":1,\"prev_tag\":\"00000000000000000000000000000000\",\"block_tag\":\"00000000000000000000000000000000\",\"timestamp_secs\":1,\"txs\":{fake_txs}}}"
        );
        let parsed = parse_json(&block_json).expect("valid json");
        let err = P2pBlock::from_json_value(&parsed)
            .expect_err("block exceeding MAX_TXS_PER_BLOCK must be rejected");
        assert!(err.contains("exceeds MAX_TXS_PER_BLOCK"), "unexpected err: {err}");

        // 3. Poison-resilient mutex lock recovery
        let m = Arc::new(Mutex::new(42u64));
        let m2 = Arc::clone(&m);
        let _ = thread::spawn(move || {
            let mut g = m2.lock().unwrap();
            *g = 77;
            panic!("simulated worker panic");
        })
        .join();
        assert!(m.is_poisoned());
        assert_eq!(*lock_or_recover(m.as_ref()), 77);
    }

    #[test]
    fn test_c13_h19_h22_p2p_utf8_hex_signed_tx_persistence_and_ssrf() {
        // C-13: Multi-byte UTF-8 hex payloads MUST return 400 (NEVER panic or poison mutex!).
        let node = P2pNode::bind(P2pNodeConfig {
            node_id: 90,
            bind_addr: "127.0.0.1:0".into(),
            advertise_addr: "127.0.0.1:0".into(),
            seeds: Vec::new(),
            gossip_interval_ms: 5_000,
            cluster_seal_key: Some(BlockSealKey::generate()),
        })
        .expect("bind");
        node.start_server().expect("start");
        let addr = node.local_addr().to_string();

        // Multi-byte UTF-8 payloads (even byte length, mid-char slice would panic if using &s[i..i+2]!).
        let (st1, _) = http_post_json(&addr, "/tx/signed", "{\"signed_tx_hex\":\"éé\"}").unwrap();
        assert_eq!(st1, 400);
        let (st2, _) = http_post_json(&addr, "/p2p/fraud", "{\"proof_hex\":\"🚀🔥\"}").unwrap();
        assert_eq!(st2, 400);
        let (st3, _) = http_post_json(
            &addr,
            "/uss/share",
            "{\"tx_id\":\"t1\",\"share_hex\":\"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA\"}",
        )
        .unwrap();
        assert_eq!(st3, 400, "H-22: oversized share_hex must return 400");

        // H-22: Hardened SSRF policy blocks RFC1918, CGNAT, ULA, and loopback!
        assert!(is_ssrf_blocked_ip_with_policy("10.0.0.1".parse().unwrap(), true));
        assert!(is_ssrf_blocked_ip_with_policy("172.16.5.1".parse().unwrap(), true));
        assert!(is_ssrf_blocked_ip_with_policy("192.168.1.1".parse().unwrap(), true));
        assert!(is_ssrf_blocked_ip_with_policy("100.64.1.1".parse().unwrap(), true));
        assert!(is_ssrf_blocked_ip_with_policy("127.0.0.1".parse().unwrap(), true));
        assert!(is_ssrf_blocked_ip_with_policy("fc00::1".parse().unwrap(), true));
        assert!(is_ssrf_blocked_ip_with_policy("::1".parse().unwrap(), true));
        assert!(!is_ssrf_blocked_ip_with_policy("198.51.100.10".parse().unwrap(), true));

        // H-22: Unsolicited /p2p/announce of an unreachable fake peer MUST NOT become healthy!
        let (st_ann, body_ann) = http_post_json(
            &addr,
            "/p2p/announce",
            "{\"node_id\":777,\"addr\":\"198.51.100.77:9999\",\"healthy\":true}",
        )
        .unwrap();
        assert_eq!(st_ann, 200);
        assert!(
            !body_ann.contains("198.51.100.77:9999"),
            "H-22: unverified announced peer must not immediately be advertised as healthy"
        );

        node.stop();
    }

    #[test]
    fn test_c01_h25_h26_self_transfer_signed_only_block_and_atomic_rollback() {
        use crate::ots_sig::{AuthTier, OtsMerkleTree, OtsSecretSeed, TxAuthProof, UnsignedTx};

        let seal_key = BlockSealKey::generate();
        let node = P2pNode::bind(P2pNodeConfig {
            node_id: 1,
            bind_addr: "127.0.0.1:0".into(),
            advertise_addr: "127.0.0.1:0".into(),
            seeds: Vec::new(),
            gossip_interval_ms: 5_000,
            cluster_seal_key: Some(seal_key.clone()),
        })
        .expect("bind");
        node.start_server().expect("start");
        let addr = node.local_addr().to_string();

        let seed_a = OtsSecretSeed::from_master_seed(&[0xA1u8; 32]);
        let tree_a = OtsMerkleTree::from_seed(&seed_a, seed_a.derive_pub_seed(), 4).unwrap();
        let pk_a = tree_a.public_key();
        let addr_a = tree_a.address();
        let addr_b = VernamAddress::from_bytes([0xB2u8; 32]);
        let state = node.state();
        {
            let mut g = lock_or_recover(state.as_ref());
            g.address_balances.insert(addr_a, 50_000);
        }

        let make_signed = |recipient: VernamAddress, amount: u64, leaf_idx: u32| -> SignedTx {
            let unsigned = UnsignedTx::express(
                Network::Testnet,
                addr_a,
                recipient,
                amount,
                DEFAULT_EXPRESS_FEE,
                leaf_idx as u64,
                1_000,
            );
            let msg = unsigned.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
            let sig = tree_a
                .sign_leaf_raw(&seed_a, leaf_idx, unsigned.domain, unsigned.chain_id, &msg)
                .unwrap();
            SignedTx {
                tx: unsigned,
                auth: TxAuthProof::OtsHash {
                    sender_pubkey: pk_a.clone(),
                    sig,
                },
            }
        };

        // 1. C-01: Self-transfer SignedTx MUST be rejected (no balance doubling!).
        let signed_self = make_signed(addr_a, 1_000, 0);
        let (st_self, body_self) = http_post_json(
            &addr,
            "/tx/signed",
            &format!("{{\"signed_tx_hex\":\"{}\"}}", hex_encode(&signed_self.to_bytes())),
        )
        .unwrap();
        assert_eq!(st_self, 400, "C-01: self-transfer must be rejected: {body_self}");
        assert_eq!(
            lock_or_recover(state.as_ref())
                .address_balances
                .get(&addr_a)
                .copied(),
            Some(50_000),
            "C-01: sender balance must not double"
        );

        // 2. H-26: Multi-SignedTx remote block where tx #2 fails MUST atomically roll back tx #1!
        let signed1 = make_signed(addr_b, 300, 1);
        let signed2 = make_signed(addr_b, 50_000, 2);
        let bad_multi_blk = P2pBlock::seal_with_signed_txs(
            1,
            2,
            &[0u8; 16],
            now_secs(),
            Vec::new(),
            vec![hex_encode(&signed1.to_bytes()), hex_encode(&signed2.to_bytes())],
            &seal_key,
        );
        {
            let mut g = lock_or_recover(state.as_ref());
            assert!(g.apply_remote_block(bad_multi_blk).is_err());
            assert_eq!(g.address_balances.get(&addr_a).copied(), Some(50_000));
            assert_eq!(g.address_balances.get(&addr_b).copied(), None);
            assert!(g.spent_nullifiers.is_empty());
            assert_eq!(g.spent_leaf_registry.min_unused_leaf(&addr_a), 0);
        }

        // 3. H-25: Valid SignedTx-only remote block (empty `block.txs`) MUST be accepted cleanly!
        let good_signed_only_blk = P2pBlock::seal_with_signed_txs(
            1,
            2,
            &[0u8; 16],
            now_secs(),
            Vec::new(),
            vec![hex_encode(&signed1.to_bytes())],
            &seal_key,
        );
        {
            let mut g = lock_or_recover(state.as_ref());
            let outcome = g
                .apply_remote_block(good_signed_only_blk)
                .expect("H-25: SignedTx-only remote block must succeed");
            assert_eq!(outcome, ApplyBlockOutcome::Accepted);
            assert_eq!(g.height, 1);
            assert_eq!(g.address_balances.get(&addr_a).copied(), Some(39_700));
            assert_eq!(g.address_balances.get(&addr_b).copied(), Some(300));
            assert_eq!(g.total_fees_burned, 2_000);
            assert_eq!(g.total_fees_rewarded, 8_000);
        }

        node.stop();
    }

    #[test]
    fn test_c25_h33_h36_l05_p2p_security_regressions() {
        let dir = std::env::temp_dir().join(format!(
            "vernam_p2p_r4_regs_{}_{}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        let _ = std::fs::remove_dir_all(&dir);

        // --- C-25: Flipping 1 bit in block.block_tag_hex invalidates X-VRNM-Peer-Mac (401),
        //           never forks tip_tag, and NEVER bans the honest peer! ---
        let seal_a = BlockSealKey::generate();
        let seal_b = BlockSealKey::generate();
        let pairwise = BlockSealKey::generate();
        let node_a = P2pNode::bind(P2pNodeConfig {
            node_id: 1,
            bind_addr: "127.0.0.1:0".to_string(),
            advertise_addr: "127.0.0.1:0".to_string(),
            seeds: vec![],
            gossip_interval_ms: 5_000,
            cluster_seal_key: Some(seal_a),
        })
        .unwrap();
        let node_b = P2pNode::bind(P2pNodeConfig {
            node_id: 2,
            bind_addr: "127.0.0.1:0".to_string(),
            advertise_addr: "127.0.0.1:0".to_string(),
            seeds: vec![],
            gossip_interval_ms: 5_000,
            cluster_seal_key: Some(seal_b),
        })
        .unwrap();
        node_a.start_server().unwrap();
        node_b.start_server().unwrap();
        let addr_a = node_a.local_addr().to_string();
        let addr_b = node_b.local_addr().to_string();
        node_b
            .state()
            .lock()
            .unwrap()
            .register_pairwise_peer_key(&addr_a, pairwise.clone())
            .unwrap();
        let (st_f, _) = http_post_json(&addr_a, "/faucet", r#"{"account_id":1,"amount":500}"#).unwrap();
        assert_eq!(st_f, 200);
        let blk1 = node_a.state().lock().unwrap().blocks[0].clone();
        let tag1 = crate::testnet_server::parse_hex_16(&blk1.block_tag_hex).unwrap();
        let pw_mac = hex_encode(&compute_pairwise_block_mac(
            blk1.height,
            blk1.proposer_id,
            &[0u8; 16],
            &tag1,
            blk1.timestamp_secs,
            &blk1.txs,
            &blk1.signed_txs,
            &pairwise,
        ));
        let mut tampered_blk = blk1.clone();
        let mut flipped_tag = tag1;
        flipped_tag[0] ^= 0x01;
        tampered_blk.block_tag_hex = hex_encode(&flipped_tag);
        let (st_c25, _) = http_request_with_headers(
            &addr_b,
            "POST",
            "/p2p/block",
            Some(tampered_blk.to_json().as_bytes()),
            Some("application/json"),
            &[
                ("X-VRNM-Peer-Addr", addr_a.as_str()),
                ("X-VRNM-Peer-Mac", pw_mac.as_str()),
            ],
            DEFAULT_PEER_TIMEOUT,
        )
        .unwrap();
        assert_eq!(st_c25, 401, "C-25: flipped block_tag_hex must fail pairwise MAC with 401");
        assert_eq!(node_b.state().lock().unwrap().height, 0);
        assert!(
            !node_b.state().lock().unwrap().ban_manager.is_banned(&addr_a, now_secs()),
            "C-25: honest peer must not be banned on MITM block_tag tamper"
        );

        // --- H-33: POST /p2p/register cannot hijack existing account; authenticated refill works!
        //           POST /p2p/announce cannot overwrite existing peer's node_id/height! ---
        let (st_reg1, body_reg1) =
            http_post_json(&addr_b, "/p2p/register", r#"{"account_id":10,"count":2}"#).unwrap();
        assert_eq!(st_reg1, 200, "initial /p2p/register failed: {body_reg1}");
        let (st_p2p_hijack, _) = http_post_json(
            &addr_b,
            "/p2p/register",
            r#"{"account_id":10,"count":2}"#,
        )
        .unwrap();
        assert_eq!(
            st_p2p_hijack, 401,
            "H-33: unauthenticated /p2p/register hijack must return 401"
        );
        // Authenticated refill using account 10's registered page_id=1 succeeds (200)!
        let (auth_r10, auth_s10) = {
            let st_b = node_b.state();
            let g = st_b.lock().unwrap();
            *g.sender_auth_keys.get(&(10, 1)).expect("registered page 1")
        };
        let batch_digest = crate::keccak::sha3_256(&2u64.to_le_bytes());
        let refill_tag = compute_p2p_register_auth_tag(10, 1, &batch_digest, auth_r10, auth_s10);
        let (st_refill, body_refill) = http_post_json(
            &addr_b,
            "/p2p/register",
            &format!(
                "{{\"account_id\":10,\"count\":2,\"auth_page_id\":1,\"auth_tag\":\"{}\"}}",
                hex_encode(&refill_tag)
            ),
        )
        .unwrap();
        assert_eq!(
            st_refill, 200,
            "H-33: authenticated /p2p/register refill must succeed: {body_refill}"
        );

        // Pre-insert an active peer and confirm unauthenticated /p2p/announce cannot overwrite it,
        // and that new unverified announces stay strictly out of `peers` (`H-08`, `H-33`).
        {
            let st_b = node_b.state();
            let mut g = st_b.lock().unwrap();
            g.upsert_peer(PeerInfo {
                node_id: 77,
                addr: "198.51.100.77:9001".to_string(),
                height: 5,
                pop_score: 0,
                qber: 0.0,
                last_seen_secs: now_secs(),
                healthy: false,
            })
            .unwrap();
        }
        let (st_ann2, _) = http_post_json(
            &addr_b,
            "/p2p/announce",
            r#"{"addr":"198.51.100.77:9001","node_id":999,"height":9999}"#,
        )
        .unwrap();
        assert_eq!(st_ann2, 200);
        {
            let st_b = node_b.state();
            let g = st_b.lock().unwrap();
            let p = g.peers.get("198.51.100.77:9001").unwrap();
            assert_eq!(p.node_id, 77, "H-33: unauthenticated announce must not overwrite node_id");
            assert_eq!(p.height, 5, "H-33: unauthenticated announce must not overwrite height");
        }

        // --- H-36: Browser CSRF defense (text/plain -> 415, cross-site -> 403) + /p2p/headers schema ---
        {
            let mut s = TcpStream::connect(node_a.local_addr()).unwrap();
            s.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
            let req = b"POST /faucet HTTP/1.1\r\nHost: localhost\r\nContent-Type: text/plain\r\nContent-Length: 28\r\n\r\n{\"account_id\":1,\"amount\":10}";
            s.write_all(req).unwrap();
            let mut resp = String::new();
            let _ = s.read_to_string(&mut resp);
            assert!(resp.starts_with("HTTP/1.1 415"), "H-36: text/plain POST must return 415: {resp}");
        }
        {
            let mut s = TcpStream::connect(node_a.local_addr()).unwrap();
            s.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
            let req = b"POST /faucet HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nSec-Fetch-Site: cross-site\r\nContent-Length: 28\r\n\r\n{\"account_id\":1,\"amount\":10}";
            s.write_all(req).unwrap();
            let mut resp = String::new();
            let _ = s.read_to_string(&mut resp);
            assert!(resp.starts_with("HTTP/1.1 403"), "H-36: cross-site POST must return 403: {resp}");
        }
        let (st_hdrs, body_hdrs) = http_get(&addr_a, "/p2p/headers").unwrap();
        assert_eq!(st_hdrs, 200);
        assert!(body_hdrs.starts_with('[') && body_hdrs.contains("\"height\":1"));

        node_b.stop();
        node_a.stop();

        // --- L-05: Restart restores faucet_seq; bind_hardened zeroes treasury & rejects treasury txs ---
        let persist_key = BlockSealKey::generate();
        {
            let n1 = P2pNode::bind(P2pNodeConfig {
                node_id: 11,
                bind_addr: "127.0.0.1:0".to_string(),
                advertise_addr: "127.0.0.1:0".to_string(),
                seeds: vec![],
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(persist_key.clone()),
            })
            .unwrap();
            n1.enable_persistence(dir.clone()).unwrap();
            n1.start_server().unwrap();
            let a1 = n1.local_addr().to_string();
            let (st1, _) = http_post_json(&a1, "/faucet", r#"{"account_id":1,"amount":100}"#).unwrap();
            assert_eq!(st1, 200);
            n1.stop();
        }
        {
            let n2 = P2pNode::bind(P2pNodeConfig {
                node_id: 11,
                bind_addr: "127.0.0.1:0".to_string(),
                advertise_addr: "127.0.0.1:0".to_string(),
                seeds: vec![],
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(persist_key),
            })
            .unwrap();
            n2.enable_persistence(dir.clone()).unwrap();
            n2.start_server().unwrap();
            let a2 = n2.local_addr().to_string();
            assert!(
                n2.state().lock().unwrap().faucet_seq >= 2,
                "L-05: faucet_seq must restore past spent seq on restart"
            );
            let (st2, body2) = http_post_json(&a2, "/faucet", r#"{"account_id":1,"amount":100}"#).unwrap();
            assert_eq!(st2, 200, "L-05: post-restart faucet must succeed without pad collision: {body2}");
            assert_eq!(n2.state().lock().unwrap().balance_of(1), 200);
            n2.stop();
        }
        let hard_key = BlockSealKey::generate();
        let hard_vkeys: Vec<HashOtsPublicKey> = (0..4u64)
            .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0x80 + vid as u8; 32], 4).public_key())
            .collect();
        let hard_node = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 12,
                bind_addr: "127.0.0.1:0".to_string(),
                advertise_addr: "127.0.0.1:0".to_string(),
                seeds: vec![],
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(hard_key.clone()),
            },
            hard_vkeys,
        )
        .unwrap();
        assert_eq!(
            hard_node.state().lock().unwrap().balance_of(TREASURY_ACCOUNT_ID),
            0,
            "L-05: bind_hardened must initialize treasury balance to 0"
        );
        let forged_treasury_tx = P2pTx {
            sender: TREASURY_ACCOUNT_ID,
            recipient: 1,
            amount: 500,
            nonce: 0,
            page_id: 0,
            auth_tag: [0u8; 16],
        };
        let forged_blk = P2pBlock::seal(
            1,
            12,
            &[0u8; 16],
            now_secs(),
            vec![forged_treasury_tx],
            &hard_key,
        );
        assert!(
            hard_node.state().lock().unwrap().apply_remote_block(forged_blk).is_err(),
            "L-05: hardened node must reject TREASURY_ACCOUNT_ID txs"
        );
        hard_node.stop();

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r5_c13_h26_m19_p2p_security_regressions() {
        use crate::ots_sig::{AuthTier, OtsMerkleTree, OtsSecretSeed, SignedTx, TxAuthProof, UnsignedTx};
        use crate::uss_it::{UssParams, UssSigningSlot};

        let dir = std::env::temp_dir().join(format!(
            "vernam_p2p_r5_regs_{}_{}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let seal_key = BlockSealKey::generate();

        // --- 1. C-13: Hardened startup rejects empty validator keys; valid keys succeed ---
        let err_empty = P2pNode::bind_hardened_with_validator_keys(
            P2pNodeConfig {
                node_id: 1,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: Vec::new(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key.clone()),
            },
            Vec::new(),
        );
        assert!(err_empty.is_err(), "C-13: hardened P2pNode must reject empty validator keys");

        // H-31: Publicly derivable devnet genesis keys MUST also be rejected in hardened mode!
        let dev_keys = devnet_genesis_validator_pubkeys(4);
        assert!(
            P2pNode::bind_hardened(
                P2pNodeConfig {
                    node_id: 1,
                    bind_addr: "127.0.0.1:0".into(),
                    advertise_addr: "127.0.0.1:0".into(),
                    seeds: Vec::new(),
                    gossip_interval_ms: 5_000,
                    cluster_seal_key: Some(seal_key.clone()),
                },
                dev_keys,
            )
            .is_err(),
            "H-31: hardened P2pNode must reject publicly derivable devnet genesis keys"
        );
        let op_keys: Vec<HashOtsPublicKey> = (0..4u64)
            .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0xA0 + vid as u8; 32], 4).public_key())
            .collect();
        let node = P2pNode::bind_hardened_with_validator_keys(
            P2pNodeConfig {
                node_id: 1,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: Vec::new(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key.clone()),
            },
            op_keys,
        )
        .expect("bind hardened with explicit keys");
        assert!(
            !node.state().lock().unwrap().validator_auth_registry.ots_keys.is_empty(),
            "C-13: validator_auth_registry must be populated"
        );
        node.enable_persistence(dir.clone()).expect("enable persistence");
        node.start_server().expect("start");
        let addr = node.local_addr().to_string();

        // --- 2. H-26: Reject amount == 0, fee == 0, legacy Path B in hardened mode, and frozen /uss/share ---
        let seed_a = OtsSecretSeed::from_master_seed(&[0xC1u8; 32]);
        let tree_a = OtsMerkleTree::from_seed(&seed_a, seed_a.derive_pub_seed(), 4).unwrap();
        let pk_a = tree_a.public_key();
        let addr_a = tree_a.address();
        let addr_b = VernamAddress::from_bytes([0xD2u8; 32]);
        node.state().lock().unwrap().address_balances.insert(addr_a, 100_000);

        let sign_tx = |u: UnsignedTx, leaf: u32| -> String {
            let msg = u.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
            let sig = tree_a
                .sign_leaf_raw(&seed_a, leaf, u.domain, u.chain_id, &msg)
                .unwrap();
            let s = SignedTx {
                tx: u,
                auth: TxAuthProof::OtsHash {
                    sender_pubkey: pk_a.clone(),
                    sig,
                },
            };
            hex_encode(&s.to_bytes())
        };

        let zero_amt = sign_tx(
            UnsignedTx::express(Network::Testnet, addr_a, addr_b, 0, DEFAULT_EXPRESS_FEE, 0, 100),
            0,
        );
        let (st_za, _) = http_post_json(
            &addr,
            "/tx/signed",
            &format!("{{\"signed_tx_hex\":\"{zero_amt}\"}}"),
        )
        .unwrap();
        assert_eq!(st_za, 400, "H-26: amount==0 on P2pNode /tx/signed must return 400");

        let zero_fee = sign_tx(
            UnsignedTx::express(Network::Testnet, addr_a, addr_b, 500, 0, 1, 100),
            1,
        );
        let (st_zf, _) = http_post_json(
            &addr,
            "/tx/signed",
            &format!("{{\"signed_tx_hex\":\"{zero_fee}\"}}"),
        )
        .unwrap();
        assert_eq!(st_zf, 400, "H-26: fee==0 on P2pNode /tx/signed must return 400");

        // Legacy Path B POST /uss/share MUST return 403 in hardened mode!
        let (st_b, _) = http_post_json(
            &addr,
            "/uss/share",
            r#"{"tx_id":"legacy_1","share_hex":"aabbccdd"}"#,
        )
        .unwrap();
        assert_eq!(st_b, 403, "H-26: hardened P2pNode must reject legacy Path B /uss/share with 403");

        // Frozen node MUST return 503 on POST /uss/share Path A!
        let params = UssParams::full_dishonest_majority(4).unwrap();
        let slot = UssSigningSlot::generate(0, params).unwrap();
        // node_id = 1 -> verifier_x = 2 -> verifier_id = 1
        let v_share = slot.derive_verifier_share(1).unwrap();
        let share_raw = v_share.to_bytes();
        let enroll_msg = uss_share_enrollment_message(v_share.verifier_x, &share_raw);
        let enroll_sig = tree_a
            .sign_leaf_raw(&seed_a, 2, TxDomain::KeyRotate, Network::Testnet.chain_id(), &enroll_msg)
            .unwrap();
        let uss_body = format!(
            "{{\"account_hex\":\"{}\",\"share_hex\":\"{}\",\"owner_pubkey_hex\":\"{}\",\"owner_sig_hex\":\"{}\"}}",
            addr_a.to_hex(),
            hex_encode(&share_raw),
            hex_encode(&pk_a.to_bytes()),
            hex_encode(&enroll_sig.to_bytes()),
        );
        node.state()
            .lock()
            .unwrap()
            .finality_guard
            .restore_safety_freeze([0u64], Some("frozen".into()), true);
        let (st_fz, _) = http_post_json(&addr, "/uss/share", &uss_body).unwrap();
        assert_eq!(st_fz, 503, "H-26: frozen P2pNode /uss/share Path A must return 503");

        node.stop();

        // --- 3. M-19: Single-file VP2PMAC1 persistence (no .mac sidecar; fails closed on raw JSON or tamper) ---
        assert!(!dir.join("peers.json.mac").exists(), "M-19: no .mac sidecar file for peers.json");
        assert!(!dir.join("blocks.json.mac").exists(), "M-19: no .mac sidecar file for blocks.json");
        let saved_peers = fs::read(dir.join("peers.json")).unwrap();
        assert!(saved_peers.starts_with(b"VP2PMAC1"), "M-19: peers.json must use VP2PMAC1 envelope");

        // Overwriting peers.json with plain unauthenticated JSON MUST fail closed!
        fs::write(dir.join("peers.json"), b"[]").unwrap();
        let n_plain = P2pNode::bind(P2pNodeConfig {
            node_id: 1,
            bind_addr: "127.0.0.1:0".into(),
            advertise_addr: "127.0.0.1:0".into(),
            seeds: Vec::new(),
            gossip_interval_ms: 5_000,
            cluster_seal_key: Some(seal_key.clone()),
        })
        .unwrap();
        assert!(
            n_plain.enable_persistence(dir.clone()).is_err(),
            "M-19: plain unauthenticated peers.json must fail closed"
        );

        // Restore valid peers.json and flip 1 byte inside blocks.json -> MUST fail closed!
        fs::write(dir.join("peers.json"), &saved_peers).unwrap();
        let mut bad_blocks = fs::read(dir.join("blocks.json")).unwrap();
        let last = bad_blocks.len() - 1;
        bad_blocks[last] ^= 0x01;
        fs::write(dir.join("blocks.json"), &bad_blocks).unwrap();
        let n_tamper = P2pNode::bind(P2pNodeConfig {
            node_id: 1,
            bind_addr: "127.0.0.1:0".into(),
            advertise_addr: "127.0.0.1:0".into(),
            seeds: Vec::new(),
            gossip_interval_ms: 5_000,
            cluster_seal_key: Some(seal_key),
        })
        .unwrap();
        assert!(
            n_tamper.enable_persistence(dir.clone()).is_err(),
            "M-19: tampered VP2PMAC1 blocks.json must fail closed"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_h28_m22_p2p_persists_safety_freeze_bans_and_uss_caps_across_restart() {
        use crate::ots_sig::{OtsMerkleTree, OtsSecretSeed};
        use crate::safety_finality::{HashOtsValidatorKey, VotePhase};
        use crate::uss_it::{UssParams, UssSigningSlot};

        let dir = std::env::temp_dir().join(format!(
            "vernam_h28_m22_p2p_persist_{}_{}",
            std::process::id(),
            random_field_elem() as u64
        ));
        let _ = std::fs::remove_dir_all(&dir);

        let seal_key = BlockSealKey::generate();
        let k0 = HashOtsValidatorKey::from_seed_with_height(0, [0x40; 32], 4);
        let k1 = HashOtsValidatorKey::from_seed_with_height(1, [0x41; 32], 4);
        let k2 = HashOtsValidatorKey::from_seed_with_height(2, [0x42; 32], 4);
        let k3 = HashOtsValidatorKey::from_seed_with_height(3, [0x43; 32], 4);
        let pks = vec![
            k0.public_key(),
            k1.public_key(),
            k2.public_key(),
            k3.public_key(),
        ];

        // 1. Boot live P2pNode with persistence, enroll Pure-IT USS shares for 2 accounts (M-22),
        //    pin a checkpoint, ban an equivocating peer, and trigger Emergency Safety Freeze (H-28).
        let (acct_a, acct_b, bad_peer_addr): (VernamAddress, VernamAddress, String) = {
            let node = P2pNode::bind(P2pNodeConfig {
                node_id: 7,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: String::new(),
                seeds: Vec::new(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key.clone()),
            })
            .unwrap();
            node.state()
                .lock()
                .unwrap()
                .set_validator_pubkeys(pks.clone())
                .unwrap();
            node.enable_persistence(dir.clone()).unwrap();
            node.start().unwrap();
            let addr = node.local_addr().to_string();

            // Enroll Pure-IT USS shares for 2 distinct Bech32m accounts via POST /uss/share.
            let verifier_x = node.state().lock().unwrap().uss_verifier_store.verifier_x();
            let verifier_idx = (verifier_x - 1) as usize;
            let chain_id = node.state().lock().unwrap().chain_id;
            let seed_a = OtsSecretSeed::from_master_seed(&[0xA1; 32]);
            let tree_a = OtsMerkleTree::from_seed(&seed_a, seed_a.derive_pub_seed(), 4).unwrap();
            let seed_b = OtsSecretSeed::from_master_seed(&[0xB2; 32]);
            let tree_b = OtsMerkleTree::from_seed(&seed_b, seed_b.derive_pub_seed(), 4).unwrap();
            let acct_a = tree_a.address();
            let acct_b = tree_b.address();
            // H-10: Fund accounts on-chain before enrolling Pure-IT USS shares.
            {
                let g = node.state();
                let mut guard = g.lock().unwrap();
                guard.address_balances.insert(acct_a, 1_000);
                guard.address_balances.insert(acct_b, 1_000);
            }
            let params = UssParams::full_dishonest_majority((verifier_x as usize).max(4)).unwrap();
            for (seed, tree, slot_count) in [
                (&seed_a, &tree_a, 2u64),
                (&seed_b, &tree_b, 1u64),
            ] {
                let acct = tree.address();
                let pk = tree.public_key();
                for slot_id in 0..slot_count {
                    let slot = UssSigningSlot::generate(slot_id, params).unwrap();
                    let my_share = slot.derive_verifier_share(verifier_idx).unwrap();
                    assert_eq!(my_share.verifier_x, verifier_x);
                    let share_bytes = my_share.to_bytes();
                    let enroll_msg = uss_share_enrollment_message(verifier_x, &share_bytes);
                    let sig = tree
                        .sign_leaf_raw(
                            seed,
                            slot_id as u32,
                            crate::ots_sig::TxDomain::KeyRotate,
                            chain_id,
                            &enroll_msg,
                        )
                        .unwrap();
                    let body = format!(
                        "{{\"account_hex\":\"{}\",\"share_hex\":\"{}\",\"owner_pubkey_hex\":\"{}\",\"owner_sig_hex\":\"{}\"}}",
                        acct.to_hex(),
                        hex_encode(&share_bytes),
                        hex_encode(&pk.to_bytes()),
                        hex_encode(&sig.to_bytes()),
                    );
                    let (st, resp) = http_post_json(&addr, "/uss/share", &body).unwrap();
                    assert_eq!(st, 200, "USS share enroll failed: {resp}");
                }
            }
            {
                let g = node.state();
                let guard = g.lock().unwrap();
                assert_eq!(guard.uss_enrolled_accounts.len(), 2);
                assert_eq!(guard.uss_active_slots_count, 3);
            }

            // Register a peer whose node_id == 0 (the equivocator) and pin a checkpoint.
            let bad_peer = "198.51.100.88:9001".to_string();
            {
                let g = node.state();
                let mut guard = g.lock().unwrap();
                guard
                    .upsert_peer(PeerInfo {
                        node_id: 0,
                        addr: bad_peer.clone(),
                        height: 1,
                        pop_score: 100,
                        qber: 0.01,
                        last_seen_secs: now_secs(),
                        healthy: true,
                    })
                    .unwrap();
                guard.record_verified_peer_handshake(&bad_peer, Some(0));
                guard.finality_guard.restore_locked_checkpoint(SubjectiveCheckpoint {
                    height: 5,
                    header_hash: [0x55; 32],
                    state_root: [0x66; 32],
                    validator_set_root: [0x77; 32],
                });
                guard.persist_peers_json();
                guard.persist_address_state();
            }

            // Submit 2 valid equivocation proofs (V0 & V1, > f=1) via POST /p2p/fraud.
            let ha = BlockHeader {
                shard_id: 0,
                height: 1,
                view: 0,
                epoch: 1,
                proposer_id: 0,
                timestamp_secs: 1_700_000_000,
                prev_header_hash: [0u8; 32],
                state_root: [0x11; 32],
                tx_root: [0x22; 32],
                nullifier_root: [0x33; 32],
                validator_set_root: [0x44; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
            };
            let mut hb = ha.clone();
            hb.state_root = [0x99; 32];
            for (vid, sk, maybe_peer) in [
                (0u64, &k0, Some(bad_peer.as_str())),
                (1u64, &k1, None),
            ] {
                let ep = EquivocationProof {
                    validator_id: vid,
                    height: 1,
                    view_a: 0,
                    view_b: 0,
                    phase: VotePhase::Commit,
                    phase_b: Some(VotePhase::Commit),
                    sig_a: sk.sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                    sig_b: sk.sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                    header_a: ha.clone(),
                    header_b: hb.clone(),
                };
                let proof_hex = hex_encode(&ep.to_compact_bytes().unwrap());
                let payload = if let Some(pa) = maybe_peer {
                    format!("{{\"proof_hex\":\"{proof_hex}\",\"peer_addr\":\"{pa}\"}}")
                } else {
                    format!("{{\"proof_hex\":\"{proof_hex}\"}}")
                };
                let (st, resp) = http_post_json(&addr, "/p2p/fraud", &payload).unwrap();
                assert_eq!(st, 200, "POST /p2p/fraud failed: {resp}");
            }

            {
                let g = node.state();
                let guard = g.lock().unwrap();
                assert!(guard.finality_guard.is_safety_frozen());
                assert!(guard.ban_manager.is_banned(&bad_peer, now_secs()));
            }
            node.stop();
            (acct_a, acct_b, bad_peer)
        };

        // 2. Full disk restart: node MUST stay frozen, remember slashed equivocators, checkpoints,
        //    peer bans (H-28), AND exact Pure-IT USS enrolled accounts & active slots (M-22)!
        {
            let restarted = P2pNode::bind(P2pNodeConfig {
                node_id: 7,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: String::new(),
                seeds: Vec::new(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key.clone()),
            })
            .unwrap();
            restarted
                .state()
                .lock()
                .unwrap()
                .set_validator_pubkeys(pks.clone())
                .unwrap();
            restarted.enable_persistence(dir.clone()).unwrap();
            restarted.start().unwrap();
            let addr = restarted.local_addr().to_string();

            {
                let g = restarted.state();
                let mut guard = g.lock().unwrap();
                assert!(
                    guard.finality_guard.is_safety_frozen(),
                    "H-28: restarted P2pNode MUST remain in Emergency Safety Freeze"
                );
                assert!(guard.finality_guard.slashed_equivocators().contains(&0));
                assert!(guard.finality_guard.slashed_equivocators().contains(&1));
                assert!(guard.finality_guard.checkpoints().contains_key(&5));
                assert_eq!(guard.seen_fraud_proof_ids.len(), 2);
                assert_eq!(guard.fraud_proof_log.len(), 2);
                assert!(
                    guard.ban_manager.is_banned(&bad_peer_addr, now_secs()),
                    "H-28: banned peer MUST stay banned across restart"
                );
                // Re-adding the banned peer MUST be rejected!
                let re_add = guard.upsert_peer(PeerInfo {
                    node_id: 0,
                    addr: bad_peer_addr.clone(),
                    height: 1,
                    pop_score: 100,
                    qber: 0.01,
                    last_seen_secs: now_secs(),
                    healthy: false,
                });
                assert!(re_add.is_err(), "H-28: banned peer must not re-enter after restart");

                // M-22: Pure-IT USS DoS cap counters MUST be restored accurately, NOT reset to 0!
                assert_eq!(
                    guard.uss_enrolled_accounts.len(),
                    2,
                    "M-22: uss_enrolled_accounts must survive restart"
                );
                assert!(guard.uss_enrolled_accounts.contains(acct_a.as_bytes()));
                assert!(guard.uss_enrolled_accounts.contains(acct_b.as_bytes()));
                assert_eq!(
                    guard.uss_active_slots_count, 3,
                    "M-22: uss_active_slots_count must survive restart"
                );
            }

            // Frozen restarted node MUST reject POST /uss/share with 503!
            let (st_uss, _) = http_post_json(
                &addr,
                "/uss/share",
                r#"{"tx_id":"t1","share_hex":"abcd"}"#,
            )
            .unwrap();
            assert_eq!(st_uss, 503, "H-28: restarted frozen node must still return 503");

            restarted.stop();
        }

        // 3. Flip 1 bit in address_state.bin (VP2P_AS4) -> MAC failure rejects startup fail-closed!
        let addr_path = dir.join("address_state.bin");
        let mut raw = fs::read(&addr_path).unwrap();
        assert!(raw.starts_with(b"VP2P_AS6"));
        raw[12] ^= 0x80;
        fs::write(&addr_path, &raw).unwrap();
        let n_bad = P2pNode::bind(P2pNodeConfig {
            node_id: 7,
            bind_addr: "127.0.0.1:0".into(),
            advertise_addr: String::new(),
            seeds: Vec::new(),
            gossip_interval_ms: 5_000,
            cluster_seal_key: Some(seal_key),
        })
        .unwrap();
        assert!(
            n_bad.enable_persistence(dir.clone()).is_err(),
            "H-28: tampered VP2P_AS4 address_state.bin must fail closed"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_c18_p2p_block_proposer_fallback_blocks_cross_peer_ban_framing() {
        let seal_a = BlockSealKey::generate();
        let pairwise_m = BlockSealKey::generate();
        let node = P2pNode::bind(P2pNodeConfig {
            node_id: 1,
            bind_addr: "127.0.0.1:0".into(),
            advertise_addr: String::new(),
            seeds: Vec::new(),
            gossip_interval_ms: 5_000,
            cluster_seal_key: Some(seal_a.clone()),
        })
        .unwrap();
        node.start_server().unwrap();
        let addr = node.local_addr().to_string();

        let honest_peer = "198.51.100.10:8080";
        let evil_peer = "203.0.113.99:8080";
        {
            let st_arc = node.state();
            let mut st = st_arc.lock().unwrap();
            st.upsert_peer(PeerInfo {
                node_id: 10,
                addr: honest_peer.to_string(),
                height: 1,
                pop_score: 100,
                qber: 0.01,
                last_seen_secs: now_secs(),
                healthy: true,
            })
            .unwrap();
            st.upsert_peer(PeerInfo {
                node_id: 99,
                addr: evil_peer.to_string(),
                height: 1,
                pop_score: 100,
                qber: 0.01,
                last_seen_secs: now_secs(),
                healthy: true,
            })
            .unwrap();
            st.register_pairwise_peer_key(evil_peer, pairwise_m.clone())
                .unwrap();

            // Seed height 1 locally. The HTTP faucet would enqueue a broadcast
            // to the two placeholder peers, making this test dial outside the host.
            let seed_block = st.commit_faucet(5, 1000).unwrap();
            assert_eq!(seed_block.height, 1);
        }
        // Evil peer 99 creates a conflicting block at height 1 sealed with its own pairwise key,
        // omits X-VRNM-Peer-Mac, and spoofs `X-VRNM-Peer-Addr: <honest_peer>`!
        let fake_tx = P2pTx {
            sender: TREASURY_ACCOUNT_ID,
            recipient: 9,
            amount: 10,
            page_id: 999,
            nonce: 999,
            auth_tag: [0u8; 16],
        };
        let conflicting = P2pBlock::seal(1, 99, &[0u8; 16], now_secs(), vec![fake_tx], &pairwise_m);
        let body = conflicting.to_json();
        let (status, _) = http_request_with_headers_and_policy(
            &addr,
            "POST",
            "/p2p/block",
            Some(body.as_bytes()),
            Some("application/json"),
            &[("X-VRNM-Peer-Addr", honest_peer)],
            Duration::from_secs(2),
            false,
        )
        .unwrap();
        assert_eq!(
            status, 401,
            "C-18: mismatched X-VRNM-Peer-Addr must be rejected with 401"
        );
        // Honest peer MUST NOT be banned!
        assert!(
            !node
                .state()
                .lock()
                .unwrap()
                .ban_manager
                .is_banned(honest_peer, now_secs()),
            "C-18: honest peer must never be framed or banned via spoofed X-VRNM-Peer-Addr"
        );
        node.stop();
    }

    #[test]
    fn test_h30_h32_h33_h36_m24_m25_m26_p2p_regressions() {
        use crate::safety_finality::{QuorumCertificate, VotePhase};

        // 1. H-30: Installing N = 10 validator keys resizes FinalityGuard to committee_size = 10
        //    (so 3 signatures < quorum 7 and 2 equivocators <= f=3 do NOT freeze!).
        let node = P2pNode::bind(P2pNodeConfig {
            node_id: 1,
            bind_addr: "127.0.0.1:0".into(),
            advertise_addr: String::new(),
            seeds: Vec::new(),
            gossip_interval_ms: 5_000,
            cluster_seal_key: Some(BlockSealKey::generate()),
        })
        .unwrap();
        let ten_keys: Vec<HashOtsValidatorKey> = (0..10u64)
            .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0x30 + vid as u8; 32], 4))
            .collect();
        let ten_pks: Vec<HashOtsPublicKey> = ten_keys.iter().map(|k| k.public_key()).collect();
        node.set_validator_pubkeys(ten_pks).unwrap();
        {
            let st_arc = node.state();
            let mut st = st_arc.lock().unwrap();
            let h1 = BlockHeader {
                shard_id: 0,
                height: 1,
                view: 0,
                epoch: 1,
                proposer_id: 0,
                timestamp_secs: 1_700_000_000,
                prev_header_hash: [0u8; 32],
                state_root: [0x11; 32],
                tx_root: [0x22; 32],
                nullifier_root: [0x33; 32],
                validator_set_root: [0x44; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
            };
            let msg = h1.vote_sign_bytes(VotePhase::Commit);
            let qc_3 = QuorumCertificate {
                height: 1,
                view: 0,
                phase: VotePhase::Commit,
                header_hash: h1.header_hash(),
                signatures: (0..3).map(|i| ten_keys[i].sign_message(&msg)).collect(),
            };
            let P2pNodeState {
                finality_guard,
                validator_auth_registry,
                ..
            } = &mut *st;
            assert!(
                finality_guard
                    .check_and_lock_header(&h1, &qc_3, validator_auth_registry)
                    .is_err(),
                "H-30: 3-of-10 QC must be rejected once FinalityGuard resizes to N=10"
            );
        }

        // 2. H-32: Evicting a stale unverified peer in the same /24 MUST NOT evict an honest
        //    verified peer in that /24 from mesh_peers tried/outbound!
        {
            let st_arc = node.state();
            let mut st = st_arc.lock().unwrap();
            let honest = "198.51.100.1:8080";
            st.upsert_peer(PeerInfo {
                node_id: 100,
                addr: honest.to_string(),
                height: 1,
                pop_score: 100,
                qber: 0.01,
                last_seen_secs: now_secs(),
                healthy: false,
            })
            .unwrap();
            st.set_peer_health(honest, true);
            assert!(st.mesh_peers.tried_count() >= 1);
            // Fill remaining 3 slots in 198.51.100.0/24 with stale unhealthy peers, then trigger eviction.
            for i in 2..=5u8 {
                let bogus = format!("198.51.100.{i}:8080");
                let _ = st.upsert_peer(PeerInfo {
                    node_id: 100 + i as u64,
                    addr: bogus,
                    height: 0,
                    pop_score: 0,
                    qber: 0.0,
                    last_seen_secs: 100 + i as u64,
                    healthy: false,
                });
            }
            assert!(
                st.peers.contains_key(honest) && st.mesh_peers.tried_count() >= 1,
                "H-32: honest verified peer in same /24 must survive stale-peer eviction"
            );
        }

        // 3. H-33: Funded account (balance > 0) MUST reject unauthenticated /p2p/register, AND
        //    registered_accounts / sender_auth_keys MUST persist across restarts!
        let dir = std::env::temp_dir().join(format!(
            "vernam_h33_reg_{}_{}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let sk_persist = BlockSealKey::generate();
        {
            let n1 = P2pNode::bind(P2pNodeConfig {
                node_id: 2,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: String::new(),
                seeds: Vec::new(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(sk_persist.clone()),
            })
            .unwrap();
            n1.enable_persistence(dir.clone()).unwrap();
            n1.start_server().unwrap();
            let a1 = n1.local_addr().to_string();
            // Fund account 42 via faucet WITHOUT registering it first.
            let (st_f, _) =
                http_post_json(&a1, "/faucet", r#"{"account_id":42,"amount":5000}"#).unwrap();
            assert_eq!(st_f, 200);
            // Unauthenticated /p2p/register on funded account 42 MUST be rejected (401)!
            let (st_takeover, _) =
                http_post_json(&a1, "/p2p/register", r#"{"account_id":42,"count":4}"#).unwrap();
            assert_eq!(
                st_takeover, 401,
                "H-33: unauthenticated /p2p/register on funded account must return 401"
            );
            // Register fresh 0-balance account 43, then restart!
            let (st_reg, _) =
                http_post_json(&a1, "/p2p/register", r#"{"account_id":43,"count":4}"#).unwrap();
            assert_eq!(st_reg, 200);
            n1.stop();
        }
        {
            let n2 = P2pNode::bind(P2pNodeConfig {
                node_id: 2,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: String::new(),
                seeds: Vec::new(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(sk_persist),
            })
            .unwrap();
            n2.enable_persistence(dir.clone()).unwrap();
            n2.start_server().unwrap();
            let a2 = n2.local_addr().to_string();
            // After restart, account 43 MUST still be recognized as already registered!
            let (st_re_reg, _) =
                http_post_json(&a2, "/p2p/register", r#"{"account_id":43,"count":4}"#).unwrap();
            assert_eq!(
                st_re_reg, 401,
                "H-33: persisted registered_accounts & sender_auth_keys must survive restart"
            );
            assert!(
                n2.state()
                    .lock()
                    .unwrap()
                    .sender_auth_keys
                    .keys()
                    .any(|&(a, _)| a == 43),
                "H-33: sender_auth_keys must be restored from address_state.bin"
            );
            n2.stop();
        }
        let _ = std::fs::remove_dir_all(&dir);

        // 4. H-36: peer_info_from_json ignores remote `"healthy": true` and returns `healthy: false`.
        let parsed = peer_info_from_json(
            &parse_json(r#"{"node_id":5,"addr":"198.51.100.5:8080","healthy":true}"#).unwrap(),
        )
        .unwrap();
        assert!(!parsed.healthy, "H-36: parsed remote peer must default to healthy=false");

        // 5. M-24: certify_and_accept_qc_block rejects mismatched tx_root / proposer_id!
        {
            let st_arc = node.state();
            let mut st = st_arc.lock().unwrap();
            let blk = P2pBlock::seal(1, 0, &[0u8; 16], now_secs(), Vec::new(), &st.seal_key);
            let bad_hdr = BlockHeader {
                shard_id: 0,
                height: 1,
                view: 0,
                epoch: 1,
                proposer_id: 0,
                timestamp_secs: now_secs(),
                prev_header_hash: [0u8; 32],
                state_root: [0x11; 32],
                tx_root: [0xFF; 32], // does NOT match blk.compute_tx_root()!
                nullifier_root: [0x33; 32],
                validator_set_root: [0x44; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
            };
            let qc = QuorumCertificate {
                height: 1,
                view: 0,
                phase: VotePhase::Commit,
                header_hash: bad_hdr.header_hash(),
                signatures: Vec::new(),
            };
            let err = st
                .certify_and_accept_qc_block(blk, bad_hdr, qc)
                .unwrap_err();
            assert!(err.contains("M-24"), "expected M-24 binding rejection, got {err}");
        }

        // 6. M-25: Unverified pre-announced peer claiming node_id=0 MUST NOT be banned by /p2p/fraud!
        node.start_server().unwrap();
        let node_addr = node.local_addr().to_string();
        let innocent_ip = "203.0.113.77:8080";
        let _ = http_post_json(
            &node_addr,
            "/p2p/announce",
            &format!(r#"{{"node_id":0,"addr":"{innocent_ip}","healthy":true}}"#),
        )
        .unwrap();
        let ha = BlockHeader {
            shard_id: 0,
            height: 2,
            view: 0,
            epoch: 1,
            proposer_id: 0,
            timestamp_secs: 1_700_000_000,
            prev_header_hash: [0u8; 32],
            state_root: [0x11; 32],
            tx_root: [0x22; 32],
            nullifier_root: [0x33; 32],
            validator_set_root: [0x44; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
        };
        let mut hb = ha.clone();
        hb.state_root = [0x99; 32];
        let ep0 = EquivocationProof {
            validator_id: 0,
            height: 2,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: Some(VotePhase::Commit),
            sig_a: ten_keys[0].sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
            sig_b: ten_keys[0].sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
            header_a: ha,
            header_b: hb,
        };
        let phex = hex_encode(&ep0.to_compact_bytes().unwrap());
        let (st_f, _) = http_post_json(
            &node_addr,
            "/p2p/fraud",
            &format!(r#"{{"proof_hex":"{phex}","peer_addr":"{innocent_ip}"}}"#),
        )
        .unwrap();
        assert_eq!(st_f, 200);
        assert!(
            !node
                .state()
                .lock()
                .unwrap()
                .ban_manager
                .is_banned(innocent_ip, now_secs()),
            "M-25: unverified pre-announced peer must NOT be banned via /p2p/fraud"
        );
        node.stop();

        // 7. M-26: Truncated HTTP response (EOF before Content-Length bytes arrive) MUST return Err!
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let mock_addr = listener.local_addr().unwrap().to_string();
        let srv = thread::spawn(move || {
            if let Ok((mut s, _)) = listener.accept() {
                let mut req_buf = [0u8; 512];
                let _ = s.read(&mut req_buf);
                // Declare Content-Length: 100 but send only 5 bytes and close!
                let _ = s.write_all(
                    b"HTTP/1.1 200 OK\r\nContent-Length: 100\r\nConnection: close\r\n\r\n{\"a\":",
                );
                let _ = s.flush();
            }
        });
        let res = http_request_with_headers_and_policy(
            &mock_addr,
            "GET",
            "/health",
            None,
            None,
            &[],
            Duration::from_secs(2),
            false,
        );
        let _ = srv.join();
        assert!(
            res.is_err(),
            "M-26: truncated HTTP response before Content-Length must return Err, got {res:?}"
        );
    }

    #[test]
    fn test_r8_crit01_crit05_high05_high06_med06_p2p_regressions() {
        let dir = std::env::temp_dir().join(format!("vernam_r8_p2p_reg_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let seal_key = BlockSealKey::generate();
        let node = P2pNode::bind(P2pNodeConfig {
            node_id: 1,
            bind_addr: "127.0.0.1:0".into(),
            advertise_addr: String::new(),
            seeds: Vec::new(),
            gossip_interval_ms: 5_000,
            cluster_seal_key: Some(seal_key.clone()),
        })
        .unwrap();
        node.enable_persistence(dir.clone()).unwrap();
        // CRIT-01: Live P2pNode must initialize Ring 2 DurableKernel MANIFEST.current on disk!
        assert!(
            dir.join("nest_durable_kernel").join("MANIFEST.current").exists(),
            "CRIT-01: P2pNode must back persistence with vernam_persist::DurableKernel"
        );

        // CRIT-05 & Finding 5: Install a WAL-backed durable height-2 (4-leaf) validator key and
        // fire 10 /p2p/handshake requests; ZERO extra WOTS+ leaves may be burned, ZERO panics, and
        // handshake_mac_hex returned!
        let tiny_vk = HashOtsValidatorKey::open_durable_with_height(
            1,
            [0x44u8; 32],
            2,
            Network::Testnet.chain_id(),
            dir.join("val_ots_wal_r7"),
        )
        .unwrap();
        let cert_leaf = node.set_durable_local_validator_key(tiny_vk).unwrap();
        assert_eq!(cert_leaf, 0);
        node.start_server().unwrap();
        let addr = node.local_addr().to_string();
        for i in 0..10u8 {
            let hs_body = format!(
                "{{\"challenger_id_hex\":\"{}\",\"nonce_hex\":\"{}\",\"timestamp_secs\":{}}}",
                hex_encode(&[0x11u8; 32]),
                hex_encode(&[i; 32]),
                now_secs()
            );
            let (st, resp) = http_post_json(&addr, "/p2p/handshake", &hs_body).unwrap();
            assert_eq!(st, 200, "CRIT-05 handshake #{i} failed: {resp}");
            assert!(
                resp.contains("\"handshake_mac_hex\""),
                "CRIT-05: handshake response must contain handshake_mac_hex: {resp}"
            );
            assert!(
                resp.contains("\"vote_sig_hex\":null"),
                "CRIT-05: handshake must NEVER emit consensus WOTS+ signatures: {resp}"
            );
        }

        // MED-06: One-time CW-MAC key burn MUST persist even when tx fails balance check!
        let k_r = crate::field::random_nonzero_field_elem();
        let k_s = crate::field::random_field_elem();
        {
            let arc = node.state();
            let mut g = arc.lock().unwrap();
            g.register_sender_auth_keys(77, &[(1, k_r, k_s)]).unwrap();
            // Account 77 has 0 balance -> validate_ledger_txs fails, yet key (77, 1) MUST be burned on disk!
            let bad_tx = P2pTx::new_authenticated(77, 88, 500, 1, 1, k_r, k_s);
            assert!(g.commit_local_tx(bad_tx).is_err());
            assert!(!g.sender_auth_keys.contains_key(&(77, 1)));
        }

        // HIGH-06: POST /tx/signed with TxDomain::Shielded MUST return 501 without deducting fees!
        use crate::ots_sig::{OtsMerkleTree, OtsSecretSeed, UnsignedTx};
        let seed_u = OtsSecretSeed::from_master_seed(&[0x55u8; 32]);
        let tree_u = OtsMerkleTree::from_seed(&seed_u, seed_u.derive_pub_seed(), 4).unwrap();
        let chain_id = node.state().lock().unwrap().chain_id;
        node.state()
            .lock()
            .unwrap()
            .address_balances
            .insert(tree_u.address(), 50_000);
        let shielded_u = UnsignedTx::shielded(
            Network::Testnet,
            tree_u.address(),
            [0xABu8; 32],
            5_000,
            1,
            0,
        );
        let shielded_sig = tree_u
            .sign_leaf_raw(
                &seed_u,
                0,
                TxDomain::Shielded,
                chain_id,
                &shielded_u.canonical_signing_bytes(),
            )
            .unwrap();
        let shielded_signed = SignedTx {
            tx: shielded_u,
            auth: crate::ots_sig::TxAuthProof::OtsHash {
                sender_pubkey: tree_u.public_key(),
                sig: shielded_sig,
            },
        };
        let shielded_body = format!(
            "{{\"signed_tx_hex\":\"{}\"}}",
            hex_encode(&shielded_signed.to_bytes())
        );
        let (st_sh, resp_sh) = http_post_json(&addr, "/tx/signed", &shielded_body).unwrap();
        assert_eq!(st_sh, 501, "HIGH-06: shielded /tx/signed must return 501, got {resp_sh}");
        assert_eq!(
            node.state().lock().unwrap().address_balances.get(&tree_u.address()).copied(),
            Some(50_000),
            "HIGH-06: sender balance must NOT be debited on rejected shielded /tx/signed"
        );

        // HIGH-05: Installing >= 4 explicit validator pubkeys MUST block unilateral single-node block sealing!
        let pks: Vec<HashOtsPublicKey> = (0..4u64)
            .map(|id| HashOtsValidatorKey::from_seed_with_height(id, [0x70 + id as u8; 32], 4).public_key())
            .collect();
        node.set_validator_pubkeys(pks).unwrap();
        let blk_uncert = P2pBlock::seal(1, 0, &[0u8; 16], now_secs(), Vec::new(), &seal_key);
        let (st_blk, resp_blk) = http_post_json(&addr, "/p2p/block", &blk_uncert.to_json()).unwrap();
        assert_eq!(
            st_blk, 403,
            "HIGH-05: uncertified /p2p/block must be rejected with 403 when >= 4 validator pubkeys are registered: {resp_blk}"
        );

        // Stop and drop the live node to release DurableKernel's exclusive lock before simulated restart.
        node.stop();
        drop(node);

        // Reload address_state.bin + DurableKernel into a fresh node to prove key (77, 1) is
        // permanently gone on disk AND DurableKernel survives reboot through Boot Catch-Up!
        {
            let reloaded = P2pNode::bind(P2pNodeConfig {
                node_id: 1,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: String::new(),
                seeds: Vec::new(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key.clone()),
            })
            .unwrap();
            reloaded.enable_persistence(dir.clone()).unwrap();
            assert!(
                !reloaded.state().lock().unwrap().sender_auth_keys.contains_key(&(77, 1)),
                "MED-06: burned CW-MAC key from failed tx must NOT reappear after restart!"
            );
            assert!(
                reloaded.state().lock().unwrap().durable_kernel().is_some(),
                "CRIT-01: DurableKernel must reopen cleanly after restart"
            );
        }

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r9_high11_high12_high13_med04_med05_p2p_regressions() {
        // MED-05: Hardened P2pNode disables software BB84 QKD simulation!
        let vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0x71 + vid as u8; 32], 4))
            .collect();
        let vpks: Vec<HashOtsPublicKey> = vkeys.iter().map(|k| k.public_key()).collect();
        let hard_node = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 10,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: String::new(),
                seeds: Vec::new(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: None,
            },
            vpks.clone(),
        )
        .unwrap();
        {
            let arc = hard_node.state();
            let g = arc.lock().unwrap();
            assert!(g.qkd_channel.is_none(), "MED-05: hardened node must not instantiate software Bb84Channel");
            assert!(!g.qkd_simulated);
            assert_eq!(g.last_qber, 0.0);
        }

        // HIGH-11: AntiEclipsePeerTable /16 diversity cap blocks promoting 3rd+ peer from same /16!
        {
            let arc = hard_node.state();
            let mut g = arc.lock().unwrap();
            let p1 = PeerInfo {
                node_id: 101,
                addr: "198.51.1.1:8080".into(),
                height: 0,
                pop_score: 0,
                qber: 0.0,
                last_seen_secs: now_secs(),
                healthy: false,
            };
            let p2 = PeerInfo {
                node_id: 102,
                addr: "198.51.2.1:8080".into(),
                height: 0,
                pop_score: 0,
                qber: 0.0,
                last_seen_secs: now_secs(),
                healthy: false,
            };
            let p3 = PeerInfo {
                node_id: 103,
                addr: "198.51.3.1:8080".into(),
                height: 0,
                pop_score: 0,
                qber: 0.0,
                last_seen_secs: now_secs(),
                healthy: false,
            };
            g.upsert_peer(p1).unwrap();
            g.upsert_peer(p2).unwrap();
            g.upsert_peer(p3).unwrap();
            g.set_peer_health("198.51.1.1:8080", true);
            g.set_peer_health("198.51.2.1:8080", true);
            g.set_peer_health("198.51.3.1:8080", true);
            assert!(
                g.healthy_peer_count() <= 2,
                "HIGH-11: /16 coarse diversity cap must block promoting >2 peers from 198.51.0.0/16 (got {})",
                g.healthy_peer_count()
            );
        }

        // MED-04: Auto-persisted `seal.key` (without explicit cluster_seal_key) + pairwise remote
        // block survives restart cleanly!
        let dir = std::env::temp_dir().join(format!("vernam_r9_med04_p2p_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let remote_seal = BlockSealKey::generate();
        let remote_tx = P2pTx::new_authenticated(
            TREASURY_ACCOUNT_ID,
            42,
            1_000,
            (99u64 << 32) | 1,
            1,
            remote_seal.derive_treasury_tx_key((99u64 << 32) | 1, 1).0,
            remote_seal.derive_treasury_tx_key((99u64 << 32) | 1, 1).1,
        );
        let remote_blk = P2pBlock::seal(1, 99, &[0u8; 16], now_secs(), vec![remote_tx], &remote_seal);
        {
            let n1 = P2pNode::bind(P2pNodeConfig {
                node_id: 1,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: String::new(),
                seeds: Vec::new(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: None,
            })
            .unwrap();
            n1.enable_persistence(dir.clone()).unwrap();
            assert!(dir.join("seal.key").exists(), "MED-04: seal.key must be auto-persisted");
            let arc = n1.state();
            let mut g = arc.lock().unwrap();
            g.register_pairwise_peer_key("127.0.0.1:9999", remote_seal.clone())
                .unwrap();
            let mac = compute_pairwise_block_mac(
                remote_blk.height,
                remote_blk.proposer_id,
                &[0u8; 16],
                &hex_decode_16(&remote_blk.block_tag_hex).unwrap(),
                remote_blk.timestamp_secs,
                &remote_blk.txs,
                &remote_blk.signed_txs,
                &remote_seal,
            );
            let mac_hex = hex_encode(&mac);
            let outcome = g
                .apply_remote_block_with_peer_auth(
                    remote_blk.clone(),
                    Some("127.0.0.1:9999"),
                    Some(&mac_hex),
                )
                .unwrap();
            assert!(matches!(outcome, ApplyBlockOutcome::Accepted));
        }
        // Reopen without explicit cluster_seal_key: must auto-load `seal.key` AND replay remote block!
        {
            let n2 = P2pNode::bind(P2pNodeConfig {
                node_id: 1,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: String::new(),
                seeds: Vec::new(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: None,
            })
            .unwrap();
            n2.enable_persistence(dir.clone()).unwrap();
            let arc = n2.state();
            let g = arc.lock().unwrap();
            assert_eq!(g.height, 1, "MED-04: pairwise remote block must survive restart cleanly");
            assert_eq!(g.balance_of(42), 1_000);
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r10_c1_c2_h1_h2_h3_h4_m1_p2p_regressions() {
        use crate::safety_finality::{QuorumCertificate, VotePhase};

        // C-1: Additive malleability on last_tx.auth_tag + block_tag MUST FAIL verify_tag!
        let sk = BlockSealKey::generate();
        let tx = P2pTx::new_authenticated(1, 2, 100, 1, 1, 7, 9);
        let blk = P2pBlock::seal(1, 0, &[0u8; 16], 1_700_000_000, vec![tx], &sk);
        assert!(blk.verify_tag(&sk).is_ok());
        let mut forged = blk.clone();
        let delta: u128 = 12345;
        let orig_auth = u128::from_le_bytes(forged.txs[0].auth_tag);
        forged.txs[0].auth_tag = add_mod(reduce(orig_auth), delta).to_le_bytes();
        let orig_tag = u128::from_le_bytes(hex_decode_16(&forged.block_tag_hex).unwrap());
        forged.block_tag_hex = hex_encode(&add_mod(reduce(orig_tag), delta).to_le_bytes());
        assert!(
            forged.verify_tag(&sk).is_err(),
            "C-1: additive malleability forgery must fail OneTimeCwKey block tag verification"
        );
        // C-1: Pairwise transport MAC key derivation is strictly disjoint from block seal key!
        let hk = sk.derive_height_key(1, 0, &[0u8; 16]);
        let pwk = sk.derive_pairwise_height_key(1, 0, &[0u8; 16]);
        assert_ne!(hk.r(), pwk.r());
        assert_ne!(hk.s(), pwk.s());

        // C-2 & M-1: Persistent hardened P2pNode rejects height==0 (M-1) and accepts valid QC block
        // sealed by an independent remote proposer BlockSealKey without bricking!
        let dir_c2 = std::env::temp_dir().join(format!(
            "vernam_r10_c2_hardened_{}_{}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        let _ = fs::remove_dir_all(&dir_c2);
        let vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|vid| HashOtsValidatorKey::from_seed_with_height(vid, [0x90 + vid as u8; 32], 4))
            .collect();
        let vpks: Vec<HashOtsPublicKey> = vkeys.iter().map(|k| k.public_key()).collect();
        {
            let hnode = P2pNode::bind_hardened(
                P2pNodeConfig {
                    node_id: 1,
                    bind_addr: "127.0.0.1:0".into(),
                    advertise_addr: String::new(),
                    seeds: Vec::new(),
                    gossip_interval_ms: 5_000,
                    cluster_seal_key: None,
                },
                vpks.clone(),
            )
            .unwrap();
            hnode.enable_persistence(dir_c2.clone()).unwrap();

            // H-1: Hardened set_peer_health MUST refuse unauthenticated promotion!
            let arc = hnode.state();
            let mut st = arc.lock().unwrap();
            st.upsert_peer(PeerInfo {
                node_id: 55,
                addr: "198.51.100.55:8080".into(),
                height: 10,
                pop_score: 100,
                qber: 0.01,
                last_seen_secs: now_secs(),
                healthy: true,
            })
            .unwrap();
            st.set_peer_health("198.51.100.55:8080", true);
            assert_eq!(
                st.healthy_peer_count(),
                0,
                "H-1: hardened node must refuse promoting peer without verified handshake"
            );
            // H-2: Third-party upsert_peer MUST NOT overwrite existing honest peer height/node_id!
            let _ = st.upsert_peer(PeerInfo {
                node_id: 999,
                addr: "198.51.100.55:8080".into(),
                height: 0,
                pop_score: 0,
                qber: 0.99,
                last_seen_secs: 1,
                healthy: false,
            });
            assert_eq!(st.peers["198.51.100.55:8080"].height, 10);
            assert_eq!(st.peers["198.51.100.55:8080"].node_id, 55);

            // M-1: height == 0 QC block must return Err cleanly (never underflow panic!).
            let zero_blk = P2pBlock::seal(0, 0, &[0u8; 16], now_secs(), Vec::new(), &BlockSealKey::generate());
            let zero_hdr = BlockHeader {
                shard_id: 0,
                height: 0,
                view: 0,
                epoch: 1,
                proposer_id: 0,
                timestamp_secs: now_secs(),
                prev_header_hash: [0u8; 32],
                state_root: [0u8; 32],
                tx_root: zero_blk.compute_tx_root(),
                nullifier_root: [0u8; 32],
                validator_set_root: [0u8; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
            };
            let zero_qc = QuorumCertificate {
                height: 0,
                view: 0,
                phase: VotePhase::Commit,
                header_hash: zero_hdr.header_hash(),
                signatures: Vec::new(),
            };
            assert!(st.certify_and_accept_qc_block(zero_blk, zero_hdr, zero_qc).is_err());

            // C-2: Real 3-of-4 QC-certified block with a SignedTx sealed by a remote proposer's
            // independent BlockSealKey MUST commit cleanly through persistent hardened DurableKernel!
            use crate::ots_sig::{AuthTier, OtsMerkleTree, OtsSecretSeed, TxAuthProof, UnsignedTx};
            let seed_a = OtsSecretSeed::from_master_seed(&[0xE1u8; 32]);
            let tree_a = OtsMerkleTree::from_seed(&seed_a, seed_a.derive_pub_seed(), 4).unwrap();
            let pk_a = tree_a.public_key();
            let sender_addr = tree_a.address();
            let recip_addr = VernamAddress::from_bytes([0xE2u8; 32]);
            st.address_balances.insert(sender_addr, 100_000);
            let u_tx = UnsignedTx {
                version: 1,
                chain_id: st.chain_id,
                domain: TxDomain::Express,
                sender: sender_addr,
                recipient: recip_addr,
                amount: 1_000,
                fee: 10_000,
                nonce: 0,
                expiry_height: 0,
                payload_hash: [0u8; 32],
            };
            let msg_u = u_tx.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
            let sig_u = tree_a
                .sign_leaf_raw(&seed_a, 0, u_tx.domain, u_tx.chain_id, &msg_u)
                .unwrap();
            let stx = SignedTx {
                tx: u_tx,
                auth: TxAuthProof::OtsHash {
                    sender_pubkey: pk_a,
                    sig: sig_u,
                },
            };
            let remote_key = BlockSealKey::generate();
            let qc_blk = P2pBlock::seal_with_signed_txs(
                1,
                0,
                &[0u8; 16],
                now_secs(),
                Vec::new(),
                vec![hex_encode(&stx.to_bytes())],
                &remote_key,
            );
            let (sr1, nr1, cs1, tb1) = st.preview_qc_post_state_commitments(&qc_blk).unwrap();
            let hdr1 = BlockHeader {
                shard_id: 0,
                height: 1,
                view: 0,
                epoch: 1,
                proposer_id: 0,
                timestamp_secs: qc_blk.timestamp_secs,
                prev_header_hash: [0u8; 32],
                state_root: sr1,
                tx_root: qc_blk.compute_tx_root(),
                nullifier_root: nr1,
                validator_set_root: [0x33; 32],
                total_minted: cs1 + tb1,
                total_burned: tb1,
                circulating_supply: cs1,
            };
            let msg1 = hdr1.vote_sign_bytes(VotePhase::Commit);
            let qc1 = QuorumCertificate {
                height: 1,
                view: 0,
                phase: VotePhase::Commit,
                header_hash: hdr1.header_hash(),
                signatures: (0..3).map(|i| vkeys[i].sign_message(&msg1)).collect(),
            };
            let accepted = st
                .certify_and_accept_qc_block(qc_blk, hdr1, qc1)
                .expect("C-2: persistent hardened P2pNode must accept valid 3-of-4 QC block");
            assert!(accepted);
            assert_eq!(st.height, 1);
            assert_eq!(st.durable_kernel().unwrap().height(), 1);
            assert_eq!(st.address_balances.get(&recip_addr).copied().unwrap_or(0), 1_000);
        }
        let _ = fs::remove_dir_all(&dir_c2);
    }

    #[test]
    fn test_r11_p2p_c02_c03_h04_h05_h06_m01_m02_l01_regressions() {
        use crate::ots_sig::{AuthTier, OtsMerkleTree, OtsSecretSeed, TxAuthProof, TxDomain, UnsignedTx};
        use crate::safety_finality::{
            BlockHeader, HashOtsValidatorKey, QuorumCertificate, VotePhase,
        };

        let vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|id| HashOtsValidatorKey::from_seed_with_height(id, [0x71 + id as u8; 32], 5))
            .collect();
        let pubkeys: Vec<HashOtsPublicKey> = vkeys.iter().map(|k| k.public_key()).collect();

        // 1. H-06: bind_hardened MUST reject < 4 distinct validator keys!
        assert!(
            P2pNode::bind_hardened(
                P2pNodeConfig {
                    node_id: 1,
                    bind_addr: "127.0.0.1:0".into(),
                    advertise_addr: "127.0.0.1:0".into(),
                    seeds: vec![],
                    gossip_interval_ms: 5_000,
                    cluster_seal_key: None,
                },
                pubkeys[0..3].to_vec(),
            )
            .is_err(),
            "H-06: bind_hardened must reject < 4 distinct validator keys"
        );

        // 2. C-03: bind_hardened_with_network sets Network::Mainnet chain_id = 1 cleanly!
        let mainnet_node = P2pNode::bind_hardened_with_network(
            P2pNodeConfig {
                node_id: 2,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:0".into(),
                seeds: vec![],
                gossip_interval_ms: 5_000,
                cluster_seal_key: None,
            },
            pubkeys.clone(),
            Network::Mainnet,
        )
        .unwrap();
        assert_eq!(
            mainnet_node.state().lock().unwrap().chain_id,
            Network::Mainnet.chain_id()
        );
        mainnet_node.stop();

        // 3. C-02 & H-04: Poisoned `block_tag_hex` on QC-certified block MUST NOT poison tip_tag
        //    or halt height+1, AND restart persistence MUST preserve `qc_headers` + `checkpoint_supply`
        //    so `GET /p2p/blocks_qc` serves historical QCs and `height+1` enforces supply ceilings!
        let dir_r11 = std::env::temp_dir().join(format!(
            "vernam_r11_p2p_c02_h04_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir_r11);
        let seed_a = OtsSecretSeed::from_master_seed(&[0x99u8; 32]);
        let tree_a = OtsMerkleTree::from_seed(&seed_a, seed_a.derive_pub_seed(), 4).unwrap();
        let pk_a = tree_a.public_key();
        let sender_addr = tree_a.address();
        let recip_addr = VernamAddress::from_bytes([0x88u8; 32]);
        let make_stx = |leaf: u32, nonce: u64| -> String {
            let utx = UnsignedTx {
                version: 1,
                chain_id: Network::Testnet.chain_id(),
                domain: TxDomain::Express,
                sender: sender_addr,
                recipient: recip_addr,
                amount: 1_000,
                fee: crate::tokenomics::DEFAULT_EXPRESS_FEE,
                nonce,
                expiry_height: 100,
                payload_hash: [0u8; 32],
            };
            let msg = utx.canonical_signing_bytes_for_tier(AuthTier::OtsHash);
            let sig = tree_a
                .sign_leaf_raw(&seed_a, leaf, utx.domain, utx.chain_id, &msg)
                .unwrap();
            let signed = SignedTx {
                tx: utx,
                auth: TxAuthProof::OtsHash {
                    sender_pubkey: pk_a.clone(),
                    sig,
                },
            };
            hex_encode(&signed.to_bytes())
        };
        let stx1 = make_stx(0, 1);
        let stx2 = make_stx(1, 2);

        let seal_k = BlockSealKey::generate();
        let mut blk1_poisoned = P2pBlock::seal_with_signed_txs(
            1,
            0,
            &[0u8; 16],
            now_secs(),
            vec![],
            vec![stx1],
            &seal_k,
        );
        // Attacker mutates `block_tag_hex` to an arbitrary poison value!
        blk1_poisoned.block_tag_hex = "deadbeefdeadbeefdeadbeefdeadbeef".to_string();
        let hdr1;
        let qc1;
        {
            let node = P2pNode::bind_hardened(
                P2pNodeConfig {
                    node_id: 10,
                    bind_addr: "127.0.0.1:0".into(),
                    advertise_addr: "127.0.0.1:0".into(),
                    seeds: vec![],
                    gossip_interval_ms: 5_000,
                    cluster_seal_key: Some(seal_k.clone()),
                },
                pubkeys.clone(),
            )
            .unwrap();
            node.enable_persistence(dir_r11.clone()).unwrap();
            {
                let st_arc = node.state();
                let mut st = st_arc.lock().unwrap();
                st.address_balances.insert(sender_addr, 100_000);
                let (sr1, nr1, cs1, tb1) = st
                    .preview_qc_post_state_commitments(&blk1_poisoned)
                    .unwrap();
                hdr1 = BlockHeader {
                    shard_id: 0,
                    height: 1,
                    epoch: 0,
                    view: 1,
                    proposer_id: 0,
                    timestamp_secs: blk1_poisoned.timestamp_secs,
                    prev_header_hash: [0u8; 32],
                    state_root: sr1,
                    tx_root: blk1_poisoned.compute_tx_root(),
                    nullifier_root: nr1,
                    validator_set_root: [0x33; 32],
                    total_minted: cs1 + tb1,
                    total_burned: tb1,
                    circulating_supply: cs1,
                };
                let msg1 = hdr1.vote_sign_bytes(VotePhase::Commit);
                qc1 = QuorumCertificate {
                    height: 1,
                    view: 1,
                    phase: VotePhase::Commit,
                    header_hash: hdr1.header_hash(),
                    signatures: (0..3).map(|i| vkeys[i].sign_message(&msg1)).collect(),
                };
                assert!(
                    st.certify_and_accept_qc_block(blk1_poisoned.clone(), hdr1.clone(), qc1.clone())
                        .expect("C-02: poisoned block_tag_hex must normalize to header_hash[0..16]")
                );
                assert_eq!(
                    hex_encode(&st.tip_tag),
                    hex_encode(&hdr1.header_hash()[0..16]),
                    "C-02: tip_tag must be deterministically derived from QC-authenticated header_hash"
                );
            }
            node.stop();
        }

        // Restart node from disk: verify H-04 persisted `qc_headers` and `checkpoint_supply`!
        {
            let node_restarted = P2pNode::bind_hardened(
                P2pNodeConfig {
                    node_id: 10,
                    bind_addr: "127.0.0.1:0".into(),
                    advertise_addr: "127.0.0.1:0".into(),
                    seeds: vec![],
                    gossip_interval_ms: 5_000,
                    cluster_seal_key: Some(seal_k.clone()),
                },
                pubkeys.clone(),
            )
            .unwrap();
            node_restarted.enable_persistence(dir_r11.clone()).unwrap();
            node_restarted.start_server().unwrap();
            let addr = node_restarted.local_addr().to_string();

            // H-04: GET /p2p/blocks_qc MUST serve persisted height-1 QC bundle after restart!
            let (st_qc, body_qc) = http_get(&addr, "/p2p/blocks_qc?from=1&limit=10").unwrap();
            assert_eq!(st_qc, 200);
            assert!(
                body_qc.contains("\"header_hex\"") && body_qc.contains("\"qc_hex\""),
                "H-04: GET /p2p/blocks_qc must serve persisted pre-restart QC bundles: {body_qc}"
            );

            // H-01 / H-25: Complete Boot Catch-Up Barrier on restarted QC bridge using
            // peer-verified QC1 + live boot_nonce-bound HashOtsBootStatusAcks!
            {
                let st_arc = node_restarted.state();
                let mut st = st_arc.lock().unwrap();
                let active: BTreeSet<u64> = (0..4).collect();
                let excluded = BTreeSet::new();
                let chain_id = st.chain_id;
                let P2pNodeState {
                    durable_kernel,
                    validator_auth_registry,
                    ..
                } = &mut *st;
                let dk = durable_kernel.as_mut().unwrap();
                let boot_acks: Vec<crate::storage::HashOtsBootStatusAck> = vkeys[0..3]
                    .iter()
                    .map(|k| {
                        crate::storage::HashOtsBootStatusAck::sign(
                            k,
                            chain_id,
                            dk.boot_nonce(),
                            hdr1.height,
                            hdr1.header_hash(),
                            false,
                        )
                    })
                    .collect();
                dk.complete_boot_sync_with_verified_qc(
                    &hdr1,
                    &qc1,
                    &boot_acks,
                    4,
                    Some(&active),
                    &excluded,
                    validator_auth_registry,
                )
                .unwrap();
            }

            // H-04: A cartel attempting to inflate total_minted across the restart boundary at
            // height 2 (epoch 0 -> epoch 0, total_minted 1_000_000 -> 1_000_000 + 999_999_999_999)
            // MUST be rejected by restored `checkpoint_supply`!
            let blk2 = P2pBlock::seal_with_signed_txs(
                2,
                0,
                &[0xAAu8; 16], // even arbitrary prev_tag_hex works cleanly with C-02!
                now_secs(),
                vec![],
                vec![stx2],
                &seal_k,
            );
            let bad_inflated_hdr2 = BlockHeader {
                shard_id: 0,
                height: 2,
                epoch: 0,
                view: 2,
                proposer_id: 0,
                timestamp_secs: blk2.timestamp_secs,
                prev_header_hash: hdr1.header_hash(),
                state_root: [0x44; 32],
                tx_root: blk2.compute_tx_root(),
                nullifier_root: [0x55; 32],
                validator_set_root: [0x33; 32],
                total_minted: 1_000_000 + 500_000_000_000_000,
                total_burned: 0,
                circulating_supply: 1_000_000 + 500_000_000_000_000,
            };
            let bad_msg2 = bad_inflated_hdr2.vote_sign_bytes(VotePhase::Commit);
            let bad_qc2 = QuorumCertificate {
                height: 2,
                view: 2,
                phase: VotePhase::Commit,
                header_hash: bad_inflated_hdr2.header_hash(),
                signatures: (0..3).map(|i| vkeys[i].sign_message(&bad_msg2)).collect(),
            };
            assert!(
                node_restarted
                    .state()
                    .lock()
                    .unwrap()
                    .certify_and_accept_qc_block(blk2.clone(), bad_inflated_hdr2, bad_qc2)
                    .is_err(),
                "H-04: restored checkpoint_supply must reject supply inflation across restart boundary"
            );

            // Valid honest height-2 QC block MUST succeed cleanly even after height-1 had poisoned block_tag_hex!
            let (sr2, nr2, cs2, tb2) = node_restarted
                .state()
                .lock()
                .unwrap()
                .preview_qc_post_state_commitments(&blk2)
                .unwrap();
            let good_hdr2 = BlockHeader {
                shard_id: 0,
                height: 2,
                epoch: 0,
                view: 2,
                proposer_id: 0,
                timestamp_secs: blk2.timestamp_secs,
                prev_header_hash: hdr1.header_hash(),
                state_root: sr2,
                tx_root: blk2.compute_tx_root(),
                nullifier_root: nr2,
                validator_set_root: [0x33; 32],
                total_minted: cs2 + tb2,
                total_burned: tb2,
                circulating_supply: cs2,
            };
            let good_msg2 = good_hdr2.vote_sign_bytes(VotePhase::Commit);
            let good_qc2 = QuorumCertificate {
                height: 2,
                view: 2,
                phase: VotePhase::Commit,
                header_hash: good_hdr2.header_hash(),
                signatures: (0..3).map(|i| vkeys[i].sign_message(&good_msg2)).collect(),
            };
            assert!(
                node_restarted
                    .state()
                    .lock()
                    .unwrap()
                    .certify_and_accept_qc_block(blk2, good_hdr2, good_qc2)
                    .expect("C-02: honest height-2 QC block must succeed cleanly after height-1 tag normalization")
            );
            node_restarted.stop();
        }
        let _ = fs::remove_dir_all(&dir_r11);

        // 4. L-01: 0.0.0.0/8 (including 0.0.0.1 and 0.255.255.254) MUST be SSRF-blocked!
        assert!(is_ssrf_blocked_ip(IpAddr::V4(Ipv4Addr::new(0, 0, 0, 1))));
        assert!(is_ssrf_blocked_ip(IpAddr::V4(Ipv4Addr::new(0, 255, 255, 254))));

        // 5. H-05: Flooding unsolicited DNS announces MUST cap dns_jobs budget and NEVER touch
        //    priority_dialback_jobs!
        let gq = GossipQueue::new();
        for i in 0..32u64 {
            gq.push_dns_announce(PeerInfo {
                node_id: i,
                addr: format!("tarpit-{i}.nonexistent.invalid:8080"),
                height: 0,
                pop_score: 0,
                qber: 0.0,
                healthy: false,
                last_seen_secs: now_secs(),
            });
        }
        assert!(
            gq.dns_jobs.lock().unwrap().0.len() <= MAX_DNS_ANNOUNCE_PER_MINUTE,
            "H-05: unsolicited DNS announce queue must enforce global per-minute budget"
        );
        gq.push_priority_dialback("198.51.100.1:8080".to_string());
        assert_eq!(
            gq.priority_dialback_jobs.lock().unwrap().0.len(),
            1,
            "H-05: priority seed/outbound dialback queue must remain completely isolated from DNS flood"
        );
    }

    #[test]
    fn test_r12_p2p_node_h08_h09_h10_m03_m04_l01_regressions() {
        use crate::ots_sig::{OtsMerkleTree, OtsSecretSeed};
        use crate::safety_finality::{BlockHeader, HashOtsValidatorKey, QuorumCertificate, VotePhase};
        use crate::uss_it::{UssParams, UssSigningSlot};

        // 1. H-08: Unauthenticated POST /p2p/announce NEVER inserts unreachable tarpit peers into
        //    active `state.peers` or `peers.json`, and `CatchUpSync` is isolated from `BroadcastBlock`.
        let dir_r12 = std::env::temp_dir().join(format!(
            "vrnm_r12_p2p_node_{}_{}",
            std::process::id(),
            random_field_elem() as u64
        ));
        let _ = fs::remove_dir_all(&dir_r12);
        let vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|id| HashOtsValidatorKey::from_seed_with_height(id, [0x70 + id as u8; 32], 5))
            .collect();
        let pks: Vec<HashOtsPublicKey> = vkeys.iter().map(|k| k.public_key()).collect();
        let seal_key = BlockSealKey::generate();
        let node = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 10,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: String::new(),
                seeds: Vec::new(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(seal_key.clone()),
            },
            pks.clone(),
        )
        .unwrap();
        node.enable_persistence(dir_r12.clone()).unwrap();
        node.start_server().unwrap();
        let addr = node.local_addr().to_string();

        let (st_ann, _) = http_post_json(
            &addr,
            "/p2p/announce",
            r#"{"node_id":55,"addr":"198.51.100.55:9999","healthy":true}"#,
        )
        .unwrap();
        assert_eq!(st_ann, 200);
        {
            let g = node.state();
            let guard = g.lock().unwrap();
            assert!(
                !guard.peers.contains_key("198.51.100.55:9999"),
                "H-08: unverified POST /p2p/announce must NOT enter active self.peers"
            );
            guard.try_persist_peers_json().unwrap();
            let peers_raw = fs::read(dir_r12.join("peers.json")).unwrap();
            let dec = guard
                .decode_mac_envelope(b"VRNM_P2P_PEERS_V2", &peers_raw, "peers.json")
                .unwrap();
            assert!(
                !dec.contains("198.51.100.55:9999"),
                "H-08: unverified peer must NEVER be persisted to peers.json"
            );
        }

        // 2. H-09: Multi-IP admission rejects when ANY resolved IP is banned, and
        //    `record_peer_offense_with_connected_ip` attributes strikes to actual connected IP,
        //    NOT decoy pinned IP!
        {
            let g = node.state();
            let mut guard = g.lock().unwrap();
            let decoy_ip: IpAddr = "198.51.100.10".parse().unwrap();
            let attacker_ip: IpAddr = "203.0.113.66".parse().unwrap();
            guard
                .peer_resolved_ips
                .insert("evil.example:8080".to_string(), decoy_ip);
            guard.record_peer_offense_with_connected_ip(
                "evil.example:8080",
                Some(attacker_ip),
                BanReason::Equivocation,
            );
            assert!(
                guard
                    .ban_manager
                    .is_banned_with_ip("other.example:8080", Some(attacker_ip), now_secs()),
                "H-09: actual connected attacker IP must be banned"
            );
            assert!(
                !guard
                    .ban_manager
                    .is_banned_with_ip("honest.example:8080", Some(decoy_ip), now_secs()),
                "H-09: innocent decoy record #1 IP must NOT be framed/banned"
            );
            // Multi-IP admission containing a banned secondary IP MUST be rejected!
            let multi_res = guard.register_unverified_announce_candidate(
                PeerInfo {
                    node_id: 99,
                    addr: "multi.example:8080".to_string(),
                    height: 0,
                    pop_score: 0,
                    qber: 0.0,
                    last_seen_secs: now_secs(),
                    healthy: false,
                },
                &[decoy_ip, attacker_ip],
            );
            assert!(
                multi_res.is_err(),
                "H-09: DNS peer resolving to any banned IP must be rejected at admission"
            );
        }

        // 3. H-10: Zero-balance throwaway account MUST be rejected with HTTP 402 on POST /uss/share!
        {
            let verifier_x = node.state().lock().unwrap().uss_verifier_store.verifier_x();
            let verifier_idx = (verifier_x - 1) as usize;
            let chain_id = node.state().lock().unwrap().chain_id;
            let seed = OtsSecretSeed::from_master_seed(&[0xEE; 32]);
            let tree = OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), 4).unwrap();
            let acct = tree.address();
            let pk = tree.public_key();
            let params = UssParams::full_dishonest_majority((verifier_x as usize).max(4)).unwrap();
            let slot = UssSigningSlot::generate(0, params).unwrap();
            let share_bytes = slot.derive_verifier_share(verifier_idx).unwrap().to_bytes();
            let enroll_msg = uss_share_enrollment_message(verifier_x, &share_bytes);
            let sig = tree
                .sign_leaf_raw(
                    &seed,
                    0,
                    crate::ots_sig::TxDomain::KeyRotate,
                    chain_id,
                    &enroll_msg,
                )
                .unwrap();
            let body = format!(
                "{{\"account_hex\":\"{}\",\"share_hex\":\"{}\",\"owner_pubkey_hex\":\"{}\",\"owner_sig_hex\":\"{}\"}}",
                acct.to_hex(),
                hex_encode(&share_bytes),
                hex_encode(&pk.to_bytes()),
                hex_encode(&sig.to_bytes()),
            );
            let (st_unfunded, _) = http_post_json(&addr, "/uss/share", &body).unwrap();
            assert_eq!(
                st_unfunded, 402,
                "H-10: zero-balance throwaway account must be rejected from POST /uss/share"
            );
            assert_eq!(
                node.state().lock().unwrap().uss_enrolled_accounts.len(),
                0,
                "H-10: unfunded account must not consume global USS enrollment capacity"
            );
        }

        // 4. M-03 & M-04: Accept QC block height 1, verify duplicate replay short-circuits
        //    without mutating disk (M-04), and verify committee reload + restart restore
        //    `finality_guard.locked_header(1)` (M-03)!
        let blk1 = {
            let g = node.state();
            let mut guard = g.lock().unwrap();
            let chain_id = guard.chain_id;
            let net = if chain_id == Network::Mainnet.chain_id() {
                Network::Mainnet
            } else {
                Network::Testnet
            };
            let seed_m = OtsSecretSeed::from_master_seed(&[0x5A; 32]);
            let tree_m = OtsMerkleTree::from_seed(&seed_m, seed_m.derive_pub_seed(), 4).unwrap();
            let sender_m = tree_m.address();
            let recip_m = VernamAddress::from_bytes([0x6B; 32]);
            guard.address_balances.insert(sender_m, 100_000);
            let fee = crate::tokenomics::DEFAULT_EXPRESS_FEE;
            let utx = crate::ots_sig::UnsignedTx::express(net, sender_m, recip_m, 1_000, fee, 0, 100);
            let sig = tree_m
                .sign_leaf_raw(
                    &seed_m,
                    0,
                    utx.domain,
                    utx.chain_id,
                    &utx.canonical_signing_bytes(),
                )
                .unwrap();
            let signed = SignedTx {
                tx: utx,
                auth: crate::ots_sig::TxAuthProof::OtsHash {
                    sender_pubkey: tree_m.public_key(),
                    sig,
                },
            };
            P2pBlock::seal_with_signed_txs(
                1,
                0,
                &[0u8; 16],
                1_700_000_001,
                Vec::new(),
                vec![hex_encode(&signed.to_bytes())],
                &seal_key,
            )
        };
        let (sr1, nr1, cs1, tb1) = node
            .state()
            .lock()
            .unwrap()
            .preview_qc_post_state_commitments(&blk1)
            .unwrap();
        let hdr1 = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 0,
            view: 1,
            proposer_id: 0,
            prev_header_hash: [0u8; 32],
            tx_root: blk1.compute_tx_root(),
            state_root: sr1,
            validator_set_root: [0x22u8; 32],
            nullifier_root: nr1,
            total_minted: cs1 + tb1,
            total_burned: tb1,
            circulating_supply: cs1,
            timestamp_secs: 1_700_000_001,
        };
        let msg1 = hdr1.vote_sign_bytes(VotePhase::Commit);
        let qc1 = QuorumCertificate {
            height: 1,
            view: 1,
            phase: VotePhase::Commit,
            header_hash: hdr1.header_hash(),
            signatures: (0..3).map(|i| vkeys[i].sign_message(&msg1)).collect(),
        };
        {
            let g = node.state();
            let mut guard = g.lock().unwrap();
            assert!(
                guard
                    .certify_and_accept_qc_block(blk1.clone(), hdr1.clone(), qc1.clone())
                    .unwrap()
            );
            // M-04: Duplicate replay returns Ok(false) immediately!
            assert!(
                !guard
                    .certify_and_accept_qc_block(blk1, hdr1.clone(), qc1)
                    .unwrap()
            );
            // M-03: Reloading validator pubkeys MUST preserve locked_header(1)!
            guard.set_validator_pubkeys(pks.clone()).unwrap();
            assert!(
                guard.finality_guard.locked_header(1).is_some(),
                "M-03: set_validator_pubkeys must restore locked_headers from qc_headers"
            );
        }
        node.stop();
        drop(node);

        // M-03: Reopen from disk and confirm `locked_header(1)` is restored after restart!
        {
            let node2 = P2pNode::bind_hardened(
                P2pNodeConfig {
                    node_id: 10,
                    bind_addr: "127.0.0.1:0".into(),
                    advertise_addr: String::new(),
                    seeds: Vec::new(),
                    gossip_interval_ms: 5_000,
                    cluster_seal_key: Some(seal_key),
                },
                pks,
            )
            .unwrap();
            node2.enable_persistence(dir_r12.clone()).unwrap();
            assert!(
                node2
                    .state()
                    .lock()
                    .unwrap()
                    .finality_guard
                    .locked_header(1)
                    .is_some(),
                "M-03: post-restart load_address_state_bytes must restore locked_headers"
            );
            node2.stop();
        }

        // 5. L-01: Reject world-readable 0644 and symlinked BlockSealKey keyfiles on Unix!
        #[cfg(unix)]
        {
            let kpath = dir_r12.join("test_seal_l01.key");
            let k = BlockSealKey::generate();
            write_seal_keyfile_atomic(&kpath, &k).unwrap();
            fs::set_permissions(&kpath, fs::Permissions::from_mode(0o644)).unwrap();
            assert!(
                read_seal_keyfile_strict_0600(&kpath).is_err(),
                "L-01: world-readable 0644 seal.key must be rejected"
            );
            fs::set_permissions(&kpath, fs::Permissions::from_mode(0o600)).unwrap();
            let sym_kpath = dir_r12.join("sym_seal_l01.key");
            std::os::unix::fs::symlink(&kpath, &sym_kpath).unwrap();
            assert!(
                read_seal_keyfile_strict_0600(&sym_kpath).is_err(),
                "L-01: symlinked seal.key must be rejected via O_NOFOLLOW"
            );
        }

        let _ = fs::remove_dir_all(&dir_r12);
    }

    #[test]
    fn test_r14_p2p_node_h16_h17_h18_h19_h20_h21_m11_m12_m13_l10_l11_regressions() {
        use crate::safety_finality::{BlockHeader, EquivocationProof, HashOtsValidatorKey, QuorumCertificate, VotePhase};

        // 1. L-10: JsonParser rejects duplicate keys and leading '+' in \uXXXX escapes.
        assert!(
            parse_json(r#"{"a":1,"a":2}"#).is_err(),
            "L-10: duplicate JSON object keys must be rejected"
        );
        assert!(
            parse_json(r#"{"k":"\u+041"}"#).is_err(),
            "L-10: leading '+' in \\uXXXX escape must be rejected"
        );
        assert!(parse_json(r#"{"k":"\u0041"}"#).is_ok());

        // 2. M-12: SSRF blocklist blocks AWS IPv6 IMDS, Alibaba IMDS, IPv6 transition/tunneling
        //    prefixes (NAT64, IPv4-compatible, 6to4, Teredo, site-local), and reserved IPv4 ranges.
        for addr in [
            "fd00:ec2::254",
            "100.100.100.200",
            "64:ff9b::169.254.169.254",
            "64:ff9b:1::10.0.0.1",
            "::169.254.169.254",
            "2002:7f00:0001::1",
            "2001:0000:4136:e378:8000:63bf:3fff:fdd2",
            "fec0::1",
            "192.0.0.1",
            "198.18.0.1",
            "240.0.0.1",
        ] {
            let ip: IpAddr = addr.parse().unwrap();
            assert!(
                is_ssrf_blocked_ip_with_policy(ip, false),
                "M-12: {addr} must be unconditionally blocked by SSRF policy"
            );
            assert!(
                is_ssrf_blocked_ip_with_policy(ip, true),
                "M-12: {addr} must be blocked in hardened SSRF policy"
            );
        }
        // Normal public IPv6 (e.g. 2001:4860::1, NOT Teredo 2001:0000::/32) and devnet loopback stay allowed!
        assert!(!is_ssrf_blocked_ip_with_policy("2001:4860::1".parse().unwrap(), true));
        assert!(!is_ssrf_blocked_ip_with_policy("::1".parse().unwrap(), false));
        assert!(is_ssrf_blocked_ip_with_policy("::1".parse().unwrap(), true));

        // 3. H-16: `parse_peers_json` is strictly capped at `MAX_PEERS` (64).
        let mut huge_peers = String::from("[");
        for i in 0..200u32 {
            if i > 0 {
                huge_peers.push(',');
            }
            huge_peers.push_str(&format!(
                "{{\"node_id\":{i},\"addr\":\"198.51.100.{}:{}\",\"healthy\":true}}",
                (i % 250) + 1,
                9000 + i
            ));
        }
        huge_peers.push(']');
        let parsed = parse_peers_json(&huge_peers).unwrap();
        assert_eq!(
            parsed.len(),
            MAX_PEERS,
            "H-16: parse_peers_json must cap gossip peer lists at MAX_PEERS"
        );

        // 4. H-17: Unbounded `peer_resolved_ips` leak defeated on `new_table` eviction!
        let mut vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|id| HashOtsValidatorKey::from_seed_with_height(id, [0x90 + id as u8; 32], 5))
            .collect();
        let pks: Vec<HashOtsPublicKey> = vkeys.iter().map(|k| k.public_key()).collect();
        let mut st = P2pNodeState::new_with_mode(
            P2pNodeConfig {
                node_id: 99,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:19999".into(),
                seeds: Vec::new(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(BlockSealKey::generate()),
            },
            "127.0.0.1:19999".parse().unwrap(),
            true,
        )
        .unwrap();
        st.set_validator_pubkeys(pks.clone()).unwrap();
        for i in 0..600u32 {
            let a = (i / 200) + 1;
            let b = (i % 200) + 1;
            let ip: IpAddr = format!("198.{a}.{b}.1").parse().unwrap();
            let _ = st.register_unverified_announce_candidate(
                PeerInfo {
                    node_id: i as u64,
                    addr: format!("{ip}:9000"),
                    height: 0,
                    pop_score: 0,
                    qber: 0.0,
                    last_seen_secs: now_secs(),
                    healthy: false,
                },
                &[ip],
            );
        }
        assert!(
            st.peer_resolved_ips.len() <= 260,
            "H-17: peer_resolved_ips must stay bounded by new_table capacity (got {})",
            st.peer_resolved_ips.len()
        );

        // 5. L-11 & M-13: `record_peer_offense_with_connected_ip` passes `effective_ip` into
        //    mesh eviction (evicting alias at drifted IP!) and `apply_remote_block_inner` checks
        //    `is_banned_with_ip` using `peer_resolved_ips`!
        let drifted_ip: IpAddr = "203.0.113.88".parse().unwrap();
        let _ = st.register_unverified_announce_candidate(
            PeerInfo {
                node_id: 777,
                addr: "alias-b.example:8080".to_string(),
                height: 0,
                pop_score: 0,
                qber: 0.0,
                last_seen_secs: now_secs(),
                healthy: false,
            },
            &[drifted_ip],
        );
        assert!(st.mesh_peers.contains_addr("alias-b.example:8080"));
        st.record_peer_offense_with_connected_ip(
            "alias-a.example:8080",
            Some(drifted_ip),
            BanReason::Equivocation,
        );
        assert!(
            !st.mesh_peers.contains_addr("alias-b.example:8080"),
            "L-11: banning alias-a at drifted_ip must evict alias-b at the same IP from mesh_peers"
        );
        let dummy_blk = P2pBlock::seal(1, 0, &[0u8; 16], now_secs(), Vec::new(), st.seal_key());
        // Check M-13 ban check in devnet state where requires_bft_qc is false so ban check runs directly.
        let mut dev_st = P2pNodeState::new_with_mode(
            P2pNodeConfig {
                node_id: 1,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: "127.0.0.1:19998".into(),
                seeds: Vec::new(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(BlockSealKey::generate()),
            },
            "127.0.0.1:19998".parse().unwrap(),
            false,
        )
        .unwrap();
        dev_st.peers.insert(
            "alias-b.example:8080".to_string(),
            PeerInfo {
                node_id: 777,
                addr: "alias-b.example:8080".to_string(),
                height: 0,
                pop_score: 0,
                qber: 0.0,
                last_seen_secs: now_secs(),
                healthy: true,
            },
        );
        dev_st
            .peer_resolved_ips
            .insert("alias-b.example:8080".to_string(), drifted_ip);
        dev_st.record_peer_offense_with_connected_ip(
            "alias-a.example:8080",
            Some(drifted_ip),
            BanReason::Equivocation,
        );
        let ban_err = dev_st
            .apply_remote_block_with_peer_auth(dummy_blk, Some("alias-b.example:8080"), None)
            .unwrap_err();
        assert!(
            matches!(ban_err, TxReject::Forbidden(ref m) if m.contains("banned")),
            "M-13: apply_remote_block_inner must reject alias resolving to banned IP, got {ban_err:?}"
        );

        // 6. H-18 & H-19: Crash-consistent QC staging/rollback + frozen node NEVER self-bans honest
        //    peers in `certify_and_accept_qc_block`!
        let dir_h18 = std::env::temp_dir().join(format!(
            "vrnm_r14_h18_h19_{}_{}",
            std::process::id(),
            random_field_elem() as u64
        ));
        let _ = fs::remove_dir_all(&dir_h18);
        let seal_h18 = BlockSealKey::generate();
        let (addr_h18, node_h18_pk) = (dir_h18.clone(), pks.clone());
        {
            let mut st_h18 = P2pNodeState::new_with_mode(
                P2pNodeConfig {
                    node_id: 0, // Matches block.proposer_id == 0!
                    bind_addr: "127.0.0.1:0".into(),
                    advertise_addr: "127.0.0.1:19997".into(),
                    seeds: Vec::new(),
                    gossip_interval_ms: 5_000,
                    cluster_seal_key: Some(seal_h18.clone()),
                },
                "127.0.0.1:19997".parse().unwrap(),
                true,
            )
            .unwrap();
            st_h18.set_validator_pubkeys(node_h18_pk.clone()).unwrap();
            st_h18.enable_persistence(addr_h18.clone()).unwrap();

            // Build a valid QC block 1 with proposer_id == 0 (same as node_id!)
            use crate::ots_sig::{OtsMerkleTree, OtsSecretSeed, UnsignedTx};
            let seed_s = OtsSecretSeed::from_master_seed(&[0x33u8; 32]);
            let tree_s = OtsMerkleTree::from_seed(&seed_s, seed_s.derive_pub_seed(), 4).unwrap();
            let recip = VernamAddress::from_bytes([0x44u8; 32]);
            st_h18.address_balances.insert(tree_s.address(), 100_000);
            let utx = UnsignedTx::express(
                Network::Testnet,
                tree_s.address(),
                recip,
                1_000,
                DEFAULT_EXPRESS_FEE,
                0,
                100,
            );
            let s_sig = tree_s
                .sign_leaf_raw(
                    &seed_s,
                    0,
                    TxDomain::Express,
                    st_h18.chain_id,
                    &utx.canonical_signing_bytes_for_tier(AuthTier::OtsHash),
                )
                .unwrap();
            let signed_tx = SignedTx {
                tx: utx,
                auth: TxAuthProof::OtsHash {
                    sender_pubkey: tree_s.public_key(),
                    sig: s_sig,
                },
            };
            let blk1 = P2pBlock::seal_with_signed_txs(
                1,
                0,
                &[0u8; 16],
                now_secs(),
                Vec::new(),
                vec![hex_encode(&signed_tx.to_bytes())],
                &seal_h18,
            );
            let (sr1, nr1, cs1, tb1) = st_h18.preview_qc_post_state_commitments(&blk1).unwrap();
            let hdr1 = BlockHeader {
                shard_id: 0,
                height: 1,
                epoch: 0,
                view: 1,
                proposer_id: 0,
                prev_header_hash: [0u8; 32],
                tx_root: blk1.compute_tx_root(),
                state_root: sr1,
                validator_set_root: [0x22u8; 32],
                nullifier_root: nr1,
                total_minted: cs1 + tb1,
                total_burned: tb1,
                circulating_supply: cs1,
                timestamp_secs: blk1.timestamp_secs,
            };
            let msg1 = hdr1.vote_sign_bytes(VotePhase::Commit);
            let sigs1: Vec<_> = vkeys[0..3].iter_mut().map(|k| k.sign_message(&msg1)).collect();
            let qc1 = QuorumCertificate {
                height: 1,
                view: 1,
                phase: VotePhase::Commit,
                header_hash: hdr1.header_hash(),
                signatures: sigs1,
            };
            assert!(st_h18.certify_and_accept_qc_block(blk1, hdr1, qc1).unwrap());

            // H-19: Freeze node and attempt certifying height 2 -> MUST return "local safety freeze active"
            // (NOT "QC finality verification failed" which previously triggered Pass 3 self-ban!).
            st_h18
                .finality_guard
                .restore_safety_freeze([0u64, 1u64], Some("H-19 test freeze".into()), true);
            let blk2 = P2pBlock::seal(2, 0, &st_h18.tip_tag, now_secs(), Vec::new(), &seal_h18);
            let hdr2 = BlockHeader {
                shard_id: 0,
                height: 2,
                epoch: 0,
                view: 2,
                proposer_id: 0,
                prev_header_hash: st_h18.qc_headers.get(&1).unwrap().0.header_hash(),
                tx_root: blk2.compute_tx_root(),
                state_root: [0x22u8; 32],
                validator_set_root: [0x22u8; 32],
                nullifier_root: [0u8; 32],
                total_minted: 100_000,
                total_burned: 0,
                circulating_supply: 100_000,
                timestamp_secs: blk2.timestamp_secs,
            };
            let qc2 = QuorumCertificate {
                height: 2,
                view: 2,
                phase: VotePhase::Commit,
                header_hash: hdr2.header_hash(),
                signatures: Vec::new(),
            };
            let freeze_err = st_h18.certify_and_accept_qc_block(blk2, hdr2, qc2).unwrap_err();
            assert!(
                freeze_err.contains("local safety freeze active"),
                "H-19: frozen node must return distinct local-freeze error, got: {freeze_err}"
            );
        }
        // Reopen from disk: height 1 MUST reload cleanly even though block.proposer_id == node_id (H-18)!
        {
            let mut reopened = P2pNodeState::new_with_mode(
                P2pNodeConfig {
                    node_id: 0,
                    bind_addr: "127.0.0.1:0".into(),
                    advertise_addr: "127.0.0.1:19997".into(),
                    seeds: Vec::new(),
                    gossip_interval_ms: 5_000,
                    cluster_seal_key: Some(seal_h18),
                },
                "127.0.0.1:19997".parse().unwrap(),
                true,
            )
            .unwrap();
            reopened.set_validator_pubkeys(node_h18_pk).unwrap();
            reopened.enable_persistence(addr_h18.clone()).unwrap();
            assert_eq!(reopened.height, 1);
            assert!(reopened.qc_headers.contains_key(&1));
            assert!(reopened.finality_guard.locked_header(1).is_some());
        }
        let _ = fs::remove_dir_all(&dir_h18);

        // 7. H-20 & M-11: Permissionless hardened `/p2p/handshake` succeeds via ValidatorTransportCert
        //    (populating `verified_peer_validators` so `POST /p2p/fraud` bans equivocator peer!),
        //    AND HTTP server enforces Host DNS-rebinding check, duplicate security header rejection,
        //    and full browser security response headers!
        let vk_peer = HashOtsValidatorKey::from_seed_with_height(2, [0xA2u8; 32], 5);
        let mut pks_h20: Vec<HashOtsPublicKey> = (0..4u64)
            .map(|id| {
                if id == 2 {
                    vk_peer.public_key()
                } else {
                    HashOtsValidatorKey::from_seed_with_height(id, [0xA0 + id as u8; 32], 5)
                        .public_key()
                }
            })
            .collect();
        let peer_node = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 2,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: String::new(),
                seeds: Vec::new(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(BlockSealKey::generate()),
            },
            pks_h20.clone(),
        )
        .unwrap();
        // Install local validator key on peer_node (certifies non-consensus transport tree ONCE!).
        // Build a second handle from the same seed so our test can also sign an EquivocationProof
        // for V2 on distinct leaves after the cert leaf!
        let vk_peer_for_node = HashOtsValidatorKey::from_seed_with_height(2, [0xA2u8; 32], 5);
        peer_node.set_local_validator_key(vk_peer_for_node);
        // Advance vk_peer past leaf 0 (used for transport cert) so equivocation sigs use leaves 1 & 2.
        let _ = vk_peer.sign_message(b"skip-leaf-0");
        peer_node.start_server().unwrap();
        let peer_addr = peer_node.local_addr().to_string();

        // M-11: Verify Host DNS-rebinding rejection (403), duplicate Host rejection (400), and
        // defensive response headers (CSP, X-Frame-Options, Referrer-Policy, Cache-Control)!
        {
            let mut s1 = TcpStream::connect(&peer_addr).unwrap();
            s1.write_all(b"GET /health HTTP/1.1\r\nHost: evil-rebind.attacker\r\n\r\n")
                .unwrap();
            let mut out1 = String::new();
            let _ = s1.read_to_string(&mut out1);
            assert!(
                out1.starts_with("HTTP/1.1 403"),
                "M-11: disallowed Host header must return 403 Forbidden: {out1}"
            );

            let mut s2 = TcpStream::connect(&peer_addr).unwrap();
            s2.write_all(
                b"GET /health HTTP/1.1\r\nHost: 127.0.0.1\r\nHost: 127.0.0.1\r\n\r\n",
            )
            .unwrap();
            let mut out2 = String::new();
            let _ = s2.read_to_string(&mut out2);
            assert!(
                out2.starts_with("HTTP/1.1 400"),
                "M-11: duplicate Host header must return 400 Bad Request: {out2}"
            );

            let mut s3 = TcpStream::connect(&peer_addr).unwrap();
            s3.write_all(
                format!("GET /health HTTP/1.1\r\nHost: {peer_addr}\r\n\r\n").as_bytes(),
            )
            .unwrap();
            let mut out3 = String::new();
            let _ = s3.read_to_string(&mut out3);
            assert!(out3.starts_with("HTTP/1.1 200"), "valid Host must succeed: {out3}");
            assert!(out3.contains("X-Frame-Options: DENY"), "M-11: missing X-Frame-Options");
            assert!(out3.contains("Referrer-Policy: no-referrer"), "M-11: missing Referrer-Policy");
            assert!(out3.contains("Cache-Control: no-store"), "M-11: missing Cache-Control");
            assert!(out3.contains("Content-Security-Policy:"), "M-11: missing CSP");
        }

        // H-20: Dial `peer_addr` in hardened-policy handshake WITHOUT any pre-shared pairwise key!
        // Note: use a node with `allow_dev_faucet = true` ONLY to permit 127.0.0.1 loopback TCP
        // dialing while keeping `hardened_mode = true` (requiring cryptographic handshake!).
        let dialer = P2pNode::bind_hardened(
            P2pNodeConfig {
                node_id: 1,
                bind_addr: "127.0.0.1:0".into(),
                advertise_addr: String::new(),
                seeds: Vec::new(),
                gossip_interval_ms: 5_000,
                cluster_seal_key: Some(BlockSealKey::generate()),
            },
            pks_h20.drain(..).collect(),
        )
        .unwrap();
        {
            let arc = dialer.state();
            let mut g = arc.lock().unwrap();
            // Permit loopback 127.0.0.1 TCP connection in test while keeping hardened_mode = true!
            g.allow_dev_faucet = true;
            g.hardened_mode = true;
            // Ensure NO pairwise key exists for peer_addr!
            assert!(g.pairwise_peer_keys.is_empty());
        }
        perform_peer_handshake_dialback(&dialer.state(), &peer_addr);
        {
            let arc = dialer.state();
            let g = arc.lock().unwrap();
            assert_eq!(
                g.verified_peer_validators.get(&peer_addr).copied(),
                Some(2),
                "H-20: permissionless ValidatorTransportCert handshake must populate verified_peer_validators"
            );
            assert!(
                g.verified_handshake_peers.contains(&peer_addr),
                "H-20: permissionless ValidatorTransportCert handshake must mark peer verified"
            );
        }
        // Now submit a real cryptographic EquivocationProof for V2 to dialer's POST /p2p/fraud ->
        // MUST ban `peer_addr` automatically!
        let h_a = BlockHeader {
            shard_id: 0,
            height: 7,
            epoch: 0,
            view: 7,
            proposer_id: 2,
            prev_header_hash: [0x11u8; 32],
            tx_root: [0x33u8; 32],
            state_root: [0x22u8; 32],
            validator_set_root: [0x44u8; 32],
            nullifier_root: [0u8; 32],
            total_minted: 100,
            total_burned: 0,
            circulating_supply: 100,
            timestamp_secs: now_secs(),
        };
        let mut h_b = h_a.clone();
        h_b.state_root = [0x99u8; 32];
        let sig_a = vk_peer.sign_message(&h_a.vote_sign_bytes(VotePhase::Commit));
        let sig_b = vk_peer.sign_message(&h_b.vote_sign_bytes(VotePhase::Commit));
        let eq_proof = EquivocationProof {
            validator_id: 2,
            height: 7,
            view_a: 7,
            view_b: 7,
            phase: VotePhase::Commit,
            phase_b: None,
            sig_a,
            sig_b,
            header_a: h_a,
            header_b: h_b,
        };
        let fraud_req = HttpRequest {
            method: "POST".into(),
            path: "/p2p/fraud".into(),
            query: None,
            host: Some("127.0.0.1".into()),
            origin: None,
            sec_fetch_site: None,
            content_type: Some("application/json".into()),
            peer_addr_header: None,
            peer_mac_header: None,
            body: format!(
                "{{\"proof_hex\":\"{}\",\"peer_addr\":\"{}\"}}",
                hex_encode(&eq_proof.to_compact_bytes().unwrap()),
                peer_addr
            )
            .into_bytes(),
        };
        let fraud_resp = route_p2p_request(&dialer.state(), &dialer.gossip_queue, &fraud_req);
        assert_eq!(fraud_resp.status_code, 200, "H-20 fraud proof failed: {}", fraud_resp.body);
        assert!(
            dialer
                .state()
                .lock()
                .unwrap()
                .ban_manager
                .is_banned(&peer_addr, now_secs()),
            "H-20: POST /p2p/fraud MUST ban equivocating validator peer verified via ValidatorTransportCert"
        );

        peer_node.stop();
        dialer.stop();
    }

    #[test]
    fn test_r15_high1_high2_high3_low1_low2_p2p_security() {
        use crate::safety_finality::{
            BlockHeader, HashOtsValidatorKey, QuorumCertificate, ValidatorAuthRegistry, VotePhase,
        };

        // 1. HIGH-1: Certified ValidatorTransportIdentity MUST survive > 128 handshakes (auto-rotating
        //    sub-tree from root delegation tree) while burning ZERO additional consensus leaves!
        let mut vk = HashOtsValidatorKey::from_seed_with_height(0, [0xC1u8; 32], 5);
        let mut reg = ValidatorAuthRegistry::new();
        reg.register_public_key(vk.public_key());
        let rem_before = vk.remaining_signatures();
        let rid = derive_node_id(b"vernam-p2p-node", 0);
        let (mut ident, cert_leaf) =
            ValidatorTransportIdentity::new_certified(&mut vk, rid, "127.0.0.1:9001").unwrap();
        assert_eq!(cert_leaf, 0);
        assert_eq!(
            vk.remaining_signatures(),
            rem_before - 1,
            "HIGH-1: exactly 1 consensus leaf burned once at startup"
        );
        for i in 0..200u64 {
            let msg = format!("challenge-{i}");
            let (tpk, sig_opt, cert_bytes_opt) = ident.sign_handshake_challenge(2, msg.as_bytes());
            let sig = sig_opt.expect("HIGH-1: certified transport identity must NOT exhaust at 128");
            let cert_bytes = cert_bytes_opt.expect("cert must be present");
            let cert = ValidatorTransportCert::from_bytes(&cert_bytes).expect("VTC2 decode");
            assert_eq!(*cert.effective_transport_pubkey(), tpk);
            assert!(cert.verify(&reg), "VTC2 cert chain must verify at req {i}");
            let domain_msg = transport_handshake_sign_bytes(msg.as_bytes());
            verify_ots_signature(&tpk, TxDomain::P2pTx, 2, &domain_msg, &sig)
                .expect("handshake signature must verify past leaf 128");
        }
        assert_eq!(
            vk.remaining_signatures(),
            rem_before - 1,
            "HIGH-1: 200 handshakes must consume ZERO additional consensus leaves"
        );

        // 2. HIGH-2: Unsolicited `/p2p/announce` peers MUST route to `inbound` (never monopolizing
        //    the 12 `outbound` slots) and dead peers MUST be evicted from `outbound` on 3 failures!
        let mut cfg = P2pNodeConfig::default();
        cfg.node_id = 50;
        cfg.advertise_addr = "127.0.0.1:19050".into();
        cfg.seeds = vec!["127.0.0.1:19051".into()];
        let mut st = P2pNodeState::new(cfg, "127.0.0.1:19050".parse().unwrap()).unwrap();
        // Register 14 unsolicited /p2p/announce peers and verify they go to inbound, NOT outbound!
        for i in 0..14u16 {
            let addr = format!("127.0.0.1:{}", 20000 + i);
            let pinfo = PeerInfo {
                node_id: 1000 + i as u64,
                addr: addr.clone(),
                height: 1,
                pop_score: 0,
                qber: 0.0,
                last_seen_secs: now_secs(),
                healthy: false,
            };
            st.register_unverified_announce_candidate(pinfo.clone(), &[])
                .unwrap();
            let _ = st.upsert_peer(pinfo);
            st.set_peer_health(&addr, true);
        }
        assert_eq!(
            st.mesh_peers.outbound_count(),
            0,
            "HIGH-2: unsolicited /p2p/announce flood must NOT occupy any outbound slots"
        );
        // Add an explicit outbound peer, then trigger 3 unreachable failures -> must free outbound slot!
        let dead_addr = "127.0.0.1:21000";
        let _ = st.upsert_peer(PeerInfo {
            node_id: 2000,
            addr: dead_addr.into(),
            height: 1,
            pop_score: 0,
            qber: 0.0,
            last_seen_secs: now_secs(),
            healthy: false,
        });
        st.set_peer_health(dead_addr, true);
        assert_eq!(st.mesh_peers.outbound_count(), 1);
        for _ in 0..3 {
            st.record_peer_unreachable(dead_addr);
        }
        assert_eq!(
            st.mesh_peers.outbound_count(),
            0,
            "HIGH-2: dead evicted peer must be removed from mesh_peers.outbound"
        );

        // 3. HIGH-3 (same-view equivocation + diverging-branch fork QC) + LOW-2 (live committee rotation):
        let vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|id| HashOtsValidatorKey::from_seed_with_height(id, [0xD0 + id as u8; 32], 6))
            .collect();
        let seal_k = BlockSealKey::generate();
        let mut cfg_h3 = P2pNodeConfig::default();
        cfg_h3.node_id = 60;
        cfg_h3.advertise_addr = "127.0.0.1:19060".into();
        cfg_h3.cluster_seal_key = Some(seal_k.clone());
        let mut st_h3 = P2pNodeState::new(cfg_h3, "127.0.0.1:19060".parse().unwrap()).unwrap();
        st_h3
            .set_validator_pubkeys(vkeys.iter().map(|k| k.public_key()).collect())
            .unwrap();
        let sender_seed = OtsSecretSeed::generate_offline();
        let sender_tree = OtsMerkleTree::from_seed(&sender_seed, [0x77; 32], 4).unwrap();
        let sender_addr = sender_tree.public_key().address();
        let recip_addr = VernamAddress::from_bytes([0x88; 32]);
        st_h3.address_balances.insert(sender_addr, 100_000);

        let make_signed_tx_hex = |leaf: u32, nonce: u64, chain_id: u64| {
            let utx = crate::ots_sig::UnsignedTx::express(
                Network::Testnet,
                sender_addr,
                recip_addr,
                100,
                10_000,
                nonce,
                1_000,
            );
            let sig = sender_tree
                .sign_leaf_raw(
                    &sender_seed,
                    leaf,
                    TxDomain::Express,
                    chain_id,
                    &utx.canonical_signing_bytes_for_tier(AuthTier::OtsHash),
                )
                .unwrap();
            let stx = SignedTx {
                tx: utx,
                auth: TxAuthProof::OtsHash {
                    sender_pubkey: sender_tree.public_key(),
                    sig,
                },
            };
            hex_encode(&stx.to_bytes())
        };
        let tx1_hex = make_signed_tx_hex(0, 0, st_h3.chain_id);

        let make_blk = |height: u64,
                        prev_tag: [u8; 16],
                        prev_hdr: [u8; 32],
                        proposer: u64,
                        view: u64,
                        ts: u64,
                        stx_hex: String,
                        sr: [u8; 32],
                        nr: [u8; 32],
                        cs: u64,
                        tb: u64| {
            let blk = P2pBlock::seal_with_signed_txs(
                height,
                proposer,
                &prev_tag,
                ts,
                Vec::new(),
                vec![stx_hex],
                &seal_k,
            );
            let hdr = BlockHeader {
                shard_id: 0,
                height,
                epoch: 0,
                view,
                proposer_id: proposer,
                prev_header_hash: prev_hdr,
                tx_root: blk.compute_tx_root(),
                state_root: sr,
                validator_set_root: [0x11; 32],
                nullifier_root: nr,
                total_minted: cs + tb,
                total_burned: tb,
                circulating_supply: cs,
                timestamp_secs: ts,
            };
            let msg = hdr.vote_sign_bytes(VotePhase::Commit);
            let qc = QuorumCertificate {
                height,
                view,
                header_hash: hdr.header_hash(),
                phase: VotePhase::Commit,
                signatures: vkeys[0..3].iter().map(|k| k.sign_message(&msg)).collect(),
            };
            (blk, hdr, qc)
        };

        let blk1_preview = P2pBlock::seal_with_signed_txs(
            1,
            0,
            &[0u8; 16],
            1_700_000_001,
            Vec::new(),
            vec![tx1_hex.clone()],
            &seal_k,
        );
        let (sr1_h3, nr1_h3, cs1_h3, tb1_h3) = st_h3
            .preview_qc_post_state_commitments(&blk1_preview)
            .unwrap();
        let (blk1, hdr1, qc1) = make_blk(
            1,
            [0u8; 16],
            [0u8; 32],
            0,
            1,
            1_700_000_001,
            tx1_hex.clone(),
            sr1_h3,
            nr1_h3,
            cs1_h3,
            tb1_h3,
        );
        assert!(st_h3.certify_and_accept_qc_block(blk1, hdr1.clone(), qc1).unwrap());

        // HIGH-3(1): Same-view conflicting header with IDENTICAL `header_hash()` (same content,
        // different `proposer_id` & `timestamp_secs`!) MUST NOT be dropped as duplicate; it MUST
        // slash equivocators and latch Emergency Safety Freeze!
        let (blk1_eq, hdr1_eq, qc1_eq) = make_blk(
            1,
            [0u8; 16],
            [0u8; 32],
            1,
            1,
            1_700_000_999,
            tx1_hex.clone(),
            sr1_h3,
            nr1_h3,
            cs1_h3,
            tb1_h3,
        );
        assert_eq!(hdr1.header_hash(), hdr1_eq.header_hash());
        assert_ne!(hdr1.full_header_hash(), hdr1_eq.full_header_hash());
        assert!(
            st_h3.certify_and_accept_qc_block(blk1_eq, hdr1_eq, qc1_eq).is_err(),
            "HIGH-3(1): same-view conflicting QC must be rejected and trigger equivocation slashing"
        );
        assert!(
            st_h3.finality_guard.is_safety_frozen(),
            "HIGH-3(1): same-view equivocation must latch Emergency Safety Freeze"
        );

        // LOW-2: Live committee rotation via `set_validator_pubkeys` MUST preserve height-1 lock
        // as a checkpoint so height-2 signed by the NEW committee links without `BrokenParentLink`!
        let mut cfg_rot = P2pNodeConfig::default();
        cfg_rot.node_id = 61;
        cfg_rot.advertise_addr = "127.0.0.1:19061".into();
        cfg_rot.cluster_seal_key = Some(seal_k.clone());
        let mut st_rot = P2pNodeState::new(cfg_rot, "127.0.0.1:19061".parse().unwrap()).unwrap();
        st_rot
            .set_validator_pubkeys(vkeys.iter().map(|k| k.public_key()).collect())
            .unwrap();
        st_rot.address_balances.insert(sender_addr, 100_000);
        let (sr1_rot, nr1_rot, cs1_rot, tb1_rot) = st_rot
            .preview_qc_post_state_commitments(&blk1_preview)
            .unwrap();
        let (blk1_r, hdr1_r, qc1_r) = make_blk(
            1,
            [0u8; 16],
            [0u8; 32],
            0,
            1,
            1_700_000_001,
            tx1_hex,
            sr1_rot,
            nr1_rot,
            cs1_rot,
            tb1_rot,
        );
        assert!(st_rot.certify_and_accept_qc_block(blk1_r, hdr1_r.clone(), qc1_r).unwrap());
        let new_vkeys: Vec<HashOtsValidatorKey> = (10..14u64)
            .map(|id| HashOtsValidatorKey::from_seed_with_height(id, [0xE0 + id as u8; 32], 6))
            .collect();
        st_rot
            .set_validator_pubkeys(new_vkeys.iter().map(|k| k.public_key()).collect())
            .unwrap();
        let tx2_hex = make_signed_tx_hex(1, 1, st_rot.chain_id);
        let blk2 = P2pBlock::seal_with_signed_txs(
            2,
            10,
            &st_rot.tip_tag,
            1_700_000_002,
            Vec::new(),
            vec![tx2_hex],
            &seal_k,
        );
        let (sr2_rot, nr2_rot, cs2_rot, tb2_rot) =
            st_rot.preview_qc_post_state_commitments(&blk2).unwrap();
        let hdr2 = BlockHeader {
            shard_id: 0,
            height: 2,
            epoch: 0,
            view: 2,
            proposer_id: 10,
            prev_header_hash: hdr1_r.header_hash(),
            tx_root: blk2.compute_tx_root(),
            state_root: sr2_rot,
            validator_set_root: [0x22; 32],
            nullifier_root: nr2_rot,
            total_minted: cs2_rot + tb2_rot,
            total_burned: tb2_rot,
            circulating_supply: cs2_rot,
            timestamp_secs: 1_700_000_002,
        };
        let msg2 = hdr2.vote_sign_bytes(VotePhase::Commit);
        let qc2 = QuorumCertificate {
            height: 2,
            view: 2,
            header_hash: hdr2.header_hash(),
            phase: VotePhase::Commit,
            signatures: new_vkeys[0..3].iter().map(|k| k.sign_message(&msg2)).collect(),
        };
        assert!(
            st_rot.certify_and_accept_qc_block(blk2, hdr2, qc2).unwrap(),
            "LOW-2: height-2 signed by rotated committee must link cleanly to preserved height-1 lock"
        );
    }

    #[test]
    fn test_r16_h05_h06_h07_m15_m16_and_ops_endpoints() {
        use crate::safety_finality::HashOtsValidatorKey;

        let dir = std::env::temp_dir().join(format!(
            "vernam_r16_p2p_{}_{}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        let _ = fs::remove_dir_all(&dir);

        // 1. H-05 & H-06: Unsolicited inbound peer CANNOT launder itself via `register_pex_candidate`,
        //    is NEVER persisted into `peers.json`, and reloaded `peers.json` entries are NEVER
        //    elevated into unevictable `config.seeds` anchors on restart!
        let seal_k = BlockSealKey::generate();
        let mut cfg = P2pNodeConfig::default();
        cfg.node_id = 70;
        cfg.advertise_addr = "127.0.0.1:19170".into();
        cfg.seeds = vec!["127.0.0.1:19171".into()];
        cfg.cluster_seal_key = Some(seal_k.clone());
        let mut st = P2pNodeState::new(cfg.clone(), "127.0.0.1:19170".parse().unwrap()).unwrap();
        st.enable_persistence(dir.clone()).unwrap();

        let inbound_addr = "198.51.100.55:8080".to_string();
        let inbound_peer = PeerInfo {
            node_id: 500,
            addr: inbound_addr.clone(),
            height: 1,
            pop_score: 0,
            qber: 0.0,
            last_seen_secs: now_secs(),
            healthy: false,
        };
        st.register_unverified_announce_candidate(inbound_peer.clone(), &[])
            .unwrap();
        let _ = st.upsert_peer(inbound_peer.clone());
        st.set_peer_health(&inbound_addr, true);
        assert!(st.peers.get(&inbound_addr).unwrap().healthy);
        assert!(
            !st.mesh_peers.contains_outbound(&inbound_addr),
            "H-05: unsolicited inbound peer must stay in inbound, not outbound"
        );
        // Attempting to launder inbound_peer via register_pex_candidate must NOT clear its tag!
        let _ = st.register_pex_candidate(inbound_peer.clone());
        assert!(
            st.unsolicited_inbound_peers.contains(&inbound_addr),
            "H-05: register_pex_candidate must NEVER strip unsolicited tag from existing inbound peer"
        );

        // Add a genuinely verified outbound peer (non-seed).
        let outbound_addr = "203.0.113.77:8080".to_string();
        let outbound_peer = PeerInfo {
            node_id: 501,
            addr: outbound_addr.clone(),
            height: 1,
            pop_score: 0,
            qber: 0.0,
            last_seen_secs: now_secs(),
            healthy: false,
        };
        st.upsert_peer(outbound_peer).unwrap();
        st.set_peer_health(&outbound_addr, true);
        assert!(st.mesh_peers.contains_outbound(&outbound_addr));

        // Persist peers.json: ONLY outbound_addr may be written, NEVER inbound_addr!
        st.try_persist_peers_json().unwrap();
        let raw_peers = fs::read(dir.join("peers.json")).unwrap();
        let decoded = st
            .decode_mac_envelope(b"VRNM_P2P_PEERS_V2", &raw_peers, "peers.json")
            .unwrap();
        let persisted = parse_persisted_peers_json(&decoded).unwrap();
        assert!(
            persisted.iter().any(|p| p.addr == outbound_addr),
            "H-06: verified outbound peer must be persisted"
        );
        assert!(
            !persisted.iter().any(|p| p.addr == inbound_addr),
            "H-06: unsolicited inbound peer MUST NOT be persisted to peers.json"
        );

        // Restart fresh node from `dir` with NO seeds: reloaded peer MUST NOT be appended to
        // `config.seeds` and MUST NOT become an unevictable anchor!
        drop(st);
        let mut cfg_re = cfg;
        cfg_re.seeds.clear();
        let mut st_re = P2pNodeState::new(cfg_re, "127.0.0.1:19170".parse().unwrap()).unwrap();
        st_re.enable_persistence(dir.clone()).unwrap();
        assert!(
            !st_re.config.seeds.contains(&outbound_addr),
            "H-06: enable_persistence MUST NOT push peers.json entries into config.seeds"
        );
        assert!(
            st_re.reloaded_peers.contains(&outbound_addr),
            "H-06: reloaded peer should be tracked in non-anchor reloaded_peers"
        );
        st_re.set_peer_health(&outbound_addr, true);
        assert!(
            !st_re.mesh_peers.is_tried_anchor(&outbound_addr),
            "H-06: reloaded peer MUST NOT be pinned as an unevictable anchor"
        );

        // 2. H-07, M-16 & Part B (/healthz, /ready, /metrics):
        let node = P2pNode::bind(P2pNodeConfig {
            node_id: 71,
            bind_addr: "127.0.0.1:0".into(),
            advertise_addr: String::new(),
            seeds: Vec::new(),
            gossip_interval_ms: 5_000,
            cluster_seal_key: Some(BlockSealKey::generate()),
        })
        .unwrap();
        let vk = HashOtsValidatorKey::from_seed_with_height(71, [0x71; 32], 4);
        node.set_local_validator_key(vk);
        node.start_server().unwrap();
        let addr = node.local_addr().to_string();

        // Part B: GET /healthz -> 200 OK with status=alive + CARGO_PKG_VERSION
        let (st_hz, body_hz) = http_get(&addr, "/healthz").unwrap();
        assert_eq!(st_hz, 200);
        assert!(body_hz.contains("\"status\":\"alive\""));
        assert!(body_hz.contains(env!("CARGO_PKG_VERSION")));

        // Part B: GET /ready -> 200 OK when unfrozen & not boot-sync-pending
        let (st_rd, body_rd) = http_get(&addr, "/ready").unwrap();
        assert_eq!(st_rd, 200);
        assert!(body_rd.contains("\"ready\":true"));

        // Part B: GET /metrics -> 200 OK with text/plain; version=0.0.4 and all 7 Prometheus gauges!
        let (st_m, body_m) = http_get(&addr, "/metrics").unwrap();
        assert_eq!(st_m, 200);
        for metric in [
            "vernam_block_height",
            "vernam_safety_frozen",
            "vernam_boot_sync_pending",
            "vernam_peers_total",
            "vernam_mempool_txs",
            "vernam_hardened_mode",
            "vernam_uptime_seconds",
        ] {
            assert!(
                body_m.contains(metric),
                "Part B: GET /metrics missing required Prometheus metric {metric}: {body_m}"
            );
        }
        // Also verify exact Content-Type header via direct route check!
        let metrics_req = HttpRequest {
            method: "GET".into(),
            path: "/metrics".into(),
            query: None,
            host: Some("127.0.0.1".into()),
            origin: None,
            sec_fetch_site: None,
            content_type: None,
            peer_addr_header: None,
            peer_mac_header: None,
            body: Vec::new(),
        };
        let metrics_resp = route_p2p_request(&node.state(), &node.gossip_queue, &metrics_req);
        assert_eq!(
            metrics_resp.content_type,
            "text/plain; version=0.0.4; charset=utf-8"
        );

        // H-07: Fire 10 distinct handshakes (allowed), then 11th from same IP -> 429 Too Many Requests!
        for i in 0..HANDSHAKE_MAX_PER_IP_PER_WINDOW {
            let hs_body = format!(
                "{{\"challenger_id_hex\":\"{}\",\"nonce_hex\":\"{}\",\"timestamp_secs\":{}}}",
                hex_encode(&[0x33u8; 32]),
                hex_encode(&[i as u8; 32]),
                now_secs()
            );
            let (st_hs, _) = http_post_json(&addr, "/p2p/handshake", &hs_body).unwrap();
            assert_eq!(st_hs, 200, "handshake #{i} within window should succeed");
        }
        let hs_11 = format!(
            "{{\"challenger_id_hex\":\"{}\",\"nonce_hex\":\"{}\",\"timestamp_secs\":{}}}",
            hex_encode(&[0x33u8; 32]),
            hex_encode(&[0xFEu8; 32]),
            now_secs()
        );
        let (st_11, body_11) = http_post_json(&addr, "/p2p/handshake", &hs_11).unwrap();
        assert_eq!(
            st_11, 429,
            "H-07: 11th rapid handshake from single IP MUST return 429, got {st_11}: {body_11}"
        );

        // H-07: Exact challenge replay in ValidatorTransportIdentity burns ZERO additional leaves!
        {
            let t_arc = node.state().lock().unwrap().ensure_transport_identity().unwrap();
            let before_leaf = t_arc.lock().unwrap().next_leaf;
            let _ = ValidatorTransportIdentity::sign_handshake_challenge_off_lock(
                &t_arc,
                1,
                b"dup-challenge-msg",
            );
            let mid_leaf = t_arc.lock().unwrap().next_leaf;
            assert_eq!(mid_leaf, before_leaf + 1);
            let _ = ValidatorTransportIdentity::sign_handshake_challenge_off_lock(
                &t_arc,
                1,
                b"dup-challenge-msg",
            );
            assert_eq!(
                t_arc.lock().unwrap().next_leaf,
                mid_leaf,
                "H-07: replaying identical handshake challenge MUST NOT burn another WOTS+ leaf"
            );
        }

        // Part B: Latch safety freeze -> GET /ready MUST return 503 Service Unavailable!
        {
            let arc = node.state();
            let mut g = arc.lock().unwrap();
            g.finality_guard
                .restore_safety_freeze(std::iter::empty(), Some("test freeze".into()), true);
        }
        let (st_frozen, body_frozen) = http_get(&addr, "/ready").unwrap();
        assert_eq!(st_frozen, 503, "Part B: frozen node /ready MUST return 503");
        assert!(body_frozen.contains("\"ready\":false"));
        assert!(body_frozen.contains("\"safety_frozen\":true"));

        // M-16: Banning 127.0.0.1 in `ban_manager` (with production IP-level ban mode) MUST
        // reject inbound TCP requests immediately at accept with 403!
        {
            let arc = node.state();
            let mut g = arc.lock().unwrap();
            let now = now_secs();
            g.ban_manager.set_allow_loopback_multi(false);
            g.ban_manager.record_offense_with_ip(
                "127.0.0.1:9999",
                Some("127.0.0.1".parse().unwrap()),
                BanReason::Equivocation,
                now,
            );
            assert!(g.ban_manager.is_banned_with_ip(
                "127.0.0.1:54321",
                Some("127.0.0.1".parse().unwrap()),
                now
            ));
        }
        let (st_ban, body_ban) = http_get(&addr, "/healthz").unwrap();
        assert_eq!(
            st_ban, 403,
            "M-16: banned IP must be rejected at TCP accept with 403, got {st_ban}: {body_ban}"
        );

        node.stop();
        let _ = fs::remove_dir_all(&dir);
    }
}
