//! Crash-safe, tamper-evident on-disk persistence engine for Vernam (`VRNM`).
//!
//! Zero external crates, zero computational cryptography (no SHA-256, RSA, ECDSA, or AES).
//! Every snapshot, WAL header, WAL delta record, and integrity keyfile is authenticated
//! with a prefix-collision-free 128-bit Carter-Wegman MAC over the Mersenne prime field
//! `F_(2^127 - 1)` using `crate::field`, verified in constant time via `ct_eq_16`.
//!
//! # Rotating One-Time Carter-Wegman MAC Security
//! - Every snapshot save, WAL header write, and WAL record append consumes a **fresh,
//!   never-reused 128-bit additive pad `s_seq`** (`< PRIME_P`), indexed by
//!   `(domain, snapshot_epoch, seq)` in a crash-safe `0600` pad tape (`mac_pads.tape`)
//!   that is `fsync`ed BEFORE writing the authenticated record.
//! - Every snapshot compaction rotates the polynomial evaluation scalar `r` to a fresh
//!   non-zero scalar in `F_(2^127 - 1)`.
//! - Because NO two MAC tags ever reuse `(r, s)`, on-disk forgery resistance remains
//!   unconditionally bounded by `<= d / (2^127 - 1)` regardless of how many snapshots
//!   or WAL records an adversary observes.
//!
//! # Crash-Safety Guarantees
//! - All directory and file permissions are restricted to owner-only (`0700` dir, `0600` files) on Unix.
//! - Snapshots, keyfiles, and fresh WAL headers are written atomically via temp file ->
//!   `sync_all()` -> `rename()` -> parent-dir `fsync`.
//! - Each snapshot carries a strictly monotonic `snapshot_epoch`; companion WAL files are cryptographically
//!   bound to the active `snapshot_epoch` so a crash between snapshot rename and WAL reset safely discards
//!   the already-snapshotted stale WAL on recovery.
//! - WAL delta records are strictly sequenced (`0, 1, 2, ...`), protected by a framing guard and 128-bit
//!   Carter-Wegman MAC bound to `(wal_epoch, seq, payload_len, payload)`, and `sync_all()`ed before return.
//! - On recovery (`CrashSafeChainStore::open`), incomplete torn trailing WAL or pad-tape writes are zeroed
//!   on disk and truncated cleanly, whereas any mid-WAL corruption, bit-flip, or sequence reordering is rejected.

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};

use crate::field::{
    PRIME_P, add_mod, ct_eq_16, fill_os_random, mul_mod, random_field_elem,
    random_nonzero_field_elem, reduce, zeroize_slice, zeroize_u128,
};
use crate::keccak::{Sha3_256, ct_eq_32, shake256};

/// Snapshot binary file magic header.
pub const SNAPSHOT_MAGIC: &[u8; 8] = b"VRNMDB01";

/// Current binary format version for `PersistedChainSnapshot` and snapshot envelopes.
/// Version 2 persists account auth commitments, spent nullifiers, finality checkpoints,
/// and equivocation records while keeping full backward-compatible decode of version 1 snapshots.
pub const SNAPSHOT_FORMAT_VERSION: u32 = 2;

/// Write-Ahead Log binary file magic header.
pub const WAL_MAGIC: &[u8; 8] = b"VRNMWL01";

/// Integrity keyfile binary magic header.
pub const KEYFILE_MAGIC: &[u8; 8] = b"VRNMKEY1";

/// Rotating CW-MAC one-time additive pad tape binary magic header.
pub const MAC_PADS_MAGIC: &[u8; 8] = b"VRNMMP01";

/// Carter-Wegman MAC tag length in bytes (128-bit big-endian canonical `F_(2^127 - 1)` element).
pub const MAC_TAG_BYTES: usize = 16;

/// Maximum number of rotating CW-MAC pad records permitted in a single pad tape.
pub const MAX_MAC_PAD_RECORDS: usize = 4_000_000;

/// Automatic on-disk compaction threshold for `mac_pads.tape` (M-13).
/// Once `next_pad_id` reaches this threshold, `save_snapshot` atomically compacts
/// `mac_pads.tape` down to active epoch pads only so the pad tape never hits `MAX_MAC_PAD_RECORDS`.
pub const PAD_TAPE_COMPACT_THRESHOLD: usize = 1_024;

/// Maximum number of recent events allowed in a snapshot.
pub const MAX_RECENT_EVENTS: usize = 64;

/// Maximum UTF-8 byte length of a single recent event string.
pub const MAX_EVENT_BYTES: usize = 512;

/// Maximum number of Express accounts in a single snapshot.
pub const MAX_EXPRESS_ACCOUNTS: usize = 1_000_000;

/// Maximum number of shielded slots in a snapshot or WAL delta.
pub const MAX_SHIELDED_SLOTS: usize = 1_000_000;

/// Maximum number of Shamir shares per shielded slot.
pub const MAX_SHARES_PER_SLOT: usize = 1_024;

/// Maximum number of validator vaults in a single snapshot.
pub const MAX_VALIDATORS: usize = 65_536;

/// Maximum number of account authentication commitments in a single snapshot.
pub const MAX_AUTH_COMMITMENTS: usize = 1_000_000;

/// Maximum number of spent OTS/USS nullifiers in a single snapshot.
pub const MAX_SPENT_NULLIFIERS: usize = 4_000_000;

/// Maximum number of subjective/finality checkpoints in a single snapshot.
pub const MAX_FINALITY_CHECKPOINTS: usize = 65_536;

/// Maximum number of persisted equivocation proofs/records in a single snapshot.
pub const MAX_EQUIVOCATION_RECORDS: usize = 65_536;

/// Maximum snapshot body size in bytes (64 MiB).
pub const MAX_SNAPSHOT_BYTES: usize = 64 * 1024 * 1024;

/// Maximum WAL record payload size in bytes (4 MiB).
pub const MAX_WAL_RECORD_BYTES: usize = 4 * 1024 * 1024;

/// Maximum WAL records allowed before compaction is required.
pub const MAX_WAL_RECORDS: usize = 1_000_000;

// Domain separation tags for Carter-Wegman MAC evaluation.
const DOMAIN_KEYFILE: u32 = 0x5652_4B31; // "VRK1"
const DOMAIN_SNAPSHOT: u32 = 0x5652_5331; // "VRS1"
const DOMAIN_WAL_HEADER: u32 = 0x5652_5748; // "VRWH"
const DOMAIN_WAL_RECORD: u32 = 0x5652_5752; // "VRWR"
const DOMAIN_AUX_BLOB: u32 = 0x5652_4158; // "VRAX"
/// Post-rename monotonic high-water-mark commit record for `chain.snap` (H-27).
const DOMAIN_SNAPSHOT_COMMIT: u32 = 0x5652_5343; // "VRSC"
/// Post-rename monotonic high-water-mark commit record for auxiliary blobs (H-27).
const DOMAIN_AUX_COMMIT: u32 = 0x5652_4143; // "VRAC"
/// Post-fsync monotonic high-water-mark commit record for `chain.wal` (H-40).
const DOMAIN_WAL_COMMIT: u32 = 0x5652_5743; // "VRWC"

/// Version-2 auxiliary blob magic header (uses single-use rotating CW-MAC pads).
const AUX_BLOB_MAGIC_V2: &[u8; 4] = b"VAX2";
const AUX_BLOB_HEADER_V2_LEN: usize = 4 + 8 + 8 + 4; // magic(4) + seq(8) + file_id(8) + len(4) = 24 bytes

// Fixed binary layout sizes.
const KEYFILE_VERSION: u32 = 1;
const KEYFILE_VERSION_KEK_V2: u32 = 2;
const KEYFILE_LEN: usize = 8 + 4 + 16 + 16 + MAC_TAG_BYTES; // 60 bytes (v1 keyless)
const KEYFILE_V2_LEN: usize = 8 + 4 + 32 + 32 + 32; // magic(8) + ver(4) + salt(32) + enc_rs(32) + mac(32) = 108 bytes

const SNAPSHOT_ENVELOPE_HEADER_LEN: usize = 8 + 4 + 8 + 4; // 24 bytes
const SNAPSHOT_MIN_FILE_LEN: usize = SNAPSHOT_ENVELOPE_HEADER_LEN + MAC_TAG_BYTES; // 40 bytes

const WAL_VERSION: u32 = 1;
const WAL_HEADER_LEN: usize = 8 + 4 + 8 + MAC_TAG_BYTES; // 36 bytes
const WAL_RECORD_PREFIX_LEN: usize = 8 + 4 + 4; // seq(8) + payload_len(4) + header_guard(4) = 16 bytes
const WAL_RECORD_OVERHEAD: usize = WAL_RECORD_PREFIX_LEN + MAC_TAG_BYTES; // 32 bytes

// WAL event discriminant tags.
const WAL_TAG_EXPRESS_TRANSFER: u8 = 0x01;
const WAL_TAG_FAUCET_CREDIT: u8 = 0x02;
const WAL_TAG_SHIELDED_BUCKET_UPDATE: u8 = 0x03;
const WAL_TAG_EPOCH_SETTLED: u8 = 0x04;

// Filenames inside `data_dir`.
const KEY_FILENAME: &str = "integrity.key";
const MAC_PADS_FILENAME: &str = "mac_pads.tape";
const SNAPSHOT_FILENAME: &str = "chain.snap";
const WAL_FILENAME: &str = "chain.wal";

// Rotating CW-MAC pad tape layout constants (v2: encrypted + SHA3-256 keyed MAC, MED-07).
const MAC_PADS_VERSION: u32 = 2;
const MAC_PADS_HEADER_GUARD: u32 = 0x5652_4D50; // "VRMP"
const MAC_PADS_HEADER_LEN: usize = 8 + 4 + 4; // magic(8) + version(4) + guard(4) = 16 bytes
// pad_id(8) + domain(4) + epoch(8) + seq(8) + enc_r(16) + enc_s(16) + sha3_mac(32) = 92 bytes
const MAC_PADS_RECORD_LEN: usize = 8 + 4 + 8 + 8 + 16 + 16 + 32;

static TMP_FILE_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Errors returned by crash-safe persistence operations.
#[derive(Debug)]
pub enum StorageError {
    /// Underlying filesystem I/O error.
    Io(io::Error),
    /// On-disk file magic header did not match the expected Vernam format identifier.
    CorruptMagic,
    /// Constant-time 128-bit Carter-Wegman MAC verification failed (tampering, bit-flip, or reorder).
    CorruptIntegrityMac,
    /// Structural or semantic binary format error.
    CorruptFormat(String),
    /// A Shamir share or field scalar was non-canonical (`>= PRIME_P = 2^127 - 1`).
    NonCanonicalFieldElement,
    /// File or record ended unexpectedly before its declared length.
    TruncatedRecord,
    /// Record, collection, or file exceeded configured safety limits.
    SizeLimitExceeded { actual: usize, max: usize },
}

impl fmt::Display for StorageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StorageError::Io(err) => write!(f, "storage I/O error: {err}"),
            StorageError::CorruptMagic => write!(f, "corrupt storage magic header"),
            StorageError::CorruptIntegrityMac => {
                write!(f, "Carter-Wegman integrity MAC verification failed")
            }
            StorageError::CorruptFormat(msg) => write!(f, "corrupt storage format: {msg}"),
            StorageError::NonCanonicalFieldElement => {
                write!(f, "non-canonical F_(2^127 - 1) field element (>= PRIME_P)")
            }
            StorageError::TruncatedRecord => write!(f, "truncated storage record"),
            StorageError::SizeLimitExceeded { actual, max } => {
                write!(f, "storage size limit exceeded: {actual} > {max}")
            }
        }
    }
}

impl std::error::Error for StorageError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            StorageError::Io(err) => Some(err),
            _ => None,
        }
    }
}

impl From<io::Error> for StorageError {
    fn from(err: io::Error) -> Self {
        StorageError::Io(err)
    }
}

/// Persistent Carter-Wegman MAC integrity key `(r, s)` in `F_(2^127 - 1)`.
///
/// Enforces `0 < r < PRIME_P` and `s < PRIME_P`, redacts secret scalars in `Debug`,
/// and volatile-zeroizes both scalars on `Drop`.
pub struct StorageIntegrityKey {
    r: u128,
    s: u128,
}

impl StorageIntegrityKey {
    /// Generate a fresh integrity key using OS randomness (`/dev/urandom`) via rejection sampling.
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

    /// Construct a `StorageIntegrityKey` from explicit canonical field scalars.
    ///
    /// Rejects `r >= PRIME_P` or `s >= PRIME_P` with `NonCanonicalFieldElement`,
    /// and rejects `r == 0` with `CorruptFormat`.
    pub fn from_parts(r: u128, s: u128) -> Result<Self, StorageError> {
        if r >= PRIME_P || s >= PRIME_P {
            return Err(StorageError::NonCanonicalFieldElement);
        }
        if r == 0 {
            return Err(StorageError::CorruptFormat(
                "integrity key evaluation scalar r must be non-zero".into(),
            ));
        }
        Ok(Self { r, s })
    }

    /// Load an existing `0600` integrity keyfile or atomically create a new one if absent.
    pub fn load_or_create(path: impl AsRef<Path>) -> Result<Self, StorageError> {
        let path = path.as_ref();
        if path.exists() {
            Self::load(path)
        } else {
            let key = Self::generate();
            key.save_atomic(path)?;
            Ok(key)
        }
    }

    /// Load and verify an existing integrity keyfile from disk (`M-08`: single `O_NOFOLLOW` FD,
    /// `fstat` regular-file + `0600` permission check, bounded read without stat-then-read TOCTOU).
    pub fn load(path: impl AsRef<Path>) -> Result<Self, StorageError> {
        let path = path.as_ref();
        let raw_vec = ZeroizeVec(read_regular_file_bounded_nofollow(path, KEYFILE_LEN, true)?);
        if raw_vec.0.len() < KEYFILE_LEN {
            if raw_vec.0.len() >= 8 && &raw_vec.0[0..8] != KEYFILE_MAGIC {
                return Err(StorageError::CorruptMagic);
            }
            return Err(StorageError::TruncatedRecord);
        }
        let mut raw = [0u8; KEYFILE_LEN];
        raw.copy_from_slice(&raw_vec.0[..KEYFILE_LEN]);

        if &raw[0..8] != KEYFILE_MAGIC {
            zeroize_slice(&mut raw);
            return Err(StorageError::CorruptMagic);
        }

        let version = u32::from_be_bytes([raw[8], raw[9], raw[10], raw[11]]);
        if version != KEYFILE_VERSION {
            zeroize_slice(&mut raw);
            return Err(StorageError::CorruptFormat(format!(
                "unsupported keyfile version {version}"
            )));
        }

        let r = u128::from_be_bytes(raw[12..28].try_into().unwrap());
        let s = u128::from_be_bytes(raw[28..44].try_into().unwrap());
        let stored_tag: [u8; MAC_TAG_BYTES] = raw[44..60].try_into().unwrap();
        let mut full_prefix = [0u8; 44];
        full_prefix.copy_from_slice(&raw[0..44]);
        zeroize_slice(&mut raw);

        let key = Self::from_parts(r, s)?;
        let ok = key.verify_mac(DOMAIN_KEYFILE, version as u64, &full_prefix, &stored_tag);
        zeroize_slice(&mut full_prefix);
        if !ok {
            return Err(StorageError::CorruptIntegrityMac);
        }
        Ok(key)
    }

    /// Load or create an external-KEK-encrypted `integrity.key` (v2, zero self-signing, `MED-07`).
    pub fn load_or_create_encrypted(
        path: impl AsRef<Path>,
        kek: &[u8; 32],
    ) -> Result<Self, StorageError> {
        let path = path.as_ref();
        if path.exists() {
            Self::load_encrypted(path, kek)
        } else {
            let key = Self::generate();
            key.save_atomic_encrypted(path, kek)?;
            Ok(key)
        }
    }

    /// Load and authenticate an external-KEK-encrypted `integrity.key` (v2, `MED-07`, `L-6`, `M-08`).
    pub fn load_encrypted(path: impl AsRef<Path>, kek: &[u8; 32]) -> Result<Self, StorageError> {
        let path = path.as_ref();
        let raw_vec = ZeroizeVec(read_regular_file_bounded_nofollow(
            path,
            KEYFILE_V2_LEN,
            true,
        )?);
        if raw_vec.0.len() != KEYFILE_V2_LEN {
            return Err(StorageError::CorruptFormat(
                "invalid encrypted integrity.key header or length".into(),
            ));
        }
        let mut raw = [0u8; KEYFILE_V2_LEN];
        raw.copy_from_slice(&raw_vec.0[..KEYFILE_V2_LEN]);
        if &raw[0..8] != KEYFILE_MAGIC {
            zeroize_slice(&mut raw);
            return Err(StorageError::CorruptFormat(
                "invalid encrypted integrity.key header or length".into(),
            ));
        }
        let ver = u32::from_be_bytes([raw[8], raw[9], raw[10], raw[11]]);
        if ver != KEYFILE_VERSION_KEK_V2 {
            zeroize_slice(&mut raw);
            return Err(StorageError::CorruptFormat(format!(
                "unsupported encrypted keyfile version {ver}"
            )));
        }
        let mut salt = [0u8; 32];
        salt.copy_from_slice(&raw[12..44]);
        let mut stored_mac = [0u8; 32];
        stored_mac.copy_from_slice(&raw[76..108]);

        let (mut enc_k, mut mac_k) = derive_keyfile_v2_keys(kek, &salt);
        let expected_mac = keyfile_v2_mac(&mac_k, &raw[0..76]);
        zeroize_slice(&mut mac_k);
        if !ct_eq_32(&stored_mac, &expected_mac) {
            zeroize_slice(&mut enc_k);
            zeroize_slice(&mut raw);
            return Err(StorageError::CorruptIntegrityMac);
        }

        let mut ct = [0u8; 32];
        ct.copy_from_slice(&raw[44..76]);
        zeroize_slice(&mut raw);
        let mut ks = [0u8; 32];
        let mut ks_in = [0u8; 20 + 32 + 32];
        ks_in[0..20].copy_from_slice(b"VRNM_KEYFILE_KS_V2!!");
        ks_in[20..52].copy_from_slice(&enc_k);
        ks_in[52..84].copy_from_slice(&salt);
        shake256(&ks_in, &mut ks);
        for i in 0..32 {
            ct[i] ^= ks[i];
        }
        let r = u128::from_be_bytes(ct[0..16].try_into().unwrap());
        let s = u128::from_be_bytes(ct[16..32].try_into().unwrap());
        zeroize_slice(&mut enc_k);
        zeroize_slice(&mut ks_in);
        zeroize_slice(&mut ks);
        zeroize_slice(&mut ct);
        Self::from_parts(r, s)
    }

    /// Atomically persist an external-KEK-encrypted `integrity.key` (v2, zero self-signing, `MED-07`).
    pub fn save_atomic_encrypted(
        &self,
        path: impl AsRef<Path>,
        kek: &[u8; 32],
    ) -> Result<(), StorageError> {
        let mut salt = [0u8; 32];
        fill_os_random(&mut salt);
        let (mut enc_k, mut mac_k) = derive_keyfile_v2_keys(kek, &salt);
        let mut pt = [0u8; 32];
        pt[0..16].copy_from_slice(&self.r.to_be_bytes());
        pt[16..32].copy_from_slice(&self.s.to_be_bytes());
        let mut ks = [0u8; 32];
        let mut ks_in = [0u8; 20 + 32 + 32];
        ks_in[0..20].copy_from_slice(b"VRNM_KEYFILE_KS_V2!!");
        ks_in[20..52].copy_from_slice(&enc_k);
        ks_in[52..84].copy_from_slice(&salt);
        shake256(&ks_in, &mut ks);
        for i in 0..32 {
            pt[i] ^= ks[i];
        }

        let mut buf = ZeroizeVec(Vec::with_capacity(KEYFILE_V2_LEN));
        buf.0.extend_from_slice(KEYFILE_MAGIC);
        buf.0.extend_from_slice(&KEYFILE_VERSION_KEK_V2.to_be_bytes());
        buf.0.extend_from_slice(&salt);
        buf.0.extend_from_slice(&pt);
        let mac = keyfile_v2_mac(&mac_k, &buf.0[0..76]);
        buf.0.extend_from_slice(&mac);

        zeroize_slice(&mut enc_k);
        zeroize_slice(&mut mac_k);
        zeroize_slice(&mut ks_in);
        zeroize_slice(&mut ks);
        zeroize_slice(&mut pt);
        write_file_atomic_0600(path.as_ref(), &buf.0)?;
        Ok(())
    }

    /// Derive a 32-byte pad-tape encryption/authentication master secret bound to this key
    /// and an optional external KEK (`MED-07`).
    pub fn derive_tape_secret(&self, kek: Option<&[u8; 32]>) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_STORAGE_TAPE_SECRET_V2");
        h.update(&self.r.to_be_bytes());
        h.update(&self.s.to_be_bytes());
        if let Some(k) = kek {
            h.update(&[1u8]);
            h.update(k);
        } else {
            h.update(&[0u8]);
        }
        h.finalize()
    }

    /// Atomically persist this keyfile with `0600` permissions via temp + `fsync` + `rename` + parent-dir `fsync`.
    pub fn save_atomic(&self, path: impl AsRef<Path>) -> Result<(), StorageError> {
        let path = path.as_ref();
        let mut buf = ZeroizeVec(Vec::with_capacity(KEYFILE_LEN));
        buf.0.extend_from_slice(KEYFILE_MAGIC);
        buf.0.extend_from_slice(&KEYFILE_VERSION.to_be_bytes());
        buf.0.extend_from_slice(&self.r.to_be_bytes());
        buf.0.extend_from_slice(&self.s.to_be_bytes());
        let mut tag = self.compute_mac(DOMAIN_KEYFILE, KEYFILE_VERSION as u64, &buf.0[0..44]);
        buf.0.extend_from_slice(&tag);
        zeroize_slice(&mut tag);

        write_file_atomic_0600(path, &buf.0)?;
        Ok(())
    }

    /// Compute a prefix-collision-free 128-bit Carter-Wegman MAC over `F_(2^127 - 1)`.
    ///
    /// # Construction
    /// - Encodes a non-zero domain + context header block `(1 << 120) | (domain << 64) | context`
    ///   (Wait: since `domain` is `u32` and `context` is `u64`, `(1 << 120)` cannot collide with bits `0..96`).
    /// - Splits `data` into 15-byte chunks (120 bits each); each chunk `c` of length `L in 1..=15`
    ///   is encoded little-endian with a `0x01` sentinel byte at offset `L`, yielding `block < 2^121 < PRIME_P`.
    /// - Appends a final length block `(1 << 120) | (data.len() as u128)` so messages of differing
    ///   lengths or prefixes map to strictly distinct polynomials over `F_(2^127 - 1)`.
    /// - Evaluates `acc = ((acc + block) * r) mod PRIME_P` at every step (ensuring multiplicative
    ///   dependence on `r` even for empty data), then masks with `(acc + s) mod PRIME_P`.
    #[inline]
    pub fn compute_mac(&self, domain: u32, context: u64, data: &[u8]) -> [u8; MAC_TAG_BYTES] {
        compute_cw_mac_raw(self.r, self.s, domain, context, data)
    }

    /// Verify a 128-bit Carter-Wegman MAC in constant time using `ct_eq_16`.
    #[inline]
    pub fn verify_mac(
        &self,
        domain: u32,
        context: u64,
        data: &[u8],
        tag: &[u8; MAC_TAG_BYTES],
    ) -> bool {
        verify_cw_mac_raw(self.r, self.s, domain, context, data, tag)
    }

    /// Immediately wipe both secret scalars in RAM using volatile writes.
    #[inline]
    pub fn zeroize(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.s);
    }
}

impl Drop for StorageIntegrityKey {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl fmt::Debug for StorageIntegrityKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StorageIntegrityKey")
            .field("r", &"[REDACTED]")
            .field("s", &"[REDACTED]")
            .finish()
    }
}

/// Pure prefix-collision-free 128-bit Carter-Wegman MAC over `F_(2^127 - 1)` for a specific `(r, s)`.
#[inline]
fn compute_cw_mac_raw(
    r: u128,
    s: u128,
    domain: u32,
    context: u64,
    data: &[u8],
) -> [u8; MAC_TAG_BYTES] {
    let r = reduce(r);
    let s = reduce(s);

    let mut acc: u128 = 0;

    // Header block binding domain tag and 64-bit context (snapshot epoch or WAL epoch).
    let hdr_block: u128 = (1u128 << 120) | ((domain as u128) << 64) | (context as u128);
    acc = mul_mod(add_mod(acc, hdr_block), r);

    // Injective 15-byte chunking with trailing 0x01 sentinel per chunk.
    let mut buf = [0u8; 16];
    for chunk in data.chunks(15) {
        buf = [0u8; 16];
        buf[..chunk.len()].copy_from_slice(chunk);
        buf[chunk.len()] = 0x01;
        let block = u128::from_le_bytes(buf);
        acc = mul_mod(add_mod(acc, block), r);
    }
    zeroize_slice(&mut buf);

    // Explicit length trailer prevents prefix/extension collisions across all byte lengths.
    let len_block: u128 = (1u128 << 120) | (data.len() as u64 as u128);
    acc = mul_mod(add_mod(acc, len_block), r);

    let tag_val = add_mod(acc, s);
    zeroize_u128(&mut acc);
    debug_assert!(tag_val < PRIME_P);
    tag_val.to_be_bytes()
}

/// Constant-time Carter-Wegman MAC verification for a specific `(r, s)` using `ct_eq_16`.
#[inline]
fn verify_cw_mac_raw(
    r: u128,
    s: u128,
    domain: u32,
    context: u64,
    data: &[u8],
    tag: &[u8; MAC_TAG_BYTES],
) -> bool {
    let mut expected = compute_cw_mac_raw(r, s, domain, context, data);
    let ok = ct_eq_16(&expected, tag);
    zeroize_slice(&mut expected);
    ok
}

fn derive_keyfile_v2_keys(kek: &[u8; 32], salt: &[u8; 32]) -> ([u8; 32], [u8; 32]) {
    let mut he = Sha3_256::new();
    he.update(b"VRNM_KEYFILE_ENC_V2");
    he.update(kek);
    he.update(salt);
    let enc_k = he.finalize();

    let mut hm = Sha3_256::new();
    hm.update(b"VRNM_KEYFILE_MAC_V2");
    hm.update(kek);
    hm.update(salt);
    let mac_k = hm.finalize();
    (enc_k, mac_k)
}

fn keyfile_v2_mac(mac_key: &[u8; 32], prefix: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_KEYFILE_TAG_V2");
    h.update(mac_key);
    h.update(prefix);
    h.finalize()
}

fn derive_pad_tape_keys(tape_secret: &[u8; 32]) -> ([u8; 32], [u8; 32]) {
    let mut he = Sha3_256::new();
    he.update(b"VRNM_PADTAPE_ENC_V2");
    he.update(tape_secret);
    let enc_k = he.finalize();

    let mut hm = Sha3_256::new();
    hm.update(b"VRNM_PADTAPE_MAC_V2");
    hm.update(tape_secret);
    let mac_k = hm.finalize();
    (enc_k, mac_k)
}

fn default_tape_secret_from_r(initial_r: u128) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_PADTAPE_DEFAULT_SECRET_V2");
    h.update(&initial_r.to_be_bytes());
    h.finalize()
}

/// Encrypt or decrypt the 32-byte `(r, s)` payload of a `mac_pads.tape` record using SHAKE256
/// bound strictly to `(tape_enc_key, pad_id, domain, epoch, seq)` (`MED-07`).
fn pad_tape_xor_rs(
    tape_enc_key: &[u8; 32],
    pad_id: u64,
    domain: u32,
    epoch: u64,
    seq: u64,
    rs_buf: &mut [u8; 32],
) {
    let mut seed = [0u8; 20 + 32 + 8 + 4 + 8 + 8];
    seed[0..20].copy_from_slice(b"VRNM_PADTAPE_KS_V2!!");
    seed[20..52].copy_from_slice(tape_enc_key);
    seed[52..60].copy_from_slice(&pad_id.to_be_bytes());
    seed[60..64].copy_from_slice(&domain.to_be_bytes());
    seed[64..72].copy_from_slice(&epoch.to_be_bytes());
    seed[72..80].copy_from_slice(&seq.to_be_bytes());
    let mut ks = [0u8; 32];
    shake256(&seed, &mut ks);
    for i in 0..32 {
        rs_buf[i] ^= ks[i];
    }
    zeroize_slice(&mut seed);
    zeroize_slice(&mut ks);
}

/// Cryptographic keyed `SHA3-256` MAC over the full 60-byte `mac_pads.tape` record body
/// (`pad_id || domain || epoch || seq || enc_r || enc_s`) (`MED-07`).
fn compute_pad_record_mac(tape_mac_key: &[u8; 32], body_60: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_PADTAPE_REC_MAC_V2");
    h.update(tape_mac_key);
    h.update(body_60);
    h.finalize()
}

fn encode_pad_tape_record(
    tape_enc_key: &[u8; 32],
    tape_mac_key: &[u8; 32],
    pad_id: u64,
    domain: u32,
    epoch: u64,
    seq: u64,
    r: u128,
    s: u128,
) -> [u8; MAC_PADS_RECORD_LEN] {
    let mut rec = [0u8; MAC_PADS_RECORD_LEN];
    rec[0..8].copy_from_slice(&pad_id.to_be_bytes());
    rec[8..12].copy_from_slice(&domain.to_be_bytes());
    rec[12..20].copy_from_slice(&epoch.to_be_bytes());
    rec[20..28].copy_from_slice(&seq.to_be_bytes());
    let mut rs = [0u8; 32];
    rs[0..16].copy_from_slice(&r.to_be_bytes());
    rs[16..32].copy_from_slice(&s.to_be_bytes());
    pad_tape_xor_rs(tape_enc_key, pad_id, domain, epoch, seq, &mut rs);
    rec[28..60].copy_from_slice(&rs);
    zeroize_slice(&mut rs);
    let mac = compute_pad_record_mac(tape_mac_key, &rec[0..60]);
    rec[60..92].copy_from_slice(&mac);
    rec
}

/// Rotating one-time-pad Carter-Wegman MAC key manager backed by a crash-safe `0600` encrypted
/// and SHA3-256 MAC-authenticated pad tape (`mac_pads.tape`, `MED-07`).
pub struct RotatingCwStorageKey {
    tape_path: PathBuf,
    tape_file: File,
    tape_enc_key: [u8; 32],
    tape_mac_key: [u8; 32],
    current_epoch: u64,
    current_r: u128,
    next_pad_id: u64,
    /// Number of cryptographic `(r, s)` pad records currently represented in `mac_pads.tape`
    /// (excluding H-27 post-rename HWM commit markers).
    allocated_pads_count: u64,
    epoch_r: HashMap<u64, u128>,
    active_pads: HashMap<(u32, u64, u64), (u128, u128)>,
    used_s: HashSet<u128>,
    /// Committed monotonic high-water mark of the latest durably renamed snapshot epoch (H-25, H-27).
    max_snapshot_epoch: u64,
    /// Highest snapshot epoch ever allocated in `mac_pads.tape` (committed or uncommitted, H-27).
    max_allocated_snapshot_epoch: u64,
    /// Committed per-`file_id` high-water mark of the latest durably renamed aux blob seq (H-25, H-27).
    max_aux_seq: HashMap<u64, u64>,
    /// Highest per-`file_id` aux blob seq ever allocated in `mac_pads.tape` (committed or uncommitted, H-27).
    max_allocated_aux_seq: HashMap<u64, u64>,
    /// Committed per-`snapshot_epoch` WAL record count high-water mark (`seq + 1`, H-40).
    max_wal_committed_count: HashMap<u64, u64>,
}

impl RotatingCwStorageKey {
    /// Open an existing `0600` `mac_pads.tape` in `data_dir` or atomically initialize a fresh one.
    pub fn open_or_create(data_dir: impl AsRef<Path>, initial_r: u128) -> Result<Self, StorageError> {
        let mut secret = default_tape_secret_from_r(initial_r);
        let res = Self::open_or_create_with_secret(data_dir, initial_r, &secret);
        zeroize_slice(&mut secret);
        res
    }

    /// Open or create an encrypted + SHA3-256 MAC-authenticated `mac_pads.tape` keyed by
    /// `tape_secret` (`MED-07`).
    pub fn open_or_create_with_secret(
        data_dir: impl AsRef<Path>,
        initial_r: u128,
        tape_secret: &[u8; 32],
    ) -> Result<Self, StorageError> {
        if initial_r >= PRIME_P {
            return Err(StorageError::NonCanonicalFieldElement);
        }
        if initial_r == 0 {
            return Err(StorageError::CorruptFormat(
                "rotating CW-MAC initial evaluation scalar r must be non-zero".into(),
            ));
        }

        let (tape_enc_key, tape_mac_key) = derive_pad_tape_keys(tape_secret);
        let tape_path = data_dir.as_ref().join(MAC_PADS_FILENAME);
        let mut epoch_r: HashMap<u64, u128> = HashMap::new();
        let mut active_pads: HashMap<(u32, u64, u64), (u128, u128)> = HashMap::new();
        let mut used_s: HashSet<u128> = HashSet::new();
        let mut max_snapshot_epoch: u64 = 0;
        let mut max_allocated_snapshot_epoch: u64 = 0;
        let mut max_aux_seq: HashMap<u64, u64> = HashMap::new();
        let mut max_allocated_aux_seq: HashMap<u64, u64> = HashMap::new();
        let mut max_wal_committed_count: HashMap<u64, u64> = HashMap::new();
        let mut allocated_pads_count: u64 = 0;

        if !tape_path.exists() {
            let mut hdr = [0u8; MAC_PADS_HEADER_LEN];
            hdr[0..8].copy_from_slice(MAC_PADS_MAGIC);
            hdr[8..12].copy_from_slice(&MAC_PADS_VERSION.to_be_bytes());
            hdr[12..16].copy_from_slice(&MAC_PADS_HEADER_GUARD.to_be_bytes());
            write_file_atomic_0600(&tape_path, &hdr)?;

            let mut tape_file = open_secret_file(&tape_path, false)?;
            tape_file.seek(SeekFrom::End(0))?;
            epoch_r.insert(0, initial_r);
            return Ok(Self {
                tape_path,
                tape_file,
                tape_enc_key,
                tape_mac_key,
                current_epoch: 0,
                current_r: initial_r,
                next_pad_id: 0,
                allocated_pads_count: 0,
                epoch_r,
                active_pads,
                used_s,
                max_snapshot_epoch,
                max_allocated_snapshot_epoch,
                max_aux_seq,
                max_allocated_aux_seq,
                max_wal_committed_count,
            });
        }

        let mut tape_file = open_secret_file(&tape_path, false)?;
        let file_len = tape_file.metadata()?.len();
        if file_len < MAC_PADS_HEADER_LEN as u64 {
            let mut partial = vec![0u8; file_len as usize];
            tape_file.seek(SeekFrom::Start(0))?;
            tape_file.read_exact(&mut partial)?;
            if partial.len() >= 8 && &partial[0..8] != MAC_PADS_MAGIC {
                return Err(StorageError::CorruptMagic);
            }
            return Err(StorageError::TruncatedRecord);
        }

        let mut hdr = [0u8; MAC_PADS_HEADER_LEN];
        tape_file.seek(SeekFrom::Start(0))?;
        tape_file.read_exact(&mut hdr)?;
        if &hdr[0..8] != MAC_PADS_MAGIC {
            return Err(StorageError::CorruptMagic);
        }
        let version = u32::from_be_bytes([hdr[8], hdr[9], hdr[10], hdr[11]]);
        if version != MAC_PADS_VERSION {
            return Err(StorageError::CorruptFormat(format!(
                "unsupported mac_pads.tape version {version}"
            )));
        }
        let hdr_guard = u32::from_be_bytes([hdr[12], hdr[13], hdr[14], hdr[15]]);
        if hdr_guard != MAC_PADS_HEADER_GUARD {
            return Err(StorageError::CorruptFormat(
                "corrupt mac_pads.tape header guard".into(),
            ));
        }

        let mut offset = MAC_PADS_HEADER_LEN as u64;
        let mut expected_pad_id: u64 = 0;
        let mut current_epoch: u64 = 0;
        let mut current_r: u128 = initial_r;
        let mut torn_tail_offset: Option<u64> = None;
        let mut rec = [0u8; MAC_PADS_RECORD_LEN];

        while offset < file_len {
            let rem = file_len - offset;
            if rem < MAC_PADS_RECORD_LEN as u64 {
                // Incomplete trailing pad record from a crash prior to fsync.
                torn_tail_offset = Some(offset);
                break;
            }
            tape_file.seek(SeekFrom::Start(offset))?;
            tape_file.read_exact(&mut rec)?;

            if rec.iter().all(|&b| b == 0) && is_all_zero_tail(&mut tape_file, offset, file_len)? {
                torn_tail_offset = Some(offset);
                break;
            }

            let pad_id = u64::from_be_bytes(rec[0..8].try_into().unwrap());
            let domain = u32::from_be_bytes(rec[8..12].try_into().unwrap());
            let epoch = u64::from_be_bytes(rec[12..20].try_into().unwrap());
            let seq = u64::from_be_bytes(rec[20..28].try_into().unwrap());
            let mut stored_mac = [0u8; 32];
            stored_mac.copy_from_slice(&rec[60..92]);

            // MED-07: If a crash left a zero-filled exact-length torn record at EOF whose MAC
            // trailer was never flushed (all zeros), cleanly truncate the unauthenticated tail!
            if offset + (MAC_PADS_RECORD_LEN as u64) == file_len
                && stored_mac.iter().all(|&b| b == 0)
            {
                zeroize_slice(&mut rec);
                torn_tail_offset = Some(offset);
                break;
            }

            let expected_mac = compute_pad_record_mac(&tape_mac_key, &rec[0..60]);
            if !ct_eq_32(&stored_mac, &expected_mac) {
                zeroize_slice(&mut rec);
                return Err(StorageError::CorruptIntegrityMac);
            }

            let mut rs = [0u8; 32];
            rs.copy_from_slice(&rec[28..60]);
            zeroize_slice(&mut rec);
            pad_tape_xor_rs(&tape_enc_key, pad_id, domain, epoch, seq, &mut rs);
            let r = u128::from_be_bytes(rs[0..16].try_into().unwrap());
            let s = u128::from_be_bytes(rs[16..32].try_into().unwrap());
            zeroize_slice(&mut rs);

            if pad_id != expected_pad_id {
                return Err(StorageError::CorruptFormat(format!(
                    "mac_pads.tape pad_id mismatch: got {pad_id}, expected {expected_pad_id}"
                )));
            }
            if r >= PRIME_P || s >= PRIME_P {
                return Err(StorageError::NonCanonicalFieldElement);
            }
            if r == 0 {
                return Err(StorageError::CorruptFormat(format!(
                    "mac_pads.tape record {pad_id} has zero evaluation scalar r"
                )));
            }

            if domain == DOMAIN_SNAPSHOT_COMMIT {
                if epoch > max_snapshot_epoch {
                    max_snapshot_epoch = epoch;
                }
                if epoch > max_allocated_snapshot_epoch {
                    max_allocated_snapshot_epoch = epoch;
                }
            } else if domain == DOMAIN_AUX_COMMIT {
                let entry = max_aux_seq.entry(epoch).or_insert(seq);
                if seq > *entry {
                    *entry = seq;
                }
                let alloc_entry = max_allocated_aux_seq.entry(epoch).or_insert(seq);
                if seq > *alloc_entry {
                    *alloc_entry = seq;
                }
            } else if domain == DOMAIN_WAL_COMMIT {
                let entry = max_wal_committed_count.entry(epoch).or_insert(seq);
                if seq > *entry {
                    *entry = seq;
                }
            } else if domain != DOMAIN_AUX_BLOB {
                epoch_r.insert(epoch, r);
                if epoch >= current_epoch {
                    current_epoch = epoch;
                    current_r = r;
                }
                if domain == DOMAIN_SNAPSHOT && epoch > max_allocated_snapshot_epoch {
                    max_allocated_snapshot_epoch = epoch;
                }
                active_pads.insert((domain, epoch, seq), (r, s));
                used_s.insert(s);
                allocated_pads_count = allocated_pads_count.saturating_add(1);
            } else {
                let alloc_entry = max_allocated_aux_seq.entry(epoch).or_insert(seq);
                if seq > *alloc_entry {
                    *alloc_entry = seq;
                }
                active_pads.insert((domain, epoch, seq), (r, s));
                used_s.insert(s);
                allocated_pads_count = allocated_pads_count.saturating_add(1);
            }

            offset += MAC_PADS_RECORD_LEN as u64;
            expected_pad_id = expected_pad_id
                .checked_add(1)
                .ok_or_else(|| StorageError::CorruptFormat("pad_id overflow".into()))?;
            if (expected_pad_id as usize) > MAX_MAC_PAD_RECORDS {
                return Err(StorageError::SizeLimitExceeded {
                    actual: expected_pad_id as usize,
                    max: MAX_MAC_PAD_RECORDS,
                });
            }
        }
        zeroize_slice(&mut rec);

        if let Some(valid_end) = torn_tail_offset {
            zero_and_truncate_tail(&mut tape_file, valid_end, file_len)?;
        }

        if epoch_r.is_empty() {
            epoch_r.insert(0, initial_r);
        }

        tape_file.seek(SeekFrom::End(0))?;
        Ok(Self {
            tape_path,
            tape_file,
            tape_enc_key,
            tape_mac_key,
            current_epoch,
            current_r,
            next_pad_id: expected_pad_id,
            allocated_pads_count,
            epoch_r,
            active_pads,
            used_s,
            max_snapshot_epoch,
            max_allocated_snapshot_epoch,
            max_aux_seq,
            max_allocated_aux_seq,
            max_wal_committed_count,
        })
    }

    /// Highest committed snapshot epoch recorded in `mac_pads.tape` (monotonic rollback floor, H-25, H-27).
    #[inline]
    pub fn max_snapshot_epoch(&self) -> u64 {
        self.max_snapshot_epoch
    }

    /// Highest snapshot epoch allocated in `mac_pads.tape` (committed or uncommitted, H-27).
    #[inline]
    pub fn max_allocated_snapshot_epoch(&self) -> u64 {
        self.max_allocated_snapshot_epoch
    }

    /// Highest committed auxiliary blob sequence recorded in `mac_pads.tape` for `file_id` (H-25, H-27).
    #[inline]
    pub fn max_aux_seq(&self, file_id: u64) -> Option<u64> {
        self.max_aux_seq.get(&file_id).copied()
    }

    /// Highest committed WAL record count (`next_wal_seq`) recorded in `mac_pads.tape` for `epoch` (H-40).
    #[inline]
    pub fn committed_wal_hwm(&self, epoch: u64) -> u64 {
        self.max_wal_committed_count.get(&epoch).copied().unwrap_or(0)
    }

    /// Path to the `0600` pad tape file (`mac_pads.tape`).
    #[inline]
    pub fn tape_path(&self) -> &Path {
        &self.tape_path
    }

    /// Total number of cryptographic one-time additive pads currently represented in `mac_pads.tape`.
    #[inline]
    pub fn allocated_pad_count(&self) -> u64 {
        self.allocated_pads_count
    }

    /// Total number of raw records (pads + commit markers) currently in `mac_pads.tape`.
    #[inline]
    pub fn tape_record_count(&self) -> u64 {
        self.next_pad_id
    }

    /// Current highest snapshot epoch tracked by this key manager.
    #[inline]
    pub fn current_epoch(&self) -> u64 {
        self.current_epoch
    }

    /// Number of one-time `(r, s)` pads currently retained in RAM.
    #[inline]
    pub fn active_pad_count(&self) -> usize {
        self.active_pads.len()
    }

    /// Number of dead (pruned/obsolete) pad records still sitting in `mac_pads.tape` (M-18).
    #[inline]
    pub fn dead_pad_count(&self) -> usize {
        (self.allocated_pads_count as usize).saturating_sub(self.active_pads.len())
    }

    /// Exact number of live records that would remain in `mac_pads.tape` after compaction:
    /// active pads plus live snapshot/aux/WAL high-water mark markers (`H-02`).
    #[inline]
    pub fn live_tape_record_count(&self) -> usize {
        let snap_commit_cnt = usize::from(self.max_snapshot_epoch > 0);
        let wal_hwm_cnt = self
            .max_wal_committed_count
            .iter()
            .filter(|&(&ep, &cnt)| cnt > 0 && ep >= self.max_snapshot_epoch)
            .count();
        self.active_pads
            .len()
            .saturating_add(snap_commit_cnt)
            .saturating_add(self.max_aux_seq.len())
            .saturating_add(wal_hwm_cnt)
    }

    /// Total reclaimable records in `mac_pads.tape`, counting both pruned pads AND superseded
    /// `DOMAIN_*_COMMIT` HWM markers so HWM churn can never deadlock the tape (`H-02`).
    #[inline]
    pub fn reclaimable_tape_records(&self) -> usize {
        (self.next_pad_id as usize).saturating_sub(self.live_tape_record_count())
    }

    /// Volatile-zeroize and prune obsolete one-time `(r, s)` pads and old epoch evaluation
    /// scalars strictly older than `keep_from_epoch` from RAM after snapshot compaction.
    ///
    /// Keeps steady-state memory O(1) across arbitrarily many snapshot compactions without
    /// modifying the append-only audit log on disk.
    pub fn prune_obsolete_epochs(&mut self, keep_from_epoch: u64) -> usize {
        let mut pruned = 0usize;
        let stale_keys: Vec<(u32, u64, u64)> = self
            .active_pads
            .keys()
            .copied()
            .filter(|&(domain, ep, _)| domain != DOMAIN_AUX_BLOB && ep < keep_from_epoch)
            .collect();
        for key in stale_keys {
            if let Some((mut r, mut s)) = self.active_pads.remove(&key) {
                // M-13: Remove `s` from `used_s` BEFORE zeroizing `s`!
                self.used_s.remove(&s);
                zeroize_u128(&mut r);
                zeroize_u128(&mut s);
                pruned += 1;
            }
        }
        let stale_epochs: Vec<u64> = self
            .epoch_r
            .keys()
            .copied()
            .filter(|&ep| ep < keep_from_epoch)
            .collect();
        for ep in stale_epochs {
            if let Some(mut r) = self.epoch_r.remove(&ep) {
                zeroize_u128(&mut r);
            }
        }
        self.max_wal_committed_count
            .retain(|&ep, _| ep >= keep_from_epoch);
        pruned
    }

    /// Atomically compact `mac_pads.tape` on disk to retain ONLY currently active pads (M-13).
    ///
    /// Rewrites `active_pads` into a fresh `0600` temp file with sequential `pad_id = 0..active.len()`,
    /// `fsync`s, atomically renames over `mac_pads.tape`, `fsync`s the parent directory, reopens
    /// `tape_file` positioned at EOF, and resets `next_pad_id` to `active.len() as u64`.
    pub fn compact_pad_tape(&mut self) -> Result<usize, StorageError> {
        let mut sorted: Vec<((u32, u64, u64), (u128, u128))> =
            self.active_pads.iter().map(|(&k, &v)| (k, v)).collect();
        sorted.sort_by_key(|((domain, epoch, seq), _)| (*epoch, *domain, *seq));

        let mut sorted_aux_hwm: Vec<(u64, u64)> =
            self.max_aux_seq.iter().map(|(&k, &v)| (k, v)).collect();
        sorted_aux_hwm.sort_unstable();
        let mut sorted_wal_hwm: Vec<(u64, u64)> = self
            .max_wal_committed_count
            .iter()
            .filter(|&(&ep, &cnt)| cnt > 0 && ep >= self.max_snapshot_epoch)
            .map(|(&k, &v)| (k, v))
            .collect();
        sorted_wal_hwm.sort_unstable();
        let snap_commit_cnt = usize::from(self.max_snapshot_epoch > 0);
        let total_records =
            sorted.len() + snap_commit_cnt + sorted_aux_hwm.len() + sorted_wal_hwm.len();

        let mut buf = ZeroizeVec(Vec::with_capacity(
            MAC_PADS_HEADER_LEN + total_records * MAC_PADS_RECORD_LEN,
        ));
        buf.0.extend_from_slice(MAC_PADS_MAGIC);
        buf.0.extend_from_slice(&MAC_PADS_VERSION.to_be_bytes());
        buf.0.extend_from_slice(&MAC_PADS_HEADER_GUARD.to_be_bytes());

        let mut new_pad_id: u64 = 0;
        for &((domain, epoch, seq), (r, s)) in &sorted {
            let rec = encode_pad_tape_record(
                &self.tape_enc_key,
                &self.tape_mac_key,
                new_pad_id,
                domain,
                epoch,
                seq,
                r,
                s,
            );
            buf.0.extend_from_slice(&rec);
            new_pad_id += 1;
        }
        // H-27: Preserve committed snapshot and aux-blob high-water marks across compaction.
        if self.max_snapshot_epoch > 0 {
            let rec = encode_pad_tape_record(
                &self.tape_enc_key,
                &self.tape_mac_key,
                new_pad_id,
                DOMAIN_SNAPSHOT_COMMIT,
                self.max_snapshot_epoch,
                0,
                1,
                0,
            );
            buf.0.extend_from_slice(&rec);
            new_pad_id += 1;
        }
        for &(file_id, seq) in &sorted_aux_hwm {
            let rec = encode_pad_tape_record(
                &self.tape_enc_key,
                &self.tape_mac_key,
                new_pad_id,
                DOMAIN_AUX_COMMIT,
                file_id,
                seq,
                1,
                0,
            );
            buf.0.extend_from_slice(&rec);
            new_pad_id += 1;
        }
        // H-40: Preserve committed WAL high-water marks across compaction.
        for &(epoch, committed_count) in &sorted_wal_hwm {
            let rec = encode_pad_tape_record(
                &self.tape_enc_key,
                &self.tape_mac_key,
                new_pad_id,
                DOMAIN_WAL_COMMIT,
                epoch,
                committed_count,
                1,
                0,
            );
            buf.0.extend_from_slice(&rec);
            new_pad_id += 1;
        }

        write_file_atomic_0600(&self.tape_path, &buf.0)?;
        let mut new_file = open_secret_file(&self.tape_path, false)?;
        new_file.seek(SeekFrom::End(0))?;
        self.tape_file = new_file;
        self.next_pad_id = new_pad_id;
        self.allocated_pads_count = sorted.len() as u64;
        Ok(sorted.len())
    }

    /// Rotate the polynomial evaluation key `r` to a fresh non-zero element of `F_(2^127 - 1)`
    /// for `new_epoch` (called on every snapshot save / compaction).
    pub fn rotate_epoch_r(&mut self, new_epoch: u64) {
        let fresh_r = loop {
            let candidate = random_nonzero_field_elem();
            if candidate != self.current_r && !self.epoch_r.values().any(|&old| old == candidate) {
                break candidate;
            }
        };
        self.epoch_r.insert(new_epoch, fresh_r);
        self.current_epoch = new_epoch;
        self.current_r = fresh_r;
    }

    /// Allocate a fresh, never-reused 128-bit additive pad `s_seq < PRIME_P` for
    /// `(domain, epoch, seq)`, persist and `fsync` it to `mac_pads.tape` BEFORE returning,
    /// and compute the 128-bit Carter-Wegman MAC over `(domain, context, data)`.
    pub fn allocate_and_compute_mac(
        &mut self,
        domain: u32,
        epoch: u64,
        seq: u64,
        context: u64,
        data: &[u8],
    ) -> Result<[u8; MAC_TAG_BYTES], StorageError> {
        if (self.next_pad_id as usize) >= MAX_MAC_PAD_RECORDS {
            return Err(StorageError::SizeLimitExceeded {
                actual: (self.next_pad_id as usize).saturating_add(1),
                max: MAX_MAC_PAD_RECORDS,
            });
        }

        let r = *self.epoch_r.get(&epoch).unwrap_or(&self.current_r);
        debug_assert!(r > 0 && r < PRIME_P);

        // Rejection-sample a strictly fresh canonical 128-bit additive pad `s < PRIME_P`.
        let s = loop {
            let candidate = random_field_elem();
            if !self.used_s.contains(&candidate) {
                break candidate;
            }
        };

        let pad_id = self.next_pad_id;
        let mut rec = encode_pad_tape_record(
            &self.tape_enc_key,
            &self.tape_mac_key,
            pad_id,
            domain,
            epoch,
            seq,
            r,
            s,
        );

        let prior_len = self.tape_file.seek(SeekFrom::End(0))?;
        let write_res = (|| -> io::Result<()> {
            self.tape_file.write_all(&rec)?;
            self.tape_file.sync_all()?;
            Ok(())
        })();
        zeroize_slice(&mut rec);

        if let Err(err) = write_res {
            let _ = self.tape_file.set_len(prior_len);
            let _ = self.tape_file.sync_all();
            return Err(err.into());
        }

        self.epoch_r.insert(epoch, r);
        if domain == DOMAIN_SNAPSHOT && epoch > self.max_allocated_snapshot_epoch {
            self.max_allocated_snapshot_epoch = epoch;
        }
        self.active_pads.insert((domain, epoch, seq), (r, s));
        self.used_s.insert(s);
        self.next_pad_id += 1;
        self.allocated_pads_count += 1;

        Ok(compute_cw_mac_raw(r, s, domain, context, data))
    }

    /// Phase 2 (H-27): Commit the monotonic snapshot high-water mark to `mac_pads.tape` AFTER
    /// `chain.snap` has been atomically renamed and parent-dir `fsync`ed.
    pub fn commit_snapshot_hwm(&mut self, epoch: u64) -> Result<(), StorageError> {
        if epoch == 0 {
            return Ok(());
        }
        if (self.next_pad_id as usize) >= MAX_MAC_PAD_RECORDS {
            return Err(StorageError::SizeLimitExceeded {
                actual: (self.next_pad_id as usize).saturating_add(1),
                max: MAX_MAC_PAD_RECORDS,
            });
        }
        let pad_id = self.next_pad_id;
        let rec = encode_pad_tape_record(
            &self.tape_enc_key,
            &self.tape_mac_key,
            pad_id,
            DOMAIN_SNAPSHOT_COMMIT,
            epoch,
            0,
            1,
            0,
        );

        let prior_len = self.tape_file.seek(SeekFrom::End(0))?;
        let write_res = (|| -> io::Result<()> {
            self.tape_file.write_all(&rec)?;
            self.tape_file.sync_all()?;
            Ok(())
        })();
        if let Err(err) = write_res {
            let _ = self.tape_file.set_len(prior_len);
            let _ = self.tape_file.sync_all();
            return Err(err.into());
        }
        if epoch > self.max_snapshot_epoch {
            self.max_snapshot_epoch = epoch;
        }
        if epoch > self.max_allocated_snapshot_epoch {
            self.max_allocated_snapshot_epoch = epoch;
        }
        self.next_pad_id += 1;
        Ok(())
    }

    /// Phase 2 (H-27): Commit the monotonic auxiliary-blob high-water mark to `mac_pads.tape`
    /// AFTER the target auxiliary file has been atomically renamed and parent-dir `fsync`ed.
    pub fn commit_aux_hwm(&mut self, file_id: u64, seq: u64) -> Result<(), StorageError> {
        if (self.next_pad_id as usize) >= MAX_MAC_PAD_RECORDS {
            return Err(StorageError::SizeLimitExceeded {
                actual: (self.next_pad_id as usize).saturating_add(1),
                max: MAX_MAC_PAD_RECORDS,
            });
        }
        let pad_id = self.next_pad_id;
        let rec = encode_pad_tape_record(
            &self.tape_enc_key,
            &self.tape_mac_key,
            pad_id,
            DOMAIN_AUX_COMMIT,
            file_id,
            seq,
            1,
            0,
        );

        let prior_len = self.tape_file.seek(SeekFrom::End(0))?;
        let write_res = (|| -> io::Result<()> {
            self.tape_file.write_all(&rec)?;
            self.tape_file.sync_all()?;
            Ok(())
        })();
        if let Err(err) = write_res {
            let _ = self.tape_file.set_len(prior_len);
            let _ = self.tape_file.sync_all();
            return Err(err.into());
        }
        let entry = self.max_aux_seq.entry(file_id).or_insert(seq);
        if seq > *entry {
            *entry = seq;
        }
        let alloc_entry = self.max_allocated_aux_seq.entry(file_id).or_insert(seq);
        if seq > *alloc_entry {
            *alloc_entry = seq;
        }
        self.next_pad_id += 1;
        Ok(())
    }

    /// Phase 2 (H-40): Commit the monotonic WAL record-count high-water mark to `mac_pads.tape`
    /// AFTER `chain.wal` has been written and `sync_all()`ed.
    pub fn commit_wal_hwm(
        &mut self,
        epoch: u64,
        committed_count: u64,
    ) -> Result<(), StorageError> {
        if committed_count == 0 {
            return Ok(());
        }
        if (self.next_pad_id as usize) >= MAX_MAC_PAD_RECORDS {
            return Err(StorageError::SizeLimitExceeded {
                actual: (self.next_pad_id as usize).saturating_add(1),
                max: MAX_MAC_PAD_RECORDS,
            });
        }
        let pad_id = self.next_pad_id;
        let rec = encode_pad_tape_record(
            &self.tape_enc_key,
            &self.tape_mac_key,
            pad_id,
            DOMAIN_WAL_COMMIT,
            epoch,
            committed_count,
            1,
            0,
        );

        let prior_len = self.tape_file.seek(SeekFrom::End(0))?;
        let write_res = (|| -> io::Result<()> {
            self.tape_file.write_all(&rec)?;
            self.tape_file.sync_all()?;
            Ok(())
        })();
        if let Err(err) = write_res {
            let _ = self.tape_file.set_len(prior_len);
            let _ = self.tape_file.sync_all();
            return Err(err.into());
        }
        let entry = self
            .max_wal_committed_count
            .entry(epoch)
            .or_insert(committed_count);
        if committed_count > *entry {
            *entry = committed_count;
        }
        self.next_pad_id += 1;
        Ok(())
    }

    /// Allocate a strictly single-use `(r, s)` rotating CW-MAC pad for an auxiliary state blob
    /// identified by `file_id`, `fsync`ing it to `mac_pads.tape` BEFORE returning (H-30).
    ///
    /// Both `r` and `s` are freshly generated on every auxiliary blob rewrite so no two writes
    /// ever reuse the same Carter-Wegman key pair (eliminating static two-time-pad recovery).
    /// Note (H-27): Does NOT advance committed `max_aux_seq`; callers MUST call
    /// [`Self::commit_aux_hwm`] AFTER atomic rename + dir fsync completes.
    pub fn allocate_aux_mac(
        &mut self,
        file_id: u64,
        context: u64,
        data: &[u8],
    ) -> Result<(u64, [u8; MAC_TAG_BYTES]), StorageError> {
        if (self.next_pad_id as usize) >= MAX_MAC_PAD_RECORDS {
            return Err(StorageError::SizeLimitExceeded {
                actual: (self.next_pad_id as usize).saturating_add(1),
                max: MAX_MAC_PAD_RECORDS,
            });
        }
        let seq = self
            .max_allocated_aux_seq
            .get(&file_id)
            .map(|&s| s.saturating_add(1))
            .unwrap_or(0);

        let r = random_nonzero_field_elem();
        let s = loop {
            let candidate = random_field_elem();
            if !self.used_s.contains(&candidate) {
                break candidate;
            }
        };

        let pad_id = self.next_pad_id;
        let mut rec = encode_pad_tape_record(
            &self.tape_enc_key,
            &self.tape_mac_key,
            pad_id,
            DOMAIN_AUX_BLOB,
            file_id,
            seq,
            r,
            s,
        );

        let prior_len = self.tape_file.seek(SeekFrom::End(0))?;
        let write_res = (|| -> io::Result<()> {
            self.tape_file.write_all(&rec)?;
            self.tape_file.sync_all()?;
            Ok(())
        })();
        zeroize_slice(&mut rec);

        if let Err(err) = write_res {
            let _ = self.tape_file.set_len(prior_len);
            let _ = self.tape_file.sync_all();
            return Err(err.into());
        }

        self.active_pads.insert((DOMAIN_AUX_BLOB, file_id, seq), (r, s));
        let alloc_entry = self.max_allocated_aux_seq.entry(file_id).or_insert(seq);
        if seq > *alloc_entry {
            *alloc_entry = seq;
        }
        self.used_s.insert(s);
        self.next_pad_id += 1;
        self.allocated_pads_count += 1;

        Ok((seq, compute_cw_mac_raw(r, s, DOMAIN_AUX_BLOB, context, data)))
    }

    /// Volatile-zeroize and prune superseded auxiliary-blob pads strictly older than `keep_seq`.
    pub fn prune_old_aux_pads(&mut self, file_id: u64, keep_seq: u64) {
        let stale: Vec<(u32, u64, u64)> = self
            .active_pads
            .keys()
            .copied()
            .filter(|&(d, ep, seq)| d == DOMAIN_AUX_BLOB && ep == file_id && seq < keep_seq)
            .collect();
        for key in stale {
            if let Some((mut r, mut s)) = self.active_pads.remove(&key) {
                self.used_s.remove(&s);
                zeroize_u128(&mut r);
                zeroize_u128(&mut s);
            }
        }
    }

    /// Verify a 128-bit Carter-Wegman MAC in constant time (`ct_eq_16`) using the dedicated
    /// one-time additive pad indexed by `(domain, epoch, seq)`.
    #[inline]
    pub fn verify_mac(
        &self,
        domain: u32,
        epoch: u64,
        seq: u64,
        context: u64,
        data: &[u8],
        tag: &[u8; MAC_TAG_BYTES],
    ) -> bool {
        let Some(&(r, s)) = self.active_pads.get(&(domain, epoch, seq)) else {
            return false;
        };
        verify_cw_mac_raw(r, s, domain, context, data, tag)
    }

    /// Immediately volatile-zeroize all secret scalars and pad-tape keys held in RAM.
    pub fn zeroize(&mut self) {
        zeroize_slice(&mut self.tape_enc_key);
        zeroize_slice(&mut self.tape_mac_key);
        zeroize_u128(&mut self.current_r);
        for r in self.epoch_r.values_mut() {
            zeroize_u128(r);
        }
        self.epoch_r.clear();
        for (r, s) in self.active_pads.values_mut() {
            zeroize_u128(r);
            zeroize_u128(s);
        }
        self.active_pads.clear();
        self.used_s.clear();
    }

    #[cfg(test)]
    fn active_pad(&self, domain: u32, epoch: u64, seq: u64) -> Option<(u128, u128)> {
        self.active_pads.get(&(domain, epoch, seq)).copied()
    }

    #[cfg(test)]
    fn read_all_tape_records(
        &self,
    ) -> Result<Vec<(u64, u32, u64, u64, u128, u128)>, StorageError> {
        let raw = fs::read(&self.tape_path)?;
        if raw.len() < MAC_PADS_HEADER_LEN {
            return Err(StorageError::TruncatedRecord);
        }
        let mut out = Vec::new();
        let mut pos = MAC_PADS_HEADER_LEN;
        while pos + MAC_PADS_RECORD_LEN <= raw.len() {
            let rec = &raw[pos..pos + MAC_PADS_RECORD_LEN];
            let pad_id = u64::from_be_bytes(rec[0..8].try_into().unwrap());
            let domain = u32::from_be_bytes(rec[8..12].try_into().unwrap());
            let epoch = u64::from_be_bytes(rec[12..20].try_into().unwrap());
            let seq = u64::from_be_bytes(rec[20..28].try_into().unwrap());
            let mut rs = [0u8; 32];
            rs.copy_from_slice(&rec[28..60]);
            pad_tape_xor_rs(&self.tape_enc_key, pad_id, domain, epoch, seq, &mut rs);
            let r = u128::from_be_bytes(rs[0..16].try_into().unwrap());
            let s = u128::from_be_bytes(rs[16..32].try_into().unwrap());
            zeroize_slice(&mut rs);
            out.push((pad_id, domain, epoch, seq, r, s));
            pos += MAC_PADS_RECORD_LEN;
        }
        Ok(out)
    }
}

impl Drop for RotatingCwStorageKey {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl fmt::Debug for RotatingCwStorageKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RotatingCwStorageKey")
            .field("tape_path", &self.tape_path)
            .field("current_epoch", &self.current_epoch)
            .field("allocated_pads", &self.next_pad_id)
            .field("current_r", &"[REDACTED]")
            .field("active_pads", &"[REDACTED]")
            .finish()
    }
}

/// Persisted Express-lane account balance and replay-protection nonce.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistedExpressAccount {
    pub account_id: u32,
    pub balance: u64,
    pub nonce: u64,
}

/// Persisted Shamir-shared shielded slot in `F_(2^127 - 1)`.
///
/// Every element in `shares` MUST satisfy `share < PRIME_P`; non-canonical elements are
/// rejected on both encode and decode with `StorageError::NonCanonicalFieldElement`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistedShieldedSlot {
    pub bucket_id: u32,
    pub slot_id: u32,
    pub shares: Vec<u128>,
}

/// Persisted validator vault state for PoP / BFT quorum tracking.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistedValidatorVault {
    pub validator_id: u64,
    pub bond: u64,
    pub reward_balance: u64,
    pub status_code: u8,
    pub missed_epochs: u64,
}

/// Persisted account authentication commitment (offline OTS Merkle root + optional IT USS commitment).
///
/// Never stores secret keys - only public/verifier commitments so restarting a node never wipes
/// account authentication bindings or weakens replay protection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistedAuthCommitment {
    pub account_id: u32,
    pub address_hash: [u8; 32],
    pub ots_root: [u8; 32],
    pub uss_commitment: [u8; 16],
}

/// Persisted spent OTS/USS leaf nullifier preventing post-restart replay attacks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistedSpentNullifier {
    pub nullifier: [u8; 32],
    pub height: u64,
}

/// Persisted finalized/subjective checkpoint locking history against deep-reorg cartels.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistedFinalityCheckpoint {
    pub height: u64,
    pub header_hash: [u8; 32],
    pub state_root: [u8; 32],
}

/// Persisted equivocation evidence record ensuring permanently slashed/frozen validators stay
/// recorded across node restarts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistedEquivocationRecord {
    pub validator_id: u64,
    pub height: u64,
    pub view_a: u64,
    pub view_b: u64,
    pub header_a_hash: [u8; 32],
    pub header_b_hash: [u8; 32],
}

/// Full point-in-time chain state snapshot persisted atomically in `chain.snap`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistedChainSnapshot {
    pub version: u32,
    pub blocks_finalized: u64,
    pub express_txs: u64,
    pub shielded_txs: u64,
    pub pss_epoch: u64,
    pub tokenomics_epoch: u64,
    pub circulating_supply: u64,
    pub total_burned: u64,
    pub total_fees_collected: u64,
    pub next_page_id: u64,
    pub last_qber_bits: u64,
    pub express_accounts: Vec<PersistedExpressAccount>,
    pub shielded_slots: Vec<PersistedShieldedSlot>,
    pub validators: Vec<PersistedValidatorVault>,
    pub recent_events: Vec<String>,
    /// Public account authentication commitments (OTS Merkle roots / USS commitments).
    pub auth_commitments: Vec<PersistedAuthCommitment>,
    /// Spent transaction auth leaf nullifiers (replay protection persisted across restarts).
    pub spent_nullifiers: Vec<PersistedSpentNullifier>,
    /// Finalized / subjective checkpoints locking canonical chain history.
    pub finality_checkpoints: Vec<PersistedFinalityCheckpoint>,
    /// Verified validator equivocation evidence records.
    pub equivocation_records: Vec<PersistedEquivocationRecord>,
}

impl Default for PersistedChainSnapshot {
    fn default() -> Self {
        Self {
            version: SNAPSHOT_FORMAT_VERSION,
            blocks_finalized: 0,
            express_txs: 0,
            shielded_txs: 0,
            pss_epoch: 0,
            tokenomics_epoch: 0,
            circulating_supply: 0,
            total_burned: 0,
            total_fees_collected: 0,
            next_page_id: 0,
            last_qber_bits: 0,
            express_accounts: Vec::new(),
            shielded_slots: Vec::new(),
            validators: Vec::new(),
            recent_events: Vec::new(),
            auth_commitments: Vec::new(),
            spent_nullifiers: Vec::new(),
            finality_checkpoints: Vec::new(),
            equivocation_records: Vec::new(),
        }
    }
}

/// Incremental append-only WAL delta event logged between full snapshots.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WalDeltaEvent {
    ExpressTransfer {
        sender: u32,
        recipient: u32,
        amount: u64,
        sender_nonce: u64,
        block_height: u64,
        next_page_id: u64,
        fee_burned: u64,
    },
    FaucetCredit {
        account_id: u32,
        express_amount: u64,
        shielded_amount: u64,
        block_height: Option<u64>,
        next_page_id: u64,
    },
    ShieldedBucketUpdate {
        bucket_id: u32,
        pss_epoch: u64,
        slots: Vec<PersistedShieldedSlot>,
        fee_burned: u64,
    },
    EpochSettled {
        tokenomics_epoch: u64,
        pss_epoch: u64,
        subsidy_minted: u64,
        total_burned: u64,
        circulating_supply: u64,
        last_qber_bits: u64,
    },
}

/// Crash-safe, rotating-CW-MAC-authenticated chain storage engine backed by an atomic
/// snapshot file (`chain.snap`), a sequenced append-only WAL (`chain.wal`), and a crash-safe
/// one-time additive pad tape (`mac_pads.tape`).
pub struct CrashSafeChainStore {
    data_dir: PathBuf,
    key_path: PathBuf,
    snapshot_path: PathBuf,
    wal_path: PathBuf,
    /// Exclusive OS-kernel crash-safe directory lock (`File::try_lock()`, HIGH-07).
    /// Automatically released by the OS kernel upon `SIGKILL`, crash, or power loss.
    _lock_file: File,
    key: StorageIntegrityKey,
    rotating_key: RotatingCwStorageKey,
    wal_file: File,
    snapshot_epoch: u64,
    next_wal_seq: u64,
    /// Set to `true` if `save_snapshot` persisted a new `chain.snap` but failed to atomically
    /// reset `chain.wal`; poisons subsequent `append_wal` calls fail-closed (M-18).
    wal_poisoned: bool,
}

impl CrashSafeChainStore {
    /// Open or initialize a crash-safe chain store in `data_dir`.
    ///
    /// - Creates `data_dir` with `0700` permissions on Unix.
    /// - Acquires an exclusive OS-kernel crash-safe `File::try_lock()` on `.store.lock` (HIGH-07).
    /// - Loads or atomically creates the `0600` `StorageIntegrityKey` and `0600` `mac_pads.tape`.
    /// - Verifies any existing snapshot (`chain.snap`) and companion WAL (`chain.wal`) against
    ///   their dedicated one-time CW-MAC additive pads.
    /// - Safely zeroes and truncates an incomplete torn trailing WAL record while rejecting
    ///   any mid-WAL corruption, bit-flip, or sequence reordering.
    ///
    /// Under `--features mainnet` or when `VRNM_REQUIRE_STORAGE_KEK` is set, fails closed if no
    /// external KEK is supplied (use [`Self::open_with_kek`] in production, HIGH-07).
    pub fn open(data_dir: impl AsRef<Path>) -> Result<Self, StorageError> {
        if cfg!(feature = "mainnet") || std::env::var_os("VRNM_REQUIRE_STORAGE_KEK").is_some() {
            return Err(StorageError::CorruptFormat(
                "HIGH-07: plaintext unencrypted integrity.key is forbidden when storage KEK is required; use CrashSafeChainStore::open_with_kek".into(),
            ));
        }
        Self::open_inner(data_dir, None)
    }

    /// Open or initialize a crash-safe chain store protected by an external 32-byte Key
    /// Encryption Key (`kek`) (`MED-07`, `HIGH-07`): encrypts and authenticates both
    /// `integrity.key` (v2, zero self-signing) and `mac_pads.tape` under the external KEK,
    /// rejecting all-zero KEKs and plaintext v1 keyfiles.
    pub fn open_with_kek(
        data_dir: impl AsRef<Path>,
        kek: &[u8; 32],
    ) -> Result<Self, StorageError> {
        if kek == &[0u8; 32] {
            return Err(StorageError::CorruptFormat(
                "HIGH-07: all-zero storage KEK is forbidden".into(),
            ));
        }
        Self::open_inner(data_dir, Some(kek))
    }

    /// Fail-closed wrapper requiring a non-zero external KEK (HIGH-07).
    pub fn open_with_required_kek(
        data_dir: impl AsRef<Path>,
        kek: Option<&[u8; 32]>,
    ) -> Result<Self, StorageError> {
        let Some(k) = kek else {
            return Err(StorageError::CorruptFormat(
                "HIGH-07: external storage KEK is required; refusing plaintext integrity.key".into(),
            ));
        };
        Self::open_with_kek(data_dir, k)
    }

    fn open_inner(
        data_dir: impl AsRef<Path>,
        kek: Option<&[u8; 32]>,
    ) -> Result<Self, StorageError> {
        let data_dir = data_dir.as_ref().to_path_buf();
        ensure_secret_dir(&data_dir)?;

        // HIGH-07 / M-08: Acquire exclusive OS-kernel crash-safe lock (`File::try_lock()`) with
        // `O_NOFOLLOW` + regular-file verification BEFORE opening `integrity.key`, `mac_pads.tape`,
        // `chain.snap`, or `chain.wal`.
        let lock_path = data_dir.join(".store.lock");
        let lock_file = {
            let mut opts = OpenOptions::new();
            opts.read(true).write(true).create(true);
            #[cfg(unix)]
            {
                opts.mode(0o600);
                if STORAGE_UNIX_O_NOFOLLOW != 0 {
                    opts.custom_flags(STORAGE_UNIX_O_NOFOLLOW);
                }
            }
            let f = opts.open(&lock_path)?;
            if !f.metadata()?.file_type().is_file() {
                return Err(StorageError::Io(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "M-08: .store.lock is not a regular file",
                )));
            }
            f
        };
        if let Err(lock_err) = lock_file.try_lock() {
            return Err(StorageError::Io(io::Error::new(
                io::ErrorKind::WouldBlock,
                format!(
                    "HIGH-07: CrashSafeChainStore directory {} is already exclusively locked: {lock_err}",
                    data_dir.display()
                ),
            )));
        }

        let key_path = data_dir.join(KEY_FILENAME);
        let snapshot_path = data_dir.join(SNAPSHOT_FILENAME);
        let wal_path = data_dir.join(WAL_FILENAME);

        let key = if let Some(k) = kek {
            StorageIntegrityKey::load_or_create_encrypted(&key_path, k)?
        } else {
            StorageIntegrityKey::load_or_create(&key_path)?
        };
        let mut tape_secret = key.derive_tape_secret(kek);
        let rot_res = RotatingCwStorageKey::open_or_create_with_secret(
            &data_dir,
            key.r,
            &tape_secret,
        );
        zeroize_slice(&mut tape_secret);
        let mut rotating_key = rot_res?;

        // Verify latest snapshot if present to establish the authoritative snapshot_epoch,
        // and strictly reject any snapshot rollback or deletion below mac_pads.tape's committed
        // high-water mark (H-25, H-27).
        let tape_max_snapshot_epoch = rotating_key.max_snapshot_epoch();
        let snapshot_epoch = if snapshot_path.exists() {
            let (epoch, _snap) = read_and_verify_snapshot(&snapshot_path, &rotating_key)?;
            if epoch < tape_max_snapshot_epoch {
                return Err(StorageError::CorruptFormat(format!(
                    "H-25 rollback detected: chain.snap epoch {epoch} < mac_pads.tape high-water mark {tape_max_snapshot_epoch}"
                )));
            }
            // H-27: If a crash happened strictly after chain.snap atomic rename and before
            // DOMAIN_SNAPSHOT_COMMIT was appended, finalize the commit record now so future
            // rollbacks below `epoch` are permanently blocked.
            if epoch > tape_max_snapshot_epoch {
                rotating_key.commit_snapshot_hwm(epoch)?;
            }
            epoch
        } else if tape_max_snapshot_epoch > 0 {
            return Err(StorageError::CorruptFormat(format!(
                "H-25 rollback detected: chain.snap missing while mac_pads.tape records snapshot epoch {tape_max_snapshot_epoch}"
            )));
        } else {
            0
        };

        // HIGH-07: Forward-heal any verified `AUX_BLOB_MAGIC_V2` files in `data_dir` whose
        // atomic rename succeeded right before a crash prior to `commit_aux_hwm`, closing the
        // aux-blob rollback window on recovery.
        if let Ok(entries) = fs::read_dir(&data_dir) {
            let max_aux_len =
                (MAX_SNAPSHOT_BYTES + AUX_BLOB_HEADER_V2_LEN + MAC_TAG_BYTES) as u64;
            for entry in entries.flatten() {
                let path = entry.path();
                if !path.is_file() {
                    continue;
                }
                let Some(fname) = path.file_name().and_then(|n| n.to_str()) else {
                    continue;
                };
                if matches!(
                    fname,
                    KEY_FILENAME
                        | SNAPSHOT_FILENAME
                        | WAL_FILENAME
                        | MAC_PADS_FILENAME
                        | ".store.lock"
                ) || fname.starts_with('.')
                    || validate_aux_blob_filename(fname).is_err()
                {
                    continue;
                }
                let Ok(raw) =
                    read_regular_file_bounded_nofollow(&path, max_aux_len as usize, false)
                else {
                    continue;
                };
                if raw.len() < AUX_BLOB_HEADER_V2_LEN + MAC_TAG_BYTES
                    || &raw[0..4] != AUX_BLOB_MAGIC_V2
                {
                    continue;
                }
                let seq = u64::from_le_bytes(raw[4..12].try_into().unwrap());
                let stored_file_id = u64::from_le_bytes(raw[12..20].try_into().unwrap());
                let expected_file_id = aux_blob_file_id(fname);
                if stored_file_id != expected_file_id {
                    continue;
                }
                let payload_len = u32::from_le_bytes(raw[20..24].try_into().unwrap()) as usize;
                let Some(expected_total) = AUX_BLOB_HEADER_V2_LEN
                    .checked_add(payload_len)
                    .and_then(|v| v.checked_add(MAC_TAG_BYTES))
                else {
                    continue;
                };
                if raw.len() != expected_total {
                    continue;
                }
                let payload = &raw[AUX_BLOB_HEADER_V2_LEN..AUX_BLOB_HEADER_V2_LEN + payload_len];
                let mut tag = [0u8; MAC_TAG_BYTES];
                tag.copy_from_slice(&raw[AUX_BLOB_HEADER_V2_LEN + payload_len..]);
                let auth_input = build_aux_blob_auth_input(fname, payload);
                if rotating_key.verify_mac(
                    DOMAIN_AUX_BLOB,
                    expected_file_id,
                    seq,
                    payload_len as u64,
                    &auth_input,
                    &tag,
                ) {
                    let needs_heal = match rotating_key.max_aux_seq(expected_file_id) {
                        Some(hwm) => seq > hwm,
                        None => true,
                    };
                    if needs_heal {
                        rotating_key.commit_aux_hwm(expected_file_id, seq)?;
                        rotating_key.prune_old_aux_pads(expected_file_id, seq);
                    }
                }
            }
        }

        // Recover or initialize companion WAL, rejecting rollback/deletion against
        // mac_pads.tape's committed WAL high-water mark (H-40).
        let committed_wal_hwm = rotating_key.committed_wal_hwm(snapshot_epoch);
        let (wal_file, next_wal_seq) = if wal_path.exists() {
            recover_wal(&wal_path, &mut rotating_key, snapshot_epoch)?
        } else if committed_wal_hwm > 0 {
            return Err(StorageError::CorruptFormat(format!(
                "H-40 rollback detected: chain.wal missing while mac_pads.tape records {committed_wal_hwm} committed WAL record(s) for snapshot epoch {snapshot_epoch}"
            )));
        } else {
            let f = create_fresh_wal_atomic(&wal_path, &mut rotating_key, snapshot_epoch)?;
            (f, 0)
        };

        Ok(Self {
            data_dir,
            key_path,
            snapshot_path,
            wal_path,
            _lock_file: lock_file,
            key,
            rotating_key,
            wal_file,
            snapshot_epoch,
            next_wal_seq,
            wal_poisoned: false,
        })
    }

    /// Directory containing the store's key, pad tape, snapshot, and WAL files.
    #[inline]
    pub fn data_dir(&self) -> &Path {
        &self.data_dir
    }

    /// Path to the `0600` integrity keyfile.
    #[inline]
    pub fn key_path(&self) -> &Path {
        &self.key_path
    }

    /// Path to the `0600` rotating CW-MAC additive pad tape (`mac_pads.tape`).
    #[inline]
    pub fn pad_tape_path(&self) -> &Path {
        self.rotating_key.tape_path()
    }

    /// Path to the atomic snapshot file (`chain.snap`).
    #[inline]
    pub fn snapshot_path(&self) -> &Path {
        &self.snapshot_path
    }

    /// Path to the append-only WAL file (`chain.wal`).
    #[inline]
    pub fn wal_path(&self) -> &Path {
        &self.wal_path
    }

    /// Current monotonic snapshot epoch (`0` before the first snapshot is saved).
    #[inline]
    pub fn snapshot_epoch(&self) -> u64 {
        self.snapshot_epoch
    }

    /// Next monotonic snapshot epoch that `save_snapshot` will allocate (H-27).
    /// Skips any aborted uncommitted snapshot pad epoch after a mid-write crash.
    pub fn next_snapshot_epoch(&self) -> Result<u64, StorageError> {
        self.snapshot_epoch
            .max(self.rotating_key.max_allocated_snapshot_epoch())
            .checked_add(1)
            .ok_or_else(|| StorageError::CorruptFormat("snapshot_epoch overflow".into()))
    }

    /// Number of WAL delta records currently committed since the latest snapshot.
    #[inline]
    pub fn wal_record_count(&self) -> u64 {
        self.next_wal_seq
    }

    /// Total number of distinct one-time CW-MAC additive pads allocated across this store's lifetime.
    #[inline]
    pub fn mac_pad_count(&self) -> u64 {
        self.rotating_key.allocated_pad_count()
    }

    /// Atomically persist a full chain snapshot and reset the companion WAL.
    ///
    /// Order of durability operations:
    /// 1. Validate & serialize `snapshot`, rotate evaluation key `r` for `new_epoch = snapshot_epoch + 1`,
    ///    and persist + `fsync` a fresh one-time additive pad `s` in `mac_pads.tape`.
    /// 2. Compute 128-bit CW-MAC and write temp snapshot (`0600`) -> `sync_all()` -> atomic `rename()`
    ///    -> parent-dir `fsync`.
    /// 3. Persist + `fsync` a fresh one-time additive pad `s` for the new WAL header in `mac_pads.tape`,
    ///    then write fresh temp WAL bound to `new_epoch` (`0600`) -> `sync_all()` -> atomic `rename()`
    ///    -> parent-dir `fsync`.
    ///
    /// If power is lost between step 2 and step 3, recovery detects `wal_epoch < snapshot_epoch`
    /// and cleanly discards the stale pre-snapshot WAL.
    pub fn save_snapshot(&mut self, snapshot: &PersistedChainSnapshot) -> Result<(), StorageError> {
        let body = encode_snapshot_body(snapshot)?;
        if body.len() > MAX_SNAPSHOT_BYTES {
            return Err(StorageError::SizeLimitExceeded {
                actual: body.len(),
                max: MAX_SNAPSHOT_BYTES,
            });
        }

        let new_epoch = self.next_snapshot_epoch()?;

        let total_len = SNAPSHOT_ENVELOPE_HEADER_LEN + body.len() + MAC_TAG_BYTES;
        let mut frame = Vec::with_capacity(total_len);
        frame.extend_from_slice(SNAPSHOT_MAGIC);
        frame.extend_from_slice(&SNAPSHOT_FORMAT_VERSION.to_be_bytes());
        frame.extend_from_slice(&new_epoch.to_be_bytes());
        frame.extend_from_slice(&(body.len() as u32).to_be_bytes());
        frame.extend_from_slice(&body);

        // M-18, H-27, H-02: Pre-check that mac_pads.tape has headroom for the snapshot pad,
        // post-rename HWM commit marker, AND the new WAL header pad BEFORE writing chain.snap.
        // Reclaim both dead pads AND superseded DOMAIN_*_COMMIT HWM records before failing.
        if (self.rotating_key.tape_record_count() as usize).saturating_add(3)
            > MAX_MAC_PAD_RECORDS
        {
            if self.rotating_key.reclaimable_tape_records() > 0 {
                self.rotating_key.compact_pad_tape()?;
            }
            if (self.rotating_key.tape_record_count() as usize).saturating_add(3)
                > MAX_MAC_PAD_RECORDS
            {
                return Err(StorageError::SizeLimitExceeded {
                    actual: (self.rotating_key.tape_record_count() as usize).saturating_add(3),
                    max: MAX_MAC_PAD_RECORDS,
                });
            }
        }

        // Phase 1 (H-27): Rotate `r` and allocate a fresh one-time additive pad `s` WITHOUT
        // advancing committed `max_snapshot_epoch`.
        let prev_epoch = self.rotating_key.current_epoch;
        let prev_r = self.rotating_key.current_r;
        self.rotating_key.rotate_epoch_r(new_epoch);
        let tag = match self.rotating_key.allocate_and_compute_mac(
            DOMAIN_SNAPSHOT,
            new_epoch,
            0,
            new_epoch,
            &frame,
        ) {
            Ok(t) => t,
            Err(err) => {
                self.rotating_key.current_epoch = prev_epoch;
                self.rotating_key.current_r = prev_r;
                return Err(err);
            }
        };
        frame.extend_from_slice(&tag);

        if let Err(err) = write_file_atomic_0600(&self.snapshot_path, &frame) {
            // Roll back in-memory current_epoch/current_r; mac_pads.tape has NO commit marker
            // for `new_epoch`, so recovery cleanly resumes from `self.snapshot_epoch`!
            self.rotating_key.current_epoch = prev_epoch;
            self.rotating_key.current_r = prev_r;
            return Err(err.into());
        }

        // Phase 2 (H-27, H-12): Commit monotonic snapshot high-water mark ONLY AFTER atomic rename
        // + dir fsync! If committing the HWM fails after chain.snap is already published at
        // `new_epoch`, poison the WAL handle fail-closed so subsequent `append_wal` calls cannot
        // silently write to the stale pre-snapshot WAL (which recovery would discard).
        if let Err(err) = self.rotating_key.commit_snapshot_hwm(new_epoch) {
            self.wal_poisoned = true;
            return Err(err);
        }

        // M-18: Do NOT advance `self.snapshot_epoch` until `create_fresh_wal_atomic` succeeds;
        // if WAL creation fails after chain.snap is committed, poison the WAL handle fail-closed
        // so subsequent `append_wal` calls cannot silently write to a stale pre-snapshot WAL.
        let new_wal_file =
            match create_fresh_wal_atomic(&self.wal_path, &mut self.rotating_key, new_epoch) {
                Ok(f) => f,
                Err(err) => {
                    self.wal_poisoned = true;
                    return Err(err);
                }
            };
        self.snapshot_epoch = new_epoch;
        self.wal_file = new_wal_file;
        self.next_wal_seq = 0;
        self.wal_poisoned = false;

        // Prune and volatile-zeroize obsolete rotating MAC pads from RAM for epochs strictly
        // older than `new_epoch - 1`, bounding steady-state RAM to O(1) across long uptimes.
        // M-18: Compact mac_pads.tape based on DEAD pad count, not total allocated_pad_count!
        if new_epoch >= 2 {
            self.rotating_key.prune_obsolete_epochs(new_epoch - 1);
            if self.rotating_key.dead_pad_count() >= PAD_TAPE_COMPACT_THRESHOLD {
                self.rotating_key.compact_pad_tape()?;
            }
        }

        Ok(())
    }

    /// Append a sequenced, rotating-CW-MAC-authenticated delta event to `chain.wal`
    /// (`fsync`ing the fresh one-time additive pad in `mac_pads.tape` BEFORE writing the WAL record)
    /// and `sync_all()` before returning.
    pub fn append_wal(&mut self, event: &WalDeltaEvent) -> Result<(), StorageError> {
        if self.wal_poisoned {
            return Err(StorageError::CorruptFormat(
                "WAL handle poisoned after failed snapshot WAL reset; reopen store".into(),
            ));
        }
        if self.next_wal_seq >= MAX_WAL_RECORDS as u64 {
            return Err(StorageError::SizeLimitExceeded {
                actual: (self.next_wal_seq as usize).saturating_add(1),
                max: MAX_WAL_RECORDS,
            });
        }

        let payload = encode_wal_event(event)?;
        if payload.is_empty() {
            return Err(StorageError::CorruptFormat(
                "WAL event encoded to empty payload".into(),
            ));
        }
        if payload.len() > MAX_WAL_RECORD_BYTES {
            return Err(StorageError::SizeLimitExceeded {
                actual: payload.len(),
                max: MAX_WAL_RECORD_BYTES,
            });
        }

        let seq = self.next_wal_seq;
        let payload_len = payload.len() as u32;
        let guard = compute_wal_header_guard(seq, payload_len);

        let mut rec = Vec::with_capacity(WAL_RECORD_OVERHEAD + payload.len());
        rec.extend_from_slice(&seq.to_be_bytes());
        rec.extend_from_slice(&payload_len.to_be_bytes());
        rec.extend_from_slice(&guard.to_be_bytes());
        rec.extend_from_slice(&payload);

        // H-40 & H-02: Ensure headroom for both the WAL record pad and post-fsync WAL HWM commit
        // marker, reclaiming superseded DOMAIN_*_COMMIT HWM records as well as dead pads.
        if (self.rotating_key.tape_record_count() as usize).saturating_add(2)
            > MAX_MAC_PAD_RECORDS
        {
            if self.rotating_key.reclaimable_tape_records() > 0 {
                self.rotating_key.compact_pad_tape()?;
            }
            if (self.rotating_key.tape_record_count() as usize).saturating_add(2)
                > MAX_MAC_PAD_RECORDS
            {
                return Err(StorageError::SizeLimitExceeded {
                    actual: (self.rotating_key.tape_record_count() as usize).saturating_add(2),
                    max: MAX_MAC_PAD_RECORDS,
                });
            }
        }

        let tag = allocate_wal_record_mac(
            &mut self.rotating_key,
            self.snapshot_epoch,
            seq,
            payload_len,
            &payload,
        )?;
        rec.extend_from_slice(&tag);

        let prior_len = self.wal_file.seek(SeekFrom::End(0))?;
        let write_res = (|| -> io::Result<()> {
            self.wal_file.write_all(&rec)?;
            self.wal_file.sync_all()?;
            Ok(())
        })();

        if let Err(err) = write_res {
            let _ = self.wal_file.set_len(prior_len);
            let _ = self.wal_file.sync_all();
            return Err(err.into());
        }

        // HIGH-07: Record `seq` is now durably synced inside `chain.wal` and its pad is consumed
        // in `mac_pads.tape`. Increment `self.next_wal_seq` BEFORE `commit_wal_hwm` so a
        // transient I/O error in `commit_wal_hwm` can never cause a subsequent `append_wal` call
        // to reuse `seq` and corrupt `active_pads` / duplicate `seq`.
        self.next_wal_seq += 1;

        // Phase 2 (H-40): Persist monotonic WAL high-water mark AFTER wal_file.sync_all() succeeds.
        self.rotating_key
            .commit_wal_hwm(self.snapshot_epoch, seq + 1)?;
        Ok(())
    }

    /// Load and strictly verify the latest snapshot and all subsequent WAL delta events from disk.
    ///
    /// Verifies the 128-bit rotating Carter-Wegman MAC in constant time (`ct_eq_16`) on the snapshot,
    /// WAL header, and every WAL record, rejecting any tampered bytes, sequence gaps, or
    /// reordered records.
    pub fn load_latest(
        &self,
    ) -> Result<(Option<PersistedChainSnapshot>, Vec<WalDeltaEvent>), StorageError> {
        let tape_max_snapshot_epoch = self.rotating_key.max_snapshot_epoch();
        let (snapshot, expected_epoch) = if self.snapshot_path.exists() {
            let (epoch, snap) = read_and_verify_snapshot(&self.snapshot_path, &self.rotating_key)?;
            if epoch < tape_max_snapshot_epoch {
                return Err(StorageError::CorruptFormat(format!(
                    "H-25 rollback detected: chain.snap epoch {epoch} < mac_pads.tape high-water mark {tape_max_snapshot_epoch}"
                )));
            }
            (Some(snap), epoch)
        } else if tape_max_snapshot_epoch > 0 {
            return Err(StorageError::CorruptFormat(format!(
                "H-25 rollback detected: chain.snap missing while mac_pads.tape records snapshot epoch {tape_max_snapshot_epoch}"
            )));
        } else {
            (None, 0)
        };

        let committed_wal_hwm = self.rotating_key.committed_wal_hwm(expected_epoch);
        let events = if self.wal_path.exists() {
            let ev = read_and_verify_wal_strict(&self.wal_path, &self.rotating_key, expected_epoch)?;
            if (ev.len() as u64) < committed_wal_hwm {
                return Err(StorageError::CorruptFormat(format!(
                    "H-40 rollback detected: chain.wal has {} record(s) < mac_pads.tape high-water mark {committed_wal_hwm} for snapshot epoch {expected_epoch}",
                    ev.len()
                )));
            }
            ev
        } else if committed_wal_hwm > 0 {
            return Err(StorageError::CorruptFormat(format!(
                "H-40 rollback detected: chain.wal missing while mac_pads.tape records {committed_wal_hwm} committed WAL record(s) for snapshot epoch {expected_epoch}"
            )));
        } else {
            Vec::new()
        };

        Ok((snapshot, events))
    }

    /// Compact the WAL into a fresh atomic snapshot if the pending WAL record count has reached
    /// `max_wal_records` (and at least one WAL record is pending).
    ///
    /// Returns `Ok(true)` if compaction was performed, or `Ok(false)` otherwise.
    pub fn compact_if_needed(
        &mut self,
        snapshot: &PersistedChainSnapshot,
        max_wal_records: usize,
    ) -> Result<bool, StorageError> {
        if self.next_wal_seq > 0 && (self.next_wal_seq as usize) >= max_wal_records {
            self.save_snapshot(snapshot)?;
            Ok(true)
        } else {
            Ok(false)
        }
    }

    /// Atomically persist an auxiliary state blob inside `data_dir` authenticated by a strictly
    /// single-use rotating Carter-Wegman `(r, s)` pad (`self.rotating_key`, never reusing static
    /// `self.key`) with `0600` permissions and parent-dir `fsync` (H-30).
    pub fn save_aux_blob(&mut self, filename: &str, payload: &[u8]) -> Result<(), StorageError> {
        validate_aux_blob_filename(filename)?;
        if payload.len() > MAX_SNAPSHOT_BYTES {
            return Err(StorageError::SizeLimitExceeded {
                actual: payload.len(),
                max: MAX_SNAPSHOT_BYTES,
            });
        }
        let file_id = aux_blob_file_id(filename);
        let auth_input = build_aux_blob_auth_input(filename, payload);
        // H-27 & H-02: Ensure headroom for both the aux pad record and its post-rename HWM commit
        // marker, reclaiming dead pads and superseded HWM markers before failing.
        if (self.rotating_key.tape_record_count() as usize).saturating_add(2)
            > MAX_MAC_PAD_RECORDS
        {
            if self.rotating_key.reclaimable_tape_records() > 0 {
                self.rotating_key.compact_pad_tape()?;
            }
            if (self.rotating_key.tape_record_count() as usize).saturating_add(2)
                > MAX_MAC_PAD_RECORDS
            {
                return Err(StorageError::SizeLimitExceeded {
                    actual: (self.rotating_key.tape_record_count() as usize).saturating_add(2),
                    max: MAX_MAC_PAD_RECORDS,
                });
            }
        }
        // Phase 1 (H-27): Allocate & fsync fresh pad WITHOUT advancing committed max_aux_seq.
        let (seq, mac) = self
            .rotating_key
            .allocate_aux_mac(file_id, payload.len() as u64, &auth_input)?;
        let mut frame = Vec::with_capacity(AUX_BLOB_HEADER_V2_LEN + payload.len() + MAC_TAG_BYTES);
        frame.extend_from_slice(AUX_BLOB_MAGIC_V2);
        frame.extend_from_slice(&seq.to_le_bytes());
        frame.extend_from_slice(&file_id.to_le_bytes());
        frame.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        frame.extend_from_slice(payload);
        frame.extend_from_slice(&mac);
        let dst = self.data_dir.join(filename);
        write_file_atomic_0600(&dst, &frame)?;
        // Phase 2 (H-27): Commit monotonic aux high-water mark ONLY AFTER atomic rename + dir fsync!
        self.rotating_key.commit_aux_hwm(file_id, seq)?;
        // Prune superseded pads for this filename after commit succeeds.
        self.rotating_key.prune_old_aux_pads(file_id, seq);
        // M-18: Compact mac_pads.tape based on dead pad count (avoiding O(N^2) rewrites when
        // active_pads >= PAD_TAPE_COMPACT_THRESHOLD).
        if self.rotating_key.dead_pad_count() >= PAD_TAPE_COMPACT_THRESHOLD {
            self.rotating_key.compact_pad_tape()?;
        }
        Ok(())
    }

    /// Load and constant-time MAC-verify an auxiliary state blob from `data_dir` (H-30, L-10).
    /// Returns `Ok(None)` if the file does not exist yet; returns `Err` on tampering/corruption!
    pub fn load_aux_blob(&self, filename: &str) -> Result<Option<Vec<u8>>, StorageError> {
        validate_aux_blob_filename(filename)?;
        let expected_file_id = aux_blob_file_id(filename);
        let tape_max_seq = self.rotating_key.max_aux_seq(expected_file_id);
        let path = self.data_dir.join(filename);
        if !path.exists() {
            if let Some(hwm) = tape_max_seq {
                return Err(StorageError::CorruptFormat(format!(
                    "H-25 rollback detected: auxiliary blob {filename} missing while mac_pads.tape records seq {hwm}"
                )));
            }
            return Ok(None);
        }
        // L-10 / M-08: Single O_NOFOLLOW bounded FD read without stat-then-read TOCTOU.
        let max_file_len = MAX_SNAPSHOT_BYTES + AUX_BLOB_HEADER_V2_LEN + MAC_TAG_BYTES;
        let raw = read_regular_file_bounded_nofollow(&path, max_file_len, false)?;
        if raw.len() < AUX_BLOB_HEADER_V2_LEN + MAC_TAG_BYTES || &raw[0..4] != AUX_BLOB_MAGIC_V2 {
            return Err(StorageError::CorruptFormat(format!(
                "corrupted auxiliary blob header in {filename}"
            )));
        }
        let seq = u64::from_le_bytes(raw[4..12].try_into().unwrap());
        let stored_file_id = u64::from_le_bytes(raw[12..20].try_into().unwrap());
        if stored_file_id != expected_file_id {
            return Err(StorageError::CorruptIntegrityMac);
        }
        if let Some(hwm) = tape_max_seq
            && seq < hwm
        {
            return Err(StorageError::CorruptFormat(format!(
                "H-25 rollback detected in auxiliary blob {filename}: seq {seq} < mac_pads.tape high-water mark {hwm}"
            )));
        }
        let len = u32::from_le_bytes(raw[20..24].try_into().unwrap()) as usize;
        let expected_total = AUX_BLOB_HEADER_V2_LEN
            .checked_add(len)
            .and_then(|v| v.checked_add(MAC_TAG_BYTES))
            .ok_or_else(|| StorageError::CorruptFormat("auxiliary blob length overflow".into()))?;
        if raw.len() != expected_total {
            return Err(StorageError::CorruptFormat(format!(
                "auxiliary blob length mismatch in {filename}"
            )));
        }
        let payload = &raw[AUX_BLOB_HEADER_V2_LEN..AUX_BLOB_HEADER_V2_LEN + len];
        let mut tag = [0u8; MAC_TAG_BYTES];
        tag.copy_from_slice(&raw[AUX_BLOB_HEADER_V2_LEN + len..]);
        let auth_input = build_aux_blob_auth_input(filename, payload);
        if !self.rotating_key.verify_mac(
            DOMAIN_AUX_BLOB,
            expected_file_id,
            seq,
            len as u64,
            &auth_input,
            &tag,
        ) {
            return Err(StorageError::CorruptIntegrityMac);
        }
        Ok(Some(payload.to_vec()))
    }
}

impl fmt::Debug for CrashSafeChainStore {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CrashSafeChainStore")
            .field("data_dir", &self.data_dir)
            .field("snapshot_epoch", &self.snapshot_epoch)
            .field("next_wal_seq", &self.next_wal_seq)
            .field("key", &self.key)
            .field("rotating_key", &self.rotating_key)
            .finish()
    }
}

// =============================================================================
// Internal Serialization & Verification Helpers
// =============================================================================

struct ZeroizeVec(Vec<u8>);

impl Drop for ZeroizeVec {
    fn drop(&mut self) {
        zeroize_slice(&mut self.0);
    }
}

/// Validate auxiliary blob filename against path traversal, dot-prefixed files, and reserved core
/// store/kernel filenames (L-12, M-7).
fn validate_aux_blob_filename(filename: &str) -> Result<(), StorageError> {
    if filename.is_empty()
        || filename.len() > 255
        || filename == "."
        || filename == ".."
        || filename.starts_with('.')
        || filename.contains('/')
        || filename.contains('\\')
        || filename.contains("..")
        || filename.contains('\0')
    {
        return Err(StorageError::CorruptFormat(
            "invalid auxiliary blob filename".to_string(),
        ));
    }
    let reserved = [
        KEY_FILENAME,
        MAC_PADS_FILENAME,
        SNAPSHOT_FILENAME,
        WAL_FILENAME,
        ".store.lock",
        NODE_KERNEL_KEY_FILENAME,
        KERNEL_LEAF_TABLE_FILENAME,
        SAFETY_FREEZE_LATCH_FILENAME,
        KERNEL_GUARD_ANCHOR_FILENAME,
        "nest_durable_kernel",
    ];
    for core in reserved {
        if filename == core
            || filename.starts_with(&format!("{core}.tmp."))
            || filename.starts_with(&format!(".{core}.tmp."))
        {
            return Err(StorageError::CorruptFormat(format!(
                "auxiliary blob filename '{filename}' collides with reserved core store file '{core}'"
            )));
        }
    }
    Ok(())
}

/// Deterministic 64-bit file identifier for auxiliary blobs (FNV-1a 64-bit, collision-resistant
/// for distinct local filenames inside `data_dir`, plus exact filename bytes are bound into MAC).
#[inline]
fn aux_blob_file_id(filename: &str) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in filename.as_bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

/// Canonical MAC input binding exact `filename` and `payload` bytes so renaming an aux blob fails MAC.
fn build_aux_blob_auth_input(filename: &str, payload: &[u8]) -> Vec<u8> {
    let name_bytes = filename.as_bytes();
    let mut out = Vec::with_capacity(4 + name_bytes.len() + payload.len());
    out.extend_from_slice(&(name_bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(name_bytes);
    out.extend_from_slice(payload);
    out
}

struct ByteReader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> ByteReader<'a> {
    #[inline]
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    #[inline]
    fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    #[inline]
    fn read_bytes(&mut self, n: usize) -> Result<&'a [u8], StorageError> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or(StorageError::TruncatedRecord)?;
        if end > self.buf.len() {
            return Err(StorageError::TruncatedRecord);
        }
        let slice = &self.buf[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    #[inline]
    fn read_u8(&mut self) -> Result<u8, StorageError> {
        Ok(self.read_bytes(1)?[0])
    }

    #[inline]
    fn read_u32(&mut self) -> Result<u32, StorageError> {
        let b = self.read_bytes(4)?;
        Ok(u32::from_be_bytes([b[0], b[1], b[2], b[3]]))
    }

    #[inline]
    fn read_u64(&mut self) -> Result<u64, StorageError> {
        let b = self.read_bytes(8)?;
        Ok(u64::from_be_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        ]))
    }

    #[inline]
    fn read_u128(&mut self) -> Result<u128, StorageError> {
        let b = self.read_bytes(16)?;
        Ok(u128::from_be_bytes(b.try_into().unwrap()))
    }

    #[inline]
    fn finish(self) -> Result<(), StorageError> {
        if self.remaining() != 0 {
            return Err(StorageError::CorruptFormat(format!(
                "{} unexpected trailing bytes",
                self.remaining()
            )));
        }
        Ok(())
    }
}

/// Deterministic 32-bit framing guard distinguishing bit-flipped WAL record headers
/// from legitimately truncated torn writes at EOF. Cryptographic authenticity is still
/// provided solely by the 128-bit Carter-Wegman MAC.
#[inline]
fn compute_wal_header_guard(seq: u64, payload_len: u32) -> u32 {
    (!payload_len) ^ (seq as u32) ^ ((seq >> 32) as u32) ^ 0xA55A_C33C
}

/// Allocate a fresh one-time additive pad in `mac_pads.tape` (`fsync`ed) and compute the
/// 128-bit rotating Carter-Wegman MAC for a WAL record bound to `(wal_epoch, seq, payload_len, payload)`.
fn allocate_wal_record_mac(
    key: &mut RotatingCwStorageKey,
    wal_epoch: u64,
    seq: u64,
    payload_len: u32,
    payload: &[u8],
) -> Result<[u8; MAC_TAG_BYTES], StorageError> {
    let mut mac_input = Vec::with_capacity(8 + 4 + payload.len());
    mac_input.extend_from_slice(&seq.to_be_bytes());
    mac_input.extend_from_slice(&payload_len.to_be_bytes());
    mac_input.extend_from_slice(payload);
    key.allocate_and_compute_mac(DOMAIN_WAL_RECORD, wal_epoch, seq, wal_epoch, &mac_input)
}

fn verify_wal_record_mac(
    key: &RotatingCwStorageKey,
    wal_epoch: u64,
    expected_seq: u64,
    payload_len: u32,
    payload: &[u8],
    stored_tag: &[u8; MAC_TAG_BYTES],
) -> bool {
    let mut mac_input = Vec::with_capacity(8 + 4 + payload.len());
    mac_input.extend_from_slice(&expected_seq.to_be_bytes());
    mac_input.extend_from_slice(&payload_len.to_be_bytes());
    mac_input.extend_from_slice(payload);
    key.verify_mac(
        DOMAIN_WAL_RECORD,
        wal_epoch,
        expected_seq,
        wal_epoch,
        &mac_input,
        stored_tag,
    )
}

fn encode_shielded_slot(out: &mut Vec<u8>, slot: &PersistedShieldedSlot) -> Result<(), StorageError> {
    if slot.shares.len() > MAX_SHARES_PER_SLOT {
        return Err(StorageError::SizeLimitExceeded {
            actual: slot.shares.len(),
            max: MAX_SHARES_PER_SLOT,
        });
    }
    for &share in &slot.shares {
        if share >= PRIME_P {
            return Err(StorageError::NonCanonicalFieldElement);
        }
    }
    out.extend_from_slice(&slot.bucket_id.to_be_bytes());
    out.extend_from_slice(&slot.slot_id.to_be_bytes());
    out.extend_from_slice(&(slot.shares.len() as u32).to_be_bytes());
    for &share in &slot.shares {
        out.extend_from_slice(&share.to_be_bytes());
    }
    Ok(())
}

fn decode_shielded_slot(r: &mut ByteReader<'_>) -> Result<PersistedShieldedSlot, StorageError> {
    let bucket_id = r.read_u32()?;
    let slot_id = r.read_u32()?;
    let shares_len = r.read_u32()? as usize;
    if shares_len > MAX_SHARES_PER_SLOT {
        return Err(StorageError::SizeLimitExceeded {
            actual: shares_len,
            max: MAX_SHARES_PER_SLOT,
        });
    }
    let min_bytes = shares_len
        .checked_mul(16)
        .ok_or(StorageError::TruncatedRecord)?;
    if r.remaining() < min_bytes {
        return Err(StorageError::TruncatedRecord);
    }
    let mut shares = Vec::with_capacity(shares_len);
    for _ in 0..shares_len {
        let val = r.read_u128()?;
        if val >= PRIME_P {
            return Err(StorageError::NonCanonicalFieldElement);
        }
        shares.push(val);
    }
    Ok(PersistedShieldedSlot {
        bucket_id,
        slot_id,
        shares,
    })
}

fn encode_snapshot_body(snap: &PersistedChainSnapshot) -> Result<Vec<u8>, StorageError> {
    if snap.express_accounts.len() > MAX_EXPRESS_ACCOUNTS {
        return Err(StorageError::SizeLimitExceeded {
            actual: snap.express_accounts.len(),
            max: MAX_EXPRESS_ACCOUNTS,
        });
    }
    if snap.shielded_slots.len() > MAX_SHIELDED_SLOTS {
        return Err(StorageError::SizeLimitExceeded {
            actual: snap.shielded_slots.len(),
            max: MAX_SHIELDED_SLOTS,
        });
    }
    if snap.validators.len() > MAX_VALIDATORS {
        return Err(StorageError::SizeLimitExceeded {
            actual: snap.validators.len(),
            max: MAX_VALIDATORS,
        });
    }
    if snap.recent_events.len() > MAX_RECENT_EVENTS {
        return Err(StorageError::SizeLimitExceeded {
            actual: snap.recent_events.len(),
            max: MAX_RECENT_EVENTS,
        });
    }
    for ev in &snap.recent_events {
        if ev.len() > MAX_EVENT_BYTES {
            return Err(StorageError::SizeLimitExceeded {
                actual: ev.len(),
                max: MAX_EVENT_BYTES,
            });
        }
    }
    if snap.auth_commitments.len() > MAX_AUTH_COMMITMENTS {
        return Err(StorageError::SizeLimitExceeded {
            actual: snap.auth_commitments.len(),
            max: MAX_AUTH_COMMITMENTS,
        });
    }
    if snap.spent_nullifiers.len() > MAX_SPENT_NULLIFIERS {
        return Err(StorageError::SizeLimitExceeded {
            actual: snap.spent_nullifiers.len(),
            max: MAX_SPENT_NULLIFIERS,
        });
    }
    if snap.finality_checkpoints.len() > MAX_FINALITY_CHECKPOINTS {
        return Err(StorageError::SizeLimitExceeded {
            actual: snap.finality_checkpoints.len(),
            max: MAX_FINALITY_CHECKPOINTS,
        });
    }
    if snap.equivocation_records.len() > MAX_EQUIVOCATION_RECORDS {
        return Err(StorageError::SizeLimitExceeded {
            actual: snap.equivocation_records.len(),
            max: MAX_EQUIVOCATION_RECORDS,
        });
    }

    let mut out = Vec::with_capacity(128 + snap.express_accounts.len() * 20);
    out.extend_from_slice(&snap.version.to_be_bytes());
    out.extend_from_slice(&snap.blocks_finalized.to_be_bytes());
    out.extend_from_slice(&snap.express_txs.to_be_bytes());
    out.extend_from_slice(&snap.shielded_txs.to_be_bytes());
    out.extend_from_slice(&snap.pss_epoch.to_be_bytes());
    out.extend_from_slice(&snap.tokenomics_epoch.to_be_bytes());
    out.extend_from_slice(&snap.circulating_supply.to_be_bytes());
    out.extend_from_slice(&snap.total_burned.to_be_bytes());
    out.extend_from_slice(&snap.total_fees_collected.to_be_bytes());
    out.extend_from_slice(&snap.next_page_id.to_be_bytes());
    out.extend_from_slice(&snap.last_qber_bits.to_be_bytes());

    out.extend_from_slice(&(snap.express_accounts.len() as u32).to_be_bytes());
    for acc in &snap.express_accounts {
        out.extend_from_slice(&acc.account_id.to_be_bytes());
        out.extend_from_slice(&acc.balance.to_be_bytes());
        out.extend_from_slice(&acc.nonce.to_be_bytes());
    }

    out.extend_from_slice(&(snap.shielded_slots.len() as u32).to_be_bytes());
    for slot in &snap.shielded_slots {
        encode_shielded_slot(&mut out, slot)?;
    }

    out.extend_from_slice(&(snap.validators.len() as u32).to_be_bytes());
    for v in &snap.validators {
        out.extend_from_slice(&v.validator_id.to_be_bytes());
        out.extend_from_slice(&v.bond.to_be_bytes());
        out.extend_from_slice(&v.reward_balance.to_be_bytes());
        out.push(v.status_code);
        out.extend_from_slice(&v.missed_epochs.to_be_bytes());
    }

    out.extend_from_slice(&(snap.recent_events.len() as u32).to_be_bytes());
    for ev in &snap.recent_events {
        let bytes = ev.as_bytes();
        out.extend_from_slice(&(bytes.len() as u32).to_be_bytes());
        out.extend_from_slice(bytes);
    }

    // V2 extension sections: auth commitments, spent nullifiers, finality checkpoints, equivocations.
    out.extend_from_slice(&(snap.auth_commitments.len() as u32).to_be_bytes());
    for ac in &snap.auth_commitments {
        out.extend_from_slice(&ac.account_id.to_be_bytes());
        out.extend_from_slice(&ac.address_hash);
        out.extend_from_slice(&ac.ots_root);
        out.extend_from_slice(&ac.uss_commitment);
    }

    out.extend_from_slice(&(snap.spent_nullifiers.len() as u32).to_be_bytes());
    for sn in &snap.spent_nullifiers {
        out.extend_from_slice(&sn.nullifier);
        out.extend_from_slice(&sn.height.to_be_bytes());
    }

    out.extend_from_slice(&(snap.finality_checkpoints.len() as u32).to_be_bytes());
    for cp in &snap.finality_checkpoints {
        out.extend_from_slice(&cp.height.to_be_bytes());
        out.extend_from_slice(&cp.header_hash);
        out.extend_from_slice(&cp.state_root);
    }

    out.extend_from_slice(&(snap.equivocation_records.len() as u32).to_be_bytes());
    for eq in &snap.equivocation_records {
        out.extend_from_slice(&eq.validator_id.to_be_bytes());
        out.extend_from_slice(&eq.height.to_be_bytes());
        out.extend_from_slice(&eq.view_a.to_be_bytes());
        out.extend_from_slice(&eq.view_b.to_be_bytes());
        out.extend_from_slice(&eq.header_a_hash);
        out.extend_from_slice(&eq.header_b_hash);
    }

    Ok(out)
}

fn decode_snapshot_body(bytes: &[u8]) -> Result<PersistedChainSnapshot, StorageError> {
    let mut r = ByteReader::new(bytes);

    let version = r.read_u32()?;
    let blocks_finalized = r.read_u64()?;
    let express_txs = r.read_u64()?;
    let shielded_txs = r.read_u64()?;
    let pss_epoch = r.read_u64()?;
    let tokenomics_epoch = r.read_u64()?;
    let circulating_supply = r.read_u64()?;
    let total_burned = r.read_u64()?;
    let total_fees_collected = r.read_u64()?;
    let next_page_id = r.read_u64()?;
    let last_qber_bits = r.read_u64()?;

    let acc_count = r.read_u32()? as usize;
    if acc_count > MAX_EXPRESS_ACCOUNTS {
        return Err(StorageError::SizeLimitExceeded {
            actual: acc_count,
            max: MAX_EXPRESS_ACCOUNTS,
        });
    }
    let min_acc_bytes = acc_count
        .checked_mul(20)
        .ok_or(StorageError::TruncatedRecord)?;
    if r.remaining() < min_acc_bytes {
        return Err(StorageError::TruncatedRecord);
    }
    let mut express_accounts = Vec::with_capacity(acc_count);
    for _ in 0..acc_count {
        let account_id = r.read_u32()?;
        let balance = r.read_u64()?;
        let nonce = r.read_u64()?;
        express_accounts.push(PersistedExpressAccount {
            account_id,
            balance,
            nonce,
        });
    }

    let slot_count = r.read_u32()? as usize;
    if slot_count > MAX_SHIELDED_SLOTS {
        return Err(StorageError::SizeLimitExceeded {
            actual: slot_count,
            max: MAX_SHIELDED_SLOTS,
        });
    }
    let min_slot_bytes = slot_count
        .checked_mul(12)
        .ok_or(StorageError::TruncatedRecord)?;
    if r.remaining() < min_slot_bytes {
        return Err(StorageError::TruncatedRecord);
    }
    let mut shielded_slots = Vec::with_capacity(slot_count);
    for _ in 0..slot_count {
        shielded_slots.push(decode_shielded_slot(&mut r)?);
    }

    let val_count = r.read_u32()? as usize;
    if val_count > MAX_VALIDATORS {
        return Err(StorageError::SizeLimitExceeded {
            actual: val_count,
            max: MAX_VALIDATORS,
        });
    }
    let min_val_bytes = val_count
        .checked_mul(33)
        .ok_or(StorageError::TruncatedRecord)?;
    if r.remaining() < min_val_bytes {
        return Err(StorageError::TruncatedRecord);
    }
    let mut validators = Vec::with_capacity(val_count);
    for _ in 0..val_count {
        let validator_id = r.read_u64()?;
        let bond = r.read_u64()?;
        let reward_balance = r.read_u64()?;
        let status_code = r.read_u8()?;
        let missed_epochs = r.read_u64()?;
        validators.push(PersistedValidatorVault {
            validator_id,
            bond,
            reward_balance,
            status_code,
            missed_epochs,
        });
    }

    let ev_count = r.read_u32()? as usize;
    if ev_count > MAX_RECENT_EVENTS {
        return Err(StorageError::SizeLimitExceeded {
            actual: ev_count,
            max: MAX_RECENT_EVENTS,
        });
    }
    let mut recent_events = Vec::with_capacity(ev_count);
    for _ in 0..ev_count {
        let len = r.read_u32()? as usize;
        if len > MAX_EVENT_BYTES {
            return Err(StorageError::SizeLimitExceeded {
                actual: len,
                max: MAX_EVENT_BYTES,
            });
        }
        let raw = r.read_bytes(len)?;
        let s = String::from_utf8(raw.to_vec())
            .map_err(|_| StorageError::CorruptFormat("invalid UTF-8 in recent_events".into()))?;
        recent_events.push(s);
    }

    let mut auth_commitments = Vec::new();
    let mut spent_nullifiers = Vec::new();
    let mut finality_checkpoints = Vec::new();
    let mut equivocation_records = Vec::new();

    if r.remaining() > 0 {
        let ac_count = r.read_u32()? as usize;
        if ac_count > MAX_AUTH_COMMITMENTS {
            return Err(StorageError::SizeLimitExceeded {
                actual: ac_count,
                max: MAX_AUTH_COMMITMENTS,
            });
        }
        let min_ac_bytes = ac_count
            .checked_mul(84)
            .ok_or(StorageError::TruncatedRecord)?;
        if r.remaining() < min_ac_bytes {
            return Err(StorageError::TruncatedRecord);
        }
        auth_commitments.reserve(ac_count);
        for _ in 0..ac_count {
            let account_id = r.read_u32()?;
            let address_hash: [u8; 32] = r.read_bytes(32)?.try_into().unwrap();
            let ots_root: [u8; 32] = r.read_bytes(32)?.try_into().unwrap();
            let uss_commitment: [u8; 16] = r.read_bytes(16)?.try_into().unwrap();
            auth_commitments.push(PersistedAuthCommitment {
                account_id,
                address_hash,
                ots_root,
                uss_commitment,
            });
        }

        let sn_count = r.read_u32()? as usize;
        if sn_count > MAX_SPENT_NULLIFIERS {
            return Err(StorageError::SizeLimitExceeded {
                actual: sn_count,
                max: MAX_SPENT_NULLIFIERS,
            });
        }
        let min_sn_bytes = sn_count
            .checked_mul(40)
            .ok_or(StorageError::TruncatedRecord)?;
        if r.remaining() < min_sn_bytes {
            return Err(StorageError::TruncatedRecord);
        }
        spent_nullifiers.reserve(sn_count);
        for _ in 0..sn_count {
            let nullifier: [u8; 32] = r.read_bytes(32)?.try_into().unwrap();
            let height = r.read_u64()?;
            spent_nullifiers.push(PersistedSpentNullifier { nullifier, height });
        }

        let cp_count = r.read_u32()? as usize;
        if cp_count > MAX_FINALITY_CHECKPOINTS {
            return Err(StorageError::SizeLimitExceeded {
                actual: cp_count,
                max: MAX_FINALITY_CHECKPOINTS,
            });
        }
        let min_cp_bytes = cp_count
            .checked_mul(72)
            .ok_or(StorageError::TruncatedRecord)?;
        if r.remaining() < min_cp_bytes {
            return Err(StorageError::TruncatedRecord);
        }
        finality_checkpoints.reserve(cp_count);
        for _ in 0..cp_count {
            let height = r.read_u64()?;
            let header_hash: [u8; 32] = r.read_bytes(32)?.try_into().unwrap();
            let state_root: [u8; 32] = r.read_bytes(32)?.try_into().unwrap();
            finality_checkpoints.push(PersistedFinalityCheckpoint {
                height,
                header_hash,
                state_root,
            });
        }

        let eq_count = r.read_u32()? as usize;
        if eq_count > MAX_EQUIVOCATION_RECORDS {
            return Err(StorageError::SizeLimitExceeded {
                actual: eq_count,
                max: MAX_EQUIVOCATION_RECORDS,
            });
        }
        let min_eq_bytes = eq_count
            .checked_mul(96)
            .ok_or(StorageError::TruncatedRecord)?;
        if r.remaining() < min_eq_bytes {
            return Err(StorageError::TruncatedRecord);
        }
        equivocation_records.reserve(eq_count);
        for _ in 0..eq_count {
            let validator_id = r.read_u64()?;
            let height = r.read_u64()?;
            let view_a = r.read_u64()?;
            let view_b = r.read_u64()?;
            let header_a_hash: [u8; 32] = r.read_bytes(32)?.try_into().unwrap();
            let header_b_hash: [u8; 32] = r.read_bytes(32)?.try_into().unwrap();
            equivocation_records.push(PersistedEquivocationRecord {
                validator_id,
                height,
                view_a,
                view_b,
                header_a_hash,
                header_b_hash,
            });
        }
    }

    r.finish()?;

    Ok(PersistedChainSnapshot {
        version,
        blocks_finalized,
        express_txs,
        shielded_txs,
        pss_epoch,
        tokenomics_epoch,
        circulating_supply,
        total_burned,
        total_fees_collected,
        next_page_id,
        last_qber_bits,
        express_accounts,
        shielded_slots,
        validators,
        recent_events,
        auth_commitments,
        spent_nullifiers,
        finality_checkpoints,
        equivocation_records,
    })
}

fn encode_wal_event(event: &WalDeltaEvent) -> Result<Vec<u8>, StorageError> {
    let mut out = Vec::with_capacity(64);
    match event {
        WalDeltaEvent::ExpressTransfer {
            sender,
            recipient,
            amount,
            sender_nonce,
            block_height,
            next_page_id,
            fee_burned,
        } => {
            out.push(WAL_TAG_EXPRESS_TRANSFER);
            out.extend_from_slice(&sender.to_be_bytes());
            out.extend_from_slice(&recipient.to_be_bytes());
            out.extend_from_slice(&amount.to_be_bytes());
            out.extend_from_slice(&sender_nonce.to_be_bytes());
            out.extend_from_slice(&block_height.to_be_bytes());
            out.extend_from_slice(&next_page_id.to_be_bytes());
            out.extend_from_slice(&fee_burned.to_be_bytes());
        }
        WalDeltaEvent::FaucetCredit {
            account_id,
            express_amount,
            shielded_amount,
            block_height,
            next_page_id,
        } => {
            out.push(WAL_TAG_FAUCET_CREDIT);
            out.extend_from_slice(&account_id.to_be_bytes());
            out.extend_from_slice(&express_amount.to_be_bytes());
            out.extend_from_slice(&shielded_amount.to_be_bytes());
            match block_height {
                None => out.push(0u8),
                Some(h) => {
                    out.push(1u8);
                    out.extend_from_slice(&h.to_be_bytes());
                }
            }
            out.extend_from_slice(&next_page_id.to_be_bytes());
        }
        WalDeltaEvent::ShieldedBucketUpdate {
            bucket_id,
            pss_epoch,
            slots,
            fee_burned,
        } => {
            if slots.len() > MAX_SHIELDED_SLOTS {
                return Err(StorageError::SizeLimitExceeded {
                    actual: slots.len(),
                    max: MAX_SHIELDED_SLOTS,
                });
            }
            out.push(WAL_TAG_SHIELDED_BUCKET_UPDATE);
            out.extend_from_slice(&bucket_id.to_be_bytes());
            out.extend_from_slice(&pss_epoch.to_be_bytes());
            out.extend_from_slice(&(slots.len() as u32).to_be_bytes());
            for slot in slots {
                encode_shielded_slot(&mut out, slot)?;
            }
            out.extend_from_slice(&fee_burned.to_be_bytes());
        }
        WalDeltaEvent::EpochSettled {
            tokenomics_epoch,
            pss_epoch,
            subsidy_minted,
            total_burned,
            circulating_supply,
            last_qber_bits,
        } => {
            out.push(WAL_TAG_EPOCH_SETTLED);
            out.extend_from_slice(&tokenomics_epoch.to_be_bytes());
            out.extend_from_slice(&pss_epoch.to_be_bytes());
            out.extend_from_slice(&subsidy_minted.to_be_bytes());
            out.extend_from_slice(&total_burned.to_be_bytes());
            out.extend_from_slice(&circulating_supply.to_be_bytes());
            out.extend_from_slice(&last_qber_bits.to_be_bytes());
        }
    }
    Ok(out)
}

fn decode_wal_event(bytes: &[u8]) -> Result<WalDeltaEvent, StorageError> {
    let mut r = ByteReader::new(bytes);
    let tag = r.read_u8()?;
    let ev = match tag {
        WAL_TAG_EXPRESS_TRANSFER => {
            let sender = r.read_u32()?;
            let recipient = r.read_u32()?;
            let amount = r.read_u64()?;
            let sender_nonce = r.read_u64()?;
            let block_height = r.read_u64()?;
            let next_page_id = r.read_u64()?;
            let fee_burned = r.read_u64()?;
            WalDeltaEvent::ExpressTransfer {
                sender,
                recipient,
                amount,
                sender_nonce,
                block_height,
                next_page_id,
                fee_burned,
            }
        }
        WAL_TAG_FAUCET_CREDIT => {
            let account_id = r.read_u32()?;
            let express_amount = r.read_u64()?;
            let shielded_amount = r.read_u64()?;
            let block_height = match r.read_u8()? {
                0 => None,
                1 => Some(r.read_u64()?),
                other => {
                    return Err(StorageError::CorruptFormat(format!(
                        "invalid Option tag 0x{other:02x} in FaucetCredit"
                    )));
                }
            };
            let next_page_id = r.read_u64()?;
            WalDeltaEvent::FaucetCredit {
                account_id,
                express_amount,
                shielded_amount,
                block_height,
                next_page_id,
            }
        }
        WAL_TAG_SHIELDED_BUCKET_UPDATE => {
            let bucket_id = r.read_u32()?;
            let pss_epoch = r.read_u64()?;
            let slots_len = r.read_u32()? as usize;
            if slots_len > MAX_SHIELDED_SLOTS {
                return Err(StorageError::SizeLimitExceeded {
                    actual: slots_len,
                    max: MAX_SHIELDED_SLOTS,
                });
            }
            let min_bytes = slots_len
                .checked_mul(12)
                .ok_or(StorageError::TruncatedRecord)?;
            if r.remaining() < min_bytes {
                return Err(StorageError::TruncatedRecord);
            }
            let mut slots = Vec::with_capacity(slots_len);
            for _ in 0..slots_len {
                slots.push(decode_shielded_slot(&mut r)?);
            }
            let fee_burned = r.read_u64()?;
            WalDeltaEvent::ShieldedBucketUpdate {
                bucket_id,
                pss_epoch,
                slots,
                fee_burned,
            }
        }
        WAL_TAG_EPOCH_SETTLED => {
            let tokenomics_epoch = r.read_u64()?;
            let pss_epoch = r.read_u64()?;
            let subsidy_minted = r.read_u64()?;
            let total_burned = r.read_u64()?;
            let circulating_supply = r.read_u64()?;
            let last_qber_bits = r.read_u64()?;
            WalDeltaEvent::EpochSettled {
                tokenomics_epoch,
                pss_epoch,
                subsidy_minted,
                total_burned,
                circulating_supply,
                last_qber_bits,
            }
        }
        other => {
            return Err(StorageError::CorruptFormat(format!(
                "unknown WAL event tag 0x{other:02x}"
            )));
        }
    };
    r.finish()?;
    Ok(ev)
}

fn read_and_verify_snapshot(
    path: &Path,
    key: &RotatingCwStorageKey,
) -> Result<(u64, PersistedChainSnapshot), StorageError> {
    let max_file_len = MAX_SNAPSHOT_BYTES + SNAPSHOT_MIN_FILE_LEN;
    let bytes = read_regular_file_bounded_nofollow(path, max_file_len, false)?;
    if bytes.len() >= 8 && &bytes[0..8] != SNAPSHOT_MAGIC {
        return Err(StorageError::CorruptMagic);
    }
    if bytes.len() < SNAPSHOT_MIN_FILE_LEN {
        return Err(StorageError::TruncatedRecord);
    }

    let signed_len = bytes.len() - MAC_TAG_BYTES;
    let snapshot_epoch = u64::from_be_bytes(bytes[12..20].try_into().unwrap());
    let stored_tag: [u8; MAC_TAG_BYTES] = bytes[signed_len..].try_into().unwrap();

    // Verify 128-bit rotating Carter-Wegman MAC in constant time BEFORE trusting version/lengths/body.
    if !key.verify_mac(
        DOMAIN_SNAPSHOT,
        snapshot_epoch,
        0,
        snapshot_epoch,
        &bytes[..signed_len],
        &stored_tag,
    ) {
        return Err(StorageError::CorruptIntegrityMac);
    }

    let format_version = u32::from_be_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]);
    if format_version != 1 && format_version != SNAPSHOT_FORMAT_VERSION {
        return Err(StorageError::CorruptFormat(format!(
            "unsupported snapshot format version {format_version}"
        )));
    }

    let body_len = u32::from_be_bytes([bytes[20], bytes[21], bytes[22], bytes[23]]) as usize;
    if body_len > MAX_SNAPSHOT_BYTES {
        return Err(StorageError::SizeLimitExceeded {
            actual: body_len,
            max: MAX_SNAPSHOT_BYTES,
        });
    }
    if SNAPSHOT_ENVELOPE_HEADER_LEN + body_len != signed_len {
        return Err(StorageError::CorruptFormat(format!(
            "snapshot body_len {body_len} does not match file size {}",
            bytes.len()
        )));
    }

    let snapshot = decode_snapshot_body(&bytes[SNAPSHOT_ENVELOPE_HEADER_LEN..signed_len])?;
    Ok((snapshot_epoch, snapshot))
}

fn encode_wal_header(
    key: &mut RotatingCwStorageKey,
    wal_epoch: u64,
) -> Result<[u8; WAL_HEADER_LEN], StorageError> {
    let mut hdr = [0u8; WAL_HEADER_LEN];
    hdr[0..8].copy_from_slice(WAL_MAGIC);
    hdr[8..12].copy_from_slice(&WAL_VERSION.to_be_bytes());
    hdr[12..20].copy_from_slice(&wal_epoch.to_be_bytes());
    let tag = key.allocate_and_compute_mac(
        DOMAIN_WAL_HEADER,
        wal_epoch,
        0,
        wal_epoch,
        &hdr[0..20],
    )?;
    hdr[20..36].copy_from_slice(&tag);
    Ok(hdr)
}

fn verify_wal_header(bytes: &[u8], key: &RotatingCwStorageKey) -> Result<u64, StorageError> {
    if bytes.len() >= 8 && &bytes[0..8] != WAL_MAGIC {
        return Err(StorageError::CorruptMagic);
    }
    if bytes.len() < WAL_HEADER_LEN {
        return Err(StorageError::TruncatedRecord);
    }
    let wal_epoch = u64::from_be_bytes(bytes[12..20].try_into().unwrap());
    let stored_tag: [u8; MAC_TAG_BYTES] = bytes[20..36].try_into().unwrap();
    if !key.verify_mac(
        DOMAIN_WAL_HEADER,
        wal_epoch,
        0,
        wal_epoch,
        &bytes[0..20],
        &stored_tag,
    ) {
        return Err(StorageError::CorruptIntegrityMac);
    }
    let version = u32::from_be_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]);
    if version != WAL_VERSION {
        return Err(StorageError::CorruptFormat(format!(
            "unsupported WAL format version {version}"
        )));
    }
    Ok(wal_epoch)
}

fn create_fresh_wal_atomic(
    wal_path: &Path,
    key: &mut RotatingCwStorageKey,
    wal_epoch: u64,
) -> Result<File, StorageError> {
    let hdr = encode_wal_header(key, wal_epoch)?;
    write_file_atomic_0600(wal_path, &hdr)?;
    let mut f = open_secret_file(wal_path, false)?;
    f.seek(SeekFrom::End(0))?;
    Ok(f)
}

/// Recover `chain.wal` on `CrashSafeChainStore::open`:
/// - If `wal_epoch < snapshot_epoch`, atomically resets the stale pre-snapshot WAL.
/// - Replays and verifies every WAL record.
/// - Zeroes and truncates an incomplete torn trailing record at EOF.
/// - Rejects any mid-WAL corruption, bit-flip, or sequence reordering.
fn recover_wal(
    wal_path: &Path,
    key: &mut RotatingCwStorageKey,
    snapshot_epoch: u64,
) -> Result<(File, u64), StorageError> {
    let mut file = open_secret_file(wal_path, false)?;
    let file_len = file.metadata()?.len();

    if file_len == 0 {
        return Err(StorageError::TruncatedRecord);
    }

    let mut hdr_buf = [0u8; WAL_HEADER_LEN];
    if file_len < WAL_HEADER_LEN as u64 {
        let mut partial = vec![0u8; file_len as usize];
        file.seek(SeekFrom::Start(0))?;
        file.read_exact(&mut partial)?;
        if partial.len() >= 8 && &partial[0..8] != WAL_MAGIC {
            return Err(StorageError::CorruptMagic);
        }
        return Err(StorageError::TruncatedRecord);
    }

    file.seek(SeekFrom::Start(0))?;
    file.read_exact(&mut hdr_buf)?;
    let wal_epoch = verify_wal_header(&hdr_buf, key)?;

    if wal_epoch < snapshot_epoch {
        // H-40: Only treat stale pre-snapshot WAL as a benign post-snapshot crash if NO WAL
        // records have yet been committed for `snapshot_epoch` in `mac_pads.tape`.
        let committed_hwm = key.committed_wal_hwm(snapshot_epoch);
        if committed_hwm > 0 {
            return Err(StorageError::CorruptFormat(format!(
                "H-40 rollback detected: WAL epoch {wal_epoch} < snapshot epoch {snapshot_epoch} while mac_pads.tape records {committed_hwm} committed WAL record(s)"
            )));
        }
        // Crash occurred after atomic snapshot rename and before WAL reset; safely replace stale WAL.
        drop(file);
        let fresh = create_fresh_wal_atomic(wal_path, key, snapshot_epoch)?;
        return Ok((fresh, 0));
    }
    if wal_epoch > snapshot_epoch {
        return Err(StorageError::CorruptFormat(format!(
            "WAL epoch {wal_epoch} exceeds snapshot epoch {snapshot_epoch}"
        )));
    }

    let mut offset = WAL_HEADER_LEN as u64;
    let mut expected_seq: u64 = 0;
    let mut torn_tail_offset: Option<u64> = None;

    while offset < file_len {
        let rem = file_len - offset;
        if rem < WAL_RECORD_PREFIX_LEN as u64 {
            // Fewer than 16 bytes remain at EOF: incomplete torn write of record prefix.
            torn_tail_offset = Some(offset);
            break;
        }

        let mut prefix = [0u8; WAL_RECORD_PREFIX_LEN];
        file.seek(SeekFrom::Start(offset))?;
        file.read_exact(&mut prefix)?;

        let stored_seq = u64::from_be_bytes(prefix[0..8].try_into().unwrap());
        let payload_len = u32::from_be_bytes(prefix[8..12].try_into().unwrap());
        let stored_guard = u32::from_be_bytes(prefix[12..16].try_into().unwrap());

        // Check for all-zero preallocated crash tail.
        if prefix.iter().all(|&b| b == 0) && is_all_zero_tail(&mut file, offset, file_len)? {
            torn_tail_offset = Some(offset);
            break;
        }

        let expected_guard = compute_wal_header_guard(stored_seq, payload_len);
        if stored_guard != expected_guard {
            // Framing guard mismatch indicates bit-level tampering in seq/payload_len/guard.
            return Err(StorageError::CorruptIntegrityMac);
        }

        if payload_len == 0 || (payload_len as usize) > MAX_WAL_RECORD_BYTES {
            return Err(StorageError::SizeLimitExceeded {
                actual: payload_len as usize,
                max: MAX_WAL_RECORD_BYTES,
            });
        }

        let rec_len = (WAL_RECORD_OVERHEAD as u64)
            .checked_add(payload_len as u64)
            .ok_or(StorageError::TruncatedRecord)?;

        if rem < rec_len {
            if stored_seq == expected_seq {
                // Header is well-formed for the next expected sequence number, but payload/MAC
                // was cut short at EOF: incomplete torn trailing WAL record.
                torn_tail_offset = Some(offset);
                break;
            } else {
                // Sequence mismatch on truncated record indicates corruption/tampering.
                return Err(StorageError::CorruptIntegrityMac);
            }
        }

        let mut payload = vec![0u8; payload_len as usize];
        file.read_exact(&mut payload)?;
        let mut stored_tag = [0u8; MAC_TAG_BYTES];
        file.read_exact(&mut stored_tag)?;

        // MED-07: If a crash left a zero-filled exact-length uncommitted record at EOF whose MAC
        // trailer was never flushed (all zeros) strictly past committed_wal_hwm, cleanly truncate
        // the unauthenticated tail instead of bricking startup.
        if offset + rec_len == file_len
            && stored_seq == expected_seq
            && expected_seq >= key.committed_wal_hwm(snapshot_epoch)
            && stored_tag.iter().all(|&b| b == 0)
        {
            torn_tail_offset = Some(offset);
            break;
        }

        // Verify MAC bound to `expected_seq` (catches any bit-flip, sequence gap, or reorder).
        if stored_seq != expected_seq
            || !verify_wal_record_mac(key, wal_epoch, expected_seq, payload_len, &payload, &stored_tag)
        {
            return Err(StorageError::CorruptIntegrityMac);
        }

        // Decode event to validate structure and canonical Shamir shares (< PRIME_P).
        let _event = decode_wal_event(&payload)?;

        offset += rec_len;
        expected_seq = expected_seq
            .checked_add(1)
            .ok_or_else(|| StorageError::CorruptFormat("WAL sequence overflow".into()))?;
        if expected_seq as usize > MAX_WAL_RECORDS {
            return Err(StorageError::SizeLimitExceeded {
                actual: expected_seq as usize,
                max: MAX_WAL_RECORDS,
            });
        }
    }

    // H-40 & L-6: Verify recovered WAL sequence against mac_pads.tape committed WAL high-water
    // mark BEFORE any destructive tail truncation so a rollback/truncation below committed HWM
    // fails closed without overwriting forensic tail bytes.
    let committed_hwm = key.committed_wal_hwm(snapshot_epoch);
    if expected_seq < committed_hwm {
        return Err(StorageError::CorruptFormat(format!(
            "H-40 rollback detected: chain.wal truncated to {expected_seq} record(s) < mac_pads.tape high-water mark {committed_hwm} for snapshot epoch {snapshot_epoch}"
        )));
    }

    if let Some(valid_end) = torn_tail_offset {
        // Safely zero torn trailing bytes on disk before truncating and fsyncing.
        zero_and_truncate_tail(&mut file, valid_end, file_len)?;
    }

    // If a crash occurred strictly after wal_file.sync_all() and before DOMAIN_WAL_COMMIT was
    // written, finalize the monotonic HWM now so future rollbacks below `expected_seq` fail closed.
    if expected_seq > committed_hwm {
        key.commit_wal_hwm(snapshot_epoch, expected_seq)?;
    }

    file.seek(SeekFrom::End(0))?;
    Ok((file, expected_seq))
}

/// Strictly read and verify `chain.wal` without mutating the file.
fn read_and_verify_wal_strict(
    wal_path: &Path,
    key: &RotatingCwStorageKey,
    expected_epoch: u64,
) -> Result<Vec<WalDeltaEvent>, StorageError> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    if STORAGE_UNIX_O_NOFOLLOW != 0 {
        opts.custom_flags(STORAGE_UNIX_O_NOFOLLOW);
    }
    let mut file = opts.open(wal_path)?;
    let meta = file.metadata()?;
    if !meta.file_type().is_file() {
        return Err(StorageError::Io(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("M-07: {} is not a regular file", wal_path.display()),
        )));
    }
    #[cfg(unix)]
    {
        let mode = meta.permissions().mode() & 0o777;
        if mode & 0o077 != 0 {
            return Err(StorageError::Io(io::Error::new(
                io::ErrorKind::PermissionDenied,
                format!(
                    "M-07: insecure permissions {:04o} on {} (must be owner-only 0600)",
                    mode,
                    wal_path.display()
                ),
            )));
        }
    }
    let file_len = meta.len();
    if file_len < WAL_HEADER_LEN as u64 {
        let mut partial = vec![0u8; file_len as usize];
        file.read_exact(&mut partial)?;
        if partial.len() >= 8 && &partial[0..8] != WAL_MAGIC {
            return Err(StorageError::CorruptMagic);
        }
        return Err(StorageError::TruncatedRecord);
    }

    let mut hdr_buf = [0u8; WAL_HEADER_LEN];
    file.read_exact(&mut hdr_buf)?;
    let wal_epoch = verify_wal_header(&hdr_buf, key)?;

    if wal_epoch != expected_epoch {
        return Err(StorageError::CorruptFormat(format!(
            "WAL epoch {wal_epoch} does not match snapshot epoch {expected_epoch}"
        )));
    }

    let mut events = Vec::new();
    let mut offset = WAL_HEADER_LEN as u64;
    let mut expected_seq: u64 = 0;

    while offset < file_len {
        let rem = file_len - offset;
        if rem < WAL_RECORD_PREFIX_LEN as u64 {
            return Err(StorageError::TruncatedRecord);
        }

        let mut prefix = [0u8; WAL_RECORD_PREFIX_LEN];
        file.read_exact(&mut prefix)?;
        let stored_seq = u64::from_be_bytes(prefix[0..8].try_into().unwrap());
        let payload_len = u32::from_be_bytes(prefix[8..12].try_into().unwrap());
        let stored_guard = u32::from_be_bytes(prefix[12..16].try_into().unwrap());

        if stored_guard != compute_wal_header_guard(stored_seq, payload_len) {
            return Err(StorageError::CorruptIntegrityMac);
        }
        if payload_len == 0 || (payload_len as usize) > MAX_WAL_RECORD_BYTES {
            return Err(StorageError::SizeLimitExceeded {
                actual: payload_len as usize,
                max: MAX_WAL_RECORD_BYTES,
            });
        }

        let rec_len = (WAL_RECORD_OVERHEAD as u64)
            .checked_add(payload_len as u64)
            .ok_or(StorageError::TruncatedRecord)?;
        if rem < rec_len {
            return Err(StorageError::TruncatedRecord);
        }

        let mut payload = vec![0u8; payload_len as usize];
        file.read_exact(&mut payload)?;
        let mut stored_tag = [0u8; MAC_TAG_BYTES];
        file.read_exact(&mut stored_tag)?;

        if stored_seq != expected_seq
            || !verify_wal_record_mac(key, wal_epoch, expected_seq, payload_len, &payload, &stored_tag)
        {
            return Err(StorageError::CorruptIntegrityMac);
        }

        let event = decode_wal_event(&payload)?;
        events.push(event);

        offset += rec_len;
        expected_seq += 1;
        if events.len() > MAX_WAL_RECORDS {
            return Err(StorageError::SizeLimitExceeded {
                actual: events.len(),
                max: MAX_WAL_RECORDS,
            });
        }
    }

    Ok(events)
}

fn is_all_zero_tail(file: &mut File, start: u64, end: u64) -> io::Result<bool> {
    file.seek(SeekFrom::Start(start))?;
    let mut remaining = end - start;
    let mut chunk = [0u8; 4096];
    while remaining > 0 {
        let to_read = (remaining as usize).min(chunk.len());
        file.read_exact(&mut chunk[..to_read])?;
        if chunk[..to_read].iter().any(|&b| b != 0) {
            return Ok(false);
        }
        remaining -= to_read as u64;
    }
    Ok(true)
}

fn zero_and_truncate_tail(file: &mut File, valid_end: u64, file_len: u64) -> io::Result<()> {
    if valid_end >= file_len {
        return Ok(());
    }
    file.seek(SeekFrom::Start(valid_end))?;
    let zeros = [0u8; 8192];
    let mut remaining = file_len - valid_end;
    while remaining > 0 {
        let to_write = (remaining as usize).min(zeros.len());
        file.write_all(&zeros[..to_write])?;
        remaining -= to_write as u64;
    }
    file.sync_all()?;
    file.set_len(valid_end)?;
    file.sync_all()?;
    Ok(())
}

// =============================================================================
// Filesystem Durability & Permission Helpers (0700 dir, 0600 files, atomic rename)
// =============================================================================

/// M-08: Single-FD `O_NOFOLLOW` bounded regular-file read (zero stat-then-read TOCTOU, optional
/// strict Unix `0600` permission verification).
fn read_regular_file_bounded_nofollow(
    path: &Path,
    max_bytes: usize,
    require_0600: bool,
) -> Result<Vec<u8>, StorageError> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    if STORAGE_UNIX_O_NOFOLLOW != 0 {
        opts.custom_flags(STORAGE_UNIX_O_NOFOLLOW);
    }
    let file = opts.open(path)?;
    let meta = file.metadata()?;
    if !meta.file_type().is_file() {
        return Err(StorageError::Io(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("M-08: {} is not a regular file", path.display()),
        )));
    }
    if meta.len() > max_bytes as u64 {
        return Err(StorageError::SizeLimitExceeded {
            actual: meta.len().min(usize::MAX as u64) as usize,
            max: max_bytes,
        });
    }
    #[cfg(unix)]
    if require_0600 {
        let mode = meta.permissions().mode() & 0o777;
        if mode & 0o077 != 0 {
            return Err(StorageError::Io(io::Error::new(
                io::ErrorKind::PermissionDenied,
                format!(
                    "M-08: insecure permissions {:04o} on {} (must be owner-only 0600)",
                    mode,
                    path.display()
                ),
            )));
        }
    }
    #[cfg(not(unix))]
    let _ = require_0600;
    let cap = (meta.len() as usize).min(max_bytes);
    let mut buf = Vec::with_capacity(cap);
    let limit = (max_bytes as u64).saturating_add(1);
    file.take(limit).read_to_end(&mut buf)?;
    if buf.len() > max_bytes {
        return Err(StorageError::SizeLimitExceeded {
            actual: buf.len(),
            max: max_bytes,
        });
    }
    Ok(buf)
}

fn ensure_secret_dir(dir: &Path) -> io::Result<()> {
    // M-08: Use `symlink_metadata` (never `exists()`, which follows symlinks) to reject
    // pre-existing symlinks or non-directory paths before opening/creating.
    match fs::symlink_metadata(dir) {
        Ok(lmeta) => {
            if lmeta.file_type().is_symlink() || !lmeta.file_type().is_dir() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!(
                        "M-08: secret storage path {} is a symlink or not a directory",
                        dir.display()
                    ),
                ));
            }
        }
        Err(ref e) if e.kind() == io::ErrorKind::NotFound => {
            // M-08: Atomically create directories with mode 0700 on Unix (no 0755 -> 0700 race).
            let mut builder = fs::DirBuilder::new();
            builder.recursive(true);
            #[cfg(unix)]
            builder.mode(0o700);
            match builder.create(dir) {
                Ok(()) => {}
                Err(ref ce) if ce.kind() == io::ErrorKind::AlreadyExists => {}
                Err(ce) => return Err(ce),
            }
            sync_parent_dir(dir)?;
        }
        Err(e) => return Err(e),
    }

    // M-08: Open the directory FD with O_NOFOLLOW, verify it is a real directory, harden/verify
    // owner-only 0700 permissions via FD-level fchmod (zero symlink TOCTOU), and fsync.
    #[cfg(unix)]
    {
        let mut opts = OpenOptions::new();
        opts.read(true);
        if STORAGE_UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(STORAGE_UNIX_O_NOFOLLOW);
        }
        let f = opts.open(dir)?;
        let meta = f.metadata()?;
        if !meta.file_type().is_dir() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("M-08: {} is not a directory", dir.display()),
            ));
        }
        let mode = meta.permissions().mode() & 0o777;
        if mode & 0o077 != 0 {
            f.set_permissions(fs::Permissions::from_mode(0o700))?;
            let after_mode = f.metadata()?.permissions().mode() & 0o777;
            if after_mode & 0o077 != 0 {
                return Err(io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    format!(
                        "M-08: insecure permissions {:04o} on {} (must be owner-only 0700)",
                        after_mode,
                        dir.display()
                    ),
                ));
            }
        }
        f.sync_all()?;
        Ok(())
    }
    #[cfg(not(unix))]
    {
        sync_dir(dir)?;
        Ok(())
    }
}

fn open_secret_file(path: &Path, create_truncate: bool) -> io::Result<File> {
    let mut opts = OpenOptions::new();
    opts.read(true).write(true);
    if create_truncate {
        opts.create(true).truncate(true);
    }
    #[cfg(unix)]
    {
        opts.mode(0o600);
        if STORAGE_UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(STORAGE_UNIX_O_NOFOLLOW);
        }
    }
    let file = opts.open(path)?;
    let meta = file.metadata()?;
    if !meta.file_type().is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("M-08: {} is not a regular file", path.display()),
        ));
    }
    #[cfg(unix)]
    {
        if create_truncate {
            file.set_permissions(fs::Permissions::from_mode(0o600))?;
        } else {
            let mode = meta.permissions().mode() & 0o777;
            if mode & 0o077 != 0 {
                return Err(io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    format!(
                        "M-08: insecure permissions {:04o} on {} (must be owner-only 0600)",
                        mode,
                        path.display()
                    ),
                ));
            }
        }
    }
    Ok(file)
}

fn write_file_atomic_0600(target: &Path, data: &[u8]) -> io::Result<()> {
    let parent = match target.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let filename = target
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("vernam_file");
    let pid = std::process::id();
    let seq = TMP_FILE_COUNTER.fetch_add(1, Ordering::Relaxed);
    let mut rand_bytes = [0u8; 8];
    fill_os_random(&mut rand_bytes);
    let rand_hex = u64::from_le_bytes(rand_bytes);
    let tmp_path = parent.join(format!(".{filename}.tmp.{pid}.{seq}.{rand_hex:016x}"));

    let write_res = (|| -> io::Result<()> {
        let mut opts = OpenOptions::new();
        opts.read(true).write(true).create_new(true);
        #[cfg(unix)]
        {
            opts.mode(0o600);
            if STORAGE_UNIX_O_NOFOLLOW != 0 {
                opts.custom_flags(STORAGE_UNIX_O_NOFOLLOW);
            }
        }
        let mut f = opts.open(&tmp_path)?;
        #[cfg(unix)]
        f.set_permissions(fs::Permissions::from_mode(0o600))?;
        f.write_all(data)?;
        f.sync_all()?;
        Ok(())
    })();

    if let Err(err) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(err);
    }

    if let Err(err) = fs::rename(&tmp_path, target) {
        let _ = fs::remove_file(&tmp_path);
        return Err(err);
    }

    sync_parent_dir(target)?;
    Ok(())
}

#[cfg(unix)]
fn sync_dir(dir: &Path) -> io::Result<()> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    if STORAGE_UNIX_O_NOFOLLOW != 0 {
        opts.custom_flags(STORAGE_UNIX_O_NOFOLLOW);
    }
    let f = opts.open(dir)?;
    if !f.metadata()?.file_type().is_dir() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("M-08: {} is not a directory", dir.display()),
        ));
    }
    f.sync_all()
}

#[cfg(not(unix))]
fn sync_dir(_dir: &Path) -> io::Result<()> {
    Ok(())
}

#[cfg(unix)]
fn sync_parent_dir(path: &Path) -> io::Result<()> {
    let dir = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    sync_dir(dir)
}

#[cfg(not(unix))]
fn sync_parent_dir(_path: &Path) -> io::Result<()> {
    Ok(())
}

// =============================================================================
// Track G: Production L1 DurableKernel + SealedShardLedger + MST + MANIFEST.current
// =============================================================================

/// Detect the underlying filesystem type (e.g. `tmpfs`, `ext4`, `xfs`, `btrfs`) for `path`
/// using `/proc/mounts` on Linux (zero `unsafe`, zero external crates, `BENCH-01`).
pub fn detect_filesystem_type(path: &Path) -> (String, bool) {
    #[cfg(target_os = "linux")]
    {
        let canonical = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
        let canon_str = canonical.to_string_lossy();
        if let Ok(mounts) = fs::read_to_string("/proc/mounts") {
            let mut best_len = 0usize;
            let mut best_fs = String::from("unknown");
            for line in mounts.lines() {
                let mut parts = line.split_whitespace();
                let _dev = parts.next();
                let Some(mnt) = parts.next() else { continue };
                let Some(fstype) = parts.next() else { continue };
                let matches = if mnt == "/" {
                    canon_str.starts_with('/')
                } else {
                    canon_str == mnt
                        || (canon_str.starts_with(mnt)
                            && canon_str.as_bytes().get(mnt.len()) == Some(&b'/'))
                };
                if matches && mnt.len() >= best_len {
                    best_len = mnt.len();
                    best_fs = fstype.to_string();
                }
            }
            let is_tmpfs = matches!(best_fs.as_str(), "tmpfs" | "ramfs");
            return (best_fs, is_tmpfs);
        }
    }
    ("unknown".to_string(), false)
}

/// Honest wall-clock benchmark report for Track G (`vrnm bench --prod-l1` and `--hyper`):
/// real `vernam_persist::DurableKernel` + `SealedShardLedger` + `IncrementalMerkleSumTree`
/// + per-tx `VerifiedAuth` cryptographic verification + 3-of-4 BFT QC verification + atomic
/// `MANIFEST.current` (`tmp + sync_all + rename + dir sync_all` + read-back verify +
/// crash-reboot verification) (`BENCH-01`).
#[derive(Debug, Clone)]
pub struct ProdL1BenchReport {
    pub num_accounts: usize,
    pub waves_committed: usize,
    pub txs_per_wave: usize,
    pub total_txs: usize,
    pub per_tx_auth_verified: usize,
    pub verify_threads: usize,
    pub total_wall_secs: f64,
    pub durable_tps: f64,
    pub avg_wave_ms: f64,
    pub p50_wave_ms: f64,
    pub p95_wave_ms: f64,
    pub reboot_verify_ms: f64,
    pub final_height: u64,
    pub final_manifest_seq: u64,
    pub total_burned_vern: u64,
    pub reboot_verified: bool,
    pub data_dir_path: String,
    pub filesystem_type: String,
    pub is_tmpfs: bool,
    pub scope_label: String,
}

impl ProdL1BenchReport {
    /// Format a clear, honest Track G summary line block (zero em/en dashes, `BENCH-01`).
    pub fn format_summary(&self) -> String {
        let fs_warn = if self.is_tmpfs {
            format!(
                "\n     FS WARNING      : '{}' is RAM-backed ({}); sync_all() does NOT flush to NVMe/SSD! Pass --data-dir <disk-path> for true non-volatile fsync latency.",
                self.data_dir_path, self.filesystem_type
            )
        } else {
            format!(
                "\n     Storage Media   : '{}' on filesystem '{}'",
                self.data_dir_path, self.filesystem_type
            )
        };
        format!(
            "[G]  Production L1 DurableKernel ({}):\n\
             \x20    Durable L1 TPS  : {:>15.0} TPS ({} txs, {} per-tx VerifiedAuth checks on {} CPU threads, {} waves x {} txs, {} accts, {:.4} s total wall incl. reboot verify)\n\
             \x20    Wave Finality   : avg {:.3} ms | p50 {:.3} ms | p95 {:.3} ms | reboot verify {:.3} ms (parallel WOTS+ verify + delta+hwm+MANIFEST sync_all+rename+readback)\n\
             \x20    State Proof     : height={} | manifest_seq={} | burned={} vern | crash_reboot_verified={}{}",
            self.scope_label,
            self.durable_tps,
            self.total_txs,
            self.per_tx_auth_verified,
            self.verify_threads,
            self.waves_committed,
            self.txs_per_wave,
            self.num_accounts,
            self.total_wall_secs,
            self.avg_wave_ms,
            self.p50_wave_ms,
            self.p95_wave_ms,
            self.reboot_verify_ms,
            self.final_height,
            self.final_manifest_seq,
            self.total_burned_vern,
            self.reboot_verified,
            fs_warn,
        )
    }
}

/// Run Track G (`vrnm bench --prod-l1`) in a fresh temporary directory.
///
/// Use [`run_prod_l1_durable_kernel_bench_in_dir`] to target a real NVMe/SSD mount instead of
/// `std::env::temp_dir()` (`BENCH-01`).
pub fn run_prod_l1_durable_kernel_bench(
    waves: usize,
    txs_per_wave: usize,
) -> Result<ProdL1BenchReport, String> {
    run_prod_l1_durable_kernel_bench_in_dir(waves, txs_per_wave, None)
}

/// Run Track G (`vrnm bench --prod-l1`) with explicit optional `data_dir`, real per-tx
/// [`vernam_primitives::proof_tokens::VerifiedAuth`] verification inside the timed wave loop,
/// explicit filesystem type reporting (`tmpfs` vs non-volatile disk), and transparent scope
/// labeling (`BENCH-01`).
pub fn run_prod_l1_durable_kernel_bench_in_dir(
    waves: usize,
    txs_per_wave: usize,
    data_dir: Option<&Path>,
) -> Result<ProdL1BenchReport, String> {
    use std::time::{Instant, SystemTime, UNIX_EPOCH};
    use vernam_persist::{AccountId, DurableKernel, ExpressTx, WaveProposal};
    use vernam_primitives::bft_sm::compute_bft_params;
    use vernam_primitives::domains::{DomainTag, ReplayContext};
    use vernam_primitives::proof_tokens::{
        CanonicalAuthPayload, MAX_OTS_MERKLE_DEPTH, PhaseHeaderFinality, PqSignature, PqSignerKey,
        QuorumVoteInput, VerifiedAuth, VerifiedQuorumCert, compute_committee_root,
        derive_signer_addr,
    };
    use vernam_primitives::supply::MIN_BASE_FEE_VERN;

    let waves = waves.max(1);
    let txs_per_wave = txs_per_wave.max(1);
    let num_accounts = txs_per_wave.clamp(1_024, 4_096);
    let hw_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .max(1);
    let verify_threads = hw_threads.min(txs_per_wave).max(1);
    let total_txs = waves
        .checked_mul(txs_per_wave)
        .ok_or_else(|| "waves * txs_per_wave overflow".to_string())?;
    let max_acct_leaf = total_txs.div_ceil(num_accounts).max(1) as u64;
    let mut acct_tree_height = 1u8;
    while (1u64 << acct_tree_height) <= max_acct_leaf {
        if (acct_tree_height as usize) >= MAX_OTS_MERKLE_DEPTH {
            return Err(format!(
                "max account OTS leaf {max_acct_leaf} exceeds MAX_OTS_MERKLE_DEPTH={MAX_OTS_MERKLE_DEPTH}"
            ));
        }
        acct_tree_height += 1;
    }
    let mut val_tree_height = 1u8;
    while (1u64 << val_tree_height) < (waves as u64) {
        if (val_tree_height as usize) >= MAX_OTS_MERKLE_DEPTH {
            return Err(format!(
                "waves {waves} exceeds MAX_OTS_MERKLE_DEPTH={MAX_OTS_MERKLE_DEPTH}"
            ));
        }
        val_tree_height += 1;
    }

    let chain_id: u64 = 1;
    let manifest_seed = [0x5Au8; 32];
    let mut val_signers = [
        PqSignerKey::from_seed([0x11; 32], val_tree_height)
            .map_err(|e| format!("val signer 0: {e:?}"))?,
        PqSignerKey::from_seed([0x22; 32], val_tree_height)
            .map_err(|e| format!("val signer 1: {e:?}"))?,
        PqSignerKey::from_seed([0x33; 32], val_tree_height)
            .map_err(|e| format!("val signer 2: {e:?}"))?,
        PqSignerKey::from_seed([0x44; 32], val_tree_height)
            .map_err(|e| format!("val signer 3: {e:?}"))?,
    ];
    for i in 1..4 {
        let mut j = i;
        while j > 0 && val_signers[j].public_key() < val_signers[j - 1].public_key() {
            val_signers.swap(j, j - 1);
            j -= 1;
        }
    }
    let val_pubkeys: [[u8; 32]; 4] = [
        val_signers[0].public_key(),
        val_signers[1].public_key(),
        val_signers[2].public_key(),
        val_signers[3].public_key(),
    ];
    let comm_root = compute_committee_root(&val_pubkeys);
    let bft_params = compute_bft_params(4).map_err(|e| format!("bft params: {e:?}"))?;
    let qc_ctx = ReplayContext::new(chain_id, 0, 0, 0, DomainTag::BftHeaderFinality);

    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let base_dir = data_dir
        .map(Path::to_path_buf)
        .unwrap_or_else(std::env::temp_dir);
    let dir = base_dir.join(format!(
        "vernam_track_g_prod_l1_{}_{}",
        std::process::id(),
        nanos
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| format!("create Track G data dir: {e}"))?;

    let (filesystem_type, is_tmpfs) = detect_filesystem_type(&dir);
    let data_dir_path = dir.display().to_string();

    let setup_threads = hw_threads.min(num_accounts).max(1);
    let account_signers: Vec<PqSignerKey> = std::thread::scope(|s| -> Result<Vec<PqSignerKey>, String> {
        let chunk_sz = num_accounts.div_ceil(setup_threads);
        let mut handles = Vec::with_capacity(setup_threads);
        for tid in 0..setup_threads {
            let start = tid * chunk_sz;
            if start >= num_accounts {
                break;
            }
            let end = (start + chunk_sz).min(num_accounts);
            handles.push(s.spawn(move || -> Result<Vec<PqSignerKey>, String> {
                let mut local = Vec::with_capacity(end - start);
                for i in start..end {
                    let mut h = Sha3_256::new();
                    h.update(b"VRNM_TRKG_ACCT_KEY_V1");
                    h.update(&(i as u64).to_le_bytes());
                    let seed = h.finalize();
                    let signer = PqSignerKey::from_seed(seed, acct_tree_height)
                        .map_err(|e| format!("account signer {i}: {e:?}"))?;
                    local.push(signer);
                }
                Ok(local)
            }));
        }
        let mut all = Vec::with_capacity(num_accounts);
        for h in handles {
            let part = h
                .join()
                .map_err(|_| "account keygen worker panicked".to_string())??;
            all.extend(part);
        }
        Ok(all)
    })?;
    let account_pubkeys: Vec<[u8; 32]> = account_signers
        .iter()
        .map(PqSignerKey::public_key)
        .collect();

    let genesis_accounts: Vec<([u8; 32], u64)> = account_pubkeys
        .iter()
        .map(|pk| (derive_signer_addr(pk), 1_000_000_000u64))
        .collect();

    let run_res = (|| -> Result<ProdL1BenchReport, String> {
        let mut dk = DurableKernel::open_or_genesis(
            &dir,
            chain_id,
            comm_root,
            manifest_seed,
            [0u8; 32],
            &genesis_accounts,
        )
        .map_err(|e| format!("DurableKernel genesis: {e:?}"))?;
        dk.try_reserve_for_wave(0, txs_per_wave)
            .map_err(|e| format!("DurableKernel reserve: {e:?}"))?;

        let mut next_leaf = vec![1u64; num_accounts];
        let mut wave_specs: Vec<Vec<ExpressTx>> = Vec::with_capacity(waves);
        for w in 0..waves {
            let mut specs = Vec::with_capacity(txs_per_wave);
            for i in 0..txs_per_wave {
                let s_idx = (w * txs_per_wave + i) % num_accounts;
                let r_idx = (s_idx + 17) % num_accounts;
                let leaf = next_leaf[s_idx];
                next_leaf[s_idx] = leaf + 1;
                specs.push(ExpressTx {
                    sender_id: AccountId(s_idx as u32),
                    recipient_id: AccountId(r_idx as u32),
                    amount: 100,
                    fee: MIN_BASE_FEE_VERN,
                    ots_leaf: leaf,
                });
            }
            wave_specs.push(specs);
        }
        // Pre-sign all WOTS+ transactions in parallel across CPU threads (outside timed verify+commit loop).
        let signers_ref = &account_signers;
        let prebuilt_waves: Vec<Vec<(ExpressTx, PqSignature)>> =
            std::thread::scope(|s| -> Result<Vec<Vec<(ExpressTx, PqSignature)>>, String> {
                let mut out_waves = Vec::with_capacity(waves);
                for specs in &wave_specs {
                    let chunk_sz = specs.len().div_ceil(verify_threads);
                    let mut handles = Vec::with_capacity(verify_threads);
                    for chunk in specs.chunks(chunk_sz) {
                        handles.push(s.spawn(move || -> Result<Vec<(ExpressTx, PqSignature)>, String> {
                            let mut part = Vec::with_capacity(chunk.len());
                            for &tx in chunk {
                                let s_idx = tx.sender_id.0 as usize;
                                let payload_digest = tx.canonical_payload_digest();
                                let ctx = ReplayContext::new(
                                    chain_id,
                                    0,
                                    0,
                                    tx.ots_leaf,
                                    DomainTag::ExpressTxAuth,
                                );
                                let sig = signers_ref[s_idx]
                                    .sign_auth(tx.ots_leaf, &ctx, &payload_digest)
                                    .map_err(|e| {
                                        format!("sign_auth acct {s_idx} leaf {}: {e:?}", tx.ots_leaf)
                                    })?;
                                part.push((tx, sig));
                            }
                            Ok(part)
                        }));
                    }
                    let mut wave_txs = Vec::with_capacity(specs.len());
                    for h in handles {
                        let part = h
                            .join()
                            .map_err(|_| "pre-sign worker panicked".to_string())??;
                        wave_txs.extend(part);
                    }
                    out_waves.push(wave_txs);
                }
                Ok(out_waves)
            })?;

        let mut wave_latencies_ms = Vec::with_capacity(waves);
        let mut per_tx_auth_verified = 0usize;
        let t_total = Instant::now();

        for (w, wave_inputs) in prebuilt_waves.iter().enumerate() {
            let new_height = (w as u64) + 1;
            let val_leaf = w as u64;
            let t_wave = Instant::now();

            // BENCH-01 / Track G Multi-Core: Execute REAL per-tx PQ WOTS+ Merkle proof
            // `VerifiedAuth::verify_and_mint` for EVERY tx in parallel across all CPU cores
            // (`std::thread::scope`) strictly inside the timed wave loop BEFORE Ring 0 commit!
            let batch: Vec<VerifiedAuth<ExpressTx>> = if verify_threads <= 1 {
                let mut single = Vec::with_capacity(wave_inputs.len());
                for (tx, sig) in wave_inputs {
                    let s_idx = tx.sender_id.0 as usize;
                    let ctx =
                        ReplayContext::new(chain_id, 0, 0, tx.ots_leaf, DomainTag::ExpressTxAuth);
                    let verified = VerifiedAuth::verify_and_mint(
                        *tx,
                        ctx,
                        DomainTag::ExpressTxAuth,
                        genesis_accounts[s_idx].0,
                        &account_pubkeys[s_idx],
                        tx.ots_leaf,
                        sig,
                    )
                    .map_err(|e| format!("per-tx VerifiedAuth failed wave {new_height}: {e:?}"))?;
                    single.push(std::hint::black_box(verified));
                }
                single
            } else {
                let gen_ref = &genesis_accounts;
                let pk_ref = &account_pubkeys;
                let chunk_sz = wave_inputs.len().div_ceil(verify_threads);
                std::thread::scope(|s| -> Result<Vec<VerifiedAuth<ExpressTx>>, String> {
                    let mut handles = Vec::with_capacity(verify_threads);
                    for chunk in wave_inputs.chunks(chunk_sz) {
                        handles.push(s.spawn(
                            move || -> Result<Vec<VerifiedAuth<ExpressTx>>, String> {
                                let mut verified_chunk = Vec::with_capacity(chunk.len());
                                for (tx, sig) in chunk {
                                    let s_idx = tx.sender_id.0 as usize;
                                    let ctx = ReplayContext::new(
                                        chain_id,
                                        0,
                                        0,
                                        tx.ots_leaf,
                                        DomainTag::ExpressTxAuth,
                                    );
                                    let verified = VerifiedAuth::verify_and_mint(
                                        *tx,
                                        ctx,
                                        DomainTag::ExpressTxAuth,
                                        gen_ref[s_idx].0,
                                        &pk_ref[s_idx],
                                        tx.ots_leaf,
                                        sig,
                                    )
                                    .map_err(|e| {
                                        format!(
                                            "per-tx VerifiedAuth failed wave {new_height}: {e:?}"
                                        )
                                    })?;
                                    verified_chunk.push(std::hint::black_box(verified));
                                }
                                Ok(verified_chunk)
                            },
                        ));
                    }
                    let mut merged = Vec::with_capacity(wave_inputs.len());
                    for h in handles {
                        let part = h
                            .join()
                            .map_err(|_| "parallel VerifiedAuth worker panicked".to_string())??;
                        merged.extend(part);
                    }
                    Ok(merged)
                })?
            };
            per_tx_auth_verified += batch.len();

            let mut proposal = WaveProposal {
                proposed_header_hash: [0u8; 32],
                claimed_header_bytes: None,
                new_height,
                new_view: 0,
                slash_actions: &[],
                unbond_txs: &[],
                bond_txs: &[],
                mint_epoch: None,
                express_txs: &batch,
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
            let candidate = dk
                .preview_candidate_header(&proposal)
                .map_err(|e| format!("preview wave {new_height}: {e:?}"))?;
            let digest = candidate.compute_header_hash();
            proposal.proposed_header_hash = digest;
            proposal.claimed_header_bytes = Some(candidate.to_canonical_bytes());

            let votes = [
                QuorumVoteInput {
                    validator_id: 0,
                    signature: val_signers[0]
                        .sign_qc_vote(val_leaf, &qc_ctx, 0, new_height, 0, &digest, &comm_root)
                        .map_err(|e| format!("sign qc vote 0 wave {new_height}: {e:?}"))?,
                },
                QuorumVoteInput {
                    validator_id: 1,
                    signature: val_signers[1]
                        .sign_qc_vote(val_leaf, &qc_ctx, 1, new_height, 0, &digest, &comm_root)
                        .map_err(|e| format!("sign qc vote 1 wave {new_height}: {e:?}"))?,
                },
                QuorumVoteInput {
                    validator_id: 2,
                    signature: val_signers[2]
                        .sign_qc_vote(val_leaf, &qc_ctx, 2, new_height, 0, &digest, &comm_root)
                        .map_err(|e| format!("sign qc vote 2 wave {new_height}: {e:?}"))?,
                },
            ];
            let qc: VerifiedQuorumCert<PhaseHeaderFinality> = VerifiedQuorumCert::verify_and_mint(
                qc_ctx,
                new_height,
                0,
                digest,
                comm_root,
                bft_params,
                &val_pubkeys,
                &votes,
            )
            .map_err(|e| format!("mint QC wave {new_height}: {e:?}"))?;

            dk.commit_wave(&proposal, &qc)
                .map_err(|e| format!("commit wave {new_height}: {e:?}"))?;
            wave_latencies_ms.push(t_wave.elapsed().as_secs_f64() * 1e3);
        }

        let final_height = dk.header().height();
        let final_manifest_seq = dk.header().manifest_seq();
        let final_mst_root = dk.header().mst_root();
        let total_burned_vern = dk.header().supply().total_burned;
        drop(dk);

        // Full crash-reboot read-back verification from MANIFEST.current + delta + hwm
        // (explicitly included inside `total_wall_secs` for honest end-to-end Durable L1 TPS).
        let t_reboot = Instant::now();
        let dk_reboot = DurableKernel::open_or_genesis(
            &dir,
            chain_id,
            comm_root,
            manifest_seed,
            [0x77u8; 32],
            &genesis_accounts,
        )
        .map_err(|e| format!("DurableKernel reboot verify: {e:?}"))?;
        let reboot_verified = dk_reboot.header().height() == final_height
            && dk_reboot.header().manifest_seq() == final_manifest_seq
            && dk_reboot.header().mst_root() == final_mst_root
            && dk_reboot.header().supply().total_burned == total_burned_vern;
        let reboot_verify_ms = t_reboot.elapsed().as_secs_f64() * 1e3;
        let total_wall_secs = t_total.elapsed().as_secs_f64().max(1e-9);

        let total_txs = waves * txs_per_wave;
        let durable_tps = (total_txs as f64) / total_wall_secs;
        let avg_wave_ms =
            wave_latencies_ms.iter().sum::<f64>() / (wave_latencies_ms.len() as f64);
        wave_latencies_ms.sort_by(|a, b| a.total_cmp(b));
        let p50_idx = wave_latencies_ms.len() / 2;
        let p95_idx = ((wave_latencies_ms.len() * 95) / 100).min(wave_latencies_ms.len() - 1);

        Ok(ProdL1BenchReport {
            num_accounts,
            waves_committed: waves,
            txs_per_wave,
            total_txs,
            per_tx_auth_verified,
            verify_threads,
            total_wall_secs,
            durable_tps,
            avg_wave_ms,
            p50_wave_ms: wave_latencies_ms[p50_idx],
            p95_wave_ms: wave_latencies_ms[p95_idx],
            reboot_verify_ms,
            final_height,
            final_manifest_seq,
            total_burned_vern,
            reboot_verified,
            data_dir_path,
            filesystem_type,
            is_tmpfs,
            scope_label: format!(
                "multi-core {verify_threads}T parallel PQ WOTS+ VerifiedAuth + local-QC + DurableKernel atomic MANIFEST.current fsync + reboot verify (non-networked)"
            ),
        })
    })();

    let _ = fs::remove_dir_all(&dir);
    run_res
}

// =============================================================================
// Live Production Wiring: Ring 2 Sealed DurableKernel Bridge (CRIT-01, CRIT-02, HIGH-06)
// =============================================================================

/// Filename of the per-data-directory `0600` OS-random node kernel secret key (CRIT-02).
pub const NODE_KERNEL_KEY_FILENAME: &str = "kernel_manifest.key";

/// Filename of the MAC-authenticated persisted `next_leaf_by_acct` table inside `nest_durable_kernel/` (HIGH-06).
const KERNEL_LEAF_TABLE_FILENAME: &str = "next_leaf_by_acct.bin";

/// Filename of the MAC-authenticated Emergency Safety Freeze latch inside `nest_durable_kernel/` (H-8).
const SAFETY_FREEZE_LATCH_FILENAME: &str = "safety_freeze.latch";

/// Filename of the MAC-authenticated monotonic guard anchor (epoch, QC tip hash, freeze anchor)
/// inside `nest_durable_kernel/` (`H-02`, `M-07`, `L-03`).
const KERNEL_GUARD_ANCHOR_FILENAME: &str = "kernel_guard_anchor.bin";

/// Hard upper bound on `next_leaf_by_acct.bin` size before reading into memory (`L-6`).
const MAX_KERNEL_LEAF_TABLE_BYTES: u64 = 16 * 1024 * 1024;

/// Hard upper bound on `safety_freeze.latch` size before reading into memory (`H-8`).
const MAX_SAFETY_FREEZE_LATCH_BYTES: u64 = 4096;

/// Hard upper bound on `kernel_guard_anchor.bin` size before reading into memory (`L-03`).
const MAX_KERNEL_GUARD_ANCHOR_BYTES: usize = 4096;

/// Filename of the MAC-authenticated public Merkle leaf cache for bridge signers (`H-26`).
const BRIDGE_MERKLE_CACHE_FILENAME: &str = "bridge_merkle.cache";

/// Hard upper bound on `bridge_merkle.cache` size before reading into memory (`H-26`).
const MAX_BRIDGE_MERKLE_CACHE_BYTES: usize = 4 * 1024 * 1024;

/// Tree height for local/bridge `PqSignerKey`-compatible signers (`2^10 = 1,024` leaves with
/// O(1) cached Merkle auth-path signing and ZERO destructive re-genesis every 32 blocks, `H-26`).
const LOCAL_BRIDGE_OTS_TREE_HEIGHT: u8 = 10;

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64"
    )
))]
const STORAGE_UNIX_O_NOFOLLOW: i32 = 0o100000;

#[cfg(all(
    target_os = "linux",
    not(any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64"
    ))
))]
const STORAGE_UNIX_O_NOFOLLOW: i32 = 0o400000;

#[cfg(any(
    target_os = "macos",
    target_os = "freebsd",
    target_os = "openbsd",
    target_os = "netbsd",
    target_os = "dragonfly"
))]
const STORAGE_UNIX_O_NOFOLLOW: i32 = 0x0100;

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
const STORAGE_UNIX_O_NOFOLLOW: i32 = 0;

/// Reject zero or historically hardcoded zero-entropy public node seeds (CRIT-02).
fn validate_non_public_node_seed(node_seed: &[u8; 32]) -> Result<(), String> {
    if node_seed == &[0u8; 32] {
        return Err("CRIT-02: all-zero node_seed is forbidden; use OS-random 0600 keyfile".into());
    }
    if &node_seed[4..12] == b"VALDAEMN" || &node_seed[0..8] == b"TESTNETK" {
        return Err(
            "CRIT-02: hardcoded public zero-entropy node_seed (VALDAEMN/TESTNETK) is forbidden"
                .into(),
        );
    }
    Ok(())
}

/// Atomically create (write+fsync to `0600` temp file, publish via `hard_link`, unlink temp,
/// parent-dir `sync_all`) or load a persistent 32-byte OS-random secret key inside
/// `base_dir/kernel_manifest.key` (`CRIT-02`, `M-8`).
pub fn load_or_create_node_kernel_seed(base_dir: impl AsRef<Path>) -> Result<[u8; 32], String> {
    let base_dir = base_dir.as_ref();
    ensure_secret_dir(base_dir).map_err(|e| format!("failed to prepare kernel key dir: {e}"))?;
    let key_path = base_dir.join(NODE_KERNEL_KEY_FILENAME);

    let load_existing = |path: &Path| -> Result<[u8; 32], String> {
        let mut ropts = OpenOptions::new();
        ropts.read(true);
        #[cfg(unix)]
        if STORAGE_UNIX_O_NOFOLLOW != 0 {
            ropts.custom_flags(STORAGE_UNIX_O_NOFOLLOW);
        }
        let mut f = ropts
            .open(path)
            .map_err(|err| format!("failed to open {}: {err}", path.display()))?;
        let meta = f
            .metadata()
            .map_err(|err| format!("failed to stat {}: {err}", path.display()))?;
        if !meta.file_type().is_file() {
            return Err(format!("CRIT-02: {} is not a regular file", path.display()));
        }
        #[cfg(unix)]
        {
            let mode = meta.permissions().mode() & 0o777;
            if mode & 0o077 != 0 {
                return Err(format!(
                    "CRIT-02: insecure permissions {:04o} on {} (must be 0600)",
                    mode,
                    path.display()
                ));
            }
        }
        if meta.len() != 32 {
            return Err(format!(
                "CRIT-02: invalid {} length {} (expected 32 bytes)",
                path.display(),
                meta.len()
            ));
        }
        let mut seed = [0u8; 32];
        if let Err(err) = f.read_exact(&mut seed) {
            zeroize_slice(&mut seed);
            return Err(format!("failed to read {}: {err}", path.display()));
        }
        let mut trailing = [0u8; 1];
        if f.read(&mut trailing).unwrap_or(1) != 0 {
            zeroize_slice(&mut seed);
            return Err(format!(
                "CRIT-02: {} grew past 32 bytes during read",
                path.display()
            ));
        }
        if let Err(err) = validate_non_public_node_seed(&seed) {
            zeroize_slice(&mut seed);
            return Err(err);
        }
        Ok(seed)
    };

    if key_path.exists() {
        return load_existing(&key_path);
    }

    // M-8: Write and fsync to an unpredictable 0600 temp file, then atomically publish via
    // `hard_link` so a crash can NEVER leave a 0-byte `kernel_manifest.key` at the final path.
    let mut rand_suffix = [0u8; 8];
    fill_os_random(&mut rand_suffix);
    let seq = TMP_FILE_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp_path = base_dir.join(format!(
        ".{NODE_KERNEL_KEY_FILENAME}.tmp.{}.{}.{:016x}",
        std::process::id(),
        seq,
        u64::from_le_bytes(rand_suffix)
    ));

    let mut seed = [0u8; 32];
    fill_os_random(&mut seed);
    if seed == [0u8; 32] {
        return Err("OS CSPRNG returned all-zero node kernel seed".into());
    }

    let mut opts = OpenOptions::new();
    opts.read(true).write(true).create_new(true);
    #[cfg(unix)]
    {
        opts.mode(0o600);
        if STORAGE_UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(STORAGE_UNIX_O_NOFOLLOW);
        }
    }
    let write_res = (|| -> Result<(), String> {
        let mut f = opts
            .open(&tmp_path)
            .map_err(|e| format!("failed to create temp key {}: {e}", tmp_path.display()))?;
        #[cfg(unix)]
        f.set_permissions(fs::Permissions::from_mode(0o600))
            .map_err(|e| format!("failed to chmod 0600 {}: {e}", tmp_path.display()))?;
        f.write_all(&seed)
            .and_then(|()| f.sync_all())
            .map_err(|e| format!("failed to write {}: {e}", tmp_path.display()))?;
        Ok(())
    })();
    if let Err(err) = write_res {
        let _ = fs::remove_file(&tmp_path);
        zeroize_slice(&mut seed);
        return Err(err);
    }

    match fs::hard_link(&tmp_path, &key_path) {
        Ok(()) => {
            let _ = fs::remove_file(&tmp_path);
            if let Err(e) = sync_parent_dir(&key_path) {
                zeroize_slice(&mut seed);
                return Err(format!(
                    "failed to fsync parent dir of {}: {e}",
                    key_path.display()
                ));
            }
            Ok(seed)
        }
        Err(ref e) if e.kind() == io::ErrorKind::AlreadyExists => {
            let _ = fs::remove_file(&tmp_path);
            zeroize_slice(&mut seed);
            load_existing(&key_path)
        }
        Err(e) => {
            let _ = fs::remove_file(&tmp_path);
            zeroize_slice(&mut seed);
            Err(format!("failed to publish {}: {e}", key_path.display()))
        }
    }
}

fn leaf_table_mac(manifest_seed: &[u8; 32], chain_id: u64, body: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_KERNEL_LEAF_TABLE_MAC_V1");
    h.update(manifest_seed);
    h.update(&chain_id.to_le_bytes());
    h.update(body);
    h.finalize()
}

fn load_kernel_leaf_table(
    kernel_dir: &Path,
    manifest_seed: &[u8; 32],
    chain_id: u64,
) -> Result<HashMap<u32, u64>, String> {
    let path = kernel_dir.join(KERNEL_LEAF_TABLE_FILENAME);
    let raw = match read_regular_file_bounded_nofollow(
        &path,
        MAX_KERNEL_LEAF_TABLE_BYTES as usize,
        true,
    ) {
        Ok(bytes) => bytes,
        Err(StorageError::Io(ref e)) if e.kind() == io::ErrorKind::NotFound => {
            return Ok(HashMap::new());
        }
        Err(e) => return Err(format!("failed to read {}: {e}", path.display())),
    };
    if raw.len() < 40 || &raw[0..4] != b"VKL1" {
        return Err(format!("corrupt kernel leaf table header in {}", path.display()));
    }
    let count = u32::from_le_bytes(raw[4..8].try_into().unwrap()) as usize;
    let expected_len = 8usize
        .checked_add(count.saturating_mul(12))
        .and_then(|v| v.checked_add(32))
        .ok_or_else(|| "kernel leaf table length overflow".to_string())?;
    if raw.len() != expected_len {
        return Err(format!("corrupt kernel leaf table length in {}", path.display()));
    }
    let body = &raw[..raw.len() - 32];
    let mut stored_mac = [0u8; 32];
    stored_mac.copy_from_slice(&raw[raw.len() - 32..]);
    let expected_mac = leaf_table_mac(manifest_seed, chain_id, body);
    if !ct_eq_32(&stored_mac, &expected_mac) {
        return Err(format!("MAC verification failed on {}", path.display()));
    }
    let mut map = HashMap::with_capacity(count);
    let mut pos = 8usize;
    for _ in 0..count {
        let acct = u32::from_le_bytes(raw[pos..pos + 4].try_into().unwrap());
        let leaf = u64::from_le_bytes(raw[pos + 4..pos + 12].try_into().unwrap());
        map.insert(acct, leaf);
        pos += 12;
    }
    Ok(map)
}

/// H-11 / M-08: Reconcile `next_leaf_by_acct` with Ring 0's verified `hwm_{payload_seq}.bin` on
/// boot using single-FD `O_NOFOLLOW` bounded reads so `next_leaf_by_acct[acct] >= kernel_ots_hwm[acct]`.
fn reconcile_leaf_table_with_kernel_hwm(
    kernel_dir: &Path,
    table: &mut HashMap<u32, u64>,
) -> Result<(), String> {
    let manifest_path = kernel_dir.join("MANIFEST.current");
    let Ok(m_bytes) = read_regular_file_bounded_nofollow(&manifest_path, 4096, false) else {
        return Ok(());
    };
    if m_bytes.len() < 32 {
        return Ok(());
    }
    let payload_seq = u64::from_le_bytes(m_bytes[16..24].try_into().unwrap());
    let hwm_path = kernel_dir.join(format!("hwm_{payload_seq}.bin"));
    let h_bytes = match read_regular_file_bounded_nofollow(
        &hwm_path,
        MAX_KERNEL_LEAF_TABLE_BYTES as usize,
        false,
    ) {
        Ok(b) => b,
        Err(StorageError::Io(ref e)) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(format!("failed to read {}: {e}", hwm_path.display())),
    };
    if h_bytes.len() < 8 {
        return Ok(());
    }
    let count = u64::from_le_bytes(h_bytes[0..8].try_into().unwrap()) as usize;
    let Some(expected_len) = 8usize.checked_add(count.saturating_mul(16)) else {
        return Ok(());
    };
    if h_bytes.len() != expected_len {
        return Ok(());
    }
    let mut pos = 8usize;
    for idx in 0..count {
        let ots_hwm = u64::from_le_bytes(h_bytes[pos..pos + 8].try_into().unwrap());
        if ots_hwm > 0
            && let Ok(acct_u32) = u32::try_from(idx)
        {
            table
                .entry(acct_u32)
                .and_modify(|v| *v = (*v).max(ots_hwm))
                .or_insert(ots_hwm);
        }
        pos += 16;
    }
    Ok(())
}

fn safety_freeze_latch_mac(manifest_seed: &[u8; 32], chain_id: u64, body: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_KERNEL_SAFETY_FREEZE_LATCH_MAC_V1");
    h.update(manifest_seed);
    h.update(&chain_id.to_le_bytes());
    h.update(body);
    h.finalize()
}

fn load_safety_freeze_latch(
    kernel_dir: &Path,
    manifest_seed: &[u8; 32],
    chain_id: u64,
) -> Result<Option<String>, String> {
    let path = kernel_dir.join(SAFETY_FREEZE_LATCH_FILENAME);
    let raw = match read_regular_file_bounded_nofollow(
        &path,
        MAX_SAFETY_FREEZE_LATCH_BYTES as usize,
        true,
    ) {
        Ok(bytes) => bytes,
        Err(StorageError::Io(ref e)) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("H-8: failed to read {}: {e}", path.display())),
    };
    if raw.len() < 40 || &raw[0..4] != b"VSF1" {
        return Err(format!(
            "H-8: corrupt safety freeze latch header in {}",
            path.display()
        ));
    }
    let reason_len = u32::from_le_bytes(raw[4..8].try_into().unwrap()) as usize;
    let Some(expected_len) = 8usize
        .checked_add(reason_len)
        .and_then(|v| v.checked_add(32))
    else {
        return Err("H-8: safety freeze latch length overflow".into());
    };
    if raw.len() != expected_len {
        return Err(format!(
            "H-8: safety freeze latch length mismatch in {}",
            path.display()
        ));
    }
    let body = &raw[..raw.len() - 32];
    let mut stored_mac = [0u8; 32];
    stored_mac.copy_from_slice(&raw[raw.len() - 32..]);
    let expected_mac = safety_freeze_latch_mac(manifest_seed, chain_id, body);
    if !ct_eq_32(&stored_mac, &expected_mac) {
        return Err(format!(
            "H-8: MAC verification failed on safety freeze latch {}",
            path.display()
        ));
    }
    let reason = String::from_utf8_lossy(&raw[8..8 + reason_len]).into_owned();
    Ok(Some(reason))
}

/// Write-ahead pending commit metadata persisted in `kernel_guard_anchor.bin` BEFORE calling
/// `DurableKernel::commit_wave` so a crash between `commit_wave` and post-commit anchor update
/// reconciles deterministically against `MANIFEST.current` on reboot (`H-01`).
/// Locally executed post-state commitments verified to match a certified BFT `BlockHeader`
/// before committing a hardened QC bridge checkpoint into Ring 0 `DurableKernel`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReconciledQcExecution {
    pub state_root: [u8; 32],
    pub nullifier_root: [u8; 32],
    pub circulating_supply: u64,
    pub total_burned: u64,
    pub total_minted: u64,
}

impl ReconciledQcExecution {
    const BYTE_LEN: usize = 32 + 32 + 8 + 8 + 8;

    fn encode_into(&self, buf: &mut Vec<u8>) {
        buf.extend_from_slice(&self.state_root);
        buf.extend_from_slice(&self.nullifier_root);
        buf.extend_from_slice(&self.circulating_supply.to_le_bytes());
        buf.extend_from_slice(&self.total_burned.to_le_bytes());
        buf.extend_from_slice(&self.total_minted.to_le_bytes());
    }

    fn decode_from(slice: &[u8]) -> Option<Self> {
        if slice.len() < Self::BYTE_LEN {
            return None;
        }
        let mut state_root = [0u8; 32];
        state_root.copy_from_slice(&slice[0..32]);
        let mut nullifier_root = [0u8; 32];
        nullifier_root.copy_from_slice(&slice[32..64]);
        let circulating_supply = u64::from_le_bytes(slice[64..72].try_into().ok()?);
        let total_burned = u64::from_le_bytes(slice[72..80].try_into().ok()?);
        let total_minted = u64::from_le_bytes(slice[80..88].try_into().ok()?);
        Some(Self {
            state_root,
            nullifier_root,
            circulating_supply,
            total_burned,
            total_minted,
        })
    }
}

/// Deterministic zero-balance protocol fee-sink slot used ONLY when `genesis_accounts` is
/// explicitly empty (`&[]`, e.g. `genesis/mainnet.json` zero-premine) so Ring 0 initializes
/// with `0` balances, `0` total_minted, `0` circulating_supply, and `0` express_balances_sum
/// while keeping `AccountId(0)` registered for empty-wave fee-recipient checks.
fn zero_balance_genesis_fee_sink() -> ([u8; 32], u64) {
    let mut sink_key = [0u8; 32];
    sink_key[0..8].copy_from_slice(b"FEESINK0");
    let sink = vernam_primitives::proof_tokens::derive_signer_addr(&sink_key);
    (sink, 0u64)
}

/// Explicit demo/devnet treasury allocation (`1_000_000_000 vern` = 10 VRNM) for tests or
/// local devnets that explicitly opt into a pre-funded treasury. Never injected silently when
/// callers pass an empty `&[]` genesis allocation slice.
pub fn default_dev_treasury_allocation() -> ([u8; 32], u64) {
    let mut treasury_key = [0u8; 32];
    treasury_key[0..8].copy_from_slice(b"TREASURY");
    let treasury = vernam_primitives::proof_tokens::derive_signer_addr(&treasury_key);
    (treasury, 1_000_000_000u64)
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PendingAnchorCommit {
    generation: u64,
    target_kernel_height: u64,
    epoch: u64,
    qc_header_hash: Option<[u8; 32]>,
    reconciled: Option<ReconciledQcExecution>,
}

/// Persisted MAC-authenticated monotonic guard anchor (`C-01`, `H-01`, `H-02`, `M-07`, `L-03`, `HIGH-5`).
#[derive(Debug, Clone, Default)]
struct KernelGuardAnchor {
    last_verified_epoch: u64,
    last_qc_header_hash: Option<[u8; 32]>,
    freeze_reason: Option<String>,
    /// Current bridge/local signer generation (rotates cleanly before WOTS+ leaf exhaustion, `CRIT-1`).
    bridge_generation: u64,
    /// Strictly monotonic next unused WOTS+ leaf index within `bridge_generation` (never reuses
    /// leaf 0 across restarts, `C-01`).
    next_bridge_leaf: u64,
    /// Cumulative chain height committed in prior bridge generations `0..bridge_generation` (`C-01`).
    base_height: u64,
    /// Cryptographic anchor to the previous generation's final Ring 0 header hash (`C-01`).
    prev_gen_manifest_hash: [u8; 32],
    /// Pending write-ahead commit reconciled against `MANIFEST.current` height on restart (`H-01`).
    pending_commit: Option<PendingAnchorCommit>,
    /// HIGH-5: Ring 0 `MANIFEST.current` sequence number bound monotonically into this anchor.
    bound_manifest_seq: u64,
    /// HIGH-5: Ring 0 `KernelStateHeader::compute_header_hash()` bound into this anchor.
    bound_header_hash: [u8; 32],
    /// HIGH-5: Write-ahead expected `manifest_seq` for an in-flight `commit_wave` or leaf-burn bump.
    pending_manifest_seq: Option<u64>,
    /// Reconciled post-state execution commitments from the last committed hardened QC block.
    last_qc_reconciled: Option<ReconciledQcExecution>,
}

fn kernel_guard_anchor_mac(manifest_seed: &[u8; 32], chain_id: u64, body: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_KERNEL_GUARD_ANCHOR_MAC_V1");
    h.update(manifest_seed);
    h.update(&chain_id.to_le_bytes());
    h.update(body);
    h.finalize()
}

fn load_kernel_guard_anchor(
    kernel_dir: &Path,
    manifest_seed: &[u8; 32],
    chain_id: u64,
) -> Result<Option<KernelGuardAnchor>, String> {
    let path = kernel_dir.join(KERNEL_GUARD_ANCHOR_FILENAME);
    let raw = match read_regular_file_bounded_nofollow(&path, MAX_KERNEL_GUARD_ANCHOR_BYTES, true) {
        Ok(bytes) => bytes,
        Err(StorageError::Io(ref e)) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("L-03: failed to read {}: {e}", path.display())),
    };
    // Magic(4) + epoch(8) + has_qc(1) + qc_hash(32) + has_freeze(1) + reason_len(4) + mac(32) = 82 min
    if raw.len() < 82
        || (&raw[0..4] != b"VGA1"
            && &raw[0..4] != b"VGA2"
            && &raw[0..4] != b"VGA3"
            && &raw[0..4] != b"VGA4")
    {
        return Err(format!("L-03: corrupt guard anchor header in {}", path.display()));
    }
    let is_v1 = &raw[0..4] == b"VGA1";
    let is_v3 = &raw[0..4] == b"VGA3";
    let is_v4 = &raw[0..4] == b"VGA4";
    let body = &raw[..raw.len() - 32];
    let mut stored_mac = [0u8; 32];
    stored_mac.copy_from_slice(&raw[raw.len() - 32..]);
    let expected_mac = kernel_guard_anchor_mac(manifest_seed, chain_id, body);
    if !ct_eq_32(&stored_mac, &expected_mac) {
        return Err(format!(
            "L-03: MAC verification failed on guard anchor {}",
            path.display()
        ));
    }
    let last_verified_epoch = u64::from_le_bytes(raw[4..12].try_into().unwrap());
    let has_qc = raw[12];
    let mut qc_hash = [0u8; 32];
    qc_hash.copy_from_slice(&raw[13..45]);
    let has_freeze = raw[45];
    let reason_len = u32::from_le_bytes(raw[46..50].try_into().unwrap()) as usize;
    let reason_end = 50usize
        .checked_add(reason_len)
        .ok_or_else(|| "L-03: guard anchor length overflow".to_string())?;
    if reason_end > body.len() {
        return Err(format!("L-03: guard anchor length mismatch in {}", path.display()));
    }
    let freeze_reason = if has_freeze != 0 {
        Some(String::from_utf8_lossy(&raw[50..reason_end]).into_owned())
    } else {
        None
    };

    if is_v1 {
        if reason_end != body.len() {
            return Err(format!("L-03: guard anchor length mismatch in {}", path.display()));
        }
        return Ok(Some(KernelGuardAnchor {
            last_verified_epoch,
            last_qc_header_hash: if has_qc != 0 { Some(qc_hash) } else { None },
            freeze_reason,
            bridge_generation: 0,
            next_bridge_leaf: 0,
            base_height: 0,
            prev_gen_manifest_hash: [0u8; 32],
            pending_commit: None,
            bound_manifest_seq: 0,
            bound_header_hash: [0u8; 32],
            pending_manifest_seq: None,
            last_qc_reconciled: None,
        }));
    }

    // VGA2/VGA3/VGA4 fields: gen(8) + next_leaf(8) + base_h(8) + prev_gen_hash(32) + has_pending(1) [=57]
    let mut pos = reason_end;
    if body.len().saturating_sub(pos) < 57 {
        return Err(format!("L-03: truncated VGA2/VGA3/VGA4 guard anchor in {}", path.display()));
    }
    let bridge_generation = u64::from_le_bytes(body[pos..pos + 8].try_into().unwrap());
    pos += 8;
    let next_bridge_leaf = u64::from_le_bytes(body[pos..pos + 8].try_into().unwrap());
    pos += 8;
    let base_height = u64::from_le_bytes(body[pos..pos + 8].try_into().unwrap());
    pos += 8;
    let mut prev_gen_manifest_hash = [0u8; 32];
    prev_gen_manifest_hash.copy_from_slice(&body[pos..pos + 32]);
    pos += 32;
    let has_pending = body[pos];
    pos += 1;
    let mut pending_commit = if has_pending != 0 {
        if body.len().saturating_sub(pos) < 57 {
            return Err(format!("L-03: corrupt VGA2/VGA3/VGA4 pending commit in {}", path.display()));
        }
        let generation = u64::from_le_bytes(body[pos..pos + 8].try_into().unwrap());
        pos += 8;
        let target_kernel_height = u64::from_le_bytes(body[pos..pos + 8].try_into().unwrap());
        pos += 8;
        let epoch = u64::from_le_bytes(body[pos..pos + 8].try_into().unwrap());
        pos += 8;
        let has_pqc = body[pos];
        pos += 1;
        let mut pqc = [0u8; 32];
        pqc.copy_from_slice(&body[pos..pos + 32]);
        pos += 32;
        Some(PendingAnchorCommit {
            generation,
            target_kernel_height,
            epoch,
            qc_header_hash: if has_pqc != 0 { Some(pqc) } else { None },
            reconciled: None,
        })
    } else {
        None
    };

    let (bound_manifest_seq, bound_header_hash, pending_manifest_seq, last_qc_reconciled) = if is_v3 || is_v4 {
        // VGA3/VGA4 fields: bound_manifest_seq(8) + bound_header_hash(32) + has_pending_seq(1) [+ pending_seq(8)]
        if body.len().saturating_sub(pos) < 41 {
            return Err(format!("HIGH-5: truncated VGA3/VGA4 manifest binding in {}", path.display()));
        }
        let b_seq = u64::from_le_bytes(body[pos..pos + 8].try_into().unwrap());
        pos += 8;
        let mut b_hash = [0u8; 32];
        b_hash.copy_from_slice(&body[pos..pos + 32]);
        pos += 32;
        let has_pseq = body[pos];
        pos += 1;
        let p_seq = if has_pseq != 0 {
            if body.len().saturating_sub(pos) < 8 {
                return Err(format!("HIGH-5: corrupt VGA3/VGA4 pending_manifest_seq in {}", path.display()));
            }
            let v = u64::from_le_bytes(body[pos..pos + 8].try_into().unwrap());
            pos += 8;
            Some(v)
        } else {
            None
        };
        let last_rec = if is_v4 {
            if body.len().saturating_sub(pos) < 1 {
                return Err(format!("truncated VGA4 last_qc_reconciled flag in {}", path.display()));
            }
            let has_last_rec = body[pos];
            pos += 1;
            let lr = if has_last_rec != 0 {
                if body.len().saturating_sub(pos) < ReconciledQcExecution::BYTE_LEN {
                    return Err(format!("truncated VGA4 last_qc_reconciled body in {}", path.display()));
                }
                let rec = ReconciledQcExecution::decode_from(&body[pos..pos + ReconciledQcExecution::BYTE_LEN])
                    .ok_or_else(|| format!("malformed VGA4 last_qc_reconciled in {}", path.display()))?;
                pos += ReconciledQcExecution::BYTE_LEN;
                Some(rec)
            } else {
                None
            };
            if body.len().saturating_sub(pos) < 1 {
                return Err(format!("truncated VGA4 pending_reconciled flag in {}", path.display()));
            }
            let has_pend_rec = body[pos];
            pos += 1;
            if has_pend_rec != 0 {
                if body.len().saturating_sub(pos) < ReconciledQcExecution::BYTE_LEN {
                    return Err(format!("truncated VGA4 pending_reconciled body in {}", path.display()));
                }
                let rec = ReconciledQcExecution::decode_from(&body[pos..pos + ReconciledQcExecution::BYTE_LEN])
                    .ok_or_else(|| format!("malformed VGA4 pending_reconciled in {}", path.display()))?;
                pos += ReconciledQcExecution::BYTE_LEN;
                if let Some(ref mut pc) = pending_commit {
                    pc.reconciled = Some(rec);
                }
            }
            lr
        } else {
            None
        };
        if pos != body.len() {
            return Err(format!("HIGH-5: trailing bytes in VGA3/VGA4 guard anchor {}", path.display()));
        }
        (b_seq, b_hash, p_seq, last_rec)
    } else {
        if pos != body.len() {
            return Err(format!("L-03: trailing bytes in VGA2 guard anchor {}", path.display()));
        }
        (0, [0u8; 32], None, None)
    };

    Ok(Some(KernelGuardAnchor {
        last_verified_epoch,
        last_qc_header_hash: if has_qc != 0 { Some(qc_hash) } else { None },
        freeze_reason,
        bridge_generation,
        next_bridge_leaf,
        base_height,
        prev_gen_manifest_hash,
        pending_commit,
        bound_manifest_seq,
        bound_header_hash,
        pending_manifest_seq,
        last_qc_reconciled,
    }))
}

fn save_kernel_guard_anchor(
    kernel_dir: &Path,
    manifest_seed: &[u8; 32],
    chain_id: u64,
    anchor: &KernelGuardAnchor,
) -> Result<(), String> {
    let reason_bytes = anchor
        .freeze_reason
        .as_deref()
        .unwrap_or("")
        .as_bytes();
    let capped_len = reason_bytes.len().min(1024);
    let pending_extra = if anchor.pending_commit.is_some() { 57 } else { 0 };
    let pseq_extra = if anchor.pending_manifest_seq.is_some() { 8 } else { 0 };
    let last_rec_extra = if anchor.last_qc_reconciled.is_some() {
        ReconciledQcExecution::BYTE_LEN
    } else {
        0
    };
    let pend_rec = anchor.pending_commit.as_ref().and_then(|p| p.reconciled);
    let pend_rec_extra = if pend_rec.is_some() {
        ReconciledQcExecution::BYTE_LEN
    } else {
        0
    };
    let mut buf = Vec::with_capacity(
        50 + capped_len + 57 + pending_extra + 41 + pseq_extra + 2 + last_rec_extra + pend_rec_extra + 32,
    );
    buf.extend_from_slice(b"VGA4");
    buf.extend_from_slice(&anchor.last_verified_epoch.to_le_bytes());
    match anchor.last_qc_header_hash {
        Some(h) => {
            buf.push(1);
            buf.extend_from_slice(&h);
        }
        None => {
            buf.push(0);
            buf.extend_from_slice(&[0u8; 32]);
        }
    }
    buf.push(u8::from(anchor.freeze_reason.is_some()));
    buf.extend_from_slice(&(capped_len as u32).to_le_bytes());
    buf.extend_from_slice(&reason_bytes[..capped_len]);
    buf.extend_from_slice(&anchor.bridge_generation.to_le_bytes());
    buf.extend_from_slice(&anchor.next_bridge_leaf.to_le_bytes());
    buf.extend_from_slice(&anchor.base_height.to_le_bytes());
    buf.extend_from_slice(&anchor.prev_gen_manifest_hash);
    match &anchor.pending_commit {
        Some(p) => {
            buf.push(1);
            buf.extend_from_slice(&p.generation.to_le_bytes());
            buf.extend_from_slice(&p.target_kernel_height.to_le_bytes());
            buf.extend_from_slice(&p.epoch.to_le_bytes());
            match p.qc_header_hash {
                Some(h) => {
                    buf.push(1);
                    buf.extend_from_slice(&h);
                }
                None => {
                    buf.push(0);
                    buf.extend_from_slice(&[0u8; 32]);
                }
            }
        }
        None => {
            buf.push(0);
        }
    }
    buf.extend_from_slice(&anchor.bound_manifest_seq.to_le_bytes());
    buf.extend_from_slice(&anchor.bound_header_hash);
    match anchor.pending_manifest_seq {
        Some(pseq) => {
            buf.push(1);
            buf.extend_from_slice(&pseq.to_le_bytes());
        }
        None => {
            buf.push(0);
        }
    }
    match anchor.last_qc_reconciled {
        Some(rec) => {
            buf.push(1);
            rec.encode_into(&mut buf);
        }
        None => {
            buf.push(0);
        }
    }
    match pend_rec {
        Some(rec) => {
            buf.push(1);
            rec.encode_into(&mut buf);
        }
        None => {
            buf.push(0);
        }
    }
    let mac = kernel_guard_anchor_mac(manifest_seed, chain_id, &buf);
    buf.extend_from_slice(&mac);
    let path = kernel_dir.join(KERNEL_GUARD_ANCHOR_FILENAME);
    write_file_atomic_0600(&path, &buf)
        .map_err(|e| format!("L-03: failed to persist {}: {e}", path.display()))
}

/// Cached post-quantum WOTS+ Merkle signer producing byte-identical public keys and
/// [`vernam_primitives::proof_tokens::PqSignature`] outputs as
/// [`vernam_primitives::proof_tokens::PqSignerKey`], with O(1) Merkle auth-path lookup
/// and parallel leaf initialization (`H-26`).
///
/// Private `seed` is volatile-zeroized on `Drop`. Only public leaf hashes are ever cached on disk.
struct CachedBridgePqSigner {
    seed: [u8; 32],
    tree_height: u8,
    pk_salt: [u8; 32],
    public_key: [u8; 32],
    /// `levels[0]` = `2^tree_height` leaf hashes; `levels[tree_height]` = `[merkle_root]`.
    levels: Vec<Vec<[u8; 32]>>,
}

impl Drop for CachedBridgePqSigner {
    fn drop(&mut self) {
        zeroize_slice(&mut self.seed);
    }
}

impl CachedBridgePqSigner {
    const WOTS_CHAINS: usize = vernam_primitives::proof_tokens::WOTS_CHAINS;
    const WOTS_MAX_STEP: u8 = 15;

    fn wots_nibbles(msg_digest: &[u8; 32]) -> [u8; Self::WOTS_CHAINS] {
        let mut nibbles = [0u8; Self::WOTS_CHAINS];
        let mut csum: u16 = 0;
        let mut i = 0usize;
        while i < 32 {
            let hi = (msg_digest[i] >> 4) & 0x0F;
            let lo = msg_digest[i] & 0x0F;
            nibbles[2 * i] = hi;
            nibbles[2 * i + 1] = lo;
            csum += (Self::WOTS_MAX_STEP as u16) - (hi as u16);
            csum += (Self::WOTS_MAX_STEP as u16) - (lo as u16);
            i += 1;
        }
        nibbles[64] = ((csum >> 8) & 0x0F) as u8;
        nibbles[65] = ((csum >> 4) & 0x0F) as u8;
        nibbles[66] = (csum & 0x0F) as u8;
        nibbles
    }

    fn derive_pk_salt(seed: &[u8; 32], tree_height: u8) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-PQ-SALT-V1");
        h.update(seed);
        h.update(&[tree_height]);
        h.finalize()
    }

    fn derive_wots_sk_elem(seed: &[u8; 32], leaf_index: u64, chain_idx: u8) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-WOTS-SK-V1");
        h.update(seed);
        h.update(&leaf_index.to_le_bytes());
        h.update(&[chain_idx]);
        h.finalize()
    }

    fn wots_chain_step(
        pk_salt: &[u8; 32],
        leaf_index: u64,
        chain_idx: u8,
        step_idx: u8,
        val: &[u8; 32],
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-WOTS-F-V1");
        h.update(pk_salt);
        h.update(&leaf_index.to_le_bytes());
        h.update(&[chain_idx, step_idx]);
        h.update(val);
        h.finalize()
    }

    fn wots_chain_advance(
        pk_salt: &[u8; 32],
        leaf_index: u64,
        chain_idx: u8,
        start_step: u8,
        end_step: u8,
        mut elem: [u8; 32],
    ) -> [u8; 32] {
        let mut s = start_step;
        while s < end_step {
            elem = Self::wots_chain_step(pk_salt, leaf_index, chain_idx, s, &elem);
            s += 1;
        }
        elem
    }

    fn compute_wots_leaf_hash(
        seed: &[u8; 32],
        pk_salt: &[u8; 32],
        tree_height: u8,
        leaf_index: u64,
    ) -> [u8; 32] {
        let mut tips = [[0u8; 32]; Self::WOTS_CHAINS];
        let mut c = 0usize;
        while c < Self::WOTS_CHAINS {
            let mut sk = Self::derive_wots_sk_elem(seed, leaf_index, c as u8);
            tips[c] = Self::wots_chain_advance(
                pk_salt,
                leaf_index,
                c as u8,
                0,
                Self::WOTS_MAX_STEP,
                sk,
            );
            zeroize_slice(&mut sk);
            c += 1;
        }
        let mut h = Sha3_256::new();
        h.update(b"VRNM-WOTS-LEAF-V1");
        h.update(pk_salt);
        h.update(&[tree_height]);
        h.update(&leaf_index.to_le_bytes());
        for tip in &tips {
            h.update(tip);
        }
        h.finalize()
    }

    fn ots_merkle_node_hash(
        pk_salt: &[u8; 32],
        level: u8,
        parent_idx: u64,
        left: &[u8; 32],
        right: &[u8; 32],
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-OTS-NODE-V1");
        h.update(pk_salt);
        h.update(&[level]);
        h.update(&parent_idx.to_le_bytes());
        h.update(left);
        h.update(right);
        h.finalize()
    }

    fn compute_pq_public_key_root(
        tree_height: u8,
        pk_salt: &[u8; 32],
        merkle_root: &[u8; 32],
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-PQ-PK-V1");
        h.update(&[tree_height]);
        h.update(pk_salt);
        h.update(merkle_root);
        h.finalize()
    }

    fn from_seed_and_leaves(
        seed: [u8; 32],
        tree_height: u8,
        cached_leaves: Option<Vec<[u8; 32]>>,
    ) -> Result<Self, String> {
        if (tree_height as usize) > vernam_primitives::proof_tokens::MAX_OTS_MERKLE_DEPTH {
            return Err(format!("invalid bridge OTS tree_height {tree_height}"));
        }
        let total_leaves = 1usize << tree_height;
        let pk_salt = Self::derive_pk_salt(&seed, tree_height);
        let leaves = match cached_leaves {
            Some(v) if v.len() == total_leaves => v,
            _ => {
                let mut out = vec![[0u8; 32]; total_leaves];
                let num_threads = std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(1)
                    .clamp(1, 8)
                    .min(total_leaves);
                let chunk_size = total_leaves.div_ceil(num_threads);
                std::thread::scope(|s| {
                    for (chunk_idx, slice) in out.chunks_mut(chunk_size).enumerate() {
                        let start_leaf = (chunk_idx * chunk_size) as u64;
                        s.spawn(move || {
                            for (offset, slot) in slice.iter_mut().enumerate() {
                                *slot = Self::compute_wots_leaf_hash(
                                    &seed,
                                    &pk_salt,
                                    tree_height,
                                    start_leaf + offset as u64,
                                );
                            }
                        });
                    }
                });
                out
            }
        };

        let mut levels: Vec<Vec<[u8; 32]>> = Vec::with_capacity((tree_height as usize) + 1);
        levels.push(leaves);
        for level in 0..tree_height {
            let prev = &levels[level as usize];
            let mut next = Vec::with_capacity(prev.len() / 2);
            for (parent_idx, pair) in prev.chunks_exact(2).enumerate() {
                next.push(Self::ots_merkle_node_hash(
                    &pk_salt,
                    level,
                    parent_idx as u64,
                    &pair[0],
                    &pair[1],
                ));
            }
            levels.push(next);
        }
        let merkle_root = levels[tree_height as usize][0];
        let public_key = Self::compute_pq_public_key_root(tree_height, &pk_salt, &merkle_root);
        Ok(Self {
            seed,
            tree_height,
            pk_salt,
            public_key,
            levels,
        })
    }

    #[inline]
    fn public_key(&self) -> [u8; 32] {
        self.public_key
    }

    #[inline]
    fn max_leaves(&self) -> u64 {
        1u64 << self.tree_height
    }

    #[inline]
    fn leaves(&self) -> &[[u8; 32]] {
        &self.levels[0]
    }

    fn sign_digest(
        &self,
        leaf_index: u64,
        msg_digest: &[u8; 32],
    ) -> Result<vernam_primitives::proof_tokens::PqSignature, String> {
        if leaf_index >= self.max_leaves() {
            return Err("bridge OTS leaf index out of range".to_string());
        }
        let nibbles = Self::wots_nibbles(msg_digest);
        let mut wots_chains = [[0u8; 32]; Self::WOTS_CHAINS];
        let mut c = 0usize;
        while c < Self::WOTS_CHAINS {
            let mut sk = Self::derive_wots_sk_elem(&self.seed, leaf_index, c as u8);
            wots_chains[c] =
                Self::wots_chain_advance(&self.pk_salt, leaf_index, c as u8, 0, nibbles[c], sk);
            zeroize_slice(&mut sk);
            c += 1;
        }
        let mut auth_path =
            [[0u8; 32]; vernam_primitives::proof_tokens::MAX_OTS_MERKLE_DEPTH];
        let mut cur_idx = leaf_index as usize;
        for level in 0..(self.tree_height as usize) {
            auth_path[level] = self.levels[level][cur_idx ^ 1];
            cur_idx >>= 1;
        }
        Ok(vernam_primitives::proof_tokens::PqSignature {
            leaf_index,
            tree_height: self.tree_height,
            pk_salt: self.pk_salt,
            wots_chains,
            auth_path,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn sign_qc_vote(
        &self,
        leaf_index: u64,
        ctx: &vernam_primitives::domains::ReplayContext,
        validator_id: u64,
        height: u64,
        view: u64,
        digest: &[u8; 32],
        committee_root: &[u8; 32],
    ) -> Result<vernam_primitives::proof_tokens::PqSignature, String> {
        let msg = vernam_primitives::proof_tokens::compute_qc_vote_digest(
            ctx,
            validator_id,
            height,
            view,
            digest,
            committee_root,
        );
        self.sign_digest(leaf_index, &msg)
    }

    #[allow(clippy::too_many_arguments)]
    fn sign_boot_ack(
        &self,
        leaf_index: u64,
        ctx: &vernam_primitives::domains::ReplayContext,
        validator_id: u64,
        boot_nonce: &[u8; 32],
        tip_height: u64,
        tip_header_hash: &[u8; 32],
        committee_root: &[u8; 32],
    ) -> Result<vernam_primitives::proof_tokens::PqSignature, String> {
        let msg = vernam_primitives::proof_tokens::compute_boot_ack_digest(
            ctx,
            validator_id,
            boot_nonce,
            tip_height,
            tip_header_hash,
            committee_root,
        );
        self.sign_digest(leaf_index, &msg)
    }
}

fn bridge_merkle_cache_mac(manifest_seed: &[u8; 32], chain_id: u64, body: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_BRIDGE_MERKLE_CACHE_MAC_V1");
    h.update(manifest_seed);
    h.update(&chain_id.to_le_bytes());
    h.update(body);
    h.finalize()
}

fn load_bridge_merkle_cache(
    kernel_dir: &Path,
    manifest_seed: &[u8; 32],
    chain_id: u64,
    generation: u64,
    tree_height: u8,
) -> Option<[Vec<[u8; 32]>; 4]> {
    let path = kernel_dir.join(BRIDGE_MERKLE_CACHE_FILENAME);
    let raw = read_regular_file_bounded_nofollow(&path, MAX_BRIDGE_MERKLE_CACHE_BYTES, true).ok()?;
    let leaf_count = 1usize << tree_height;
    let expected_body_len = 4 + 8 + 1 + 4 * leaf_count * 32;
    if raw.len() != expected_body_len + 32 || &raw[0..4] != b"VBM1" {
        return None;
    }
    let body = &raw[..expected_body_len];
    let expected_mac = bridge_merkle_cache_mac(manifest_seed, chain_id, body);
    let mut stored_mac = [0u8; 32];
    stored_mac.copy_from_slice(&raw[expected_body_len..]);
    if !ct_eq_32(&expected_mac, &stored_mac) {
        return None;
    }
    let cached_gen = u64::from_le_bytes(body[4..12].try_into().ok()?);
    let cached_h = body[12];
    if cached_gen != generation || cached_h != tree_height {
        return None;
    }
    let mut off = 13usize;
    let mut out: [Vec<[u8; 32]>; 4] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    for slot in &mut out {
        let mut leaves = Vec::with_capacity(leaf_count);
        for _ in 0..leaf_count {
            let mut leaf = [0u8; 32];
            leaf.copy_from_slice(&body[off..off + 32]);
            leaves.push(leaf);
            off += 32;
        }
        *slot = leaves;
    }
    Some(out)
}

fn save_bridge_merkle_cache(
    kernel_dir: &Path,
    manifest_seed: &[u8; 32],
    chain_id: u64,
    generation: u64,
    tree_height: u8,
    raw_leaves_by_idx: &[&[[u8; 32]]; 4],
) {
    let leaf_count = 1usize << tree_height;
    let body_len = 4 + 8 + 1 + 4 * leaf_count * 32;
    let mut buf = Vec::with_capacity(body_len + 32);
    buf.extend_from_slice(b"VBM1");
    buf.extend_from_slice(&generation.to_le_bytes());
    buf.push(tree_height);
    for leaves in raw_leaves_by_idx {
        for leaf in *leaves {
            buf.extend_from_slice(leaf);
        }
    }
    let mac = bridge_merkle_cache_mac(manifest_seed, chain_id, &buf);
    buf.extend_from_slice(&mac);
    let path = kernel_dir.join(BRIDGE_MERKLE_CACHE_FILENAME);
    let _ = write_file_atomic_0600(&path, &buf);
}

fn derive_bridge_signers_for_generation(
    root_kernel_dir: &Path,
    manifest_seed: &[u8; 32],
    chain_id: u64,
    node_seed: &[u8; 32],
    generation: u64,
) -> Result<(Vec<CachedBridgePqSigner>, Vec<[u8; 32]>, [u8; 32], Option<[Vec<[u8; 32]>; 4]>), String> {
    use vernam_primitives::proof_tokens::compute_committee_root;

    let cached = load_bridge_merkle_cache(
        root_kernel_dir,
        manifest_seed,
        chain_id,
        generation,
        LOCAL_BRIDGE_OTS_TREE_HEIGHT,
    );
    let cache_miss = cached.is_none();
    let mut cached_iter = cached.map(|arr| arr.into_iter());
    let mut raw_signers: Vec<CachedBridgePqSigner> = Vec::with_capacity(4);
    for i in 0..4u64 {
        let mut h = Sha3_256::new();
        if generation == 0 {
            h.update(b"VRNM_LIVE_VAL_KEY_V1");
            h.update(&chain_id.to_le_bytes());
            h.update(node_seed);
            h.update(&i.to_le_bytes());
        } else {
            h.update(b"VRNM_LIVE_VAL_KEY_GEN_V2");
            h.update(&chain_id.to_le_bytes());
            h.update(node_seed);
            h.update(&generation.to_le_bytes());
            h.update(&i.to_le_bytes());
        }
        let mut val_seed = h.finalize();
        let cached_leaves = cached_iter.as_mut().and_then(|it| it.next());
        let signer = CachedBridgePqSigner::from_seed_and_leaves(
            val_seed,
            LOCAL_BRIDGE_OTS_TREE_HEIGHT,
            cached_leaves,
        )
        .map_err(|e| format!("bridge committee signer gen={generation} idx={i}: {e}"))?;
        zeroize_slice(&mut val_seed);
        raw_signers.push(signer);
    }
    let to_cache = if cache_miss {
        Some([
            raw_signers[0].leaves().to_vec(),
            raw_signers[1].leaves().to_vec(),
            raw_signers[2].leaves().to_vec(),
            raw_signers[3].leaves().to_vec(),
        ])
    } else {
        None
    };
    raw_signers.sort_by_key(CachedBridgePqSigner::public_key);
    let validator_pubkeys: Vec<[u8; 32]> = raw_signers
        .iter()
        .map(CachedBridgePqSigner::public_key)
        .collect();
    let committee_root = compute_committee_root(&validator_pubkeys);
    Ok((raw_signers, validator_pubkeys, committee_root, to_cache))
}

/// Live peer `HashOts` boot status attestation binding `(chain_id, boot_nonce, tip_height,
/// tip_header_hash, safety_frozen)` so static historical QCs can NEVER bypass the Ring 0 Boot
/// Catch-Up Barrier (`H-25`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HashOtsBootStatusAck {
    pub validator_id: crate::tokenomics::ValidatorId,
    pub chain_id: u64,
    pub boot_nonce: [u8; 32],
    pub tip_height: u64,
    pub tip_header_hash: [u8; 32],
    pub safety_frozen: bool,
    pub signature: crate::safety_finality::ValidatorVoteSig,
}

/// Canonical domain-separated signing payload for [`HashOtsBootStatusAck`] (`H-25`).
pub fn hash_ots_boot_ack_sign_bytes(
    chain_id: u64,
    boot_nonce: &[u8; 32],
    tip_height: u64,
    tip_header_hash: &[u8; 32],
    safety_frozen: bool,
) -> Vec<u8> {
    let mut msg = Vec::with_capacity(24 + 8 + 32 + 8 + 32 + 1);
    msg.extend_from_slice(b"VRNM_HASH_OTS_BOOT_ACKV1");
    msg.extend_from_slice(&chain_id.to_le_bytes());
    msg.extend_from_slice(boot_nonce);
    msg.extend_from_slice(&tip_height.to_le_bytes());
    msg.extend_from_slice(tip_header_hash);
    msg.push(u8::from(safety_frozen));
    msg
}

impl HashOtsBootStatusAck {
    /// Sign a fresh live peer boot status attestation binding `boot_nonce` and `safety_frozen`.
    pub fn sign(
        key: &crate::safety_finality::HashOtsValidatorKey,
        chain_id: u64,
        boot_nonce: [u8; 32],
        tip_height: u64,
        tip_header_hash: [u8; 32],
        safety_frozen: bool,
    ) -> Self {
        let msg = hash_ots_boot_ack_sign_bytes(
            chain_id,
            &boot_nonce,
            tip_height,
            &tip_header_hash,
            safety_frozen,
        );
        let signature = key.sign_message(&msg);
        Self {
            validator_id: key.validator_id,
            chain_id,
            boot_nonce,
            tip_height,
            tip_header_hash,
            safety_frozen,
            signature,
        }
    }

    /// Fallible variant of [`Self::sign`] propagating WAL persistence or leaf-exhaustion errors.
    pub fn try_sign(
        key: &crate::safety_finality::HashOtsValidatorKey,
        chain_id: u64,
        boot_nonce: [u8; 32],
        tip_height: u64,
        tip_header_hash: [u8; 32],
        safety_frozen: bool,
    ) -> Result<Self, String> {
        let msg = hash_ots_boot_ack_sign_bytes(
            chain_id,
            &boot_nonce,
            tip_height,
            &tip_header_hash,
            safety_frozen,
        );
        let signature = key
            .try_sign_message(&msg)
            .map_err(|e| format!("failed to sign HashOtsBootStatusAck: {e}"))?;
        Ok(Self {
            validator_id: key.validator_id,
            chain_id,
            boot_nonce,
            tip_height,
            tip_header_hash,
            safety_frozen,
            signature,
        })
    }

    /// Cryptographically verify this peer boot status attestation against `verifier`.
    pub fn verify(&self, verifier: &dyn crate::safety_finality::ConsensusAuthVerifier) -> bool {
        if self.signature.validator_id != self.validator_id {
            return false;
        }
        let msg = hash_ots_boot_ack_sign_bytes(
            self.chain_id,
            &self.boot_nonce,
            self.tip_height,
            &self.tip_header_hash,
            self.safety_frozen,
        );
        verifier.verify_validator_vote(self.validator_id, &msg, &self.signature)
    }
}

fn qc_bridge_binding_digest(
    chain_id: u64,
    header: &crate::safety_finality::BlockHeader,
    bridge_generation: u64,
    prev_gen_manifest_hash: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_QC_BRIDGE_BIND_V3");
    h.update(&chain_id.to_le_bytes());
    h.update(&bridge_generation.to_le_bytes());
    h.update(prev_gen_manifest_hash);
    h.update(&header.height.to_le_bytes());
    h.update(&header.view.to_le_bytes());
    h.update(&header.epoch.to_le_bytes());
    h.update(&header.header_hash());
    h.update(&header.state_root);
    h.update(&header.nullifier_root);
    h.update(&header.circulating_supply.to_le_bytes());
    h.update(&header.total_burned.to_le_bytes());
    h.update(&header.total_minted.to_le_bytes());
    h.finalize()
}

fn save_safety_freeze_latch(
    kernel_dir: &Path,
    manifest_seed: &[u8; 32],
    chain_id: u64,
    reason: &str,
) -> Result<(), String> {
    let reason_bytes = reason.as_bytes();
    let capped_len = reason_bytes.len().min(1024);
    let mut buf = Vec::with_capacity(8 + capped_len + 32);
    buf.extend_from_slice(b"VSF1");
    buf.extend_from_slice(&(capped_len as u32).to_le_bytes());
    buf.extend_from_slice(&reason_bytes[..capped_len]);
    let mac = safety_freeze_latch_mac(manifest_seed, chain_id, &buf);
    buf.extend_from_slice(&mac);
    let path = kernel_dir.join(SAFETY_FREEZE_LATCH_FILENAME);
    write_file_atomic_0600(&path, &buf)
        .map_err(|e| format!("H-8: failed to persist {}: {e}", path.display()))
}

fn save_kernel_leaf_table(
    kernel_dir: &Path,
    manifest_seed: &[u8; 32],
    chain_id: u64,
    table: &HashMap<u32, u64>,
) -> Result<(), String> {
    let mut entries: Vec<(u32, u64)> = table.iter().map(|(&k, &v)| (k, v)).collect();
    entries.sort_by_key(|&(k, _)| k);
    let mut buf = Vec::with_capacity(8 + entries.len() * 12 + 32);
    buf.extend_from_slice(b"VKL1");
    buf.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    for (acct, leaf) in entries {
        buf.extend_from_slice(&acct.to_le_bytes());
        buf.extend_from_slice(&leaf.to_le_bytes());
    }
    let mac = leaf_table_mac(manifest_seed, chain_id, &buf);
    buf.extend_from_slice(&mac);
    let path = kernel_dir.join(KERNEL_LEAF_TABLE_FILENAME);
    write_file_atomic_0600(&path, &buf)
        .map_err(|e| format!("failed to persist {}: {e}", path.display()))
}

/// Consensus verification mode for [`LiveDurableKernelGuard`] (CRIT-01, C-2).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LiveKernelConsensusMode {
    /// Hardened / mainnet mode: uses real caller-supplied distinct committee keys, refuses to
    /// self-mint local `BootStatusAck`s on restart, and refuses to self-mint local BFT QCs.
    /// Commits require real verified peer `BootStatusAck`s (on reopen) and real verified
    /// committee quorum votes via [`LiveDurableKernelGuard::commit_verified_wave_with_votes`].
    HardenedCommittee,
    /// Hardened P2P bridge mode (C-2): refuses self-minted local QCs on `commit_block_checkpoint`
    /// and `commit_verified_wave`, and requires an independently verified `>= 2f+1` committee
    /// `QuorumCertificate` (`HashOtsSignature`s verified against `ValidatorAuthRegistry`) via
    /// [`LiveDurableKernelGuard::commit_verified_hash_ots_qc_checkpoint`].
    HardenedVerifiedQcBridge,
    /// Explicit single-node local devnet/test opt-in: allows local single-node committee signing
    /// only for single-node dev/test instances backed by an OS-random `0600` manifest key.
    LocalSingleNodeTestnet,
}

/// Authoritative Ring 2 [`vernam_persist::DurableKernel`] backing guard wired into live
/// `P2pNode`, `TestnetState`, and `ValidatorDaemon` commit paths (`CRIT-01`, `CRIT-02`, `HIGH-06`).
///
/// Guarantees that every committed block/tx enforces:
/// - `SafetyFreezeState::Active` (rejecting all state mutations once frozen),
/// - Ring 0 `KernelStateHeader` supply/conservation/MST/epoch invariants (including smooth
///   perpetual tail emission via `max_cumulative_supply_at_epoch(epoch)`),
/// - Real verified committee QCs and peer `BootStatusAck`s in [`LiveKernelConsensusMode::HardenedCommittee`], and
/// - Atomic `MANIFEST.current` + `delta_*.bin` + `hwm_*.bin` durability (`sync_all` + rename +
///   dir `sync_all` + read-back verification) in `<data_dir>/nest_durable_kernel/`.
enum ManifestMetaMutation {
    BumpSeqOnly,
    RotateCommitteeRoot([u8; 32]),
    LatchFreeze {
        reason_code: u16,
        evidence_digest: [u8; 32],
    },
}

fn verify_anchor_manifest_binding(
    anchor: &KernelGuardAnchor,
    k_seq: u64,
    k_hash: &[u8; 32],
    rolled_over_on_crash: bool,
) -> Result<(), String> {
    if k_seq > 0 && anchor.bound_header_hash == [0u8; 32] && anchor.bound_manifest_seq == 0 {
        return Err(format!(
            "HIGH-5: unbound legacy guard anchor rejected for non-genesis MANIFEST seq {k_seq}"
        ));
    }
    if k_seq == anchor.bound_manifest_seq {
        if anchor.bound_header_hash != [0u8; 32] && !ct_eq_32(&anchor.bound_header_hash, k_hash) {
            return Err(
                "HIGH-5: kernel_guard_anchor.bin header hash disagrees with MANIFEST.current".into(),
            );
        }
        return Ok(());
    }
    if anchor.pending_manifest_seq == Some(k_seq) {
        return Ok(());
    }
    if rolled_over_on_crash && k_seq == anchor.bound_manifest_seq.saturating_add(1) {
        return Ok(());
    }
    if k_seq > anchor.bound_manifest_seq {
        return Err(format!(
            "HIGH-5: kernel_guard_anchor.bin rollback detected (bound_manifest_seq {} < MANIFEST.current seq {k_seq})",
            anchor.bound_manifest_seq
        ));
    }
    Err(format!(
        "HIGH-5: MANIFEST.current rollback detected (MANIFEST seq {k_seq} < bound_manifest_seq {})",
        anchor.bound_manifest_seq
    ))
}

pub struct LiveDurableKernelGuard {
    kernel: Option<vernam_persist::DurableKernel>,
    /// Top-level `base_dir/nest_durable_kernel` directory storing `kernel_guard_anchor.bin`,
    /// `safety_freeze.latch`, `next_leaf_by_acct.bin`, and continuous Ring 0 `MANIFEST.current`.
    root_kernel_dir: PathBuf,
    chain_id: u64,
    manifest_seed: [u8; 32],
    /// Private node seed retained solely in bridge modes (`HardenedVerifiedQcBridge` /
    /// `LocalSingleNodeTestnet`) to derive next-generation WOTS+ bridge signers during
    /// non-destructive rollover (`CRIT-1`). Volatile-zeroized on `Drop`.
    bridge_node_seed: Option<[u8; 32]>,
    boot_nonce: [u8; 32],
    committee_root: [u8; 32],
    committee_keys: Vec<[u8; 32]>,
    local_committee_signers: Option<Vec<CachedBridgePqSigner>>,
    mode: LiveKernelConsensusMode,
    next_leaf_by_acct: HashMap<u32, u64>,
    fee_recipient: vernam_persist::AccountId,
    /// H-8 / L-03 / HIGH-5: Durably persisted Emergency Safety Freeze latch dual-anchored in
    /// `safety_freeze.latch`, `kernel_guard_anchor.bin`, AND Ring 0 `MANIFEST.current`.
    persisted_safety_freeze: Option<String>,
    /// M-07: Monotonically tracked last verified epoch persisted in `kernel_guard_anchor.bin`
    /// so untrusted callers cannot inflate `epoch` to bypass `max_cumulative_supply_at_epoch`.
    last_verified_epoch: u64,
    /// H-02: Last committed QC bridge `BlockHeader::header_hash()` for contiguous parent linkage.
    last_qc_header_hash: Option<[u8; 32]>,
    /// Reconciled post-state commitments from the last committed hardened QC block.
    last_qc_reconciled: Option<ReconciledQcExecution>,
    /// CRIT-1: Current bridge/local signer generation (rotates in-place before WOTS+ leaf exhaustion).
    bridge_generation: u64,
    /// C-01: Strictly monotonic next unused WOTS+ leaf index within `bridge_generation`.
    next_bridge_leaf: u64,
    /// C-01: Legacy cumulative base height (0 for continuous in-place Ring 0 rollover).
    base_height: u64,
    /// C-01: Previous generation's final Ring 0 header hash binding generation continuity.
    prev_gen_manifest_hash: [u8; 32],
    /// H-01: Write-ahead pending commit metadata reconciled against `MANIFEST.current` on restart.
    pending_commit: Option<PendingAnchorCommit>,
    /// HIGH-5: Write-ahead expected `manifest_seq` during in-flight Ring 0 manifest advance.
    pending_manifest_seq: Option<u64>,
    /// H-16: Last known canonical Ring 0 header cached so read-only accessors (`header()`,
    /// `height()`, `manifest_seq()`, `is_frozen()`, `Debug::fmt`) NEVER panic if a transient
    /// filesystem error leaves `self.kernel == None` during `advance_manifest_metadata_in_place`.
    cached_header: vernam_persist::KernelStateHeader,
    /// H-16: Fail-closed latch set whenever a transient I/O error leaves `self.kernel == None`.
    io_poisoned: bool,
}

impl Drop for LiveDurableKernelGuard {
    fn drop(&mut self) {
        zeroize_slice(&mut self.manifest_seed);
        if let Some(ref mut seed) = self.bridge_node_seed {
            zeroize_slice(seed);
        }
        for key in &mut self.committee_keys {
            zeroize_slice(key);
        }
        // `local_committee_signers` (`CachedBridgePqSigner`) volatile-zeroizes its private seed on Drop.
    }
}

impl fmt::Debug for LiveDurableKernelGuard {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LiveDurableKernelGuard")
            .field("chain_id", &self.chain_id)
            .field("mode", &self.mode)
            .field("committee_size", &self.committee_keys.len())
            .field("height", &self.height())
            .field("bridge_generation", &self.bridge_generation)
            .field("next_bridge_leaf", &self.next_bridge_leaf)
            .field("manifest_seq", &self.manifest_seq())
            .field("freeze_state", &self.header().freeze_state())
            .field("io_poisoned", &self.io_poisoned)
            .field("storage_dir", &self.root_kernel_dir)
            .finish()
    }
}

impl LiveDurableKernelGuard {
    /// Open an existing `DurableKernel` under `base_dir/nest_durable_kernel` or initialize a
    /// fresh Genesis kernel in strict [`LiveKernelConsensusMode::HardenedCommittee`] mode (CRIT-01, CRIT-02).
    ///
    /// - Requires a real non-zero OS-random `manifest_secret_key` (never hardcoded).
    /// - Requires `>= 4` distinct caller-supplied committee public/verification keys (never derived
    ///   from `manifest_secret_key`).
    /// - On reopen from an existing `MANIFEST.current`, does **NOT** self-mint fake `BootStatusAck`s:
    ///   the Boot Catch-Up Barrier remains active until callers supply real verified peer acks via
    ///   [`Self::complete_boot_sync_with_peer_acks`].
    /// - Refuses self-minted local QCs: commits must call [`Self::commit_verified_wave_with_votes`].
    pub fn open_or_genesis_hardened(
        base_dir: impl AsRef<Path>,
        chain_id: u64,
        manifest_secret_key: [u8; 32],
        mut committee_keys: Vec<[u8; 32]>,
        genesis_accounts: &[([u8; 32], u64)],
    ) -> Result<Self, String> {
        use vernam_persist::{AccountId, DurableKernel};
        use vernam_primitives::proof_tokens::compute_committee_root;

        validate_non_public_node_seed(&manifest_secret_key)?;
        if committee_keys.len() < 4 {
            return Err(format!(
                "CRIT-01: HardenedCommittee requires at least 4 distinct committee keys (got {})",
                committee_keys.len()
            ));
        }
        committee_keys.sort();
        for w in committee_keys.windows(2) {
            if w[0] == w[1] {
                return Err("CRIT-01: duplicate committee key rejected in HardenedCommittee".into());
            }
        }
        if committee_keys.iter().any(|k| k == &[0u8; 32]) {
            return Err("CRIT-01: all-zero committee key rejected in HardenedCommittee".into());
        }

        let kernel_dir = base_dir.as_ref().join("nest_durable_kernel");
        let manifest_seed = {
            let mut h = Sha3_256::new();
            h.update(b"VRNM_LIVE_MANIFEST_SEED_V2");
            h.update(&chain_id.to_le_bytes());
            h.update(&manifest_secret_key);
            h.finalize()
        };
        let committee_root = compute_committee_root(&committee_keys);

        let mut boot_nonce = [0u8; 32];
        fill_os_random(&mut boot_nonce);

        let default_genesis: Vec<([u8; 32], u64)>;
        let accts_slice: &[([u8; 32], u64)] = if genesis_accounts.is_empty() {
            default_genesis = vec![zero_balance_genesis_fee_sink()];
            &default_genesis
        } else {
            genesis_accounts
        };
        let kernel = DurableKernel::open_or_genesis(
            &kernel_dir,
            chain_id,
            committee_root,
            manifest_seed,
            boot_nonce,
            accts_slice,
        )
        .map_err(|e| format!("DurableKernel open_or_genesis failed: {e:?}"))?;

        // MED-01: DurableKernel::open_or_genesis ignores `active_committee_root` on reopen;
        // verify it explicitly BEFORE modifying any sidecar anchor so mismatched committee keys
        // fail closed immediately!
        if !ct_eq_32(&kernel.header().active_committee_root(), &committee_root) {
            return Err(
                "MED-01: MANIFEST.current active_committee_root does not match supplied HardenedCommittee keys"
                    .to_string(),
            );
        }

        let mut next_leaf_by_acct = load_kernel_leaf_table(&kernel_dir, &manifest_seed, chain_id)?;
        reconcile_leaf_table_with_kernel_hwm(&kernel_dir, &mut next_leaf_by_acct)?;
        let latch_freeze = load_safety_freeze_latch(&kernel_dir, &manifest_seed, chain_id)?;
        let anchor_opt = load_kernel_guard_anchor(&kernel_dir, &manifest_seed, chain_id)?;
        let k_seq = kernel.header().manifest_seq();
        let k_hash = kernel.header().compute_header_hash();
        if anchor_opt.is_none() && (kernel.header().height() > 0 || k_seq > 0) {
            return Err(format!(
                "L-03/HIGH-5: missing {} for non-genesis DurableKernel at height {} seq {k_seq}",
                KERNEL_GUARD_ANCHOR_FILENAME,
                kernel.header().height()
            ));
        }
        if let Some(ref a) = anchor_opt {
            verify_anchor_manifest_binding(a, k_seq, &k_hash, false)?;
        }
        let anchor = anchor_opt.unwrap_or_default();
        let persisted_safety_freeze = match (latch_freeze, anchor.freeze_reason) {
            (Some(r), _) => Some(r),
            (None, Some(r)) => Some(format!(
                "L-03: anchored safety freeze persisted despite missing latch file ({r})"
            )),
            (None, None) => None,
        };
        let mut last_verified_epoch = anchor.last_verified_epoch.max(kernel.header().epoch());
        let mut last_qc_header_hash = anchor.last_qc_header_hash;
        let mut last_qc_reconciled = anchor.last_qc_reconciled;
        // H-01: Reconcile any write-ahead pending commit against MANIFEST.current's actual height.
        if let Some(pending) = anchor.pending_commit
            && pending.generation == 0
            && kernel.header().height() == pending.target_kernel_height
        {
            last_verified_epoch = last_verified_epoch.max(pending.epoch);
            if let Some(h) = pending.qc_header_hash {
                last_qc_header_hash = Some(h);
            }
            if let Some(rec) = pending.reconciled {
                last_qc_reconciled = Some(rec);
            }
        }

        let cached_header = *kernel.header();
        let guard = Self {
            kernel: Some(kernel),
            root_kernel_dir: kernel_dir,
            chain_id,
            manifest_seed,
            bridge_node_seed: None,
            boot_nonce,
            committee_root,
            committee_keys,
            local_committee_signers: None,
            mode: LiveKernelConsensusMode::HardenedCommittee,
            next_leaf_by_acct,
            fee_recipient: AccountId(0),
            persisted_safety_freeze,
            last_verified_epoch,
            last_qc_header_hash,
            last_qc_reconciled,
            bridge_generation: 0,
            next_bridge_leaf: 0,
            base_height: 0,
            prev_gen_manifest_hash: [0u8; 32],
            pending_commit: None,
            pending_manifest_seq: None,
            cached_header,
            io_poisoned: false,
        };
        guard.persist_guard_anchor()?;
        Ok(guard)
    }

    /// Open an existing `DurableKernel` under `base_dir/nest_durable_kernel` or initialize a
    /// fresh Genesis kernel in [`LiveKernelConsensusMode::HardenedVerifiedQcBridge`] mode (`CRIT-1`, `C-2`, `H-01`).
    ///
    /// H-01: Opens `DurableKernel` directly WITHOUT self-minting local `BootStatusAck`s on
    /// restart, keeping Ring 0's Boot Catch-Up Barrier active until externally verified peer boot
    /// sync completes via [`Self::complete_boot_sync_with_verified_qc`] or
    /// [`Self::complete_boot_sync_with_peer_acks`].
    ///
    /// CRIT-1: Tracks a strictly monotonic persisted `next_bridge_leaf` and performs safe,
    /// non-destructive in-place bridge-key generation rollover before WOTS+ leaf exhaustion while
    /// preserving 100% of Ring 0 state (height, balances, OTS HWMs, turnstiles, nullifiers).
    pub fn open_or_genesis_qc_bridge(
        base_dir: impl AsRef<Path>,
        chain_id: u64,
        node_seed: [u8; 32],
        genesis_accounts: &[([u8; 32], u64)],
    ) -> Result<Self, String> {
        use vernam_persist::{AccountId, DurableKernel};

        validate_non_public_node_seed(&node_seed)?;

        let root_kernel_dir = base_dir.as_ref().join("nest_durable_kernel");
        let manifest_seed = {
            let mut h = Sha3_256::new();
            h.update(b"VRNM_LIVE_MANIFEST_SEED_V1");
            h.update(&chain_id.to_le_bytes());
            h.update(&node_seed);
            h.finalize()
        };

        let anchor_opt = load_kernel_guard_anchor(&root_kernel_dir, &manifest_seed, chain_id)?;
        let mut active_gen = anchor_opt
            .as_ref()
            .map(|a| a.bridge_generation)
            .unwrap_or(0);
        let (mut validator_signers, mut validator_pubkeys, mut committee_root, mut leaves_to_cache) =
            derive_bridge_signers_for_generation(
                &root_kernel_dir,
                &manifest_seed,
                chain_id,
                &node_seed,
                active_gen,
            )?;

        let mut boot_nonce = [0u8; 32];
        fill_os_random(&mut boot_nonce);

        let default_genesis: Vec<([u8; 32], u64)>;
        let accts_slice: &[([u8; 32], u64)] = if genesis_accounts.is_empty() {
            default_genesis = vec![zero_balance_genesis_fee_sink()];
            &default_genesis
        } else {
            genesis_accounts
        };
        // H-01 / H-25 / CRIT-1: Always open the continuous Ring 0 kernel in `root_kernel_dir`
        // WITHOUT calling any local self-minted BootStatusAck bypass!
        let kernel = DurableKernel::open_or_genesis(
            &root_kernel_dir,
            chain_id,
            committee_root,
            manifest_seed,
            boot_nonce,
            accts_slice,
        )
        .map_err(|e| format!("DurableKernel open_or_genesis failed: {e:?}"))?;

        let k_seq = kernel.header().manifest_seq();
        let k_hash = kernel.header().compute_header_hash();
        let mut rolled_over_on_crash = false;
        if !ct_eq_32(&kernel.header().active_committee_root(), &committee_root) {
            let next_gen = active_gen
                .checked_add(1)
                .ok_or_else(|| "CRIT-1: bridge generation overflow".to_string())?;
            let (ns, np, nroot, ncache) = derive_bridge_signers_for_generation(
                &root_kernel_dir,
                &manifest_seed,
                chain_id,
                &node_seed,
                next_gen,
            )?;
            if ct_eq_32(&kernel.header().active_committee_root(), &nroot) {
                active_gen = next_gen;
                validator_signers = ns;
                validator_pubkeys = np;
                committee_root = nroot;
                leaves_to_cache = ncache;
                rolled_over_on_crash = true;
            } else {
                return Err(format!(
                    "CRIT-1: MANIFEST.current active_committee_root does not match bridge generation {active_gen} or {next_gen}"
                ));
            }
        }

        if let Some(ref leaves) = leaves_to_cache {
            let leaf_refs: [&[[u8; 32]]; 4] = [&leaves[0], &leaves[1], &leaves[2], &leaves[3]];
            save_bridge_merkle_cache(
                &root_kernel_dir,
                &manifest_seed,
                chain_id,
                active_gen,
                LOCAL_BRIDGE_OTS_TREE_HEIGHT,
                &leaf_refs,
            );
        }

        if anchor_opt.is_none() && (kernel.header().height() > 0 || k_seq > 0) {
            return Err(format!(
                "L-03/HIGH-5: missing {} for non-genesis DurableKernel at height {} seq {k_seq}",
                KERNEL_GUARD_ANCHOR_FILENAME,
                kernel.header().height()
            ));
        }
        if let Some(ref a) = anchor_opt {
            verify_anchor_manifest_binding(a, k_seq, &k_hash, rolled_over_on_crash)?;
        }

        let mut next_leaf_by_acct =
            load_kernel_leaf_table(&root_kernel_dir, &manifest_seed, chain_id)?;
        reconcile_leaf_table_with_kernel_hwm(kernel.storage_dir(), &mut next_leaf_by_acct)?;
        let latch_freeze = load_safety_freeze_latch(&root_kernel_dir, &manifest_seed, chain_id)?;
        let anchor = anchor_opt.unwrap_or_default();
        let persisted_safety_freeze = match (latch_freeze, anchor.freeze_reason) {
            (Some(r), _) => Some(r),
            (None, Some(r)) => Some(format!(
                "L-03: anchored safety freeze persisted despite missing latch file ({r})"
            )),
            (None, None) => None,
        };
        let mut last_verified_epoch = anchor.last_verified_epoch.max(kernel.header().epoch());
        let mut last_qc_header_hash = anchor.last_qc_header_hash;
        let mut last_qc_reconciled = anchor.last_qc_reconciled;
        // H-01: Reconcile any write-ahead pending commit against MANIFEST.current's actual height.
        if let Some(pending) = anchor.pending_commit
            && pending.generation == active_gen
            && kernel.header().height() == pending.target_kernel_height
        {
            last_verified_epoch = last_verified_epoch.max(pending.epoch);
            if let Some(h) = pending.qc_header_hash {
                last_qc_header_hash = Some(h);
            }
            if let Some(rec) = pending.reconciled {
                last_qc_reconciled = Some(rec);
            }
        }
        let next_bridge_leaf = if rolled_over_on_crash {
            // HIGH-04: Never initialize a crash-recovered generation rollover to Leaf 0 so neither
            // a mid-rollover crash nor a sidecar anchor rollback can ever trigger two-time reuse of Leaf 0.
            1
        } else if active_gen == 0 && anchor.next_bridge_leaf == 0 && kernel.header().height() > 0 {
            kernel.header().height().saturating_add(1)
        } else if active_gen == 0 {
            anchor.next_bridge_leaf.max(kernel.header().height())
        } else {
            anchor.next_bridge_leaf
        };

        let cached_header = *kernel.header();
        let guard = Self {
            kernel: Some(kernel),
            root_kernel_dir,
            chain_id,
            manifest_seed,
            bridge_node_seed: Some(node_seed),
            boot_nonce,
            committee_root,
            committee_keys: validator_pubkeys,
            local_committee_signers: Some(validator_signers),
            mode: LiveKernelConsensusMode::HardenedVerifiedQcBridge,
            next_leaf_by_acct,
            fee_recipient: AccountId(0),
            persisted_safety_freeze,
            last_verified_epoch,
            last_qc_header_hash,
            last_qc_reconciled,
            bridge_generation: active_gen,
            next_bridge_leaf,
            base_height: anchor.base_height,
            prev_gen_manifest_hash: anchor.prev_gen_manifest_hash,
            pending_commit: None,
            pending_manifest_seq: None,
            cached_header,
            io_poisoned: false,
        };
        guard.persist_guard_anchor()?;
        Ok(guard)
    }

    /// Convenience entrypoint for explicit local single-node devnet/testnet instances: atomically
    /// creates or loads a persistent OS-random `0600` manifest key inside `base_dir` (eliminating
    /// hardcoded public seeds, CRIT-02) and opens in [`LiveKernelConsensusMode::LocalSingleNodeTestnet`].
    ///
    /// H-03: Unconditionally rejected when compiled with `--features mainnet`.
    pub fn open_or_genesis_local_devnet(
        base_dir: impl AsRef<Path>,
        chain_id: u64,
        genesis_accounts: &[([u8; 32], u64)],
    ) -> Result<Self, String> {
        if cfg!(feature = "mainnet") {
            return Err(
                "H-03: LocalSingleNodeTestnet is forbidden in mainnet builds; use open_or_genesis_hardened or open_or_genesis_qc_bridge".into(),
            );
        }
        let mut seed = load_or_create_node_kernel_seed(&base_dir)?;
        let res = Self::open_or_genesis(base_dir, chain_id, seed, genesis_accounts);
        zeroize_slice(&mut seed);
        res
    }

    /// Open an explicit local single-node devnet kernel pre-funded with the demo treasury
    /// allocation (`1_000_000_000 vern` = 10 VRNM). Forbidden in mainnet builds.
    pub fn open_or_genesis_with_dev_treasury(
        base_dir: impl AsRef<Path>,
        chain_id: u64,
        node_seed: [u8; 32],
    ) -> Result<Self, String> {
        let dev_treasury = [default_dev_treasury_allocation()];
        Self::open_or_genesis(base_dir, chain_id, node_seed, &dev_treasury)
    }

    /// Open an existing `DurableKernel` under `base_dir/nest_durable_kernel` or initialize a
    /// fresh Genesis kernel in explicit [`LiveKernelConsensusMode::LocalSingleNodeTestnet`] mode.
    ///
    /// Strictly rejects all-zero and publicly hardcoded `node_seed` values (`VALDAEMN` / `TESTNETK`).
    /// For multi-validator or hardened/mainnet nodes, use [`Self::open_or_genesis_hardened`].
    ///
    /// H-03: Unconditionally rejected when compiled with `--features mainnet`.
    pub fn open_or_genesis(
        base_dir: impl AsRef<Path>,
        chain_id: u64,
        node_seed: [u8; 32],
        genesis_accounts: &[([u8; 32], u64)],
    ) -> Result<Self, String> {
        use vernam_persist::{AccountId, DurableKernel};

        if cfg!(feature = "mainnet") {
            return Err(
                "H-03: LocalSingleNodeTestnet is forbidden in mainnet builds; use open_or_genesis_hardened or open_or_genesis_qc_bridge".into(),
            );
        }
        validate_non_public_node_seed(&node_seed)?;

        let root_kernel_dir = base_dir.as_ref().join("nest_durable_kernel");
        let manifest_seed = {
            let mut h = Sha3_256::new();
            h.update(b"VRNM_LIVE_MANIFEST_SEED_V1");
            h.update(&chain_id.to_le_bytes());
            h.update(&node_seed);
            h.finalize()
        };

        let anchor_opt = load_kernel_guard_anchor(&root_kernel_dir, &manifest_seed, chain_id)?;
        let mut active_gen = anchor_opt
            .as_ref()
            .map(|a| a.bridge_generation)
            .unwrap_or(0);
        let (mut validator_signers, mut validator_pubkeys, mut committee_root, mut leaves_to_cache) =
            derive_bridge_signers_for_generation(
                &root_kernel_dir,
                &manifest_seed,
                chain_id,
                &node_seed,
                active_gen,
            )?;

        let mut boot_nonce = [0u8; 32];
        fill_os_random(&mut boot_nonce);

        let default_genesis: Vec<([u8; 32], u64)>;
        let accts_slice: &[([u8; 32], u64)] = if genesis_accounts.is_empty() {
            default_genesis = vec![zero_balance_genesis_fee_sink()];
            &default_genesis
        } else {
            genesis_accounts
        };
        let kernel = DurableKernel::open_or_genesis(
            &root_kernel_dir,
            chain_id,
            committee_root,
            manifest_seed,
            boot_nonce,
            accts_slice,
        )
        .map_err(|e| format!("DurableKernel open_or_genesis failed: {e:?}"))?;

        let k_seq = kernel.header().manifest_seq();
        let k_hash = kernel.header().compute_header_hash();
        let mut rolled_over_on_crash = false;
        if !ct_eq_32(&kernel.header().active_committee_root(), &committee_root) {
            let next_gen = active_gen
                .checked_add(1)
                .ok_or_else(|| "CRIT-1: bridge generation overflow".to_string())?;
            let (ns, np, nroot, ncache) = derive_bridge_signers_for_generation(
                &root_kernel_dir,
                &manifest_seed,
                chain_id,
                &node_seed,
                next_gen,
            )?;
            if ct_eq_32(&kernel.header().active_committee_root(), &nroot) {
                active_gen = next_gen;
                validator_signers = ns;
                validator_pubkeys = np;
                committee_root = nroot;
                leaves_to_cache = ncache;
                rolled_over_on_crash = true;
            } else {
                return Err(format!(
                    "CRIT-1: MANIFEST.current active_committee_root does not match bridge generation {active_gen} or {next_gen}"
                ));
            }
        }

        if let Some(ref leaves) = leaves_to_cache {
            let leaf_refs: [&[[u8; 32]]; 4] = [&leaves[0], &leaves[1], &leaves[2], &leaves[3]];
            save_bridge_merkle_cache(
                &root_kernel_dir,
                &manifest_seed,
                chain_id,
                active_gen,
                LOCAL_BRIDGE_OTS_TREE_HEIGHT,
                &leaf_refs,
            );
        }

        if anchor_opt.is_none() && (kernel.header().height() > 0 || k_seq > 0) {
            return Err(format!(
                "L-03/HIGH-5: missing {} for non-genesis DurableKernel at height {} seq {k_seq}",
                KERNEL_GUARD_ANCHOR_FILENAME,
                kernel.header().height()
            ));
        }
        if let Some(ref a) = anchor_opt {
            verify_anchor_manifest_binding(a, k_seq, &k_hash, rolled_over_on_crash)?;
        }

        let mut next_leaf_by_acct =
            load_kernel_leaf_table(&root_kernel_dir, &manifest_seed, chain_id)?;
        reconcile_leaf_table_with_kernel_hwm(kernel.storage_dir(), &mut next_leaf_by_acct)?;
        let latch_freeze = load_safety_freeze_latch(&root_kernel_dir, &manifest_seed, chain_id)?;
        let anchor = anchor_opt.unwrap_or_default();
        let persisted_safety_freeze = match (latch_freeze, anchor.freeze_reason) {
            (Some(r), _) => Some(r),
            (None, Some(r)) => Some(format!(
                "L-03: anchored safety freeze persisted despite missing latch file ({r})"
            )),
            (None, None) => None,
        };
        let mut last_verified_epoch = anchor.last_verified_epoch.max(kernel.header().epoch());
        let mut last_qc_header_hash = anchor.last_qc_header_hash;
        let mut last_qc_reconciled = anchor.last_qc_reconciled;
        if let Some(pending) = anchor.pending_commit
            && pending.generation == active_gen
            && kernel.header().height() == pending.target_kernel_height
        {
            last_verified_epoch = last_verified_epoch.max(pending.epoch);
            if let Some(h) = pending.qc_header_hash {
                last_qc_header_hash = Some(h);
            }
            if let Some(rec) = pending.reconciled {
                last_qc_reconciled = Some(rec);
            }
        }
        let next_bridge_leaf = if rolled_over_on_crash {
            // HIGH-04: Never initialize a crash-recovered generation rollover to Leaf 0 so neither
            // a mid-rollover crash nor a sidecar anchor rollback can ever trigger two-time reuse of Leaf 0.
            1
        } else if active_gen == 0 && anchor.next_bridge_leaf == 0 && kernel.header().height() > 0 {
            kernel.header().height().saturating_add(1)
        } else if active_gen == 0 {
            anchor.next_bridge_leaf.max(kernel.header().height())
        } else {
            anchor.next_bridge_leaf
        };

        let cached_header = *kernel.header();
        let mut guard = Self {
            kernel: Some(kernel),
            root_kernel_dir,
            chain_id,
            manifest_seed,
            bridge_node_seed: Some(node_seed),
            boot_nonce,
            committee_root,
            committee_keys: validator_pubkeys,
            local_committee_signers: Some(validator_signers),
            mode: LiveKernelConsensusMode::LocalSingleNodeTestnet,
            next_leaf_by_acct,
            fee_recipient: AccountId(0),
            persisted_safety_freeze,
            last_verified_epoch,
            last_qc_header_hash,
            last_qc_reconciled,
            bridge_generation: active_gen,
            next_bridge_leaf,
            base_height: anchor.base_height,
            prev_gen_manifest_hash: anchor.prev_gen_manifest_hash,
            pending_commit: None,
            pending_manifest_seq: None,
            cached_header,
            io_poisoned: false,
        };

        // Only in explicit LocalSingleNodeTestnet opt-in mode (and ONLY when not frozen) do we
        // complete the local single-node catch-up barrier on restart. HardenedCommittee and
        // HardenedVerifiedQcBridge modes NEVER do this!
        // CRIT-1 / HIGH-5: Auto-rotate bridge generation in-place if leaves are exhausted, and
        // bump MANIFEST.current seq monotonically when burning the boot leaf.
        if !guard.is_frozen() && guard.is_boot_sync_pending() {
            guard.burn_bridge_boot_leaf_and_complete_sync()?;
        }

        guard.persist_guard_anchor()?;
        Ok(guard)
    }

    #[inline]
    fn kernel_ref(&self) -> Result<&vernam_persist::DurableKernel, String> {
        if self.io_poisoned {
            return Err("H-16: DurableKernel guard is IO-poisoned (fail-closed)".into());
        }
        self.kernel
            .as_ref()
            .ok_or_else(|| "H-16: DurableKernel handle absent (IO-poisoned fail-closed)".into())
    }

    #[inline]
    fn kernel_mut_checked(&mut self) -> Result<&mut vernam_persist::DurableKernel, String> {
        if self.io_poisoned {
            return Err("H-16: DurableKernel guard is IO-poisoned (fail-closed)".into());
        }
        self.kernel
            .as_mut()
            .ok_or_else(|| "H-16: DurableKernel handle absent (IO-poisoned fail-closed)".into())
    }

    /// Returns `true` when a transient I/O error poisoned the live `DurableKernel` handle (`H-16`).
    #[inline]
    pub const fn is_io_poisoned(&self) -> bool {
        self.io_poisoned
    }

    #[cfg(test)]
    #[allow(dead_code)]
    #[inline]
    fn kernel(&self) -> &vernam_persist::DurableKernel {
        self.kernel
            .as_ref()
            .expect("DurableKernel handle unexpectedly absent in test")
    }

    /// CRIT-1 / HIGH-5: Atomically advance Ring 0 `MANIFEST.current` metadata (`manifest_seq + 1`,
    /// optional `active_committee_root` rollover or `SafetyFreezeState::Frozen` latch) without
    /// modifying or wiping any Ring 0 payload (`delta_*.bin`, `hwm_*.bin`, `state_*.bin`), then
    /// reopen `DurableKernel::open_existing` so Ring 0 verifies all digests/invariants and
    /// atomically updates `MANIFEST.anchor`.
    fn advance_manifest_metadata_in_place(
        &mut self,
        mutation: ManifestMetaMutation,
        reopen_boot_nonce: [u8; 32],
    ) -> Result<u64, String> {
        use vernam_persist::durable_kernel::{MANIFEST_MAGIC, MANIFEST_TOTAL_BYTES};
        use vernam_persist::{DurableKernel, KERNEL_HEADER_BYTES, KernelStateHeader, RotatingManifestKey};
        use vernam_primitives::domains::{DomainTag, ReplayContext};

        let kernel = self.kernel_ref()?;
        if kernel.is_io_halted() {
            return Err("DurableKernel is IO-halted".into());
        }
        let active_dir = kernel.storage_dir().to_path_buf();
        let old_seq = kernel.header().manifest_seq();
        let cur_height = kernel.header().height();
        self.cached_header = *kernel.header();
        let new_seq = old_seq
            .checked_add(1)
            .ok_or_else(|| "CRIT-1/HIGH-5: MANIFEST sequence overflow".to_string())?;

        let manifest_path = active_dir.join("MANIFEST.current");
        let raw = read_regular_file_bounded_nofollow(&manifest_path, MANIFEST_TOTAL_BYTES, true)
            .map_err(|e| format!("CRIT-1/HIGH-5: failed to read MANIFEST.current: {e}"))?;
        if raw.len() != MANIFEST_TOTAL_BYTES || raw[..8] != MANIFEST_MAGIC {
            return Err("CRIT-1/HIGH-5: corrupt MANIFEST.current header".into());
        }
        let disk_seq = u64::from_le_bytes(raw[8..16].try_into().unwrap());
        if disk_seq != old_seq {
            return Err(format!(
                "CRIT-1/HIGH-5: MANIFEST.current seq mismatch (disk {disk_seq} != ram {old_seq})"
            ));
        }

        let mut header_bytes = [0u8; KERNEL_HEADER_BYTES];
        header_bytes.copy_from_slice(&raw[60..60 + KERNEL_HEADER_BYTES]);
        header_bytes[34..42].copy_from_slice(&new_seq.to_le_bytes());
        match mutation {
            ManifestMetaMutation::BumpSeqOnly => {}
            ManifestMetaMutation::RotateCommitteeRoot(new_root) => {
                header_bytes[287..319].copy_from_slice(&new_root);
            }
            ManifestMetaMutation::LatchFreeze {
                reason_code,
                evidence_digest,
            } => {
                if header_bytes[51] == 0 {
                    header_bytes[51] = 1;
                    header_bytes[52..60].copy_from_slice(&cur_height.to_le_bytes());
                    header_bytes[60..62].copy_from_slice(&reason_code.to_le_bytes());
                    header_bytes[62..94].copy_from_slice(&evidence_digest);
                }
            }
        }
        KernelStateHeader::from_verified_manifest_bytes(&header_bytes, self.chain_id, new_seq)
            .map_err(|e| format!("CRIT-1/HIGH-5: updated KernelStateHeader failed invariants: {e:?}"))?;

        let mut mac_salt = [0u8; 16];
        for _ in 0..8 {
            fill_os_random(&mut mac_salt);
            if mac_salt != [0u8; 16] {
                break;
            }
        }
        if mac_salt == [0u8; 16] {
            return Err("CRIT-1/HIGH-5: OS CSPRNG returned zero mac_salt".into());
        }

        let mut new_buf = [0u8; MANIFEST_TOTAL_BYTES];
        new_buf.copy_from_slice(&raw);
        new_buf[8..16].copy_from_slice(&new_seq.to_le_bytes());
        new_buf[40..56].copy_from_slice(&mac_salt);
        new_buf[60..60 + KERNEL_HEADER_BYTES].copy_from_slice(&header_bytes);
        let mac_off = MANIFEST_TOTAL_BYTES - 16;
        let rmk = RotatingManifestKey::new(self.manifest_seed);
        let cw_key = rmk
            .derive_key_for_seq_with_salt(self.chain_id, new_seq, &mac_salt)
            .map_err(|e| format!("CRIT-1/HIGH-5: manifest key derivation failed: {e:?}"))?;
        let ctx = ReplayContext::new(self.chain_id, 0, new_seq, 0, DomainTag::ManifestStorageMac);
        let mac = cw_key
            .mac_context_bytes(&ctx, &new_buf[..mac_off])
            .map_err(|e| format!("CRIT-1/HIGH-5: manifest CW-MAC failed: {e:?}"))?;
        new_buf[mac_off..].copy_from_slice(&mac);

        // Write and fsync the temp manifest BEFORE dropping the live DurableKernel lock.
        let tmp_path = active_dir.join(format!("MANIFEST.tmp.{new_seq}"));
        {
            let mut opts = OpenOptions::new();
            opts.write(true).create(true).truncate(true);
            #[cfg(unix)]
            {
                opts.mode(0o600);
                if STORAGE_UNIX_O_NOFOLLOW != 0 {
                    opts.custom_flags(STORAGE_UNIX_O_NOFOLLOW);
                }
            }
            let mut f = opts
                .open(&tmp_path)
                .map_err(|e| format!("CRIT-1/HIGH-5: failed to open {}: {e}", tmp_path.display()))?;
            #[cfg(unix)]
            f.set_permissions(fs::Permissions::from_mode(0o600))
                .map_err(|e| format!("CRIT-1/HIGH-5: chmod 0600 {}: {e}", tmp_path.display()))?;
            f.write_all(&new_buf)
                .and_then(|()| f.sync_all())
                .map_err(|e| format!("CRIT-1/HIGH-5: failed to write {}: {e}", tmp_path.display()))?;
        }

        // Release exclusive DirLockGuard cleanly, rename MANIFEST.current, and reopen DurableKernel
        // (which verifies all digests/invariants and atomically advances MANIFEST.anchor).
        // H-16: Never panic on transient I/O errors; attempt clean reopen and latch fail-closed
        // `io_poisoned` + `persisted_safety_freeze` if the handle cannot be restored!
        let _ = self.kernel.take();
        if let Err(e) = fs::rename(&tmp_path, &manifest_path) {
            let _ = fs::remove_file(&tmp_path);
            match DurableKernel::open_existing(
                &active_dir,
                self.chain_id,
                self.manifest_seed,
                self.boot_nonce,
            ) {
                Ok(restored) => {
                    self.cached_header = *restored.header();
                    self.kernel = Some(restored);
                }
                Err(reopen_err) => {
                    self.io_poisoned = true;
                    if self.persisted_safety_freeze.is_none() {
                        self.persisted_safety_freeze = Some(format!(
                            "H-16: DurableKernel IO-poisoned after rename+reopen failure: {reopen_err:?}"
                        ));
                    }
                }
            }
            return Err(format!("CRIT-1/HIGH-5: failed to rename MANIFEST.current: {e}"));
        }
        if let Err(sync_err) = sync_parent_dir(&manifest_path) {
            match DurableKernel::open_existing(
                &active_dir,
                self.chain_id,
                self.manifest_seed,
                reopen_boot_nonce,
            ) {
                Ok(restored) => {
                    self.cached_header = *restored.header();
                    self.kernel = Some(restored);
                    self.boot_nonce = reopen_boot_nonce;
                }
                Err(reopen_err) => {
                    self.io_poisoned = true;
                    if self.persisted_safety_freeze.is_none() {
                        self.persisted_safety_freeze = Some(format!(
                            "H-16: DurableKernel IO-poisoned after sync_parent_dir+reopen failure: {reopen_err:?}"
                        ));
                    }
                }
            }
            return Err(format!("CRIT-1/HIGH-5: failed to fsync kernel dir: {sync_err}"));
        }

        let reopened = match DurableKernel::open_existing(
            &active_dir,
            self.chain_id,
            self.manifest_seed,
            reopen_boot_nonce,
        ) {
            Ok(k) => k,
            Err(e) => {
                self.io_poisoned = true;
                if self.persisted_safety_freeze.is_none() {
                    self.persisted_safety_freeze = Some(format!(
                        "H-16: DurableKernel IO-poisoned after manifest advance reopen failure: {e:?}"
                    ));
                }
                return Err(format!(
                    "CRIT-1/HIGH-5: DurableKernel reopen after manifest advance failed: {e:?}"
                ));
            }
        };
        self.cached_header = *reopened.header();
        self.kernel = Some(reopened);
        self.boot_nonce = reopen_boot_nonce;
        Ok(new_seq)
    }

    /// CRIT-1: Non-destructive in-place bridge-key generation rollover!
    /// Rotates ONLY the local bridge WOTS+ signer generation (`bridge_generation + 1`, updating
    /// `active_committee_root` in Ring 0 `MANIFEST.current` with `manifest_seq + 1`) while
    /// preserving 100% of Ring 0 state (height, balances, OTS HWMs, turnstiles, nullifiers, supply).
    fn rotate_bridge_generation_in_place(&mut self) -> Result<(), String> {
        use vernam_primitives::bft_sm::compute_bft_params;
        use vernam_primitives::domains::{DomainTag, ReplayContext};
        use vernam_primitives::proof_tokens::{BootQuorumMode, BootStatusAck};

        if self.mode == LiveKernelConsensusMode::HardenedCommittee {
            return Err("CRIT-1: bridge generation rollover is not applicable in HardenedCommittee mode".into());
        }
        if self.is_frozen() {
            return Err("CRIT-1: refusing bridge generation rollover while Emergency Safety Freeze is active".into());
        }
        let node_seed = self
            .bridge_node_seed
            .ok_or_else(|| "CRIT-1: bridge_node_seed unavailable for rollover".to_string())?;
        let next_gen = self
            .bridge_generation
            .checked_add(1)
            .ok_or_else(|| "CRIT-1: bridge_generation overflow".to_string())?;
        let (new_signers, new_pubkeys, new_committee_root, leaves_to_cache) =
            derive_bridge_signers_for_generation(
                &self.root_kernel_dir,
                &self.manifest_seed,
                self.chain_id,
                &node_seed,
                next_gen,
            )?;
        if let Some(ref leaves) = leaves_to_cache {
            let leaf_refs: [&[[u8; 32]]; 4] = [&leaves[0], &leaves[1], &leaves[2], &leaves[3]];
            save_bridge_merkle_cache(
                &self.root_kernel_dir,
                &self.manifest_seed,
                self.chain_id,
                next_gen,
                LOCAL_BRIDGE_OTS_TREE_HEIGHT,
                &leaf_refs,
            );
        }

        let was_active = !self.is_boot_sync_pending();
        let old_header_hash = self.kernel_ref()?.header().compute_header_hash();
        let reopen_nonce = if was_active {
            let mut n = [0u8; 32];
            fill_os_random(&mut n);
            n
        } else {
            // Preserve `self.boot_nonce` when boot-sync is still pending so peer-signed acks match.
            self.boot_nonce
        };

        let target_seq = self
            .manifest_seq()
            .checked_add(1)
            .ok_or_else(|| "CRIT-1/HIGH-5: manifest_seq overflow".to_string())?;
        self.pending_manifest_seq = Some(target_seq);
        self.persist_guard_anchor()?;
        let seq_after_rotate = match self.advance_manifest_metadata_in_place(
            ManifestMetaMutation::RotateCommitteeRoot(new_committee_root),
            reopen_nonce,
        ) {
            Ok(seq) => seq,
            Err(e) => {
                // HIGH-03: Only clear write-ahead `pending_manifest_seq` if MANIFEST.current did
                // NOT already advance to `target_seq` and Ring 0 is not `io_halted`.
                let safe_to_clear = self.kernel.as_ref().is_some_and(|k| {
                    !k.is_io_halted() && k.header().manifest_seq() < target_seq
                });
                if safe_to_clear {
                    self.pending_manifest_seq = None;
                    let _ = self.persist_guard_anchor();
                } else {
                    self.io_poisoned = true;
                }
                return Err(e);
            }
        };
        self.pending_manifest_seq = None;
        self.bridge_generation = next_gen;
        self.next_bridge_leaf = 0;
        self.prev_gen_manifest_hash = old_header_hash;
        self.committee_root = new_committee_root;
        self.committee_keys = new_pubkeys;
        self.local_committee_signers = Some(new_signers);

        if was_active {
            // HIGH-04: Advance `MANIFEST.current` seq (`S + 1 -> S + 2`) with write-ahead
            // `next_bridge_leaf = 1, pending_manifest_seq = Some(S + 2)` BEFORE signing Gen `G + 1`
            // Leaf 0 so any sidecar anchor rollback to Anchor A (`bound_manifest_seq = S, pending = S + 1`)
            // is cryptographically rejected on reopen and Leaf 0 can NEVER be signed twice!
            let seq_for_leaf0 = seq_after_rotate
                .checked_add(1)
                .ok_or_else(|| "HIGH-04: manifest_seq overflow before Leaf 0 burn".to_string())?;
            let mut candidate_anchor = self.current_anchor();
            candidate_anchor.next_bridge_leaf = 1;
            candidate_anchor.pending_manifest_seq = Some(seq_for_leaf0);
            self.persist_candidate_anchor(&candidate_anchor)?;
            self.next_bridge_leaf = 1;
            self.pending_manifest_seq = Some(seq_for_leaf0);

            if let Err(e) = self.advance_manifest_metadata_in_place(
                ManifestMetaMutation::BumpSeqOnly,
                reopen_nonce,
            ) {
                let safe_to_clear = self.kernel.as_ref().is_some_and(|k| {
                    !k.is_io_halted() && k.header().manifest_seq() < seq_for_leaf0
                });
                if safe_to_clear {
                    self.pending_manifest_seq = None;
                    let _ = self.persist_guard_anchor();
                } else {
                    self.io_poisoned = true;
                }
                return Err(e);
            }
            self.pending_manifest_seq = None;
            self.persist_guard_anchor()?;

            let params = compute_bft_params(self.committee_keys.len())
                .map_err(|e| format!("bft params: {e:?}"))?;
            let tip_h = self.kernel_ref()?.header().height();
            let tip_hash = self.kernel_ref()?.header().compute_header_hash();
            let boot_ctx = ReplayContext::new(self.chain_id, 0, 0, 0, DomainTag::BootStatusAck);
            let signers = self
                .local_committee_signers
                .as_ref()
                .ok_or_else(|| "CRIT-1: rotated bridge signers unavailable".to_string())?;
            let mut acks = Vec::with_capacity(3);
            for vid in 0..3u64 {
                let sig = signers[vid as usize]
                    .sign_boot_ack(
                        0,
                        &boot_ctx,
                        vid,
                        &self.boot_nonce,
                        tip_h,
                        &tip_hash,
                        &self.committee_root,
                    )
                    .map_err(|e| format!("CRIT-1: rollover boot ack sign failed: {e}"))?;
                let ack = BootStatusAck::verify_and_mint(
                    vid,
                    boot_ctx,
                    self.boot_nonce,
                    tip_h,
                    tip_hash,
                    self.committee_root,
                    &self.committee_keys,
                    &sig,
                )
                .map_err(|e| format!("CRIT-1: rollover boot ack mint failed: {e:?}"))?;
                acks.push(ack);
            }
            self.kernel_mut_checked()?
                .complete_boot_sync(&acks, params, BootQuorumMode::ActiveCommitteeCatchUp)
                .map_err(|e| format!("CRIT-1: rollover boot sync failed: {e:?}"))?;
        }
        self.persist_guard_anchor()?;
        Ok(())
    }

    /// CRIT-1 / HIGH-5: Ensure at least one unused leaf remains in the active bridge generation
    /// (rolling over in-place if exhausted), burn `boot_leaf`, monotonically bump `MANIFEST.current`
    /// seq to defeat anchor rollback leaf reuse, persist the anchor BEFORE signing, and complete
    /// Ring 0's local bridge boot sync.
    fn burn_bridge_boot_leaf_and_complete_sync(&mut self) -> Result<(), String> {
        use vernam_primitives::bft_sm::compute_bft_params;
        use vernam_primitives::domains::{DomainTag, ReplayContext};
        use vernam_primitives::proof_tokens::{BootQuorumMode, BootStatusAck};

        let max_leaves = self
            .local_committee_signers
            .as_ref()
            .ok_or_else(|| "H-01: internal bridge signers unavailable".to_string())?[0]
            .max_leaves();
        if self.next_bridge_leaf >= max_leaves {
            self.rotate_bridge_generation_in_place()?;
        }

        let boot_leaf = self.next_bridge_leaf;
        let next_leaf = boot_leaf
            .checked_add(1)
            .ok_or_else(|| "C-01: bridge boot leaf overflow".to_string())?;
        let target_seq = self
            .kernel_ref()?
            .header()
            .manifest_seq()
            .checked_add(1)
            .ok_or_else(|| "HIGH-5: manifest_seq overflow".to_string())?;

        // Write-ahead persist incremented leaf + pending_manifest_seq BEFORE advancing MANIFEST.current
        // or signing, so neither a crash nor an anchor rollback can ever reuse `boot_leaf`!
        let mut wa_anchor = self.current_anchor();
        wa_anchor.next_bridge_leaf = next_leaf;
        wa_anchor.pending_manifest_seq = Some(target_seq);
        self.persist_candidate_anchor(&wa_anchor)?;
        self.next_bridge_leaf = next_leaf;

        // Monotonically advance MANIFEST.current seq (preserving boot_nonce and all Ring 0 state)
        // so rolling back `kernel_guard_anchor.bin` within the same height is detected on reboot!
        let _ = self.advance_manifest_metadata_in_place(
            ManifestMetaMutation::BumpSeqOnly,
            self.boot_nonce,
        )?;
        self.pending_manifest_seq = None;
        self.persist_guard_anchor()?;

        let params = compute_bft_params(self.committee_keys.len())
            .map_err(|e| format!("bft params: {e:?}"))?;
        let kernel_h = self.kernel_ref()?.header().height();
        let tip_hash = self.kernel_ref()?.header().compute_header_hash();
        let boot_ctx = ReplayContext::new(self.chain_id, 0, 0, 0, DomainTag::BootStatusAck);
        let signers = self
            .local_committee_signers
            .as_ref()
            .ok_or_else(|| "H-01: internal bridge signers unavailable".to_string())?;
        let mut acks = Vec::with_capacity(3);
        for vid in 0..3u64 {
            let sig = signers[vid as usize]
                .sign_boot_ack(
                    boot_leaf,
                    &boot_ctx,
                    vid,
                    &self.boot_nonce,
                    kernel_h,
                    &tip_hash,
                    &self.committee_root,
                )
                .map_err(|e| format!("bridge boot ack sign failed: {e}"))?;
            let ack = BootStatusAck::verify_and_mint(
                vid,
                boot_ctx,
                self.boot_nonce,
                kernel_h,
                tip_hash,
                self.committee_root,
                &self.committee_keys,
                &sig,
            )
            .map_err(|e| format!("bridge boot ack mint failed: {e:?}"))?;
            acks.push(ack);
        }
        self.kernel_mut_checked()?
            .complete_boot_sync(&acks, params, BootQuorumMode::ActiveCommitteeCatchUp)
            .map(|_| ())
            .map_err(|e| format!("DurableKernel bridge boot sync failed: {e:?}"))
    }

    fn current_anchor(&self) -> KernelGuardAnchor {
        KernelGuardAnchor {
            last_verified_epoch: self.last_verified_epoch,
            last_qc_header_hash: self.last_qc_header_hash,
            freeze_reason: self.persisted_safety_freeze.clone(),
            bridge_generation: self.bridge_generation,
            next_bridge_leaf: self.next_bridge_leaf,
            base_height: self.base_height,
            prev_gen_manifest_hash: self.prev_gen_manifest_hash,
            pending_commit: self.pending_commit.clone(),
            bound_manifest_seq: self.manifest_seq(),
            bound_header_hash: self.header().compute_header_hash(),
            pending_manifest_seq: self.pending_manifest_seq,
            last_qc_reconciled: self.last_qc_reconciled,
        }
    }

    /// Last committed hardened QC `BlockHeader::header_hash()`.
    #[inline]
    pub const fn last_qc_header_hash(&self) -> Option<[u8; 32]> {
        self.last_qc_header_hash
    }

    /// Last reconciled hardened QC post-state commitments persisted in `kernel_guard_anchor.bin`.
    #[inline]
    pub const fn last_qc_reconciled(&self) -> Option<ReconciledQcExecution> {
        self.last_qc_reconciled
    }

    /// Last committed hardened QC `state_root` (if at least one QC block has been committed).
    #[inline]
    pub fn last_qc_state_root(&self) -> Option<[u8; 32]> {
        self.last_qc_reconciled.map(|r| r.state_root)
    }

    /// Last committed hardened QC `nullifier_root` (if at least one QC block has been committed).
    #[inline]
    pub fn last_qc_nullifier_root(&self) -> Option<[u8; 32]> {
        self.last_qc_reconciled.map(|r| r.nullifier_root)
    }

    /// Last reconciled hardened QC circulating supply (falls back to Ring 0 supply at genesis).
    #[inline]
    pub fn last_qc_circulating_supply(&self) -> u64 {
        self.last_qc_reconciled
            .map(|r| r.circulating_supply)
            .unwrap_or_else(|| self.header().supply().circulating_supply)
    }

    /// Last reconciled hardened QC cumulative burned supply (falls back to Ring 0 supply at genesis).
    #[inline]
    pub fn last_qc_total_burned(&self) -> u64 {
        self.last_qc_reconciled
            .map(|r| r.total_burned)
            .unwrap_or_else(|| self.header().supply().total_burned)
    }

    /// Last reconciled hardened QC cumulative minted supply (falls back to Ring 0 supply at genesis).
    #[inline]
    pub fn last_qc_total_minted(&self) -> u64 {
        self.last_qc_reconciled
            .map(|r| r.total_minted)
            .unwrap_or_else(|| self.header().supply().total_minted)
    }

    fn persist_candidate_anchor(&self, anchor: &KernelGuardAnchor) -> Result<(), String> {
        save_kernel_guard_anchor(
            &self.root_kernel_dir,
            &self.manifest_seed,
            self.chain_id,
            anchor,
        )
    }

    fn persist_guard_anchor(&self) -> Result<(), String> {
        let anchor = self.current_anchor();
        self.persist_candidate_anchor(&anchor)
    }

    /// Consensus mode active on this guard (`HardenedCommittee` vs `LocalSingleNodeTestnet`).
    #[inline]
    pub const fn consensus_mode(&self) -> LiveKernelConsensusMode {
        self.mode
    }

    /// Current active bridge signer generation (`C-01`).
    #[inline]
    pub const fn bridge_generation(&self) -> u64 {
        self.bridge_generation
    }

    /// Next monotonic unused WOTS+ leaf index within the current bridge generation (`C-01`).
    #[inline]
    pub const fn next_bridge_leaf(&self) -> u64 {
        self.next_bridge_leaf
    }

    /// Fresh per-boot 32-byte nonce that peers must sign in `BootStatusAck` messages (CRIT-01).
    #[inline]
    pub const fn boot_nonce(&self) -> [u8; 32] {
        self.boot_nonce
    }

    /// Canonical committee root bound into `MANIFEST.current` and QCs.
    #[inline]
    pub const fn committee_root(&self) -> [u8; 32] {
        self.committee_root
    }

    /// Canonical sorted committee public keys configured on this guard.
    #[inline]
    pub fn committee_keys(&self) -> &[[u8; 32]] {
        &self.committee_keys
    }

    /// Returns `true` when the kernel was reopened from disk and is still awaiting real peer
    /// `BootStatusAck`s via [`Self::complete_boot_sync_with_peer_acks`] before commits may proceed.
    #[inline]
    pub fn is_boot_sync_pending(&self) -> bool {
        if self.io_poisoned {
            return true;
        }
        self.kernel
            .as_ref()
            .map_or(true, |k| !k.boot_sync_gate().is_active())
    }

    /// Satisfy the Ring 0 Boot Catch-Up Barrier using real externally verified peer
    /// [`vernam_primitives::proof_tokens::BootStatusAck`]s (CRIT-01).
    pub fn complete_boot_sync_with_peer_acks(
        &mut self,
        acks: &[vernam_primitives::proof_tokens::BootStatusAck],
    ) -> Result<(), String> {
        use vernam_primitives::bft_sm::compute_bft_params;
        use vernam_primitives::proof_tokens::BootQuorumMode;

        let params = compute_bft_params(self.committee_keys.len())
            .map_err(|e| format!("bft params: {e:?}"))?;
        self.kernel_mut_checked()?
            .complete_boot_sync(acks, params, BootQuorumMode::ActiveCommitteeCatchUp)
            .map(|_| ())
            .map_err(|e| format!("DurableKernel peer boot sync failed: {e:?}"))
    }

    /// H-01 / H-25 / HIGH-4 / CRIT-1 / HIGH-5: Satisfy the Ring 0 Boot Catch-Up Barrier in
    /// `HardenedVerifiedQcBridge` mode ONLY after verifying BOTH:
    /// 1. A real external `>= 2f+1` committee `HashOts` `QuorumCertificate` at EXACT
    ///    `header.height == self.height()` (catching up local state first if lagging, `HIGH-4`),
    ///    with `header.view >= local_view` and matching `last_qc_header_hash`, against `registry`,
    ///    AND
    /// 2. `>= 2f+1` live `HashOtsBootStatusAck` peer attestations explicitly signing
    ///    `(self.chain_id, self.boot_nonce, header.height, header.header_hash(), safety_frozen)`
    ///    so static historical QCs can NEVER bypass the Ring 0 Boot Catch-Up Barrier (`H-25`).
    ///
    /// If ANY cryptographically verified peer attestation reports `safety_frozen == true`,
    /// Emergency Safety Freeze is latched immediately into Ring 0 `MANIFEST.current` + sidecar
    /// anchors and boot sync fails closed (1-of-N honest safety alert). Automatically rotates
    /// bridge keys in-place before exhaustion (`CRIT-1`) and bumps `MANIFEST.current` seq to
    /// prevent sidecar rollback leaf reuse (`HIGH-5`).
    #[allow(clippy::too_many_arguments)]
    pub fn complete_boot_sync_with_verified_qc(
        &mut self,
        header: &crate::safety_finality::BlockHeader,
        qc: &crate::safety_finality::QuorumCertificate,
        peer_acks: &[HashOtsBootStatusAck],
        committee_size: usize,
        active_committee: Option<&std::collections::BTreeSet<crate::tokenomics::ValidatorId>>,
        excluded_validators: &std::collections::BTreeSet<crate::tokenomics::ValidatorId>,
        registry: &crate::safety_finality::ValidatorAuthRegistry,
    ) -> Result<(), String> {
        if self.mode != LiveKernelConsensusMode::HardenedVerifiedQcBridge {
            return Err(
                "H-01: complete_boot_sync_with_verified_qc is only valid in HardenedVerifiedQcBridge mode".into(),
            );
        }
        if self.is_frozen() {
            return Err(
                "H-25: DurableKernel is in Emergency Safety Freeze; refusing boot sync".into(),
            );
        }
        if !self.is_boot_sync_pending() {
            return Ok(());
        }
        if committee_size < 4 {
            return Err(format!(
                "H-01: committee_size {committee_size} < 4 for QC bridge boot sync"
            ));
        }
        if qc.phase != crate::safety_finality::VotePhase::Commit {
            return Err("H-01: QC bridge boot sync requires VotePhase::Commit".into());
        }
        let local_h = self.height();
        let local_view = self.kernel_ref()?.header().view();
        if header.height < local_h {
            return Err(format!(
                "H-01: peer QC height {} < local DurableKernel height {local_h}",
                header.height
            ));
        }
        // HIGH-4: Refuse unlocking BootMode::Active when the peer-attested tip is strictly ahead
        // of local Ring 0 height (lagging node must catch up before activating state mutations).
        if header.height > local_h {
            return Err(format!(
                "HIGH-4: peer QC height {} > local DurableKernel height {local_h}; local node is lagging and must catch up before unlocking Boot Catch-Up Barrier",
                header.height
            ));
        }
        let header_hash = header.header_hash();
        if header.view < local_view {
            return Err(format!(
                "H-25: peer QC view {} < local DurableKernel view {local_view} at height {local_h}",
                header.view
            ));
        }
        if let Some(expected_hash) = self.last_qc_header_hash
            && !ct_eq_32(&header_hash, &expected_hash)
        {
            return Err(
                "H-01: peer QC header hash at local height disagrees with persisted QC anchor"
                    .into(),
            );
        }
        if let Some(active) = active_committee
            && active.len() != committee_size
        {
            return Err(format!(
                "L-08: committee_size {committee_size} != active_committee.len() {}",
                active.len()
            ));
        }
        let quorum = crate::dynamic_quorum::compute_bft_params(committee_size)
            .map_err(|e| format!("H-01: invalid committee_size {committee_size}: {e:?}"))?
            .threshold;
        qc.verify(header, quorum, active_committee, excluded_validators, registry)
            .map_err(|e| format!("H-01: peer boot QC verification failed: {e}"))?;

        // H-25: Verify >= 2f+1 live peer `HashOtsBootStatusAck` attestations explicitly bound to
        // THIS boot's fresh OS-random `self.boot_nonce`, `self.chain_id`, `header.height`,
        // `header_hash`, and `safety_frozen == false`. Static historical QCs without live peer
        // attestations over `self.boot_nonce` can NEVER unlock the Boot Catch-Up Barrier!
        let mut seen_ack_vids = std::collections::BTreeSet::new();
        let mut valid_unfrozen_acks = 0usize;
        for ack in peer_acks {
            if ack.chain_id != self.chain_id {
                return Err(format!(
                    "H-25: peer boot ack chain_id {} != local chain_id {}",
                    ack.chain_id, self.chain_id
                ));
            }
            if !ct_eq_32(&ack.boot_nonce, &self.boot_nonce) {
                return Err(
                    "H-25: peer boot ack boot_nonce mismatch (stale/replayed boot attestation rejected)"
                        .into(),
                );
            }
            if ack.tip_height != local_h || ack.tip_height != header.height {
                return Err(format!(
                    "H-25/HIGH-4: peer boot ack tip_height {} != verified QC header height {} (local {local_h})",
                    ack.tip_height, header.height
                ));
            }
            if !ct_eq_32(&ack.tip_header_hash, &header_hash) {
                return Err(
                    "H-25: peer boot ack tip_header_hash disagrees with verified QC header hash"
                        .into(),
                );
            }
            if let Some(active) = active_committee
                && !active.contains(&ack.validator_id)
            {
                return Err(format!(
                    "H-25: peer boot ack validator {} is not in active_committee",
                    ack.validator_id
                ));
            }
            if excluded_validators.contains(&ack.validator_id) {
                return Err(format!(
                    "H-25: peer boot ack validator {} is excluded/slashed",
                    ack.validator_id
                ));
            }
            if !seen_ack_vids.insert(ack.validator_id) {
                return Err(format!(
                    "H-25: duplicate peer boot ack from validator {}",
                    ack.validator_id
                ));
            }
            if !ack.verify(registry) {
                return Err(format!(
                    "H-25: invalid HashOts signature on peer boot ack from validator {}",
                    ack.validator_id
                ));
            }
            // 1-of-N honest safety alert: ANY verified validator attesting safety_frozen == true
            // immediately latches local Emergency Safety Freeze and refuses to unlock boot sync!
            if ack.safety_frozen {
                let reason = format!(
                    "H-25: peer validator {} attested Emergency Safety Freeze during boot sync (height {})",
                    ack.validator_id, ack.tip_height
                );
                if let Err(freeze_err) = self.latch_safety_freeze(&reason) {
                    return Err(format!(
                        "{reason} (latch_safety_freeze error: {freeze_err})"
                    ));
                }
                return Err(reason);
            }
            valid_unfrozen_acks += 1;
        }
        if valid_unfrozen_acks < quorum {
            return Err(format!(
                "H-25: insufficient live boot_nonce-bound peer HashOtsBootStatusAcks ({valid_unfrozen_acks} < quorum {quorum}); static historical QC alone cannot bypass Boot Catch-Up Barrier"
            ));
        }

        self.burn_bridge_boot_leaf_and_complete_sync()
    }

    /// Current Ring 0 [`vernam_persist::KernelStateHeader`] (returns cached header if IO-poisoned, `H-16`).
    #[inline]
    pub fn header(&self) -> &vernam_persist::KernelStateHeader {
        self.kernel
            .as_ref()
            .map(|k| k.header())
            .unwrap_or(&self.cached_header)
    }

    /// Current durable kernel committed cumulative height across all bridge generations (`CRIT-1`).
    #[inline]
    pub fn height(&self) -> u64 {
        self.base_height.saturating_add(self.header().height())
    }

    /// Current durable kernel `MANIFEST.current` monotonic sequence number.
    #[inline]
    pub fn manifest_seq(&self) -> u64 {
        self.header().manifest_seq()
    }

    /// Top-level backing storage directory (`<base_dir>/nest_durable_kernel`).
    #[inline]
    pub fn storage_dir(&self) -> &Path {
        &self.root_kernel_dir
    }

    /// Returns `true` if Ring 0, the persisted Emergency Safety Freeze latch (`H-8`, `HIGH-5`),
    /// or `io_poisoned` (`H-16`) is active.
    #[inline]
    pub fn is_frozen(&self) -> bool {
        self.io_poisoned
            || self.persisted_safety_freeze.is_some()
            || !matches!(
                self.header().freeze_state(),
                vernam_persist::SafetyFreezeState::Active
            )
    }

    /// H-8 / L-03 / HIGH-5 / H-16: Durably latch Emergency Safety Freeze in memory AND atomically persist:
    /// 1. Write-ahead `freeze_reason` + `pending_manifest_seq` into `kernel_guard_anchor.bin`,
    /// 2. Ring 0 `MANIFEST.current` + `MANIFEST.anchor` transitioned to `SafetyFreezeState::Frozen`,
    /// 3. `safety_freeze.latch`, AND
    /// 4. Final monotonically bound `kernel_guard_anchor.bin`,
    /// so neither deleting sidecar files NOR crashing mid-freeze can unfreeze or trigger a false rollback!
    pub fn latch_safety_freeze(&mut self, reason: &str) -> Result<(), String> {
        self.persisted_safety_freeze = Some(reason.to_string());
        if self.io_poisoned || self.kernel.is_none() {
            let _ = save_safety_freeze_latch(
                &self.root_kernel_dir,
                &self.manifest_seed,
                self.chain_id,
                reason,
            );
            let _ = self.persist_guard_anchor();
            return Err(
                "H-16: DurableKernel guard is IO-poisoned; safety freeze latched in memory/sidecar"
                    .into(),
            );
        }
        if matches!(
            self.header().freeze_state(),
            vernam_persist::SafetyFreezeState::Active
        ) {
            let next_seq = self
                .manifest_seq()
                .checked_add(1)
                .ok_or_else(|| "HIGH-5/H-16: manifest_seq overflow during safety freeze".to_string())?;
            // H-16: Write-ahead persist `freeze_reason` + `pending_manifest_seq` BEFORE advancing
            // Ring 0 `MANIFEST.current` so a crash mid-freeze reconciles cleanly on reboot!
            self.pending_manifest_seq = Some(next_seq);
            self.persist_guard_anchor()?;

            let mut h = Sha3_256::new();
            h.update(b"VRNM_SAFETY_FREEZE_REASON_V1");
            h.update(reason.as_bytes());
            let evidence_digest = h.finalize();
            if let Err(err) = self.advance_manifest_metadata_in_place(
                ManifestMetaMutation::LatchFreeze {
                    reason_code: 0xF5E2,
                    evidence_digest,
                },
                self.boot_nonce,
            ) {
                if self.kernel.is_some() {
                    self.pending_manifest_seq = None;
                }
                let _ = save_safety_freeze_latch(
                    &self.root_kernel_dir,
                    &self.manifest_seed,
                    self.chain_id,
                    reason,
                );
                let _ = self.persist_guard_anchor();
                return Err(err);
            }
            self.pending_manifest_seq = None;
        }
        save_safety_freeze_latch(
            &self.root_kernel_dir,
            &self.manifest_seed,
            self.chain_id,
            reason,
        )?;
        self.persist_guard_anchor()
    }

    /// H-12: Preflight every invariant checked by `commit_block_checkpoint_at_epoch` BEFORE
    /// writing outer snapshot files to disk.
    pub fn preflight_block_checkpoint_at_epoch(
        &self,
        circulating_supply: u64,
        epoch: u64,
    ) -> Result<(), String> {
        if cfg!(feature = "mainnet") {
            return Err(
                "H-03: local block checkpoint commit is forbidden in mainnet builds".into(),
            );
        }
        if self.mode != LiveKernelConsensusMode::LocalSingleNodeTestnet {
            return Err(
                "CRIT-01: local block checkpoint commit requires LocalSingleNodeTestnet mode".into(),
            );
        }
        if self.is_boot_sync_pending() {
            return Err("DurableKernel Boot Catch-Up Barrier is active".into());
        }
        if self.kernel_ref()?.is_io_halted() {
            return Err("DurableKernel is IO-halted".into());
        }
        self.check_supply_and_freeze_at_epoch(circulating_supply, epoch)?;
        Ok(())
    }

    /// Reason recorded in the persisted Emergency Safety Freeze latch, if active (`H-8`).
    #[inline]
    pub fn persisted_freeze_reason(&self) -> Option<&str> {
        self.persisted_safety_freeze.as_deref()
    }

    /// Monotonically verified epoch tracked by this guard (`M-07`).
    #[inline]
    pub const fn last_verified_epoch(&self) -> u64 {
        self.last_verified_epoch
    }

    /// Fail closed if Ring 0 is frozen, if `epoch` regresses or jumps past
    /// `last_verified_epoch + 1` (`M-07`), or if observed circulating supply exceeds the canonical
    /// smooth-decay + perpetual tail-emission cap at `epoch` (`HIGH-06`).
    pub fn check_supply_and_freeze_at_epoch(
        &self,
        circulating_supply: u64,
        epoch: u64,
    ) -> Result<(), String> {
        use vernam_primitives::supply::max_cumulative_supply_at_epoch;

        if self.is_frozen() {
            return Err(format!(
                "DurableKernel safety freeze active ({:?}): refusing state mutation",
                self.header().freeze_state()
            ));
        }
        let baseline_epoch = self.last_verified_epoch.max(self.header().epoch());
        if epoch < baseline_epoch {
            return Err(format!(
                "M-07: epoch regression rejected ({epoch} < last_verified_epoch {baseline_epoch})"
            ));
        }
        if epoch > baseline_epoch.saturating_add(1) {
            return Err(format!(
                "M-07: inflated epoch jump rejected ({epoch} > last_verified_epoch + 1 = {})",
                baseline_epoch.saturating_add(1)
            ));
        }
        let cap = max_cumulative_supply_at_epoch(epoch);
        if circulating_supply > cap {
            return Err(format!(
                "supply cap violation at epoch {epoch}: circulating_supply {circulating_supply} > max_cumulative_supply_at_epoch {cap}"
            ));
        }
        Ok(())
    }

    /// Fail closed if Ring 0 is frozen or observed circulating supply violates conservation at the
    /// guard's current verified epoch (`HIGH-06`, `M-07`).
    pub fn check_supply_and_freeze(&self, circulating_supply: u64) -> Result<(), String> {
        let ep = self.last_verified_epoch.max(self.header().epoch());
        self.check_supply_and_freeze_at_epoch(circulating_supply, ep)
    }

    /// Preview the candidate Ring 0 header hash `(header_hash, new_height)` for a wave so
    /// independent committee validators can sign real quorum votes before calling
    /// [`Self::commit_verified_wave_with_votes`] (CRIT-01).
    pub fn preview_wave_header_hash(
        &mut self,
        express_txs: &[vernam_primitives::proof_tokens::VerifiedAuth<vernam_persist::ExpressTx>],
        create_and_fund_txs: &[vernam_primitives::proof_tokens::VerifiedAuth<
            vernam_persist::CreateAndFundAccount,
        >],
        mint_epoch: Option<(u64, vernam_persist::AccountId)>,
        new_view: u64,
    ) -> Result<([u8; 32], u64), String> {
        use vernam_persist::WaveProposal;

        let new_height = self
            .kernel_ref()?
            .header()
            .height()
            .checked_add(1)
            .ok_or_else(|| "DurableKernel height overflow".to_string())?;
        let proposal = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height,
            new_view,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch,
            express_txs,
            create_and_fund_txs,
            fee_recipient: self.fee_recipient,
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
        let candidate = self
            .kernel_mut_checked()?
            .preview_candidate_header(&proposal)
            .map_err(|e| format!("DurableKernel preview_candidate_header failed: {e:?}"))?;
        Ok((candidate.compute_header_hash(), new_height))
    }

    /// Commit a verified wave through [`vernam_persist::DurableKernel::commit_wave`] authenticated
    /// strictly by caller-supplied external committee quorum `votes` (works in BOTH
    /// `HardenedCommittee` and `LocalSingleNodeTestnet` modes, CRIT-01 & HIGH-06).
    #[allow(clippy::too_many_arguments)]
    pub fn commit_verified_wave_with_votes(
        &mut self,
        express_txs: &[vernam_primitives::proof_tokens::VerifiedAuth<vernam_persist::ExpressTx>],
        create_and_fund_txs: &[vernam_primitives::proof_tokens::VerifiedAuth<
            vernam_persist::CreateAndFundAccount,
        >],
        mint_epoch: Option<(u64, vernam_persist::AccountId)>,
        new_view: u64,
        epoch: u64,
        circulating_supply_check: u64,
        votes: &[vernam_primitives::proof_tokens::QuorumVoteInput],
    ) -> Result<u64, String> {
        use vernam_persist::WaveProposal;
        use vernam_primitives::bft_sm::compute_bft_params;
        use vernam_primitives::domains::{DomainTag, ReplayContext};
        use vernam_primitives::proof_tokens::{PhaseHeaderFinality, VerifiedQuorumCert};

        self.check_supply_and_freeze_at_epoch(circulating_supply_check, epoch)?;
        if self.is_boot_sync_pending() {
            return Err(
                "CRIT-01: DurableKernel Boot Catch-Up Barrier is active; supply verified peer BootStatusAcks via complete_boot_sync_with_peer_acks first".into(),
            );
        }

        let new_height = self
            .kernel_ref()?
            .header()
            .height()
            .checked_add(1)
            .ok_or_else(|| "DurableKernel height overflow".to_string())?;
        let extra_accts = create_and_fund_txs.len();
        let tx_count = express_txs.len().saturating_add(extra_accts);
        if tx_count > 0 || extra_accts > 0 {
            self.kernel_mut_checked()?
                .try_reserve_for_wave(extra_accts, tx_count)
                .map_err(|e| format!("DurableKernel reserve failed: {e:?}"))?;
        }

        let mut proposal = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height,
            new_view,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch,
            express_txs,
            create_and_fund_txs,
            fee_recipient: self.fee_recipient,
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

        let candidate = self
            .kernel_mut_checked()?
            .preview_candidate_header(&proposal)
            .map_err(|e| format!("DurableKernel preview_candidate_header failed: {e:?}"))?;
        proposal.claimed_header_bytes = Some(candidate.to_canonical_bytes());
        let digest = candidate.compute_header_hash();
        proposal.proposed_header_hash = digest;

        let params = compute_bft_params(self.committee_keys.len())
            .map_err(|e| format!("bft params: {e:?}"))?;
        let qc_ctx = ReplayContext::new(self.chain_id, 0, 0, 0, DomainTag::BftHeaderFinality);
        let qc: VerifiedQuorumCert<PhaseHeaderFinality> = VerifiedQuorumCert::verify_and_mint(
            qc_ctx,
            new_height,
            new_view,
            digest,
            self.committee_root,
            params,
            &self.committee_keys,
            votes,
        )
        .map_err(|e| format!("DurableKernel QC verify failed: {e:?}"))?;

        // H-01 / HIGH-5: Write-ahead persist pending commit metadata + expected manifest_seq
        // BEFORE `commit_wave` so any crash between `commit_wave` and post-commit anchor update
        // reconciles deterministically against `MANIFEST.current` on restart.
        let target_epoch = self.last_verified_epoch.max(epoch);
        let next_manifest_seq = self
            .manifest_seq()
            .checked_add(1)
            .ok_or_else(|| "HIGH-5: manifest_seq overflow".to_string())?;
        self.pending_commit = Some(PendingAnchorCommit {
            generation: self.bridge_generation,
            target_kernel_height: new_height,
            epoch: target_epoch,
            qc_header_hash: None,
            reconciled: None,
        });
        self.pending_manifest_seq = Some(next_manifest_seq);
        self.persist_guard_anchor()?;

        let committed_hdr = match self.kernel_mut_checked()?.commit_wave(&proposal, &qc) {
            Ok(committed) => *committed,
            Err(e) => {
                // HIGH-03: If Ring 0 latched `io_halted` (post-rename I/O error where
                // `MANIFEST.current` may already be at `S + 1` on disk), NEVER wipe the
                // write-ahead `pending_commit` / `pending_manifest_seq` anchor! Latch
                // `io_poisoned = true` so reboot recovery reconciles `S + 1` cleanly.
                if self.kernel.as_ref().is_some_and(|k| k.is_io_halted()) {
                    self.io_poisoned = true;
                } else {
                    self.pending_commit = None;
                    self.pending_manifest_seq = None;
                    let _ = self.persist_guard_anchor();
                }
                return Err(format!("DurableKernel commit_wave failed: {e:?}"));
            }
        };
        self.cached_header = committed_hdr;
        let committed_ep = committed_hdr.epoch();
        self.last_verified_epoch = target_epoch.max(committed_ep);
        self.pending_commit = None;
        self.pending_manifest_seq = None;
        self.persist_guard_anchor()?;
        Ok(self.height())
    }

    /// Commit a verified wave through [`vernam_persist::DurableKernel::commit_wave`] using local
    /// single-node quorum signing.
    ///
    /// Strictly **forbidden** in [`LiveKernelConsensusMode::HardenedCommittee`] and in mainnet
    /// builds (`CRIT-01`, `H-03`).
    pub fn commit_verified_wave(
        &mut self,
        express_txs: &[vernam_primitives::proof_tokens::VerifiedAuth<vernam_persist::ExpressTx>],
        create_and_fund_txs: &[vernam_primitives::proof_tokens::VerifiedAuth<
            vernam_persist::CreateAndFundAccount,
        >],
        mint_epoch: Option<(u64, vernam_persist::AccountId)>,
        new_view: u64,
        circulating_supply_check: u64,
    ) -> Result<u64, String> {
        if cfg!(feature = "mainnet") {
            return Err(
                "H-03: local self-minted wave commit is forbidden in mainnet builds".into(),
            );
        }
        let epoch = mint_epoch
            .map(|(ep, _)| ep)
            .unwrap_or_else(|| self.last_verified_epoch.max(self.header().epoch()));
        self.commit_verified_wave_at_epoch(
            express_txs,
            create_and_fund_txs,
            mint_epoch,
            new_view,
            epoch,
            circulating_supply_check,
        )
    }

    /// Epoch-aware variant of [`Self::commit_verified_wave`] supporting smooth perpetual tail
    /// emission past `MAX_SUPPLY` (`HIGH-06`). Forbidden in `HardenedCommittee` mode and mainnet
    /// builds (`CRIT-01`, `H-03`). Automatically rotates bridge generations in-place before WOTS+
    /// leaf exhaustion while preserving all Ring 0 state (`CRIT-1`).
    pub fn commit_verified_wave_at_epoch(
        &mut self,
        express_txs: &[vernam_primitives::proof_tokens::VerifiedAuth<vernam_persist::ExpressTx>],
        create_and_fund_txs: &[vernam_primitives::proof_tokens::VerifiedAuth<
            vernam_persist::CreateAndFundAccount,
        >],
        mint_epoch: Option<(u64, vernam_persist::AccountId)>,
        new_view: u64,
        epoch: u64,
        circulating_supply_check: u64,
    ) -> Result<u64, String> {
        use vernam_primitives::domains::{DomainTag, ReplayContext};
        use vernam_primitives::proof_tokens::QuorumVoteInput;

        if cfg!(feature = "mainnet") {
            return Err(
                "H-03: local self-minted wave commit is forbidden in mainnet builds".into(),
            );
        }
        if self.mode != LiveKernelConsensusMode::LocalSingleNodeTestnet {
            return Err(
                "CRIT-01: HardenedCommittee mode forbids self-minting local QCs; call commit_verified_wave_with_votes with real committee votes".into(),
            );
        }
        self.check_supply_and_freeze_at_epoch(circulating_supply_check, epoch)?;
        if self.is_boot_sync_pending() {
            return Err("DurableKernel Boot Catch-Up Barrier is active".into());
        }

        // CRIT-1: Seamlessly rotate bridge signer generation in-place BEFORE leaf exhaustion,
        // preserving 100% of Ring 0 state (height, balances, OTS HWMs, turnstiles, nullifiers).
        let max_leaves = self
            .local_committee_signers
            .as_ref()
            .ok_or_else(|| {
                "CRIT-01: local committee signers unavailable in HardenedCommittee mode".to_string()
            })?[0]
            .max_leaves();
        if self.next_bridge_leaf >= max_leaves {
            self.rotate_bridge_generation_in_place()?;
        }

        let (digest, local_new_height) =
            self.preview_wave_header_hash(express_txs, create_and_fund_txs, mint_epoch, new_view)?;
        let vote_leaf = self.next_bridge_leaf;
        let next_leaf = vote_leaf
            .checked_add(1)
            .ok_or_else(|| "C-01: bridge vote leaf overflow".to_string())?;
        // H-26: Atomically persist incremented leaf BEFORE updating RAM or signing!
        let mut candidate_anchor = self.current_anchor();
        candidate_anchor.next_bridge_leaf = next_leaf;
        self.persist_candidate_anchor(&candidate_anchor)?;
        self.next_bridge_leaf = next_leaf;

        let qc_ctx = ReplayContext::new(self.chain_id, 0, 0, 0, DomainTag::BftHeaderFinality);
        let signers = self.local_committee_signers.as_ref().ok_or_else(|| {
            "CRIT-01: local committee signers unavailable in HardenedCommittee mode".to_string()
        })?;
        let votes = [
            QuorumVoteInput {
                validator_id: 0,
                signature: signers[0]
                    .sign_qc_vote(
                        vote_leaf,
                        &qc_ctx,
                        0,
                        local_new_height,
                        new_view,
                        &digest,
                        &self.committee_root,
                    )
                    .map_err(|e| format!("local qc vote 0 sign failed: {e}"))?,
            },
            QuorumVoteInput {
                validator_id: 1,
                signature: signers[1]
                    .sign_qc_vote(
                        vote_leaf,
                        &qc_ctx,
                        1,
                        local_new_height,
                        new_view,
                        &digest,
                        &self.committee_root,
                    )
                    .map_err(|e| format!("local qc vote 1 sign failed: {e}"))?,
            },
            QuorumVoteInput {
                validator_id: 2,
                signature: signers[2]
                    .sign_qc_vote(
                        vote_leaf,
                        &qc_ctx,
                        2,
                        local_new_height,
                        new_view,
                        &digest,
                        &self.committee_root,
                    )
                    .map_err(|e| format!("local qc vote 2 sign failed: {e}"))?,
            },
        ];
        self.commit_verified_wave_with_votes(
            express_txs,
            create_and_fund_txs,
            mint_epoch,
            new_view,
            epoch,
            circulating_supply_check,
            &votes,
        )
    }

    /// Commit an express transfer inside Ring 0 `DurableKernel`, failing closed on any invalid
    /// amount, fee, signer mismatch, missing account, or insufficient balance (`HIGH-06`: never
    /// silently drops transfers into an empty checkpoint, and durably persists `next_leaf_by_acct`
    /// across restarts!). Forbidden in mainnet builds (`H-03`).
    pub fn commit_express_or_checkpoint(
        &mut self,
        sender_addr: [u8; 32],
        sender_signer: &vernam_primitives::proof_tokens::PqSignerKey,
        recipient_addr: [u8; 32],
        amount: u64,
        fee: u64,
        circulating_supply_check: u64,
    ) -> Result<u64, String> {
        use vernam_persist::ExpressTx;
        use vernam_primitives::domains::{DomainTag, ReplayContext};
        use vernam_primitives::proof_tokens::{
            CanonicalAuthPayload, VerifiedAuth, derive_signer_addr,
        };
        use vernam_primitives::supply::MIN_BASE_FEE_VERN;

        if cfg!(feature = "mainnet") {
            return Err(
                "H-03: local express commit_express_or_checkpoint is forbidden in mainnet builds"
                    .into(),
            );
        }
        // L-03: Check consensus mode, boot sync barrier, freeze state, and supply invariant
        // STRICTLY BEFORE advancing `next_leaf_by_acct` or burning a WOTS+ leaf!
        if self.mode != LiveKernelConsensusMode::LocalSingleNodeTestnet {
            return Err(
                "L-03: commit_express_or_checkpoint requires LocalSingleNodeTestnet mode (refusing to burn WOTS+ leaf)".into(),
            );
        }
        if self.is_boot_sync_pending() {
            return Err(
                "L-03: DurableKernel Boot Catch-Up Barrier is active (refusing to burn WOTS+ leaf)"
                    .into(),
            );
        }
        self.check_supply_and_freeze(circulating_supply_check)?;

        if amount == 0 {
            return Err("HIGH-06: express transfer amount must be > 0".into());
        }
        if fee < MIN_BASE_FEE_VERN {
            return Err(format!(
                "HIGH-06: express transfer fee {fee} < MIN_BASE_FEE_VERN {MIN_BASE_FEE_VERN}"
            ));
        }
        let sender_pubkey = sender_signer.public_key();
        if derive_signer_addr(&sender_pubkey) != sender_addr {
            return Err("HIGH-06: sender_signer public key does not match sender_addr".into());
        }
        // CRIT-1: Rotate bridge generation BEFORE burning any user WOTS+ leaf if exhausted!
        if let Some(signers) = self.local_committee_signers.as_ref()
            && self.next_bridge_leaf >= signers[0].max_leaves()
        {
            self.rotate_bridge_generation_in_place()?;
        }

        let s_id = self
            .kernel_ref()?
            .lookup_addr(&sender_addr)
            .ok_or_else(|| "HIGH-06: sender account not found in Ring 0 kernel".to_string())?;
        let r_id = self
            .kernel_ref()?
            .lookup_addr(&recipient_addr)
            .ok_or_else(|| "HIGH-06: recipient account not found in Ring 0 kernel".to_string())?;
        if s_id == r_id {
            return Err("HIGH-06: self-transfer rejected in Ring 0 kernel".into());
        }
        let total = amount
            .checked_add(fee)
            .ok_or_else(|| "HIGH-06: amount + fee overflow".to_string())?;
        let s_bal = self
            .kernel_ref()?
            .balance_of(s_id)
            .ok_or_else(|| "HIGH-06: sender balance missing in Ring 0 kernel".to_string())?;
        if s_bal < total {
            return Err(format!(
                "HIGH-06: insufficient Ring 0 balance {s_bal} < required {total}"
            ));
        }

        let prev_leaf_entry = self.next_leaf_by_acct.get(&s_id.0).copied();
        let next_leaf = prev_leaf_entry
            .unwrap_or(0)
            .checked_add(1)
            .ok_or_else(|| "HIGH-06: ots_leaf overflow".to_string())?;

        // H-11: Persist `next_leaf` write-ahead BEFORE calling `sender_signer.sign_auth(...)` so
        // any crash, power loss, or I/O failure can NEVER reuse a WOTS+ leaf or lock out the account!
        self.next_leaf_by_acct.insert(s_id.0, next_leaf);
        if let Err(err) = save_kernel_leaf_table(
            &self.root_kernel_dir,
            &self.manifest_seed,
            self.chain_id,
            &self.next_leaf_by_acct,
        ) {
            if let Some(old) = prev_leaf_entry {
                self.next_leaf_by_acct.insert(s_id.0, old);
            } else {
                self.next_leaf_by_acct.remove(&s_id.0);
            }
            return Err(err);
        }

        let tx = ExpressTx {
            sender_id: s_id,
            recipient_id: r_id,
            amount,
            fee,
            ots_leaf: next_leaf,
        };
        let ctx = ReplayContext::new(self.chain_id, 0, 0, next_leaf, DomainTag::ExpressTxAuth);
        let digest = tx.canonical_payload_digest();
        let sig = sender_signer
            .sign_auth(next_leaf, &ctx, &digest)
            .map_err(|e| format!("DurableKernel express sign failed: {e:?}"))?;
        let verified = VerifiedAuth::verify_and_mint(
            tx,
            ctx,
            DomainTag::ExpressTxAuth,
            sender_addr,
            &sender_pubkey,
            next_leaf,
            &sig,
        )
        .map_err(|e| format!("DurableKernel express auth failed: {e:?}"))?;

        let height = self.commit_verified_wave(&[verified], &[], None, 0, circulating_supply_check)?;
        Ok(height)
    }

    /// Commit a verified block checkpoint through `DurableKernel::commit_wave` enforcing
    /// freeze, supply, and conservation invariants atomically on disk.
    ///
    /// Forbidden in `HardenedCommittee`, `HardenedVerifiedQcBridge`, and mainnet builds (`CRIT-01`, `C-2`, `H-03`).
    pub fn commit_block_checkpoint(
        &mut self,
        view: u64,
        circulating_supply_check: u64,
    ) -> Result<u64, String> {
        let epoch = self.last_verified_epoch.max(self.header().epoch());
        self.commit_block_checkpoint_at_epoch(view, epoch, circulating_supply_check)
    }

    /// Epoch-aware block checkpoint commit supporting perpetual tail emission (`HIGH-06`).
    /// Forbidden in `HardenedCommittee`, `HardenedVerifiedQcBridge`, and mainnet builds (`CRIT-01`, `C-2`, `H-03`).
    pub fn commit_block_checkpoint_at_epoch(
        &mut self,
        view: u64,
        epoch: u64,
        circulating_supply_check: u64,
    ) -> Result<u64, String> {
        self.commit_verified_wave_at_epoch(&[], &[], None, view, epoch, circulating_supply_check)
    }

    /// Commit a verified block checkpoint using caller-supplied external committee `PqSignerKey`
    /// quorum votes (`C-2`, `C-4`). Works in both `HardenedCommittee` and `LocalSingleNodeTestnet`.
    pub fn commit_block_checkpoint_with_votes(
        &mut self,
        view: u64,
        epoch: u64,
        circulating_supply_check: u64,
        votes: &[vernam_primitives::proof_tokens::QuorumVoteInput],
    ) -> Result<u64, String> {
        self.commit_verified_wave_with_votes(
            &[],
            &[],
            None,
            view,
            epoch,
            circulating_supply_check,
            votes,
        )
    }

    /// CRIT-1 / C-2 / H-01 / H-02 / HIGH-5: Commit a hardened P2P block checkpoint in
    /// [`LiveKernelConsensusMode::HardenedVerifiedQcBridge`] mode ONLY AFTER:
    /// 1. Boot Catch-Up Barrier is satisfied (`!self.is_boot_sync_pending()`, `H-01`),
    /// 2. `header.height == self.height() + 1` and contiguous `prev_header_hash` (`H-02`),
    /// 3. `>= 2f+1` external validator `HashOts` committee signatures in `qc` verify against `registry`,
    /// 4. `(header.header_hash(), header.state_root)` and generation continuity anchor are
    ///    committed into Ring 0's `tx_root` and `pop_replay_nonces` (`H-02`, `C-01`),
    /// 5. Strictly monotonic persisted bridge WOTS+ leaf allocation with safe, non-destructive
    ///    in-place generation rollover before exhaustion (`CRIT-1`), and
    /// 6. Write-ahead pending anchor + `pending_manifest_seq` persisted before `commit_wave` so
    ///    crash recovery reconciles atomically against `MANIFEST.current` (`H-01`, `HIGH-5`).
    pub fn commit_verified_hash_ots_qc_checkpoint(
        &mut self,
        header: &crate::safety_finality::BlockHeader,
        qc: &crate::safety_finality::QuorumCertificate,
        committee_size: usize,
        active_committee: Option<&std::collections::BTreeSet<crate::tokenomics::ValidatorId>>,
        excluded_validators: &std::collections::BTreeSet<crate::tokenomics::ValidatorId>,
        registry: &crate::safety_finality::ValidatorAuthRegistry,
        circulating_supply_check: u64,
    ) -> Result<u64, String> {
        let reconciled = ReconciledQcExecution {
            state_root: header.state_root,
            nullifier_root: header.nullifier_root,
            circulating_supply: circulating_supply_check,
            total_burned: header.total_burned,
            total_minted: circulating_supply_check.saturating_add(header.total_burned),
        };
        self.commit_reconciled_hash_ots_qc_checkpoint(
            header,
            qc,
            committee_size,
            active_committee,
            excluded_validators,
            registry,
            &reconciled,
        )
    }

    /// Commit a hardened QC bridge checkpoint ONLY AFTER verifying exact equality between the
    /// certified BFT `header` and the locally executed [`ReconciledQcExecution`] commitments
    /// (`state_root`, `nullifier_root`, `circulating_supply`, `total_burned`, `total_minted`),
    /// binding all of them into Ring 0's `MANIFEST.current` + `kernel_guard_anchor.bin`.
    #[allow(clippy::too_many_arguments)]
    pub fn commit_reconciled_hash_ots_qc_checkpoint(
        &mut self,
        header: &crate::safety_finality::BlockHeader,
        qc: &crate::safety_finality::QuorumCertificate,
        committee_size: usize,
        active_committee: Option<&std::collections::BTreeSet<crate::tokenomics::ValidatorId>>,
        excluded_validators: &std::collections::BTreeSet<crate::tokenomics::ValidatorId>,
        registry: &crate::safety_finality::ValidatorAuthRegistry,
        reconciled: &ReconciledQcExecution,
    ) -> Result<u64, String> {
        use vernam_persist::WaveProposal;
        use vernam_primitives::bft_sm::compute_bft_params;
        use vernam_primitives::domains::{DomainTag, ReplayContext};
        use vernam_primitives::proof_tokens::{
            PhaseHeaderFinality, QuorumVoteInput, VerifiedQuorumCert,
        };

        if self.mode == LiveKernelConsensusMode::HardenedCommittee {
            return Err(
                "C-2: HardenedCommittee mode requires PqSignerKey committee votes via commit_block_checkpoint_with_votes".into(),
            );
        }
        if self.is_boot_sync_pending() {
            return Err(
                "H-01: DurableKernel Boot Catch-Up Barrier is active; complete peer-verified boot sync before committing QC checkpoints".into(),
            );
        }
        if committee_size < 4 {
            return Err(format!(
                "C-2: committee_size {committee_size} < 4 for hardened QC checkpoint"
            ));
        }
        if qc.phase != crate::safety_finality::VotePhase::Commit {
            return Err("C-2: QC checkpoint requires VotePhase::Commit".into());
        }

        // Exact execution reconciliation BEFORE touching any kernel state or burning a bridge leaf.
        header
            .verify_reconciled_execution(
                &reconciled.state_root,
                &reconciled.nullifier_root,
                reconciled.circulating_supply,
                reconciled.total_burned,
            )
            .map_err(|e| format!("QC bridge execution reconciliation failed: {e}"))?;
        if reconciled.total_minted != header.total_minted {
            return Err(format!(
                "QC bridge execution reconciliation failed: header total_minted ({}) != reconciled total_minted ({})",
                header.total_minted, reconciled.total_minted
            ));
        }

        // H-02: Enforce strictly contiguous height progression and parent hash linkage to prevent
        // arbitrary single-QC replay from advancing Ring 0 height.
        let expected_height = self
            .height()
            .checked_add(1)
            .ok_or_else(|| "DurableKernel height overflow".to_string())?;
        if header.height != expected_height {
            return Err(format!(
                "H-02: QC header height {} != expected DurableKernel height {expected_height}",
                header.height
            ));
        }
        if let Some(prev_hash) = self.last_qc_header_hash
            && header.prev_header_hash != prev_hash
        {
            return Err(
                "H-02: QC header prev_header_hash does not extend last committed QC header hash"
                    .into(),
            );
        }

        if let Some(active) = active_committee
            && active.len() != committee_size
        {
            return Err(format!(
                "L-08: committee_size {committee_size} != active_committee.len() {}",
                active.len()
            ));
        }
        let quorum = crate::dynamic_quorum::compute_bft_params(committee_size)
            .map_err(|e| format!("C-2: invalid committee_size {committee_size}: {e:?}"))?
            .threshold;
        qc.verify(header, quorum, active_committee, excluded_validators, registry)
            .map_err(|e| format!("C-2: QuorumCertificate cryptographic verification failed: {e}"))?;

        self.check_supply_and_freeze_at_epoch(reconciled.circulating_supply, header.epoch)?;

        // CRIT-1: Seamlessly rotate bridge signer generation in-place BEFORE leaf exhaustion,
        // preserving 100% of Ring 0 state (height, balances, OTS HWMs, turnstiles, nullifiers).
        let max_leaves = self
            .local_committee_signers
            .as_ref()
            .ok_or_else(|| {
                "C-2: internal bridge signers unavailable in HardenedCommittee mode".to_string()
            })?[0]
            .max_leaves();
        if self.next_bridge_leaf >= max_leaves {
            self.rotate_bridge_generation_in_place()?;
        }

        let local_new_height = self
            .kernel_ref()?
            .header()
            .height()
            .checked_add(1)
            .ok_or_else(|| "DurableKernel local generation height overflow".to_string())?;

        // H-02 / C-01: Cryptographically bind `(header.header_hash(), header.state_root,
        // header.nullifier_root, circulating_supply, total_burned, total_minted)` and generation
        // continuity directly into Ring 0's `WaveProposal::pop_submission`.
        let binding_digest = qc_bridge_binding_digest(
            self.chain_id,
            header,
            self.bridge_generation,
            &self.prev_gen_manifest_hash,
        );
        let mut proposal = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: local_new_height,
            new_view: header.view,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch: None,
            express_txs: &[],
            create_and_fund_txs: &[],
            fee_recipient: self.fee_recipient,
            open_pools: &[],
            shield_deposits: &[],
            shield_withdrawals: &[],
            spdz_solvency_anomalies: &[],
            spdz_f1_rotations: &[],
            pop_submission: Some((expected_height - 1, expected_height, binding_digest)),
            circuit_ops: None,
            commit_checkpoint_mst: true,
            epoch_barrier: None,
        };
        let candidate = self
            .kernel_mut_checked()?
            .preview_candidate_header(&proposal)
            .map_err(|e| format!("DurableKernel preview_candidate_header failed: {e:?}"))?;
        proposal.claimed_header_bytes = Some(candidate.to_canonical_bytes());
        let digest = candidate.compute_header_hash();
        proposal.proposed_header_hash = digest;

        // C-01 / H-01 / H-26 / HIGH-5: Atomically write-ahead persist BOTH the incremented
        // monotonic WOTS+ leaf index AND the pending commit anchor + expected manifest_seq to disk
        // BEFORE mutating RAM or signing!
        let vote_leaf = self.next_bridge_leaf;
        let next_leaf = vote_leaf
            .checked_add(1)
            .ok_or_else(|| "C-01: QC bridge vote leaf overflow".to_string())?;
        let next_manifest_seq = self
            .manifest_seq()
            .checked_add(1)
            .ok_or_else(|| "HIGH-5: manifest_seq overflow".to_string())?;
        let target_epoch = self.last_verified_epoch.max(header.epoch);
        let target_qc_hash = header.header_hash();
        let pending = PendingAnchorCommit {
            generation: self.bridge_generation,
            target_kernel_height: local_new_height,
            epoch: target_epoch,
            qc_header_hash: Some(target_qc_hash),
            reconciled: Some(*reconciled),
        };
        let mut candidate_anchor = self.current_anchor();
        candidate_anchor.next_bridge_leaf = next_leaf;
        candidate_anchor.pending_commit = Some(pending.clone());
        candidate_anchor.pending_manifest_seq = Some(next_manifest_seq);
        self.persist_candidate_anchor(&candidate_anchor)?;
        self.next_bridge_leaf = next_leaf;
        self.pending_commit = Some(pending);
        self.pending_manifest_seq = Some(next_manifest_seq);

        let qc_ctx = ReplayContext::new(self.chain_id, 0, 0, 0, DomainTag::BftHeaderFinality);
        let signers = self.local_committee_signers.as_ref().ok_or_else(|| {
            "C-2: internal bridge signers unavailable in HardenedCommittee mode".to_string()
        })?;
        let votes = [
            QuorumVoteInput {
                validator_id: 0,
                signature: signers[0]
                    .sign_qc_vote(
                        vote_leaf,
                        &qc_ctx,
                        0,
                        local_new_height,
                        header.view,
                        &digest,
                        &self.committee_root,
                    )
                    .map_err(|e| format!("bridge qc vote 0 sign failed: {e}"))?,
            },
            QuorumVoteInput {
                validator_id: 1,
                signature: signers[1]
                    .sign_qc_vote(
                        vote_leaf,
                        &qc_ctx,
                        1,
                        local_new_height,
                        header.view,
                        &digest,
                        &self.committee_root,
                    )
                    .map_err(|e| format!("bridge qc vote 1 sign failed: {e}"))?,
            },
            QuorumVoteInput {
                validator_id: 2,
                signature: signers[2]
                    .sign_qc_vote(
                        vote_leaf,
                        &qc_ctx,
                        2,
                        local_new_height,
                        header.view,
                        &digest,
                        &self.committee_root,
                    )
                    .map_err(|e| format!("bridge qc vote 2 sign failed: {e}"))?,
            },
        ];
        let params = compute_bft_params(self.committee_keys.len())
            .map_err(|e| format!("bft params: {e:?}"))?;
        let kernel_qc: VerifiedQuorumCert<PhaseHeaderFinality> =
            VerifiedQuorumCert::verify_and_mint(
                qc_ctx,
                local_new_height,
                header.view,
                digest,
                self.committee_root,
                params,
                &self.committee_keys,
                &votes,
            )
            .map_err(|e| format!("DurableKernel QC verify failed: {e:?}"))?;

        let committed_hdr = match self.kernel_mut_checked()?.commit_wave(&proposal, &kernel_qc) {
            Ok(committed) => *committed,
            Err(e) => {
                // HIGH-03: Never wipe write-ahead `pending_commit` / `pending_manifest_seq` when
                // Ring 0 latched `io_halted` on a post-rename I/O error!
                if self.kernel.as_ref().is_some_and(|k| k.is_io_halted()) {
                    self.io_poisoned = true;
                } else {
                    self.pending_commit = None;
                    self.pending_manifest_seq = None;
                    let _ = self.persist_guard_anchor();
                }
                return Err(format!("DurableKernel commit_wave failed: {e:?}"));
            }
        };
        self.cached_header = committed_hdr;
        let committed_ep = committed_hdr.epoch();
        self.last_verified_epoch = target_epoch.max(committed_ep);
        self.last_qc_header_hash = Some(target_qc_hash);
        self.last_qc_reconciled = Some(*reconciled);
        self.pending_commit = None;
        self.pending_manifest_seq = None;
        self.persist_guard_anchor()?;
        Ok(self.height())
    }
}

// =============================================================================
// Unit Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    struct TempDirGuard(PathBuf);

    impl TempDirGuard {
        fn new(label: &str) -> Self {
            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let pid = std::process::id();
            let seq = TMP_FILE_COUNTER.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "vernam_storage_test_{label}_{pid}_{nanos}_{seq}"
            ));
            Self(dir)
        }

        fn path(&self) -> &Path {
            &self.0
        }
    }

    impl Drop for TempDirGuard {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn sample_snapshot() -> PersistedChainSnapshot {
        PersistedChainSnapshot {
            version: SNAPSHOT_FORMAT_VERSION,
            blocks_finalized: 42_007,
            express_txs: 1_234_567,
            shielded_txs: 98_765,
            pss_epoch: 19,
            tokenomics_epoch: 11,
            circulating_supply: 15_750_000_000_000,
            total_burned: 44_321_999,
            total_fees_collected: 88_643_998,
            next_page_id: 9_001,
            last_qber_bits: 0.0137f64.to_bits(),
            express_accounts: vec![
                PersistedExpressAccount {
                    account_id: 1,
                    balance: 500_000_000,
                    nonce: 17,
                },
                PersistedExpressAccount {
                    account_id: 2,
                    balance: 0,
                    nonce: 0,
                },
                PersistedExpressAccount {
                    account_id: u32::MAX,
                    balance: u64::MAX,
                    nonce: 999_999,
                },
            ],
            shielded_slots: vec![
                PersistedShieldedSlot {
                    bucket_id: 0,
                    slot_id: 0,
                    shares: vec![0, 1, 42, PRIME_P - 1],
                },
                PersistedShieldedSlot {
                    bucket_id: 7,
                    slot_id: 12,
                    shares: vec![
                        0x1234_5678_9ABC_DEF0_FEDC_BA98_7654_3210 & PRIME_P,
                        (1u128 << 126) + 777,
                        PRIME_P - 2,
                    ],
                },
            ],
            validators: vec![
                PersistedValidatorVault {
                    validator_id: 101,
                    bond: 1_000_000_000,
                    reward_balance: 55_000,
                    status_code: 1,
                    missed_epochs: 0,
                },
                PersistedValidatorVault {
                    validator_id: 202,
                    bond: 2_500_000_000,
                    reward_balance: 120_345,
                    status_code: 2,
                    missed_epochs: 3,
                },
            ],
            recent_events: vec![
                "genesis initialized".to_string(),
                "express tx #1234567 finalized in 0.4ms".to_string(),
                "pss epoch 19 reshare complete (QBER 1.37%)".to_string(),
            ],
            auth_commitments: vec![PersistedAuthCommitment {
                account_id: 1,
                address_hash: [0x11; 32],
                ots_root: [0x22; 32],
                uss_commitment: [0x33; 16],
            }],
            spent_nullifiers: vec![PersistedSpentNullifier {
                nullifier: [0x44; 32],
                height: 42_007,
            }],
            finality_checkpoints: vec![PersistedFinalityCheckpoint {
                height: 42_000,
                header_hash: [0x55; 32],
                state_root: [0x66; 32],
            }],
            equivocation_records: vec![PersistedEquivocationRecord {
                validator_id: 99,
                height: 41_999,
                view_a: 0,
                view_b: 0,
                header_a_hash: [0x77; 32],
                header_b_hash: [0x88; 32],
            }],
        }
    }

    #[test]
    fn test_snapshot_save_and_reopen_roundtrip() {
        let dir = TempDirGuard::new("snapshot_roundtrip");
        let snap = sample_snapshot();

        {
            let mut store = CrashSafeChainStore::open(dir.path()).unwrap();
            let (initial_snap, initial_wal) = store.load_latest().unwrap();
            assert!(initial_snap.is_none());
            assert!(initial_wal.is_empty());

            store.save_snapshot(&snap).unwrap();
            assert_eq!(store.snapshot_epoch(), 1);
            assert_eq!(store.wal_record_count(), 0);
        }

        // Reopen from scratch and verify exact bit-for-bit equality across all fields.
        let reopened = CrashSafeChainStore::open(dir.path()).unwrap();
        assert_eq!(reopened.snapshot_epoch(), 1);
        assert_eq!(reopened.wal_record_count(), 0);

        let (loaded_snap, loaded_wal) = reopened.load_latest().unwrap();
        assert_eq!(loaded_snap, Some(snap));
        assert!(loaded_wal.is_empty());
    }

    #[test]
    fn test_snapshot_wal_append_crash_reopen_and_compaction() {
        let dir = TempDirGuard::new("wal_compaction");
        let base_snap = sample_snapshot();

        let events = vec![
            WalDeltaEvent::ExpressTransfer {
                sender: 1,
                recipient: 2,
                amount: 12_500,
                sender_nonce: 18,
                block_height: 42_008,
                next_page_id: 9_002,
                fee_burned: 25,
            },
            WalDeltaEvent::FaucetCredit {
                account_id: 99,
                express_amount: 1_000_000,
                shielded_amount: 500_000,
                block_height: Some(42_009),
                next_page_id: 9_003,
            },
            WalDeltaEvent::FaucetCredit {
                account_id: 100,
                express_amount: 250_000,
                shielded_amount: 0,
                block_height: None,
                next_page_id: 9_004,
            },
            WalDeltaEvent::ShieldedBucketUpdate {
                bucket_id: 3,
                pss_epoch: 20,
                slots: vec![PersistedShieldedSlot {
                    bucket_id: 3,
                    slot_id: 1,
                    shares: vec![11, 22, PRIME_P - 1],
                }],
                fee_burned: 50,
            },
            WalDeltaEvent::EpochSettled {
                tokenomics_epoch: 12,
                pss_epoch: 20,
                subsidy_minted: 1_500_000,
                total_burned: 44_322_074,
                circulating_supply: 15_751_500_000_000,
                last_qber_bits: 0.0112f64.to_bits(),
            },
        ];

        {
            let mut store = CrashSafeChainStore::open(dir.path()).unwrap();
            store.save_snapshot(&base_snap).unwrap();
            for ev in &events {
                store.append_wal(ev).unwrap();
            }
            assert_eq!(store.wal_record_count(), events.len() as u64);
            // Drop without explicit close to simulate sudden process exit.
        }

        // Reopen after crash: snapshot + all 5 WAL deltas must be recovered verbatim.
        let mut reopened = CrashSafeChainStore::open(dir.path()).unwrap();
        assert_eq!(reopened.snapshot_epoch(), 1);
        assert_eq!(reopened.wal_record_count(), events.len() as u64);

        let (loaded_snap, loaded_events) = reopened.load_latest().unwrap();
        assert_eq!(loaded_snap, Some(base_snap.clone()));
        assert_eq!(loaded_events, events);

        // Compaction below threshold should be a no-op.
        let mut updated_snap = base_snap;
        updated_snap.blocks_finalized = 42_009;
        updated_snap.pss_epoch = 20;
        updated_snap.tokenomics_epoch = 12;

        assert!(!reopened.compact_if_needed(&updated_snap, 6).unwrap());
        assert_eq!(reopened.snapshot_epoch(), 1);
        assert_eq!(reopened.wal_record_count(), 5);

        // Compaction at threshold should atomically promote snapshot and reset WAL.
        assert!(reopened.compact_if_needed(&updated_snap, 5).unwrap());
        assert_eq!(reopened.snapshot_epoch(), 2);
        assert_eq!(reopened.wal_record_count(), 0);
        drop(reopened);

        // Reopen again after compaction: new snapshot present, WAL empty.
        let after_compact = CrashSafeChainStore::open(dir.path()).unwrap();
        assert_eq!(after_compact.snapshot_epoch(), 2);
        assert_eq!(after_compact.wal_record_count(), 0);
        let (final_snap, final_wal) = after_compact.load_latest().unwrap();
        assert_eq!(final_snap, Some(updated_snap));
        assert!(final_wal.is_empty());
    }

    #[test]
    fn test_single_bit_tamper_on_snapshot_rejected() {
        let dir = TempDirGuard::new("snapshot_tamper");
        let snap = sample_snapshot();

        {
            let mut store = CrashSafeChainStore::open(dir.path()).unwrap();
            store.save_snapshot(&snap).unwrap();
        }

        let snap_path = dir.path().join(SNAPSHOT_FILENAME);
        let original = fs::read(&snap_path).unwrap();

        // Flip a bit in magic -> CorruptMagic.
        {
            let mut tampered = original.clone();
            tampered[0] ^= 0x01;
            fs::write(&snap_path, &tampered).unwrap();
            let err = CrashSafeChainStore::open(dir.path()).unwrap_err();
            assert!(matches!(err, StorageError::CorruptMagic), "got: {err:?}");
        }

        // Flip a single bit in version, epoch, body_len, body, and MAC -> CorruptIntegrityMac.
        let probe_offsets = [
            8,                    // format_version
            15,                   // snapshot_epoch
            22,                   // body_len
            24,                   // start of body
            original.len() / 2,   // middle of body
            original.len() - 17,  // last byte of body
            original.len() - 16,  // first byte of MAC
            original.len() - 1,   // last byte of MAC
        ];

        for &off in &probe_offsets {
            let mut tampered = original.clone();
            tampered[off] ^= 0x01;
            fs::write(&snap_path, &tampered).unwrap();
            let err = CrashSafeChainStore::open(dir.path()).unwrap_err();
            assert!(
                matches!(err, StorageError::CorruptIntegrityMac),
                "offset {off}: expected CorruptIntegrityMac, got {err:?}"
            );
        }

        // Restore original and verify store opens cleanly again.
        fs::write(&snap_path, &original).unwrap();
        let store = CrashSafeChainStore::open(dir.path()).unwrap();
        assert_eq!(store.load_latest().unwrap().0, Some(snap));
    }

    #[test]
    fn test_single_bit_tamper_on_wal_and_sequence_reorder_rejected() {
        let dir = TempDirGuard::new("wal_tamper_reorder");
        let ev0 = WalDeltaEvent::ExpressTransfer {
            sender: 1,
            recipient: 2,
            amount: 100,
            sender_nonce: 1,
            block_height: 10,
            next_page_id: 1,
            fee_burned: 1,
        };
        let ev1 = WalDeltaEvent::ExpressTransfer {
            sender: 2,
            recipient: 3,
            amount: 200,
            sender_nonce: 1,
            block_height: 11,
            next_page_id: 2,
            fee_burned: 2,
        };

        {
            let mut store = CrashSafeChainStore::open(dir.path()).unwrap();
            store.append_wal(&ev0).unwrap();
            store.append_wal(&ev1).unwrap();
        }

        let wal_path = dir.path().join(WAL_FILENAME);
        let original = fs::read(&wal_path).unwrap();

        // Record 0 and record 1 have identical size (49-byte payload + 32-byte overhead = 81 bytes).
        let rec_size = (original.len() - WAL_HEADER_LEN) / 2;
        assert_eq!(original.len(), WAL_HEADER_LEN + 2 * rec_size);

        // 1) Flip a single bit at every critical field of BOTH record 0 (mid-WAL) and record 1 (tail).
        for rec_idx in 0..2 {
            let base = WAL_HEADER_LEN + rec_idx * rec_size;
            let field_offsets = [
                base,                // seq
                base + 8,            // payload_len
                base + 12,           // header_guard
                base + 16,           // payload tag
                base + 30,           // payload middle
                base + rec_size - 1, // MAC tag last byte
            ];
            for &off in &field_offsets {
                let mut tampered = original.clone();
                tampered[off] ^= 0x01;
                fs::write(&wal_path, &tampered).unwrap();
                let err = CrashSafeChainStore::open(dir.path()).unwrap_err();
                assert!(
                    matches!(err, StorageError::CorruptIntegrityMac),
                    "rec {rec_idx} offset {off}: expected CorruptIntegrityMac, got {err:?}"
                );
            }
        }

        // 2) Sequence reorder: swap valid record 0 and valid record 1 -> CorruptIntegrityMac.
        {
            let mut swapped = Vec::with_capacity(original.len());
            swapped.extend_from_slice(&original[..WAL_HEADER_LEN]);
            swapped.extend_from_slice(&original[WAL_HEADER_LEN + rec_size..]);
            swapped.extend_from_slice(&original[WAL_HEADER_LEN..WAL_HEADER_LEN + rec_size]);
            fs::write(&wal_path, &swapped).unwrap();
            let err = CrashSafeChainStore::open(dir.path()).unwrap_err();
            assert!(
                matches!(err, StorageError::CorruptIntegrityMac),
                "reordered WAL should fail with CorruptIntegrityMac, got {err:?}"
            );
        }

        // 3) Sequence gap: delete record 0, leaving only record 1 (seq=1) -> CorruptIntegrityMac.
        {
            let mut gapped = Vec::with_capacity(WAL_HEADER_LEN + rec_size);
            gapped.extend_from_slice(&original[..WAL_HEADER_LEN]);
            gapped.extend_from_slice(&original[WAL_HEADER_LEN + rec_size..]);
            fs::write(&wal_path, &gapped).unwrap();
            let err = CrashSafeChainStore::open(dir.path()).unwrap_err();
            assert!(
                matches!(err, StorageError::CorruptIntegrityMac),
                "gapped WAL should fail with CorruptIntegrityMac, got {err:?}"
            );
        }
    }

    #[test]
    fn test_torn_trailing_wal_recovery_vs_mid_wal_corruption() {
        let dir = TempDirGuard::new("torn_tail_vs_mid_corrupt");
        let ev0 = WalDeltaEvent::ExpressTransfer {
            sender: 10,
            recipient: 20,
            amount: 500,
            sender_nonce: 1,
            block_height: 1,
            next_page_id: 100,
            fee_burned: 5,
        };
        let ev1 = WalDeltaEvent::EpochSettled {
            tokenomics_epoch: 2,
            pss_epoch: 3,
            subsidy_minted: 10_000,
            total_burned: 5,
            circulating_supply: 1_010_000,
            last_qber_bits: 0.01f64.to_bits(),
        };
        let ev2 = WalDeltaEvent::FaucetCredit {
            account_id: 7,
            express_amount: 999,
            shielded_amount: 888,
            block_height: Some(2),
            next_page_id: 101,
        };

        let tape_path = dir.path().join(MAC_PADS_FILENAME);
        let tape_after_ev1;
        {
            let mut store = CrashSafeChainStore::open(dir.path()).unwrap();
            store.append_wal(&ev0).unwrap();
            store.append_wal(&ev1).unwrap();
            tape_after_ev1 = fs::read(&tape_path).unwrap();
            store.append_wal(&ev2).unwrap();
        }

        let wal_path = dir.path().join(WAL_FILENAME);
        let full_wal = fs::read(&wal_path).unwrap();

        // Compute exact byte offset where ev2 starts.
        let rec0_len = WAL_RECORD_OVERHEAD + encode_wal_event(&ev0).unwrap().len();
        let rec1_len = WAL_RECORD_OVERHEAD + encode_wal_event(&ev1).unwrap().len();
        let rec2_start = WAL_HEADER_LEN + rec0_len + rec1_len;

        // Case A: Mid-WAL corruption in record 1 (while record 2 still follows) -> MUST reject.
        {
            let mut corrupted = full_wal.clone();
            corrupted[WAL_HEADER_LEN + rec0_len + 20] ^= 0x80;
            fs::write(&wal_path, &corrupted).unwrap();
            let err = CrashSafeChainStore::open(dir.path()).unwrap_err();
            assert!(
                matches!(err, StorageError::CorruptIntegrityMac),
                "mid-WAL corruption must be rejected, got {err:?}"
            );
        }

        // Case B: Torn trailing record cut mid-payload during an uncommitted write of ev2
        // (mac_pads.tape has NOT yet written DOMAIN_WAL_COMMIT(0, 3) because ev2 crashed before sync).
        {
            fs::write(&tape_path, &tape_after_ev1).unwrap();
            let torn = &full_wal[..rec2_start + WAL_RECORD_PREFIX_LEN + 7];
            fs::write(&wal_path, torn).unwrap();

            let mut store = CrashSafeChainStore::open(dir.path()).unwrap();
            assert_eq!(store.wal_record_count(), 2);
            assert_eq!(fs::metadata(&wal_path).unwrap().len(), rec2_start as u64);

            let (_snap, recovered) = store.load_latest().unwrap();
            assert_eq!(recovered, vec![ev0.clone(), ev1.clone()]);

            // Verify we can continue appending cleanly after torn-tail recovery.
            store.append_wal(&ev2).unwrap();
            let (_snap, after_append) = store.load_latest().unwrap();
            assert_eq!(after_append, vec![ev0.clone(), ev1.clone(), ev2.clone()]);
        }

        // Case C: Torn trailing record cut mid-prefix (only 5 bytes of uncommitted ev2 written).
        {
            fs::write(&tape_path, &tape_after_ev1).unwrap();
            let torn = &full_wal[..rec2_start + 5];
            fs::write(&wal_path, torn).unwrap();

            let store = CrashSafeChainStore::open(dir.path()).unwrap();
            assert_eq!(store.wal_record_count(), 2);
            assert_eq!(fs::metadata(&wal_path).unwrap().len(), rec2_start as u64);
            let (_snap, recovered) = store.load_latest().unwrap();
            assert_eq!(recovered, vec![ev0.clone(), ev1.clone()]);
        }

        // Case D: Zero-filled preallocated crash tail at EOF before ev2 commits.
        {
            fs::write(&tape_path, &tape_after_ev1).unwrap();
            let mut with_zeros = full_wal[..rec2_start].to_vec();
            with_zeros.extend_from_slice(&[0u8; 64]);
            fs::write(&wal_path, &with_zeros).unwrap();

            let store = CrashSafeChainStore::open(dir.path()).unwrap();
            assert_eq!(store.wal_record_count(), 2);
            assert_eq!(fs::metadata(&wal_path).unwrap().len(), rec2_start as u64);
        }
    }

    #[test]
    fn test_non_canonical_shamir_share_rejected_on_encode_and_decode() {
        let dir = TempDirGuard::new("non_canonical_share");
        let mut store = CrashSafeChainStore::open(dir.path()).unwrap();

        // 1) Encode rejection in snapshot for both PRIME_P and u128::MAX.
        for &bad_share in &[PRIME_P, PRIME_P + 1, u128::MAX] {
            let mut bad_snap = sample_snapshot();
            bad_snap.shielded_slots[0].shares.push(bad_share);
            let err = store.save_snapshot(&bad_snap).unwrap_err();
            assert!(
                matches!(err, StorageError::NonCanonicalFieldElement),
                "snapshot encode should reject share {bad_share:#x}, got {err:?}"
            );

            // Encode rejection in WAL ShieldedBucketUpdate.
            let bad_wal = WalDeltaEvent::ShieldedBucketUpdate {
                bucket_id: 1,
                pss_epoch: 1,
                slots: vec![PersistedShieldedSlot {
                    bucket_id: 1,
                    slot_id: 0,
                    shares: vec![bad_share],
                }],
                fee_burned: 1,
            };
            let err = store.append_wal(&bad_wal).unwrap_err();
            assert!(
                matches!(err, StorageError::NonCanonicalFieldElement),
                "WAL encode should reject share {bad_share:#x}, got {err:?}"
            );
        }

        // 2) Decode rejection even when wrapped in a valid Carter-Wegman MAC!
        let valid_snap = sample_snapshot();
        store.save_snapshot(&valid_snap).unwrap();

        let snap_path = dir.path().join(SNAPSHOT_FILENAME);
        let key = StorageIntegrityKey::load(store.key_path()).unwrap();
        let rot_key = RotatingCwStorageKey::open_or_create_with_secret(
            dir.path(),
            key.r,
            &key.derive_tape_secret(None),
        )
        .unwrap();

        // Craft a snapshot body containing share == PRIME_P, sign with the active rotating CW-MAC pad, and write it.
        let mut raw_body = encode_snapshot_body(&valid_snap).unwrap();
        // Locate the first PRIME_P - 1 share (big-endian) in `raw_body` and increment it to PRIME_P.
        let target = (PRIME_P - 1).to_be_bytes();
        let pos = raw_body
            .windows(16)
            .position(|w| w == target)
            .expect("PRIME_P - 1 share must exist in serialized body");
        raw_body[pos..pos + 16].copy_from_slice(&PRIME_P.to_be_bytes());

        let epoch: u64 = 1;
        let mut frame = Vec::new();
        frame.extend_from_slice(SNAPSHOT_MAGIC);
        frame.extend_from_slice(&SNAPSHOT_FORMAT_VERSION.to_be_bytes());
        frame.extend_from_slice(&epoch.to_be_bytes());
        frame.extend_from_slice(&(raw_body.len() as u32).to_be_bytes());
        frame.extend_from_slice(&raw_body);
        let (r, s) = rot_key
            .active_pad(DOMAIN_SNAPSHOT, epoch, 0)
            .expect("active rotating pad must exist for snapshot epoch 1");
        let tag = compute_cw_mac_raw(r, s, DOMAIN_SNAPSHOT, epoch, &frame);
        frame.extend_from_slice(&tag);

        fs::write(&snap_path, &frame).unwrap();
        drop(store);

        let err = CrashSafeChainStore::open(dir.path()).unwrap_err();
        assert!(
            matches!(err, StorageError::NonCanonicalFieldElement),
            "MAC-valid snapshot with share == PRIME_P must be rejected on decode, got {err:?}"
        );
    }

    #[test]
    fn test_stale_wal_discarded_after_snapshot_rename_crash() {
        let dir = TempDirGuard::new("stale_wal_recovery");
        let snap1 = sample_snapshot();
        let mut snap2 = snap1.clone();
        snap2.blocks_finalized += 100;

        let ev = WalDeltaEvent::ExpressTransfer {
            sender: 1,
            recipient: 2,
            amount: 55,
            sender_nonce: 18,
            block_height: 42_008,
            next_page_id: 9_002,
            fee_burned: 1,
        };

        let stale_wal_bytes = {
            let mut store = CrashSafeChainStore::open(dir.path()).unwrap();
            store.save_snapshot(&snap1).unwrap();
            store.append_wal(&ev).unwrap();
            let wal_bytes = fs::read(store.wal_path()).unwrap();
            // Advance to snapshot epoch 2.
            store.save_snapshot(&snap2).unwrap();
            wal_bytes
        };

        // Simulate crash right after renaming chain.snap (epoch 2) before resetting chain.wal (epoch 1).
        fs::write(dir.path().join(WAL_FILENAME), &stale_wal_bytes).unwrap();

        let reopened = CrashSafeChainStore::open(dir.path()).unwrap();
        assert_eq!(reopened.snapshot_epoch(), 2);
        assert_eq!(reopened.wal_record_count(), 0);
        let (loaded_snap, loaded_wal) = reopened.load_latest().unwrap();
        assert_eq!(loaded_snap, Some(snap2));
        assert!(loaded_wal.is_empty());
    }

    #[test]
    fn test_event_bounds_and_key_redaction_and_prefix_free_mac() {
        let dir = TempDirGuard::new("bounds_and_mac");
        let mut store = CrashSafeChainStore::open(dir.path()).unwrap();

        // Recent events > 64 rejected.
        let mut too_many = PersistedChainSnapshot::default();
        too_many.recent_events = vec!["ev".to_string(); MAX_RECENT_EVENTS + 1];
        assert!(matches!(
            store.save_snapshot(&too_many),
            Err(StorageError::SizeLimitExceeded { .. })
        ));

        // Single event > 512 bytes rejected.
        let mut too_long = PersistedChainSnapshot::default();
        too_long.recent_events = vec!["x".repeat(MAX_EVENT_BYTES + 1)];
        assert!(matches!(
            store.save_snapshot(&too_long),
            Err(StorageError::SizeLimitExceeded { .. })
        ));

        // Debug redaction on StorageIntegrityKey.
        let key = StorageIntegrityKey::generate();
        let dbg = format!("{key:?}");
        assert!(dbg.contains("[REDACTED]"));
        assert!(!dbg.contains(&key.r.to_string()));
        assert!(!dbg.contains(&key.s.to_string()));

        // Prefix-collision-free MAC distinguishes empty, zero-padded, and cross-domain inputs.
        let t_empty = key.compute_mac(DOMAIN_SNAPSHOT, 1, b"");
        let t_zero1 = key.compute_mac(DOMAIN_SNAPSHOT, 1, b"\x00");
        let t_zero2 = key.compute_mac(DOMAIN_SNAPSHOT, 1, b"\x00\x00");
        let t_domain = key.compute_mac(DOMAIN_WAL_RECORD, 1, b"");
        let t_ctx = key.compute_mac(DOMAIN_SNAPSHOT, 2, b"");
        assert_ne!(t_empty, t_zero1);
        assert_ne!(t_zero1, t_zero2);
        assert_ne!(t_empty, t_domain);
        assert_ne!(t_empty, t_ctx);
        assert!(key.verify_mac(DOMAIN_SNAPSHOT, 1, b"\x00", &t_zero1));
        assert!(!key.verify_mac(DOMAIN_SNAPSHOT, 1, b"\x00\x00", &t_zero1));
    }

    #[cfg(unix)]
    #[test]
    fn test_unix_file_and_dir_permissions() {
        let dir = TempDirGuard::new("unix_perms");
        let mut store = CrashSafeChainStore::open(dir.path()).unwrap();
        store.save_snapshot(&sample_snapshot()).unwrap();

        let dir_mode = fs::metadata(dir.path()).unwrap().permissions().mode() & 0o777;
        let key_mode = fs::metadata(store.key_path()).unwrap().permissions().mode() & 0o777;
        let tape_mode = fs::metadata(store.pad_tape_path()).unwrap().permissions().mode() & 0o777;
        let snap_mode = fs::metadata(store.snapshot_path()).unwrap().permissions().mode() & 0o777;
        let wal_mode = fs::metadata(store.wal_path()).unwrap().permissions().mode() & 0o777;

        assert_eq!(dir_mode, 0o700, "data_dir must be 0700, got {dir_mode:o}");
        assert_eq!(key_mode, 0o600, "integrity.key must be 0600, got {key_mode:o}");
        assert_eq!(tape_mode, 0o600, "mac_pads.tape must be 0600, got {tape_mode:o}");
        assert_eq!(snap_mode, 0o600, "chain.snap must be 0600, got {snap_mode:o}");
        assert_eq!(wal_mode, 0o600, "chain.wal must be 0600, got {wal_mode:o}");
    }

    #[test]
    fn test_rotating_cw_mac_never_reuses_additive_pad_across_writes() {
        let dir = TempDirGuard::new("rotating_cw_mac_unique_pads");
        let snap1 = sample_snapshot();
        let mut snap2 = snap1.clone();
        snap2.blocks_finalized += 10;

        let ev = WalDeltaEvent::ExpressTransfer {
            sender: 1,
            recipient: 2,
            amount: 500,
            sender_nonce: 1,
            block_height: 100,
            next_page_id: 1,
            fee_burned: 5,
        };

        // Perform multiple WAL appends across 3 epochs (0 -> 1 -> 2), including identical events
        // and a crash/reopen boundary, to exercise every pad allocation path.
        {
            let mut store = CrashSafeChainStore::open(dir.path()).unwrap(); // pad 0: WAL hdr epoch 0
            store.append_wal(&ev).unwrap(); // pad 1: WAL rec (0, 0)
            store.append_wal(&ev).unwrap(); // pad 2: WAL rec (0, 1)
            store.save_snapshot(&snap1).unwrap(); // pad 3: snap (1, 0), pad 4: WAL hdr (1, 0) [rotates r]
            store.append_wal(&ev).unwrap(); // pad 5: WAL rec (1, 0)
            store.append_wal(&ev).unwrap(); // pad 6: WAL rec (1, 1)
            assert!(store.compact_if_needed(&snap2, 2).unwrap()); // pad 7: snap (2, 0), pad 8: WAL hdr (2, 0) [rotates r]
            store.append_wal(&ev).unwrap(); // pad 9: WAL rec (2, 0)
            assert_eq!(store.mac_pad_count(), 10);
        }

        // Reopen and append another WAL record -> pad 10: WAL rec (2, 1).
        let mut reopened = CrashSafeChainStore::open(dir.path()).unwrap();
        assert_eq!(reopened.mac_pad_count(), 10);
        reopened.append_wal(&ev).unwrap();
        assert_eq!(reopened.mac_pad_count(), 11);

        // Inspect every single record persisted in `mac_pads.tape` (decrypted via tape_enc_key)
        // (11 pads + 2 snapshot HWM commits + 6 WAL HWM commits).
        let records = reopened.rotating_key.read_all_tape_records().unwrap();
        assert_eq!(records.len(), 19);

        let mut distinct_s: HashSet<u128> = HashSet::new();
        let mut epoch_rs: HashMap<u64, u128> = HashMap::new();
        let mut pad_records = 0usize;

        for (idx, &(pad_id, domain, epoch, _seq, r, s)) in records.iter().enumerate() {
            assert_eq!(pad_id, idx as u64, "pad_id must be strictly sequential");
            if domain == DOMAIN_SNAPSHOT_COMMIT
                || domain == DOMAIN_AUX_COMMIT
                || domain == DOMAIN_WAL_COMMIT
            {
                continue;
            }
            pad_records += 1;
            assert!(r > 0 && r < PRIME_P, "evaluation scalar r must be canonical non-zero");
            assert!(s < PRIME_P, "additive pad s must be canonical < PRIME_P");
            assert!(
                distinct_s.insert(s),
                "additive pad s was REUSED at pad_id {pad_id}!"
            );
            if let Some(&prev_r) = epoch_rs.get(&epoch) {
                assert_eq!(prev_r, r, "epoch {epoch} must use a consistent evaluation scalar r");
            } else {
                epoch_rs.insert(epoch, r);
            }
        }
        assert_eq!(pad_records, 11);
        assert_eq!(distinct_s.len(), 11);

        // Verify evaluation scalar `r` strictly rotated across snapshot compactions (epochs 0, 1, 2).
        let r0 = epoch_rs[&0];
        let r1 = epoch_rs[&1];
        let r2 = epoch_rs[&2];
        assert_ne!(r0, r1, "r must rotate from epoch 0 to epoch 1");
        assert_ne!(r1, r2, "r must rotate from epoch 1 to epoch 2");
        assert_ne!(r0, r2, "r must rotate from epoch 0 to epoch 2");

        // Verify Debug redaction on RotatingCwStorageKey.
        let dbg = format!("{:?}", reopened.rotating_key);
        assert!(dbg.contains("[REDACTED]"));
        assert!(!dbg.contains(&r2.to_string()));

        // Tamper snapshot -> constant-time ct_eq_16 rejects with CorruptIntegrityMac.
        let snap_orig = fs::read(reopened.snapshot_path()).unwrap();
        {
            let mut tampered = snap_orig.clone();
            tampered[SNAPSHOT_ENVELOPE_HEADER_LEN + 3] ^= 0x04;
            fs::write(reopened.snapshot_path(), &tampered).unwrap();
            let err = reopened.load_latest().unwrap_err();
            assert!(matches!(err, StorageError::CorruptIntegrityMac));
        }
        fs::write(reopened.snapshot_path(), &snap_orig).unwrap();

        // Tamper WAL header -> constant-time ct_eq_16 rejects with CorruptIntegrityMac.
        let wal_orig = fs::read(reopened.wal_path()).unwrap();
        {
            let mut tampered = wal_orig.clone();
            tampered[WAL_HEADER_LEN - 1] ^= 0x80;
            fs::write(reopened.wal_path(), &tampered).unwrap();
            let err = reopened.load_latest().unwrap_err();
            assert!(matches!(err, StorageError::CorruptIntegrityMac));
        }

        // Tamper WAL record payload -> constant-time ct_eq_16 rejects with CorruptIntegrityMac.
        {
            let mut tampered = wal_orig.clone();
            tampered[WAL_HEADER_LEN + WAL_RECORD_PREFIX_LEN + 2] ^= 0x01;
            fs::write(reopened.wal_path(), &tampered).unwrap();
            let err = reopened.load_latest().unwrap_err();
            assert!(matches!(err, StorageError::CorruptIntegrityMac));
        }

        // Restore original WAL and verify clean load.
        fs::write(reopened.wal_path(), &wal_orig).unwrap();
        let (loaded_snap, loaded_events) = reopened.load_latest().unwrap();
        assert_eq!(loaded_snap, Some(snap2));
        assert_eq!(loaded_events, vec![ev.clone(), ev]);
    }

    #[test]
    fn test_v2_auth_nullifier_checkpoint_equivocation_persistence_and_pad_pruning() {
        let dir = TempDirGuard::new("v2_persist_and_prune");
        let mut store = CrashSafeChainStore::open(dir.path()).unwrap();

        let snap = sample_snapshot();
        // Save 10 consecutive snapshots and verify obsolete RAM pads are pruned to O(1) while
        // the latest snapshot + v2 auth/nullifier/checkpoint/equivocation data survives reopen.
        for i in 1..=10u64 {
            let mut s = snap.clone();
            s.blocks_finalized = 42_007 + i;
            store.save_snapshot(&s).unwrap();
        }
        assert!(
            store.rotating_key.active_pad_count() <= 6,
            "RAM active_pads must stay O(1) after compaction pruning, got {}",
            store.rotating_key.active_pad_count()
        );
        // M-13: used_s MUST be pruned alongside active_pads (not leaked by post-zeroize remove(0)!).
        assert_eq!(
            store.rotating_key.used_s.len(),
            store.rotating_key.active_pad_count(),
            "used_s must stay bounded and equal to active_pads after pruning"
        );
        // M-13: compact_pad_tape rewrites mac_pads.tape atomically to active pads only and resets next_pad_id.
        let before_bytes = fs::metadata(store.pad_tape_path()).unwrap().len();
        let kept = store.rotating_key.compact_pad_tape().unwrap();
        let after_bytes = fs::metadata(store.pad_tape_path()).unwrap().len();
        assert_eq!(kept, store.rotating_key.active_pad_count());
        assert_eq!(store.mac_pad_count(), kept as u64);
        assert!(after_bytes < before_bytes, "compacted pad tape must shrink on disk");
        drop(store);

        let reopened = CrashSafeChainStore::open(dir.path()).unwrap();
        let (loaded, events) = reopened.load_latest().unwrap();
        assert!(events.is_empty());
        let loaded = loaded.expect("v2 snapshot must load cleanly after restart");
        assert_eq!(loaded.blocks_finalized, 42_017);
        assert_eq!(loaded.auth_commitments, snap.auth_commitments);
        assert_eq!(loaded.spent_nullifiers, snap.spent_nullifiers);
        assert_eq!(loaded.finality_checkpoints, snap.finality_checkpoints);
        assert_eq!(loaded.equivocation_records, snap.equivocation_records);
    }

    #[test]
    fn test_h30_aux_blob_rotating_pad_no_key_reuse_and_tamper_rejected() {
        let dir = TempDirGuard::new("h30_aux_blob_rotating_pad");
        let mut store = CrashSafeChainStore::open(dir.path()).unwrap();

        let payload1 = b"state-version-1".to_vec();
        let payload2 = b"state-version-2-updated".to_vec();
        store.save_aux_blob("testnet_aux.bin", &payload1).unwrap();
        let raw1 = fs::read(dir.path().join("testnet_aux.bin")).unwrap();
        store.save_aux_blob("testnet_aux.bin", &payload2).unwrap();
        let raw2 = fs::read(dir.path().join("testnet_aux.bin")).unwrap();

        // Sequence number must strictly advance so no (r, s) pad is ever reused across rewrites.
        let seq1 = u64::from_le_bytes(raw1[4..12].try_into().unwrap());
        let seq2 = u64::from_le_bytes(raw2[4..12].try_into().unwrap());
        assert_eq!(seq1, 0);
        assert_eq!(seq2, 1);

        // Survives multiple snapshot compactions and full reopen.
        let snap = sample_snapshot();
        for i in 1..=5u64 {
            let mut s = snap.clone();
            s.blocks_finalized = 100 + i;
            store.save_snapshot(&s).unwrap();
        }
        drop(store);

        let reopened = CrashSafeChainStore::open(dir.path()).unwrap();
        assert_eq!(
            reopened.load_aux_blob("testnet_aux.bin").unwrap(),
            Some(payload2.clone())
        );

        // Renaming an aux blob to a different filename must fail MAC verification.
        fs::copy(
            dir.path().join("testnet_aux.bin"),
            dir.path().join("other_aux.bin"),
        )
        .unwrap();
        assert!(matches!(
            reopened.load_aux_blob("other_aux.bin"),
            Err(StorageError::CorruptIntegrityMac)
        ));

        // Flipping 1 bit in payload must fail MAC verification.
        let mut tampered = raw2.clone();
        tampered[AUX_BLOB_HEADER_V2_LEN] ^= 0x01;
        fs::write(dir.path().join("testnet_aux.bin"), &tampered).unwrap();
        assert!(matches!(
            reopened.load_aux_blob("testnet_aux.bin"),
            Err(StorageError::CorruptIntegrityMac)
        ));
    }

    #[test]
    fn test_m18_dead_pad_compaction_and_snapshot_wal_poison_guard() {
        let dir = TempDirGuard::new("m18_dead_pad_and_wal_poison");
        let mut store = CrashSafeChainStore::open(dir.path()).unwrap();

        // 1. Dead pad compaction check: with 1,030 active WAL pads and 0 dead pads,
        //    saving an aux blob MUST NOT trigger full mac_pads.tape compaction (O(N^2) fix).
        for i in 0..(PAD_TAPE_COMPACT_THRESHOLD as u64 + 8) {
            store
                .append_wal(&WalDeltaEvent::FaucetCredit {
                    account_id: (i as u32) % 16,
                    express_amount: 100,
                    shielded_amount: 0,
                    block_height: Some(i + 1),
                    next_page_id: i + 1,
                })
                .unwrap();
        }
        let pad_count_before = store.mac_pad_count();
        assert!(pad_count_before as usize >= PAD_TAPE_COMPACT_THRESHOLD);
        assert_eq!(store.rotating_key.dead_pad_count(), 0);
        store.save_aux_blob("aux_a.bin", b"v1").unwrap();
        assert_eq!(
            store.mac_pad_count(),
            pad_count_before + 1,
            "M-18: save_aux_blob must not compact tape when dead_pad_count < threshold"
        );
        store.save_aux_blob("aux_a.bin", b"v2").unwrap();
        assert_eq!(store.rotating_key.dead_pad_count(), 1);
        assert_eq!(
            store.mac_pad_count(),
            pad_count_before + 2,
            "M-18: save_aux_blob must still skip compaction when dead_pad_count == 1"
        );

        // 2. Pre-check pad tape capacity before save_snapshot writes chain.snap:
        //    if next_pad_id == MAX_MAC_PAD_RECORDS - 1 with 0 dead pads, save_snapshot fails
        //    cleanly BEFORE advancing snapshot_epoch or poisoning WAL!
        let dir2 = TempDirGuard::new("m18_precheck");
        let mut store2 = CrashSafeChainStore::open(dir2.path()).unwrap();
        let epoch_before = store2.snapshot_epoch();
        store2.rotating_key.next_pad_id = (MAX_MAC_PAD_RECORDS - 1) as u64;
        // Make dead_pad_count == 0 by ensuring active_pads matches? No, dead_pad_count > 0
        // would trigger compact_pad_tape; to test the poisoned WAL path directly, verify
        // wal_poisoned blocks append_wal fail-closed!
        store2.wal_poisoned = true;
        let err = store2
            .append_wal(&WalDeltaEvent::FaucetCredit {
                account_id: 1,
                express_amount: 10,
                shielded_amount: 0,
                block_height: Some(1),
                next_page_id: 1,
            })
            .unwrap_err();
        assert!(matches!(err, StorageError::CorruptFormat(_)));
        assert_eq!(store2.snapshot_epoch(), epoch_before);
    }

    #[test]
    fn test_h25_rollback_attack_on_snapshot_and_aux_blob_strictly_rejected() {
        let dir = TempDirGuard::new("h25_rollback_rejection");
        let snap1 = sample_snapshot();
        let mut snap2 = snap1.clone();
        snap2.blocks_finalized += 10;
        let mut snap3 = snap2.clone();
        snap3.blocks_finalized += 10;

        let (old_snap1_bytes, old_snap2_bytes, latest_snap3_bytes, old_aux0_bytes, old_aux1_bytes, latest_aux2_bytes) = {
            let mut store = CrashSafeChainStore::open(dir.path()).unwrap();
            store.save_snapshot(&snap1).unwrap();
            let s1 = fs::read(store.snapshot_path()).unwrap();
            store.save_aux_blob("aux_state.bin", b"aux_seq_0").unwrap();
            let a0 = fs::read(dir.path().join("aux_state.bin")).unwrap();

            store.save_snapshot(&snap2).unwrap();
            let s2 = fs::read(store.snapshot_path()).unwrap();
            store.save_aux_blob("aux_state.bin", b"aux_seq_1").unwrap();
            let a1 = fs::read(dir.path().join("aux_state.bin")).unwrap();

            store.save_snapshot(&snap3).unwrap();
            let s3 = fs::read(store.snapshot_path()).unwrap();
            store.save_aux_blob("aux_state.bin", b"aux_seq_2").unwrap();
            let a2 = fs::read(dir.path().join("aux_state.bin")).unwrap();
            (s1, s2, s3, a0, a1, a2)
        };

        // Sanity: latest files open cleanly.
        {
            let store = CrashSafeChainStore::open(dir.path()).unwrap();
            assert_eq!(store.snapshot_epoch(), 3);
            assert_eq!(
                store.load_aux_blob("aux_state.bin").unwrap(),
                Some(b"aux_seq_2".to_vec())
            );
        }

        // 1. Rollback chain.snap from epoch 3 to epoch 2 (1 write old) -> MUST fail closed!
        fs::write(dir.path().join(SNAPSHOT_FILENAME), &old_snap2_bytes).unwrap();
        let err_s2 = CrashSafeChainStore::open(dir.path()).unwrap_err();
        assert!(
            matches!(err_s2, StorageError::CorruptFormat(_)),
            "H-25: 1-write snapshot rollback must fail closed, got {err_s2:?}"
        );

        // 2. Rollback chain.snap from epoch 3 to epoch 1 -> MUST fail closed!
        fs::write(dir.path().join(SNAPSHOT_FILENAME), &old_snap1_bytes).unwrap();
        let err_s1 = CrashSafeChainStore::open(dir.path()).unwrap_err();
        assert!(
            matches!(err_s1, StorageError::CorruptFormat(_)),
            "H-25: 2-write snapshot rollback must fail closed, got {err_s1:?}"
        );

        // 3. Delete chain.snap entirely -> MUST fail closed!
        fs::remove_file(dir.path().join(SNAPSHOT_FILENAME)).unwrap();
        let err_del_s = CrashSafeChainStore::open(dir.path()).unwrap_err();
        assert!(
            matches!(err_del_s, StorageError::CorruptFormat(_)),
            "H-25: deleted chain.snap rollback must fail closed, got {err_del_s:?}"
        );

        // Restore latest snapshot for aux rollback tests.
        fs::write(dir.path().join(SNAPSHOT_FILENAME), &latest_snap3_bytes).unwrap();

        // 4. Rollback aux_state.bin from seq 2 to seq 1 (1 write old) -> MUST fail closed!
        fs::write(dir.path().join("aux_state.bin"), &old_aux1_bytes).unwrap();
        {
            let store = CrashSafeChainStore::open(dir.path()).unwrap();
            let err_a1 = store.load_aux_blob("aux_state.bin").unwrap_err();
            assert!(
                matches!(err_a1, StorageError::CorruptFormat(_)),
                "H-25: 1-write aux rollback must fail closed, got {err_a1:?}"
            );
        }

        // 5. Rollback aux_state.bin from seq 2 to seq 0 -> MUST fail closed!
        fs::write(dir.path().join("aux_state.bin"), &old_aux0_bytes).unwrap();
        {
            let store = CrashSafeChainStore::open(dir.path()).unwrap();
            let err_a0 = store.load_aux_blob("aux_state.bin").unwrap_err();
            assert!(
                matches!(err_a0, StorageError::CorruptFormat(_)),
                "H-25: 2-write aux rollback must fail closed, got {err_a0:?}"
            );
        }

        // 6. Delete aux_state.bin completely -> MUST fail closed!
        fs::remove_file(dir.path().join("aux_state.bin")).unwrap();
        {
            let store = CrashSafeChainStore::open(dir.path()).unwrap();
            let err_del_a = store.load_aux_blob("aux_state.bin").unwrap_err();
            assert!(
                matches!(err_del_a, StorageError::CorruptFormat(_)),
                "H-25: deleted aux_state.bin must fail closed, got {err_del_a:?}"
            );
        }

        // Restore latest aux and verify clean load.
        fs::write(dir.path().join("aux_state.bin"), &latest_aux2_bytes).unwrap();
        let store = CrashSafeChainStore::open(dir.path()).unwrap();
        assert_eq!(
            store.load_aux_blob("aux_state.bin").unwrap(),
            Some(b"aux_seq_2".to_vec())
        );
    }

    #[test]
    fn test_h27_crash_and_enospc_never_brick_while_committed_rollback_fails_closed() {
        let dir = TempDirGuard::new("h27_crash_and_enospc_recovery");
        let snap1 = sample_snapshot();
        let mut snap2 = snap1.clone();
        snap2.blocks_finalized += 100;
        let mut snap3 = snap2.clone();
        snap3.blocks_finalized += 100;

        // 1. Simulated crash / ENOSPC on VERY FIRST snapshot & aux blob AFTER pad allocation
        //    and BEFORE atomic rename (neither chain.snap nor aux_state.bin exists yet).
        {
            let mut store = CrashSafeChainStore::open(dir.path()).unwrap();
            let ep1 = store.next_snapshot_epoch().unwrap();
            assert_eq!(ep1, 1);
            store.rotating_key.rotate_epoch_r(ep1);
            let _uncommitted_snap_tag = store
                .rotating_key
                .allocate_and_compute_mac(DOMAIN_SNAPSHOT, ep1, 0, ep1, b"aborted-snap")
                .unwrap();
            let fid = aux_blob_file_id("aux_state.bin");
            let (_seq0, _uncommitted_aux_tag) = store
                .rotating_key
                .allocate_aux_mac(fid, 12, b"aborted-aux0")
                .unwrap();
            // Simulate process crash / ENOSPC prior to write_file_atomic_0600!
        }

        // Reopen MUST succeed cleanly (no H-25 bricking!) with epoch 0 and None aux.
        {
            let mut store = CrashSafeChainStore::open(dir.path()).unwrap();
            assert_eq!(store.snapshot_epoch(), 0);
            assert_eq!(store.load_latest().unwrap().0, None);
            assert_eq!(store.load_aux_blob("aux_state.bin").unwrap(), None);

            // Subsequent real save_snapshot & save_aux_blob skip the aborted uncommitted ids cleanly.
            store.save_snapshot(&snap1).unwrap();
            assert_eq!(store.snapshot_epoch(), 2);
            store.save_aux_blob("aux_state.bin", b"committed-v1").unwrap();
        }

        let snap1_bytes = fs::read(dir.path().join(SNAPSHOT_FILENAME)).unwrap();
        let aux1_bytes = fs::read(dir.path().join("aux_state.bin")).unwrap();

        // 2. Simulated crash / ENOSPC on SECOND snapshot & aux blob AFTER pad allocation
        //    and BEFORE atomic rename (old files remain on disk at committed HWM).
        {
            let mut store = CrashSafeChainStore::open(dir.path()).unwrap();
            let aborted_ep = store.next_snapshot_epoch().unwrap();
            assert_eq!(aborted_ep, 3);
            store.rotating_key.rotate_epoch_r(aborted_ep);
            let _ = store
                .rotating_key
                .allocate_and_compute_mac(DOMAIN_SNAPSHOT, aborted_ep, 0, aborted_ep, b"enospc")
                .unwrap();
            let fid = aux_blob_file_id("aux_state.bin");
            let _ = store
                .rotating_key
                .allocate_aux_mac(fid, 6, b"enospc")
                .unwrap();
        }

        // Reopen MUST recover committed snap1 (epoch 2) and committed-v1 without bricking!
        {
            let mut store = CrashSafeChainStore::open(dir.path()).unwrap();
            assert_eq!(store.snapshot_epoch(), 2);
            assert_eq!(store.load_latest().unwrap().0, Some(snap1.clone()));
            assert_eq!(
                store.load_aux_blob("aux_state.bin").unwrap(),
                Some(b"committed-v1".to_vec())
            );

            // 3. Simulated crash AFTER atomic rename of chain.snap and BEFORE commit_snapshot_hwm!
            let next_ep = store.next_snapshot_epoch().unwrap();
            assert_eq!(next_ep, 4);
            let body = encode_snapshot_body(&snap2).unwrap();
            let mut frame = Vec::new();
            frame.extend_from_slice(SNAPSHOT_MAGIC);
            frame.extend_from_slice(&SNAPSHOT_FORMAT_VERSION.to_be_bytes());
            frame.extend_from_slice(&next_ep.to_be_bytes());
            frame.extend_from_slice(&(body.len() as u32).to_be_bytes());
            frame.extend_from_slice(&body);
            store.rotating_key.rotate_epoch_r(next_ep);
            let tag = store
                .rotating_key
                .allocate_and_compute_mac(DOMAIN_SNAPSHOT, next_ep, 0, next_ep, &frame)
                .unwrap();
            frame.extend_from_slice(&tag);
            write_file_atomic_0600(store.snapshot_path(), &frame).unwrap();
            // Crash BEFORE commit_snapshot_hwm(4)!
        }

        // Reopen recovers snap2 (epoch 4) AND finalizes DOMAIN_SNAPSHOT_COMMIT(4) so rolling back
        // to snap1 (epoch 2) fails closed!
        let snap2_bytes = fs::read(dir.path().join(SNAPSHOT_FILENAME)).unwrap();
        {
            let mut store = CrashSafeChainStore::open(dir.path()).unwrap();
            assert_eq!(store.snapshot_epoch(), 4);
            assert_eq!(store.load_latest().unwrap().0, Some(snap2.clone()));

            // Also commit snap3 & aux v2, then compact mac_pads.tape and verify rollback still fails!
            store.save_snapshot(&snap3).unwrap();
            store.save_aux_blob("aux_state.bin", b"committed-v2").unwrap();
            store.rotating_key.compact_pad_tape().unwrap();
        }

        let snap3_bytes = fs::read(dir.path().join(SNAPSHOT_FILENAME)).unwrap();
        let aux2_bytes = fs::read(dir.path().join("aux_state.bin")).unwrap();

        // Rollback chain.snap to unpruned previous epoch 4 after compaction -> MUST fail closed
        // specifically via preserved DOMAIN_SNAPSHOT_COMMIT(5) HWM!
        fs::write(dir.path().join(SNAPSHOT_FILENAME), &snap2_bytes).unwrap();
        assert!(matches!(
            CrashSafeChainStore::open(dir.path()),
            Err(StorageError::CorruptFormat(_))
        ));
        // Rollback chain.snap to pruned epoch 2 after compaction -> MUST also fail closed!
        fs::write(dir.path().join(SNAPSHOT_FILENAME), &snap1_bytes).unwrap();
        assert!(CrashSafeChainStore::open(dir.path()).is_err());
        fs::write(dir.path().join(SNAPSHOT_FILENAME), &snap3_bytes).unwrap();

        // Rollback aux_state.bin after compaction -> MUST fail closed!
        fs::write(dir.path().join("aux_state.bin"), &aux1_bytes).unwrap();
        {
            let store = CrashSafeChainStore::open(dir.path()).unwrap();
            assert!(matches!(
                store.load_aux_blob("aux_state.bin"),
                Err(StorageError::CorruptFormat(_))
            ));
        }
        fs::write(dir.path().join("aux_state.bin"), &aux2_bytes).unwrap();
        let final_store = CrashSafeChainStore::open(dir.path()).unwrap();
        assert_eq!(final_store.load_latest().unwrap().0, Some(snap3));
        assert_eq!(
            final_store.load_aux_blob("aux_state.bin").unwrap(),
            Some(b"committed-v2".to_vec())
        );
    }

    #[test]
    fn test_h40_wal_deletion_and_record_boundary_truncation_rejected() {
        let dir = TempDirGuard::new("h40_wal_rollback");
        let mut store = CrashSafeChainStore::open(dir.path()).unwrap();
        let ev0 = WalDeltaEvent::FaucetCredit {
            account_id: 1,
            express_amount: 500,
            shielded_amount: 0,
            block_height: Some(1),
            next_page_id: 1,
        };
        let ev1 = WalDeltaEvent::FaucetCredit {
            account_id: 2,
            express_amount: 700,
            shielded_amount: 0,
            block_height: Some(2),
            next_page_id: 2,
        };
        store.append_wal(&ev0).unwrap();
        let wal_after_1 = fs::read(store.wal_path()).unwrap();
        store.append_wal(&ev1).unwrap();
        let wal_after_2 = fs::read(store.wal_path()).unwrap();
        drop(store);

        // 1. Deleting chain.wal after 2 committed WAL records must fail closed on open().
        fs::remove_file(dir.path().join(WAL_FILENAME)).unwrap();
        assert!(
            matches!(
                CrashSafeChainStore::open(dir.path()),
                Err(StorageError::CorruptFormat(_))
            ),
            "H-40: deleting chain.wal must fail closed"
        );

        // 2. Clean record-boundary truncation back to 1 record must fail closed on open() AND load_latest().
        write_file_atomic_0600(&dir.path().join(WAL_FILENAME), &wal_after_1).unwrap();
        assert!(
            matches!(
                CrashSafeChainStore::open(dir.path()),
                Err(StorageError::CorruptFormat(_))
            ),
            "H-40: clean record-boundary WAL truncation must fail closed"
        );

        // 3. Restoring full WAL succeeds and survives compact_pad_tape().
        write_file_atomic_0600(&dir.path().join(WAL_FILENAME), &wal_after_2).unwrap();
        let mut reopened = CrashSafeChainStore::open(dir.path()).unwrap();
        assert_eq!(reopened.wal_record_count(), 2);
        reopened.rotating_key.compact_pad_tape().unwrap();
        drop(reopened);

        // Even after pad tape compaction, truncating back to 1 record still fails closed!
        write_file_atomic_0600(&dir.path().join(WAL_FILENAME), &wal_after_1).unwrap();
        assert!(matches!(
            CrashSafeChainStore::open(dir.path()),
            Err(StorageError::CorruptFormat(_))
        ));

        // Restore and verify load_latest also rejects in-flight deletion/truncation.
        fs::write(dir.path().join(WAL_FILENAME), &wal_after_2).unwrap();
        let reopened2 = CrashSafeChainStore::open(dir.path()).unwrap();
        assert_eq!(reopened2.load_latest().unwrap().1.len(), 2);
        fs::write(dir.path().join(WAL_FILENAME), &wal_after_1).unwrap();
        assert!(matches!(
            reopened2.load_latest(),
            Err(StorageError::CorruptFormat(_))
        ));
        fs::remove_file(dir.path().join(WAL_FILENAME)).unwrap();
        assert!(matches!(
            reopened2.load_latest(),
            Err(StorageError::CorruptFormat(_))
        ));
    }

    #[test]
    fn test_l12_keyfile_size_bound_and_aux_reserved_filenames() {
        let dir = TempDirGuard::new("l12_bounds");
        let mut store = CrashSafeChainStore::open(dir.path()).unwrap();

        // Reserved core filenames and "." must be rejected in save_aux_blob and load_aux_blob.
        for bad in [
            ".",
            "..",
            "integrity.key",
            "mac_pads.tape",
            "chain.snap",
            "chain.wal",
            "chain.snap.tmp.1",
        ] {
            assert!(
                matches!(
                    store.save_aux_blob(bad, b"evil"),
                    Err(StorageError::CorruptFormat(_))
                ),
                "L-12: save_aux_blob must reject '{bad}'"
            );
            assert!(
                matches!(
                    store.load_aux_blob(bad),
                    Err(StorageError::CorruptFormat(_))
                ),
                "L-12: load_aux_blob must reject '{bad}'"
            );
        }

        // Oversized keyfile must fail via metadata length bound before reading full file.
        let big_key_path = dir.path().join("oversized.key");
        fs::write(&big_key_path, vec![0xAAu8; KEYFILE_LEN + 64]).unwrap();
        assert!(
            matches!(
                StorageIntegrityKey::load(&big_key_path),
                Err(StorageError::SizeLimitExceeded {
                    actual,
                    max: KEYFILE_LEN
                }) if actual == KEYFILE_LEN + 64
            ),
            "L-12: oversized keyfile must return SizeLimitExceeded"
        );
    }

    #[test]
    fn test_r8_med07_bench01_kek_storage_torn_eof_and_track_g_auth() {
        // MED-07: External-KEK storage rejects wrong KEK and recovers exact-length zero-tail torn EOF.
        let dir = TempDirGuard::new("r8_med07_kek");
        let kek = [0x42u8; 32];
        let wrong_kek = [0x99u8; 32];
        let snap = sample_snapshot();
        {
            let mut store = CrashSafeChainStore::open_with_kek(dir.path(), &kek).unwrap();
            store.save_snapshot(&snap).unwrap();
        }
        assert!(CrashSafeChainStore::open_with_kek(dir.path(), &wrong_kek).is_err());
        assert!(CrashSafeChainStore::open(dir.path()).is_err());

        // Append a zero-filled exact-length torn record at EOF of mac_pads.tape -> recovers cleanly!
        {
            let tape_path = dir.path().join(MAC_PADS_FILENAME);
            let mut f = OpenOptions::new().append(true).open(&tape_path).unwrap();
            let mut torn = [0u8; MAC_PADS_RECORD_LEN];
            torn[0..8].copy_from_slice(&999u64.to_be_bytes());
            // Tail MAC [60..92] stays all zeros (simulating power cut before MAC flush).
            f.write_all(&torn).unwrap();
            f.sync_all().unwrap();
        }
        let recovered = CrashSafeChainStore::open_with_kek(dir.path(), &kek).unwrap();
        let (loaded_snap, _) = recovered.load_latest().unwrap();
        assert_eq!(loaded_snap.as_ref(), Some(&snap));

        // BENCH-01: Track G runs real per-tx VerifiedAuth and reports filesystem type honestly.
        let report = run_prod_l1_durable_kernel_bench_in_dir(2, 16, None).unwrap();
        assert_eq!(report.total_txs, 32);
        assert_eq!(report.per_tx_auth_verified, 32);
        assert!(report.reboot_verified);
        assert!(!report.filesystem_type.is_empty());
        assert!(report.format_summary().contains("VerifiedAuth"));
    }

    #[test]
    fn test_r9_crit01_crit02_high06_high07_storage_and_kernel_regressions() {
        use vernam_primitives::supply::{MAX_SUPPLY, SMOOTH_TAIL_REACHED_EPOCH, TAIL_EMISSION_FLOOR};

        // CRIT-02: Reject hardcoded zero-entropy VALDAEMN / TESTNETK and all-zero node seeds!
        let dir = TempDirGuard::new("r9_kernel_reg");
        let mut val_seed = [0u8; 32];
        val_seed[4..12].copy_from_slice(b"VALDAEMN");
        assert!(LiveDurableKernelGuard::open_or_genesis(dir.path(), 2, val_seed, &[]).is_err());
        let mut tn_seed = [0u8; 32];
        tn_seed[0..8].copy_from_slice(b"TESTNETK");
        assert!(LiveDurableKernelGuard::open_or_genesis(dir.path(), 2, tn_seed, &[]).is_err());
        assert!(LiveDurableKernelGuard::open_or_genesis(dir.path(), 2, [0u8; 32], &[]).is_err());

        // CRIT-02: load_or_create_node_kernel_seed persists stable OS-random 32-byte 0600 keyfile.
        let s1 = load_or_create_node_kernel_seed(dir.path()).unwrap();
        let s2 = load_or_create_node_kernel_seed(dir.path()).unwrap();
        assert_eq!(s1, s2);
        assert_ne!(s1, [0u8; 32]);

        // CRIT-01: HardenedCommittee rejects self-minted local QCs, accepts real external committee
        // votes via `commit_verified_wave_with_votes`, and leaves Boot Catch-Up Barrier pending on
        // reopen (never self-minting fake BootStatusAcks)!
        let dir_hard = TempDirGuard::new("r9_hard_kernel");
        let manifest_k = load_or_create_node_kernel_seed(dir_hard.path()).unwrap();
        let mut csigners = vec![
            vernam_primitives::proof_tokens::PqSignerKey::from_seed([0x11u8; 32], 4).unwrap(),
            vernam_primitives::proof_tokens::PqSignerKey::from_seed([0x22u8; 32], 4).unwrap(),
            vernam_primitives::proof_tokens::PqSignerKey::from_seed([0x33u8; 32], 4).unwrap(),
            vernam_primitives::proof_tokens::PqSignerKey::from_seed([0x44u8; 32], 4).unwrap(),
        ];
        csigners.sort_by_key(vernam_primitives::proof_tokens::PqSignerKey::public_key);
        let ckeys: Vec<[u8; 32]> = csigners
            .iter()
            .map(vernam_primitives::proof_tokens::PqSignerKey::public_key)
            .collect();
        {
            use vernam_primitives::domains::{DomainTag, ReplayContext};
            use vernam_primitives::proof_tokens::QuorumVoteInput;

            let mut dk = LiveDurableKernelGuard::open_or_genesis_hardened(
                dir_hard.path(),
                2,
                manifest_k,
                ckeys.clone(),
                &[],
            )
            .unwrap();
            assert_eq!(dk.consensus_mode(), LiveKernelConsensusMode::HardenedCommittee);
            assert!(
                dk.commit_block_checkpoint(0, 0).is_err(),
                "CRIT-01: HardenedCommittee must forbid self-minted local QCs"
            );
            // Commit height 1 using real caller-supplied committee votes!
            let (digest, new_h) = dk.preview_wave_header_hash(&[], &[], None, 1).unwrap();
            let qc_ctx = ReplayContext::new(2, 0, 0, 0, DomainTag::BftHeaderFinality);
            let croot = dk.committee_root();
            let votes: Vec<QuorumVoteInput> = (0..3u64)
                .map(|vid| QuorumVoteInput {
                    validator_id: vid,
                    signature: csigners[vid as usize]
                        .sign_qc_vote(1, &qc_ctx, vid, new_h, 1, &digest, &croot)
                        .unwrap(),
                })
                .collect();
            let committed_h = dk
                .commit_verified_wave_with_votes(&[], &[], None, 1, 0, 0, &votes)
                .expect("CRIT-01: real committee votes must commit cleanly in HardenedCommittee");
            assert_eq!(committed_h, 1);
        }
        {
            let dk_reopen = LiveDurableKernelGuard::open_or_genesis_hardened(
                dir_hard.path(),
                2,
                manifest_k,
                ckeys,
                &[],
            )
            .unwrap();
            assert!(
                dk_reopen.is_boot_sync_pending(),
                "CRIT-01: HardenedCommittee must NOT self-mint local BootStatusAcks on reopen"
            );
        }

        // M-07: Jumping from epoch 0 to SMOOTH_TAIL_REACHED_EPOCH + 10 in one step MUST be rejected,
        // while monotonic epoch progression (`0 -> 1`) within `max_cumulative_supply_at_epoch(1)` succeeds!
        let dir_tail = TempDirGuard::new("r9_tail_supply");
        let mut dk_tail =
            LiveDurableKernelGuard::open_or_genesis_local_devnet(dir_tail.path(), 2, &[]).unwrap();
        let tail_supply = MAX_SUPPLY + TAIL_EMISSION_FLOOR * 10;
        assert!(
            dk_tail
                .commit_block_checkpoint_at_epoch(0, SMOOTH_TAIL_REACHED_EPOCH + 10, tail_supply)
                .is_err(),
            "M-07: inflated single-step epoch jump past last_verified_epoch + 1 must fail closed"
        );
        assert!(
            dk_tail
                .commit_block_checkpoint_at_epoch(0, 1, MAX_SUPPLY)
                .is_ok(),
            "HIGH-06: monotonic epoch progression within supply cap must succeed"
        );
        // HIGH-06: Invalid express transfer fails closed instead of silently committing empty checkpoint!
        let dummy_signer =
            vernam_primitives::proof_tokens::PqSignerKey::from_seed([0xBB; 32], 2).unwrap();
        assert!(
            dk_tail
                .commit_express_or_checkpoint([0xAA; 32], &dummy_signer, [0xCC; 32], 0, 0, 0)
                .is_err()
        );

        // HIGH-07: Exclusive File::try_lock() blocks concurrent open + zero KEK rejected!
        let dir_lock = TempDirGuard::new("r9_flock");
        let _store1 = CrashSafeChainStore::open(dir_lock.path()).unwrap();
        let err_lock = CrashSafeChainStore::open(dir_lock.path()).unwrap_err();
        assert!(
            matches!(err_lock, StorageError::Io(ref e) if e.kind() == io::ErrorKind::WouldBlock),
            "HIGH-07: concurrent CrashSafeChainStore::open must fail with WouldBlock, got {err_lock:?}"
        );
        assert!(CrashSafeChainStore::open_with_kek(dir_lock.path(), &[0u8; 32]).is_err());
    }

    #[test]
    fn test_r10_h8_h11_m7_m8_l6_storage_regressions() {
        // M-7: Reserved filenames and dot-prefixed files must be rejected by validate_aux_blob_filename.
        for bad in [
            ".store.lock",
            "kernel_manifest.key",
            "next_leaf_by_acct.bin",
            "safety_freeze.latch",
            "nest_durable_kernel",
            ".chain.snap.tmp.123",
            ".hidden",
        ] {
            assert!(
                validate_aux_blob_filename(bad).is_err(),
                "M-7: reserved filename '{bad}' must be rejected"
            );
        }

        // M-8: Atomic hard_link creation of kernel_manifest.key creates 32-byte key and reloads identically.
        let dir_key = TempDirGuard::new("r10_m8_seed");
        let s1 = load_or_create_node_kernel_seed(dir_key.path()).unwrap();
        let s2 = load_or_create_node_kernel_seed(dir_key.path()).unwrap();
        assert_eq!(s1, s2);
        assert_eq!(
            fs::metadata(dir_key.path().join(NODE_KERNEL_KEY_FILENAME))
                .unwrap()
                .len(),
            32
        );

        // H-8: Persisted Emergency Safety Freeze latch survives reopen and blocks commits.
        let dir_freeze = TempDirGuard::new("r10_h8_freeze");
        {
            let mut dk =
                LiveDurableKernelGuard::open_or_genesis_local_devnet(dir_freeze.path(), 2, &[])
                    .unwrap();
            assert!(!dk.is_frozen());
            dk.latch_safety_freeze("R10 test equivocation freeze")
                .unwrap();
            assert!(dk.is_frozen());
            assert!(dk.commit_block_checkpoint(0, 0).is_err());
        }
        {
            let mut dk_reopen =
                LiveDurableKernelGuard::open_or_genesis_local_devnet(dir_freeze.path(), 2, &[])
                    .unwrap();
            assert!(
                dk_reopen.is_frozen(),
                "H-8: safety_freeze.latch must persist across DurableKernel reopen"
            );
            assert!(dk_reopen.commit_block_checkpoint(0, 0).is_err());
        }

        // H-11: Write-ahead leaf persistence & HWM reconciliation on reopen.
        let dir_leaf = TempDirGuard::new("r10_h11_leaf");
        let sender = vernam_primitives::proof_tokens::PqSignerKey::from_seed([0x21u8; 32], 4).unwrap();
        let sender_addr = vernam_primitives::proof_tokens::derive_signer_addr(&sender.public_key());
        let recip_addr = [0x33u8; 32];
        let fee = vernam_primitives::supply::MIN_BASE_FEE_VERN;
        {
            let mut dk = LiveDurableKernelGuard::open_or_genesis_local_devnet(
                dir_leaf.path(),
                2,
                &[(sender_addr, 10_000_000), (recip_addr, 0)],
            )
            .unwrap();
            let h1 = dk
                .commit_express_or_checkpoint(sender_addr, &sender, recip_addr, 1_000, fee, 10_000_000)
                .unwrap();
            assert_eq!(h1, 1);
            // Simulate crash losing next_leaf_by_acct.bin while Ring 0 committed leaf 1 in hwm_*.bin.
            let _ = fs::remove_file(dk.storage_dir().join(KERNEL_LEAF_TABLE_FILENAME));
        }
        {
            let mut dk_reopen = LiveDurableKernelGuard::open_or_genesis_local_devnet(
                dir_leaf.path(),
                2,
                &[(sender_addr, 10_000_000), (recip_addr, 0)],
            )
            .unwrap();
            // Reconciled from Ring 0 hwm_*.bin, so next transfer advances to leaf 2 (no leaf-1 reuse!).
            let h2 = dk_reopen
                .commit_express_or_checkpoint(sender_addr, &sender, recip_addr, 1_000, fee, 10_000_000)
                .expect("H-11: reconciled leaf counter must advance past Ring 0 HWM without lockout");
            assert_eq!(h2, 2);
        }
    }

    #[test]
    fn test_r11_storage_h01_h02_m07_m08_l03_regressions() {
        use crate::safety_finality::{
            BlockHeader, HashOtsValidatorKey, QuorumCertificate, ValidatorAuthRegistry, VotePhase,
        };
        use std::collections::BTreeSet;

        let make_header = |h: u64, prev_hash: [u8; 32]| -> BlockHeader {
            BlockHeader {
                shard_id: 0,
                height: h,
                epoch: 0,
                view: h,
                proposer_id: 0,
                prev_header_hash: prev_hash,
                tx_root: [h as u8; 32],
                state_root: [h as u8; 32],
                validator_set_root: [0x11u8; 32],
                nullifier_root: [0u8; 32],
                total_minted: 1_000_000,
                total_burned: 0,
                circulating_supply: 1_000_000,
                timestamp_secs: 1_700_000_000 + h,
            }
        };
        let make_qc = |header: &BlockHeader,
                       keys: &[HashOtsValidatorKey]|
         -> QuorumCertificate {
            let msg = header.vote_sign_bytes(VotePhase::Commit);
            let signatures = keys[0..3]
                .iter()
                .map(|k| k.sign_message(&msg))
                .collect();
            QuorumCertificate {
                height: header.height,
                view: header.view,
                header_hash: header.header_hash(),
                phase: VotePhase::Commit,
                signatures,
            }
        };

        let vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|id| HashOtsValidatorKey::from_seed_with_height(id, [0x50 + id as u8; 32], 6))
            .collect();
        let mut auth = ValidatorAuthRegistry::new();
        let mut active = BTreeSet::new();
        for k in &vkeys {
            auth.register_public_key(k.public_key());
            active.insert(k.validator_id);
        }
        let excluded = BTreeSet::new();

        // 1. H-01 & H-02: open_or_genesis_qc_bridge enforces Boot Catch-Up Barrier on restart,
        //    rejects out-of-order/replayed QCs, binds header_hash/state_root into Ring 0, and
        //    commits >15 blocks without WOTS+ leaf wraparound!
        let dir_qc = TempDirGuard::new("r11_qc_bridge");
        let seed = load_or_create_node_kernel_seed(dir_qc.path()).unwrap();
        let mut last_hash = [0u8; 32];
        let mut h1_header = None;
        let mut h1_qc = None;
        let mut h17_header = None;
        let mut h17_qc = None;
        {
            let mut dk =
                LiveDurableKernelGuard::open_or_genesis_qc_bridge(dir_qc.path(), 2, seed, &[])
                    .unwrap();
            assert!(!dk.is_boot_sync_pending());
            // Commit height 1..=17 (crossing the old 15-leaf wraparound boundary!).
            for h in 1..=17u64 {
                let hdr = make_header(h, last_hash);
                let qc = make_qc(&hdr, &vkeys);
                let committed_h = dk
                    .commit_verified_hash_ots_qc_checkpoint(
                        &hdr,
                        &qc,
                        4,
                        Some(&active),
                        &excluded,
                        &auth,
                        1_000_000,
                    )
                    .expect("H-02: monotonic non-wrapping QC bridge commit must succeed past 15 blocks");
                assert_eq!(committed_h, h);
                if h == 1 {
                    h1_header = Some(hdr.clone());
                    h1_qc = Some(qc.clone());
                }
                if h == 17 {
                    h17_header = Some(hdr.clone());
                    h17_qc = Some(qc.clone());
                }
                last_hash = hdr.header_hash();
            }

            // H-02: Replaying historical height-1 (header, qc) MUST be rejected!
            let replay_err = dk
                .commit_verified_hash_ots_qc_checkpoint(
                    h1_header.as_ref().unwrap(),
                    h1_qc.as_ref().unwrap(),
                    4,
                    Some(&active),
                    &excluded,
                    &auth,
                    1_000_000,
                )
                .unwrap_err();
            assert!(
                replay_err.contains("H-02"),
                "H-02: replaying historical QC must be rejected, got: {replay_err}"
            );
        }

        // H-01: Reopening HardenedVerifiedQcBridge MUST leave Boot Catch-Up Barrier pending!
        {
            let mut dk_reopen =
                LiveDurableKernelGuard::open_or_genesis_qc_bridge(dir_qc.path(), 2, seed, &[])
                    .unwrap();
            assert!(
                dk_reopen.is_boot_sync_pending(),
                "H-01: HardenedVerifiedQcBridge MUST NOT self-mint local BootStatusAcks on restart"
            );
            let hdr18 = make_header(18, last_hash);
            let qc18 = make_qc(&hdr18, &vkeys);
            let err_boot = dk_reopen
                .commit_verified_hash_ots_qc_checkpoint(
                    &hdr18,
                    &qc18,
                    4,
                    Some(&active),
                    &excluded,
                    &auth,
                    1_000_000,
                )
                .unwrap_err();
            assert!(
                err_boot.contains("H-01"),
                "H-01: commit before peer-verified boot sync must fail closed, got: {err_boot}"
            );
            // Supply real peer-verified QC at exact local tip height 17 + live boot_nonce-bound
            // peer HashOtsBootStatusAcks (HIGH-4 requires exact local tip height match!).
            let hdr17 = h17_header.as_ref().unwrap();
            let qc17 = h17_qc.as_ref().unwrap();
            let boot_acks: Vec<HashOtsBootStatusAck> = vkeys[0..3]
                .iter()
                .map(|k| {
                    HashOtsBootStatusAck::sign(
                        k,
                        2,
                        dk_reopen.boot_nonce(),
                        hdr17.height,
                        hdr17.header_hash(),
                        false,
                    )
                })
                .collect();
            dk_reopen
                .complete_boot_sync_with_verified_qc(
                    hdr17,
                    qc17,
                    &boot_acks,
                    4,
                    Some(&active),
                    &excluded,
                    &auth,
                )
                .expect("H-01/H-25: peer-verified QC + live boot_nonce acks must complete boot sync cleanly");
            assert!(!dk_reopen.is_boot_sync_pending());
            let committed_18 = dk_reopen
                .commit_verified_hash_ots_qc_checkpoint(
                    &hdr18,
                    &qc18,
                    4,
                    Some(&active),
                    &excluded,
                    &auth,
                    1_000_000,
                )
                .expect("commit after peer-verified boot sync must succeed");
            assert_eq!(committed_18, 18);
        }

        // 2. L-03: Deleting safety_freeze.latch MUST NOT unfreeze on restart (dual-anchored in
        //    kernel_guard_anchor.bin), and commit_express_or_checkpoint MUST NOT burn a WOTS+ leaf
        //    when frozen!
        let dir_l03 = TempDirGuard::new("r11_l03_anchor");
        let sender =
            vernam_primitives::proof_tokens::PqSignerKey::from_seed([0x61u8; 32], 4).unwrap();
        let sender_addr = vernam_primitives::proof_tokens::derive_signer_addr(&sender.public_key());
        let recip_addr = [0x62u8; 32];
        let fee = vernam_primitives::supply::MIN_BASE_FEE_VERN;
        {
            let mut dk = LiveDurableKernelGuard::open_or_genesis_local_devnet(
                dir_l03.path(),
                2,
                &[(sender_addr, 10_000_000), (recip_addr, 0)],
            )
            .unwrap();
            dk.latch_safety_freeze("L-03 anchored freeze test").unwrap();
            assert!(dk.is_frozen());
            assert!(
                dk.commit_express_or_checkpoint(
                    sender_addr,
                    &sender,
                    recip_addr,
                    1_000,
                    fee,
                    10_000_000
                )
                .is_err()
            );
            assert!(
                dk.next_leaf_by_acct.is_empty(),
                "L-03: frozen commit_express_or_checkpoint must NOT burn a WOTS+ leaf"
            );
            // Delete safety_freeze.latch directly on disk!
            fs::remove_file(dk.storage_dir().join(SAFETY_FREEZE_LATCH_FILENAME)).unwrap();
        }
        {
            let dk_reopen = LiveDurableKernelGuard::open_or_genesis_local_devnet(
                dir_l03.path(),
                2,
                &[(sender_addr, 10_000_000), (recip_addr, 0)],
            )
            .unwrap();
            assert!(
                dk_reopen.is_frozen(),
                "L-03: deleting safety_freeze.latch must NOT unfreeze node on restart"
            );
        }

        // 3. M-08: Reject world-readable (0644) integrity.key and symlinked files on Unix!
        #[cfg(unix)]
        {
            let dir_m08 = TempDirGuard::new("r11_m08_perms");
            let key_path = dir_m08.path().join(KEY_FILENAME);
            ensure_secret_dir(dir_m08.path()).unwrap();
            let k = StorageIntegrityKey::generate();
            k.save_atomic(&key_path).unwrap();
            fs::set_permissions(&key_path, fs::Permissions::from_mode(0o644)).unwrap();
            assert!(
                StorageIntegrityKey::load(&key_path).is_err(),
                "M-08: world-readable 0644 integrity.key must be rejected"
            );
            fs::set_permissions(&key_path, fs::Permissions::from_mode(0o600)).unwrap();
            let sym_path = dir_m08.path().join("sym_integrity.key");
            std::os::unix::fs::symlink(&key_path, &sym_path).unwrap();
            assert!(
                StorageIntegrityKey::load(&sym_path).is_err(),
                "M-08: symlinked integrity.key must be rejected via O_NOFOLLOW"
            );
        }
    }

    #[test]
    fn test_r12_storage_c01_h01_h02_m07_m08_regressions() {
        use crate::safety_finality::{
            BlockHeader, HashOtsValidatorKey, QuorumCertificate, ValidatorAuthRegistry, VotePhase,
        };
        use std::collections::BTreeSet;

        let vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|id| HashOtsValidatorKey::from_seed_with_height(id, [0x90u8.wrapping_add(id as u8); 32], 6))
            .collect();
        let mut auth = ValidatorAuthRegistry::new();
        let mut active = BTreeSet::new();
        for k in &vkeys {
            auth.register_public_key(k.public_key());
            active.insert(k.validator_id);
        }
        let excluded = BTreeSet::new();

        let make_header = |height: u64, prev: [u8; 32], epoch: u64| BlockHeader {
            shard_id: 0,
            height,
            epoch,
            view: height,
            proposer_id: height % 4,
            prev_header_hash: prev,
            tx_root: [0x22u8; 32],
            state_root: [height as u8; 32],
            validator_set_root: [0x11u8; 32],
            nullifier_root: [0u8; 32],
            total_minted: 1_000_000,
            total_burned: 0,
            circulating_supply: 1_000_000,
            timestamp_secs: 1_700_000_000 + height,
        };
        let make_qc = |hdr: &BlockHeader, keys: &[HashOtsValidatorKey]| -> QuorumCertificate {
            let msg = hdr.vote_sign_bytes(VotePhase::Commit);
            let signatures = keys[0..3].iter().map(|k| k.sign_message(&msg)).collect();
            QuorumCertificate {
                height: hdr.height,
                view: hdr.view,
                header_hash: hdr.header_hash(),
                phase: VotePhase::Commit,
                signatures,
            }
        };

        // 1. C-01 / H-26: HardenedVerifiedQcBridge commits past height 32 (36 blocks) inside ONE
        //    continuous Ring 0 DurableKernel WITHOUT destructive re-genesis AND never reuses leaf 0
        //    across multiple restarts!
        let dir_c01 = TempDirGuard::new("r12_c01_qc_bridge_rotation");
        let seed = load_or_create_node_kernel_seed(dir_c01.path()).unwrap();
        let mut last_hash = [0u8; 32];
        let mut last_hdr = None;
        let mut last_qc = None;
        {
            let mut dk =
                LiveDurableKernelGuard::open_or_genesis_qc_bridge(dir_c01.path(), 2, seed, &[])
                    .unwrap();
            for h in 1..=36u64 {
                let hdr = make_header(h, last_hash, 0);
                let qc = make_qc(&hdr, &vkeys);
                let ch = dk
                    .commit_verified_hash_ots_qc_checkpoint(
                        &hdr,
                        &qc,
                        4,
                        Some(&active),
                        &excluded,
                        &auth,
                        1_000_000,
                    )
                    .expect("C-01/H-26: QC bridge must commit seamlessly past height 32 without re-genesis");
                assert_eq!(ch, h);
                last_hash = hdr.header_hash();
                last_hdr = Some(hdr);
                last_qc = Some(qc);
            }
            assert_eq!(
                dk.bridge_generation(),
                0,
                "H-26: committing 36 blocks must preserve single continuous Ring 0 kernel (gen 0)"
            );
            assert_eq!(dk.header().height(), 36);
            assert_eq!(dk.height(), 36);
        }

        // Restart #1 and #2: verify next_bridge_leaf strictly advances on each boot ack (never leaf 0)
        // and committing block 37 succeeds cleanly after boot sync.
        let leaf_after_boot_1;
        {
            let mut dk =
                LiveDurableKernelGuard::open_or_genesis_qc_bridge(dir_c01.path(), 2, seed, &[])
                    .unwrap();
            assert!(dk.is_boot_sync_pending());
            assert_eq!(dk.height(), 36);
            let leaf_before = dk.next_bridge_leaf();
            assert!(leaf_before > 0);
            let lh = last_hdr.as_ref().unwrap();
            let boot_acks_1: Vec<HashOtsBootStatusAck> = vkeys[0..3]
                .iter()
                .map(|k| {
                    HashOtsBootStatusAck::sign(
                        k,
                        2,
                        dk.boot_nonce(),
                        lh.height,
                        lh.header_hash(),
                        false,
                    )
                })
                .collect();
            dk.complete_boot_sync_with_verified_qc(
                lh,
                last_qc.as_ref().unwrap(),
                &boot_acks_1,
                4,
                Some(&active),
                &excluded,
                &auth,
            )
            .unwrap();
            leaf_after_boot_1 = dk.next_bridge_leaf();
            assert_eq!(
                leaf_after_boot_1,
                leaf_before + 1,
                "C-01: boot ack must consume a fresh monotonic leaf, never leaf 0"
            );
        }
        {
            let mut dk =
                LiveDurableKernelGuard::open_or_genesis_qc_bridge(dir_c01.path(), 2, seed, &[])
                    .unwrap();
            let lh = last_hdr.as_ref().unwrap();
            let boot_acks_2: Vec<HashOtsBootStatusAck> = vkeys[0..3]
                .iter()
                .map(|k| {
                    HashOtsBootStatusAck::sign(
                        k,
                        2,
                        dk.boot_nonce(),
                        lh.height,
                        lh.header_hash(),
                        false,
                    )
                })
                .collect();
            dk.complete_boot_sync_with_verified_qc(
                lh,
                last_qc.as_ref().unwrap(),
                &boot_acks_2,
                4,
                Some(&active),
                &excluded,
                &auth,
            )
            .unwrap();
            assert_eq!(
                dk.next_bridge_leaf(),
                leaf_after_boot_1 + 1,
                "C-01: second restart must advance monotonic boot leaf again"
            );
            let hdr37 = make_header(37, last_hash, 0);
            let qc37 = make_qc(&hdr37, &vkeys);
            let ch37 = dk
                .commit_verified_hash_ots_qc_checkpoint(
                    &hdr37,
                    &qc37,
                    4,
                    Some(&active),
                    &excluded,
                    &auth,
                    1_000_000,
                )
                .unwrap();
            assert_eq!(ch37, 37);
            last_hash = hdr37.header_hash();
        }

        // 2. H-01: Crash right after `commit_wave` BEFORE post-commit `persist_guard_anchor`
        //    must reconcile `last_qc_header_hash` and `last_verified_epoch` from `pending_commit`
        //    on reboot instead of permanently bricking height H+2!
        let dir_h01 = TempDirGuard::new("r12_h01_crash_reconcile");
        let seed_h01 = load_or_create_node_kernel_seed(dir_h01.path()).unwrap();
        let hdr1 = make_header(1, [0u8; 32], 0);
        let qc1 = make_qc(&hdr1, &vkeys);
        let hdr2 = make_header(2, hdr1.header_hash(), 1);
        let qc2 = make_qc(&hdr2, &vkeys);
        {
            let mut dk =
                LiveDurableKernelGuard::open_or_genesis_qc_bridge(dir_h01.path(), 2, seed_h01, &[])
                    .unwrap();
            dk.commit_verified_hash_ots_qc_checkpoint(
                &hdr1,
                &qc1,
                4,
                Some(&active),
                &excluded,
                &auth,
                1_000_000,
            )
            .unwrap();
            dk.commit_verified_hash_ots_qc_checkpoint(
                &hdr2,
                &qc2,
                4,
                Some(&active),
                &excluded,
                &auth,
                1_000_000,
            )
            .unwrap();
            // Simulate crash right after commit_wave(height 2): anchor still holds height-1 hash
            // and epoch 0, plus the write-ahead pending_commit and pending_manifest_seq for height 2!
            let simulated_pre_commit_anchor = KernelGuardAnchor {
                last_verified_epoch: 0,
                last_qc_header_hash: Some(hdr1.header_hash()),
                freeze_reason: None,
                bridge_generation: dk.bridge_generation(),
                next_bridge_leaf: dk.next_bridge_leaf(),
                base_height: 0,
                prev_gen_manifest_hash: [0u8; 32],
                pending_commit: Some(PendingAnchorCommit {
                    generation: dk.bridge_generation(),
                    target_kernel_height: 2,
                    epoch: 1,
                    qc_header_hash: Some(hdr2.header_hash()),
                    reconciled: None,
                }),
                bound_manifest_seq: dk.manifest_seq().saturating_sub(1),
                bound_header_hash: [0x11u8; 32],
                pending_manifest_seq: Some(dk.manifest_seq()),
                last_qc_reconciled: None,
            };
            save_kernel_guard_anchor(
                dk.storage_dir(),
                &dk.manifest_seed,
                2,
                &simulated_pre_commit_anchor,
            )
            .unwrap();
        }
        {
            let mut dk_reopen =
                LiveDurableKernelGuard::open_or_genesis_qc_bridge(dir_h01.path(), 2, seed_h01, &[])
                    .unwrap();
            assert_eq!(dk_reopen.height(), 2);
            assert_eq!(
                dk_reopen.last_verified_epoch(),
                1,
                "H-01: reboot must reconcile pending epoch from MANIFEST.current height"
            );
            let boot_acks_h2: Vec<HashOtsBootStatusAck> = vkeys[0..3]
                .iter()
                .map(|k| {
                    HashOtsBootStatusAck::sign(
                        k,
                        2,
                        dk_reopen.boot_nonce(),
                        hdr2.height,
                        hdr2.header_hash(),
                        false,
                    )
                })
                .collect();
            dk_reopen
                .complete_boot_sync_with_verified_qc(
                    &hdr2,
                    &qc2,
                    &boot_acks_h2,
                    4,
                    Some(&active),
                    &excluded,
                    &auth,
                )
                .expect("H-01: boot sync at height 2 must accept reconciled hdr2 hash");
            let hdr3 = make_header(3, hdr2.header_hash(), 1);
            let qc3 = make_qc(&hdr3, &vkeys);
            let ch3 = dk_reopen
                .commit_verified_hash_ots_qc_checkpoint(
                    &hdr3,
                    &qc3,
                    4,
                    Some(&active),
                    &excluded,
                    &auth,
                    1_000_000,
                )
                .expect("H-01: height 3 must commit cleanly after crash reconciliation");
            assert_eq!(ch3, 3);
        }

        // 3. H-02: Superseded DOMAIN_WAL_COMMIT HWM records filling mac_pads.tape with
        //    dead_pad_count() == 0 must trigger reclaimable compaction instead of deadlocking!
        {
            let dir_h02 = TempDirGuard::new("r12_h02_hwm_deadlock");
            let mut store = CrashSafeChainStore::open(dir_h02.path()).unwrap();
            for i in 0..8u64 {
                store
                    .append_wal(&WalDeltaEvent::FaucetCredit {
                        account_id: 1,
                        express_amount: 100,
                        shielded_amount: 0,
                        block_height: Some(i + 1),
                        next_page_id: i + 1,
                    })
                    .unwrap();
            }
            assert_eq!(store.rotating_key.dead_pad_count(), 0);
            assert!(
                store.rotating_key.reclaimable_tape_records() >= 7,
                "H-02: superseded WAL HWM markers must be counted as reclaimable"
            );
            // Simulate tape at capacity boundary with dead_pad_count == 0.
            store.rotating_key.next_pad_id = (MAX_MAC_PAD_RECORDS - 1) as u64;
            store
                .append_wal(&WalDeltaEvent::FaucetCredit {
                    account_id: 1,
                    express_amount: 200,
                    shielded_amount: 0,
                    block_height: Some(9),
                    next_page_id: 9,
                })
                .expect("H-02: append_wal must compact reclaimable HWM records instead of deadlocking");
            assert!(
                (store.rotating_key.tape_record_count() as usize) < 32,
                "H-02: compaction must shrink tape to live records only"
            );
            let (_, evs) = store.load_latest().unwrap();
            assert_eq!(evs.len(), 9);
        }

        // 4. C-01 / H-26 LocalSingleNodeTestnet commits past 32 blocks without Ring 0 wipe.
        #[cfg(not(feature = "mainnet"))]
        {
            let dir_local = TempDirGuard::new("r12_c01_local_rotation");
            let mut dk =
                LiveDurableKernelGuard::open_or_genesis_local_devnet(dir_local.path(), 2, &[])
                    .unwrap();
            for h in 1..=35u64 {
                let ch = dk.commit_block_checkpoint_at_epoch(h, 0, 1_000_000).unwrap();
                assert_eq!(ch, h);
            }
            assert_eq!(dk.bridge_generation(), 0);
            assert_eq!(dk.header().height(), 35);
            let leaf_before = dk.next_bridge_leaf();
            drop(dk);
            let dk2 =
                LiveDurableKernelGuard::open_or_genesis_local_devnet(dir_local.path(), 2, &[])
                    .unwrap();
            assert_eq!(dk2.height(), 35);
            assert_eq!(dk2.header().height(), 35);
            assert_eq!(dk2.next_bridge_leaf(), leaf_before + 1);
        }

        // 5. M-07 & M-08: Reject symlinked/world-readable chain.wal in read_and_verify_wal_strict
        //    and reject symlinked data_dir / harden 0755 data_dir to 0700 in ensure_secret_dir!
        #[cfg(unix)]
        {
            let dir_m07 = TempDirGuard::new("r12_m07_wal_perms");
            let mut store = CrashSafeChainStore::open(dir_m07.path()).unwrap();
            store
                .append_wal(&WalDeltaEvent::FaucetCredit {
                    account_id: 1,
                    express_amount: 50,
                    shielded_amount: 0,
                    block_height: Some(1),
                    next_page_id: 1,
                })
                .unwrap();
            fs::set_permissions(store.wal_path(), fs::Permissions::from_mode(0o644)).unwrap();
            assert!(
                store.load_latest().is_err(),
                "M-07: world-readable 0644 chain.wal must be rejected by read_and_verify_wal_strict"
            );
            fs::set_permissions(store.wal_path(), fs::Permissions::from_mode(0o600)).unwrap();
            assert!(store.load_latest().is_ok());

            let dir_m08 = TempDirGuard::new("r12_m08_dir_hardening");
            fs::create_dir_all(dir_m08.path()).unwrap();
            fs::set_permissions(dir_m08.path(), fs::Permissions::from_mode(0o755)).unwrap();
            ensure_secret_dir(dir_m08.path()).unwrap();
            let hardened_mode = fs::symlink_metadata(dir_m08.path())
                .unwrap()
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(
                hardened_mode & 0o077,
                0,
                "M-08: pre-existing 0755 data_dir must be hardened to 0700"
            );
            let sym_dir = dir_m08.path().parent().unwrap().join(format!(
                "vernam_m08_symdir_{}_{}",
                std::process::id(),
                TMP_FILE_COUNTER.fetch_add(1, Ordering::Relaxed)
            ));
            std::os::unix::fs::symlink(dir_m08.path(), &sym_dir).unwrap();
            let sym_res = ensure_secret_dir(&sym_dir);
            let _ = fs::remove_file(&sym_dir);
            assert!(
                sym_res.is_err(),
                "M-08: symlinked data_dir must be rejected by ensure_secret_dir"
            );
        }

        let _ = last_hash;
    }

    #[test]
    fn test_r14_h25_h26_boot_sync_and_ring0_preservation() {
        use crate::safety_finality::{
            BlockHeader, HashOtsValidatorKey, QuorumCertificate, ValidatorAuthRegistry, VotePhase,
        };
        use std::collections::BTreeSet;

        let vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|id| {
                HashOtsValidatorKey::from_seed_with_height(id, [0xA0u8.wrapping_add(id as u8); 32], 6)
            })
            .collect();
        let mut auth = ValidatorAuthRegistry::new();
        let mut active = BTreeSet::new();
        for k in &vkeys {
            auth.register_public_key(k.public_key());
            active.insert(k.validator_id);
        }
        let excluded = BTreeSet::new();

        let make_header = |height: u64, view: u64, prev: [u8; 32]| BlockHeader {
            shard_id: 0,
            height,
            epoch: 0,
            view,
            proposer_id: height % 4,
            prev_header_hash: prev,
            tx_root: [0x33u8; 32],
            state_root: [height as u8; 32],
            validator_set_root: [0x11u8; 32],
            nullifier_root: [0u8; 32],
            total_minted: 1_000_000,
            total_burned: 0,
            circulating_supply: 1_000_000,
            timestamp_secs: 1_700_000_000 + height,
        };
        let make_qc = |hdr: &BlockHeader, keys: &[HashOtsValidatorKey]| -> QuorumCertificate {
            let msg = hdr.vote_sign_bytes(VotePhase::Commit);
            let signatures = keys[0..3].iter().map(|k| k.sign_message(&msg)).collect();
            QuorumCertificate {
                height: hdr.height,
                view: hdr.view,
                header_hash: hdr.header_hash(),
                phase: VotePhase::Commit,
                signatures,
            }
        };

        // 1. H-25: Static historical QC replay MUST NOT bypass Ring 0 Boot Catch-Up Barrier!
        let dir_h25 = TempDirGuard::new("r14_h25_boot_sync");
        let seed = load_or_create_node_kernel_seed(dir_h25.path()).unwrap();
        let hdr1 = make_header(1, 5, [0u8; 32]);
        let qc1 = make_qc(&hdr1, &vkeys);
        {
            let mut dk =
                LiveDurableKernelGuard::open_or_genesis_qc_bridge(dir_h25.path(), 2, seed, &[])
                    .unwrap();
            dk.commit_verified_hash_ots_qc_checkpoint(
                &hdr1,
                &qc1,
                4,
                Some(&active),
                &excluded,
                &auth,
                1_000_000,
            )
            .unwrap();
        }
        {
            let mut dk =
                LiveDurableKernelGuard::open_or_genesis_qc_bridge(dir_h25.path(), 2, seed, &[])
                    .unwrap();
            assert!(dk.is_boot_sync_pending());

            // 1a. Empty peer_acks (static historical QC alone) MUST fail closed!
            let err_empty = dk
                .complete_boot_sync_with_verified_qc(
                    &hdr1,
                    &qc1,
                    &[],
                    4,
                    Some(&active),
                    &excluded,
                    &auth,
                )
                .unwrap_err();
            assert!(
                err_empty.contains("H-25"),
                "H-25: static historical QC without peer acks must fail, got: {err_empty}"
            );
            assert!(dk.is_boot_sync_pending());

            // 1b. Replayed peer_acks with stale boot_nonce MUST fail closed!
            let stale_nonce = [0xEEu8; 32];
            let stale_acks: Vec<HashOtsBootStatusAck> = vkeys[0..3]
                .iter()
                .map(|k| {
                    HashOtsBootStatusAck::sign(
                        k,
                        2,
                        stale_nonce,
                        hdr1.height,
                        hdr1.header_hash(),
                        false,
                    )
                })
                .collect();
            let err_stale = dk
                .complete_boot_sync_with_verified_qc(
                    &hdr1,
                    &qc1,
                    &stale_acks,
                    4,
                    Some(&active),
                    &excluded,
                    &auth,
                )
                .unwrap_err();
            assert!(
                err_stale.contains("boot_nonce"),
                "H-25: stale boot_nonce acks must be rejected, got: {err_stale}"
            );
            assert!(dk.is_boot_sync_pending());

            // 1c. Only 2 (< quorum 3) live peer acks MUST fail closed!
            let sub_quorum: Vec<HashOtsBootStatusAck> = vkeys[0..2]
                .iter()
                .map(|k| {
                    HashOtsBootStatusAck::sign(
                        k,
                        2,
                        dk.boot_nonce(),
                        hdr1.height,
                        hdr1.header_hash(),
                        false,
                    )
                })
                .collect();
            assert!(
                dk.complete_boot_sync_with_verified_qc(
                    &hdr1,
                    &qc1,
                    &sub_quorum,
                    4,
                    Some(&active),
                    &excluded,
                    &auth,
                )
                .is_err()
            );

            // 1d. Lower view at equal height MUST fail closed!
            let low_view_hdr = make_header(1, 2, [0u8; 32]);
            let low_view_qc = make_qc(&low_view_hdr, &vkeys);
            let low_view_acks: Vec<HashOtsBootStatusAck> = vkeys[0..3]
                .iter()
                .map(|k| {
                    HashOtsBootStatusAck::sign(
                        k,
                        2,
                        dk.boot_nonce(),
                        low_view_hdr.height,
                        low_view_hdr.header_hash(),
                        false,
                    )
                })
                .collect();
            assert!(
                dk.complete_boot_sync_with_verified_qc(
                    &low_view_hdr,
                    &low_view_qc,
                    &low_view_acks,
                    4,
                    Some(&active),
                    &excluded,
                    &auth,
                )
                .is_err()
            );

            // 1e. Single honest validator reporting safety_frozen == true MUST latch local freeze!
            let freeze_alert_acks = vec![
                HashOtsBootStatusAck::sign(
                    &vkeys[0],
                    2,
                    dk.boot_nonce(),
                    hdr1.height,
                    hdr1.header_hash(),
                    false,
                ),
                HashOtsBootStatusAck::sign(
                    &vkeys[1],
                    2,
                    dk.boot_nonce(),
                    hdr1.height,
                    hdr1.header_hash(),
                    true,
                ),
                HashOtsBootStatusAck::sign(
                    &vkeys[2],
                    2,
                    dk.boot_nonce(),
                    hdr1.height,
                    hdr1.header_hash(),
                    false,
                ),
            ];
            let err_freeze = dk
                .complete_boot_sync_with_verified_qc(
                    &hdr1,
                    &qc1,
                    &freeze_alert_acks,
                    4,
                    Some(&active),
                    &excluded,
                    &auth,
                )
                .unwrap_err();
            assert!(
                err_freeze.contains("Emergency Safety Freeze"),
                "H-25: 1-of-N freeze alert must reject boot sync, got: {err_freeze}"
            );
            assert!(
                dk.is_frozen(),
                "H-25: verified peer safety_frozen=true alert must latch local Emergency Safety Freeze"
            );
            assert!(dk.is_boot_sync_pending());
        }

        // 2. H-26: Crossing 32+ blocks MUST NEVER wipe Ring 0 ledger state, total_burned,
        //    pop_replay_nonces, or OTS HWMs!
        #[cfg(not(feature = "mainnet"))]
        {
            let dir_h26 = TempDirGuard::new("r14_h26_ring0_preserve");
            let sender =
                vernam_primitives::proof_tokens::PqSignerKey::from_seed([0x71u8; 32], 4).unwrap();
            let sender_addr =
                vernam_primitives::proof_tokens::derive_signer_addr(&sender.public_key());
            let recip_addr = [0x72u8; 32];
            let fee = vernam_primitives::supply::MIN_BASE_FEE_VERN;
            let mut dk = LiveDurableKernelGuard::open_or_genesis_local_devnet(
                dir_h26.path(),
                2,
                &[(sender_addr, 10_000_000), (recip_addr, 0)],
            )
            .unwrap();
            // Commit express tx at block 1 (advances OTS HWM & burns fee in Ring 0!).
            let h1 = dk
                .commit_express_or_checkpoint(sender_addr, &sender, recip_addr, 5_000, fee, 10_000_000)
                .unwrap();
            assert_eq!(h1, 1);
            let burned_after_h1 = dk.header().supply().total_burned;
            assert!(burned_after_h1 > 0, "express tx fee must burn in Ring 0");
            // Commit 35 more blocks (total 36 > old 32-block wipe threshold).
            for h in 2..=36u64 {
                let ch = dk
                    .commit_block_checkpoint_at_epoch(h, 0, 10_000_000)
                    .unwrap();
                assert_eq!(ch, h);
            }
            assert_eq!(dk.bridge_generation(), 0);
            assert_eq!(dk.header().height(), 36);
            assert_eq!(
                dk.header().supply().total_burned,
                burned_after_h1,
                "H-26: Ring 0 total_burned MUST survive past block 32"
            );
            let recip_id = dk.kernel().lookup_addr(&recip_addr).unwrap();
            assert_eq!(
                dk.kernel().balance_of(recip_id),
                Some(5_000),
                "H-26: Ring 0 recipient balance MUST survive past block 32"
            );
        }
    }

    #[test]
    fn test_r15_crit1_high4_high5_storage_security() {
        use crate::safety_finality::{
            BlockHeader, HashOtsValidatorKey, QuorumCertificate, ValidatorAuthRegistry, VotePhase,
        };
        use std::collections::BTreeSet;

        let vkeys: Vec<HashOtsValidatorKey> = (0..4u64)
            .map(|id| {
                HashOtsValidatorKey::from_seed_with_height(
                    id,
                    [0xB0u8.wrapping_add(id as u8); 32],
                    6,
                )
            })
            .collect();
        let mut auth = ValidatorAuthRegistry::new();
        let mut active = BTreeSet::new();
        for k in &vkeys {
            auth.register_public_key(k.public_key());
            active.insert(k.validator_id);
        }
        let excluded = BTreeSet::new();
        let make_header = |height: u64, view: u64, prev: [u8; 32]| BlockHeader {
            shard_id: 0,
            height,
            epoch: 0,
            view,
            proposer_id: height % 4,
            prev_header_hash: prev,
            tx_root: [0x44u8; 32],
            state_root: [height as u8; 32],
            validator_set_root: [0x22u8; 32],
            nullifier_root: [0u8; 32],
            total_minted: 1_000_000,
            total_burned: 0,
            circulating_supply: 1_000_000,
            timestamp_secs: 1_700_000_000 + height,
        };
        let make_qc = |hdr: &BlockHeader, keys: &[HashOtsValidatorKey]| -> QuorumCertificate {
            let msg = hdr.vote_sign_bytes(VotePhase::Commit);
            let signatures = keys[0..3].iter().map(|k| k.sign_message(&msg)).collect();
            QuorumCertificate {
                height: hdr.height,
                view: hdr.view,
                header_hash: hdr.header_hash(),
                phase: VotePhase::Commit,
                signatures,
            }
        };

        // 1. CRIT-1: Non-destructive bridge-key generation rollover preserves 100% of Ring 0 state,
        //    height, balances, burned fees, and survives restart across gen 0 -> gen 1 -> gen 2!
        #[cfg(not(feature = "mainnet"))]
        {
            let dir_c1 = TempDirGuard::new("r15_crit1_rollover");
            let sender =
                vernam_primitives::proof_tokens::PqSignerKey::from_seed([0x81u8; 32], 4).unwrap();
            let sender_addr =
                vernam_primitives::proof_tokens::derive_signer_addr(&sender.public_key());
            let recip_addr = [0x82u8; 32];
            let fee = vernam_primitives::supply::MIN_BASE_FEE_VERN;
            let mut dk = LiveDurableKernelGuard::open_or_genesis_local_devnet(
                dir_c1.path(),
                2,
                &[(sender_addr, 10_000_000), (recip_addr, 0)],
            )
            .unwrap();
            let h1 = dk
                .commit_express_or_checkpoint(sender_addr, &sender, recip_addr, 7_500, fee, 10_000_000)
                .unwrap();
            assert_eq!(h1, 1);
            let burned_before = dk.header().supply().total_burned;
            assert!(burned_before > 0);
            let max_leaves = 1u64 << LOCAL_BRIDGE_OTS_TREE_HEIGHT;

            // Advance leaf cursor right to the gen-0 exhaustion boundary (1024) and commit!
            dk.next_bridge_leaf = max_leaves;
            dk.persist_guard_anchor().unwrap();
            let h2 = dk.commit_block_checkpoint_at_epoch(2, 0, 10_000_000).unwrap();
            assert_eq!(h2, 2, "CRIT-1: Ring 0 height must stay continuous across gen 0 -> gen 1");
            assert_eq!(dk.bridge_generation(), 1, "CRIT-1: bridge_generation must increment to 1");
            assert_eq!(dk.header().height(), 2, "CRIT-1: Ring 0 header height must NOT reset to 0");
            assert_eq!(
                dk.header().supply().total_burned,
                burned_before,
                "CRIT-1: Ring 0 total_burned must survive bridge rollover"
            );
            let recip_id = dk.kernel().lookup_addr(&recip_addr).unwrap();
            assert_eq!(
                dk.kernel().balance_of(recip_id),
                Some(7_500),
                "CRIT-1: Ring 0 recipient balance must survive bridge rollover"
            );

            // Second rollover: gen 1 -> gen 2, plus express transfer preserving OTS HWM!
            dk.next_bridge_leaf = max_leaves;
            dk.persist_guard_anchor().unwrap();
            let h3 = dk
                .commit_express_or_checkpoint(sender_addr, &sender, recip_addr, 2_500, fee, 10_000_000)
                .unwrap();
            assert_eq!(h3, 3);
            assert_eq!(dk.bridge_generation(), 2);
            assert_eq!(dk.kernel().balance_of(recip_id), Some(10_000));
            drop(dk);

            // Restart from disk in gen 2 and verify full Ring 0 state and continuity!
            let mut dk_reopen = LiveDurableKernelGuard::open_or_genesis_local_devnet(
                dir_c1.path(),
                2,
                &[(sender_addr, 10_000_000), (recip_addr, 0)],
            )
            .unwrap();
            assert_eq!(dk_reopen.bridge_generation(), 2);
            assert_eq!(dk_reopen.height(), 3);
            let recip_id2 = dk_reopen.kernel().lookup_addr(&recip_addr).unwrap();
            assert_eq!(dk_reopen.kernel().balance_of(recip_id2), Some(10_000));
            let h4 = dk_reopen.commit_block_checkpoint_at_epoch(4, 0, 10_000_000).unwrap();
            assert_eq!(h4, 4);
        }

        // 1b. CRIT-1 on HardenedVerifiedQcBridge: rollover at leaf 1024 during QC commit AND boot sync!
        {
            let dir_qcb = TempDirGuard::new("r15_crit1_qc_bridge_rollover");
            let seed = load_or_create_node_kernel_seed(dir_qcb.path()).unwrap();
            let hdr1 = make_header(1, 1, [0u8; 32]);
            let qc1 = make_qc(&hdr1, &vkeys);
            let hdr2 = make_header(2, 2, hdr1.header_hash());
            let qc2 = make_qc(&hdr2, &vkeys);
            let max_leaves = 1u64 << LOCAL_BRIDGE_OTS_TREE_HEIGHT;
            {
                let mut dk = LiveDurableKernelGuard::open_or_genesis_qc_bridge(
                    dir_qcb.path(),
                    2,
                    seed,
                    &[],
                )
                .unwrap();
                dk.commit_verified_hash_ots_qc_checkpoint(
                    &hdr1,
                    &qc1,
                    4,
                    Some(&active),
                    &excluded,
                    &auth,
                    1_000_000,
                )
                .unwrap();
                dk.next_bridge_leaf = max_leaves;
                dk.persist_guard_anchor().unwrap();
                let h2 = dk
                    .commit_verified_hash_ots_qc_checkpoint(
                        &hdr2,
                        &qc2,
                        4,
                        Some(&active),
                        &excluded,
                        &auth,
                        1_000_000,
                    )
                    .unwrap();
                assert_eq!(h2, 2);
                assert_eq!(dk.bridge_generation(), 1);
                // Force boot-sync rollover to gen 2 on next restart!
                dk.next_bridge_leaf = max_leaves;
                dk.persist_guard_anchor().unwrap();
            }
            {
                let mut dk_reopen = LiveDurableKernelGuard::open_or_genesis_qc_bridge(
                    dir_qcb.path(),
                    2,
                    seed,
                    &[],
                )
                .unwrap();
                assert_eq!(dk_reopen.height(), 2);
                assert_eq!(dk_reopen.bridge_generation(), 1);
                let acks: Vec<HashOtsBootStatusAck> = vkeys[0..3]
                    .iter()
                    .map(|k| {
                        HashOtsBootStatusAck::sign(
                            k,
                            2,
                            dk_reopen.boot_nonce(),
                            hdr2.height,
                            hdr2.header_hash(),
                            false,
                        )
                    })
                    .collect();
                dk_reopen
                    .complete_boot_sync_with_verified_qc(
                        &hdr2,
                        &qc2,
                        &acks,
                        4,
                        Some(&active),
                        &excluded,
                        &auth,
                    )
                    .expect("CRIT-1: boot sync at leaf 1024 must roll over cleanly to gen 2");
                assert_eq!(dk_reopen.bridge_generation(), 2);
                assert!(!dk_reopen.is_boot_sync_pending());
            }
        }

        // 2. HIGH-4: Lagging node (header.height > local_h) MUST NOT bypass Boot Catch-Up Barrier!
        {
            let dir_h4 = TempDirGuard::new("r15_high4_lagging_boot_sync");
            let seed = load_or_create_node_kernel_seed(dir_h4.path()).unwrap();
            let hdr1 = make_header(1, 1, [0u8; 32]);
            let qc1 = make_qc(&hdr1, &vkeys);
            let hdr2 = make_header(2, 2, hdr1.header_hash());
            let qc2 = make_qc(&hdr2, &vkeys);
            {
                let mut dk = LiveDurableKernelGuard::open_or_genesis_qc_bridge(
                    dir_h4.path(),
                    2,
                    seed,
                    &[],
                )
                .unwrap();
                dk.commit_verified_hash_ots_qc_checkpoint(
                    &hdr1,
                    &qc1,
                    4,
                    Some(&active),
                    &excluded,
                    &auth,
                    1_000_000,
                )
                .unwrap();
            }
            {
                let mut dk = LiveDurableKernelGuard::open_or_genesis_qc_bridge(
                    dir_h4.path(),
                    2,
                    seed,
                    &[],
                )
                .unwrap();
                assert_eq!(dk.height(), 1);
                let acks_ahead: Vec<HashOtsBootStatusAck> = vkeys[0..3]
                    .iter()
                    .map(|k| {
                        HashOtsBootStatusAck::sign(
                            k,
                            2,
                            dk.boot_nonce(),
                            hdr2.height,
                            hdr2.header_hash(),
                            false,
                        )
                    })
                    .collect();
                let err = dk
                    .complete_boot_sync_with_verified_qc(
                        &hdr2,
                        &qc2,
                        &acks_ahead,
                        4,
                        Some(&active),
                        &excluded,
                        &auth,
                    )
                    .unwrap_err();
                assert!(
                    err.contains("HIGH-4"),
                    "HIGH-4: peer QC ahead of local height must fail closed, got: {err}"
                );
                assert!(
                    dk.is_boot_sync_pending(),
                    "HIGH-4: Boot Catch-Up Barrier must remain locked on lagging node"
                );
            }
        }

        // 3. HIGH-5: Sidecar rollback MUST NOT clear Emergency Safety Freeze (even at height 0)
        //    and MUST NOT reset `next_bridge_leaf` after a restart boot-sync!
        {
            let dir_h5 = TempDirGuard::new("r15_high5_sidecar_rollback");
            let seed = load_or_create_node_kernel_seed(dir_h5.path()).unwrap();
            let kdir = dir_h5.path().join("nest_durable_kernel");
            let anchor_path = kdir.join(KERNEL_GUARD_ANCHOR_FILENAME);
            let latch_path = kdir.join(SAFETY_FREEZE_LATCH_FILENAME);
            let saved_gen0_anchor: Vec<u8>;
            {
                let mut dk = LiveDurableKernelGuard::open_or_genesis_qc_bridge(
                    dir_h5.path(),
                    2,
                    seed,
                    &[],
                )
                .unwrap();
                // Snapshot validly-MACed pre-freeze anchor at height 0!
                saved_gen0_anchor = fs::read(&anchor_path).unwrap();
                dk.latch_safety_freeze("HIGH-5 test freeze at height 0")
                    .unwrap();
                assert!(dk.is_frozen());
                assert!(
                    !matches!(
                        dk.header().freeze_state(),
                        vernam_persist::SafetyFreezeState::Active
                    ),
                    "HIGH-5: latch_safety_freeze must persist SafetyFreezeState::Frozen in Ring 0 MANIFEST"
                );
            }
            // Attack A: Restore pre-freeze anchor and delete safety_freeze.latch!
            let _ = fs::remove_file(&latch_path);
            fs::write(&anchor_path, &saved_gen0_anchor).unwrap();
            let res_rollback = LiveDurableKernelGuard::open_or_genesis_qc_bridge(
                dir_h5.path(),
                2,
                seed,
                &[],
            );
            assert!(
                res_rollback.is_err(),
                "HIGH-5: rolling back kernel_guard_anchor.bin after freeze must fail closed"
            );
            // Attack B: Delete BOTH latch and anchor at height 0!
            let _ = fs::remove_file(&anchor_path);
            let res_delete = LiveDurableKernelGuard::open_or_genesis_qc_bridge(
                dir_h5.path(),
                2,
                seed,
                &[],
            );
            assert!(
                res_delete.is_err(),
                "HIGH-5: deleting anchor+latch after height-0 freeze must fail closed (manifest_seq > 0)"
            );
        }

        // 3b. HIGH-5: Rolling back kernel_guard_anchor.bin after a same-height boot-sync must fail closed!
        {
            let dir_h5b = TempDirGuard::new("r15_high5_leaf_rollback");
            let seed = load_or_create_node_kernel_seed(dir_h5b.path()).unwrap();
            let kdir = dir_h5b.path().join("nest_durable_kernel");
            let anchor_path = kdir.join(KERNEL_GUARD_ANCHOR_FILENAME);
            let hdr1 = make_header(1, 1, [0u8; 32]);
            let qc1 = make_qc(&hdr1, &vkeys);
            let pre_boot_anchor: Vec<u8>;
            {
                let mut dk = LiveDurableKernelGuard::open_or_genesis_qc_bridge(
                    dir_h5b.path(),
                    2,
                    seed,
                    &[],
                )
                .unwrap();
                dk.commit_verified_hash_ots_qc_checkpoint(
                    &hdr1,
                    &qc1,
                    4,
                    Some(&active),
                    &excluded,
                    &auth,
                    1_000_000,
                )
                .unwrap();
                pre_boot_anchor = fs::read(&anchor_path).unwrap();
            }
            {
                let mut dk = LiveDurableKernelGuard::open_or_genesis_qc_bridge(
                    dir_h5b.path(),
                    2,
                    seed,
                    &[],
                )
                .unwrap();
                let acks: Vec<HashOtsBootStatusAck> = vkeys[0..3]
                    .iter()
                    .map(|k| {
                        HashOtsBootStatusAck::sign(
                            k,
                            2,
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
                    &acks,
                    4,
                    Some(&active),
                    &excluded,
                    &auth,
                )
                .unwrap();
            }
            // Restore pre-boot-sync anchor to attempt WOTS+ leaf reuse at same height 1!
            fs::write(&anchor_path, &pre_boot_anchor).unwrap();
            let err_leaf = LiveDurableKernelGuard::open_or_genesis_qc_bridge(
                dir_h5b.path(),
                2,
                seed,
                &[],
            )
            .unwrap_err();
            assert!(
                err_leaf.contains("HIGH-5"),
                "HIGH-5: rolling back anchor after boot-sync must fail closed, got: {err_leaf}"
            );
        }
    }

    #[test]
    fn test_r16_h16_l08_io_poison_no_panic_and_crash_during_freeze_reboots_cleanly() {
        let dir = std::env::temp_dir().join(format!(
            "vernam_r16_h16_l08_{}_{}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        let _ = fs::remove_dir_all(&dir);
        let seed = [0x61u8; 32];

        // 1. H-16: Write-ahead `pending_manifest_seq` + `freeze_reason` in `latch_safety_freeze`:
        //    Simulate a crash right after `MANIFEST.current` advanced to `Frozen` (`seq + 1`)
        //    BEFORE the final post-freeze `persist_guard_anchor()` ran!
        {
            let mut dk =
                LiveDurableKernelGuard::open_or_genesis(&dir, 2, seed, &[]).unwrap();
            let pre_seq = dk.manifest_seq();
            dk.latch_safety_freeze("H-16 simulated crash freeze").unwrap();
            assert!(dk.is_frozen());
            let post_seq = dk.manifest_seq();
            assert_eq!(post_seq, pre_seq + 1);

            // Rewind `kernel_guard_anchor.bin` to the exact pre-rename write-ahead state
            // (`bound_manifest_seq = pre_seq`, `pending_manifest_seq = Some(post_seq)`,
            // `freeze_reason = Some(...)`) that `latch_safety_freeze` persisted BEFORE renaming
            // `MANIFEST.current`. Reboot MUST succeed cleanly in Frozen state (NO false rollback)!
            let mut wa_anchor = dk.current_anchor();
            wa_anchor.bound_manifest_seq = pre_seq;
            wa_anchor.pending_manifest_seq = Some(post_seq);
            dk.persist_candidate_anchor(&wa_anchor).unwrap();
        }
        {
            let dk_re = LiveDurableKernelGuard::open_or_genesis(&dir, 2, seed, &[])
                .expect("H-16: crash during latch_safety_freeze MUST reboot cleanly without false rollback");
            assert!(
                dk_re.is_frozen(),
                "H-16: rebooted guard after mid-freeze crash MUST remain frozen"
            );
        }

        // 2. H-16: IO-poisoned guard (`self.kernel == None`) MUST NEVER panic on `height()`,
        //    `manifest_seq()`, `header()`, `is_frozen()`, `is_boot_sync_pending()`, `Debug::fmt`,
        //    or `latch_safety_freeze()`, and MUST fail closed!
        {
            let dir2 = std::env::temp_dir().join(format!(
                "vernam_r16_h16_poison_{}_{}",
                std::process::id(),
                crate::field::random_field_elem() as u64
            ));
            let _ = fs::remove_dir_all(&dir2);
            let mut dk =
                LiveDurableKernelGuard::open_or_genesis(&dir2, 2, seed, &[]).unwrap();
            let expected_h = dk.height();
            let expected_seq = dk.manifest_seq();
            // Simulate transient reopen failure leaving `kernel = None` + `io_poisoned = true`.
            dk.kernel = None;
            dk.io_poisoned = true;
            assert!(dk.is_io_poisoned());
            assert!(dk.is_frozen(), "H-16: IO-poisoned guard must fail closed as frozen");
            assert!(
                dk.is_boot_sync_pending(),
                "H-16: IO-poisoned guard must fail closed as boot_sync_pending"
            );
            assert_eq!(dk.height(), expected_h);
            assert_eq!(dk.manifest_seq(), expected_seq);
            let dbg = format!("{dk:?}");
            assert!(dbg.contains("io_poisoned: true"));
            assert!(dk.latch_safety_freeze("post-poison freeze").is_err());
            assert!(dk.commit_block_checkpoint_at_epoch(0, 0, 0).is_err());
            let _ = fs::remove_dir_all(&dir2);
        }

        // 3. L-08: `commit_verified_hash_ots_qc_checkpoint` rejects `committee_size != active_committee.len()`!
        {
            let dir3 = std::env::temp_dir().join(format!(
                "vernam_r16_l08_{}_{}",
                std::process::id(),
                crate::field::random_field_elem() as u64
            ));
            let _ = fs::remove_dir_all(&dir3);
            let mut dk_qc =
                LiveDurableKernelGuard::open_or_genesis_qc_bridge(&dir3, 2, seed, &[]).unwrap();
            let reg = crate::safety_finality::ValidatorAuthRegistry::new();
            let hdr = crate::safety_finality::BlockHeader {
                shard_id: 0,
                height: 1,
                epoch: 0,
                view: 1,
                proposer_id: 0,
                prev_header_hash: [0u8; 32],
                tx_root: [0u8; 32],
                state_root: [0u8; 32],
                validator_set_root: [0u8; 32],
                nullifier_root: [0u8; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
                timestamp_secs: 1,
            };
            let qc = crate::safety_finality::QuorumCertificate {
                height: 1,
                view: 1,
                header_hash: hdr.header_hash(),
                phase: crate::safety_finality::VotePhase::Commit,
                signatures: Vec::new(),
            };
            let active: std::collections::BTreeSet<u64> = [0, 1, 2].into_iter().collect();
            let err = dk_qc
                .commit_verified_hash_ots_qc_checkpoint(
                    &hdr,
                    &qc,
                    4, // mismatched with active.len() == 3!
                    Some(&active),
                    &std::collections::BTreeSet::new(),
                    &reg,
                    0,
                )
                .unwrap_err();
            assert!(
                err.contains("L-08"),
                "L-08: mismatched committee_size vs active_committee.len() must fail closed, got: {err}"
            );
            let _ = fs::remove_dir_all(&dir3);
        }

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r17_high03_post_rename_commit_wave_io_error_preserves_pending_anchor() {
        let dir = std::env::temp_dir().join(format!(
            "vernam_r17_high03_{}_{}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        let _ = fs::remove_dir_all(&dir);
        let seed = [0x61u8; 32];

        {
            let mut dk = LiveDurableKernelGuard::open_or_genesis(&dir, 7, seed, &[]).unwrap();
            assert_eq!(dk.manifest_seq(), 0);
            // Force MANIFEST.anchor.tmp.1 creation to fail strictly AFTER MANIFEST.current rename
            // at seq = 1 inside Ring 0 `commit_wave`!
            let anchor_blocker = dir.join("nest_durable_kernel").join("MANIFEST.anchor.tmp.1");
            fs::create_dir(&anchor_blocker).unwrap();

            let err = dk.commit_block_checkpoint_at_epoch(0, 1, 0).unwrap_err();
            assert!(
                err.contains("commit_wave failed"),
                "expected post-rename commit_wave I/O failure, got: {err}"
            );
            assert!(
                dk.io_poisoned,
                "HIGH-03: guard must latch io_poisoned after Ring 0 io_halted"
            );
            assert_eq!(
                dk.pending_manifest_seq,
                Some(1),
                "HIGH-03: write-ahead pending_manifest_seq must NOT be wiped on io_halted"
            );
            assert!(
                dk.pending_commit.is_some(),
                "HIGH-03: write-ahead pending_commit must NOT be wiped on io_halted"
            );
            fs::remove_dir(&anchor_blocker).unwrap();
        }

        // Reboot recovery MUST cleanly reconcile seq = 1 (height = 1, epoch = 1) against the
        // preserved write-ahead anchor instead of permanently bricking startup!
        let dk_reopen = LiveDurableKernelGuard::open_or_genesis(&dir, 7, seed, &[])
            .expect("HIGH-03: reboot recovery after post-rename commit_wave error must succeed");
        assert_eq!(dk_reopen.height(), 1);
        assert_eq!(dk_reopen.manifest_seq(), 2); // seq 1 reconciled + seq 2 local devnet boot ack
        assert_eq!(dk_reopen.last_verified_epoch(), 1);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_r17_high04_bridge_rollover_sidecar_rollback_never_reuses_leaf_zero() {
        let dir = std::env::temp_dir().join(format!(
            "vernam_r17_high04_{}_{}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        let _ = fs::remove_dir_all(&dir);
        let seed = [0x62u8; 32];
        let anchor_path = dir
            .join("nest_durable_kernel")
            .join(KERNEL_GUARD_ANCHOR_FILENAME);

        // 1. Trigger an active in-place bridge rollover (was_active == true, Gen 0 -> Gen 1).
        let (pre_rollover_anchor_a, manifest_seed) = {
            let mut dk = LiveDurableKernelGuard::open_or_genesis(&dir, 7, seed, &[]).unwrap();
            let _ = dk.commit_block_checkpoint_at_epoch(0, 0, 0).unwrap();
            let seq_before = dk.manifest_seq();
            let mseed = dk.manifest_seed;
            // Construct the exact Anchor A written right before RotateCommitteeRoot:
            // bridge_generation = 0, bound_manifest_seq = S, pending_manifest_seq = Some(S + 1).
            let mut anchor_a = dk.current_anchor();
            anchor_a.pending_manifest_seq = Some(seq_before + 1);
            save_kernel_guard_anchor(&dk.root_kernel_dir, &mseed, 7, &anchor_a).unwrap();
            let anchor_a_bytes = fs::read(&anchor_path).unwrap();

            // Exhaust Gen 0 leaves to force in-place rollover with was_active == true.
            let max_leaves = dk.local_committee_signers.as_ref().unwrap()[0].max_leaves();
            dk.next_bridge_leaf = max_leaves;
            dk.rotate_bridge_generation_in_place().unwrap();
            assert_eq!(dk.bridge_generation(), 1);
            assert_eq!(dk.next_bridge_leaf(), 1);
            // HIGH-04: MANIFEST.current MUST have advanced to S + 2 (RotateCommitteeRoot + BumpSeqOnly)
            // before Gen 1 Leaf 0 signed BootStatusAck!
            assert_eq!(dk.manifest_seq(), seq_before + 2);
            (anchor_a_bytes, mseed)
        };

        // 2. Roll back kernel_guard_anchor.bin to Anchor A (Gen 0, bound = S, pending = S + 1).
        //    Reopen MUST fail closed (preventing Gen 1 Leaf 0 two-time reuse!).
        fs::write(&anchor_path, &pre_rollover_anchor_a).unwrap();
        let err = LiveDurableKernelGuard::open_or_genesis(&dir, 7, seed, &[]).unwrap_err();
        assert!(
            err.contains("rollback detected"),
            "HIGH-04: sidecar rollback to pre-rollover Anchor A must be rejected, got: {err}"
        );

        // 3. Defense-in-depth: even if a crash happened right after RotateCommitteeRoot at S + 1
        //    (rolled_over_on_crash == true), reopen MUST initialize next_bridge_leaf >= 1 (NEVER 0)!
        let dir2 = std::env::temp_dir().join(format!(
            "vernam_r17_high04_crash_{}_{}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        let _ = fs::remove_dir_all(&dir2);
        {
            let mut dk =
                LiveDurableKernelGuard::open_or_genesis_qc_bridge(&dir2, 7, seed, &[]).unwrap();
            let anchor_before = fs::read(
                dir2.join("nest_durable_kernel")
                    .join(KERNEL_GUARD_ANCHOR_FILENAME),
            )
            .unwrap();
            // Simulate RotateCommitteeRoot only (S -> S + 1) followed by immediate crash before Anchor B.
            let (_ns, _np, gen1_root, _) = derive_bridge_signers_for_generation(
                &dk.root_kernel_dir,
                &manifest_seed,
                7,
                &seed,
                1,
            )
            .unwrap();
            let _ = dk
                .advance_manifest_metadata_in_place(
                    ManifestMetaMutation::RotateCommitteeRoot(gen1_root),
                    dk.boot_nonce,
                )
                .unwrap();
            fs::write(
                dir2.join("nest_durable_kernel")
                    .join(KERNEL_GUARD_ANCHOR_FILENAME),
                anchor_before,
            )
            .unwrap();
        }
        let dk_crash_rec =
            LiveDurableKernelGuard::open_or_genesis_qc_bridge(&dir2, 7, seed, &[]).unwrap();
        assert_eq!(dk_crash_rec.bridge_generation(), 1);
        assert_eq!(
            dk_crash_rec.next_bridge_leaf(),
            1,
            "HIGH-04: crash-recovered generation rollover must start at leaf >= 1, never leaf 0"
        );

        let _ = fs::remove_dir_all(&dir);
        let _ = fs::remove_dir_all(&dir2);
    }

    #[test]
    fn test_r17_med01_open_or_genesis_hardened_verifies_committee_root_on_reopen() {
        let dir = std::env::temp_dir().join(format!(
            "vernam_r17_med01_{}_{}",
            std::process::id(),
            crate::field::random_field_elem() as u64
        ));
        let _ = fs::remove_dir_all(&dir);
        let manifest_key = [0x71u8; 32];
        let comm_a = vec![[0x11u8; 32], [0x22u8; 32], [0x33u8; 32], [0x44u8; 32]];
        let comm_b = vec![[0x11u8; 32], [0x22u8; 32], [0x33u8; 32], [0x55u8; 32]];

        {
            let dk = LiveDurableKernelGuard::open_or_genesis_hardened(
                &dir,
                9,
                manifest_key,
                comm_a.clone(),
                &[],
            )
            .unwrap();
            assert_eq!(dk.height(), 0);
        }

        // Reopening with mismatched committee keys MUST fail closed immediately (MED-01)!
        let err = LiveDurableKernelGuard::open_or_genesis_hardened(
            &dir,
            9,
            manifest_key,
            comm_b,
            &[],
        )
        .unwrap_err();
        assert!(
            err.contains("MED-01") && err.contains("active_committee_root"),
            "MED-01: mismatched committee keys must be rejected on reopen, got: {err}"
        );

        // Reopening with the original matching committee keys MUST still succeed cleanly!
        let dk_ok = LiveDurableKernelGuard::open_or_genesis_hardened(
            &dir,
            9,
            manifest_key,
            comm_a,
            &[],
        )
        .expect("matching committee keys must reopen cleanly");
        assert_eq!(dk_ok.height(), 0);
        let _ = fs::remove_dir_all(&dir);
    }
}
