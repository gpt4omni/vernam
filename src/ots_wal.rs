//! Crash-Safe Burn-Before-Sign Monotonic WAL Keystore (`OtsKeystoreWal`) for Vernam (`VRNM`).
//!
//! Zero external crates, zero `unsafe` code.
//!
//! # Two-Time-Signature Prevention Guarantees
//! Reusing a single WOTS+ leaf across two **distinct** messages leaks intermediate hash chain
//! preimages. `OtsKeystoreWal` enforces 5 interlocking crash-safety barriers:
//! 1. **Exclusive Process Lock (`.ots.lock`)**: Atomic `OpenOptions::create_new(true)` prevents
//!    two concurrent CLI processes from ever racing on the same leaf index.
//! 2. **Burn-Before-Sign WAL (`ots_state.wal`, mode `0600`)**: Every signature appends a
//!    MAC-authenticated `[0xD1 | leaf_index | !leaf_index | seq | tx_hash | record_mac]` record
//!    and calls `File::sync_all()` (`fsync`) **STRICTLY BEFORE** computing any WOTS+ chain!
//! 3. **Fail-Closed WAL Integrity**: Missing WAL for an existing keystore or any mid-WAL tampering
//!    fails closed (`OtsError::CorruptKeystore`); only incomplete torn trailing EOF bytes are
//!    truncated cleanly on crash recovery.
//! 4. **Backup-Restore Fast-Forward Guard**: When an online watch-only node supplies the on-chain
//!    `min_unused_leaf` high-water mark, `OtsKeystoreWal` automatically fast-forwards and `fsync`s
//!    its WAL to `max(local_next, min_unused_leaf)` BEFORE signing - preventing accidental leaf
//!    reuse after restoring an older wallet backup!
//! 5. **Idempotent Crash-Retry Safety**: If a crash occurred immediately after WAL `fsync` and
//!    before emitting the signed transaction, re-signing the **exact identical `tx_hash`** re-derives
//!    the bit-identical deterministic signature (zero extra preimages revealed), whereas ANY
//!    different `tx_hash` strictly burns the next unused leaf.
//!
//! Optional at-rest encryption protects `(sk_seed, sk_prf)` using a pure-Rust iterated `SHA3-256`
//! KDF + `SHAKE256` stream cipher + `SHA3-256` encrypt-then-MAC tag.

use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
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

/// Maximum leaf fast-forward delta synced through `vernam_persist::OtsWalStore` in a single
/// operation (`L-17`: prevents multi-hour per-leaf `fsync` DoS on large `H=20` jumps).
pub const MAX_FAST_FORWARD_SYNC_DELTA: u64 = 4_096;

use crate::address::{Network, VernamAddress};
use crate::field::zeroize_slice;
use crate::hw_entropy::discover_best_entropy_source;
use crate::keccak::{Sha3_256, ct_eq_32, shake256};
use crate::ots_sig::{
    AuthTier, OtsError, OtsMerkleTree, OtsPublicKey, OtsSecretSeed, OtsSignature, SignedTx,
    TxAuthProof, TxDomain, UnsignedTx, VernamSigner, uss_share_enrollment_message,
};
use crate::qkd::EntropySource;
use crate::uss_it::{UssVerifierShare, UssWalBook};

const KEYSTORE_FILENAME: &str = "ots_keystore.bin";
const WAL_FILENAME: &str = "ots_state.wal";
const HWM_FILENAME: &str = "ots_hwm.bin";
const CACHE_FILENAME: &str = "ots_tree.cache";
const LOCK_FILENAME: &str = ".ots.lock";
/// Non-colliding subdirectory for the Ring 2 sealed [`vernam_persist::OtsWalStore`] (`CRIT-01`).
const NEST_OTS_WAL_DIR: &str = "nest_ots_wal";

const HWM_MAGIC: &[u8; 8] = b"VRNMHW01";
const HWM_RECORD_LEN: usize = 8 + 4 + 4 + 4 + 4 + 32; // 56 bytes

const KEYSTORE_MAGIC: &[u8; 8] = b"VRNMOTS1";
const KEYSTORE_VERSION: u32 = 1;
const FLAG_ENCRYPTED: u32 = 0x0000_0001;
const KEYSTORE_LEN: usize = 8 + 4 + 4 + 4 + 1 + 1 + 2 + 32 + 32 + 32 + 64 + 32; // 216 bytes

const WAL_MAGIC: &[u8; 8] = b"VRNMOW01";
const WAL_HEADER_LEN: u64 = 8;
const WAL_OP_SIGN_BURN: u8 = 0xD1;
const WAL_OP_FAST_FORWARD: u8 = 0xD2;
/// Distinct WAL opcode for `AuthTier::HybridDual` burns (C-02): clears `last_signed` so an
/// `OtsHash` retry can never collide with a `HybridDual` leaf and cause two-time WOTS+ reuse.
const WAL_OP_SIGN_BURN_HYBRID: u8 = 0xD3;
const WAL_RECORD_LEN: usize = 1 + 4 + 4 + 4 + 32 + 32; // 77 bytes

/// Minimum memory-hard `SHA3-256` KDF rounds when a passphrase is supplied (L-08).
pub const MIN_KDF_ROUNDS: u32 = 256;

/// Default memory-hard `SHA3-256` KDF rounds for passphrase-protected keystores.
pub const DEFAULT_KDF_ROUNDS: u32 = 50_000;

/// Hard upper cap on untrusted `kdf_rounds` read from keystore headers before MAC check (M-05).
pub const MAX_KDF_ROUNDS: u32 = 1_000_000;

/// Compute the tier-bound WAL idempotency digest over the exact message passed to `sign_leaf_raw`
/// (closing C-02: prevents cross-tier WOTS+ leaf reuse on the same `UnsignedTx`).
fn wal_sign_digest(
    tier: AuthTier,
    domain: TxDomain,
    chain_id: u64,
    signed_msg: &[u8],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_WAL_SIGN_V2");
    h.update(&[tier.to_u8(), domain.to_u8()]);
    h.update(&chain_id.to_be_bytes());
    h.update(signed_msg);
    h.finalize()
}

/// Public watch-only export emitted during offline keygen (holds ZERO spend secrets!).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WatchOnlyExport {
    pub network: Network,
    pub address: VernamAddress,
    pub pubkey: OtsPublicKey,
    /// Optional domain-isolated view key for watch-only shielded scanning (never grants spend rights).
    pub view_key: Option<[u8; 32]>,
    pub total_leaves: u32,
}

/// Kernel-managed exclusive advisory file lock (`File::try_lock` / `flock`), automatically
/// released by the OS on drop or `SIGKILL` (eliminating stale-lock deadlocks, M-06).
struct OtsLockGuard {
    _file: File,
}

impl OtsLockGuard {
    fn acquire(dir: &Path) -> Result<Self, OtsError> {
        // LOW-4: Reject symlinked keystore directories BEFORE creating/opening any lock file,
        // and tighten pre-existing directory permissions to owner-only `0o700`.
        if let Ok(meta) = fs::symlink_metadata(dir) {
            if meta.file_type().is_symlink() {
                return Err(OtsError::CorruptKeystore(format!(
                    "LOW-4: keystore directory {} must not be a symlink",
                    dir.display()
                )));
            }
            if !meta.file_type().is_dir() {
                return Err(OtsError::CorruptKeystore(format!(
                    "LOW-4: keystore path {} is not a directory",
                    dir.display()
                )));
            }
            #[cfg(unix)]
            fs::set_permissions(dir, fs::Permissions::from_mode(0o700))?;
        } else {
            // L-19: Create directory directly with owner-only `0o700` mode (no `0755 -> 0700` race).
            let mut builder = fs::DirBuilder::new();
            builder.recursive(true);
            #[cfg(unix)]
            builder.mode(0o700);
            builder.create(dir)?;
        }
        let path = dir.join(LOCK_FILENAME);
        let mut opts = OpenOptions::new();
        opts.read(true).write(true).create(true);
        #[cfg(unix)]
        {
            opts.mode(0o600);
            if UNIX_O_NOFOLLOW != 0 {
                opts.custom_flags(UNIX_O_NOFOLLOW);
            }
        }
        let file = opts.open(&path)?;
        if !file.metadata()?.file_type().is_file() {
            return Err(OtsError::CorruptKeystore(format!(
                "L-19: keystore lock {} is not a regular file",
                path.display()
            )));
        }
        #[cfg(unix)]
        file.set_permissions(fs::Permissions::from_mode(0o600))?;
        file.try_lock().map_err(|_| {
            OtsError::LockContention(format!(
                "keystore lock {} is already held by another process",
                path.display()
            ))
        })?;
        Ok(Self { _file: file })
    }
}

/// Crash-safe air-gapped OTS Merkle Tree keystore with monotonic burn-before-sign WAL
/// backed by the Ring 2 sealed [`vernam_persist::OtsWalStore`] (`CRIT-01`).
pub struct OtsKeystoreWal {
    dir: PathBuf,
    _lock: OtsLockGuard,
    network: Network,
    /// MAC-authenticated minimum required [`AuthTier`] persisted in `ots_keystore.bin` (H-02).
    auth_tier: AuthTier,
    seed: OtsSecretSeed,
    tree: OtsMerkleTree,
    wal_mac_key: [u8; 32],
    wal_file: File,
    /// Ring 2 sealed OTS WAL minting move-only [`vernam_persist::OneTimeOtsLeaf`] tokens.
    nest_wal: vernam_persist::OtsWalStore,
    next_leaf_index: u32,
    next_wal_seq: u32,
    /// Most recently committed `(leaf_index, tx_hash)` for idempotent crash-retry safety.
    last_signed: Option<(u32, [u8; 32])>,
    /// L-9: Latched `true` if `ots_state.wal` fails after `nest_wal` already burned a leaf,
    /// forcing reload so repeated I/O errors can never push `nest_wal` >= 2 leaves ahead.
    io_halted: bool,
}

impl OtsKeystoreWal {
    /// Create a brand-new `OtsKeystoreWal` **100% offline** using hardware QRNG / OS entropy.
    pub fn create_offline(
        dir: impl AsRef<Path>,
        network: Network,
        tree_height: u8,
        passphrase: Option<&[u8]>,
    ) -> Result<Self, OtsError> {
        Self::create_offline_with_tier(dir, network, tree_height, AuthTier::OtsHash, passphrase)
    }

    /// Create a brand-new `OtsKeystoreWal` **100% offline** with an explicit MAC-authenticated
    /// [`AuthTier`] persisted inside `ots_keystore.bin` (closing H-02).
    pub fn create_offline_with_tier(
        dir: impl AsRef<Path>,
        network: Network,
        tree_height: u8,
        auth_tier: AuthTier,
        passphrase: Option<&[u8]>,
    ) -> Result<Self, OtsError> {
        let seed = OtsSecretSeed::generate_offline();
        Self::create_from_seed_with_kdf_and_tier(
            dir,
            seed,
            network,
            tree_height,
            auth_tier,
            passphrase,
            DEFAULT_KDF_ROUNDS,
        )
    }

    /// Deterministically create/recover an `OtsKeystoreWal` offline from a 32-byte recovery seed.
    pub fn from_master_seed_offline(
        dir: impl AsRef<Path>,
        master_seed: &[u8; 32],
        network: Network,
        tree_height: u8,
        passphrase: Option<&[u8]>,
    ) -> Result<Self, OtsError> {
        let seed = OtsSecretSeed::from_master_seed(master_seed);
        Self::create_from_seed_with_kdf_and_tier(
            dir,
            seed,
            network,
            tree_height,
            AuthTier::OtsHash,
            passphrase,
            DEFAULT_KDF_ROUNDS,
        )
    }

    /// Create a keystore from an explicit [`OtsSecretSeed`] and configurable KDF iteration count.
    ///
    /// Fails closed if `ots_keystore.bin` or `ots_state.wal` already exists in `dir` so re-running
    /// keygen or deterministic recovery can NEVER silently reset `next_leaf_index` to 0 (M-03).
    pub fn create_from_seed_with_kdf(
        dir: impl AsRef<Path>,
        seed: OtsSecretSeed,
        network: Network,
        tree_height: u8,
        passphrase: Option<&[u8]>,
        kdf_rounds: u32,
    ) -> Result<Self, OtsError> {
        Self::create_from_seed_with_kdf_and_tier(
            dir,
            seed,
            network,
            tree_height,
            AuthTier::OtsHash,
            passphrase,
            kdf_rounds,
        )
    }

    /// Create a keystore from an explicit [`OtsSecretSeed`], KDF rounds, and MAC-authenticated
    /// [`AuthTier`] persisted in `ots_keystore.bin` (closing H-02).
    pub fn create_from_seed_with_kdf_and_tier(
        dir: impl AsRef<Path>,
        seed: OtsSecretSeed,
        network: Network,
        tree_height: u8,
        auth_tier: AuthTier,
        passphrase: Option<&[u8]>,
        kdf_rounds: u32,
    ) -> Result<Self, OtsError> {
        #[cfg(feature = "mainnet")]
        if passphrase.is_none() {
            return Err(OtsError::InvalidEncoding(
                "H-05: mainnet builds require a non-empty passphrase for OtsKeystoreWal; plaintext keystores are forbidden on mainnet"
                    .into(),
            ));
        }
        if let Some(pw) = passphrase
            && pw.is_empty()
        {
            return Err(OtsError::InvalidEncoding(
                "keystore passphrase must not be empty".into(),
            ));
        }
        if kdf_rounds > MAX_KDF_ROUNDS {
            return Err(OtsError::InvalidEncoding(format!(
                "kdf_rounds {kdf_rounds} exceeds MAX_KDF_ROUNDS ({MAX_KDF_ROUNDS})"
            )));
        }
        if passphrase.is_some() && kdf_rounds < MIN_KDF_ROUNDS {
            return Err(OtsError::InvalidEncoding(format!(
                "kdf_rounds {kdf_rounds} below MIN_KDF_ROUNDS ({MIN_KDF_ROUNDS}) for encrypted keystore"
            )));
        }
        let dir = dir.as_ref().to_path_buf();
        let lock = OtsLockGuard::acquire(&dir)?;

        let ks_path = dir.join(KEYSTORE_FILENAME);
        let wal_path = dir.join(WAL_FILENAME);
        let hwm_path = dir.join(HWM_FILENAME);
        let nest_dir = dir.join(NEST_OTS_WAL_DIR);
        // M-21: Also check `nest_ots_wal/` BEFORE writing any top-level files!
        if ks_path.exists() || wal_path.exists() || hwm_path.exists() || nest_dir.exists() {
            return Err(OtsError::CorruptKeystore(format!(
                "keystore, WAL, HWM anchor, or nest_ots_wal already exists in {} (refusing to overwrite and risk WOTS+ leaf reuse)",
                dir.display()
            )));
        }

        let pub_seed = seed.derive_pub_seed();
        let tree = OtsMerkleTree::from_seed(&seed, pub_seed, tree_height)?;
        let pk = tree.public_key();

        let mut salt = [0u8; 32];
        let mut entropy = discover_best_entropy_source();
        if entropy.fill_random(&mut salt).is_err() {
            crate::field::fill_os_random(&mut salt);
        }

        let mut ks_bytes =
            encode_keystore_file(&seed, &pk, network, auth_tier, &salt, passphrase, kdf_rounds);
        let ks_write_res = write_atomic_owner_file(&ks_path, &ks_bytes);
        zeroize_slice(&mut ks_bytes);
        ks_write_res?;

        // Initialize companion append-only WAL file (`0600`, create_new) with magic header + fsync.
        let mut wal_file = open_owner_create_new(&wal_path)?;
        wal_file.write_all(WAL_MAGIC)?;
        wal_file.sync_all()?;
        sync_dir(&dir)?;

        // LOW-4: RAII zeroizing wrapper ensures `wal_mac_key` is always volatile-zeroized even if
        // `OtsWalStore::open` or `persist_hwm_anchor` returns an early `Err(...)`.
        struct ZeroizeBytes32([u8; 32]);
        impl Drop for ZeroizeBytes32 {
            fn drop(&mut self) {
                zeroize_slice(&mut self.0);
            }
        }
        let wal_mac_guard = ZeroizeBytes32(derive_wal_mac_key(&seed));
        // Initialize Ring 2 sealed OtsWalStore in non-colliding `nest_ots_wal/` subdirectory (CRIT-01).
        let mut nest_seed = derive_nest_ots_wal_seed(&wal_mac_guard.0);
        let nest_wal = vernam_persist::OtsWalStore::open(
            dir.join(NEST_OTS_WAL_DIR),
            network.chain_id(),
            nest_seed,
        )
        .map_err(|e| {
            zeroize_slice(&mut nest_seed);
            OtsError::CorruptKeystore(format!("nest OtsWalStore init failed: {e:?}"))
        })?;
        zeroize_slice(&mut nest_seed);

        // Initialize companion MAC-authenticated monotonic HWM anchor atomically
        // (tmp + sync_all + rename + dir sync_all) so WAL truncation rollback fails closed.
        persist_hwm_anchor(&dir, 0, 0, &wal_mac_guard.0)?;

        // Persist public Merkle tree cache so subsequent opens/signs are instant (< 1 ms).
        let cache_bytes = tree.to_cache_bytes();
        let _ = write_atomic_owner_file(&dir.join(CACHE_FILENAME), &cache_bytes);

        let wal_mac_key = wal_mac_guard.0;
        drop(wal_mac_guard);
        Ok(Self {
            dir,
            _lock: lock,
            network,
            auth_tier,
            seed,
            tree,
            wal_mac_key,
            wal_file,
            nest_wal,
            next_leaf_index: 0,
            next_wal_seq: 0,
            last_signed: None,
            io_halted: false,
        })
    }

    /// Open and crash-recover an existing `OtsKeystoreWal`, authenticating the keystore MAC,
    /// replaying & verifying every WAL record, truncating only torn EOF bytes, and failing closed
    /// on missing WAL or mid-WAL tampering.
    pub fn open(dir: impl AsRef<Path>, passphrase: Option<&[u8]>) -> Result<Self, OtsError> {
        #[cfg(feature = "mainnet")]
        if passphrase.is_none() {
            return Err(OtsError::InvalidEncoding(
                "H-05: mainnet builds require a non-empty passphrase for OtsKeystoreWal; plaintext keystores are forbidden on mainnet"
                    .into(),
            ));
        }
        if let Some(pw) = passphrase
            && pw.is_empty()
        {
            return Err(OtsError::InvalidEncoding(
                "keystore passphrase must not be empty".into(),
            ));
        }
        let dir = dir.as_ref().to_path_buf();
        let lock = OtsLockGuard::acquire(&dir)?;

        // M-10: Bounded regular-file O_NOFOLLOW reads (never raw fs::read or TOCTOU exists()).
        let ks_path = dir.join(KEYSTORE_FILENAME);
        let mut ks_raw = read_owner_file_bounded(&ks_path, KEYSTORE_LEN as u64, true)?;
        let decoded = decode_keystore_file(&ks_raw, passphrase);
        zeroize_slice(&mut ks_raw);
        let (seed, pk, network, auth_tier) = decoded?;

        let wal_mac_key_guard = crate::ct_hardening::ZeroizeBuf::new(derive_wal_mac_key(&seed));
        let hwm_path = dir.join(HWM_FILENAME);
        let hwm_raw = match read_owner_file_bounded(&hwm_path, HWM_RECORD_LEN as u64, true) {
            Ok(bytes) => bytes,
            Err(OtsError::Io(e)) if e.kind() == io::ErrorKind::NotFound => {
                return Err(OtsError::CorruptKeystore(
                    "ots_hwm.bin missing for existing keystore (refusing to risk WAL truncation rollback)"
                        .into(),
                ));
            }
            Err(e) => return Err(e),
        };
        let (anchor_next_leaf, anchor_next_seq) =
            parse_and_verify_hwm_anchor(&hwm_raw, wal_mac_key_guard.as_bytes())?;

        let wal_path = dir.join(WAL_FILENAME);
        let mut wal_file = match open_owner_rw(&wal_path, false) {
            Ok(f) => f,
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                return Err(OtsError::CorruptKeystore(
                    "ots_state.wal missing for existing keystore (refusing to risk leaf reuse)"
                        .into(),
                ));
            }
            Err(e) => return Err(e.into()),
        };
        let wal_len = wal_file.metadata()?.len();
        if wal_len < WAL_HEADER_LEN {
            return Err(OtsError::CorruptKeystore("ots_state.wal shorter than magic header".into()));
        }
        let mut wal_hdr = [0u8; WAL_HEADER_LEN as usize];
        wal_file.seek(SeekFrom::Start(0))?;
        wal_file.read_exact(&mut wal_hdr)?;
        if &wal_hdr != WAL_MAGIC {
            return Err(OtsError::CorruptKeystore("invalid ots_state.wal magic".into()));
        }

        let wal_body = wal_len - WAL_HEADER_LEN;
        let num_recs = wal_body / WAL_RECORD_LEN as u64;
        let mut valid_end = WAL_HEADER_LEN;
        let mut rec_buf = [0u8; WAL_RECORD_LEN];

        let mut next_leaf_index: u32 = 0;
        let mut next_wal_seq: u32 = 0;
        let mut last_signed: Option<(u32, [u8; 32])> = None;

        for i in 0..num_recs {
            if let Err(e) = wal_file.read_exact(&mut rec_buf) {
                zeroize_slice(&mut rec_buf);
                return Err(e.into());
            }
            let parsed =
                parse_and_verify_wal_record(&rec_buf, wal_mac_key_guard.as_bytes(), next_wal_seq);
            zeroize_slice(&mut rec_buf);
            match parsed {
                Ok((op, leaf_idx, tx_hash)) => {
                    if leaf_idx >= pk.max_signatures() {
                        return Err(OtsError::CorruptKeystore(format!(
                            "WAL leaf_index {leaf_idx} exceeds tree capacity {}",
                            pk.max_signatures()
                        )));
                    }
                    let advanced = leaf_idx.saturating_add(1);
                    if advanced > next_leaf_index {
                        next_leaf_index = advanced;
                    }
                    if op == WAL_OP_SIGN_BURN {
                        last_signed = Some((leaf_idx, tx_hash));
                    } else {
                        last_signed = None;
                    }
                    next_wal_seq = next_wal_seq.saturating_add(1);
                    valid_end = WAL_HEADER_LEN + (i + 1) * WAL_RECORD_LEN as u64;
                }
                Err(msg) => {
                    // C-18: NEVER silently truncate a corrupted full-length WAL record!
                    // Doing so would roll back `next_leaf_index` and guarantee WOTS+ key reuse.
                    return Err(OtsError::CorruptKeystore(format!(
                        "corrupt full-length WAL record #{i}: {msg} (refusing to roll back leaf index)"
                    )));
                }
            }
        }

        // Truncate ONLY strictly partial trailing bytes (`wal_body % WAL_RECORD_LEN != 0`)
        // after every full-length WAL record has authenticated cleanly.
        if valid_end != wal_len {
            wal_file.set_len(valid_end)?;
            wal_file.sync_all()?;
        }

        // Cross-check replayed WAL state against the MAC-authenticated monotonic HWM anchor.
        // Any truncation or rollback of `ots_state.wal` (e.g., truncating back to byte 8 after
        // leaves were burned) MUST fail closed instead of resetting `next_leaf_index`!
        if next_leaf_index < anchor_next_leaf || next_wal_seq < anchor_next_seq {
            return Err(OtsError::CorruptKeystore(format!(
                "ots_state.wal truncation/rollback detected: WAL (next_leaf={next_leaf_index}, seq={next_wal_seq}) lags authenticated ots_hwm.bin anchor (next_leaf={anchor_next_leaf}, seq={anchor_next_seq})"
            )));
        }
        // Forward-heal anchor if a crash happened strictly between WAL sync_all and HWM rename.
        if next_leaf_index > anchor_next_leaf || next_wal_seq > anchor_next_seq {
            persist_hwm_anchor(
                &dir,
                next_leaf_index,
                next_wal_seq,
                wal_mac_key_guard.as_bytes(),
            )?;
        }

        // Load public Merkle tree cache if valid (M-10: bounded regular-file O_NOFOLLOW read),
        // else deterministically rebuild from `seed`.
        let cache_path = dir.join(CACHE_FILENAME);
        let expected_cache_len = crate::ots_sig::OTS_PUBKEY_BYTES
            + (((1usize << (pk.tree_height as usize + 1)) - 1) * 32);
        let tree = match read_owner_file_bounded(&cache_path, expected_cache_len as u64, false)
            .ok()
            .and_then(|b| OtsMerkleTree::from_cache_bytes(&b).ok())
        {
            Some(t) if t.public_key() == pk => t,
            _ => {
                let rebuilt = OtsMerkleTree::from_seed(&seed, pk.pub_seed, pk.tree_height)?;
                if rebuilt.public_key() != pk {
                    return Err(OtsError::CorruptKeystore(
                        "rebuilt Merkle root does not match keystore public key".into(),
                    ));
                }
                let _ = write_atomic_owner_file(&cache_path, &rebuilt.to_cache_bytes());
                rebuilt
            }
        };

        let wal_mac_key = *wal_mac_key_guard.as_bytes();
        drop(wal_mac_key_guard);

        // M-21: Open existing Ring 2 sealed OtsWalStore strictly via `open_existing` so a deleted
        // or missing `nest_ots_wal/` directory fails closed instead of silently re-initializing at
        // genesis leaf 0 and syncing to a rolled-back top-level WAL.
        let mut nest_seed = derive_nest_ots_wal_seed(&wal_mac_key);
        let mut nest_wal = vernam_persist::OtsWalStore::open_existing(
            dir.join(NEST_OTS_WAL_DIR),
            network.chain_id(),
            nest_seed,
        )
        .map_err(|e| {
            zeroize_slice(&mut nest_seed);
            OtsError::CorruptKeystore(format!("nest OtsWalStore open_existing failed: {e:?}"))
        })?;
        zeroize_slice(&mut nest_seed);

        let nest_next = nest_wal.next_leaf_index();
        if nest_next > (next_leaf_index as u64).saturating_add(1) {
            return Err(OtsError::CorruptKeystore(format!(
                "ots_state.wal rollback detected against nest_ots_wal: local next_leaf={next_leaf_index}, nest_wal={nest_next}"
            )));
        }
        if nest_next > next_leaf_index as u64 {
            // HIGH-02: Crash strictly between `nest_wal` burn (`k -> k + 1`) and `ots_state.wal`
            // append. Forward-heal BOTH `ots_state.wal` (append + fsync `WAL_OP_FAST_FORWARD`)
            // AND `ots_hwm.bin` atomically so a subsequent reopen never bricks with a WAL-vs-HWM
            // mismatch while NEVER reusing the burned leaf!
            let healed = u32::try_from(nest_next).map_err(|_| OtsError::TreeExhausted)?;
            if healed > pk.max_signatures() {
                return Err(OtsError::CorruptKeystore(format!(
                    "nest_ots_wal next_leaf {healed} exceeds tree capacity {}",
                    pk.max_signatures()
                )));
            }
            let target_burned = healed - 1;
            let rec = encode_wal_record(
                WAL_OP_FAST_FORWARD,
                target_burned,
                next_wal_seq,
                &[0u8; 32],
                &wal_mac_key,
            );
            let prev_len = wal_file.metadata()?.len();
            let heal_write = (|| -> io::Result<()> {
                wal_file.seek(SeekFrom::End(0))?;
                wal_file.write_all(&rec)?;
                wal_file.sync_all()?;
                Ok(())
            })();
            if let Err(e) = heal_write {
                let _ = wal_file.set_len(prev_len);
                let _ = wal_file.sync_all();
                return Err(e.into());
            }
            next_wal_seq = next_wal_seq.checked_add(1).ok_or(OtsError::TreeExhausted)?;
            next_leaf_index = healed;
            last_signed = None;
            persist_hwm_anchor(&dir, next_leaf_index, next_wal_seq, &wal_mac_key)?;
        } else {
            // L-17: Bound per-open nest_wal forward-sync delta to avoid multi-hour fsync DoS.
            let delta = (next_leaf_index as u64).saturating_sub(nest_wal.next_leaf_index());
            if delta > MAX_FAST_FORWARD_SYNC_DELTA {
                return Err(OtsError::CorruptKeystore(format!(
                    "L-17: nest_ots_wal forward-sync delta {delta} exceeds MAX_FAST_FORWARD_SYNC_DELTA ({MAX_FAST_FORWARD_SYNC_DELTA})"
                )));
            }
            while nest_wal.next_leaf_index() < next_leaf_index as u64 {
                let _ = nest_wal
                    .burn_leaf_and_fsync([0u8; 32], auth_tier.to_u8())
                    .map_err(|e| {
                        OtsError::CorruptKeystore(format!(
                            "nest OtsWalStore forward-sync failed: {e:?}"
                        ))
                    })?;
            }
        }

        Ok(Self {
            dir,
            _lock: lock,
            network,
            auth_tier,
            seed,
            tree,
            wal_mac_key,
            wal_file,
            nest_wal,
            next_leaf_index,
            next_wal_seq,
            last_signed,
            io_halted: false,
        })
    }

    /// Keystore directory path.
    #[inline]
    pub fn dir(&self) -> &Path {
        &self.dir
    }

    /// Configured network (`Mainnet` or `Testnet`).
    #[inline]
    pub fn network(&self) -> Network {
        self.network
    }

    /// MAC-authenticated minimum required [`AuthTier`] persisted in `ots_keystore.bin` (H-02).
    #[inline]
    pub fn auth_tier(&self) -> AuthTier {
        self.auth_tier
    }

    /// 66-byte public key of this Merkle tree.
    #[inline]
    pub fn public_key(&self) -> OtsPublicKey {
        self.tree.public_key()
    }

    /// Deterministic offline [`VernamAddress`] (`vrnm1...` / `tvrnm1...`).
    #[inline]
    pub fn address(&self) -> VernamAddress {
        self.tree.address()
    }

    /// Domain-isolated 32-byte view key (grants watch-only scanning only; zero spend authority).
    #[inline]
    pub fn view_key(&self) -> [u8; 32] {
        self.seed.view_key()
    }

    /// Next unburned one-time leaf index.
    #[inline]
    pub fn next_leaf_index(&self) -> u32 {
        self.next_leaf_index
    }

    /// Number of unused one-time signatures remaining in this Merkle tree.
    #[inline]
    pub fn remaining_signatures(&self) -> u32 {
        self.tree
            .public_key()
            .max_signatures()
            .saturating_sub(self.next_leaf_index)
    }

    /// Export safe watch-only public metadata (contains ZERO spend keys!).
    pub fn export_watch_only(&self, include_view_key: bool) -> WatchOnlyExport {
        WatchOnlyExport {
            network: self.network,
            address: self.address(),
            pubkey: self.public_key(),
            view_key: if include_view_key {
                Some(self.view_key())
            } else {
                None
            },
            total_leaves: self.public_key().max_signatures(),
        }
    }

    /// Backup-restore guard: durably advance the monotonic WAL high-water mark to at least
    /// `min_unused_leaf` (`fsync`ed) so restored backups never reuse leaves already spent on-chain.
    ///
    /// H-04 / H-22: By default (`allow_emergency_leaf = false`), strictly reserves the final leaf
    /// (`max_leaves - 1`, whenever `max_leaves >= 2`) exclusively for `UnsignedTx` emergency
    /// `TxDomain::KeyRotate` transactions.
    pub fn fast_forward_to(&mut self, min_unused_leaf: u32) -> Result<(), OtsError> {
        self.fast_forward_to_with_emergency(min_unused_leaf, false)
    }

    /// Backup-restore guard with explicit emergency `KeyRotate` leaf permission (H-22).
    ///
    /// When `allow_emergency_leaf` is `true` (used strictly by `UnsignedTx` with
    /// `TxDomain::KeyRotate`), permits advancing up to `max_leaves - 1` so an emergency key
    /// rotation on a backup-restored wallet is never bricked.
    pub fn fast_forward_to_with_emergency(
        &mut self,
        min_unused_leaf: u32,
        allow_emergency_leaf: bool,
    ) -> Result<(), OtsError> {
        if self.io_halted {
            return Err(OtsError::CorruptKeystore(
                "OtsKeystoreWal halted after WAL I/O failure; reopen keystore to recover".into(),
            ));
        }
        if min_unused_leaf <= self.next_leaf_index {
            return Ok(());
        }
        let max_leaves = self.tree.public_key().max_signatures();
        let limit = if allow_emergency_leaf || max_leaves < 2 {
            max_leaves
        } else {
            max_leaves - 1
        };
        if min_unused_leaf >= limit {
            return Err(OtsError::TreeExhausted);
        }
        // L-17: Enforce bounded per-call fast-forward delta BEFORE writing WAL_OP_FAST_FORWARD so
        // an extreme H=20 jump cannot trigger multi-hour single-leaf fsync DoS.
        let sync_delta = (min_unused_leaf as u64).saturating_sub(self.nest_wal.next_leaf_index());
        if sync_delta > MAX_FAST_FORWARD_SYNC_DELTA {
            return Err(OtsError::InvalidEncoding(format!(
                "L-17: fast_forward_to delta {sync_delta} exceeds MAX_FAST_FORWARD_SYNC_DELTA ({MAX_FAST_FORWARD_SYNC_DELTA}); advance in bounded steps or rotate keystore"
            )));
        }
        let target_burned = min_unused_leaf - 1;
        // HIGH-02: Commit WAL_OP_FAST_FORWARD to ots_state.wal + ots_hwm.bin FIRST!
        // If a crash occurs mid-loop while advancing nest_wal across multiple leaves, open()
        // sees `nest_next < next_leaf_index` and cleanly forward-syncs nest_wal without bricking,
        // while `nest_next > next_leaf_index + 1` still fails closed on true WAL rollback.
        self.append_wal_record_fsync(WAL_OP_FAST_FORWARD, target_burned, [0u8; 32])?;
        self.next_leaf_index = min_unused_leaf;
        self.last_signed = None;
        while self.nest_wal.next_leaf_index() < min_unused_leaf as u64 {
            let _ = self
                .nest_wal
                .burn_leaf_and_fsync([0u8; 32], self.auth_tier.to_u8())
                .map_err(|e| {
                    OtsError::CorruptKeystore(format!(
                        "nest OtsWalStore fast-forward failed: {e:?}"
                    ))
                })?;
        }
        Ok(())
    }

    /// Check leaf availability, reserving leaf `max_leaves - 1` (for trees with `>= 2` leaves)
    /// EXCLUSIVELY for `UnsignedTx` `TxDomain::KeyRotate` emergency key rotation/sweep (H-04 / H-22).
    #[inline]
    fn leaf_limit_for_domain(&self, domain: TxDomain, allow_emergency_leaf: bool) -> u32 {
        let max_leaves = self.tree.public_key().max_signatures();
        if (allow_emergency_leaf && domain == TxDomain::KeyRotate) || max_leaves < 2 {
            max_leaves
        } else {
            max_leaves - 1
        }
    }

    /// Crash-safe burn-before-sign for an [`UnsignedTx`] (`AuthTier::OtsHash`).
    ///
    /// - Refuses to downgrade a `HybridDual` keystore (closing H-02).
    /// - Fast-forwards WAL if `min_onchain_leaf > self.next_leaf_index` (reserving leaf
    ///   `max_leaves - 1` exclusively for `UnsignedTx` `TxDomain::KeyRotate`, closing H-04 & H-22).
    /// - Re-emits the bit-identical deterministic signature on crash-retry of the exact same `tx_hash`.
    /// - Otherwise `fsync`s the WAL burn record BEFORE computing any WOTS+ chain!
    pub fn sign_tx_crash_safe(
        &mut self,
        tx: &UnsignedTx,
        min_onchain_leaf: Option<u32>,
    ) -> Result<SignedTx, OtsError> {
        if self.io_halted {
            return Err(OtsError::CorruptKeystore(
                "OtsKeystoreWal halted after WAL I/O failure; reopen keystore to recover".into(),
            ));
        }
        // H-02 / M-09: Never allow any non-OtsHash keystore (`ItUss` or `HybridDual`) to silently
        // downgrade to standalone `OtsHash`!
        if self.auth_tier != AuthTier::OtsHash {
            return Err(OtsError::AuthTierDowngrade {
                required: self.auth_tier,
                provided: AuthTier::OtsHash,
            });
        }
        if tx.sender != self.address() {
            return Err(OtsError::AddressMismatch);
        }
        // M-04: Enforce keystore network chain_id binding before burning any WOTS+ leaf.
        if tx.chain_id != self.network.chain_id() {
            return Err(OtsError::ChainIdMismatch {
                expected: self.network.chain_id(),
                got: tx.chain_id,
            });
        }
        let allow_emergency = tx.domain == TxDomain::KeyRotate;
        if let Some(min_leaf) = min_onchain_leaf {
            self.fast_forward_to_with_emergency(min_leaf, allow_emergency)?;
        }

        let msg = tx.canonical_signing_bytes();
        // C-02: Bind AuthTier + exact signed preimage into the WAL idempotency digest.
        let wal_digest = wal_sign_digest(AuthTier::OtsHash, tx.domain, tx.chain_id, &msg);

        // Idempotent crash-retry: if the immediately preceding WAL burn was for this EXACT
        // tier-bound signing preimage, re-deriving with deterministic `sig_rand` produces the
        // bit-identical signature (0 extra preimages revealed).
        let sig = if let Some((prev_leaf, prev_hash)) = self.last_signed
            && ct_eq_32(&prev_hash, &wal_digest)
        {
            self.tree
                .sign_idempotent_wal_retry(&self.seed, prev_leaf, tx.domain, tx.chain_id, &msg)?
        } else {
            let leaf_limit = self.leaf_limit_for_domain(tx.domain, allow_emergency);
            if self.next_leaf_index >= leaf_limit {
                return Err(OtsError::TreeExhausted);
            }
            let leaf = self.next_leaf_index;
            // DURABILITY FIRST (CRIT-01 / HIGH-02): burn through Ring 2 sealed OtsWalStore to
            // mint a move-only OneTimeOtsLeaf, then append companion WAL + HWM before signing.
            // If append_wal_record_fsync fails (e.g. ENOSPC), keep live next_leaf_index synced
            // with nest_wal so an in-process retry never attempts to reuse the burned leaf!
            let one_time_leaf = self.burn_leaf_both_wals(
                WAL_OP_SIGN_BURN,
                leaf,
                wal_digest,
                AuthTier::OtsHash,
            )?;
            self.last_signed = Some((leaf, wal_digest));
            self.tree
                .sign_with_verified_leaf(&self.seed, one_time_leaf, tx.domain, tx.chain_id, &msg)?
        };

        Ok(SignedTx {
            tx: tx.clone(),
            auth: TxAuthProof::OtsHash {
                sender_pubkey: self.public_key(),
                sig,
            },
        })
    }

    /// Crash-safe burn-before-sign for an `AuthTier::HybridDual` transaction combining BOTH:
    /// 1. Pure-IT (`P = NP`-proof) `ItUss` polynomial signature from `uss_book` (WAL-burned + wiped), AND
    /// 2. Minicrypt PQ `OtsHash` WOTS+ Merkle signature from `self` (WAL-burned).
    pub fn sign_hybrid_tx_crash_safe(
        &mut self,
        tx: &UnsignedTx,
        uss_book: &mut UssWalBook,
        min_onchain_leaf: Option<u32>,
    ) -> Result<SignedTx, OtsError> {
        self.sign_hybrid_tx_crash_safe_with_uss_hwm(tx, uss_book, min_onchain_leaf, None)
    }

    /// Crash-safe burn-before-sign for `AuthTier::HybridDual` with both OTS leaf AND Pure-IT USS
    /// slot backup-restore fast-forward high-water marks (H-13).
    pub fn sign_hybrid_tx_crash_safe_with_uss_hwm(
        &mut self,
        tx: &UnsignedTx,
        uss_book: &mut UssWalBook,
        min_onchain_leaf: Option<u32>,
        min_unused_uss_slot: Option<u64>,
    ) -> Result<SignedTx, OtsError> {
        if self.io_halted {
            return Err(OtsError::CorruptKeystore(
                "OtsKeystoreWal halted after WAL I/O failure; reopen keystore to recover".into(),
            ));
        }
        // MED-08: Enforce pinned auth_tier (an ItUss-pinned keystore must never emit OTS signatures).
        if self.auth_tier == AuthTier::ItUss {
            return Err(OtsError::AuthTierDowngrade {
                required: self.auth_tier,
                provided: AuthTier::HybridDual,
            });
        }
        if tx.sender != self.address() {
            return Err(OtsError::AddressMismatch);
        }
        // M-04: Enforce keystore network chain_id binding before burning USS or WOTS+ state.
        if tx.chain_id != self.network.chain_id() {
            return Err(OtsError::ChainIdMismatch {
                expected: self.network.chain_id(),
                got: tx.chain_id,
            });
        }
        // L-16: Pre-check OTS tree capacity and `min_onchain_leaf` bounds BEFORE fast-forwarding
        // `uss_book` so a doomed hybrid sign call never permanently destroys USS slots!
        let allow_emergency = tx.domain == TxDomain::KeyRotate;
        let max_leaves = self.tree.public_key().max_signatures();
        let leaf_limit = self.leaf_limit_for_domain(tx.domain, allow_emergency);
        if let Some(min_leaf) = min_onchain_leaf
            && min_leaf > self.next_leaf_index
        {
            if min_leaf >= leaf_limit {
                return Err(OtsError::TreeExhausted);
            }
            let sync_delta = (min_leaf as u64).saturating_sub(self.nest_wal.next_leaf_index());
            if sync_delta > MAX_FAST_FORWARD_SYNC_DELTA {
                return Err(OtsError::InvalidEncoding(format!(
                    "L-17: fast_forward_to delta {sync_delta} exceeds MAX_FAST_FORWARD_SYNC_DELTA ({MAX_FAST_FORWARD_SYNC_DELTA}); advance in bounded steps or rotate keystore"
                )));
            }
        }
        let effective_next_leaf = self.next_leaf_index.max(min_onchain_leaf.unwrap_or(0));
        if effective_next_leaf >= leaf_limit || effective_next_leaf >= max_leaves {
            return Err(OtsError::TreeExhausted);
        }
        // H-13: Fast-forward USS slot book BEFORE checking availability or burning OTS leaves so
        // restored hybrid backups can NEVER reuse an already-spent Pure-IT USS polynomial slot!
        if let Some(min_uss) = min_unused_uss_slot {
            uss_book.fast_forward_to(min_uss)?;
        }
        // L-03: Check USS slot availability BEFORE fast-forwarding/burning OTS leaves so an
        // exhausted USS book never wastes OTS leaves on a doomed hybrid sign call.
        let Some(uss_slot_id) = uss_book.peek_next_slot_id() else {
            return Err(OtsError::Uss(crate::uss_it::UssError::SlotsExhausted));
        };
        if let Some(min_leaf) = min_onchain_leaf {
            self.fast_forward_to_with_emergency(min_leaf, allow_emergency)?;
        }
        // H-04 / H-22: Reserve final leaf exclusively for `UnsignedTx` `TxDomain::KeyRotate`.
        if self.next_leaf_index >= leaf_limit {
            return Err(OtsError::TreeExhausted);
        }

        // Step 1: Burn Pure-IT USS slot (WAL fsync + disk zero-wipe) and compute tier-bound UssSignature.
        let uss_limbs = tx.to_uss_limbs_for_tier(uss_slot_id, AuthTier::HybridDual);
        let uss_sig = uss_book.sign_slot_crash_safe(uss_slot_id, &uss_limbs)?;

        // Step 2: Burn OTS leaf via Ring 2 sealed OtsWalStore + companion WAL/HWM using distinct
        // WAL_OP_SIGN_BURN_HYBRID opcode + tier-bound digest, clearing `last_signed` so
        // `sign_tx_crash_safe` can NEVER reuse this leaf on an untiered OtsHash preimage (C-02).
        let hybrid_msg = tx.canonical_signing_bytes_for_tier(AuthTier::HybridDual);
        let wal_digest = wal_sign_digest(AuthTier::HybridDual, tx.domain, tx.chain_id, &hybrid_msg);
        let leaf = self.next_leaf_index;
        let one_time_leaf = self.burn_leaf_both_wals(
            WAL_OP_SIGN_BURN_HYBRID,
            leaf,
            wal_digest,
            AuthTier::HybridDual,
        )?;
        self.last_signed = None;

        let ots_sig = self.tree.sign_with_verified_leaf(
            &self.seed,
            one_time_leaf,
            tx.domain,
            tx.chain_id,
            &hybrid_msg,
        )?;

        Ok(SignedTx {
            tx: tx.clone(),
            auth: TxAuthProof::HybridDual {
                uss_sig,
                sender_pubkey: self.public_key(),
                ots_sig,
            },
        })
    }

    /// Crash-safe burn-before-sign for an arbitrary domain-separated protocol message with an
    /// optional backup-restore `min_onchain_leaf` guard (H-22).
    ///
    /// Strictly NEVER consumes the reserved emergency `max_leaves - 1` leaf (which is reserved
    /// exclusively for `UnsignedTx` with `TxDomain::KeyRotate`).
    pub fn sign_message_crash_safe_with_min_leaf(
        &mut self,
        domain: TxDomain,
        chain_id: u64,
        msg: &[u8],
        min_onchain_leaf: Option<u32>,
    ) -> Result<OtsSignature, OtsError> {
        if self.io_halted {
            return Err(OtsError::CorruptKeystore(
                "OtsKeystoreWal halted after WAL I/O failure; reopen keystore to recover".into(),
            ));
        }
        // M-02 / M-09: Reject standalone OtsHash spend-domain AND KeyRotate/session-delegation
        // signing on `ItUss` or `HybridDual` keystores (except explicit `VRNM_USS_ENROLL_V1`
        // share-enrollment proofs) so `sign_message_crash_safe_with_min_leaf` can never bypass
        // the keystore's `auth_tier` pin!
        if self.auth_tier != AuthTier::OtsHash
            && (matches!(
                domain,
                TxDomain::Express | TxDomain::Shielded | TxDomain::P2pTx
            ) || (domain == TxDomain::KeyRotate && !msg.starts_with(b"VRNM_USS_ENROLL_V1")))
        {
            return Err(OtsError::AuthTierDowngrade {
                required: self.auth_tier,
                provided: AuthTier::OtsHash,
            });
        }
        // L-01: Enforce keystore network chain_id binding before burning any WOTS+ leaf.
        if chain_id != self.network.chain_id() {
            return Err(OtsError::ChainIdMismatch {
                expected: self.network.chain_id(),
                got: chain_id,
            });
        }
        // H-22: Apply backup-restore leaf fast-forward without consuming the emergency leaf.
        if let Some(min_leaf) = min_onchain_leaf {
            self.fast_forward_to_with_emergency(min_leaf, false)?;
        }
        // H-22: Routine messages, enrollments, and delegations NEVER consume leaf `max_leaves - 1`!
        let leaf_limit = self.leaf_limit_for_domain(domain, false);
        if self.next_leaf_index >= leaf_limit {
            return Err(OtsError::TreeExhausted);
        }
        let mut h = Sha3_256::new();
        h.update(b"VRNM_MSG_BURN_V1");
        h.update(&[domain.to_u8()]);
        h.update(&chain_id.to_be_bytes());
        h.update(msg);
        let msg_hash = h.finalize();

        let leaf = self.next_leaf_index;
        let one_time_leaf =
            self.burn_leaf_both_wals(WAL_OP_SIGN_BURN, leaf, msg_hash, self.auth_tier)?;
        self.last_signed = None;

        self.tree
            .sign_with_verified_leaf(&self.seed, one_time_leaf, domain, chain_id, msg)
    }

    /// Crash-safe burn-before-sign for an arbitrary domain-separated protocol message (e.g., BFT
    /// validator header/vote or PoP commitment under `TxDomain::ValidatorConsensus` / `PopCommitment`).
    pub fn sign_message_crash_safe(
        &mut self,
        domain: TxDomain,
        chain_id: u64,
        msg: &[u8],
    ) -> Result<OtsSignature, OtsError> {
        self.sign_message_crash_safe_with_min_leaf(domain, chain_id, msg, None)
    }

    /// Crash-safely sign a cryptographic owner-authorization proof (`TxDomain::KeyRotate`) for
    /// enrolling a Pure-IT [`UssVerifierShare`] on its target validator (`POST /uss/share`),
    /// enforcing `min_onchain_leaf` and preserving the reserved emergency key-rotation leaf (H-22).
    ///
    /// Permanently burns one regular OTS leaf in the WAL before returning `(owner_pubkey, owner_sig)`.
    pub fn sign_uss_share_enrollment(
        &mut self,
        chain_id: u64,
        share: &UssVerifierShare,
        min_onchain_leaf: Option<u32>,
    ) -> Result<(OtsPublicKey, OtsSignature), OtsError> {
        let msg = uss_share_enrollment_message(share.verifier_x, &share.to_bytes());
        let sig = self.sign_message_crash_safe_with_min_leaf(
            TxDomain::KeyRotate,
            chain_id,
            &msg,
            min_onchain_leaf,
        )?;
        Ok((self.public_key(), sig))
    }

    /// Burn `leaf` across both Ring 2 `nest_wal` and companion `ots_state.wal` + `ots_hwm.bin`,
    /// ensuring that if `append_wal_record_fsync` encounters an I/O error (e.g., `ENOSPC`) after
    /// `nest_wal` has already durably burned `leaf`, the live handle still advances
    /// `self.next_leaf_index` and clears `self.last_signed` so it never desyncs or reuses `leaf`
    /// (`HIGH-02`).
    fn burn_leaf_both_wals(
        &mut self,
        op: u8,
        leaf: u32,
        digest: [u8; 32],
        tier: AuthTier,
    ) -> Result<vernam_persist::OneTimeOtsLeaf, OtsError> {
        if self.io_halted {
            return Err(OtsError::CorruptKeystore(
                "OtsKeystoreWal halted after WAL I/O failure; reopen keystore to recover".into(),
            ));
        }
        let one_time_leaf = self.burn_nest_leaf_exact(leaf, digest, tier)?;
        if let Err(e) = self.append_wal_record_fsync(op, leaf, digest) {
            self.next_leaf_index = self.next_leaf_index.max(leaf.saturating_add(1));
            self.last_signed = None;
            // L-9: Halt further burns on this handle so repeated ots_state.wal I/O errors can
            // never push nest_wal >= 2 leaves ahead of ots_state.wal and brick reopen.
            self.io_halted = true;
            return Err(e);
        }
        self.next_leaf_index = self.next_leaf_index.max(leaf.saturating_add(1));
        Ok(one_time_leaf)
    }

    /// Burn the exact target `leaf` through the Ring 2 sealed [`vernam_persist::OtsWalStore`]
    /// (`nest_ots_wal/ots_state.wal`), advancing any skipped indices first, and return its
    /// move-only [`vernam_persist::OneTimeOtsLeaf`] capability token (`CRIT-01`).
    fn burn_nest_leaf_exact(
        &mut self,
        leaf: u32,
        msg_digest: [u8; 32],
        tier: AuthTier,
    ) -> Result<vernam_persist::OneTimeOtsLeaf, OtsError> {
        let target = leaf as u64;
        if self.nest_wal.next_leaf_index() > target {
            return Err(OtsError::CorruptKeystore(format!(
                "nest OtsWalStore next_leaf {} already past target leaf {leaf} (refusing reuse)",
                self.nest_wal.next_leaf_index()
            )));
        }
        let skip_delta = target.saturating_sub(self.nest_wal.next_leaf_index());
        if skip_delta > MAX_FAST_FORWARD_SYNC_DELTA {
            return Err(OtsError::InvalidEncoding(format!(
                "L-17: nest OtsWalStore skip delta {skip_delta} exceeds MAX_FAST_FORWARD_SYNC_DELTA ({MAX_FAST_FORWARD_SYNC_DELTA})"
            )));
        }
        while self.nest_wal.next_leaf_index() < target {
            let _ = self
                .nest_wal
                .burn_leaf_and_fsync([0u8; 32], tier.to_u8())
                .map_err(|e| {
                    OtsError::CorruptKeystore(format!("nest OtsWalStore skip failed: {e:?}"))
                })?;
        }
        let one_time_leaf = self
            .nest_wal
            .burn_leaf_and_fsync(msg_digest, tier.to_u8())
            .map_err(|e| {
                OtsError::CorruptKeystore(format!("nest OtsWalStore burn failed: {e:?}"))
            })?;
        if one_time_leaf.leaf_index() != target {
            return Err(OtsError::CorruptKeystore(format!(
                "nest OtsWalStore minted leaf {} != expected {leaf}",
                one_time_leaf.leaf_index()
            )));
        }
        Ok(one_time_leaf)
    }

    fn append_wal_record_fsync(
        &mut self,
        op: u8,
        leaf_index: u32,
        tx_hash: [u8; 32],
    ) -> Result<(), OtsError> {
        let seq = self.next_wal_seq;
        let rec = encode_wal_record(op, leaf_index, seq, &tx_hash, &self.wal_mac_key);
        // M-01: Save pre-write WAL length and truncate back on any write/fsync failure so
        // fixed-stride records never misalign on a live handle!
        let prev_len = self.wal_file.metadata()?.len();
        let write_res = (|| -> io::Result<()> {
            self.wal_file.seek(SeekFrom::End(0))?;
            self.wal_file.write_all(&rec)?;
            self.wal_file.sync_all()?;
            Ok(())
        })();
        if let Err(e) = write_res {
            let _ = self.wal_file.set_len(prev_len);
            let _ = self.wal_file.sync_all();
            return Err(e.into());
        }
        let new_next_seq = seq.checked_add(1).ok_or(OtsError::TreeExhausted)?;
        let new_next_leaf = self.next_leaf_index.max(leaf_index.saturating_add(1));
        // MED-08: Advance `self.next_wal_seq` and `self.next_leaf_index` IMMEDIATELY after
        // `wal_file.sync_all()` succeeds so a subsequent HWM I/O error can NEVER leave the
        // live handle out-of-sync and cause a duplicate WAL seq or leaf reuse on retry!
        // L-15: Also clear `self.last_signed` right after WAL fsync for non-sign ops (such as
        // `WAL_OP_FAST_FORWARD`) and latch `io_halted = true` on post-WAL HWM failure so a
        // live retry can NEVER return a stale leaf `< min_onchain_leaf`!
        self.next_wal_seq = new_next_seq;
        self.next_leaf_index = new_next_leaf;
        if op != WAL_OP_SIGN_BURN {
            self.last_signed = None;
        }
        // Atomically advance the companion MAC-authenticated HWM anchor
        // (tmp + sync_all + rename + dir sync_all) strictly before returning to sign!
        if let Err(err) =
            persist_hwm_anchor(&self.dir, new_next_leaf, new_next_seq, &self.wal_mac_key)
        {
            self.io_halted = true;
            return Err(err);
        }
        Ok(())
    }
}

impl VernamSigner for OtsKeystoreWal {
    fn auth_tier(&self) -> AuthTier {
        self.auth_tier
    }

    fn address(&self) -> VernamAddress {
        self.address()
    }

    fn remaining_signatures(&self) -> u32 {
        self.remaining_signatures()
    }

    fn sign_tx(
        &mut self,
        tx: &UnsignedTx,
        min_onchain_leaf: Option<u32>,
    ) -> Result<SignedTx, OtsError> {
        self.sign_tx_crash_safe(tx, min_onchain_leaf)
    }
}

impl Drop for OtsKeystoreWal {
    fn drop(&mut self) {
        zeroize_slice(&mut self.wal_mac_key);
    }
}

impl fmt::Debug for OtsKeystoreWal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OtsKeystoreWal")
            .field("dir", &self.dir)
            .field("network", &self.network)
            .field("address", &self.address())
            .field("next_leaf_index", &self.next_leaf_index)
            .field("remaining_signatures", &self.remaining_signatures())
            .field("seed", &"[REDACTED]")
            .finish()
    }
}

// ============================================================================
// Pure-Rust Keystore KDF, Stream Encryption, & WAL MAC Helpers
// ============================================================================

fn derive_wal_mac_key(seed: &OtsSecretSeed) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_OTS_WAL_MAC_KEY_V1");
    h.update(seed.sk_seed());
    h.update(seed.sk_prf());
    h.finalize()
}

fn derive_nest_ots_wal_seed(wal_mac_key: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_NEST_OTS_WAL_SEED_V1");
    h.update(wal_mac_key);
    h.finalize()
}

/// Pure-Rust data-independent memory-hard Balloon SHA3-256 KDF shared by `OtsKeystoreWal` and
/// `UssWalBook` (M-04: `delta = 3` data-independent indices over `>= 3` passes, zero
/// passphrase-dependent cache-timing index leakage, and `MAX_KDF_ROUNDS` DoS cap).
pub(crate) fn derive_keystore_keys(
    passphrase: Option<&[u8]>,
    salt: &[u8; 32],
    kdf_rounds: u32,
) -> ([u8; 32], [u8; 32]) {
    let rounds = kdf_rounds.clamp(1, MAX_KDF_ROUNDS);
    let mut state = {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_KS_MEMKDF_V3");
        h.update(salt);
        if let Some(pw) = passphrase {
            h.update(&[1u8]);
            h.update(pw);
        } else {
            h.update(&[0u8]);
        }
        h.finalize()
    };
    if passphrase.is_some() {
        // M-04 / L-18: Balloon KDF with data-independent indexing (salt + pass + block), delta = 3,
        // minimum 2,048 blocks (64 KiB floor; 2 MiB cap at 65,536 blocks), and proportional
        // `num_passes` scaling when `rounds > 65_536` so higher `kdf_rounds` (up to MAX_KDF_ROUNDS)
        // genuinely increase work factor instead of silently clamping at 65,536!
        let num_blocks = (rounds as usize).clamp(2_048, 65_536);
        let num_passes: u32 = 3u32.saturating_add(rounds.saturating_sub(1) / 65_536);
        if rounds > 65_536 {
            let mut domain_h = Sha3_256::new();
            domain_h.update(b"VRNM_KS_ROUNDS_V3");
            domain_h.update(&state);
            domain_h.update(&rounds.to_be_bytes());
            state = domain_h.finalize();
        }
        let mut mem = crate::ct_hardening::ZeroizeBytes::zeroed(num_blocks * 32);
        // Phase 1: Sequential hash-chain expansion filling the full RAM buffer.
        for i in 0..num_blocks {
            let mut h = Sha3_256::new();
            h.update(b"VRNM_KS_EXP_V3");
            h.update(&state);
            h.update(salt);
            h.update(&(i as u32).to_be_bytes());
            state = h.finalize();
            mem.as_mut_slice()[i * 32..(i + 1) * 32].copy_from_slice(&state);
        }
        // Phase 2: Data-independent Balloon mixing (`delta = 3`, `num_passes = 3`).
        // Index derivation depends strictly on `(salt, pass, target)` -- never on passphrase or
        // secret `state` -- eliminating passphrase-dependent cache-timing side channels!
        let mut step_idx = 0u64;
        for pass in 0..num_passes {
            for target in 0..num_blocks {
                let prev = if target == 0 { num_blocks - 1 } else { target - 1 };
                let mut idx_h = Sha3_256::new();
                idx_h.update(b"VRNM_KS_IDX_V3");
                idx_h.update(salt);
                idx_h.update(&pass.to_be_bytes());
                idx_h.update(&(target as u32).to_be_bytes());
                let idx_digest = idx_h.finalize();
                let dep0 = (u64::from_le_bytes(idx_digest[0..8].try_into().unwrap()) as usize)
                    % num_blocks;
                let dep1 = (u64::from_le_bytes(idx_digest[8..16].try_into().unwrap()) as usize)
                    % num_blocks;
                let dep2 = (u64::from_le_bytes(idx_digest[16..24].try_into().unwrap()) as usize)
                    % num_blocks;

                step_idx = step_idx.wrapping_add(1);
                let mut h = Sha3_256::new();
                h.update(&mem.as_slice()[prev * 32..(prev + 1) * 32]);
                h.update(&mem.as_slice()[dep0 * 32..(dep0 + 1) * 32]);
                h.update(&mem.as_slice()[dep1 * 32..(dep1 + 1) * 32]);
                h.update(&mem.as_slice()[dep2 * 32..(dep2 + 1) * 32]);
                h.update(&mem.as_slice()[target * 32..(target + 1) * 32]);
                h.update(&step_idx.to_be_bytes());
                state = h.finalize();
                mem.as_mut_slice()[target * 32..(target + 1) * 32].copy_from_slice(&state);
            }
        }
        // `mem` (`ZeroizeBytes`) volatile-zeroizes all 0..capacity bytes on drop.
    }
    let mut enc_h = Sha3_256::new();
    enc_h.update(b"VRNM_KS_ENC_V1");
    enc_h.update(&state);
    let enc_key = enc_h.finalize();

    let mut mac_h = Sha3_256::new();
    mac_h.update(b"VRNM_KS_MAC_V1");
    mac_h.update(&state);
    let mac_key = mac_h.finalize();

    zeroize_slice(&mut state);
    (enc_key, mac_key)
}

fn encode_keystore_file(
    seed: &OtsSecretSeed,
    pk: &OtsPublicKey,
    network: Network,
    auth_tier: AuthTier,
    salt: &[u8; 32],
    passphrase: Option<&[u8]>,
    kdf_rounds: u32,
) -> [u8; KEYSTORE_LEN] {
    let flags = if passphrase.is_some() { FLAG_ENCRYPTED } else { 0 };
    let rounds = if passphrase.is_some() {
        kdf_rounds.max(MIN_KDF_ROUNDS)
    } else {
        0
    };

    let mut payload = [0u8; 64];
    payload[..32].copy_from_slice(seed.sk_seed());
    payload[32..].copy_from_slice(seed.sk_prf());

    // H-05: When passphrase is None (non-mainnet dev/test only), key the VRNM_KS_TAG_V1 header MAC
    // with `derive_wal_mac_key(seed)` instead of an unkeyed public-salt-only hash so header fields
    // (including `auth_tier` at byte 22) cannot be trivially forged without the secret seed.
    let mac_key = if passphrase.is_some() {
        let (raw_enc, raw_mac) = derive_keystore_keys(passphrase, salt, rounds);
        let enc_key = crate::ct_hardening::ZeroizeBuf::new(raw_enc);
        let mut ks_input = [0u8; 17 + 32 + 32];
        ks_input[..17].copy_from_slice(b"VRNM_KS_STREAM_V1");
        ks_input[17..49].copy_from_slice(enc_key.as_bytes());
        ks_input[49..81].copy_from_slice(salt);
        let mut mask = [0u8; 64];
        shake256(&ks_input, &mut mask);
        for (p, &m) in payload.iter_mut().zip(mask.iter()) {
            *p ^= m;
        }
        zeroize_slice(&mut ks_input);
        zeroize_slice(&mut mask);
        drop(enc_key);
        crate::ct_hardening::ZeroizeBuf::new(raw_mac)
    } else {
        crate::ct_hardening::ZeroizeBuf::new(derive_wal_mac_key(seed))
    };

    let mut out = [0u8; KEYSTORE_LEN];
    out[0..8].copy_from_slice(KEYSTORE_MAGIC);
    out[8..12].copy_from_slice(&KEYSTORE_VERSION.to_be_bytes());
    out[12..16].copy_from_slice(&flags.to_be_bytes());
    out[16..20].copy_from_slice(&rounds.to_be_bytes());
    out[20] = network.to_u8();
    out[21] = pk.tree_height;
    // H-02: Persist AuthTier inside the MAC-authenticated header (byte 22) so restored backups
    // missing `uss_slots.bin` can NEVER silently downgrade HybridDual -> OtsHash!
    out[22] = auth_tier.to_u8();
    out[24..56].copy_from_slice(salt);
    out[56..88].copy_from_slice(&pk.pub_seed);
    out[88..120].copy_from_slice(&pk.root);
    out[120..184].copy_from_slice(&payload);

    let mut mac_h = Sha3_256::new();
    mac_h.update(b"VRNM_KS_TAG_V1");
    mac_h.update(mac_key.as_bytes());
    mac_h.update(&out[..184]);
    let mac = mac_h.finalize();
    out[184..216].copy_from_slice(&mac);

    zeroize_slice(&mut payload);
    out
}

fn decode_keystore_file(
    raw: &[u8],
    passphrase: Option<&[u8]>,
) -> Result<(OtsSecretSeed, OtsPublicKey, Network, AuthTier), OtsError> {
    if raw.len() != KEYSTORE_LEN || &raw[0..8] != KEYSTORE_MAGIC {
        return Err(OtsError::CorruptKeystore("invalid ots_keystore.bin header or length".into()));
    }
    let ver = u32::from_be_bytes(raw[8..12].try_into().unwrap());
    if ver != KEYSTORE_VERSION {
        return Err(OtsError::CorruptKeystore(format!("unsupported keystore version {ver}")));
    }
    let flags = u32::from_be_bytes(raw[12..16].try_into().unwrap());
    let rounds = u32::from_be_bytes(raw[16..20].try_into().unwrap());
    // M-05: Cap attacker-controlled `rounds` BEFORE executing KDF to prevent u32::MAX CPU DoS.
    if rounds > MAX_KDF_ROUNDS {
        return Err(OtsError::CorruptKeystore(format!(
            "keystore kdf_rounds {rounds} exceeds MAX_KDF_ROUNDS ({MAX_KDF_ROUNDS})"
        )));
    }
    let network = Network::from_u8(raw[20])
        .ok_or_else(|| OtsError::CorruptKeystore("invalid network tag in keystore".into()))?;
    let tree_height = raw[21];
    // H-02: Decode MAC-authenticated AuthTier from byte 22 (`0` = legacy v1 OtsHash default).
    let auth_tier = if raw[22] == 0 {
        AuthTier::OtsHash
    } else {
        AuthTier::from_u8(raw[22])
            .ok_or_else(|| OtsError::CorruptKeystore("invalid auth_tier tag in keystore".into()))?
    };

    let encrypted = (flags & FLAG_ENCRYPTED) != 0;
    if cfg!(feature = "mainnet") && (!encrypted || passphrase.is_none()) {
        return Err(OtsError::CorruptKeystore(
            "H-05: mainnet builds forbid unencrypted ots_keystore.bin files".into(),
        ));
    }
    if encrypted && passphrase.is_none() {
        return Err(OtsError::CorruptKeystore("keystore is passphrase-encrypted".into()));
    }
    if !encrypted && passphrase.is_some() {
        return Err(OtsError::CorruptKeystore(
            "passphrase supplied for unencrypted keystore".into(),
        ));
    }
    // M-04: Reject encrypted keystores with downgraded KDF rounds below MIN_KDF_ROUNDS.
    if encrypted && rounds < MIN_KDF_ROUNDS {
        return Err(OtsError::CorruptKeystore(format!(
            "encrypted keystore kdf_rounds {rounds} < MIN_KDF_ROUNDS ({MIN_KDF_ROUNDS})"
        )));
    }

    let mut salt = [0u8; 32];
    let mut pub_seed = [0u8; 32];
    let mut root = [0u8; 32];
    let mut stored_mac = [0u8; 32];
    salt.copy_from_slice(&raw[24..56]);
    pub_seed.copy_from_slice(&raw[56..88]);
    root.copy_from_slice(&raw[88..120]);
    stored_mac.copy_from_slice(&raw[184..216]);

    let seed = if encrypted {
        let (raw_enc, raw_mac) = derive_keystore_keys(passphrase, &salt, rounds);
        let enc_key = crate::ct_hardening::ZeroizeBuf::new(raw_enc);
        let mac_key = crate::ct_hardening::ZeroizeBuf::new(raw_mac);
        let mut mac_h = Sha3_256::new();
        mac_h.update(b"VRNM_KS_TAG_V1");
        mac_h.update(mac_key.as_bytes());
        mac_h.update(&raw[..184]);
        let expected_mac = mac_h.finalize();
        drop(mac_key);

        if !ct_eq_32(&expected_mac, &stored_mac) {
            return Err(OtsError::CorruptKeystore(
                "keystore MAC verification failed (wrong passphrase or corrupted file)".into(),
            ));
        }

        let mut payload = [0u8; 64];
        payload.copy_from_slice(&raw[120..184]);
        let mut ks_input = [0u8; 17 + 32 + 32];
        ks_input[..17].copy_from_slice(b"VRNM_KS_STREAM_V1");
        ks_input[17..49].copy_from_slice(enc_key.as_bytes());
        ks_input[49..81].copy_from_slice(&salt);
        let mut mask = [0u8; 64];
        shake256(&ks_input, &mut mask);
        for (p, &m) in payload.iter_mut().zip(mask.iter()) {
            *p ^= m;
        }
        zeroize_slice(&mut ks_input);
        zeroize_slice(&mut mask);
        drop(enc_key);

        let mut sk_seed = [0u8; 32];
        let mut sk_prf = [0u8; 32];
        sk_seed.copy_from_slice(&payload[..32]);
        sk_prf.copy_from_slice(&payload[32..]);
        zeroize_slice(&mut payload);
        let s = OtsSecretSeed::from_parts(sk_seed, sk_prf);
        zeroize_slice(&mut sk_seed);
        zeroize_slice(&mut sk_prf);
        s
    } else {
        // H-05: Non-mainnet unencrypted keystore MAC is keyed with `derive_wal_mac_key(&seed)`.
        let mut sk_seed = [0u8; 32];
        let mut sk_prf = [0u8; 32];
        sk_seed.copy_from_slice(&raw[120..152]);
        sk_prf.copy_from_slice(&raw[152..184]);
        let candidate_seed = OtsSecretSeed::from_parts(sk_seed, sk_prf);
        zeroize_slice(&mut sk_seed);
        zeroize_slice(&mut sk_prf);

        let mac_key = crate::ct_hardening::ZeroizeBuf::new(derive_wal_mac_key(&candidate_seed));
        let mut mac_h = Sha3_256::new();
        mac_h.update(b"VRNM_KS_TAG_V1");
        mac_h.update(mac_key.as_bytes());
        mac_h.update(&raw[..184]);
        let expected_mac = mac_h.finalize();
        drop(mac_key);

        if !ct_eq_32(&expected_mac, &stored_mac) {
            return Err(OtsError::CorruptKeystore(
                "keystore MAC verification failed (corrupted or tampered file)".into(),
            ));
        }
        candidate_seed
    };

    let pk = OtsPublicKey::from_bytes(&{
        let mut b = [0u8; 66];
        b[0] = crate::ots_sig::OTS_FORMAT_VERSION;
        b[1] = tree_height;
        b[2..34].copy_from_slice(&root);
        b[34..66].copy_from_slice(&pub_seed);
        b
    })?;

    Ok((seed, pk, network, auth_tier))
}

fn encode_wal_record(
    op: u8,
    leaf_index: u32,
    seq: u32,
    tx_hash: &[u8; 32],
    wal_mac_key: &[u8; 32],
) -> [u8; WAL_RECORD_LEN] {
    let mut rec = [0u8; WAL_RECORD_LEN];
    rec[0] = op;
    rec[1..5].copy_from_slice(&leaf_index.to_be_bytes());
    rec[5..9].copy_from_slice(&(!leaf_index).to_be_bytes());
    rec[9..13].copy_from_slice(&seq.to_be_bytes());
    rec[13..45].copy_from_slice(tx_hash);

    let mut h = Sha3_256::new();
    h.update(b"VRNM_WAL_REC_V1");
    h.update(wal_mac_key);
    h.update(&rec[..45]);
    let mac = h.finalize();
    rec[45..77].copy_from_slice(&mac);
    rec
}

fn parse_and_verify_wal_record(
    rec: &[u8; WAL_RECORD_LEN],
    wal_mac_key: &[u8; 32],
    expected_seq: u32,
) -> Result<(u8, u32, [u8; 32]), &'static str> {
    let op = rec[0];
    if op != WAL_OP_SIGN_BURN && op != WAL_OP_FAST_FORWARD && op != WAL_OP_SIGN_BURN_HYBRID {
        return Err("unknown WAL opcode");
    }
    let leaf_idx = u32::from_be_bytes(rec[1..5].try_into().unwrap());
    let leaf_inv = u32::from_be_bytes(rec[5..9].try_into().unwrap());
    if leaf_inv != !leaf_idx {
        return Err("leaf_index complement mismatch");
    }
    let seq = u32::from_be_bytes(rec[9..13].try_into().unwrap());
    if seq != expected_seq {
        return Err("non-monotonic WAL sequence number");
    }
    let mut tx_hash = [0u8; 32];
    let mut stored_mac = [0u8; 32];
    tx_hash.copy_from_slice(&rec[13..45]);
    stored_mac.copy_from_slice(&rec[45..77]);

    let mut h = Sha3_256::new();
    h.update(b"VRNM_WAL_REC_V1");
    h.update(wal_mac_key);
    h.update(&rec[..45]);
    let expected_mac = h.finalize();
    if !ct_eq_32(&expected_mac, &stored_mac) {
        return Err("WAL record MAC verification failed");
    }
    Ok((op, leaf_idx, tx_hash))
}

fn encode_hwm_anchor(
    next_leaf_index: u32,
    next_wal_seq: u32,
    wal_mac_key: &[u8; 32],
) -> [u8; HWM_RECORD_LEN] {
    let mut buf = [0u8; HWM_RECORD_LEN];
    buf[0..8].copy_from_slice(HWM_MAGIC);
    buf[8..12].copy_from_slice(&next_leaf_index.to_be_bytes());
    buf[12..16].copy_from_slice(&(!next_leaf_index).to_be_bytes());
    buf[16..20].copy_from_slice(&next_wal_seq.to_be_bytes());
    buf[20..24].copy_from_slice(&(!next_wal_seq).to_be_bytes());

    let mut h = Sha3_256::new();
    h.update(b"VRNM_OTS_HWM_V1");
    h.update(wal_mac_key);
    h.update(&buf[0..24]);
    let mac = h.finalize();
    buf[24..56].copy_from_slice(&mac);
    buf
}

fn parse_and_verify_hwm_anchor(
    raw: &[u8],
    wal_mac_key: &[u8; 32],
) -> Result<(u32, u32), OtsError> {
    if raw.len() != HWM_RECORD_LEN || &raw[0..8] != HWM_MAGIC {
        return Err(OtsError::CorruptKeystore(
            "invalid ots_hwm.bin magic or length".into(),
        ));
    }
    let next_leaf = u32::from_be_bytes(raw[8..12].try_into().unwrap());
    let next_leaf_inv = u32::from_be_bytes(raw[12..16].try_into().unwrap());
    if next_leaf_inv != !next_leaf {
        return Err(OtsError::CorruptKeystore(
            "ots_hwm.bin next_leaf_index complement mismatch".into(),
        ));
    }
    let next_seq = u32::from_be_bytes(raw[16..20].try_into().unwrap());
    let next_seq_inv = u32::from_be_bytes(raw[20..24].try_into().unwrap());
    if next_seq_inv != !next_seq {
        return Err(OtsError::CorruptKeystore(
            "ots_hwm.bin next_wal_seq complement mismatch".into(),
        ));
    }
    let mut stored_mac = [0u8; 32];
    stored_mac.copy_from_slice(&raw[24..56]);

    let mut h = Sha3_256::new();
    h.update(b"VRNM_OTS_HWM_V1");
    h.update(wal_mac_key);
    h.update(&raw[0..24]);
    let expected_mac = h.finalize();
    if !ct_eq_32(&expected_mac, &stored_mac) {
        return Err(OtsError::CorruptKeystore(
            "ots_hwm.bin MAC verification failed".into(),
        ));
    }
    Ok((next_leaf, next_seq))
}

fn persist_hwm_anchor(
    dir: &Path,
    next_leaf_index: u32,
    next_wal_seq: u32,
    wal_mac_key: &[u8; 32],
) -> Result<(), OtsError> {
    let mut rec = encode_hwm_anchor(next_leaf_index, next_wal_seq, wal_mac_key);
    let res = write_atomic_owner_file(&dir.join(HWM_FILENAME), &rec);
    zeroize_slice(&mut rec);
    res?;
    Ok(())
}

fn open_owner_rw(path: &Path, create_trunc: bool) -> io::Result<File> {
    let mut opts = OpenOptions::new();
    opts.read(true).write(true);
    if create_trunc {
        opts.create(true).truncate(true);
    }
    #[cfg(unix)]
    {
        opts.mode(0o600);
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
    }
    let f = opts.open(path)?;
    if !f.metadata()?.file_type().is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("L-19: refusing non-regular file {}", path.display()),
        ));
    }
    #[cfg(unix)]
    f.set_permissions(fs::Permissions::from_mode(0o600))?;
    Ok(f)
}

fn open_owner_create_new(path: &Path) -> io::Result<File> {
    let mut opts = OpenOptions::new();
    opts.read(true).write(true).create_new(true);
    #[cfg(unix)]
    {
        opts.mode(0o600);
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
    }
    let f = opts.open(path)?;
    if !f.metadata()?.file_type().is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("L-19: refusing non-regular file {}", path.display()),
        ));
    }
    #[cfg(unix)]
    f.set_permissions(fs::Permissions::from_mode(0o600))?;
    Ok(f)
}

/// M-10: Bounded regular-file (`O_NOFOLLOW`) reader rejecting symlinks, FIFOs/device nodes,
/// oversized files, and (when `require_owner_only`) non-`0600` Unix modes.
fn read_owner_file_bounded(
    path: &Path,
    max_bytes: u64,
    require_owner_only: bool,
) -> Result<Vec<u8>, OtsError> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    if UNIX_O_NOFOLLOW != 0 {
        opts.custom_flags(UNIX_O_NOFOLLOW);
    }
    let f = opts.open(path)?;
    let meta = f.metadata()?;
    if !meta.file_type().is_file() {
        return Err(OtsError::CorruptKeystore(format!(
            "M-10: refusing non-regular file {}",
            path.display()
        )));
    }
    #[cfg(unix)]
    if require_owner_only && (meta.permissions().mode() & 0o077) != 0 {
        return Err(OtsError::CorruptKeystore(format!(
            "M-10: file {} has overly permissive mode {:04o} (expected 0600)",
            path.display(),
            meta.permissions().mode() & 0o777
        )));
    }
    #[cfg(not(unix))]
    let _ = require_owner_only;
    if meta.len() > max_bytes {
        return Err(OtsError::CorruptKeystore(format!(
            "M-10: file {} size {} exceeds max bound {max_bytes}",
            path.display(),
            meta.len()
        )));
    }
    let mut buf = Vec::with_capacity((meta.len() as usize).min(max_bytes as usize));
    f.take(max_bytes.saturating_add(1)).read_to_end(&mut buf)?;
    if (buf.len() as u64) > max_bytes {
        zeroize_slice(&mut buf);
        return Err(OtsError::CorruptKeystore(format!(
            "M-10: file {} exceeded max bound {max_bytes} while reading",
            path.display()
        )));
    }
    Ok(buf)
}

fn write_atomic_owner_file(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let mut nonce = [0u8; 8];
    crate::field::fill_os_random(&mut nonce);
    let rand_u64 = u64::from_le_bytes(nonce);
    let tmp = path.with_extension(format!("tmp.{}.{rand_u64:016x}", std::process::id()));
    let mut f = open_owner_create_new(&tmp)?;
    let write_res = (|| -> io::Result<()> {
        f.write_all(bytes)?;
        f.sync_all()?;
        Ok(())
    })();
    drop(f);
    if let Err(e) = write_res {
        let _ = fs::remove_file(&tmp);
        return Err(e);
    }
    // M-10: `open_owner_create_new` already enforced FD-level 0600 pre-rename; never call
    // path-based `fs::set_permissions(path, ...)` post-rename (avoids symlink race).
    if let Err(e) = fs::rename(&tmp, path) {
        let _ = fs::remove_file(&tmp);
        return Err(e);
    }
    if let Some(parent) = path.parent() {
        sync_dir(parent)?;
    }
    Ok(())
}

fn sync_dir(dir: &Path) -> io::Result<()> {
    #[cfg(unix)]
    {
        let target = if dir.as_os_str().is_empty() {
            Path::new(".")
        } else {
            dir
        };
        let mut opts = OpenOptions::new();
        opts.read(true);
        if UNIX_O_NOFOLLOW != 0 {
            opts.custom_flags(UNIX_O_NOFOLLOW);
        }
        let d = opts.open(target)?;
        d.sync_all()?;
    }
    #[cfg(not(unix))]
    let _ = dir;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ots_sig::{MultiTierAuthVerifier, VernamAuthVerifier};
    use crate::uss_it::{UssParams, UssVerifierKeyStore};
    use std::sync::atomic::{AtomicU64, Ordering};

    static DIR_SEQ: AtomicU64 = AtomicU64::new(0);

    struct TempDir(PathBuf);
    impl TempDir {
        fn new(label: &str) -> Self {
            let seq = DIR_SEQ.fetch_add(1, Ordering::Relaxed);
            let p = std::env::temp_dir().join(format!(
                "vernam_ots_wal_{}_{}_{}",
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
    fn test_wal_passphrase_encryption_lock_and_crash_recovery() {
        let tmp = TempDir::new("enc_crash");
        let pw = b"correct-horse-vernam-pad";
        let recip = VernamAddress::from_bytes([0x55u8; 32]);

        let (addr, tx0, sig0) = {
            let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
                tmp.path(),
                OtsSecretSeed::from_master_seed(&[0x42u8; 32]),
                Network::Mainnet,
                4,
                Some(pw),
                1_000, // fast KDF for unit tests
            )
            .expect("create encrypted keystore");

            // Exclusive lockfile blocks concurrent open!
            assert!(matches!(
                OtsKeystoreWal::open(tmp.path(), Some(pw)),
                Err(OtsError::LockContention(_))
            ));

            let tx = UnsignedTx::express(Network::Mainnet, ks.address(), recip, 250, 10, 0, 0);
            let signed = ks.sign_tx_crash_safe(&tx, None).expect("sign leaf 0");
            assert_eq!(ks.next_leaf_index(), 1);
            assert_eq!(ks.remaining_signatures(), 15);

            // Idempotent crash-retry on EXACT SAME tx_hash returns bit-identical signature without burning leaf 1!
            let signed_retry = ks.sign_tx_crash_safe(&tx, None).expect("idempotent retry");
            assert_eq!(signed_retry, signed);
            assert_eq!(ks.next_leaf_index(), 1);

            (ks.address(), tx, signed)
        };

        // Wrong passphrase MUST fail closed!
        assert!(matches!(
            OtsKeystoreWal::open(tmp.path(), Some(b"wrong-passphrase")),
            Err(OtsError::CorruptKeystore(_))
        ));
        assert!(matches!(
            OtsKeystoreWal::open(tmp.path(), None),
            Err(OtsError::CorruptKeystore(_))
        ));

        // Append torn trailing bytes to WAL simulating power loss mid-write.
        {
            let mut wf = OpenOptions::new()
                .append(true)
                .open(tmp.path().join(WAL_FILENAME))
                .unwrap();
            wf.write_all(&[0xDE, 0xAD, 0xBE, 0xEF]).unwrap();
            wf.sync_all().unwrap();
        }

        // Reopen recovers leaf_index=1 cleanly and truncates torn tail!
        let mut reopened = OtsKeystoreWal::open(tmp.path(), Some(pw)).expect("reopen keystore");
        assert_eq!(reopened.address(), addr);
        assert_eq!(reopened.next_leaf_index(), 1);
        sig0.verify_public(Network::Mainnet.chain_id(), 1).unwrap();

        // Different tx MUST burn leaf 1 (never reuse leaf 0!).
        let tx1 = UnsignedTx::express(Network::Mainnet, addr, recip, 251, 10, 1, 0);
        let sig1 = reopened.sign_tx_crash_safe(&tx1, None).expect("sign leaf 1");
        if let TxAuthProof::OtsHash { ref sig, .. } = sig1.auth {
            assert_eq!(sig.leaf_index, 1);
        } else {
            panic!("expected OtsHash");
        }
        assert_eq!(reopened.next_leaf_index(), 2);

        // Backup-restore fast-forward guard: on-chain reports min_unused_leaf = 7 -> auto-advances to 7!
        let tx_ff = UnsignedTx::express(Network::Mainnet, addr, recip, 300, 10, 7, 0);
        let sig_ff = reopened
            .sign_tx_crash_safe(&tx_ff, Some(7))
            .expect("fast-forward sign");
        if let TxAuthProof::OtsHash { ref sig, .. } = sig_ff.auth {
            assert_eq!(sig.leaf_index, 7);
        }
        assert_eq!(reopened.next_leaf_index(), 8);
        sig_ff.verify_public(Network::Mainnet.chain_id(), 1).unwrap();

        // Re-signing old tx0 AFTER advancing must NOT reuse leaf 0; it burns leaf 8!
        let sig_old_again = reopened.sign_tx_crash_safe(&tx0, None).unwrap();
        if let TxAuthProof::OtsHash { ref sig, .. } = sig_old_again.auth {
            assert_eq!(sig.leaf_index, 8);
        }
    }

    #[test]
    fn test_wal_missing_or_tampered_mid_record_fails_closed() {
        let tmp = TempDir::new("tamper");
        {
            let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
                tmp.path(),
                OtsSecretSeed::from_master_seed(&[0xABu8; 32]),
                Network::Testnet,
                4,
                None,
                0,
            )
            .unwrap();
            let r = VernamAddress::from_bytes([0x01u8; 32]);
            for i in 0..3u64 {
                let tx = UnsignedTx::express(Network::Testnet, ks.address(), r, 10 + i, 1, i, 0);
                ks.sign_tx_crash_safe(&tx, None).unwrap();
            }
        }

        // Flip 1 byte inside WAL record #0 (mid-WAL corruption) -> MUST fail closed!
        let wal_path = tmp.path().join(WAL_FILENAME);
        let mut wal_bytes = fs::read(&wal_path).unwrap();
        let backup = wal_bytes.clone();
        wal_bytes[WAL_HEADER_LEN as usize + 15] ^= 0x01;
        fs::write(&wal_path, &wal_bytes).unwrap();
        assert!(matches!(
            OtsKeystoreWal::open(tmp.path(), None),
            Err(OtsError::CorruptKeystore(_))
        ));

        // Deleting WAL completely while keystore exists -> MUST fail closed (never reset cursor to 0!).
        fs::remove_file(&wal_path).unwrap();
        assert!(matches!(
            OtsKeystoreWal::open(tmp.path(), None),
            Err(OtsError::CorruptKeystore(_))
        ));

        // Restoring authentic WAL reopens cleanly at leaf 3.
        fs::write(&wal_path, &backup).unwrap();
        let mut reopened = OtsKeystoreWal::open(tmp.path(), None).unwrap();
        assert_eq!(reopened.next_leaf_index(), 3);

        // H-08 regression: fast_forward_to(max_leaves) must fail closed (reserves emergency leaf).
        assert!(matches!(
            reopened.fast_forward_to(16),
            Err(OtsError::TreeExhausted)
        ));
        drop(reopened);

        // C-18 regression: 1-bit flip in the LAST full-length WAL record MUST fail closed
        // (never silently truncate and roll back next_leaf_index from 3 to 2!).
        let mut bad_last = backup.clone();
        let last_byte = bad_last.len() - 1;
        bad_last[last_byte] ^= 0x01;
        fs::write(&wal_path, &bad_last).unwrap();
        assert!(matches!(
            OtsKeystoreWal::open(tmp.path(), None),
            Err(OtsError::CorruptKeystore(_))
        ));

        // M-03 regression: attempting to create a new keystore in an existing directory fails closed!
        assert!(matches!(
            OtsKeystoreWal::create_from_seed_with_kdf(
                tmp.path(),
                OtsSecretSeed::from_master_seed(&[0xABu8; 32]),
                Network::Testnet,
                4,
                None,
                0,
            ),
            Err(OtsError::CorruptKeystore(_))
        ));

        // M-05 regression: tampered kdf_rounds == u32::MAX in keystore header fails immediately!
        let ks_path = tmp.path().join(KEYSTORE_FILENAME);
        let mut ks_raw = fs::read(&ks_path).unwrap();
        ks_raw[16..20].copy_from_slice(&u32::MAX.to_be_bytes());
        assert!(matches!(
            decode_keystore_file(&ks_raw, None),
            Err(OtsError::CorruptKeystore(_))
        ));
    }

    #[test]
    fn test_hybrid_dual_wal_signing_and_full_verification() {
        let tmp = TempDir::new("hybrid_wal");
        let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
            tmp.path(),
            OtsSecretSeed::from_master_seed(&[0xCDu8; 32]),
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();

        let uss_path = tmp.path().join("uss_slots.bin");
        let params = UssParams::full_dishonest_majority(4).unwrap();
        let (mut uss_book, per_verifier_shares) =
            UssWalBook::create_offline(&uss_path, params, 2).unwrap();

        // Install ONLY validator 2's (x=3) independent shares in honest verifier's store.
        let mut v2_store = UssVerifierKeyStore::new(3).unwrap();
        for share in &per_verifier_shares[2] {
            v2_store
                .install_share(*ks.address().as_bytes(), share.clone())
                .unwrap();
        }
        let mut verifier = MultiTierAuthVerifier::with_uss_store(v2_store);

        let tx = UnsignedTx::express(
            Network::Mainnet,
            ks.address(),
            VernamAddress::from_bytes([0xEFu8; 32]),
            9_999,
            10_000,
            0,
            0,
        );
        let signed = ks
            .sign_hybrid_tx_crash_safe(&tx, &mut uss_book, None)
            .expect("hybrid WAL sign");
        assert_eq!(signed.auth_tier(), AuthTier::HybridDual);
        assert_eq!(ks.next_leaf_index(), 1);
        assert_eq!(uss_book.remaining(), 1);

        verifier
            .verify_signed_tx(&signed, Network::Mainnet.chain_id(), 1)
            .expect("honest verifier accepts HybridDual");

        // C-02 regression: calling sign_tx_crash_safe on the EXACT same UnsignedTx after
        // sign_hybrid_tx_crash_safe MUST NOT reuse leaf 0 (both in-process and after WAL reopen)!
        let ots_after_hybrid = ks.sign_tx_crash_safe(&tx, None).expect("ots sign after hybrid");
        let leaf_ots = match &ots_after_hybrid.auth {
            TxAuthProof::OtsHash { sig, .. } => sig.leaf_index,
            _ => panic!("expected OtsHash"),
        };
        assert_eq!(leaf_ots, 1, "C-02 regression: OtsHash after HybridDual must burn fresh leaf 1");
        assert_eq!(ks.next_leaf_index(), 2);

        // Also test after reopening WAL following a HybridDual burn.
        let tx2 = UnsignedTx::express(
            Network::Mainnet,
            ks.address(),
            VernamAddress::from_bytes([0xFEu8; 32]),
            500,
            1_000,
            1,
            0,
        );
        let hybrid2 = ks
            .sign_hybrid_tx_crash_safe(&tx2, &mut uss_book, None)
            .expect("second hybrid sign");
        assert_eq!(hybrid2.auth_tier(), AuthTier::HybridDual);
        assert_eq!(ks.next_leaf_index(), 3);
        drop(ks);

        let mut ks_reopened = OtsKeystoreWal::open(tmp.path(), None).expect("reopen WAL");
        assert_eq!(ks_reopened.next_leaf_index(), 3);
        let ots_after_reopen = ks_reopened
            .sign_tx_crash_safe(&tx2, None)
            .expect("ots sign after reopen");
        let leaf_after_reopen = match &ots_after_reopen.auth {
            TxAuthProof::OtsHash { sig, .. } => sig.leaf_index,
            _ => panic!("expected OtsHash"),
        };
        assert_eq!(
            leaf_after_reopen, 3,
            "C-02 regression: reopened WAL after HybridDual must never reuse leaf 2"
        );
    }

    #[test]
    fn test_h02_h04_l01_auth_tier_pin_emergency_leaf_reserve_and_chain_id_check() {
        // H-02: HybridDual keystore MUST persist auth_tier inside MAC-authenticated ots_keystore.bin
        // and refuse OtsHash downgrade even when reopened with no USS book present!
        let tmp_hyb = TempDir::new("h02_hybrid_pin");
        let recip = VernamAddress::from_bytes([0x66u8; 32]);
        {
            let mut ks_hyb = OtsKeystoreWal::create_offline_with_tier(
                tmp_hyb.path(),
                Network::Mainnet,
                4,
                AuthTier::HybridDual,
                None,
            )
            .expect("create hybrid keystore");
            assert_eq!(ks_hyb.auth_tier(), AuthTier::HybridDual);
            let tx = UnsignedTx::express(Network::Mainnet, ks_hyb.address(), recip, 100, 10, 0, 0);
            assert!(matches!(
                ks_hyb.sign_tx_crash_safe(&tx, None),
                Err(OtsError::AuthTierDowngrade {
                    required: AuthTier::HybridDual,
                    provided: AuthTier::OtsHash,
                })
            ));
            assert_eq!(ks_hyb.next_leaf_index(), 0);
        }
        let mut ks_hyb_reopened = OtsKeystoreWal::open(tmp_hyb.path(), None).expect("reopen");
        assert_eq!(ks_hyb_reopened.auth_tier(), AuthTier::HybridDual);
        let tx_re = UnsignedTx::express(
            Network::Mainnet,
            ks_hyb_reopened.address(),
            recip,
            100,
            10,
            0,
            0,
        );
        assert!(matches!(
            ks_hyb_reopened.sign_tx_crash_safe(&tx_re, None),
            Err(OtsError::AuthTierDowngrade {
                required: AuthTier::HybridDual,
                provided: AuthTier::OtsHash,
            })
        ));

        // H-04: fast_forward_to(max_leaves - 1) MUST fail, and leaf `max_leaves - 1` MUST be
        // strictly reserved for TxDomain::KeyRotate!
        let tmp_h04 = TempDir::new("h04_emergency_leaf");
        let mut ks = OtsKeystoreWal::create_offline(tmp_h04.path(), Network::Mainnet, 4, None)
            .expect("create height-4 keystore");
        assert_eq!(ks.remaining_signatures(), 16);

        // L-01: sign_message_crash_safe MUST reject mismatched chain_id before burning any leaf!
        assert!(matches!(
            ks.sign_message_crash_safe(TxDomain::RegisterLegacy, Network::Testnet.chain_id(), b"bad"),
            Err(OtsError::ChainIdMismatch { .. })
        ));
        assert_eq!(ks.next_leaf_index(), 0);

        // Attempting to fast-forward onto the reserved final leaf (15) MUST fail closed!
        assert!(matches!(
            ks.fast_forward_to(15),
            Err(OtsError::TreeExhausted)
        ));
        assert_eq!(ks.next_leaf_index(), 0);

        // Fast-forwarding to 14 is permitted; leaf 14 signs a normal Express tx, leaving leaf 15
        // exclusively for KeyRotate!
        ks.fast_forward_to(14).expect("fast forward to 14");
        let tx_last_normal =
            UnsignedTx::express(Network::Mainnet, ks.address(), recip, 50, 10, 14, 0);
        ks.sign_tx_crash_safe(&tx_last_normal, None)
            .expect("leaf 14 normal express tx");
        assert_eq!(ks.next_leaf_index(), 15);

        let tx_blocked =
            UnsignedTx::express(Network::Mainnet, ks.address(), recip, 50, 10, 15, 0);
        assert!(matches!(
            ks.sign_tx_crash_safe(&tx_blocked, None),
            Err(OtsError::TreeExhausted)
        ));
        assert_eq!(ks.next_leaf_index(), 15);

        // KeyRotate on leaf 15 succeeds cleanly!
        let new_seed = OtsSecretSeed::from_master_seed(&[0x99u8; 32]);
        let new_tree =
            OtsMerkleTree::from_seed(&new_seed, new_seed.derive_pub_seed(), 4).unwrap();
        let rot_tx = UnsignedTx::key_rotate(
            Network::Mainnet,
            ks.address(),
            &new_tree.public_key(),
            10,
            15,
            0,
        );
        let signed_rot = ks
            .sign_tx_crash_safe(&rot_tx, None)
            .expect("emergency KeyRotate on leaf 15");
        signed_rot
            .verify_public(Network::Mainnet.chain_id(), 0)
            .expect("emergency KeyRotate verifies");
        assert_eq!(ks.next_leaf_index(), 16);
    }

    #[test]
    fn test_h22_min_onchain_leaf_guard_and_emergency_key_rotate_backup_restore() {
        let tmp = TempDir::new("h22_backup_guard");
        let mut ks = OtsKeystoreWal::create_offline(tmp.path(), Network::Mainnet, 4, None)
            .expect("create H=4 keystore");
        let params = crate::uss_it::UssParams::full_dishonest_majority(4).unwrap();
        let slot = crate::uss_it::UssSigningSlot::generate(0, params).unwrap();
        let v_shares = slot.derive_all_verifier_shares().unwrap();

        // 1. sign_uss_share_enrollment enforces min_onchain_leaf (advances past leaves 0..13).
        let (_pk, sig14) = ks
            .sign_uss_share_enrollment(Network::Mainnet.chain_id(), &v_shares[0], Some(14))
            .expect("enrollment at leaf 14");
        assert_eq!(sig14.leaf_index, 14);
        assert_eq!(ks.next_leaf_index(), 15);

        // 2. Routine enrollment/delegation/message signing MUST NOT burn reserved emergency leaf 15!
        assert!(matches!(
            ks.sign_uss_share_enrollment(Network::Mainnet.chain_id(), &v_shares[1], None),
            Err(OtsError::TreeExhausted)
        ));
        assert!(matches!(
            ks.sign_message_crash_safe_with_min_leaf(
                TxDomain::KeyRotate,
                Network::Mainnet.chain_id(),
                b"routine-delegation",
                None,
            ),
            Err(OtsError::TreeExhausted)
        ));
        assert_eq!(ks.next_leaf_index(), 15);

        // 3. Backup-restored wallet (next_leaf_index = 0) with on-chain min_onchain_leaf = Some(15)
        //    MUST be able to sign an emergency UnsignedTx::key_rotate on leaf 15!
        let tmp_restored = TempDir::new("h22_restored_emergency_rot");
        let mut ks_restored =
            OtsKeystoreWal::create_offline(tmp_restored.path(), Network::Mainnet, 4, None)
                .expect("create restored keystore");
        let new_seed = OtsSecretSeed::from_master_seed(&[0x77u8; 32]);
        let new_tree =
            OtsMerkleTree::from_seed(&new_seed, new_seed.derive_pub_seed(), 4).unwrap();
        let rot_tx = UnsignedTx::key_rotate(
            Network::Mainnet,
            ks_restored.address(),
            &new_tree.public_key(),
            10,
            15,
            0,
        );
        let signed_rot = ks_restored
            .sign_tx_crash_safe(&rot_tx, Some(15))
            .expect("backup-restored emergency KeyRotate with min_onchain_leaf = 15 succeeds");
        signed_rot
            .verify_public(Network::Mainnet.chain_id(), 0)
            .expect("emergency KeyRotate verifies");
        assert_eq!(ks_restored.next_leaf_index(), 16);
    }

    #[test]
    fn test_r8_crit01_med08_nest_ots_wal_and_ituss_tier_enforcement() {
        let dir = TempDir::new("r8_crit01_med08");
        let seed = OtsSecretSeed::from_master_seed(&[0x5Bu8; 32]);
        let mut ks = OtsKeystoreWal::create_from_seed_with_kdf_and_tier(
            dir.path(),
            seed,
            Network::Mainnet,
            4,
            AuthTier::ItUss,
            None,
            0,
        )
        .unwrap();
        assert!(
            dir.path().join(NEST_OTS_WAL_DIR).exists(),
            "CRIT-01: nest_ots_wal subdirectory must exist"
        );

        let params = UssParams::full_dishonest_majority(4).unwrap();
        let (mut uss_book, _) =
            UssWalBook::create_offline(dir.path().join("uss.bin"), params, 2).unwrap();
        let tx = UnsignedTx::express(
            Network::Mainnet,
            ks.address(),
            VernamAddress::from_bytes([0xCDu8; 32]),
            100,
            1_000,
            0,
            0,
        );
        // MED-08: ItUss-pinned keystore MUST reject sign_hybrid_tx_crash_safe!
        assert!(matches!(
            ks.sign_hybrid_tx_crash_safe(&tx, &mut uss_book, None),
            Err(OtsError::AuthTierDowngrade {
                required: AuthTier::ItUss,
                provided: AuthTier::HybridDual,
            })
        ));
    }

    #[test]
    fn test_r9_high02_mid_burn_double_reopen_and_multi_leaf_fast_forward_recovery() {
        let dir = TempDir::new("r9_high02_midburn");
        let seed_bytes = [0x6Cu8; 32];
        let wal_mac_key = derive_wal_mac_key(&OtsSecretSeed::from_master_seed(&seed_bytes));
        {
            let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
                dir.path(),
                OtsSecretSeed::from_master_seed(&seed_bytes),
                Network::Mainnet,
                5, // 32 leaves
                None,
                0,
            )
            .unwrap();
            let cid = Network::Mainnet.chain_id();
            let _ = ks.sign_message_crash_safe(TxDomain::Express, cid, b"m0").unwrap();
            assert_eq!(ks.next_leaf_index(), 1);
        }

        // 1. Simulate crash strictly between nest_wal burn (1 -> 2) and ots_state.wal append.
        {
            let nest_seed = derive_nest_ots_wal_seed(&wal_mac_key);
            let mut nw = vernam_persist::OtsWalStore::open(
                dir.path().join(NEST_OTS_WAL_DIR),
                Network::Mainnet.chain_id(),
                nest_seed,
            )
            .unwrap();
            let _ = nw.burn_leaf_and_fsync([0xAA; 32], AuthTier::OtsHash.to_u8()).unwrap();
            assert_eq!(nw.next_leaf_index(), 2);
        }
        // Reopen #1: forward-heals BOTH ots_state.wal AND ots_hwm.bin to leaf 2!
        {
            let ks1 = OtsKeystoreWal::open(dir.path(), None).expect("reopen #1 heals mid-burn");
            assert_eq!(ks1.next_leaf_index(), 2);
        }
        // Reopen #2 (closed without signing!): MUST NOT brick with WAL-vs-HWM mismatch!
        {
            let mut ks2 =
                OtsKeystoreWal::open(dir.path(), None).expect("reopen #2 must not brick");
            assert_eq!(ks2.next_leaf_index(), 2);
            // Multi-leaf fast-forward commits ots_state.wal + ots_hwm.bin first, then nest_wal!
            ks2.fast_forward_to(10).expect("multi-leaf fast_forward_to(10)");
            assert_eq!(ks2.next_leaf_index(), 10);
        }

        // 2. Simulate crash after ots_state.wal + ots_hwm.bin fast-forward to 10 while nest_wal
        //    is still at 2 (by restoring only ots_state.wal + ots_hwm.bin ahead of nest_wal):
        let dir_ff = TempDir::new("r9_high02_ff_crash");
        {
            let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
                dir_ff.path(),
                OtsSecretSeed::from_master_seed(&[0x7Du8; 32]),
                Network::Mainnet,
                5,
                None,
                0,
            )
            .unwrap();
            let target_burned = 9u32;
            ks.append_wal_record_fsync(WAL_OP_FAST_FORWARD, target_burned, [0u8; 32])
                .unwrap();
            // Drop WITHOUT advancing nest_wal (simulates crash right after WAL+HWM commit!).
        }
        {
            let mut ks_rec = OtsKeystoreWal::open(dir_ff.path(), None)
                .expect("crash during multi-leaf fast-forward must cleanly sync nest_wal");
            assert_eq!(ks_rec.next_leaf_index(), 10);
            let sig = ks_rec
                .sign_message_crash_safe(TxDomain::Express, Network::Mainnet.chain_id(), b"m10")
                .unwrap();
            assert_eq!(sig.leaf_index, 10);
        }

        // 3. True WAL rollback (nest_wal >= 2 leaves ahead of ots_state.wal) MUST still fail closed!
        {
            let nest_seed = derive_nest_ots_wal_seed(&wal_mac_key);
            let mut nw = vernam_persist::OtsWalStore::open(
                dir.path().join(NEST_OTS_WAL_DIR),
                Network::Mainnet.chain_id(),
                nest_seed,
            )
            .unwrap();
            let _ = nw.burn_leaf_and_fsync([0x11; 32], AuthTier::OtsHash.to_u8()).unwrap();
            let _ = nw.burn_leaf_and_fsync([0x22; 32], AuthTier::OtsHash.to_u8()).unwrap();
        }
        assert!(
            matches!(
                OtsKeystoreWal::open(dir.path(), None),
                Err(OtsError::CorruptKeystore(_))
            ),
            "HIGH-02: true >=2 leaf WAL rollback against nest_wal MUST still fail closed"
        );
    }

    #[test]
    fn test_r11_m21_l17_l18_l19_ots_wal_regressions() {
        // M-21: Deleting `nest_ots_wal/` MUST fail closed in open() instead of re-initializing genesis!
        let dir = TempDir::new("r11_m21_missing_nest");
        {
            let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
                dir.path(),
                OtsSecretSeed::from_master_seed(&[0x51u8; 32]),
                Network::Mainnet,
                4,
                None,
                0,
            )
            .unwrap();
            let _ = ks
                .sign_message_crash_safe(TxDomain::Express, Network::Mainnet.chain_id(), b"m0")
                .unwrap();
        }
        fs::remove_dir_all(dir.path().join(NEST_OTS_WAL_DIR)).unwrap();
        assert!(
            matches!(
                OtsKeystoreWal::open(dir.path(), None),
                Err(OtsError::CorruptKeystore(_))
            ),
            "M-21: missing nest_ots_wal/ must fail closed via open_existing"
        );

        // M-21b: create_* MUST fail closed if nest_ots_wal/ already exists!
        let dir_pre = TempDir::new("r11_m21_preexisting_nest");
        fs::create_dir_all(dir_pre.path().join(NEST_OTS_WAL_DIR)).unwrap();
        assert!(
            matches!(
                OtsKeystoreWal::create_from_seed_with_kdf(
                    dir_pre.path(),
                    OtsSecretSeed::from_master_seed(&[0x52u8; 32]),
                    Network::Mainnet,
                    4,
                    None,
                    0,
                ),
                Err(OtsError::CorruptKeystore(_))
            ),
            "M-21: preexisting nest_ots_wal/ must fail closed before writing top-level files"
        );
        assert!(
            !dir_pre.path().join(KEYSTORE_FILENAME).exists(),
            "M-21: top-level keystore file must not be written when nest_ots_wal already exists"
        );

        // L-17: Fast-forward exceeding MAX_FAST_FORWARD_SYNC_DELTA MUST fail closed BEFORE WAL commit!
        let dir_ff = TempDir::new("r11_l17_large_ff");
        {
            let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
                dir_ff.path(),
                OtsSecretSeed::from_master_seed(&[0x53u8; 32]),
                Network::Mainnet,
                13, // 8192 leaves (> 4096)
                None,
                0,
            )
            .unwrap();
            assert!(
                matches!(
                    ks.fast_forward_to((MAX_FAST_FORWARD_SYNC_DELTA + 5) as u32),
                    Err(OtsError::InvalidEncoding(_))
                ),
                "L-17: fast_forward_to > MAX_FAST_FORWARD_SYNC_DELTA must fail closed"
            );
            assert_eq!(ks.next_leaf_index(), 0, "L-17: leaf index must remain unchanged");
        }

        // L-18: kdf_rounds > 65_536 MUST produce distinct keys and additional passes (never silently clamped).
        let salt = [0x33u8; 32];
        let k65k = derive_keystore_keys(Some(b"test-pw"), &salt, 65_536);
        let k70k = derive_keystore_keys(Some(b"test-pw"), &salt, 70_000);
        assert_ne!(
            k65k, k70k,
            "L-18: kdf_rounds=70_000 must not silently clamp to kdf_rounds=65_536"
        );

        // L-19: Symlink at `.ots.lock` or `ots_state.wal` MUST fail closed via O_NOFOLLOW!
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            let dir_sym = TempDir::new("r11_l19_symlink");
            fs::create_dir_all(dir_sym.path()).unwrap();
            let victim = dir_sym.path().join("victim.txt");
            fs::write(&victim, b"UNCHANGED").unwrap();
            symlink(&victim, dir_sym.path().join(LOCK_FILENAME)).unwrap();
            assert!(
                OtsKeystoreWal::create_from_seed_with_kdf(
                    dir_sym.path(),
                    OtsSecretSeed::from_master_seed(&[0x54u8; 32]),
                    Network::Mainnet,
                    4,
                    None,
                    0,
                )
                .is_err(),
                "L-19: symlink .ots.lock must be rejected"
            );
        }
    }

    #[test]
    fn test_r12_h05_m10_ots_wal_regressions() {
        // H-05: Empty passphrase MUST be rejected on open in all builds.
        let dir_pw = TempDir::new("r12_h05_pw");
        {
            let _ks = OtsKeystoreWal::create_offline_with_tier(
                dir_pw.path(),
                Network::Mainnet,
                4,
                AuthTier::HybridDual,
                Some(b"strong-pw"),
            )
            .unwrap();
        }
        assert!(
            OtsKeystoreWal::open(dir_pw.path(), Some(b"")).is_err(),
            "H-05: open must reject empty passphrase"
        );

        #[cfg(feature = "mainnet")]
        {
            let dir_plain = TempDir::new("r12_h05_mainnet_plain");
            assert!(
                OtsKeystoreWal::create_offline(dir_plain.path(), Network::Mainnet, 4, None).is_err(),
                "H-05: mainnet must forbid plaintext OtsKeystoreWal creation"
            );
            assert!(
                OtsKeystoreWal::open(dir_pw.path(), None).is_err(),
                "H-05: mainnet must forbid None passphrase on OtsKeystoreWal::open"
            );
        }

        // H-05 (non-mainnet): Forging auth_tier byte 22 in an unencrypted keystore using only the
        // public salt via derive_keystore_keys(None, &salt, 0) MUST fail closed!
        #[cfg(not(feature = "mainnet"))]
        {
            let dir_forge = TempDir::new("r12_h05_forge");
            {
                let _ks = OtsKeystoreWal::create_offline_with_tier(
                    dir_forge.path(),
                    Network::Testnet,
                    4,
                    AuthTier::HybridDual,
                    None,
                )
                .unwrap();
            }
            let ks_path = dir_forge.path().join(KEYSTORE_FILENAME);
            let mut ks_raw = fs::read(&ks_path).unwrap();
            assert_eq!(ks_raw[22], AuthTier::HybridDual.to_u8());
            // Attacker downgrades byte 22 to OtsHash and recomputes MAC using public salt only.
            ks_raw[22] = AuthTier::OtsHash.to_u8();
            let mut salt = [0u8; 32];
            salt.copy_from_slice(&ks_raw[24..56]);
            let (_enc_pub, mac_pub) = derive_keystore_keys(None, &salt, 0);
            let mut mac_h = Sha3_256::new();
            mac_h.update(b"VRNM_KS_TAG_V1");
            mac_h.update(&mac_pub);
            mac_h.update(&ks_raw[..184]);
            let forged_mac = mac_h.finalize();
            ks_raw[184..216].copy_from_slice(&forged_mac);
            fs::write(&ks_path, &ks_raw).unwrap();
            assert!(
                OtsKeystoreWal::open(dir_forge.path(), None).is_err(),
                "H-05: unkeyed salt-only forged header MAC downgrading auth_tier must fail closed"
            );
        }

        // M-10: Symlinks at ots_keystore.bin, ots_hwm.bin, and ots_tree.cache MUST NOT be followed!
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            let dir_m10 = TempDir::new("r12_m10_symlinks");
            {
                let _ks = OtsKeystoreWal::create_offline(
                    dir_m10.path(),
                    Network::Mainnet,
                    4,
                    Some(b"m10-pw"),
                )
                .unwrap();
            }

            // 1. Symlink at ots_keystore.bin -> reject!
            let ks_path = dir_m10.path().join(KEYSTORE_FILENAME);
            let ks_real = dir_m10.path().join("ks_real.bin");
            fs::rename(&ks_path, &ks_real).unwrap();
            symlink(&ks_real, &ks_path).unwrap();
            assert!(
                OtsKeystoreWal::open(dir_m10.path(), Some(b"m10-pw")).is_err(),
                "M-10: symlink ots_keystore.bin must fail closed via O_NOFOLLOW"
            );
            fs::remove_file(&ks_path).unwrap();
            fs::rename(&ks_real, &ks_path).unwrap();

            // 2. World-readable ots_keystore.bin -> reject!
            fs::set_permissions(&ks_path, fs::Permissions::from_mode(0o644)).unwrap();
            assert!(
                OtsKeystoreWal::open(dir_m10.path(), Some(b"m10-pw")).is_err(),
                "M-10: loose-mode ots_keystore.bin must fail closed"
            );
            fs::set_permissions(&ks_path, fs::Permissions::from_mode(0o600)).unwrap();

            // 3. Symlink at ots_hwm.bin -> reject!
            let hwm_path = dir_m10.path().join(HWM_FILENAME);
            let hwm_real = dir_m10.path().join("hwm_real.bin");
            fs::rename(&hwm_path, &hwm_real).unwrap();
            symlink(&hwm_real, &hwm_path).unwrap();
            assert!(
                OtsKeystoreWal::open(dir_m10.path(), Some(b"m10-pw")).is_err(),
                "M-10: symlink ots_hwm.bin must fail closed via O_NOFOLLOW"
            );
            fs::remove_file(&hwm_path).unwrap();
            fs::rename(&hwm_real, &hwm_path).unwrap();

            // 4. Symlink at ots_tree.cache pointing to /dev/zero or an arbitrary file -> must not
            // OOM or follow symlink; rebuilds cache cleanly and replaces symlink atomically.
            let cache_path = dir_m10.path().join(CACHE_FILENAME);
            let decoy = dir_m10.path().join("decoy_target.txt");
            fs::write(&decoy, b"DO_NOT_READ").unwrap();
            let _ = fs::remove_file(&cache_path);
            symlink(&decoy, &cache_path).unwrap();
            let ks_ok = OtsKeystoreWal::open(dir_m10.path(), Some(b"m10-pw"))
                .expect("M-10: symlink cache must be ignored and rebuilt cleanly");
            assert_eq!(ks_ok.next_leaf_index(), 0);
            assert_eq!(fs::read(&decoy).unwrap(), b"DO_NOT_READ");
        }
    }

    #[test]
    fn test_r14_l15_l16_hwm_failure_clears_last_signed_and_hybrid_prechecks_ots_bounds() {
        // L-16: Exhausted OTS tree or out-of-bounds min_onchain_leaf MUST fail BEFORE
        // fast-forwarding `uss_book` (preserving all USS slots!).
        let dir = TempDir::new("r14_l16_hybrid_precheck");
        let mut ks = OtsKeystoreWal::create_offline_with_tier(
            dir.path(),
            Network::Testnet,
            4,
            AuthTier::HybridDual,
            Some(b"r14-l16-pw"),
        )
        .unwrap(); // 16 leaves, limit=15 for PublicTransfer
        let uss_path = dir.path().join("uss_book.bin");
        let params = crate::uss_it::UssParams::full_dishonest_majority(4).unwrap();
        let (mut uss_book, _) =
            crate::uss_it::UssWalBook::create_offline(&uss_path, params, 8).unwrap();
        let tx = UnsignedTx::express(
            Network::Testnet,
            ks.address(),
            VernamAddress::from_bytes([0x55; 32]),
            100,
            1,
            0,
            100,
        );
        // min_onchain_leaf = 15 hits reserved emergency leaf limit (15) for PublicTransfer -> TreeExhausted
        let err = ks
            .sign_hybrid_tx_crash_safe_with_uss_hwm(&tx, &mut uss_book, Some(15), Some(5))
            .expect_err("L-16: out-of-bounds OTS min_onchain_leaf must fail");
        assert!(matches!(err, OtsError::TreeExhausted));
        assert_eq!(
            uss_book.peek_next_slot_id(),
            Some(0),
            "L-16: failed hybrid OTS precheck MUST NOT fast-forward or burn USS slots"
        );
        assert_eq!(uss_book.remaining(), 8);

        // L-15: If persist_hwm_anchor fails during fast_forward_to_with_emergency, last_signed MUST
        // be cleared and io_halted MUST be latched so a live retry never returns a leaf < min_onchain_leaf!
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let dir_l15 = TempDir::new("r14_l15_hwm_fail");
            let mut ks15 = OtsKeystoreWal::create_offline(
                dir_l15.path(),
                Network::Testnet,
                4,
                Some(b"r14-l15-pw"),
            )
            .unwrap();
            let tx0 = UnsignedTx::express(
                Network::Testnet,
                ks15.address(),
                VernamAddress::from_bytes([0x66; 32]),
                10,
                1,
                0,
                100,
            );
            let s0 = ks15.sign_tx_crash_safe(&tx0, None).unwrap();
            assert!(matches!(
                s0.auth,
                crate::ots_sig::TxAuthProof::OtsHash { ref sig, .. } if sig.leaf_index == 0
            ));
            assert!(ks15.last_signed.is_some());

            // Make keystore dir read-only so WAL append (already open fd) succeeds, while creating
            // the atomic temp HWM file fails!
            fs::set_permissions(dir_l15.path(), fs::Permissions::from_mode(0o500)).unwrap();
            let ff_err = ks15.fast_forward_to_with_emergency(3, false);
            fs::set_permissions(dir_l15.path(), fs::Permissions::from_mode(0o700)).unwrap();
            assert!(ff_err.is_err(), "read-only dir must fail persist_hwm_anchor");
            assert!(
                ks15.last_signed.is_none(),
                "L-15: post-WAL fast-forward must clear stale last_signed"
            );
            assert!(
                ks15.io_halted,
                "L-15: post-WAL HWM persist failure must latch io_halted"
            );
            assert!(
                ks15.sign_tx_crash_safe(&tx0, None).is_err(),
                "L-15: halted handle must refuse live retry returning stale leaf 0"
            );
        }

        // LOW-4: Symlinked keystore directory must be rejected, and pre-existing 0755 dir tightened to 0700.
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let base = TempDir::new("r15_low4");
            let real_dir = base.path().join("real");
            let sym_dir = base.path().join("sym");
            fs::create_dir_all(&real_dir).unwrap();
            fs::set_permissions(&real_dir, fs::Permissions::from_mode(0o755)).unwrap();
            std::os::unix::fs::symlink(&real_dir, &sym_dir).unwrap();
            assert!(
                OtsKeystoreWal::create_offline(
                    &sym_dir,
                    Network::Testnet,
                    4,
                    Some(b"r15-low4-pass")
                )
                .is_err(),
                "LOW-4: symlinked keystore dir must be rejected"
            );
            let _ks = OtsKeystoreWal::create_offline(
                &real_dir,
                Network::Testnet,
                4,
                Some(b"r15-low4-pass"),
            )
            .expect("real_dir create must succeed");
            let mode = fs::metadata(&real_dir).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o700, "LOW-4: pre-existing 0755 keystore dir must be tightened to 0700");
        }
    }
}
