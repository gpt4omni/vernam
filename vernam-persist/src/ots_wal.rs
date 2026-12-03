//! Fsync-gated monotonic One-Time Signature (OTS) WAL store and crate-sealed
//! [`OneTimeOtsLeaf`] (`CRIT-R2-01`, `HIGH-01`, `HIGH-02`, `HIGH-03`, `#![forbid(unsafe_code)]`).
//!
//! Uses distinct filenames (`nest_ots_wal.bin` + companion MAC-authenticated HWM anchor
//! `nest_ots_hwm.bin` + crash-safe OS `try_lock()` `.nest_ots_wal.lock`) so it NEVER collides
//! with legacy `ots_state.wal`, prevents concurrent multi-handle leaf reuse, fails closed if
//! either WAL or HWM anchor is deleted, and NEVER reuses a one-time CW-MAC key or burned leaf
//! index after a post-rename I/O failure (`HIGH-03`).

use std::fmt;
use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};

use vernam_mem::{ZeroizeSlot, volatile_zero_bytes};
use vernam_primitives::cw_mac::OneTimeCwKey;
use vernam_primitives::domains::{DomainTag, ReplayContext};
use vernam_primitives::field::{NonZeroSecretField, PRIME_P, SecretField, reduce};
use vernam_primitives::keccak256::{Sha3_256, ct_eq_32};

use crate::durable_kernel::PersistError;
use crate::fs_guard::{DirLockGuard, generate_fresh_mac_salt, open_0600_write_truncate};

/// Primary Nest OTS WAL filename (distinct from legacy `src/ots_wal.rs` `ots_state.wal`).
pub const NEST_OTS_WAL_FILE: &str = "nest_ots_wal.bin";

/// Companion MAC-authenticated high-water-mark anchor filename (`HIGH-01`).
pub const NEST_OTS_HWM_FILE: &str = "nest_ots_hwm.bin";

const NEST_OTS_LOCK_FILE: &str = ".nest_ots_wal.lock";

const OTS_WAL_MAGIC: [u8; 8] = *b"VRNMOTS2";
const OTS_WAL_RECORD_LEN: usize = 8 + 8 + 32 + 1 + 16 + 16; // magic(8) + next_leaf(8) + digest(32) + tier(1) + mac_salt(16) + mac(16) = 81

const OTS_HWM_MAGIC: [u8; 8] = *b"VRNMOHW2";
const OTS_HWM_RECORD_LEN: usize = 8 + 8 + 16 + 16; // magic(8) + hwm_next_leaf(8) + mac_salt(16) + mac(16) = 48

fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, PersistError> {
    if bytes.len() < off + 8 {
        return Err(PersistError::CorruptWal);
    }
    Ok(u64::from_le_bytes([
        bytes[off],
        bytes[off + 1],
        bytes[off + 2],
        bytes[off + 3],
        bytes[off + 4],
        bytes[off + 5],
        bytes[off + 6],
        bytes[off + 7],
    ]))
}

fn read_u128_le_16(bytes: &[u8; 32]) -> u128 {
    u128::from_le_bytes([
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7], bytes[8],
        bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
    ])
}

/// Linear move-only OTS signing capability minted ONLY by [`OtsWalStore::burn_leaf_and_fsync`]
/// strictly AFTER durable `fsync` + atomic `rename` + parent-directory `fsync` (`CRIT-R2-01`).
///
/// Private fields and crate-private constructor make forging `OneTimeOtsLeaf` outside
/// `vernam-persist` a hard Rust compile error (`rustc E0451 / E0603`).
#[must_use = "OneTimeOtsLeaf represents a permanently burned OTS index"]
pub struct OneTimeOtsLeaf {
    leaf_index: u64,
    msg_digest: [u8; 32],
    tier: u8,
}

impl OneTimeOtsLeaf {
    /// Crate-private constructor callable ONLY by `OtsWalStore` after durable `fsync`.
    pub(crate) const fn mint_after_fsync(leaf_index: u64, msg_digest: [u8; 32], tier: u8) -> Self {
        Self {
            leaf_index,
            msg_digest,
            tier,
        }
    }

    #[inline(always)]
    pub const fn leaf_index(&self) -> u64 {
        self.leaf_index
    }

    /// Consume this burned OTS leaf by value inside a signing closure and volatile-scrub
    /// its fields immediately on drop.
    pub fn consume_for_signing<R>(self, op: impl FnOnce(u64, [u8; 32], u8) -> R) -> R {
        op(self.leaf_index, self.msg_digest, self.tier)
    }
}

impl ZeroizeSlot for OneTimeOtsLeaf {
    fn zeroize_in_place(&mut self) {
        vernam_mem::volatile_zero_u64(&mut self.leaf_index);
        volatile_zero_bytes(&mut self.msg_digest);
        let mut t = [self.tier];
        volatile_zero_bytes(&mut t);
        self.tier = t[0];
    }
}

impl Drop for OneTimeOtsLeaf {
    fn drop(&mut self) {
        self.zeroize_in_place();
    }
}

impl fmt::Debug for OneTimeOtsLeaf {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OneTimeOtsLeaf")
            .field("leaf_index", &self.leaf_index)
            .field("tier", &self.tier)
            .field("msg_digest", &"[REDACTED]")
            .finish()
    }
}

fn derive_ots_wal_cw_key(
    seed: &[u8; 32],
    seq: u64,
    mac_salt: &[u8; 16],
    label_r: &[u8],
    label_s: &[u8],
) -> Result<OneTimeCwKey, PersistError> {
    if *mac_salt == [0u8; 16] {
        return Err(PersistError::CorruptWal);
    }
    let mut h1 = Sha3_256::new();
    h1.update(label_r);
    h1.update(seed);
    h1.update(&seq.to_le_bytes());
    h1.update(mac_salt);
    let mut r_bytes = h1.finalize();

    let mut h2 = Sha3_256::new();
    h2.update(label_s);
    h2.update(seed);
    h2.update(&seq.to_le_bytes());
    h2.update(mac_salt);
    let mut s_bytes = h2.finalize();

    let mut r_raw = reduce(read_u128_le_16(&r_bytes));
    if r_raw == 0 {
        r_raw = 1;
    }
    let s_raw = reduce(read_u128_le_16(&s_bytes));
    volatile_zero_bytes(&mut r_bytes);
    volatile_zero_bytes(&mut s_bytes);

    let r = NonZeroSecretField::new(r_raw % PRIME_P).map_err(|_| PersistError::CorruptWal)?;
    let s = SecretField::new(s_raw).map_err(|_| PersistError::CorruptWal)?;
    Ok(OneTimeCwKey::from_secrets(r, s))
}

fn ots_wal_context(chain_id: u64, seq: u64) -> ReplayContext {
    ReplayContext::new(chain_id, 0, seq, 0, DomainTag::OtsWalRecordMac)
}

fn ots_hwm_context(chain_id: u64, seq: u64) -> ReplayContext {
    ReplayContext::new(chain_id, 1, seq, 0, DomainTag::OtsWalRecordMac)
}

fn has_ots_tmp_residue(dir: &Path) -> Result<bool, PersistError> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        if let Some(name) = entry.file_name().to_str() {
            if name.starts_with("nest_ots_wal.bin.tmp.")
                || name.starts_with("nest_ots_hwm.bin.tmp.")
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Remove stale `nest_ots_wal.bin.tmp.*` and `nest_ots_hwm.bin.tmp.*` temporary files left behind
/// by a pre-rename crash or I/O error (`PRS-01`).
fn cleanup_ots_tmp_files(dir: &Path) -> Result<(), PersistError> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        if let Some(name) = entry.file_name().to_str() {
            if name.starts_with("nest_ots_wal.bin.tmp.")
                || name.starts_with("nest_ots_hwm.bin.tmp.")
            {
                let path = entry.path();
                if path.is_file() {
                    let _ = fs::remove_file(&path);
                }
            }
        }
    }
    Ok(())
}

/// Durable, exclusively locked, MAC-authenticated monotonic OTS burn WAL (`nest_ots_wal.bin` +
/// companion HWM anchor `nest_ots_hwm.bin`) (`HIGH-01`, `HIGH-02`, `HIGH-03`).
///
/// Guarantees a leaf index is durably `fsync`ed + atomically renamed + directory-synced
/// BEFORE a [`OneTimeOtsLeaf`] can ever exist in memory, forbids concurrent handles via
/// crash-safe OS `try_lock()`, fails closed if either WAL or HWM is missing, and latches
/// `io_halted = true` on any post-MAC/post-rename I/O failure so one-time CW-MAC keys and
/// burned leaf indices are NEVER reused (`HIGH-03`).
pub struct OtsWalStore {
    dir: PathBuf,
    chain_id: u64,
    key_seed: [u8; 32],
    next_leaf_index: u64,
    io_halted: bool,
    _lock_guard: DirLockGuard,
}

impl OtsWalStore {
    /// Open an existing `nest_ots_wal.bin` + `nest_ots_hwm.bin` pair (verifying rotating
    /// CW-MACs and monotonicity) or initialize a brand-new genesis store at leaf 0.
    pub fn open(
        dir: impl AsRef<Path>,
        chain_id: u64,
        key_seed: [u8; 32],
    ) -> Result<Self, PersistError> {
        let dir = dir.as_ref().to_path_buf();
        fs::create_dir_all(&dir)?;
        let lock_guard = DirLockGuard::acquire(&dir, NEST_OTS_LOCK_FILE)?;

        let wal_path = dir.join(NEST_OTS_WAL_FILE);
        let hwm_path = dir.join(NEST_OTS_HWM_FILE);
        let wal_exists = wal_path.exists();
        let hwm_exists = hwm_path.exists();

        if !wal_exists && !hwm_exists {
            if has_ots_tmp_residue(&dir)? {
                return Err(PersistError::MissingWalOrManifest);
            }
            let mut mac_started = false;
            let mut renamed = false;
            Self::write_and_verify_wal_record(
                &dir,
                chain_id,
                &key_seed,
                0,
                [0u8; 32],
                0,
                &mut mac_started,
                &mut renamed,
            )?;
            Self::write_and_verify_hwm_record(&dir, chain_id, &key_seed, 0)?;
            return Ok(Self {
                dir,
                chain_id,
                key_seed,
                next_leaf_index: 0,
                io_halted: false,
                _lock_guard: lock_guard,
            });
        }

        if !wal_exists || !hwm_exists {
            return Err(PersistError::MissingWalOrManifest);
        }

        Self::open_verified_existing(dir, chain_id, key_seed, lock_guard)
    }

    /// Reopen an existing OTS WAL store strictly, failing closed with
    /// [`PersistError::MissingWalOrManifest`] if either `nest_ots_wal.bin` or
    /// `nest_ots_hwm.bin` is absent (never initializing genesis).
    pub fn open_existing(
        dir: impl AsRef<Path>,
        chain_id: u64,
        key_seed: [u8; 32],
    ) -> Result<Self, PersistError> {
        let dir = dir.as_ref().to_path_buf();
        if !dir.exists() {
            return Err(PersistError::MissingWalOrManifest);
        }
        let lock_guard = DirLockGuard::acquire(&dir, NEST_OTS_LOCK_FILE)?;
        let wal_path = dir.join(NEST_OTS_WAL_FILE);
        let hwm_path = dir.join(NEST_OTS_HWM_FILE);
        if !wal_path.exists() || !hwm_path.exists() {
            return Err(PersistError::MissingWalOrManifest);
        }
        Self::open_verified_existing(dir, chain_id, key_seed, lock_guard)
    }

    fn open_verified_existing(
        dir: PathBuf,
        chain_id: u64,
        key_seed: [u8; 32],
        lock_guard: DirLockGuard,
    ) -> Result<Self, PersistError> {
        let wal_bytes = fs::read(dir.join(NEST_OTS_WAL_FILE))?;
        let hwm_bytes = fs::read(dir.join(NEST_OTS_HWM_FILE))?;
        let (wal_next, _, _) = Self::verify_wal_bytes(&wal_bytes, chain_id, &key_seed)?;
        let hwm_next = Self::verify_hwm_bytes(&hwm_bytes, chain_id, &key_seed)?;

        // WAL rollback below HWM anchor is strictly rejected (prevents leaf reuse!).
        if wal_next < hwm_next {
            return Err(PersistError::CorruptWal);
        }
        // Crash recovery window: WAL advanced by 1 before HWM rename completed.
        // Monotonically advance HWM to wal_next so burned leaf is never reused.
        if wal_next > hwm_next {
            if wal_next != hwm_next.saturating_add(1) {
                return Err(PersistError::CorruptWal);
            }
            Self::write_and_verify_hwm_record(&dir, chain_id, &key_seed, wal_next)?;
        }

        // PRS-01: Remove stale pre-rename temporary WAL/HWM files after verified recovery.
        cleanup_ots_tmp_files(&dir)?;

        Ok(Self {
            dir,
            chain_id,
            key_seed,
            next_leaf_index: wal_next,
            io_halted: false,
            _lock_guard: lock_guard,
        })
    }

    fn verify_wal_bytes(
        bytes: &[u8],
        chain_id: u64,
        key_seed: &[u8; 32],
    ) -> Result<(u64, [u8; 32], u8), PersistError> {
        if bytes.len() != OTS_WAL_RECORD_LEN || bytes[..8] != OTS_WAL_MAGIC {
            return Err(PersistError::CorruptWal);
        }
        let next_leaf = read_u64_le(bytes, 8)?;
        let mut digest = [0u8; 32];
        digest.copy_from_slice(&bytes[16..48]);
        let tier = bytes[48];
        let mut mac_salt = [0u8; 16];
        mac_salt.copy_from_slice(&bytes[49..65]);
        let mut mac = [0u8; 16];
        mac.copy_from_slice(&bytes[65..81]);

        let key = derive_ots_wal_cw_key(
            key_seed,
            next_leaf,
            &mac_salt,
            b"VRNM-OTS-WAL-KEY-R-V2",
            b"VRNM-OTS-WAL-KEY-S-V2",
        )?;
        let ctx = ots_wal_context(chain_id, next_leaf);
        key.verify_context_bytes(&ctx, &bytes[..65], &mac)
            .map_err(|_| PersistError::MacVerificationFailed)?;
        Ok((next_leaf, digest, tier))
    }

    fn verify_hwm_bytes(
        bytes: &[u8],
        chain_id: u64,
        key_seed: &[u8; 32],
    ) -> Result<u64, PersistError> {
        if bytes.len() != OTS_HWM_RECORD_LEN || bytes[..8] != OTS_HWM_MAGIC {
            return Err(PersistError::CorruptWal);
        }
        let hwm_next = read_u64_le(bytes, 8)?;
        let mut mac_salt = [0u8; 16];
        mac_salt.copy_from_slice(&bytes[16..32]);
        let mut mac = [0u8; 16];
        mac.copy_from_slice(&bytes[32..48]);

        let key = derive_ots_wal_cw_key(
            key_seed,
            hwm_next,
            &mac_salt,
            b"VRNM-OTS-HWM-KEY-R-V2",
            b"VRNM-OTS-HWM-KEY-S-V2",
        )?;
        let ctx = ots_hwm_context(chain_id, hwm_next);
        key.verify_context_bytes(&ctx, &bytes[..32], &mac)
            .map_err(|_| PersistError::MacVerificationFailed)?;
        Ok(hwm_next)
    }

    #[allow(clippy::too_many_arguments)]
    fn write_and_verify_wal_record(
        dir: &Path,
        chain_id: u64,
        key_seed: &[u8; 32],
        next_leaf: u64,
        msg_digest: [u8; 32],
        tier: u8,
        mac_started: &mut bool,
        renamed: &mut bool,
    ) -> Result<(), PersistError> {
        let mac_salt = generate_fresh_mac_salt()?;
        let mut body = [0u8; 65];
        body[..8].copy_from_slice(&OTS_WAL_MAGIC);
        body[8..16].copy_from_slice(&next_leaf.to_le_bytes());
        body[16..48].copy_from_slice(&msg_digest);
        body[48] = tier;
        body[49..65].copy_from_slice(&mac_salt);

        // HIGH-03 / PRS-01: Mark boundary BEFORE deriving the fresh salted CW-MAC key!
        *mac_started = true;
        let key = derive_ots_wal_cw_key(
            key_seed,
            next_leaf,
            &mac_salt,
            b"VRNM-OTS-WAL-KEY-R-V2",
            b"VRNM-OTS-WAL-KEY-S-V2",
        )?;
        let ctx = ots_wal_context(chain_id, next_leaf);
        let mac = key
            .mac_context_bytes(&ctx, &body)
            .map_err(|_| PersistError::CorruptWal)?;

        let mut record = [0u8; OTS_WAL_RECORD_LEN];
        record[..65].copy_from_slice(&body);
        record[65..81].copy_from_slice(&mac);

        let tmp_path = dir.join(format!("nest_ots_wal.bin.tmp.{next_leaf}"));
        let final_path = dir.join(NEST_OTS_WAL_FILE);
        {
            let mut f = open_0600_write_truncate(&tmp_path)?;
            f.write_all(&record)?;
            f.sync_all()?;
        }
        fs::rename(&tmp_path, &final_path)?;
        // HIGH-03: POSIX rename succeeded; `next_leaf` is committed on disk!
        *renamed = true;
        File::open(dir)?.sync_all()?;

        let read_back = fs::read(&final_path)?;
        let (rb_next, rb_digest, rb_tier) = Self::verify_wal_bytes(&read_back, chain_id, key_seed)?;
        if rb_next != next_leaf || !ct_eq_32(&rb_digest, &msg_digest) || rb_tier != tier {
            return Err(PersistError::ReadBackMismatch);
        }
        Ok(())
    }

    fn write_and_verify_hwm_record(
        dir: &Path,
        chain_id: u64,
        key_seed: &[u8; 32],
        hwm_next: u64,
    ) -> Result<(), PersistError> {
        let mac_salt = generate_fresh_mac_salt()?;
        let mut body = [0u8; 32];
        body[..8].copy_from_slice(&OTS_HWM_MAGIC);
        body[8..16].copy_from_slice(&hwm_next.to_le_bytes());
        body[16..32].copy_from_slice(&mac_salt);

        let key = derive_ots_wal_cw_key(
            key_seed,
            hwm_next,
            &mac_salt,
            b"VRNM-OTS-HWM-KEY-R-V2",
            b"VRNM-OTS-HWM-KEY-S-V2",
        )?;
        let ctx = ots_hwm_context(chain_id, hwm_next);
        let mac = key
            .mac_context_bytes(&ctx, &body)
            .map_err(|_| PersistError::CorruptWal)?;

        let mut record = [0u8; OTS_HWM_RECORD_LEN];
        record[..32].copy_from_slice(&body);
        record[32..48].copy_from_slice(&mac);

        let tmp_path = dir.join(format!("nest_ots_hwm.bin.tmp.{hwm_next}"));
        let final_path = dir.join(NEST_OTS_HWM_FILE);
        {
            let mut f = open_0600_write_truncate(&tmp_path)?;
            f.write_all(&record)?;
            f.sync_all()?;
        }
        fs::rename(&tmp_path, &final_path)?;
        File::open(dir)?.sync_all()?;

        let read_back = fs::read(&final_path)?;
        let rb_hwm = Self::verify_hwm_bytes(&read_back, chain_id, key_seed)?;
        if rb_hwm != hwm_next {
            return Err(PersistError::ReadBackMismatch);
        }
        Ok(())
    }

    /// Monotonically burn the next OTS leaf index to disk (`tmp -> sync_all -> rename ->
    /// dir sync_all -> HWM anchor -> read-back verify`) and ONLY THEN mint [`OneTimeOtsLeaf`].
    ///
    /// On ANY error after one-time CW-MAC derivation or WAL `rename` (`HIGH-03`), NEVER rolls
    /// back `next_leaf_index` or permits reusing `next_leaf`'s CW-MAC key: immediately advances
    /// `next_leaf_index` if `rename` succeeded and latches `io_halted = true` requiring reload
    /// from disk.
    pub fn burn_leaf_and_fsync(
        &mut self,
        msg_digest: [u8; 32],
        tier: u8,
    ) -> Result<OneTimeOtsLeaf, PersistError> {
        if self.io_halted {
            return Err(PersistError::IoHaltedRequiresReload);
        }
        let burned_leaf = self.next_leaf_index;
        let next_leaf = burned_leaf
            .checked_add(1)
            .ok_or(PersistError::SequenceOverflow)?;

        let mut mac_started = false;
        let mut wal_renamed = false;
        if let Err(err) = Self::write_and_verify_wal_record(
            &self.dir,
            self.chain_id,
            &self.key_seed,
            next_leaf,
            msg_digest,
            tier,
            &mut mac_started,
            &mut wal_renamed,
        ) {
            if wal_renamed {
                self.next_leaf_index = next_leaf;
            }
            if mac_started || wal_renamed {
                self.io_halted = true;
            }
            return Err(err);
        }

        // HIGH-03: WAL rename already succeeded on disk; advance in-memory `next_leaf_index`
        // BEFORE attempting companion HWM anchor update so neither `burned_leaf` nor
        // `next_leaf`'s one-time CW-MAC key can ever be reused!
        self.next_leaf_index = next_leaf;
        if let Err(err) =
            Self::write_and_verify_hwm_record(&self.dir, self.chain_id, &self.key_seed, next_leaf)
        {
            self.io_halted = true;
            return Err(err);
        }

        Ok(OneTimeOtsLeaf::mint_after_fsync(
            burned_leaf,
            msg_digest,
            tier,
        ))
    }

    #[inline(always)]
    pub const fn next_leaf_index(&self) -> u64 {
        self.next_leaf_index
    }

    #[inline(always)]
    pub const fn is_io_halted(&self) -> bool {
        self.io_halted
    }
}

impl Drop for OtsWalStore {
    fn drop(&mut self) {
        volatile_zero_bytes(&mut self.key_seed);
    }
}
