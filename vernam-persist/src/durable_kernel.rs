//! Sealed [`DurableKernel`] owning `vernam_kernel::KernelEngine` privately and enforcing
//! single-manifest atomic durability (`VRNMMNF2` + rotating `OneTimeCwKey` MAC + `O_CREAT|O_EXCL`
//! payloads `delta`/`hwm`/`state` `sync_all` + `MANIFEST.tmp` `sync_all` + POSIX `rename` + dir
//! `sync_all` + `MANIFEST.anchor` + read-back verify + infallible Step 4 swap) (`CRIT-R2-01`,
//! `CRIT-R2-04`, `CRIT-01..04`, `HIGH-01..05`, `MED-02`).

use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};

use vernam_kernel::commit_gate::{
    BootMode, CommitGateError, KERNEL_HEADER_BYTES, KernelEngine, KernelStateHeader,
    SafetyFreezeState, WaveProposal, decode_aux_state_bytes,
};
use vernam_kernel::shard_ledger::{AccountId, SealedShardLedger};
use vernam_mem::volatile_zero_bytes;
use vernam_primitives::bft_sm::{BftParams, LockState};
use vernam_primitives::crypto_suite::{CryptoSuiteError, CryptoSuiteId, CryptoSuitePolicy};
use vernam_primitives::cw_mac::OneTimeCwKey;
use vernam_primitives::domains::{DomainTag, ReplayContext};
use vernam_primitives::field::{NonZeroSecretField, PRIME_P, SecretField, reduce};
use vernam_primitives::keccak256::{Sha3_256, ct_eq_32, sha3_256};
use vernam_primitives::multi_asset_turnstile::{AssetPolicyRegistry, MultiSubnetTurnstileRouter};
use vernam_primitives::proof_tokens::{
    BootQuorumMode, BootStatusAck, PhaseHeaderFinality, PhasePrepare, VerifiedQuorumCert,
};

use crate::fs_guard::{
    DirLockGuard, generate_fresh_mac_salt, open_0600_create_new, open_0600_write_truncate,
};

/// Single-manifest format magic header (`VRNMMNF3`, authenticating `delta`, `hwm`, `state`,
/// and per-attempt 128-bit `mac_salt` preventing one-time CW-MAC key reuse across crashes, `PRS-01`).
pub const MANIFEST_MAGIC: [u8; 8] = *b"VRNMMNF3";

const MANIFEST_ANCHOR_MAGIC: [u8; 8] = *b"VRNMANC2";
const MANIFEST_ANCHOR_BYTES: usize = 8 + 8 + 8 + 32 + 16 + 16; // magic(8) + seq(8) + chain_id(8) + manifest_sha3(32) + mac_salt(16) + mac(16) = 88
const KERNEL_LOCK_FILE: &str = ".nest_kernel.lock";

/// Exact byte length of a serialized `MANIFEST.current` file:
/// `magic(8) + seq(8) + payload_seq(8) + commit_nonce(16) + mac_salt(16) + header_len(4)
///  + header(351) + delta_sha3(32) + hwm_sha3(32) + state_sha3(32) + cw_mac(16) = 523` bytes.
pub const MANIFEST_TOTAL_BYTES: usize =
    8 + 8 + 8 + 16 + 16 + 4 + KERNEL_HEADER_BYTES + 32 + 32 + 32 + 16;

fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, PersistError> {
    if bytes.len() < off + 8 {
        return Err(PersistError::CorruptManifest);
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

fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, PersistError> {
    if bytes.len() < off + 4 {
        return Err(PersistError::CorruptManifest);
    }
    Ok(u32::from_le_bytes([
        bytes[off],
        bytes[off + 1],
        bytes[off + 2],
        bytes[off + 3],
    ]))
}

fn read_u128_le_16(bytes: &[u8; 32]) -> u128 {
    u128::from_le_bytes([
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7], bytes[8],
        bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
    ])
}

/// Errors returned by [`DurableKernel`] and [`crate::OtsWalStore`].
#[derive(Debug)]
pub enum PersistError {
    Io(std::io::Error),
    KernelFrozen(SafetyFreezeState),
    BootSyncRequired,
    UnboundPayload,
    /// Stale historical replay or out-of-order future height (`new_height != height + 1`):
    /// NEVER freezes L1 (`CRITICAL-01`).
    StaleOrOutOfOrderHeight,
    /// Delayed lower-view Finality QC after a higher-view local Prepare lock (`ViewRegression`):
    /// NEVER freezes L1 (`CRITICAL-01`).
    StaleView,
    /// Local pre-reserved undo or slot capacity was insufficient: retryable after calling
    /// `try_reserve_for_wave`, NEVER freezes an honest node (`HIGH-04`).
    LocalCapacityExhausted,
    /// Post-MAC/post-rename disk I/O error poisoned this handle to prevent one-time CW-MAC key
    /// reuse or payload truncation (`HIGH-03`). Caller MUST drop and reopen from disk.
    IoHaltedRequiresReload,
    /// Quorum-signed invalid proposal caused durable `SafetyFreezeState::Frozen` to be
    /// persisted to `MANIFEST.current` BEFORE returning this error.
    QuorumSignedInvalidState { reason_code: u16 },
    /// Another process or in-process handle already holds the exclusive directory lock (`HIGH-02`).
    LockContention,
    /// Required WAL, HWM anchor, or `MANIFEST.current` was missing while companion state
    /// markers existed in the directory (fail-closed against reset-to-genesis / leaf-0 reuse).
    MissingWalOrManifest,
    CorruptManifest,
    CorruptWal,
    MacVerificationFailed,
    PayloadDigestMismatch,
    ReadBackMismatch,
    SequenceOverflow,
    Kernel(String),
}

impl From<std::io::Error> for PersistError {
    fn from(err: std::io::Error) -> Self {
        Self::Io(err)
    }
}

/// Derives a fresh single-use [`OneTimeCwKey`] for each `manifest_seq` from a local
/// master seed and volatile-zeroizes its seed on `Drop`.
pub struct RotatingManifestKey {
    master_seed: [u8; 32],
}

impl RotatingManifestKey {
    pub const fn new(master_seed: [u8; 32]) -> Self {
        Self { master_seed }
    }

    fn derive_tagged_key(
        &self,
        chain_id: u64,
        seq: u64,
        mac_salt: &[u8; 16],
        label_r: &[u8],
        label_s: &[u8],
    ) -> Result<OneTimeCwKey, PersistError> {
        let mut hr = Sha3_256::new();
        hr.update(label_r);
        hr.update(&self.master_seed);
        hr.update(&chain_id.to_le_bytes());
        hr.update(&seq.to_le_bytes());
        hr.update(mac_salt);
        let mut r_hash = hr.finalize();

        let mut hs = Sha3_256::new();
        hs.update(label_s);
        hs.update(&self.master_seed);
        hs.update(&chain_id.to_le_bytes());
        hs.update(&seq.to_le_bytes());
        hs.update(mac_salt);
        let mut s_hash = hs.finalize();

        let mut r_raw = reduce(read_u128_le_16(&r_hash));
        if r_raw == 0 {
            r_raw = 1;
        }
        let s_raw = reduce(read_u128_le_16(&s_hash));
        volatile_zero_bytes(&mut r_hash);
        volatile_zero_bytes(&mut s_hash);

        let r =
            NonZeroSecretField::new(r_raw % PRIME_P).map_err(|_| PersistError::CorruptManifest)?;
        let s = SecretField::new(s_raw).map_err(|_| PersistError::CorruptManifest)?;
        Ok(OneTimeCwKey::from_secrets(r, s))
    }

    /// Derive a fresh single-use `OneTimeCwKey` bound strictly to `(chain_id, seq, mac_salt)`
    /// (`PRS-01`), guaranteeing unique `(r, s)` across pre-rename crashes and reboots.
    pub fn derive_key_for_seq_with_salt(
        &self,
        chain_id: u64,
        seq: u64,
        mac_salt: &[u8; 16],
    ) -> Result<OneTimeCwKey, PersistError> {
        if *mac_salt == [0u8; 16] {
            return Err(PersistError::CorruptManifest);
        }
        self.derive_tagged_key(
            chain_id,
            seq,
            mac_salt,
            b"VRNM-MANIFEST-KEY-R-V2",
            b"VRNM-MANIFEST-KEY-S-V2",
        )
    }

    /// Legacy deterministic helper retained for compatibility; internal writes always use
    /// [`Self::derive_key_for_seq_with_salt`] with a fresh 128-bit per-attempt OS CSPRNG salt.
    pub fn derive_key_for_seq(&self, chain_id: u64, seq: u64) -> Result<OneTimeCwKey, PersistError> {
        self.derive_tagged_key(
            chain_id,
            seq,
            &[0u8; 16],
            b"VRNM-MANIFEST-KEY-R-V1",
            b"VRNM-MANIFEST-KEY-S-V1",
        )
    }

    fn derive_anchor_key_for_seq_with_salt(
        &self,
        chain_id: u64,
        seq: u64,
        mac_salt: &[u8; 16],
    ) -> Result<OneTimeCwKey, PersistError> {
        if *mac_salt == [0u8; 16] {
            return Err(PersistError::CorruptManifest);
        }
        self.derive_tagged_key(
            chain_id,
            seq,
            mac_salt,
            b"VRNM-ANCHOR-KEY-R-V2",
            b"VRNM-ANCHOR-KEY-S-V2",
        )
    }
}

impl Drop for RotatingManifestKey {
    fn drop(&mut self) {
        volatile_zero_bytes(&mut self.master_seed);
    }
}

/// Peer-quorum Boot Catch-Up Barrier gate (`CRIT-R2-04`, `HIGH-01`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BootSyncGate {
    boot_mode: BootMode,
}

impl BootSyncGate {
    #[inline(always)]
    pub const fn mode(&self) -> BootMode {
        self.boot_mode
    }

    #[inline(always)]
    pub const fn is_active(&self) -> bool {
        matches!(self.boot_mode, BootMode::Active)
    }

    #[inline(always)]
    pub const fn required_boot_nonce(&self) -> Option<[u8; 32]> {
        match self.boot_mode {
            BootMode::Active => None,
            BootMode::BootSyncOnly { boot_nonce, .. } => Some(boot_nonce),
        }
    }

    #[inline(always)]
    pub const fn observed_peer_tip(&self) -> Option<(u64, [u8; 32])> {
        match self.boot_mode {
            BootMode::Active => None,
            BootMode::BootSyncOnly {
                observed_peer_tip, ..
            } => observed_peer_tip,
        }
    }
}

struct VerifiedManifestRecord {
    seq: u64,
    payload_seq: u64,
    commit_nonce: [u8; 16],
    header_bytes: [u8; KERNEL_HEADER_BYTES],
    delta_sha3: [u8; 32],
    hwm_sha3: [u8; 32],
    state_sha3: [u8; 32],
}

fn has_prior_kernel_files(dir: &Path) -> Result<bool, PersistError> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        if let Some(name) = entry.file_name().to_str() {
            if name == "MANIFEST.anchor"
                || name.starts_with("MANIFEST.tmp.")
                || name.starts_with("MANIFEST.anchor.tmp.")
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

fn parse_orphan_seq(name: &str) -> Option<u64> {
    if let Some(rest) = name.strip_prefix("delta_").and_then(|s| s.strip_suffix(".bin")) {
        return rest.parse::<u64>().ok();
    }
    if let Some(rest) = name.strip_prefix("hwm_").and_then(|s| s.strip_suffix(".bin")) {
        return rest.parse::<u64>().ok();
    }
    if let Some(rest) = name.strip_prefix("state_").and_then(|s| s.strip_suffix(".bin")) {
        return rest.parse::<u64>().ok();
    }
    if let Some(rest) = name.strip_prefix("MANIFEST.tmp.") {
        return rest.parse::<u64>().ok();
    }
    if let Some(rest) = name.strip_prefix("MANIFEST.anchor.tmp.") {
        return rest.parse::<u64>().ok();
    }
    None
}

/// Remove uncommitted orphan files (`delta_k.bin`, `hwm_k.bin`, `state_k.bin`,
/// `MANIFEST.tmp.k`, `MANIFEST.anchor.tmp.k`) strictly above `committed_seq` on boot (`HIGH-03`).
///
/// Committed files with `k <= committed_seq` are NEVER touched.
fn cleanup_orphan_files_above_seq(dir: &Path, committed_seq: u64) -> Result<(), PersistError> {
    let mut removed_any = false;
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        if let Some(name) = entry.file_name().to_str() {
            if let Some(k) = parse_orphan_seq(name) {
                if k > committed_seq {
                    let path = entry.path();
                    if path.is_file() {
                        fs::remove_file(&path)?;
                        removed_any = true;
                    }
                }
            }
        }
    }
    if removed_any {
        File::open(dir)?.sync_all()?;
    }
    Ok(())
}

/// Best-effort cleanup of uncommitted payload/temp files for a single failed pre-rename `seq`
/// (`HIGH-03`).
fn cleanup_uncommitted_seq_files(dir: &Path, seq: u64, remove_tmp_manifest: bool) {
    let _ = fs::remove_file(dir.join(format!("delta_{seq}.bin")));
    let _ = fs::remove_file(dir.join(format!("hwm_{seq}.bin")));
    let _ = fs::remove_file(dir.join(format!("state_{seq}.bin")));
    if remove_tmp_manifest {
        let _ = fs::remove_file(dir.join(format!("MANIFEST.tmp.{seq}")));
    }
    let _ = fs::remove_file(dir.join(format!("MANIFEST.anchor.tmp.{seq}")));
}

/// Sealed persistence facade privately owning `vernam_kernel::KernelEngine`.
///
/// Outer code (`vernam-node`) can ONLY mutate canonical ledger/consensus state through
/// `DurableKernel::commit_wave` (when `Active`) or `DurableKernel::commit_catchup_wave`
/// (during `BootSyncOnly`), enforcing the full atomic manifest protocol, crash-safe OS
/// `try_lock()` directory locking (`HIGH-02`), post-rename poison protection (`HIGH-03`),
/// full `TurnstileRegistry` + `pop_replay_nonces` + `slashed_accounts` +
/// `spent_shield_nullifiers` durability, and durable safety freeze.
pub struct DurableKernel {
    engine: KernelEngine,
    storage_dir: PathBuf,
    manifest_key: RotatingManifestKey,
    last_payload_seq: u64,
    last_delta_sha3: [u8; 32],
    last_hwm_sha3: [u8; 32],
    last_state_sha3: [u8; 32],
    io_halted: bool,
    _lock_guard: DirLockGuard,
}

impl DurableKernel {
    /// Open an existing durable kernel from `storage_dir` or initialize a fresh Genesis state
    /// on default `shard_id = 0` (`height == 0 && manifest_seq == 0`).
    pub fn open_or_genesis(
        storage_dir: impl AsRef<Path>,
        chain_id: u64,
        active_committee_root: [u8; 32],
        manifest_seed: [u8; 32],
        boot_nonce: [u8; 32],
        genesis_accounts: &[([u8; 32], u64)],
    ) -> Result<Self, PersistError> {
        Self::open_or_genesis_on_shard(
            storage_dir,
            chain_id,
            0,
            active_committee_root,
            manifest_seed,
            boot_nonce,
            genesis_accounts,
        )
    }

    /// Open an existing durable kernel from `storage_dir` or initialize a fresh Genesis state
    /// on an explicit `shard_id` (`F-10`).
    ///
    /// When reopening an existing store, strictly verifies that the persisted header's `shard_id`
    /// matches the requested `shard_id`, failing closed with [`PersistError::CorruptManifest`] on
    /// cross-shard directory mismatch.
    #[allow(clippy::too_many_arguments)]
    pub fn open_or_genesis_on_shard(
        storage_dir: impl AsRef<Path>,
        chain_id: u64,
        shard_id: u16,
        active_committee_root: [u8; 32],
        manifest_seed: [u8; 32],
        boot_nonce: [u8; 32],
        genesis_accounts: &[([u8; 32], u64)],
    ) -> Result<Self, PersistError> {
        let dir = storage_dir.as_ref().to_path_buf();
        fs::create_dir_all(&dir)?;
        let lock_guard = DirLockGuard::acquire(&dir, KERNEL_LOCK_FILE)?;
        let manifest_key = RotatingManifestKey::new(manifest_seed);
        let manifest_path = dir.join("MANIFEST.current");

        if !manifest_path.exists() {
            if has_prior_kernel_files(&dir)? {
                return Err(PersistError::MissingWalOrManifest);
            }
            let engine = KernelEngine::from_genesis_on_shard(
                chain_id,
                shard_id,
                active_committee_root,
                genesis_accounts,
            )
            .map_err(|e| PersistError::Kernel(format!("{e:?}")))?;
            let delta = engine.ledger().encode_dirty_snapshot_bytes();
            let hwm = engine.ledger().encode_hwm_bytes();
            let state = engine.encode_aux_state_bytes();
            let header_bytes = engine.header().to_canonical_bytes();
            let commit_nonce = [0u8; 16];

            let (delta_sha3, hwm_sha3, state_sha3) =
                Self::write_payloads_and_fsync(&dir, 0, &delta, &hwm, &state)?;
            let mut mac_started = false;
            let mut renamed = false;
            if let Err(err) = Self::write_and_verify_manifest(
                &dir,
                chain_id,
                &manifest_key,
                0,
                0,
                commit_nonce,
                &header_bytes,
                delta_sha3,
                hwm_sha3,
                state_sha3,
                &mut mac_started,
                &mut renamed,
            ) {
                if !renamed {
                    cleanup_uncommitted_seq_files(&dir, 0, true);
                }
                return Err(err);
            }

            return Ok(Self {
                engine,
                storage_dir: dir,
                manifest_key,
                last_payload_seq: 0,
                last_delta_sha3: delta_sha3,
                last_hwm_sha3: hwm_sha3,
                last_state_sha3: state_sha3,
                io_halted: false,
                _lock_guard: lock_guard,
            });
        }

        let reopened =
            Self::open_verified_existing(dir, chain_id, manifest_key, boot_nonce, lock_guard)?;
        if reopened.header().shard_id() != shard_id {
            return Err(PersistError::CorruptManifest);
        }
        Ok(reopened)
    }

    /// Reopen an existing durable kernel strictly, failing closed with
    /// [`PersistError::MissingWalOrManifest`] if `MANIFEST.current` or `MANIFEST.anchor` is absent.
    pub fn open_existing(
        storage_dir: impl AsRef<Path>,
        chain_id: u64,
        manifest_seed: [u8; 32],
        boot_nonce: [u8; 32],
    ) -> Result<Self, PersistError> {
        let dir = storage_dir.as_ref().to_path_buf();
        if !dir.exists() {
            return Err(PersistError::MissingWalOrManifest);
        }
        let lock_guard = DirLockGuard::acquire(&dir, KERNEL_LOCK_FILE)?;
        let manifest_key = RotatingManifestKey::new(manifest_seed);
        if !dir.join("MANIFEST.current").exists() {
            return Err(PersistError::MissingWalOrManifest);
        }
        Self::open_verified_existing(dir, chain_id, manifest_key, boot_nonce, lock_guard)
    }

    fn open_verified_existing(
        dir: PathBuf,
        chain_id: u64,
        manifest_key: RotatingManifestKey,
        boot_nonce: [u8; 32],
        lock_guard: DirLockGuard,
    ) -> Result<Self, PersistError> {
        let manifest_path = dir.join("MANIFEST.current");
        let anchor_path = dir.join("MANIFEST.anchor");
        if !anchor_path.exists() {
            return Err(PersistError::MissingWalOrManifest);
        }

        let manifest_bytes = fs::read(&manifest_path)?;
        let rec = Self::parse_and_verify_manifest(&manifest_bytes, chain_id, &manifest_key)?;

        let anchor_bytes = fs::read(&anchor_path)?;
        let (anchor_seq, anchor_manifest_sha3) =
            Self::parse_and_verify_anchor(&anchor_bytes, chain_id, &manifest_key)?;
        if rec.seq < anchor_seq {
            return Err(PersistError::CorruptManifest);
        }
        if rec.seq == anchor_seq && !ct_eq_32(&sha3_256(&manifest_bytes), &anchor_manifest_sha3) {
            return Err(PersistError::CorruptManifest);
        }
        // Crash recovery window: MANIFEST.current advanced by 1 before MANIFEST.anchor rename.
        // SLICE-A-04: Validate step bound now, but DO NOT advance MANIFEST.anchor until AFTER
        // all referenced payload files, SHA3-256 digests, header, ledger, aux state, and boot
        // invariants are 100% verified!
        let needs_anchor_advance = if rec.seq > anchor_seq {
            if rec.seq != anchor_seq.saturating_add(1) {
                return Err(PersistError::CorruptManifest);
            }
            true
        } else {
            false
        };

        let header =
            KernelStateHeader::from_verified_manifest_bytes(&rec.header_bytes, chain_id, rec.seq)
                .map_err(|_| PersistError::CorruptManifest)?;

        let delta_path = dir.join(format!("delta_{}.bin", rec.payload_seq));
        let hwm_path = dir.join(format!("hwm_{}.bin", rec.payload_seq));
        let state_path = dir.join(format!("state_{}.bin", rec.payload_seq));
        let delta_bytes = fs::read(&delta_path)?;
        let hwm_bytes = fs::read(&hwm_path)?;
        let state_bytes = fs::read(&state_path)?;
        if !ct_eq_32(&sha3_256(&delta_bytes), &rec.delta_sha3)
            || !ct_eq_32(&sha3_256(&hwm_bytes), &rec.hwm_sha3)
            || !ct_eq_32(&sha3_256(&state_bytes), &rec.state_sha3)
        {
            return Err(PersistError::PayloadDigestMismatch);
        }

        let ledger = SealedShardLedger::from_verified_snapshot_bytes(&delta_bytes)
            .map_err(|_| PersistError::CorruptManifest)?;
        let (
            turnstiles,
            pop_replay_nonces,
            slashed_accounts,
            spent_shield_nullifiers,
            bonded_balances,
            sovereign,
        ) = decode_aux_state_bytes(&state_bytes).map_err(|_| PersistError::CorruptManifest)?;
        let engine = KernelEngine::from_verified_boot_state_with_sovereign(
            header,
            ledger,
            turnstiles,
            pop_replay_nonces,
            slashed_accounts,
            spent_shield_nullifiers,
            bonded_balances,
            sovereign,
            boot_nonce,
        )
        .map_err(|e| PersistError::Kernel(format!("{e:?}")))?;

        // SLICE-A-04: All payload files, SHA3-256 digests, and boot invariants verified.
        // Only now is it safe to advance MANIFEST.anchor and prune orphan files above rec.seq.
        if needs_anchor_advance {
            Self::write_and_verify_anchor(
                &dir,
                chain_id,
                &manifest_key,
                rec.seq,
                sha3_256(&manifest_bytes),
            )?;
        }

        // HIGH-03: Remove any uncommitted orphan payload/temp files with seq > rec.seq left by
        // a crash or transient I/O error before MANIFEST.current rename, preserving all k <= rec.seq.
        cleanup_orphan_files_above_seq(&dir, rec.seq)?;

        Ok(Self {
            engine,
            storage_dir: dir,
            manifest_key,
            last_payload_seq: rec.payload_seq,
            last_delta_sha3: rec.delta_sha3,
            last_hwm_sha3: rec.hwm_sha3,
            last_state_sha3: rec.state_sha3,
            io_halted: false,
            _lock_guard: lock_guard,
        })
    }

    /// Write immutable `delta_{seq}.bin`, `hwm_{seq}.bin`, `state_{seq}.bin` using
    /// `O_CREAT | O_EXCL` (`open_0600_create_new`) so committed payload files can NEVER be
    /// truncated or clobbered in place (`HIGH-03`).
    ///
    /// If any pre-rename write or `sync_all` fails, unlinks ONLY the files newly created by
    /// this call so transient I/O errors never brick future commits with `AlreadyExists`.
    fn write_payloads_and_fsync(
        dir: &Path,
        seq: u64,
        delta: &[u8],
        hwm: &[u8],
        state: &[u8],
    ) -> Result<([u8; 32], [u8; 32], [u8; 32]), PersistError> {
        let delta_path = dir.join(format!("delta_{seq}.bin"));
        let hwm_path = dir.join(format!("hwm_{seq}.bin"));
        let state_path = dir.join(format!("state_{seq}.bin"));
        let mut created_delta = false;
        let mut created_hwm = false;
        let mut created_state = false;

        let res = (|| -> Result<([u8; 32], [u8; 32], [u8; 32]), PersistError> {
            {
                let mut df = open_0600_create_new(&delta_path)?;
                created_delta = true;
                df.write_all(delta)?;
                df.sync_all()?;
            }
            {
                let mut hf = open_0600_create_new(&hwm_path)?;
                created_hwm = true;
                hf.write_all(hwm)?;
                hf.sync_all()?;
            }
            {
                let mut sf = open_0600_create_new(&state_path)?;
                created_state = true;
                sf.write_all(state)?;
                sf.sync_all()?;
            }
            // SLICE-A-04: Fsync parent directory AFTER syncing all newly created payload files
            // and STRICTLY BEFORE atomic MANIFEST.current rename so POSIX directory entries
            // for delta/hwm/state are durable before MANIFEST.current can reference them.
            File::open(dir)?.sync_all()?;
            Ok((sha3_256(delta), sha3_256(hwm), sha3_256(state)))
        })();

        if res.is_err() {
            if created_state {
                let _ = fs::remove_file(&state_path);
            }
            if created_hwm {
                let _ = fs::remove_file(&hwm_path);
            }
            if created_delta {
                let _ = fs::remove_file(&delta_path);
            }
        }
        res
    }

    fn write_and_verify_anchor(
        dir: &Path,
        chain_id: u64,
        manifest_key: &RotatingManifestKey,
        seq: u64,
        manifest_sha3: [u8; 32],
    ) -> Result<(), PersistError> {
        let mac_salt = generate_fresh_mac_salt()?;
        let mut buf = [0u8; MANIFEST_ANCHOR_BYTES];
        buf[..8].copy_from_slice(&MANIFEST_ANCHOR_MAGIC);
        buf[8..16].copy_from_slice(&seq.to_le_bytes());
        buf[16..24].copy_from_slice(&chain_id.to_le_bytes());
        buf[24..56].copy_from_slice(&manifest_sha3);
        buf[56..72].copy_from_slice(&mac_salt);

        let key = manifest_key.derive_anchor_key_for_seq_with_salt(chain_id, seq, &mac_salt)?;
        let ctx = ReplayContext::new(chain_id, 1, seq, 0, DomainTag::ManifestStorageMac);
        let mac = key
            .mac_context_bytes(&ctx, &buf[..72])
            .map_err(|_| PersistError::CorruptManifest)?;
        buf[72..88].copy_from_slice(&mac);

        let tmp_path = dir.join(format!("MANIFEST.anchor.tmp.{seq}"));
        let final_path = dir.join("MANIFEST.anchor");
        {
            let mut af = open_0600_write_truncate(&tmp_path)?;
            af.write_all(&buf)?;
            af.sync_all()?;
        }
        fs::rename(&tmp_path, &final_path)?;
        File::open(dir)?.sync_all()?;

        let rb = fs::read(&final_path)?;
        let (rb_seq, rb_sha3) = Self::parse_and_verify_anchor(&rb, chain_id, manifest_key)?;
        if rb_seq != seq || !ct_eq_32(&rb_sha3, &manifest_sha3) {
            return Err(PersistError::ReadBackMismatch);
        }
        Ok(())
    }

    fn parse_and_verify_anchor(
        bytes: &[u8],
        chain_id: u64,
        manifest_key: &RotatingManifestKey,
    ) -> Result<(u64, [u8; 32]), PersistError> {
        if bytes.len() != MANIFEST_ANCHOR_BYTES || bytes[..8] != MANIFEST_ANCHOR_MAGIC {
            return Err(PersistError::CorruptManifest);
        }
        let seq = read_u64_le(bytes, 8)?;
        let stored_chain_id = read_u64_le(bytes, 16)?;
        if stored_chain_id != chain_id {
            return Err(PersistError::CorruptManifest);
        }
        let mut manifest_sha3 = [0u8; 32];
        manifest_sha3.copy_from_slice(&bytes[24..56]);
        let mut mac_salt = [0u8; 16];
        mac_salt.copy_from_slice(&bytes[56..72]);
        let mut mac = [0u8; 16];
        mac.copy_from_slice(&bytes[72..88]);

        let key = manifest_key.derive_anchor_key_for_seq_with_salt(chain_id, seq, &mac_salt)?;
        let ctx = ReplayContext::new(chain_id, 1, seq, 0, DomainTag::ManifestStorageMac);
        key.verify_context_bytes(&ctx, &bytes[..72], &mac)
            .map_err(|_| PersistError::MacVerificationFailed)?;
        Ok((seq, manifest_sha3))
    }

    #[allow(clippy::too_many_arguments)]
    fn write_and_verify_manifest(
        dir: &Path,
        chain_id: u64,
        manifest_key: &RotatingManifestKey,
        seq: u64,
        payload_seq: u64,
        commit_nonce: [u8; 16],
        header_bytes: &[u8; KERNEL_HEADER_BYTES],
        delta_sha3: [u8; 32],
        hwm_sha3: [u8; 32],
        state_sha3: [u8; 32],
        mac_started: &mut bool,
        renamed: &mut bool,
    ) -> Result<[u8; 16], PersistError> {
        let mac_salt = generate_fresh_mac_salt()?;
        let mut buf = [0u8; MANIFEST_TOTAL_BYTES];
        let mut o = 0usize;
        let mut put = |s: &[u8]| {
            buf[o..o + s.len()].copy_from_slice(s);
            o += s.len();
        };
        put(&MANIFEST_MAGIC);
        put(&seq.to_le_bytes());
        put(&payload_seq.to_le_bytes());
        put(&commit_nonce);
        put(&mac_salt);
        put(&(KERNEL_HEADER_BYTES as u32).to_le_bytes());
        put(header_bytes);
        put(&delta_sha3);
        put(&hwm_sha3);
        put(&state_sha3);
        let mac_offset = o;
        debug_assert_eq!(mac_offset + 16, MANIFEST_TOTAL_BYTES);

        // HIGH-03 / PRS-01: Latch boundary strictly BEFORE deriving seq's fresh salted CW-MAC key!
        *mac_started = true;
        let key = manifest_key.derive_key_for_seq_with_salt(chain_id, seq, &mac_salt)?;
        let ctx = ReplayContext::new(chain_id, 0, seq, 0, DomainTag::ManifestStorageMac);
        let mac = key
            .mac_context_bytes(&ctx, &buf[..mac_offset])
            .map_err(|_| PersistError::CorruptManifest)?;
        buf[mac_offset..mac_offset + 16].copy_from_slice(&mac);

        let tmp_path = dir.join(format!("MANIFEST.tmp.{seq}"));
        let final_path = dir.join("MANIFEST.current");
        {
            let mut mf = open_0600_write_truncate(&tmp_path)?;
            mf.write_all(&buf)?;
            mf.sync_all()?;
        }
        fs::rename(&tmp_path, &final_path)?;
        // HIGH-03: POSIX rename succeeded; `seq` is durably visible in MANIFEST.current!
        *renamed = true;
        File::open(dir)?.sync_all()?;

        let manifest_sha3 = sha3_256(&buf);
        Self::write_and_verify_anchor(dir, chain_id, manifest_key, seq, manifest_sha3)?;

        // Mandatory read-back verification before infallible in-memory swap!
        let read_back = fs::read(&final_path)?;
        let rec = Self::parse_and_verify_manifest(&read_back, chain_id, manifest_key)?;
        if rec.seq != seq
            || rec.payload_seq != payload_seq
            || rec.commit_nonce != commit_nonce
            || !ct_eq_32(&rec.delta_sha3, &delta_sha3)
            || !ct_eq_32(&rec.hwm_sha3, &hwm_sha3)
            || !ct_eq_32(&rec.state_sha3, &state_sha3)
            || rec.header_bytes != *header_bytes
        {
            return Err(PersistError::ReadBackMismatch);
        }
        Ok(rec.commit_nonce)
    }

    fn parse_and_verify_manifest(
        bytes: &[u8],
        chain_id: u64,
        manifest_key: &RotatingManifestKey,
    ) -> Result<VerifiedManifestRecord, PersistError> {
        if bytes.len() != MANIFEST_TOTAL_BYTES || bytes[..8] != MANIFEST_MAGIC {
            return Err(PersistError::CorruptManifest);
        }
        let seq = read_u64_le(bytes, 8)?;
        let payload_seq = read_u64_le(bytes, 16)?;
        let mut commit_nonce = [0u8; 16];
        commit_nonce.copy_from_slice(&bytes[24..40]);
        let mut mac_salt = [0u8; 16];
        mac_salt.copy_from_slice(&bytes[40..56]);
        let header_len = read_u32_le(bytes, 56)? as usize;
        if header_len != KERNEL_HEADER_BYTES {
            return Err(PersistError::CorruptManifest);
        }
        let mut header_bytes = [0u8; KERNEL_HEADER_BYTES];
        header_bytes.copy_from_slice(&bytes[60..60 + KERNEL_HEADER_BYTES]);
        let d_off = 60 + KERNEL_HEADER_BYTES;
        let mut delta_sha3 = [0u8; 32];
        delta_sha3.copy_from_slice(&bytes[d_off..d_off + 32]);
        let mut hwm_sha3 = [0u8; 32];
        hwm_sha3.copy_from_slice(&bytes[d_off + 32..d_off + 64]);
        let mut state_sha3 = [0u8; 32];
        state_sha3.copy_from_slice(&bytes[d_off + 64..d_off + 96]);
        let mac_off = d_off + 96;
        let mut mac = [0u8; 16];
        mac.copy_from_slice(&bytes[mac_off..mac_off + 16]);

        let key = manifest_key.derive_key_for_seq_with_salt(chain_id, seq, &mac_salt)?;
        let ctx = ReplayContext::new(chain_id, 0, seq, 0, DomainTag::ManifestStorageMac);
        key.verify_context_bytes(&ctx, &bytes[..mac_off], &mac)
            .map_err(|_| PersistError::MacVerificationFailed)?;

        Ok(VerifiedManifestRecord {
            seq,
            payload_seq,
            commit_nonce,
            header_bytes,
            delta_sha3,
            hwm_sha3,
            state_sha3,
        })
    }

    /// Return the current Boot Catch-Up Barrier gate status.
    #[inline(always)]
    pub const fn boot_sync_gate(&self) -> BootSyncGate {
        BootSyncGate {
            boot_mode: self.engine.boot_mode(),
        }
    }

    /// Complete or anchor the Boot Catch-Up Barrier using `>= params.threshold` (`>= 2f + 1`)
    /// fresh-nonce active-committee [`BootStatusAck`] tokens (`CRIT-R2-04`, `HIGH-01`,
    /// `HIGH-05`, `KRN-03`, `KRN-04`).
    pub fn complete_boot_sync(
        &mut self,
        acks: &[BootStatusAck],
        params: BftParams,
        mode: BootQuorumMode,
    ) -> Result<u64, PersistError> {
        if self.io_halted {
            return Err(PersistError::IoHaltedRequiresReload);
        }
        self.engine
            .complete_boot_sync_with_acks(acks, params, mode)
            .map_err(|e| match e {
                CommitGateError::BootSyncRequired => PersistError::BootSyncRequired,
                other => PersistError::Kernel(format!("{other:?}")),
            })
    }

    /// Record a verified BFT Prepare QC into the kernel's monotonic `LockState`.
    pub fn record_prepare_qc(
        &mut self,
        prepare_qc: &VerifiedQuorumCert<PhasePrepare>,
    ) -> Result<(), PersistError> {
        if self.io_halted {
            return Err(PersistError::IoHaltedRequiresReload);
        }
        self.engine
            .record_prepare_qc(prepare_qc)
            .map_err(|e| match e {
                CommitGateError::KernelFrozen(s) => PersistError::KernelFrozen(s),
                CommitGateError::BootSyncRequired => PersistError::BootSyncRequired,
                CommitGateError::UnboundPayload => PersistError::UnboundPayload,
                other => PersistError::Kernel(format!("{other:?}")),
            })
    }

    pub fn try_reserve_for_wave(
        &mut self,
        extra_accounts: usize,
        max_wave_txs: usize,
    ) -> Result<(), PersistError> {
        if self.io_halted {
            return Err(PersistError::IoHaltedRequiresReload);
        }
        self.engine
            .try_reserve_for_wave(extra_accounts, max_wave_txs)
            .map_err(|e| match e {
                CommitGateError::LocalCapacityExhausted => PersistError::LocalCapacityExhausted,
                other => PersistError::Kernel(format!("{other:?}")),
            })
    }

    /// Dry-run a wave proposal to obtain its exact deterministic candidate [`KernelStateHeader`]
    /// (and header hash) for BFT committee QC signing without mutating committed state.
    pub fn preview_candidate_header(
        &mut self,
        proposal: &WaveProposal<'_>,
    ) -> Result<KernelStateHeader, PersistError> {
        if self.io_halted {
            return Err(PersistError::IoHaltedRequiresReload);
        }
        self.engine
            .preview_candidate_header(proposal)
            .map_err(|e| match e {
                CommitGateError::KernelFrozen(s) => PersistError::KernelFrozen(s),
                CommitGateError::BootSyncRequired => PersistError::BootSyncRequired,
                CommitGateError::LocalCapacityExhausted => PersistError::LocalCapacityExhausted,
                other => PersistError::Kernel(format!("{other:?}")),
            })
    }

    /// Atomically commit a wave transition in `BootMode::Active`.
    pub fn commit_wave(
        &mut self,
        proposal: &WaveProposal<'_>,
        qc: &VerifiedQuorumCert<PhaseHeaderFinality>,
    ) -> Result<&KernelStateHeader, PersistError> {
        self.commit_wave_impl(proposal, qc, false)
    }

    /// Atomically commit a historical QC-verified catch-up wave while in `BootMode::BootSyncOnly`
    /// (`HIGH-01`), advancing committed height up to `observed_peer_tip` and transitioning
    /// smoothly to `BootMode::Active` once caught up.
    pub fn commit_catchup_wave(
        &mut self,
        proposal: &WaveProposal<'_>,
        qc: &VerifiedQuorumCert<PhaseHeaderFinality>,
    ) -> Result<&KernelStateHeader, PersistError> {
        self.commit_wave_impl(proposal, qc, true)
    }

    fn commit_wave_impl(
        &mut self,
        proposal: &WaveProposal<'_>,
        qc: &VerifiedQuorumCert<PhaseHeaderFinality>,
        is_catchup: bool,
    ) -> Result<&KernelStateHeader, PersistError> {
        if self.io_halted {
            return Err(PersistError::IoHaltedRequiresReload);
        }
        let chain_id = self.engine.header().chain_id();
        let stage_res = if is_catchup {
            self.engine.stage_catchup_wave(proposal, qc)
        } else {
            self.engine.stage_wave(proposal, qc)
        };
        let staged = match stage_res {
            Ok(s) => s,
            Err(CommitGateError::KernelFrozen(state)) => {
                return Err(PersistError::KernelFrozen(state));
            }
            Err(CommitGateError::BootSyncRequired) => return Err(PersistError::BootSyncRequired),
            Err(CommitGateError::UnboundPayload) => return Err(PersistError::UnboundPayload),
            Err(CommitGateError::StaleOrOutOfOrderHeight) => {
                return Err(PersistError::StaleOrOutOfOrderHeight);
            }
            Err(CommitGateError::StaleView) => return Err(PersistError::StaleView),
            Err(CommitGateError::LocalCapacityExhausted) => {
                return Err(PersistError::LocalCapacityExhausted);
            }
            Err(CommitGateError::QuorumSignedInvalidState {
                reason_code,
                freeze_staged,
            }) => {
                let freeze_seq = freeze_staged.manifest_seq();
                let mut f_mac = false;
                let mut f_ren = false;
                match Self::write_and_verify_manifest(
                    &self.storage_dir,
                    chain_id,
                    &self.manifest_key,
                    freeze_seq,
                    self.last_payload_seq,
                    freeze_staged.commit_nonce(),
                    freeze_staged.header_bytes(),
                    self.last_delta_sha3,
                    self.last_hwm_sha3,
                    self.last_state_sha3,
                    &mut f_mac,
                    &mut f_ren,
                ) {
                    Ok(rb_nonce) => {
                        self.engine
                            .finalize_freeze_infallible(freeze_staged, rb_nonce);
                        return Err(PersistError::QuorumSignedInvalidState { reason_code });
                    }
                    Err(io_err) => {
                        if !f_ren {
                            let _ = fs::remove_file(
                                self.storage_dir.join(format!("MANIFEST.tmp.{freeze_seq}")),
                            );
                            let _ = fs::remove_file(
                                self.storage_dir
                                    .join(format!("MANIFEST.anchor.tmp.{freeze_seq}")),
                            );
                        }
                        self.engine
                            .latch_freeze_in_memory_on_io_failure(freeze_staged);
                        if f_mac || f_ren {
                            self.io_halted = true;
                        }
                        return Err(io_err);
                    }
                }
            }
            Err(other) => return Err(PersistError::Kernel(format!("{other:?}"))),
        };

        let seq = staged.manifest_seq();
        let mut mac_started = false;
        let mut manifest_renamed = false;
        let write_res = (|| -> Result<([u8; 16], [u8; 32], [u8; 32], [u8; 32]), PersistError> {
            let (d_sha3, h_sha3, s_sha3) = Self::write_payloads_and_fsync(
                &self.storage_dir,
                seq,
                staged.delta_bytes(),
                staged.hwm_bytes(),
                staged.state_bytes(),
            )?;
            let rb_nonce = Self::write_and_verify_manifest(
                &self.storage_dir,
                chain_id,
                &self.manifest_key,
                seq,
                seq,
                staged.commit_nonce(),
                staged.header_bytes(),
                d_sha3,
                h_sha3,
                s_sha3,
                &mut mac_started,
                &mut manifest_renamed,
            )?;
            Ok((rb_nonce, d_sha3, h_sha3, s_sha3))
        })();

        match write_res {
            Ok((rb_nonce, d_sha3, h_sha3, s_sha3)) => {
                self.engine.finalize_staged_infallible(staged, rb_nonce);
                self.last_payload_seq = seq;
                self.last_delta_sha3 = d_sha3;
                self.last_hwm_sha3 = h_sha3;
                self.last_state_sha3 = s_sha3;
                Ok(self.engine.header())
            }
            Err(err) => {
                if !manifest_renamed {
                    // HIGH-03: Remove any uncommitted payload/temp files for `seq` so retries or
                    // reboots NEVER deadlock on `O_CREAT | O_EXCL` (`AlreadyExists`)!
                    cleanup_uncommitted_seq_files(&self.storage_dir, seq, !mac_started);
                }
                if mac_started || manifest_renamed {
                    // HIGH-03 / KRN-04: Once seq's CW-MAC key was derived or MANIFEST.current
                    // was renamed, poison the handle so caller MUST reload monotonically from disk.
                    self.io_halted = true;
                }
                // KRN-04: Always roll back staged in-memory ledger mutations so `ledger()` and
                // `header()` remain 100% mutually consistent (never torn half-applied state)
                // even if queried before drop/reload after a post-rename anchor/read-back failure.
                self.engine.rollback_staged_infallible(staged);
                Err(err)
            }
        }
    }

    /// Persist permanent `SafetyFreezeState::Frozen` upon an explicit cryptographic BFT
    /// equivocation proof: two verified `PhaseHeaderFinality` QCs from the active committee at
    /// the same height signing two distinct header digests (`CRITICAL-01`).
    pub fn freeze_on_equivocation_qcs(
        &mut self,
        qc_a: &VerifiedQuorumCert<PhaseHeaderFinality>,
        qc_b: &VerifiedQuorumCert<PhaseHeaderFinality>,
    ) -> Result<(), PersistError> {
        if self.io_halted {
            return Err(PersistError::IoHaltedRequiresReload);
        }
        let chain_id = self.engine.header().chain_id();
        let freeze_staged = self
            .engine
            .stage_equivocation_freeze(qc_a, qc_b)
            .map_err(|e| match e {
                CommitGateError::KernelFrozen(s) => PersistError::KernelFrozen(s),
                CommitGateError::UnboundPayload => PersistError::UnboundPayload,
                other => PersistError::Kernel(format!("{other:?}")),
            })?;
        let freeze_seq = freeze_staged.manifest_seq();
        let mut f_mac = false;
        let mut f_ren = false;
        match Self::write_and_verify_manifest(
            &self.storage_dir,
            chain_id,
            &self.manifest_key,
            freeze_seq,
            self.last_payload_seq,
            freeze_staged.commit_nonce(),
            freeze_staged.header_bytes(),
            self.last_delta_sha3,
            self.last_hwm_sha3,
            self.last_state_sha3,
            &mut f_mac,
            &mut f_ren,
        ) {
            Ok(rb_nonce) => {
                self.engine
                    .finalize_freeze_infallible(freeze_staged, rb_nonce);
                Ok(())
            }
            Err(io_err) => {
                if !f_ren {
                    let _ = fs::remove_file(
                        self.storage_dir.join(format!("MANIFEST.tmp.{freeze_seq}")),
                    );
                    let _ = fs::remove_file(
                        self.storage_dir
                            .join(format!("MANIFEST.anchor.tmp.{freeze_seq}")),
                    );
                }
                self.engine
                    .latch_freeze_in_memory_on_io_failure(freeze_staged);
                if f_mac || f_ren {
                    self.io_halted = true;
                }
                Err(io_err)
            }
        }
    }

    pub const fn header(&self) -> &KernelStateHeader {
        self.engine.header()
    }

    pub const fn lock_state(&self) -> &LockState {
        self.engine.lock_state()
    }

    pub const fn is_io_halted(&self) -> bool {
        self.io_halted
    }

    pub fn balance_of(&self, id: AccountId) -> Option<u64> {
        self.engine.ledger().balance_of(id)
    }

    pub fn bonded_balance_of(&self, id: AccountId) -> u64 {
        self.engine.bonded_balance_of(id)
    }

    pub fn lookup_addr(&self, addr: &[u8; 32]) -> Option<AccountId> {
        self.engine.ledger().lookup_addr(addr)
    }

    pub fn active_accounts(&self) -> usize {
        self.engine.ledger().active_accounts()
    }

    pub fn has_pop_nonce(&self, nonce: &[u8; 32]) -> bool {
        self.engine.pop_replay_nonces().contains(nonce)
    }

    pub fn has_spent_shield_nullifier(&self, nullifier: &[u8; 32]) -> bool {
        self.engine.spent_shield_nullifiers().contains(nullifier)
    }

    pub fn active_pool_count(&self) -> usize {
        self.engine.turnstiles().active_pool_count()
    }

    pub fn draining_pool_count(&self) -> usize {
        self.engine.turnstiles().draining_pool_count()
    }

    pub const fn next_pool_id(&self) -> u64 {
        self.engine.turnstiles().next_pool_id()
    }

    pub fn storage_dir(&self) -> &Path {
        &self.storage_dir
    }

    /// Active v6.0 crypto-suite acceptance policy committed inside `aux_state_root` (`F-06`).
    pub const fn sovereign_crypto_policy(&self) -> CryptoSuitePolicy {
        self.engine.sovereign_crypto_policy()
    }

    /// Validate a `(version, raw_suite)` wire pair against this kernel's [`CryptoSuitePolicy`].
    pub const fn validate_crypto_suite(
        &self,
        version: u16,
        raw_suite: u16,
    ) -> Result<CryptoSuiteId, CryptoSuiteError> {
        self.engine.validate_crypto_suite(version, raw_suite)
    }

    /// Borrow the kernel-owned immutable multi-asset policy registry (`F-06`).
    pub fn sovereign_assets(&self) -> &AssetPolicyRegistry {
        self.engine.sovereign_assets()
    }

    /// Borrow the kernel-owned isolated multi-subnet turnstile router (`F-06`).
    pub fn sovereign_turnstiles(&self) -> &MultiSubnetTurnstileRouter {
        self.engine.sovereign_turnstiles()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{NEST_OTS_WAL_FILE, OtsWalStore};
    use vernam_primitives::bft_sm::compute_bft_params;
    use vernam_primitives::proof_tokens::{
        PqSignerKey, QuorumVoteInput, compute_committee_root,
    };

    fn temp_dir(tag: &str) -> PathBuf {
        let p = std::env::temp_dir().join(format!(
            "vernam_persist_test_{}_{}",
            std::process::id(),
            tag
        ));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).unwrap();
        p
    }

    fn make_sorted_committee(seeds: [[u8; 32]; 4]) -> ([PqSignerKey; 4], [[u8; 32]; 4], [u8; 32]) {
        let mut signers = [
            PqSignerKey::from_seed(seeds[0], 4).unwrap(),
            PqSignerKey::from_seed(seeds[1], 4).unwrap(),
            PqSignerKey::from_seed(seeds[2], 4).unwrap(),
            PqSignerKey::from_seed(seeds[3], 4).unwrap(),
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
        (signers, pubkeys, comm_root)
    }

    #[allow(clippy::too_many_arguments)]
    fn sign_qc(
        chain_id: u64,
        epoch: u64,
        height: u64,
        view: u64,
        digest: [u8; 32],
        comm_root: [u8; 32],
        signers: &[PqSignerKey; 4],
        pubkeys: &[[u8; 32]; 4],
        leaf: u64,
    ) -> VerifiedQuorumCert<PhaseHeaderFinality> {
        let params = compute_bft_params(4).unwrap();
        let ctx = ReplayContext::new(chain_id, 0, epoch, 0, DomainTag::BftHeaderFinality);
        let votes = [
            QuorumVoteInput {
                validator_id: 0,
                signature: signers[0]
                    .sign_qc_vote(leaf, &ctx, 0, height, view, &digest, &comm_root)
                    .unwrap(),
            },
            QuorumVoteInput {
                validator_id: 1,
                signature: signers[1]
                    .sign_qc_vote(leaf, &ctx, 1, height, view, &digest, &comm_root)
                    .unwrap(),
            },
            QuorumVoteInput {
                validator_id: 2,
                signature: signers[2]
                    .sign_qc_vote(leaf, &ctx, 2, height, view, &digest, &comm_root)
                    .unwrap(),
            },
        ];
        VerifiedQuorumCert::verify_and_mint(
            ctx, height, view, digest, comm_root, params, pubkeys, &votes,
        )
        .unwrap()
    }

    #[test]
    fn test_durable_freeze_survives_reboot_and_boot_sync_barrier() {
        let dir = temp_dir("freeze_reboot");
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
        let seed = [0x55u8; 32];

        {
            let mut dk = DurableKernel::open_or_genesis(
                &dir,
                1,
                comm_root,
                seed,
                [0u8; 32],
                &[([1u8; 32], 100_000)],
            )
            .unwrap();
            assert!(dk.boot_sync_gate().is_active());

            // HIGH-02: Second concurrent open on the same directory MUST fail with LockContention!
            assert!(matches!(
                DurableKernel::open_or_genesis(&dir, 1, comm_root, seed, [0u8; 32], &[]),
                Err(PersistError::LockContention)
            ));

            // CRITICAL-01: Build canonically-bound header bytes for an invalid proposal (bad PoP)
            // signed by >= threshold Byzantine validators so durable freeze genuinely triggers!
            let mut prop = WaveProposal {
                proposed_header_hash: [0u8; 32],
                claimed_header_bytes: None,
                new_height: 1,
                new_view: 0,
                slash_actions: &[],
                unbond_txs: &[],
                bond_txs: &[],
                mint_epoch: None,
                express_txs: &[],
                create_and_fund_txs: &[],
                fee_recipient: AccountId(0),
                open_pools: &[],
                shield_deposits: &[],
                shield_withdrawals: &[],
                spdz_solvency_anomalies: &[],
                spdz_f1_rotations: &[],
                pop_submission: Some((5, 5, [0x42u8; 32])),
                circuit_ops: None,
                commit_checkpoint_mst: true,
                epoch_barrier: None,
            };
            let mut raw_claimed = dk.header().to_canonical_bytes();
            raw_claimed[10..18].copy_from_slice(&1u64.to_le_bytes()); // height = 1
            raw_claimed[26..34].copy_from_slice(&0u64.to_le_bytes()); // view = 0
            raw_claimed[34..42].copy_from_slice(&1u64.to_le_bytes()); // manifest_seq = 1
            raw_claimed[191..223]
                .copy_from_slice(&vernam_kernel::commit_gate::compute_wave_ops_root(&prop));
            raw_claimed[319..351].copy_from_slice(&dk.header().compute_header_hash());
            let bad_digest =
                vernam_kernel::commit_gate::compute_header_hash_from_bytes(&raw_claimed);
            prop.proposed_header_hash = bad_digest;
            let qc = sign_qc(1, 0, 1, 0, bad_digest, comm_root, &signers, &pubkeys, 0);

            // Without claimed_header_bytes, returns non-freezing UnboundPayload!
            assert!(matches!(
                dk.commit_wave(&prop, &qc),
                Err(PersistError::UnboundPayload)
            ));
            assert_eq!(dk.header().freeze_state(), SafetyFreezeState::Active);

            // With canonically-bound claimed_header_bytes, triggers durable freeze BEFORE Err!
            prop.claimed_header_bytes = Some(raw_claimed);
            assert!(matches!(
                dk.commit_wave(&prop, &qc),
                Err(PersistError::QuorumSignedInvalidState { reason_code: 103 })
            ));
            assert!(matches!(
                dk.header().freeze_state(),
                SafetyFreezeState::Frozen { .. }
            ));
        }

        // Reboot from disk: Frozen state MUST survive!
        let boot_nonce = [0x99u8; 32];
        {
            let mut dk2 = DurableKernel::open_or_genesis(
                &dir,
                1,
                comm_root,
                seed,
                boot_nonce,
                &[([1u8; 32], 100_000)],
            )
            .unwrap();
            assert!(matches!(
                dk2.header().freeze_state(),
                SafetyFreezeState::Frozen { .. }
            ));
            assert!(!dk2.boot_sync_gate().is_active());

            let params = compute_bft_params(4).unwrap();
            let boot_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BootStatusAck);
            let tip_hash = dk2.header().compute_header_hash();
            let sig0 = signers[0]
                .sign_boot_ack(1, &boot_ctx, 0, &boot_nonce, 0, &tip_hash, &comm_root)
                .unwrap();
            let a0 = BootStatusAck::verify_and_mint(
                0, boot_ctx, boot_nonce, 0, tip_hash, comm_root, &pubkeys, &sig0,
            )
            .unwrap();
            let sig1 = signers[1]
                .sign_boot_ack(1, &boot_ctx, 1, &boot_nonce, 0, &tip_hash, &comm_root)
                .unwrap();
            let a1 = BootStatusAck::verify_and_mint(
                1, boot_ctx, boot_nonce, 0, tip_hash, comm_root, &pubkeys, &sig1,
            )
            .unwrap();
            let sig2 = signers[2]
                .sign_boot_ack(1, &boot_ctx, 2, &boot_nonce, 0, &tip_hash, &comm_root)
                .unwrap();
            let a2 = BootStatusAck::verify_and_mint(
                2, boot_ctx, boot_nonce, 0, tip_hash, comm_root, &pubkeys, &sig2,
            )
            .unwrap();
            dk2.complete_boot_sync(&[a0, a1, a2], params, BootQuorumMode::ActiveCommitteeCatchUp)
                .unwrap();
            assert!(dk2.boot_sync_gate().is_active());
            assert!(matches!(
                dk2.header().freeze_state(),
                SafetyFreezeState::Frozen { .. }
            ));
        }

        // Deleting MANIFEST.current while MANIFEST.anchor/state files exist MUST fail closed!
        fs::remove_file(dir.join("MANIFEST.current")).unwrap();
        assert!(matches!(
            DurableKernel::open_or_genesis(&dir, 1, comm_root, seed, boot_nonce, &[]),
            Err(PersistError::MissingWalOrManifest)
        ));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_ots_wal_monotonic_burn_lock_and_post_rename_io_halted_recovery() {
        let dir = temp_dir("ots_wal");
        let seed = [0x33u8; 32];
        {
            let mut wal = OtsWalStore::open(&dir, 1, seed).unwrap();
            assert!(matches!(
                OtsWalStore::open(&dir, 1, seed),
                Err(PersistError::LockContention)
            ));
            let l0 = wal.burn_leaf_and_fsync([0x11u8; 32], 1).unwrap();
            assert_eq!(l0.consume_for_signing(|idx, _, _| idx), 0);
            let l1 = wal.burn_leaf_and_fsync([0x22u8; 32], 1).unwrap();
            assert_eq!(l1.consume_for_signing(|idx, _, _| idx), 1);
            assert!(dir.join(NEST_OTS_WAL_FILE).exists());
            assert!(!dir.join("ots_state.wal").exists());

            // HIGH-03: Block HWM tmp file creation by creating a directory at
            // `nest_ots_hwm.bin.tmp.3` so WAL rename succeeds at next_leaf=3, then HWM fails!
            let blocker = dir.join("nest_ots_hwm.bin.tmp.3");
            fs::create_dir(&blocker).unwrap();
            assert!(wal.burn_leaf_and_fsync([0x33u8; 32], 1).is_err());
            // In-memory next_leaf_index MUST have advanced to 3 AND io_halted MUST be latched!
            assert_eq!(wal.next_leaf_index(), 3);
            assert!(wal.is_io_halted());
            // Retrying on the poisoned handle MUST return IoHaltedRequiresReload (0 CW-MAC reuse!).
            assert!(matches!(
                wal.burn_leaf_and_fsync([0x44u8; 32], 1),
                Err(PersistError::IoHaltedRequiresReload)
            ));
            fs::remove_dir(&blocker).unwrap();
        }
        // Re-open after post-rename HWM failure: WAL=3, HWM=2 -> crash recovery monotonically
        // advances HWM to 3, and next burned leaf MUST be 3 (leaf 2 is NEVER reused)!
        {
            let mut wal2 = OtsWalStore::open(&dir, 1, seed).unwrap();
            assert_eq!(wal2.next_leaf_index(), 3);
            assert!(!wal2.is_io_halted());
            let l3 = wal2.burn_leaf_and_fsync([0x55u8; 32], 2).unwrap();
            assert_eq!(l3.consume_for_signing(|idx, _, tier| (idx, tier)), (3, 2));
        }

        // Deleting nest_ots_wal.bin while nest_ots_hwm.bin exists MUST fail closed!
        fs::remove_file(dir.join(NEST_OTS_WAL_FILE)).unwrap();
        assert!(matches!(
            OtsWalStore::open(&dir, 1, seed),
            Err(PersistError::MissingWalOrManifest)
        ));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_high03_durable_kernel_post_rename_anchor_failure_poisons_handle_and_recovers() {
        let dir = temp_dir("high03_post_rename");
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
        let seed = [0x77u8; 32];

        {
            let mut dk = DurableKernel::open_or_genesis(
                &dir,
                1,
                comm_root,
                seed,
                [0u8; 32],
                &[([1u8; 32], 100_000)],
            )
            .unwrap();
            let mut p1 = WaveProposal {
                proposed_header_hash: [0u8; 32],
                claimed_header_bytes: None,
                new_height: 1,
                new_view: 0,
                slash_actions: &[],
                unbond_txs: &[],
                bond_txs: &[],
                mint_epoch: None,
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
            p1.proposed_header_hash = dk
                .preview_candidate_header(&p1)
                .unwrap()
                .compute_header_hash();
            let qc1 = sign_qc(1, 0, 1, 0, p1.proposed_header_hash, comm_root, &signers, &pubkeys, 0);

            // Force MANIFEST.anchor.tmp.1 creation to fail AFTER MANIFEST.current rename at seq=1!
            let anchor_blocker = dir.join("MANIFEST.anchor.tmp.1");
            fs::create_dir(&anchor_blocker).unwrap();
            assert!(matches!(dk.commit_wave(&p1, &qc1), Err(PersistError::Io(_))));
            assert!(dk.is_io_halted());

            // Subsequent commit attempt on poisoned handle MUST return IoHaltedRequiresReload
            // (NEVER reusing seq=1 CW-MAC key or truncating delta_1.bin)!
            assert!(matches!(
                dk.commit_wave(&p1, &qc1),
                Err(PersistError::IoHaltedRequiresReload)
            ));
            fs::remove_dir(&anchor_blocker).unwrap();
        }

        // Reopening from disk MUST cleanly recover committed seq=1 (height=1) without
        // PayloadDigestMismatch!
        let dk2 = DurableKernel::open_existing(&dir, 1, seed, [0xAAu8; 32]).unwrap();
        assert_eq!(dk2.header().height(), 1);
        assert_eq!(dk2.header().manifest_seq(), 1);
        assert!(!dk2.is_io_halted());

        drop(dk2);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_slice_a04_open_verifies_payloads_before_advancing_manifest_anchor() {
        let dir = temp_dir("slice_a04_anchor_before_payload");
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
        let seed = [0x88u8; 32];

        {
            let mut dk = DurableKernel::open_or_genesis(
                &dir,
                1,
                comm_root,
                seed,
                [0u8; 32],
                &[([1u8; 32], 100_000)],
            )
            .unwrap();
            let mut p1 = WaveProposal {
                proposed_header_hash: [0u8; 32],
                claimed_header_bytes: None,
                new_height: 1,
                new_view: 0,
                slash_actions: &[],
                unbond_txs: &[],
                bond_txs: &[],
                mint_epoch: None,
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
            p1.proposed_header_hash = dk
                .preview_candidate_header(&p1)
                .unwrap()
                .compute_header_hash();
            let qc1 = sign_qc(1, 0, 1, 0, p1.proposed_header_hash, comm_root, &signers, &pubkeys, 0);

            // Simulate crash AFTER MANIFEST.current rename (seq=1) and BEFORE MANIFEST.anchor advance (seq=0).
            let anchor_blocker = dir.join("MANIFEST.anchor.tmp.1");
            fs::create_dir(&anchor_blocker).unwrap();
            assert!(matches!(dk.commit_wave(&p1, &qc1), Err(PersistError::Io(_))));
            fs::remove_dir(&anchor_blocker).unwrap();
        }

        // Snapshot MANIFEST.anchor bytes at seq=0 and temporarily move state_1.bin aside
        // (simulating missing/corrupt payload when MANIFEST.current=1, MANIFEST.anchor=0).
        let anchor_before = fs::read(dir.join("MANIFEST.anchor")).unwrap();
        let saved_state_1 = fs::read(dir.join("state_1.bin")).unwrap();
        fs::remove_file(dir.join("state_1.bin")).unwrap();

        // 1. Missing payload MUST fail open_existing AND MUST NOT advance MANIFEST.anchor!
        assert!(matches!(
            DurableKernel::open_existing(&dir, 1, seed, [0xB1u8; 32]),
            Err(PersistError::Io(_))
        ));
        assert_eq!(
            fs::read(dir.join("MANIFEST.anchor")).unwrap(),
            anchor_before,
            "SLICE-A-04: MANIFEST.anchor must NEVER advance when payload files are missing"
        );

        // 2. Corrupted payload digest MUST fail open_existing AND MUST NOT advance MANIFEST.anchor!
        let mut corrupt_state_1 = saved_state_1.clone();
        corrupt_state_1[0] ^= 0xFF;
        fs::write(dir.join("state_1.bin"), &corrupt_state_1).unwrap();
        assert!(matches!(
            DurableKernel::open_existing(&dir, 1, seed, [0xB2u8; 32]),
            Err(PersistError::PayloadDigestMismatch)
        ));
        assert_eq!(
            fs::read(dir.join("MANIFEST.anchor")).unwrap(),
            anchor_before,
            "SLICE-A-04: MANIFEST.anchor must NEVER advance on PayloadDigestMismatch"
        );

        // 3. Restoring valid state_1.bin succeeds and advances MANIFEST.anchor to seq=1.
        fs::write(dir.join("state_1.bin"), &saved_state_1).unwrap();
        let dk_ok = DurableKernel::open_existing(&dir, 1, seed, [0xB3u8; 32]).unwrap();
        assert_eq!(dk_ok.header().manifest_seq(), 1);
        assert_ne!(fs::read(dir.join("MANIFEST.anchor")).unwrap(), anchor_before);

        drop(dk_ok);
        let _ = fs::remove_dir_all(&dir);
    }
}
