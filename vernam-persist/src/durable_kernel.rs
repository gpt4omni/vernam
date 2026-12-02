//! Sealed [`DurableKernel`] owning `vernam_kernel::KernelEngine` privately and enforcing
//! single-manifest atomic durability (`VRNMMNF2` + rotating `OneTimeCwKey` MAC + payload
//! `delta`/`hwm`/`state` `sync_all` + `MANIFEST.tmp` `sync_all` + POSIX `rename` + dir
//! `sync_all` + `MANIFEST.anchor` + read-back verify + infallible Step 4 swap) (`CRIT-R2-01`,
//! `CRIT-R2-04`, `CRIT-02`, `CRIT-03`, `HIGH-01`, `LOW-05`).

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
use vernam_primitives::cw_mac::OneTimeCwKey;
use vernam_primitives::domains::{DomainTag, ReplayContext};
use vernam_primitives::field::{NonZeroSecretField, PRIME_P, SecretField, reduce};
use vernam_primitives::keccak256::{Sha3_256, ct_eq_32, sha3_256};
use vernam_primitives::proof_tokens::{
    BootQuorumMode, BootStatusAck, PhaseHeaderFinality, PhasePrepare, VerifiedQuorumCert,
};
use vernam_primitives::turnstile::ShieldedPoolId;

use crate::fs_guard::{DirLockGuard, open_0600_write_truncate};

/// Single-manifest format magic header (`VRNMMNF2`, authenticating `delta`, `hwm`, and `state`).
pub const MANIFEST_MAGIC: [u8; 8] = *b"VRNMMNF2";

const MANIFEST_ANCHOR_MAGIC: [u8; 8] = *b"VRNMANC1";
const MANIFEST_ANCHOR_BYTES: usize = 8 + 8 + 8 + 32 + 16; // magic(8) + seq(8) + chain_id(8) + manifest_sha3(32) + mac(16) = 72
const KERNEL_LOCK_FILE: &str = ".nest_kernel.lock";

/// Exact byte length of a serialized `MANIFEST.current` file:
/// `magic(8) + seq(8) + payload_seq(8) + commit_nonce(16) + header_len(4)
///  + header(287) + delta_sha3(32) + hwm_sha3(32) + state_sha3(32) + cw_mac(16) = 443` bytes.
pub const MANIFEST_TOTAL_BYTES: usize =
    8 + 8 + 8 + 16 + 4 + KERNEL_HEADER_BYTES + 32 + 32 + 32 + 16;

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
    /// Quorum-signed invalid proposal caused durable `SafetyFreezeState::Frozen` to be
    /// persisted to `MANIFEST.current` BEFORE returning this error (`CRIT-03`).
    QuorumSignedInvalidState { reason_code: u16 },
    /// Another process or in-process handle already holds the exclusive directory lock (`HIGH-01`).
    LockContention,
    /// Required WAL, HWM anchor, or `MANIFEST.current` was missing while companion state
    /// markers existed in the directory (fail-closed against reset-to-genesis / leaf-0 reuse) (`HIGH-01`).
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
        label_r: &[u8],
        label_s: &[u8],
    ) -> Result<OneTimeCwKey, PersistError> {
        let mut hr = Sha3_256::new();
        hr.update(label_r);
        hr.update(&self.master_seed);
        hr.update(&chain_id.to_le_bytes());
        hr.update(&seq.to_le_bytes());
        let mut r_hash = hr.finalize();

        let mut hs = Sha3_256::new();
        hs.update(label_s);
        hs.update(&self.master_seed);
        hs.update(&chain_id.to_le_bytes());
        hs.update(&seq.to_le_bytes());
        let mut s_hash = hs.finalize();

        let mut r_raw = reduce(read_u128_le_16(&r_hash));
        if r_raw == 0 {
            r_raw = 1;
        }
        let s_raw = reduce(read_u128_le_16(&s_hash));
        volatile_zero_bytes(&mut r_hash);
        volatile_zero_bytes(&mut s_hash);

        let r = NonZeroSecretField::new(r_raw % PRIME_P).map_err(|_| PersistError::CorruptManifest)?;
        let s = SecretField::new(s_raw).map_err(|_| PersistError::CorruptManifest)?;
        Ok(OneTimeCwKey::from_secrets(r, s))
    }

    /// Derive a fresh single-use `OneTimeCwKey` bound strictly to `(chain_id, seq)`.
    pub fn derive_key_for_seq(&self, chain_id: u64, seq: u64) -> Result<OneTimeCwKey, PersistError> {
        self.derive_tagged_key(
            chain_id,
            seq,
            b"VRNM-MANIFEST-KEY-R-V1",
            b"VRNM-MANIFEST-KEY-S-V1",
        )
    }

    fn derive_anchor_key_for_seq(
        &self,
        chain_id: u64,
        seq: u64,
    ) -> Result<OneTimeCwKey, PersistError> {
        self.derive_tagged_key(
            chain_id,
            seq,
            b"VRNM-ANCHOR-KEY-R-V1",
            b"VRNM-ANCHOR-KEY-S-V1",
        )
    }
}

impl Drop for RotatingManifestKey {
    fn drop(&mut self) {
        volatile_zero_bytes(&mut self.master_seed);
    }
}

/// Peer-quorum Boot Catch-Up Barrier gate (`CRIT-R2-04`).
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
            BootMode::BootSyncOnly { boot_nonce } => Some(boot_nonce),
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

/// Sealed persistence facade privately owning `vernam_kernel::KernelEngine`.
///
/// Outer code (`vernam-node`) can ONLY mutate canonical ledger/consensus state through
/// `DurableKernel::commit_wave`, which enforces the full atomic manifest protocol,
/// exclusive directory locking (`HIGH-01`), full `TurnstileRegistry` + `pop_replay_nonces`
/// durability (`CRIT-02`), and durable safety freeze before any in-memory state swap.
pub struct DurableKernel {
    engine: KernelEngine,
    storage_dir: PathBuf,
    manifest_key: RotatingManifestKey,
    last_payload_seq: u64,
    last_delta_sha3: [u8; 32],
    last_hwm_sha3: [u8; 32],
    last_state_sha3: [u8; 32],
    _lock_guard: DirLockGuard,
}

impl DurableKernel {
    /// Open an existing durable kernel from `storage_dir` (re-verifying `MANIFEST.current`
    /// MAC, `MANIFEST.anchor` monotonicity, `delta`/`hwm`/`state` SHA3-256 digests, full
    /// `TurnstileRegistry` + `pop_replay_nonces` restoration, and all 10 `KernelStateHeader`
    /// invariants) or initialize a fresh Genesis state (`height == 0 && manifest_seq == 0`).
    ///
    /// Fails closed with [`PersistError::LockContention`] if another handle holds the directory
    /// lock, and fails closed with [`PersistError::MissingWalOrManifest`] if `MANIFEST.current`
    /// is missing while any prior state/anchor files exist in `storage_dir` (`HIGH-01`).
    pub fn open_or_genesis(
        storage_dir: impl AsRef<Path>,
        chain_id: u64,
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
            let engine = KernelEngine::from_genesis(chain_id, active_committee_root, genesis_accounts)
                .map_err(|e| PersistError::Kernel(format!("{e:?}")))?;
            let delta = engine.ledger().encode_dirty_snapshot_bytes();
            let hwm = engine.ledger().encode_hwm_bytes();
            let state = engine.encode_aux_state_bytes();
            let header_bytes = engine.header().to_canonical_bytes();
            let commit_nonce = [0u8; 16];

            let (delta_sha3, hwm_sha3, state_sha3) =
                Self::write_payloads_and_fsync(&dir, 0, &delta, &hwm, &state)?;
            Self::write_and_verify_manifest(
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
            )?;

            return Ok(Self {
                engine,
                storage_dir: dir,
                manifest_key,
                last_payload_seq: 0,
                last_delta_sha3: delta_sha3,
                last_hwm_sha3: hwm_sha3,
                last_state_sha3: state_sha3,
                _lock_guard: lock_guard,
            });
        }

        Self::open_verified_existing(dir, chain_id, manifest_key, boot_nonce, lock_guard)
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
        if rec.seq > anchor_seq {
            if rec.seq != anchor_seq.saturating_add(1) {
                return Err(PersistError::CorruptManifest);
            }
            Self::write_and_verify_anchor(
                &dir,
                chain_id,
                &manifest_key,
                rec.seq,
                sha3_256(&manifest_bytes),
            )?;
        }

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
        let (turnstiles, pop_replay_nonces, slashed_accounts) =
            decode_aux_state_bytes(&state_bytes).map_err(|_| PersistError::CorruptManifest)?;
        let engine = KernelEngine::from_verified_boot_state(
            header,
            ledger,
            turnstiles,
            pop_replay_nonces,
            slashed_accounts,
            boot_nonce,
        )
        .map_err(|e| PersistError::Kernel(format!("{e:?}")))?;

        Ok(Self {
            engine,
            storage_dir: dir,
            manifest_key,
            last_payload_seq: rec.payload_seq,
            last_delta_sha3: rec.delta_sha3,
            last_hwm_sha3: rec.hwm_sha3,
            last_state_sha3: rec.state_sha3,
            _lock_guard: lock_guard,
        })
    }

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
        {
            let mut df = open_0600_write_truncate(&delta_path)?;
            df.write_all(delta)?;
            df.sync_all()?;
        }
        {
            let mut hf = open_0600_write_truncate(&hwm_path)?;
            hf.write_all(hwm)?;
            hf.sync_all()?;
        }
        {
            let mut sf = open_0600_write_truncate(&state_path)?;
            sf.write_all(state)?;
            sf.sync_all()?;
        }
        Ok((sha3_256(delta), sha3_256(hwm), sha3_256(state)))
    }

    fn write_and_verify_anchor(
        dir: &Path,
        chain_id: u64,
        manifest_key: &RotatingManifestKey,
        seq: u64,
        manifest_sha3: [u8; 32],
    ) -> Result<(), PersistError> {
        let mut buf = [0u8; MANIFEST_ANCHOR_BYTES];
        buf[..8].copy_from_slice(&MANIFEST_ANCHOR_MAGIC);
        buf[8..16].copy_from_slice(&seq.to_le_bytes());
        buf[16..24].copy_from_slice(&chain_id.to_le_bytes());
        buf[24..56].copy_from_slice(&manifest_sha3);

        let key = manifest_key.derive_anchor_key_for_seq(chain_id, seq)?;
        let ctx = ReplayContext::new(chain_id, 1, seq, 0, DomainTag::ManifestStorageMac);
        let mac = key
            .mac_context_bytes(&ctx, &buf[..56])
            .map_err(|_| PersistError::CorruptManifest)?;
        buf[56..72].copy_from_slice(&mac);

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
        let mut mac = [0u8; 16];
        mac.copy_from_slice(&bytes[56..72]);

        let key = manifest_key.derive_anchor_key_for_seq(chain_id, seq)?;
        let ctx = ReplayContext::new(chain_id, 1, seq, 0, DomainTag::ManifestStorageMac);
        key.verify_context_bytes(&ctx, &bytes[..56], &mac)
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
    ) -> Result<[u8; 16], PersistError> {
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
        put(&(KERNEL_HEADER_BYTES as u32).to_le_bytes());
        put(header_bytes);
        put(&delta_sha3);
        put(&hwm_sha3);
        put(&state_sha3);
        let mac_offset = o;
        debug_assert_eq!(mac_offset + 16, MANIFEST_TOTAL_BYTES);

        let key = manifest_key.derive_key_for_seq(chain_id, seq)?;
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
        let header_len = read_u32_le(bytes, 40)? as usize;
        if header_len != KERNEL_HEADER_BYTES {
            return Err(PersistError::CorruptManifest);
        }
        let mut header_bytes = [0u8; KERNEL_HEADER_BYTES];
        header_bytes.copy_from_slice(&bytes[44..44 + KERNEL_HEADER_BYTES]);
        let d_off = 44 + KERNEL_HEADER_BYTES;
        let mut delta_sha3 = [0u8; 32];
        delta_sha3.copy_from_slice(&bytes[d_off..d_off + 32]);
        let mut hwm_sha3 = [0u8; 32];
        hwm_sha3.copy_from_slice(&bytes[d_off + 32..d_off + 64]);
        let mut state_sha3 = [0u8; 32];
        state_sha3.copy_from_slice(&bytes[d_off + 64..d_off + 96]);
        let mac_off = d_off + 96;
        let mut mac = [0u8; 16];
        mac.copy_from_slice(&bytes[mac_off..mac_off + 16]);

        let key = manifest_key.derive_key_for_seq(chain_id, seq)?;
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

    /// Complete the Boot Catch-Up Barrier using `>= f + 1` active-committee or `>= 2f + 1`
    /// total-restart fresh-nonce [`BootStatusAck`] tokens (`CRIT-R2-04`).
    pub fn complete_boot_sync(
        &mut self,
        acks: &[BootStatusAck],
        params: BftParams,
        mode: BootQuorumMode,
    ) -> Result<u64, PersistError> {
        self.engine
            .complete_boot_sync_with_acks(acks, params, mode)
            .map_err(|e| match e {
                CommitGateError::BootSyncRequired => PersistError::BootSyncRequired,
                other => PersistError::Kernel(format!("{other:?}")),
            })
    }

    /// Record a verified BFT Prepare QC into the kernel's monotonic `LockState` (`CRIT-03`).
    pub fn record_prepare_qc(
        &mut self,
        prepare_qc: &VerifiedQuorumCert<PhasePrepare>,
    ) -> Result<(), PersistError> {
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
        self.engine
            .try_reserve_for_wave(extra_accounts, max_wave_txs)
            .map_err(|e| PersistError::Kernel(format!("{e:?}")))
    }

    pub fn open_shielded_pool(&mut self, supply_cap: u64) -> Result<ShieldedPoolId, PersistError> {
        self.engine
            .open_shielded_pool(supply_cap)
            .map_err(|e| PersistError::Kernel(format!("{e:?}")))
    }

    /// Dry-run a wave proposal to obtain its exact deterministic candidate [`KernelStateHeader`]
    /// (and header hash) for BFT committee QC signing without mutating committed state.
    pub fn preview_candidate_header(
        &mut self,
        proposal: &WaveProposal<'_>,
    ) -> Result<KernelStateHeader, PersistError> {
        self.engine
            .preview_candidate_header(proposal)
            .map_err(|e| PersistError::Kernel(format!("{e:?}")))
    }

    /// Atomically stage, `fsync` payloads (`delta`, `hwm`, `state`) + `MANIFEST.tmp` + `rename`
    /// + dir `fsync` + `MANIFEST.anchor`, read-back verify, and finalize a wave transition.
    ///
    /// On `QuorumSignedInvalidState`, atomically persists `SafetyFreezeState::Frozen` to
    /// `MANIFEST.current` BEFORE returning `Err(PersistError::QuorumSignedInvalidState)` (`CRIT-03`).
    /// If persisting the freeze manifest fails due to disk I/O, latches the freeze in memory
    /// and clears `staged_nonce` (`LOW-05`).
    pub fn commit_wave(
        &mut self,
        proposal: &WaveProposal<'_>,
        qc: &VerifiedQuorumCert<PhaseHeaderFinality>,
    ) -> Result<&KernelStateHeader, PersistError> {
        let chain_id = self.engine.header().chain_id();
        let staged = match self.engine.stage_wave(proposal, qc) {
            Ok(s) => s,
            Err(CommitGateError::KernelFrozen(state)) => {
                return Err(PersistError::KernelFrozen(state));
            }
            Err(CommitGateError::BootSyncRequired) => return Err(PersistError::BootSyncRequired),
            Err(CommitGateError::UnboundPayload) => return Err(PersistError::UnboundPayload),
            Err(CommitGateError::QuorumSignedInvalidState {
                reason_code,
                freeze_staged,
            }) => {
                // CRIT-03 + LOW-05: Persist SafetyFreezeState::Frozen atomically BEFORE returning Err;
                // on disk I/O error latch frozen state in memory so staged_nonce never sticks!
                match Self::write_and_verify_manifest(
                    &self.storage_dir,
                    chain_id,
                    &self.manifest_key,
                    freeze_staged.manifest_seq(),
                    self.last_payload_seq,
                    freeze_staged.commit_nonce(),
                    freeze_staged.header_bytes(),
                    self.last_delta_sha3,
                    self.last_hwm_sha3,
                    self.last_state_sha3,
                ) {
                    Ok(rb_nonce) => {
                        self.engine.finalize_freeze_infallible(freeze_staged, rb_nonce);
                        return Err(PersistError::QuorumSignedInvalidState { reason_code });
                    }
                    Err(io_err) => {
                        self.engine.latch_freeze_in_memory_on_io_failure(freeze_staged);
                        return Err(io_err);
                    }
                }
            }
            Err(other) => return Err(PersistError::Kernel(format!("{other:?}"))),
        };

        let seq = staged.manifest_seq();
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
                self.engine.rollback_staged_infallible(staged);
                Err(err)
            }
        }
    }

    pub const fn header(&self) -> &KernelStateHeader {
        self.engine.header()
    }

    pub const fn lock_state(&self) -> &LockState {
        self.engine.lock_state()
    }

    pub fn balance_of(&self, id: AccountId) -> Option<u64> {
        self.engine.ledger().balance_of(id)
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

    pub fn active_pool_count(&self) -> usize {
        self.engine.turnstiles().active_pool_count()
    }

    pub fn draining_pool_count(&self) -> usize {
        self.engine.turnstiles().draining_pool_count()
    }

    pub fn storage_dir(&self) -> &Path {
        &self.storage_dir
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{NEST_OTS_WAL_FILE, OtsWalStore};
    use vernam_primitives::bft_sm::compute_bft_params;
    use vernam_primitives::proof_tokens::{
        QuorumVoteInput, compute_boot_ack_tag, compute_committee_root, compute_qc_vote_tag,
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

    fn sign_qc(
        chain_id: u64,
        epoch: u64,
        height: u64,
        view: u64,
        digest: [u8; 32],
        comm_root: [u8; 32],
        keys: &[[u8; 32]; 4],
    ) -> VerifiedQuorumCert<PhaseHeaderFinality> {
        let params = compute_bft_params(4).unwrap();
        let ctx = ReplayContext::new(chain_id, 0, epoch, 0, DomainTag::BftHeaderFinality);
        let votes = [
            QuorumVoteInput {
                validator_id: 0,
                tag: compute_qc_vote_tag(&keys[0], &ctx, height, view, &digest, &comm_root),
            },
            QuorumVoteInput {
                validator_id: 1,
                tag: compute_qc_vote_tag(&keys[1], &ctx, height, view, &digest, &comm_root),
            },
            QuorumVoteInput {
                validator_id: 2,
                tag: compute_qc_vote_tag(&keys[2], &ctx, height, view, &digest, &comm_root),
            },
        ];
        VerifiedQuorumCert::verify_and_mint(ctx, height, view, digest, comm_root, params, keys, &votes)
            .unwrap()
    }

    #[test]
    fn test_durable_freeze_survives_reboot_and_boot_sync_barrier() {
        let dir = temp_dir("freeze_reboot");
        let keys = [[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]];
        let comm_root = compute_committee_root(&keys);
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
            // Genesis exempt from BootSyncOnly.
            assert!(dk.boot_sync_gate().is_active());

            // HIGH-01: Second concurrent open on the same directory MUST fail with LockContention!
            assert!(matches!(
                DurableKernel::open_or_genesis(&dir, 1, comm_root, seed, [0u8; 32], &[]),
                Err(PersistError::LockContention)
            ));

            // Quorum-signed bad header hash triggers durable freeze on disk BEFORE Err!
            let bad_digest = [0x42u8; 32];
            let qc = sign_qc(1, 0, 1, 0, bad_digest, comm_root, &keys);
            let prop = WaveProposal {
                proposed_header_hash: bad_digest,
                new_height: 1,
                new_view: 0,
                slash_bond_amount: 0,
                slashed_validators: &[],
                unbond_amount: 0,
                unbond_recipient: None,
                bond_amount: 0,
                bond_sender: None,
                mint_epoch: None,
                express_txs: &[],
                create_and_fund_txs: &[],
                fee_recipient: AccountId(0),
                shield_deposits: &[],
                shield_withdrawals: &[],
                spdz_solvency_anomalies: &[],
                spdz_f1_rotations: &[],
                pop_submission: None,
                circuit_ops: None,
                commit_checkpoint_mst: true,
                epoch_barrier: None,
            };
            assert!(matches!(
                dk.commit_wave(&prop, &qc),
                Err(PersistError::QuorumSignedInvalidState { .. })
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

            // Complete boot sync with >= f+1 (2) fresh-nonce active-committee BootStatusAcks.
            let params = compute_bft_params(4).unwrap();
            let boot_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BootStatusAck);
            let a0 = BootStatusAck::verify_and_mint(
                0,
                boot_ctx,
                boot_nonce,
                0,
                [0u8; 32],
                comm_root,
                &keys,
                &compute_boot_ack_tag(
                    &keys[0],
                    &boot_ctx,
                    0,
                    &boot_nonce,
                    0,
                    &[0u8; 32],
                    &comm_root,
                ),
            )
            .unwrap();
            let a1 = BootStatusAck::verify_and_mint(
                1,
                boot_ctx,
                boot_nonce,
                0,
                [0u8; 32],
                comm_root,
                &keys,
                &compute_boot_ack_tag(
                    &keys[1],
                    &boot_ctx,
                    1,
                    &boot_nonce,
                    0,
                    &[0u8; 32],
                    &comm_root,
                ),
            )
            .unwrap();
            dk2.complete_boot_sync(&[a0, a1], params, BootQuorumMode::ActiveCommitteeCatchUp)
                .unwrap();
            assert!(dk2.boot_sync_gate().is_active());
            // Still frozen even after boot sync!
            assert!(matches!(
                dk2.header().freeze_state(),
                SafetyFreezeState::Frozen { .. }
            ));
        }

        // HIGH-01: Deleting MANIFEST.current while MANIFEST.anchor/state files exist MUST fail closed!
        fs::remove_file(dir.join("MANIFEST.current")).unwrap();
        assert!(matches!(
            DurableKernel::open_or_genesis(&dir, 1, comm_root, seed, boot_nonce, &[]),
            Err(PersistError::MissingWalOrManifest)
        ));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_ots_wal_monotonic_burn_lock_and_missing_wal_fail_closed() {
        let dir = temp_dir("ots_wal");
        let seed = [0x33u8; 32];
        {
            let mut wal = OtsWalStore::open(&dir, 1, seed).unwrap();
            // HIGH-01: Concurrent handle on same directory MUST fail with LockContention!
            assert!(matches!(
                OtsWalStore::open(&dir, 1, seed),
                Err(PersistError::LockContention)
            ));
            let l0 = wal.burn_leaf_and_fsync([0x11u8; 32], 1).unwrap();
            assert_eq!(l0.consume_for_signing(|idx, _, _| idx), 0);
            let l1 = wal.burn_leaf_and_fsync([0x22u8; 32], 1).unwrap();
            assert_eq!(l1.consume_for_signing(|idx, _, _| idx), 1);
            // Verify distinct filename (never collides with ots_state.wal).
            assert!(dir.join(NEST_OTS_WAL_FILE).exists());
            assert!(!dir.join("ots_state.wal").exists());
        }
        // Re-open after restart: next burned leaf MUST be 2 (0 and 1 permanently burned!).
        {
            let mut wal2 = OtsWalStore::open(&dir, 1, seed).unwrap();
            assert_eq!(wal2.next_leaf_index(), 2);
            let l2 = wal2.burn_leaf_and_fsync([0x33u8; 32], 2).unwrap();
            assert_eq!(l2.consume_for_signing(|idx, _, tier| (idx, tier)), (2, 2));
        }
        // HIGH-01: Deleting nest_ots_wal.bin while nest_ots_hwm.bin exists MUST fail closed
        // instead of resetting next_leaf_index to 0!
        fs::remove_file(dir.join(NEST_OTS_WAL_FILE)).unwrap();
        assert!(matches!(
            OtsWalStore::open(&dir, 1, seed),
            Err(PersistError::MissingWalOrManifest)
        ));

        let _ = fs::remove_dir_all(&dir);
    }
}
