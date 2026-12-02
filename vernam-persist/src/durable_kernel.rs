//! Sealed [`DurableKernel`] owning `vernam_kernel::KernelEngine` privately and enforcing
//! single-manifest atomic durability (`VRNMMNF1` + rotating `OneTimeCwKey` MAC + payload
//! `sync_all` + `MANIFEST.tmp` `sync_all` + POSIX `rename` + dir `sync_all` + read-back
//! verify + infallible Step 4 swap) (`CRIT-R2-01`, `CRIT-R2-04`, `CRIT-03`).

use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};

use vernam_kernel::commit_gate::{
    BootMode, CommitGateError, KERNEL_HEADER_BYTES, KernelEngine, KernelStateHeader,
    SafetyFreezeState, WaveProposal,
};
use vernam_kernel::shard_ledger::{AccountId, SealedShardLedger};
use vernam_kernel::turnstile_registry::TurnstileRegistry;
use vernam_mem::volatile_zero_bytes;
use vernam_primitives::bft_sm::BftParams;
use vernam_primitives::cw_mac::OneTimeCwKey;
use vernam_primitives::domains::{DomainTag, ReplayContext};
use vernam_primitives::field::{NonZeroSecretField, PRIME_P, SecretField, reduce};
use vernam_primitives::keccak256::{Sha3_256, ct_eq_32, sha3_256};
use vernam_primitives::proof_tokens::{
    BootQuorumMode, BootStatusAck, PhaseHeaderFinality, VerifiedQuorumCert,
};
use vernam_primitives::turnstile::ShieldedPoolId;

/// Single-manifest format magic header (`VRNMMNF1`).
pub const MANIFEST_MAGIC: [u8; 8] = *b"VRNMMNF1";

/// Exact byte length of a serialized `MANIFEST.current` file:
/// `magic(8) + seq(8) + payload_seq(8) + commit_nonce(16) + header_len(4)
///  + header(285) + delta_sha3(32) + hwm_sha3(32) + cw_mac(16) = 409` bytes.
pub const MANIFEST_TOTAL_BYTES: usize = 8 + 8 + 8 + 16 + 4 + KERNEL_HEADER_BYTES + 32 + 32 + 16;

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

    /// Derive a fresh single-use `OneTimeCwKey` bound strictly to `(chain_id, seq)`.
    pub fn derive_key_for_seq(&self, chain_id: u64, seq: u64) -> Result<OneTimeCwKey, PersistError> {
        let mut hr = Sha3_256::new();
        hr.update(b"VRNM-MANIFEST-KEY-R-V1");
        hr.update(&self.master_seed);
        hr.update(&chain_id.to_le_bytes());
        hr.update(&seq.to_le_bytes());
        let mut r_hash = hr.finalize();

        let mut hs = Sha3_256::new();
        hs.update(b"VRNM-MANIFEST-KEY-S-V1");
        hs.update(&self.master_seed);
        hs.update(&chain_id.to_le_bytes());
        hs.update(&seq.to_le_bytes());
        let mut s_hash = hs.finalize();

        let mut r_raw = reduce(u128::from_le_bytes(r_hash[..16].try_into().unwrap()));
        if r_raw == 0 {
            r_raw = 1;
        }
        let s_raw = reduce(u128::from_le_bytes(s_hash[..16].try_into().unwrap()));
        volatile_zero_bytes(&mut r_hash);
        volatile_zero_bytes(&mut s_hash);

        let r = NonZeroSecretField::new(r_raw % PRIME_P).map_err(|_| PersistError::CorruptManifest)?;
        let s = SecretField::new(s_raw).map_err(|_| PersistError::CorruptManifest)?;
        Ok(OneTimeCwKey::from_secrets(r, s))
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
}

/// Sealed persistence facade privately owning `vernam_kernel::KernelEngine`.
///
/// Outer code (`vernam-node`) can ONLY mutate canonical ledger/consensus state through
/// `DurableKernel::commit_wave`, which enforces the full atomic manifest protocol and
/// durable safety freeze before any in-memory state swap.
pub struct DurableKernel {
    engine: KernelEngine,
    storage_dir: PathBuf,
    manifest_key: RotatingManifestKey,
    last_payload_seq: u64,
    last_delta_sha3: [u8; 32],
    last_hwm_sha3: [u8; 32],
}

impl DurableKernel {
    /// Open an existing durable kernel from `storage_dir` (re-verifying `MANIFEST.current`
    /// MAC, payload SHA3-256 digests, and all 10 `KernelStateHeader` invariants) or initialize
    /// a fresh Genesis state (`height == 0 && manifest_seq == 0`).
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
        let manifest_key = RotatingManifestKey::new(manifest_seed);
        let manifest_path = dir.join("MANIFEST.current");

        if !manifest_path.exists() {
            let engine = KernelEngine::from_genesis(chain_id, active_committee_root, genesis_accounts)
                .map_err(|e| PersistError::Kernel(format!("{e:?}")))?;
            let delta = engine.ledger().encode_dirty_snapshot_bytes();
            let hwm = engine.ledger().encode_hwm_bytes();
            let header_bytes = engine.header().to_canonical_bytes();
            let commit_nonce = [0u8; 16];

            let (delta_sha3, hwm_sha3) = Self::write_payloads_and_fsync(&dir, 0, &delta, &hwm)?;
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
            )?;

            return Ok(Self {
                engine,
                storage_dir: dir,
                manifest_key,
                last_payload_seq: 0,
                last_delta_sha3: delta_sha3,
                last_hwm_sha3: hwm_sha3,
            });
        }

        let manifest_bytes = fs::read(&manifest_path)?;
        let rec = Self::parse_and_verify_manifest(&manifest_bytes, chain_id, &manifest_key)?;
        let header = KernelStateHeader::from_verified_manifest_bytes(&rec.header_bytes, chain_id, rec.seq)
            .map_err(|_| PersistError::CorruptManifest)?;

        let delta_path = dir.join(format!("delta_{}.bin", rec.payload_seq));
        let hwm_path = dir.join(format!("hwm_{}.bin", rec.payload_seq));
        let delta_bytes = fs::read(&delta_path)?;
        let hwm_bytes = fs::read(&hwm_path)?;
        if !ct_eq_32(&sha3_256(&delta_bytes), &rec.delta_sha3)
            || !ct_eq_32(&sha3_256(&hwm_bytes), &rec.hwm_sha3)
        {
            return Err(PersistError::PayloadDigestMismatch);
        }

        let ledger = SealedShardLedger::from_verified_snapshot_bytes(&delta_bytes)
            .map_err(|_| PersistError::CorruptManifest)?;
        let engine = KernelEngine::from_verified_boot_state(
            header,
            ledger,
            TurnstileRegistry::new(),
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
        })
    }

    fn write_payloads_and_fsync(
        dir: &Path,
        seq: u64,
        delta: &[u8],
        hwm: &[u8],
    ) -> Result<([u8; 32], [u8; 32]), PersistError> {
        let delta_path = dir.join(format!("delta_{seq}.bin"));
        let hwm_path = dir.join(format!("hwm_{seq}.bin"));
        {
            let mut df = OpenOptions::new()
                .write(true)
                .create(true)
                .truncate(true)
                .open(&delta_path)?;
            df.write_all(delta)?;
            df.sync_all()?;
        }
        {
            let mut hf = OpenOptions::new()
                .write(true)
                .create(true)
                .truncate(true)
                .open(&hwm_path)?;
            hf.write_all(hwm)?;
            hf.sync_all()?;
        }
        Ok((sha3_256(delta), sha3_256(hwm)))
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
            let mut mf = OpenOptions::new()
                .write(true)
                .create(true)
                .truncate(true)
                .open(&tmp_path)?;
            mf.write_all(&buf)?;
            mf.sync_all()?;
        }
        fs::rename(&tmp_path, &final_path)?;
        File::open(dir)?.sync_all()?;

        // Mandatory read-back verification before infallible in-memory swap!
        let read_back = fs::read(&final_path)?;
        let rec = Self::parse_and_verify_manifest(&read_back, chain_id, manifest_key)?;
        if rec.seq != seq
            || rec.payload_seq != payload_seq
            || rec.commit_nonce != commit_nonce
            || !ct_eq_32(&rec.delta_sha3, &delta_sha3)
            || !ct_eq_32(&rec.hwm_sha3, &hwm_sha3)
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
        let seq = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
        let payload_seq = u64::from_le_bytes(bytes[16..24].try_into().unwrap());
        let mut commit_nonce = [0u8; 16];
        commit_nonce.copy_from_slice(&bytes[24..40]);
        let header_len = u32::from_le_bytes(bytes[40..44].try_into().unwrap()) as usize;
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
        let mac_off = d_off + 64;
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

    /// Atomically stage, `fsync` payloads + `MANIFEST.tmp` + `rename` + dir `fsync`, read-back
    /// verify, and finalize a wave transition.
    ///
    /// On `QuorumSignedInvalidState`, atomically persists `SafetyFreezeState::Frozen` to
    /// `MANIFEST.current` BEFORE returning `Err(PersistError::QuorumSignedInvalidState)` (`CRIT-03`).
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
                // CRIT-03: Persist SafetyFreezeState::Frozen atomically BEFORE returning Err!
                let rb_nonce = Self::write_and_verify_manifest(
                    &self.storage_dir,
                    chain_id,
                    &self.manifest_key,
                    freeze_staged.manifest_seq(),
                    self.last_payload_seq,
                    freeze_staged.commit_nonce(),
                    freeze_staged.header_bytes(),
                    self.last_delta_sha3,
                    self.last_hwm_sha3,
                )?;
                self.engine.finalize_freeze_infallible(freeze_staged, rb_nonce);
                return Err(PersistError::QuorumSignedInvalidState { reason_code });
            }
            Err(other) => return Err(PersistError::Kernel(format!("{other:?}"))),
        };

        let seq = staged.manifest_seq();
        let write_res = (|| -> Result<([u8; 16], [u8; 32], [u8; 32]), PersistError> {
            let (d_sha3, h_sha3) = Self::write_payloads_and_fsync(
                &self.storage_dir,
                seq,
                staged.delta_bytes(),
                staged.hwm_bytes(),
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
            )?;
            Ok((rb_nonce, d_sha3, h_sha3))
        })();

        match write_res {
            Ok((rb_nonce, d_sha3, h_sha3)) => {
                self.engine.finalize_staged_infallible(staged, rb_nonce);
                self.last_payload_seq = seq;
                self.last_delta_sha3 = d_sha3;
                self.last_hwm_sha3 = h_sha3;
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

    pub fn balance_of(&self, id: AccountId) -> Option<u64> {
        self.engine.ledger().balance_of(id)
    }

    pub fn lookup_addr(&self, addr: &[u8; 32]) -> Option<AccountId> {
        self.engine.ledger().lookup_addr(addr)
    }

    pub fn active_accounts(&self) -> usize {
        self.engine.ledger().active_accounts()
    }

    pub fn storage_dir(&self) -> &Path {
        &self.storage_dir
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::OtsWalStore;
    use vernam_primitives::bft_sm::compute_bft_params;
    use vernam_primitives::proof_tokens::{
        QuorumVoteInput, compute_boot_ack_tag, compute_qc_vote_tag,
    };

    fn temp_dir(tag: &str) -> PathBuf {
        let p = std::env::temp_dir().join(format!("vernam_persist_test_{}_{}", std::process::id(), tag));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).unwrap();
        p
    }

    fn sign_qc(
        chain_id: u64,
        height: u64,
        view: u64,
        digest: [u8; 32],
        comm_root: [u8; 32],
        keys: &[[u8; 32]; 4],
    ) -> VerifiedQuorumCert<PhaseHeaderFinality> {
        let params = compute_bft_params(4).unwrap();
        let ctx = ReplayContext::new(chain_id, 0, 0, 0, DomainTag::BftHeaderFinality);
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
        let comm_root = [0xAAu8; 32];
        let seed = [0x55u8; 32];
        let keys = [[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]];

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

            // Quorum-signed bad header hash triggers durable freeze on disk BEFORE Err!
            let bad_digest = [0x42u8; 32];
            let qc = sign_qc(1, 1, 0, bad_digest, comm_root, &keys);
            let prop = WaveProposal {
                proposed_header_hash: bad_digest,
                new_height: 1,
                new_view: 0,
                slash_bond_amount: 0,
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
            &keys[0],
            &compute_boot_ack_tag(&keys[0], &boot_ctx, 0, &boot_nonce, 0, &[0u8; 32], &comm_root),
        )
        .unwrap();
        let a1 = BootStatusAck::verify_and_mint(
            1,
            boot_ctx,
            boot_nonce,
            0,
            [0u8; 32],
            comm_root,
            &keys[1],
            &compute_boot_ack_tag(&keys[1], &boot_ctx, 1, &boot_nonce, 0, &[0u8; 32], &comm_root),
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

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_ots_wal_monotonic_burn_survives_restart() {
        let dir = temp_dir("ots_wal");
        let seed = [0x33u8; 32];
        {
            let mut wal = OtsWalStore::open(&dir, 1, seed).unwrap();
            let l0 = wal.burn_leaf_and_fsync([0x11u8; 32], 1).unwrap();
            assert_eq!(l0.consume_for_signing(|idx, _, _| idx), 0);
            let l1 = wal.burn_leaf_and_fsync([0x22u8; 32], 1).unwrap();
            assert_eq!(l1.consume_for_signing(|idx, _, _| idx), 1);
        }
        // Re-open after restart: next burned leaf MUST be 2 (0 and 1 permanently burned!).
        let mut wal2 = OtsWalStore::open(&dir, 1, seed).unwrap();
        assert_eq!(wal2.next_leaf_index(), 2);
        let l2 = wal2.burn_leaf_and_fsync([0x33u8; 32], 2).unwrap();
        assert_eq!(l2.consume_for_signing(|idx, _, tier| (idx, tier)), (2, 2));
        let _ = fs::remove_dir_all(&dir);
    }
}
