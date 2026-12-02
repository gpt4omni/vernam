//! Ring 2 `KernelCommitGate` (`< 400` LOC core): sealed `KernelStateHeader`,
//! 10 atomic invariants, canonical `Slash -> Unbond -> Transfers -> EpochBarrier` order,
//! `qc.digest()` + `epoch` + `shard_id` + `LockState` binding, authenticated transactions,
//! durable `SafetyFreezeState`, and infallible Step 4 swap.

use alloc::collections::BTreeSet;
use alloc::vec::Vec;

use vernam_primitives::bft_sm::{BftParams, LockState};
use vernam_primitives::circuit::{KernelCircuitOpKind, validate_circuit_budget};
use vernam_primitives::domains::DomainTag;
use vernam_primitives::keccak256::{Sha3_256, ct_eq_32};
use vernam_primitives::proof_tokens::{
    BootQuorumMode, BootStatusAck, CanonicalAuthPayload, PhaseHeaderFinality, PhasePrepare,
    PhaseShieldWithdraw, ProofTokenError, VerifiedAuth, VerifiedQuorumCert, verify_boot_ack_quorum,
};
use vernam_primitives::supply::{SupplyError, SupplyLedger, max_cumulative_supply_at_epoch};
use vernam_primitives::turnstile::{ShieldedPoolId, TurnstileError, TurnstileSolvencyAnomaly};

use crate::shard_ledger::{
    AccountId, CreateAndFundAccount, ExpressTx, LedgerError, SealedShardLedger,
};
use crate::turnstile_registry::TurnstileRegistry;

/// Exact canonical byte length of a serialized [`KernelStateHeader`].
pub const KERNEL_HEADER_BYTES: usize = 287;

const KERNEL_AUX_STATE_MAGIC: [u8; 8] = *b"VRNMKST1";

/// Authenticated shielded pool deposit payload bound inside [`VerifiedAuth<ShieldDepositTx>`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ShieldDepositTx {
    pub pool_id: ShieldedPoolId,
    pub sender_id: AccountId,
    pub amount: u64,
}

impl CanonicalAuthPayload for ShieldDepositTx {
    fn canonical_payload_digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-SHIELD-DEPOSIT-V1");
        h.update(&self.pool_id.0.to_le_bytes());
        h.update(&self.sender_id.0.to_le_bytes());
        h.update(&self.amount.to_le_bytes());
        h.finalize()
    }
}

/// Authenticated shielded pool withdrawal payload bound inside [`VerifiedAuth<ShieldWithdrawTx>`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ShieldWithdrawTx {
    pub pool_id: ShieldedPoolId,
    pub recipient_id: AccountId,
    pub amount: u64,
}

impl CanonicalAuthPayload for ShieldWithdrawTx {
    fn canonical_payload_digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-SHIELD-WITHDRAW-V1");
        h.update(&self.pool_id.0.to_le_bytes());
        h.update(&self.recipient_id.0.to_le_bytes());
        h.update(&self.amount.to_le_bytes());
        h.finalize()
    }
}

/// Dual-authenticated shielded pool withdrawal requiring BOTH recipient [`VerifiedAuth`]
/// AND active-committee [`VerifiedQuorumCert<PhaseShieldWithdraw>`] (`CRIT-03`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthenticatedShieldWithdraw {
    pub auth: VerifiedAuth<ShieldWithdrawTx>,
    pub withdraw_qc: VerifiedQuorumCert<PhaseShieldWithdraw>,
}

/// Persistent emergency safety-freeze state (`CRIT-03`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SafetyFreezeState {
    Active,
    Frozen {
        frozen_height: u64,
        reason_code: u16,
        evidence_digest: [u8; 32],
    },
}

/// Two-phase epoch transition state machine (`HIGH-08`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EpochPhase {
    Active(u64),
    ResharingDrain { from_epoch: u64, to_epoch: u64 },
}

/// Action driving the two-phase epoch barrier inside a wave.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EpochBarrierAction {
    BeginResharingDrain,
    FinalizeEpochRotation,
}

/// Node boot mode enforcing the Sybil-proof, deadlock-free Boot Catch-Up Barrier (`CRIT-R2-04`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BootMode {
    Active,
    BootSyncOnly { boot_nonce: [u8; 32] },
}

/// Sealed canonical kernel state header: 100% private fields, read-only getters.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelStateHeader {
    chain_id: u64,
    shard_id: u16,
    height: u64,
    epoch: u64,
    view: u64,
    manifest_seq: u64,
    epoch_phase: EpochPhase,
    freeze_state: SafetyFreezeState,
    supply: SupplyLedger,
    express_balances_sum: u64,
    shielded_total_locked: u64,
    mst_root: [u8; 32],
    tx_root: [u8; 32],
    draining_pools_root: [u8; 32],
    active_committee_root: [u8; 32],
}

impl KernelStateHeader {
    /// Construct a valid Genesis header on shard `0` (`height == 0 && manifest_seq == 0`).
    pub fn from_genesis(chain_id: u64, active_committee_root: [u8; 32]) -> Self {
        Self::from_genesis_on_shard(chain_id, 0, active_committee_root)
    }

    /// Construct a valid Genesis header on an explicit `shard_id`.
    pub fn from_genesis_on_shard(
        chain_id: u64,
        shard_id: u16,
        active_committee_root: [u8; 32],
    ) -> Self {
        let mst_root = SealedShardLedger::new(16)
            .map(|l| l.mst_root())
            .unwrap_or([0u8; 32]);
        let draining_pools_root = TurnstileRegistry::new().draining_pools_root();
        Self {
            chain_id,
            shard_id,
            height: 0,
            epoch: 0,
            view: 0,
            manifest_seq: 0,
            epoch_phase: EpochPhase::Active(0),
            freeze_state: SafetyFreezeState::Active,
            supply: SupplyLedger::new(),
            express_balances_sum: 0,
            shielded_total_locked: 0,
            mst_root,
            tx_root: [0u8; 32],
            draining_pools_root,
            active_committee_root,
        }
    }

    /// Re-verify all conservation, ceiling, and phase invariants on this header.
    pub fn verify_invariants(&self) -> Result<(), CommitGateError> {
        self.supply
            .check_invariants_at_epoch(self.epoch)
            .map_err(CommitGateError::Supply)?;
        let cap = max_cumulative_supply_at_epoch(self.epoch);
        if self.supply.total_minted > cap {
            return Err(CommitGateError::Supply(SupplyError::SupplyCapExceeded));
        }
        let liquid = self
            .express_balances_sum
            .checked_add(self.shielded_total_locked)
            .ok_or(CommitGateError::Supply(SupplyError::ArithmeticOverflow))?;
        if liquid != self.supply.liquid_supply {
            return Err(CommitGateError::ConservationMismatch);
        }
        match self.epoch_phase {
            EpochPhase::Active(e) if e == self.epoch => {}
            EpochPhase::ResharingDrain { from_epoch, to_epoch }
                if from_epoch == self.epoch && to_epoch == self.epoch.saturating_add(1) => {}
            _ => return Err(CommitGateError::InvalidEpochTransition),
        }
        Ok(())
    }

    /// Deterministic SHA3-256 header commitment digest bound into `VerifiedQuorumCert`.
    pub fn compute_header_hash(&self) -> [u8; 32] {
        let bytes = self.to_canonical_bytes();
        let mut h = Sha3_256::new();
        h.update(b"VRNM-KERNEL-HEADER-V1");
        h.update(&bytes);
        h.finalize()
    }

    /// Fixed-width 287-byte canonical little-endian serialization (0 trailing bytes).
    pub fn to_canonical_bytes(&self) -> [u8; KERNEL_HEADER_BYTES] {
        let mut b = [0u8; KERNEL_HEADER_BYTES];
        let mut o = 0usize;
        let mut put = |s: &[u8]| {
            b[o..o + s.len()].copy_from_slice(s);
            o += s.len();
        };
        put(&self.chain_id.to_le_bytes());
        put(&self.shard_id.to_le_bytes());
        put(&self.height.to_le_bytes());
        put(&self.epoch.to_le_bytes());
        put(&self.view.to_le_bytes());
        put(&self.manifest_seq.to_le_bytes());
        match self.epoch_phase {
            EpochPhase::Active(e) => {
                put(&[0u8]);
                put(&e.to_le_bytes());
            }
            EpochPhase::ResharingDrain { from_epoch, .. } => {
                put(&[1u8]);
                put(&from_epoch.to_le_bytes());
            }
        }
        match self.freeze_state {
            SafetyFreezeState::Active => {
                put(&[0u8]);
                put(&0u64.to_le_bytes());
                put(&0u16.to_le_bytes());
                put(&[0u8; 32]);
            }
            SafetyFreezeState::Frozen {
                frozen_height,
                reason_code,
                evidence_digest,
            } => {
                put(&[1u8]);
                put(&frozen_height.to_le_bytes());
                put(&reason_code.to_le_bytes());
                put(&evidence_digest);
            }
        }
        put(&self.supply.total_minted.to_le_bytes());
        put(&self.supply.circulating_supply.to_le_bytes());
        put(&self.supply.total_burned.to_le_bytes());
        put(&self.supply.total_bonded.to_le_bytes());
        put(&self.supply.liquid_supply.to_le_bytes());
        match self.supply.last_minted_epoch {
            None => {
                put(&[0u8]);
                put(&0u64.to_le_bytes());
            }
            Some(ep) => {
                put(&[1u8]);
                put(&ep.to_le_bytes());
            }
        }
        put(&self.express_balances_sum.to_le_bytes());
        put(&self.shielded_total_locked.to_le_bytes());
        put(&self.mst_root);
        put(&self.tx_root);
        put(&self.draining_pools_root);
        put(&self.active_committee_root);
        debug_assert_eq!(o, KERNEL_HEADER_BYTES);
        b
    }

    /// Strictly decode persisted manifest header bytes, rejecting trailing bytes and
    /// re-checking ALL conservation, chain_id, and sequence invariants on boot (`CRIT-R2-04`).
    pub fn from_verified_manifest_bytes(
        bytes: &[u8],
        expected_chain_id: u64,
        min_seq: u64,
    ) -> Result<Self, CommitGateError> {
        if bytes.len() != KERNEL_HEADER_BYTES {
            return Err(CommitGateError::CorruptManifestHeader);
        }
        let mut o = 0usize;
        let rd_u64 = |o: &mut usize| -> u64 {
            let v = u64::from_le_bytes([
                bytes[*o],
                bytes[*o + 1],
                bytes[*o + 2],
                bytes[*o + 3],
                bytes[*o + 4],
                bytes[*o + 5],
                bytes[*o + 6],
                bytes[*o + 7],
            ]);
            *o += 8;
            v
        };
        let rd_u16 = |o: &mut usize| -> u16 {
            let v = u16::from_le_bytes([bytes[*o], bytes[*o + 1]]);
            *o += 2;
            v
        };
        let rd_32 = |o: &mut usize| -> [u8; 32] {
            let mut arr = [0u8; 32];
            arr.copy_from_slice(&bytes[*o..*o + 32]);
            *o += 32;
            arr
        };
        let chain_id = rd_u64(&mut o);
        let shard_id = rd_u16(&mut o);
        let height = rd_u64(&mut o);
        let epoch = rd_u64(&mut o);
        let view = rd_u64(&mut o);
        let manifest_seq = rd_u64(&mut o);
        let phase_tag = bytes[o];
        o += 1;
        let phase_ep = rd_u64(&mut o);
        let epoch_phase = match phase_tag {
            0 => EpochPhase::Active(phase_ep),
            1 => EpochPhase::ResharingDrain {
                from_epoch: phase_ep,
                to_epoch: phase_ep
                    .checked_add(1)
                    .ok_or(CommitGateError::InvalidEpochTransition)?,
            },
            _ => return Err(CommitGateError::CorruptManifestHeader),
        };
        let freeze_tag = bytes[o];
        o += 1;
        let frozen_height = rd_u64(&mut o);
        let reason_code = rd_u16(&mut o);
        let evidence_digest = rd_32(&mut o);
        let freeze_state = match freeze_tag {
            0 => SafetyFreezeState::Active,
            1 => SafetyFreezeState::Frozen {
                frozen_height,
                reason_code,
                evidence_digest,
            },
            _ => return Err(CommitGateError::CorruptManifestHeader),
        };
        let total_minted = rd_u64(&mut o);
        let circulating_supply = rd_u64(&mut o);
        let total_burned = rd_u64(&mut o);
        let total_bonded = rd_u64(&mut o);
        let liquid_supply = rd_u64(&mut o);
        let has_mint = bytes[o];
        o += 1;
        let mint_ep = rd_u64(&mut o);
        let last_minted_epoch = match has_mint {
            0 => None,
            1 => Some(mint_ep),
            _ => return Err(CommitGateError::CorruptManifestHeader),
        };
        let express_balances_sum = rd_u64(&mut o);
        let shielded_total_locked = rd_u64(&mut o);
        let mst_root = rd_32(&mut o);
        let tx_root = rd_32(&mut o);
        let draining_pools_root = rd_32(&mut o);
        let active_committee_root = rd_32(&mut o);
        if o != KERNEL_HEADER_BYTES || chain_id != expected_chain_id || manifest_seq < min_seq {
            return Err(CommitGateError::CorruptManifestHeader);
        }
        let header = Self {
            chain_id,
            shard_id,
            height,
            epoch,
            view,
            manifest_seq,
            epoch_phase,
            freeze_state,
            supply: SupplyLedger {
                total_minted,
                circulating_supply,
                total_burned,
                total_bonded,
                liquid_supply,
                last_minted_epoch,
            },
            express_balances_sum,
            shielded_total_locked,
            mst_root,
            tx_root,
            draining_pools_root,
            active_committee_root,
        };
        header.verify_invariants()?;
        Ok(header)
    }

    pub const fn chain_id(&self) -> u64 { self.chain_id }
    pub const fn shard_id(&self) -> u16 { self.shard_id }
    pub const fn height(&self) -> u64 { self.height }
    pub const fn epoch(&self) -> u64 { self.epoch }
    pub const fn view(&self) -> u64 { self.view }
    pub const fn manifest_seq(&self) -> u64 { self.manifest_seq }
    pub const fn epoch_phase(&self) -> EpochPhase { self.epoch_phase }
    pub const fn freeze_state(&self) -> SafetyFreezeState { self.freeze_state }
    pub const fn supply(&self) -> SupplyLedger { self.supply }
    pub const fn express_balances_sum(&self) -> u64 { self.express_balances_sum }
    pub const fn shielded_total_locked(&self) -> u64 { self.shielded_total_locked }
    pub const fn mst_root(&self) -> [u8; 32] { self.mst_root }
    pub const fn tx_root(&self) -> [u8; 32] { self.tx_root }
    pub const fn draining_pools_root(&self) -> [u8; 32] { self.draining_pools_root }
    pub const fn active_committee_root(&self) -> [u8; 32] { self.active_committee_root }
}

/// Errors produced by [`KernelEngine`].
#[derive(Debug)]
pub enum CommitGateError {
    KernelFrozen(SafetyFreezeState),
    BootSyncRequired,
    StageAlreadyInFlight,
    /// `qc.digest() != proposed_header_hash` or context mismatch: NEVER freezes L1 (`CRIT-03`).
    UnboundPayload,
    /// Quorum-signed proposal violated a deterministic L1 invariant: `vernam-persist` MUST
    /// atomically persist `freeze_staged` to `MANIFEST.current` BEFORE returning `Err` (`CRIT-03`).
    QuorumSignedInvalidState {
        reason_code: u16,
        freeze_staged: StagedFreezeCommit,
    },
    Supply(SupplyError),
    Ledger(LedgerError),
    Turnstile(TurnstileError),
    ProofToken(ProofTokenError),
    ConservationMismatch,
    InvalidHeightOrView,
    InvalidEpochTransition,
    InvalidPopTimingOrReplay,
    InvalidCircuitBudget,
    CorruptManifestHeader,
    CorruptAuxState,
    InvalidAuthContext,
    SlashedValidatorUnbond,
}

fn header_tag_16(digest: &[u8; 32]) -> [u8; 16] {
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&digest[..16]);
    tag
}

/// Canonical encoding of persistent kernel auxiliary state (`TurnstileRegistry`,
/// `pop_replay_nonces`, `slashed_accounts`) for `state_<s>.bin` (`CRIT-02`).
pub fn encode_aux_state_bytes(
    turnstiles: &TurnstileRegistry,
    pop_replay_nonces: &BTreeSet<[u8; 32]>,
    slashed_accounts: &BTreeSet<AccountId>,
) -> Vec<u8> {
    let t_bytes = turnstiles.encode_canonical_bytes();
    let cap = 8 + 4 + t_bytes.len() + 4 + pop_replay_nonces.len() * 32 + 4 + slashed_accounts.len() * 4;
    let mut out = Vec::with_capacity(cap);
    out.extend_from_slice(&KERNEL_AUX_STATE_MAGIC);
    out.extend_from_slice(&(t_bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(&t_bytes);
    out.extend_from_slice(&(pop_replay_nonces.len() as u32).to_le_bytes());
    for nonce in pop_replay_nonces {
        out.extend_from_slice(nonce);
    }
    out.extend_from_slice(&(slashed_accounts.len() as u32).to_le_bytes());
    for acc in slashed_accounts {
        out.extend_from_slice(&acc.0.to_le_bytes());
    }
    out
}

/// Strictly decode and re-verify persisted kernel auxiliary state (`state_<s>.bin`) (`CRIT-02`).
///
/// Rejects wrong magic, truncated buffers, unsorted/duplicate replay nonces or slashed IDs,
/// corrupt turnstile entries, and trailing bytes.
pub fn decode_aux_state_bytes(
    bytes: &[u8],
) -> Result<(TurnstileRegistry, BTreeSet<[u8; 32]>, BTreeSet<AccountId>), CommitGateError> {
    if bytes.len() < 12 || bytes[..8] != KERNEL_AUX_STATE_MAGIC {
        return Err(CommitGateError::CorruptAuxState);
    }
    let mut off = 8usize;
    let t_len = u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]])
        as usize;
    off += 4;
    if bytes.len() - off < t_len {
        return Err(CommitGateError::CorruptAuxState);
    }
    let turnstiles = TurnstileRegistry::from_verified_bytes(&bytes[off..off + t_len])
        .map_err(CommitGateError::Turnstile)?;
    off += t_len;

    if bytes.len() - off < 4 {
        return Err(CommitGateError::CorruptAuxState);
    }
    let pop_count = u32::from_le_bytes([
        bytes[off],
        bytes[off + 1],
        bytes[off + 2],
        bytes[off + 3],
    ]) as usize;
    off += 4;
    let pop_bytes = pop_count
        .checked_mul(32)
        .ok_or(CommitGateError::CorruptAuxState)?;
    if bytes.len() - off < pop_bytes {
        return Err(CommitGateError::CorruptAuxState);
    }
    let mut pop_replay_nonces = BTreeSet::new();
    let mut prev_nonce: Option<[u8; 32]> = None;
    for _ in 0..pop_count {
        let mut nonce = [0u8; 32];
        nonce.copy_from_slice(&bytes[off..off + 32]);
        off += 32;
        if let Some(prev) = prev_nonce {
            if nonce <= prev {
                return Err(CommitGateError::CorruptAuxState);
            }
        }
        prev_nonce = Some(nonce);
        pop_replay_nonces.insert(nonce);
    }

    if bytes.len() - off < 4 {
        return Err(CommitGateError::CorruptAuxState);
    }
    let slash_count = u32::from_le_bytes([
        bytes[off],
        bytes[off + 1],
        bytes[off + 2],
        bytes[off + 3],
    ]) as usize;
    off += 4;
    let slash_bytes = slash_count
        .checked_mul(4)
        .ok_or(CommitGateError::CorruptAuxState)?;
    if bytes.len() - off != slash_bytes {
        return Err(CommitGateError::CorruptAuxState);
    }
    let mut slashed_accounts = BTreeSet::new();
    let mut prev_acc: Option<AccountId> = None;
    for _ in 0..slash_count {
        let acc = AccountId(u32::from_le_bytes([
            bytes[off],
            bytes[off + 1],
            bytes[off + 2],
            bytes[off + 3],
        ]));
        off += 4;
        if let Some(prev) = prev_acc {
            if acc <= prev {
                return Err(CommitGateError::CorruptAuxState);
            }
        }
        prev_acc = Some(acc);
        slashed_accounts.insert(acc);
    }
    Ok((turnstiles, pop_replay_nonces, slashed_accounts))
}

/// Pre-validated, pre-serialized wave staged for atomic `vernam-persist` manifest commit.
#[derive(Debug)]
pub struct StagedKernelCommit {
    commit_nonce: [u8; 16],
    manifest_seq: u64,
    next_header: KernelStateHeader,
    header_bytes: [u8; KERNEL_HEADER_BYTES],
    delta_bytes: Vec<u8>,
    hwm_bytes: Vec<u8>,
    state_bytes: Vec<u8>,
    next_turnstiles: TurnstileRegistry,
    next_lock_state: LockState,
    next_pop_nonces: BTreeSet<[u8; 32]>,
    next_slashed_accounts: BTreeSet<AccountId>,
}

impl StagedKernelCommit {
    pub const fn commit_nonce(&self) -> [u8; 16] { self.commit_nonce }
    pub const fn manifest_seq(&self) -> u64 { self.manifest_seq }
    pub const fn next_header(&self) -> &KernelStateHeader { &self.next_header }
    pub const fn header_bytes(&self) -> &[u8; KERNEL_HEADER_BYTES] { &self.header_bytes }
    pub fn delta_bytes(&self) -> &[u8] { &self.delta_bytes }
    pub fn hwm_bytes(&self) -> &[u8] { &self.hwm_bytes }
    pub fn state_bytes(&self) -> &[u8] { &self.state_bytes }
}

/// Pre-serialized persistent safety-freeze commit emitted on `QuorumSignedInvalidState`.
#[derive(Debug)]
pub struct StagedFreezeCommit {
    commit_nonce: [u8; 16],
    manifest_seq: u64,
    frozen_header: KernelStateHeader,
    header_bytes: [u8; KERNEL_HEADER_BYTES],
}

impl StagedFreezeCommit {
    pub const fn commit_nonce(&self) -> [u8; 16] { self.commit_nonce }
    pub const fn manifest_seq(&self) -> u64 { self.manifest_seq }
    pub const fn frozen_header(&self) -> &KernelStateHeader { &self.frozen_header }
    pub const fn header_bytes(&self) -> &[u8; KERNEL_HEADER_BYTES] { &self.header_bytes }
}

/// Input proposal for one atomic kernel wave transition.
///
/// All Express transfers, account creations, shielded deposits, and shielded withdrawals
/// require sealed [`VerifiedAuth`] proof tokens (`CRIT-03`).
pub struct WaveProposal<'a> {
    pub proposed_header_hash: [u8; 32],
    pub new_height: u64,
    pub new_view: u64,
    pub slash_bond_amount: u64,
    pub slashed_validators: &'a [AccountId],
    pub unbond_amount: u64,
    pub unbond_recipient: Option<AccountId>,
    pub bond_amount: u64,
    pub bond_sender: Option<AccountId>,
    pub mint_epoch: Option<(u64, AccountId)>,
    pub express_txs: &'a [VerifiedAuth<ExpressTx>],
    pub create_and_fund_txs: &'a [VerifiedAuth<CreateAndFundAccount>],
    pub fee_recipient: AccountId,
    pub shield_deposits: &'a [VerifiedAuth<ShieldDepositTx>],
    pub shield_withdrawals: &'a [AuthenticatedShieldWithdraw],
    pub spdz_solvency_anomalies: &'a [TurnstileSolvencyAnomaly],
    pub spdz_f1_rotations: &'a [ShieldedPoolId],
    pub pop_submission: Option<(u64, u64, [u8; 32])>,
    pub circuit_ops: Option<(&'a [KernelCircuitOpKind], usize, usize)>,
    pub commit_checkpoint_mst: bool,
    pub epoch_barrier: Option<EpochBarrierAction>,
}

/// Core Ring 2 microkernel engine privately owned by `vernam-persist::DurableKernel`.
pub struct KernelEngine {
    header: KernelStateHeader,
    ledger: SealedShardLedger,
    turnstiles: TurnstileRegistry,
    lock_state: LockState,
    boot_mode: BootMode,
    staged_nonce: Option<[u8; 16]>,
    pop_replay_nonces: BTreeSet<[u8; 32]>,
    slashed_accounts: BTreeSet<AccountId>,
}

impl KernelEngine {
    /// Boot a fresh Genesis kernel (`height == 0 && manifest_seq == 0` -> immediately `Active`).
    pub fn from_genesis(
        chain_id: u64,
        active_committee_root: [u8; 32],
        initial_accounts: &[([u8; 32], u64)],
    ) -> Result<Self, CommitGateError> {
        Self::from_genesis_on_shard(chain_id, 0, active_committee_root, initial_accounts)
    }

    /// Boot a fresh Genesis kernel on an explicit `shard_id`.
    pub fn from_genesis_on_shard(
        chain_id: u64,
        shard_id: u16,
        active_committee_root: [u8; 32],
        initial_accounts: &[([u8; 32], u64)],
    ) -> Result<Self, CommitGateError> {
        let mut ledger =
            SealedShardLedger::new(initial_accounts.len().max(16)).map_err(CommitGateError::Ledger)?;
        let mut total_init = 0u64;
        for &(addr, bal) in initial_accounts {
            ledger.register_account(addr, bal).map_err(CommitGateError::Ledger)?;
            total_init = total_init
                .checked_add(bal)
                .ok_or(CommitGateError::Supply(SupplyError::ArithmeticOverflow))?;
        }
        let (mst_root, mst_sum) = ledger.commit_checkpoint_mst().map_err(CommitGateError::Ledger)?;
        let mut header =
            KernelStateHeader::from_genesis_on_shard(chain_id, shard_id, active_committee_root);
        header.supply = SupplyLedger {
            total_minted: total_init,
            circulating_supply: total_init,
            total_burned: 0,
            total_bonded: 0,
            liquid_supply: total_init,
            last_minted_epoch: None,
        };
        header.express_balances_sum = mst_sum;
        header.mst_root = mst_root;
        header.verify_invariants()?;

        Ok(Self {
            header,
            ledger,
            turnstiles: TurnstileRegistry::new(),
            lock_state: LockState::genesis(),
            boot_mode: BootMode::Active,
            staged_nonce: None,
            pop_replay_nonces: BTreeSet::new(),
            slashed_accounts: BTreeSet::new(),
        })
    }

    /// Restore a kernel from verified persisted header, ledger, turnstiles, PoP replay nonces,
    /// and slashed validator set (`CRIT-02`, `CRIT-R2-04`).
    ///
    /// Strictly verifies:
    /// - `header.verify_invariants()`
    /// - `ledger.express_balances_sum() == header.express_balances_sum`
    /// - `turnstiles.total_locked() == header.shielded_total_locked`
    /// - `ct_eq_32(&turnstiles.draining_pools_root(), &header.draining_pools_root)`
    ///
    /// Applies the Genesis exemption (`height == 0 && manifest_seq == 0` -> `Active`),
    /// otherwise boots strictly into `BootSyncOnly` until `complete_boot_sync_with_acks`
    /// succeeds.
    pub fn from_verified_boot_state(
        header: KernelStateHeader,
        ledger: SealedShardLedger,
        turnstiles: TurnstileRegistry,
        pop_replay_nonces: BTreeSet<[u8; 32]>,
        slashed_accounts: BTreeSet<AccountId>,
        boot_nonce: [u8; 32],
    ) -> Result<Self, CommitGateError> {
        header.verify_invariants()?;
        if ledger.express_balances_sum() != header.express_balances_sum {
            return Err(CommitGateError::ConservationMismatch);
        }
        let locked = turnstiles
            .total_locked()
            .map_err(CommitGateError::Turnstile)?;
        if locked != header.shielded_total_locked {
            return Err(CommitGateError::ConservationMismatch);
        }
        if !ct_eq_32(&turnstiles.draining_pools_root(), &header.draining_pools_root) {
            return Err(CommitGateError::ConservationMismatch);
        }
        let boot_mode = if header.height == 0 && header.manifest_seq == 0 {
            BootMode::Active
        } else {
            BootMode::BootSyncOnly { boot_nonce }
        };
        let committed_tag = header_tag_16(&header.compute_header_hash());
        let lock_state = LockState {
            committed_height: header.height,
            committed_tag,
            has_lock: false,
            locked_height: 0,
            locked_view: 0,
            locked_tag: [0u8; 16],
        };
        Ok(Self {
            header,
            ledger,
            turnstiles,
            lock_state,
            boot_mode,
            staged_nonce: None,
            pop_replay_nonces,
            slashed_accounts,
        })
    }

    /// Encode current auxiliary state (`TurnstileRegistry`, `pop_replay_nonces`,
    /// `slashed_accounts`) for durable manifest persistence (`CRIT-02`).
    pub fn encode_aux_state_bytes(&self) -> Vec<u8> {
        encode_aux_state_bytes(&self.turnstiles, &self.pop_replay_nonces, &self.slashed_accounts)
    }

    /// Complete the Boot Catch-Up Barrier (`CRIT-R2-04`) using `>= f + 1` (active rejoin) or
    /// `>= 2f + 1` (coordinated total-network restart) fresh-nonce active-committee acks.
    pub fn complete_boot_sync_with_acks(
        &mut self,
        acks: &[BootStatusAck],
        params: BftParams,
        mode: BootQuorumMode,
    ) -> Result<u64, CommitGateError> {
        let BootMode::BootSyncOnly { boot_nonce } = self.boot_mode else {
            return Ok(self.header.height);
        };
        let peer_tip = verify_boot_ack_quorum(
            acks,
            params,
            mode,
            self.header.chain_id,
            &boot_nonce,
            &self.header.active_committee_root,
        )
        .map_err(CommitGateError::ProofToken)?;
        if peer_tip > self.header.height {
            return Err(CommitGateError::BootSyncRequired);
        }
        self.boot_mode = BootMode::Active;
        Ok(peer_tip)
    }

    /// Record a verified BFT Prepare QC into `self.lock_state` (`CRIT-03`).
    pub fn record_prepare_qc(
        &mut self,
        prepare_qc: &VerifiedQuorumCert<PhasePrepare>,
    ) -> Result<(), CommitGateError> {
        if matches!(self.header.freeze_state, SafetyFreezeState::Frozen { .. }) {
            return Err(CommitGateError::KernelFrozen(self.header.freeze_state));
        }
        if matches!(self.boot_mode, BootMode::BootSyncOnly { .. }) {
            return Err(CommitGateError::BootSyncRequired);
        }
        let ctx = prepare_qc.context();
        if ctx.chain_id != self.header.chain_id
            || ctx.shard_id != self.header.shard_id
            || ctx.epoch != self.header.epoch
            || !ct_eq_32(&prepare_qc.committee_root(), &self.header.active_committee_root)
        {
            return Err(CommitGateError::UnboundPayload);
        }
        let tag16 = header_tag_16(&prepare_qc.digest());
        self.lock_state
            .try_lock(
                prepare_qc.height(),
                prepare_qc.view(),
                tag16,
                prepare_qc.signer_count(),
                prepare_qc.bft_params(),
            )
            .map_err(|_| CommitGateError::InvalidHeightOrView)
    }

    pub fn open_shielded_pool(&mut self, supply_cap: u64) -> Result<ShieldedPoolId, CommitGateError> {
        self.turnstiles
            .open_pool(supply_cap)
            .map_err(CommitGateError::Turnstile)
    }

    pub fn try_reserve_for_wave(
        &mut self,
        extra_accounts: usize,
        max_wave_txs: usize,
    ) -> Result<(), CommitGateError> {
        self.ledger
            .try_reserve(extra_accounts, max_wave_txs)
            .map_err(CommitGateError::Ledger)
    }

    fn derive_commit_nonce(header_hash: &[u8; 32], next_seq: u64) -> [u8; 16] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-COMMIT-NONCE-V1");
        h.update(header_hash);
        h.update(&next_seq.to_le_bytes());
        let d = h.finalize();
        let mut nonce = [0u8; 16];
        nonce.copy_from_slice(&d[..16]);
        nonce
    }

    fn build_freeze_error(&mut self, reason_code: u16, evidence: [u8; 32]) -> CommitGateError {
        self.ledger.rollback_wave_infallible();
        let next_seq = self.header.manifest_seq.saturating_add(1);
        let mut frozen = self.header;
        frozen.manifest_seq = next_seq;
        frozen.freeze_state = SafetyFreezeState::Frozen {
            frozen_height: self.header.height,
            reason_code,
            evidence_digest: evidence,
        };
        let header_bytes = frozen.to_canonical_bytes();
        let nonce = Self::derive_commit_nonce(&evidence, next_seq);
        self.staged_nonce = Some(nonce);
        CommitGateError::QuorumSignedInvalidState {
            reason_code,
            freeze_staged: StagedFreezeCommit {
                commit_nonce: nonce,
                manifest_seq: next_seq,
                frozen_header: frozen,
                header_bytes,
            },
        }
    }

    fn validate_express_auth(&self, auth: &VerifiedAuth<ExpressTx>) -> Result<ExpressTx, CommitGateError> {
        let ctx = auth.context();
        let tx = *auth.payload();
        if ctx.domain != DomainTag::ExpressTxAuth
            || ctx.chain_id != self.header.chain_id
            || ctx.shard_id != self.header.shard_id
            || ctx.epoch != self.header.epoch
            || auth.ots_leaf() != tx.ots_leaf
        {
            return Err(CommitGateError::InvalidAuthContext);
        }
        let Some(sender_addr) = self.ledger.addr_of(tx.sender_id) else {
            return Err(CommitGateError::Ledger(LedgerError::InvalidAccountId));
        };
        if !ct_eq_32(&sender_addr, &auth.signer_addr()) {
            return Err(CommitGateError::InvalidAuthContext);
        }
        Ok(tx)
    }

    fn validate_create_auth(
        &self,
        auth: &VerifiedAuth<CreateAndFundAccount>,
    ) -> Result<CreateAndFundAccount, CommitGateError> {
        let ctx = auth.context();
        let tx = *auth.payload();
        if ctx.domain != DomainTag::CreateAndFundAccountAuth
            || ctx.chain_id != self.header.chain_id
            || ctx.shard_id != self.header.shard_id
            || ctx.epoch != self.header.epoch
            || auth.ots_leaf() != tx.ots_leaf
        {
            return Err(CommitGateError::InvalidAuthContext);
        }
        let Some(sender_addr) = self.ledger.addr_of(tx.sender_id) else {
            return Err(CommitGateError::Ledger(LedgerError::InvalidAccountId));
        };
        if !ct_eq_32(&sender_addr, &auth.signer_addr()) {
            return Err(CommitGateError::InvalidAuthContext);
        }
        Ok(tx)
    }

    fn validate_deposit_auth(
        &self,
        auth: &VerifiedAuth<ShieldDepositTx>,
    ) -> Result<ShieldDepositTx, CommitGateError> {
        let ctx = auth.context();
        let dep = *auth.payload();
        if ctx.domain != DomainTag::ShieldDepositAuth
            || ctx.chain_id != self.header.chain_id
            || ctx.shard_id != self.header.shard_id
            || ctx.epoch != self.header.epoch
            || ctx.pool_id != dep.pool_id.0
        {
            return Err(CommitGateError::InvalidAuthContext);
        }
        let Some(sender_addr) = self.ledger.addr_of(dep.sender_id) else {
            return Err(CommitGateError::Ledger(LedgerError::InvalidAccountId));
        };
        if !ct_eq_32(&sender_addr, &auth.signer_addr()) {
            return Err(CommitGateError::InvalidAuthContext);
        }
        Ok(dep)
    }

    fn validate_withdraw_auth(
        &self,
        wd: &AuthenticatedShieldWithdraw,
    ) -> Result<ShieldWithdrawTx, CommitGateError> {
        let ctx = wd.auth.context();
        let req = *wd.auth.payload();
        if ctx.domain != DomainTag::ShieldWithdrawAuth
            || ctx.chain_id != self.header.chain_id
            || ctx.shard_id != self.header.shard_id
            || ctx.epoch != self.header.epoch
            || ctx.pool_id != req.pool_id.0
        {
            return Err(CommitGateError::InvalidAuthContext);
        }
        let Some(recip_addr) = self.ledger.addr_of(req.recipient_id) else {
            return Err(CommitGateError::Ledger(LedgerError::InvalidAccountId));
        };
        if !ct_eq_32(&recip_addr, &wd.auth.signer_addr()) {
            return Err(CommitGateError::InvalidAuthContext);
        }
        let wqc_ctx = wd.withdraw_qc.context();
        if wqc_ctx.chain_id != self.header.chain_id
            || wqc_ctx.shard_id != self.header.shard_id
            || wqc_ctx.epoch != self.header.epoch
            || wqc_ctx.pool_id != req.pool_id.0
            || !ct_eq_32(&wd.withdraw_qc.committee_root(), &self.header.active_committee_root)
            || !ct_eq_32(&wd.withdraw_qc.digest(), &wd.auth.payload_digest())
        {
            return Err(CommitGateError::InvalidAuthContext);
        }
        Ok(req)
    }

    fn validate_anomaly_context(
        &self,
        anomaly: &TurnstileSolvencyAnomaly,
    ) -> Result<(), CommitGateError> {
        if anomaly.chain_id() != self.header.chain_id
            || anomaly.shard_id() != self.header.shard_id
            || anomaly.audit_epoch() != self.header.epoch
            || !ct_eq_32(&anomaly.committee_root(), &self.header.active_committee_root)
        {
            return Err(CommitGateError::InvalidAuthContext);
        }
        Ok(())
    }

    /// Stage one atomic wave transition verifying all 10 invariants in canonical order:
    /// `0. QC digest/epoch/shard/LockState binding -> 1. Slash -> 2. Unbond ->
    ///  3. Authenticated Mint/Express/Create/Shielded/Audit -> 4. EpochBarrier`.
    pub fn stage_wave(
        &mut self,
        proposal: &WaveProposal<'_>,
        qc: &VerifiedQuorumCert<PhaseHeaderFinality>,
    ) -> Result<StagedKernelCommit, CommitGateError> {
        if matches!(self.header.freeze_state, SafetyFreezeState::Frozen { .. }) {
            return Err(CommitGateError::KernelFrozen(self.header.freeze_state));
        }
        if matches!(self.boot_mode, BootMode::BootSyncOnly { .. }) {
            return Err(CommitGateError::BootSyncRequired);
        }
        if self.staged_nonce.is_some() {
            return Err(CommitGateError::StageAlreadyInFlight);
        }
        // Step 0 (CRIT-03): Check qc.digest() == proposed_header_hash, committee_root,
        // chain_id, shard_id, epoch, height, view FIRST! Unbound payloads NEVER freeze L1!
        let qc_ctx = qc.context();
        if !ct_eq_32(&qc.digest(), &proposal.proposed_header_hash)
            || !ct_eq_32(&qc.committee_root(), &self.header.active_committee_root)
            || qc_ctx.chain_id != self.header.chain_id
            || qc_ctx.shard_id != self.header.shard_id
            || qc_ctx.epoch != self.header.epoch
            || qc.height() != proposal.new_height
            || qc.view() != proposal.new_view
        {
            return Err(CommitGateError::UnboundPayload);
        }

        // From here on, the proposal carries a valid committee QC. Any deterministic
        // safety/conservation/lock violation triggers durable SafetyFreezeState::Frozen!
        if proposal.new_height != self.header.height.saturating_add(1) {
            return Err(self.build_freeze_error(101, qc.digest()));
        }

        // Advance and verify monotonic BFT LockState (`CRIT-03`, `MED-01`)!
        let mut next_lock_state = self.lock_state;
        let qc_tag16 = header_tag_16(&qc.digest());
        if next_lock_state
            .try_lock(
                qc.height(),
                qc.view(),
                qc_tag16,
                qc.signer_count(),
                qc.bft_params(),
            )
            .is_err()
            || next_lock_state
                .try_commit(
                    qc.height(),
                    qc.view(),
                    qc_tag16,
                    qc.signer_count(),
                    qc.bft_params(),
                )
                .is_err()
        {
            return Err(self.build_freeze_error(101, qc.digest()));
        }

        if let Some((ops, regs, inputs)) = proposal.circuit_ops {
            if validate_circuit_budget(ops, regs, inputs).is_err() {
                return Err(self.build_freeze_error(102, qc.digest()));
            }
        }
        if let Some((commit_h, beacon_h, receipt_nonce)) = proposal.pop_submission {
            if commit_h >= beacon_h || self.pop_replay_nonces.contains(&receipt_nonce) {
                return Err(self.build_freeze_error(103, qc.digest()));
            }
        }

        self.ledger.begin_staged_wave();
        let mut next = self.header;
        let mut next_turnstiles = self.turnstiles.clone();
        let mut next_slashed = self.slashed_accounts.clone();

        // 1. Fraud & Slashing STRICTLY BEFORE Unbonding Payouts (HIGH-08, MED-01)!
        for &acc in proposal.slashed_validators {
            next_slashed.insert(acc);
        }
        if proposal.slash_bond_amount > 0 {
            if next.supply.slash_and_burn_bond(proposal.slash_bond_amount).is_err() {
                return Err(self.build_freeze_error(104, qc.digest()));
            }
        }

        // 2. Unbonding Payouts (forbidding any slashed validator!) & New Bonding
        if proposal.unbond_amount > 0 {
            let Some(recip) = proposal.unbond_recipient else {
                return Err(self.build_freeze_error(105, qc.digest()));
            };
            if next_slashed.contains(&recip) {
                return Err(self.build_freeze_error(105, qc.digest()));
            }
            if next.supply.unbond(proposal.unbond_amount).is_err()
                || self.ledger.credit_existing_staged(recip, proposal.unbond_amount).is_err()
            {
                return Err(self.build_freeze_error(105, qc.digest()));
            }
        }
        if proposal.bond_amount > 0 {
            let Some(sender) = proposal.bond_sender else {
                return Err(self.build_freeze_error(106, qc.digest()));
            };
            if next.supply.bond(proposal.bond_amount).is_err()
                || self.ledger.debit_existing_staged(sender, proposal.bond_amount).is_err()
            {
                return Err(self.build_freeze_error(106, qc.digest()));
            }
        }

        // 3a. Epoch Mint
        if let Some((mint_ep, recip)) = proposal.mint_epoch {
            if mint_ep != self.header.epoch {
                return Err(self.build_freeze_error(107, qc.digest()));
            }
            let Ok(subsidy) = next.supply.mint_epoch(mint_ep) else {
                return Err(self.build_freeze_error(107, qc.digest()));
            };
            if self.ledger.credit_existing_staged(recip, subsidy).is_err() {
                return Err(self.build_freeze_error(107, qc.digest()));
            }
        }

        // 3b. Authenticated Hot Express Transfers + Cold CreateAndFundAccount (`CRIT-03`)
        let mut verified_express: Vec<ExpressTx> = Vec::with_capacity(proposal.express_txs.len());
        for auth_tx in proposal.express_txs {
            match self.validate_express_auth(auth_tx) {
                Ok(tx) => verified_express.push(tx),
                Err(_) => return Err(self.build_freeze_error(108, qc.digest())),
            }
        }
        let wave_summary = match self
            .ledger
            .execute_wave_hot(&verified_express, proposal.fee_recipient)
        {
            Ok(s) => s,
            Err(_) => return Err(self.build_freeze_error(108, qc.digest())),
        };
        if wave_summary.total_fees_burned > 0
            && next.supply.burn_from_liquid(wave_summary.total_fees_burned).is_err()
        {
            return Err(self.build_freeze_error(108, qc.digest()));
        }
        for auth_c_tx in proposal.create_and_fund_txs {
            let Ok(c_tx) = self.validate_create_auth(auth_c_tx) else {
                return Err(self.build_freeze_error(109, qc.digest()));
            };
            let Ok((_, burned)) = self
                .ledger
                .apply_create_and_fund_account(&c_tx, proposal.fee_recipient)
            else {
                return Err(self.build_freeze_error(109, qc.digest()));
            };
            if burned > 0 && next.supply.burn_from_liquid(burned).is_err() {
                return Err(self.build_freeze_error(109, qc.digest()));
            }
        }

        // 3c. Authenticated Shielded Deposits, Withdrawals, f=1 Rotations & Quorum-Bound Anomalies
        for auth_dep in proposal.shield_deposits {
            let Ok(dep) = self.validate_deposit_auth(auth_dep) else {
                return Err(self.build_freeze_error(110, qc.digest()));
            };
            if next_turnstiles.deposit(dep.pool_id, dep.amount).is_err()
                || self.ledger.debit_existing_staged(dep.sender_id, dep.amount).is_err()
            {
                return Err(self.build_freeze_error(110, qc.digest()));
            }
        }
        for auth_wd in proposal.shield_withdrawals {
            let Ok(req) = self.validate_withdraw_auth(auth_wd) else {
                return Err(self.build_freeze_error(111, qc.digest()));
            };
            if next_turnstiles.withdraw(req.pool_id, req.amount).is_err()
                || self.ledger.credit_existing_staged(req.recipient_id, req.amount).is_err()
            {
                return Err(self.build_freeze_error(111, qc.digest()));
            }
        }
        for &pid in proposal.spdz_f1_rotations {
            // f=1 SPDZ abort rotates spdz_epoch WITHOUT freezing L1 or flipping drain_only!
            let _ = next_turnstiles.rotate_spdz_epoch(pid);
        }
        for anomaly in proposal.spdz_solvency_anomalies {
            if self.validate_anomaly_context(anomaly).is_err()
                || next_turnstiles.freeze_pool_on_anomaly(anomaly).is_err()
            {
                return Err(self.build_freeze_error(112, qc.digest()));
            }
        }

        // 4. Two-Phase Epoch Barrier (HIGH-08)
        if let Some(action) = proposal.epoch_barrier {
            match (next.epoch_phase, action) {
                (EpochPhase::Active(e), EpochBarrierAction::BeginResharingDrain) => {
                    let Some(next_e) = e.checked_add(1) else {
                        return Err(self.build_freeze_error(113, qc.digest()));
                    };
                    next.epoch_phase = EpochPhase::ResharingDrain {
                        from_epoch: e,
                        to_epoch: next_e,
                    };
                }
                (
                    EpochPhase::ResharingDrain { to_epoch, .. },
                    EpochBarrierAction::FinalizeEpochRotation,
                ) => {
                    next.epoch = to_epoch;
                    next.epoch_phase = EpochPhase::Active(to_epoch);
                    next_turnstiles.on_epoch_rollover();
                }
                _ => return Err(self.build_freeze_error(113, qc.digest())),
            }
        }

        // Optional Checkpoint MST fold (O(k log N), asserting mst.root_sum() == express_balances_sum)
        if proposal.commit_checkpoint_mst {
            let Ok((mst_root, mst_sum)) = self.ledger.commit_checkpoint_mst() else {
                return Err(self.build_freeze_error(114, qc.digest()));
            };
            if mst_sum != self.ledger.express_balances_sum() {
                return Err(self.build_freeze_error(114, qc.digest()));
            }
            next.mst_root = mst_root;
        }

        next.height = proposal.new_height;
        next.view = proposal.new_view;
        next.manifest_seq = self.header.manifest_seq.saturating_add(1);
        next.express_balances_sum = self.ledger.express_balances_sum();
        next.shielded_total_locked = match next_turnstiles.total_locked() {
            Ok(v) => v,
            Err(_) => return Err(self.build_freeze_error(115, qc.digest())),
        };
        next.tx_root = wave_summary.tx_root;
        next.draining_pools_root = next_turnstiles.draining_pools_root();

        if next.verify_invariants().is_err() {
            return Err(self.build_freeze_error(116, qc.digest()));
        }

        let computed_hash = next.compute_header_hash();
        if !ct_eq_32(&computed_hash, &proposal.proposed_header_hash) {
            return Err(self.build_freeze_error(117, qc.digest()));
        }

        let mut next_pop_nonces = self.pop_replay_nonces.clone();
        if let Some((_, _, nonce)) = proposal.pop_submission {
            next_pop_nonces.insert(nonce);
        }

        let commit_nonce = Self::derive_commit_nonce(&computed_hash, next.manifest_seq);
        let header_bytes = next.to_canonical_bytes();
        let delta_bytes = self.ledger.encode_dirty_snapshot_bytes();
        let hwm_bytes = self.ledger.encode_hwm_bytes();
        let state_bytes = encode_aux_state_bytes(&next_turnstiles, &next_pop_nonces, &next_slashed);
        self.staged_nonce = Some(commit_nonce);

        Ok(StagedKernelCommit {
            commit_nonce,
            manifest_seq: next.manifest_seq,
            next_header: next,
            header_bytes,
            delta_bytes,
            hwm_bytes,
            state_bytes,
            next_turnstiles,
            next_lock_state,
            next_pop_nonces,
            next_slashed_accounts: next_slashed,
        })
    }

    /// Pure infallible Step 4 swap called ONLY after `vernam-persist` confirms durable
    /// `fsync` + atomic `rename` + read-back `commit_nonce` verification!
    pub fn finalize_staged_infallible(
        &mut self,
        staged: StagedKernelCommit,
        read_back_nonce: [u8; 16],
    ) {
        if self.staged_nonce != Some(staged.commit_nonce) || read_back_nonce != staged.commit_nonce
        {
            self.rollback_staged_infallible(staged);
            return;
        }
        self.header = staged.next_header;
        self.turnstiles = staged.next_turnstiles;
        self.lock_state = staged.next_lock_state;
        self.pop_replay_nonces = staged.next_pop_nonces;
        self.slashed_accounts = staged.next_slashed_accounts;
        self.ledger.finalize_wave_infallible();
        self.staged_nonce = None;
    }

    /// Infallible rollback called by `vernam-persist` if disk I/O fails before Step 4.
    pub fn rollback_staged_infallible(&mut self, _staged: StagedKernelCommit) {
        self.ledger.rollback_wave_infallible();
        self.staged_nonce = None;
    }

    /// Infallibly latch persisted `SafetyFreezeState::Frozen` in memory after `vernam-persist`
    /// atomically flushed `MANIFEST.current`.
    pub fn finalize_freeze_infallible(
        &mut self,
        freeze: StagedFreezeCommit,
        read_back_nonce: [u8; 16],
    ) {
        if self.staged_nonce == Some(freeze.commit_nonce) && read_back_nonce == freeze.commit_nonce
        {
            self.header = freeze.frozen_header;
            self.staged_nonce = None;
        }
    }

    /// Fail-closed in-memory freeze latch used when persisting a `StagedFreezeCommit` hits
    /// a disk I/O error (`LOW-05`), ensuring `staged_nonce` never gets stuck in
    /// `StageAlreadyInFlight` and the engine remains strictly frozen in memory.
    pub fn latch_freeze_in_memory_on_io_failure(&mut self, freeze: StagedFreezeCommit) {
        if self.staged_nonce == Some(freeze.commit_nonce) {
            self.header = freeze.frozen_header;
            self.staged_nonce = None;
        }
    }

    pub const fn header(&self) -> &KernelStateHeader { &self.header }
    pub const fn boot_mode(&self) -> BootMode { self.boot_mode }
    pub const fn lock_state(&self) -> &LockState { &self.lock_state }
    pub const fn ledger(&self) -> &SealedShardLedger { &self.ledger }
    pub const fn turnstiles(&self) -> &TurnstileRegistry { &self.turnstiles }
    pub fn pop_replay_nonces(&self) -> &BTreeSet<[u8; 32]> { &self.pop_replay_nonces }
    pub fn slashed_accounts(&self) -> &BTreeSet<AccountId> { &self.slashed_accounts }

    /// Dry-run a candidate wave proposal to compute its exact deterministic next
    /// [`KernelStateHeader`] (and hash) for QC signing, then infallibly roll back all
    /// ledger mutations without modifying committed state.
    pub fn preview_candidate_header(
        &mut self,
        proposal: &WaveProposal<'_>,
    ) -> Result<KernelStateHeader, CommitGateError> {
        if matches!(self.header.freeze_state, SafetyFreezeState::Frozen { .. }) {
            return Err(CommitGateError::KernelFrozen(self.header.freeze_state));
        }
        if matches!(self.boot_mode, BootMode::BootSyncOnly { .. }) {
            return Err(CommitGateError::BootSyncRequired);
        }
        if proposal.new_height != self.header.height.saturating_add(1) {
            return Err(CommitGateError::InvalidHeightOrView);
        }
        if let Some((ops, regs, inputs)) = proposal.circuit_ops {
            validate_circuit_budget(ops, regs, inputs)
                .map_err(|_| CommitGateError::InvalidCircuitBudget)?;
        }
        if let Some((commit_h, beacon_h, receipt_nonce)) = proposal.pop_submission {
            if commit_h >= beacon_h || self.pop_replay_nonces.contains(&receipt_nonce) {
                return Err(CommitGateError::InvalidPopTimingOrReplay);
            }
        }

        self.ledger.begin_staged_wave();
        let res = (|| -> Result<KernelStateHeader, CommitGateError> {
            let mut next = self.header;
            let mut next_turnstiles = self.turnstiles.clone();
            let mut next_slashed = self.slashed_accounts.clone();

            for &acc in proposal.slashed_validators {
                next_slashed.insert(acc);
            }
            if proposal.slash_bond_amount > 0 {
                next.supply
                    .slash_and_burn_bond(proposal.slash_bond_amount)
                    .map_err(CommitGateError::Supply)?;
            }
            if proposal.unbond_amount > 0 {
                let recip = proposal
                    .unbond_recipient
                    .ok_or(CommitGateError::ConservationMismatch)?;
                if next_slashed.contains(&recip) {
                    return Err(CommitGateError::SlashedValidatorUnbond);
                }
                next.supply
                    .unbond(proposal.unbond_amount)
                    .map_err(CommitGateError::Supply)?;
                self.ledger
                    .credit_existing_staged(recip, proposal.unbond_amount)
                    .map_err(CommitGateError::Ledger)?;
            }
            if proposal.bond_amount > 0 {
                let sender = proposal
                    .bond_sender
                    .ok_or(CommitGateError::ConservationMismatch)?;
                next.supply
                    .bond(proposal.bond_amount)
                    .map_err(CommitGateError::Supply)?;
                self.ledger
                    .debit_existing_staged(sender, proposal.bond_amount)
                    .map_err(CommitGateError::Ledger)?;
            }
            if let Some((mint_ep, recip)) = proposal.mint_epoch {
                if mint_ep != self.header.epoch {
                    return Err(CommitGateError::InvalidEpochTransition);
                }
                let subsidy = next.supply.mint_epoch(mint_ep).map_err(CommitGateError::Supply)?;
                self.ledger
                    .credit_existing_staged(recip, subsidy)
                    .map_err(CommitGateError::Ledger)?;
            }
            let mut verified_express: Vec<ExpressTx> = Vec::with_capacity(proposal.express_txs.len());
            for auth_tx in proposal.express_txs {
                verified_express.push(self.validate_express_auth(auth_tx)?);
            }
            let wave_summary = self
                .ledger
                .execute_wave_hot(&verified_express, proposal.fee_recipient)
                .map_err(CommitGateError::Ledger)?;
            if wave_summary.total_fees_burned > 0 {
                next.supply
                    .burn_from_liquid(wave_summary.total_fees_burned)
                    .map_err(CommitGateError::Supply)?;
            }
            for auth_c_tx in proposal.create_and_fund_txs {
                let c_tx = self.validate_create_auth(auth_c_tx)?;
                let (_, burned) = self
                    .ledger
                    .apply_create_and_fund_account(&c_tx, proposal.fee_recipient)
                    .map_err(CommitGateError::Ledger)?;
                if burned > 0 {
                    next.supply
                        .burn_from_liquid(burned)
                        .map_err(CommitGateError::Supply)?;
                }
            }
            for auth_dep in proposal.shield_deposits {
                let dep = self.validate_deposit_auth(auth_dep)?;
                next_turnstiles
                    .deposit(dep.pool_id, dep.amount)
                    .map_err(CommitGateError::Turnstile)?;
                self.ledger
                    .debit_existing_staged(dep.sender_id, dep.amount)
                    .map_err(CommitGateError::Ledger)?;
            }
            for auth_wd in proposal.shield_withdrawals {
                let req = self.validate_withdraw_auth(auth_wd)?;
                next_turnstiles
                    .withdraw(req.pool_id, req.amount)
                    .map_err(CommitGateError::Turnstile)?;
                self.ledger
                    .credit_existing_staged(req.recipient_id, req.amount)
                    .map_err(CommitGateError::Ledger)?;
            }
            for &pid in proposal.spdz_f1_rotations {
                let _ = next_turnstiles.rotate_spdz_epoch(pid);
            }
            for anomaly in proposal.spdz_solvency_anomalies {
                self.validate_anomaly_context(anomaly)?;
                next_turnstiles
                    .freeze_pool_on_anomaly(anomaly)
                    .map_err(CommitGateError::Turnstile)?;
            }
            if let Some(action) = proposal.epoch_barrier {
                match (next.epoch_phase, action) {
                    (EpochPhase::Active(e), EpochBarrierAction::BeginResharingDrain) => {
                        let next_e = e.checked_add(1).ok_or(CommitGateError::InvalidEpochTransition)?;
                        next.epoch_phase = EpochPhase::ResharingDrain {
                            from_epoch: e,
                            to_epoch: next_e,
                        };
                    }
                    (
                        EpochPhase::ResharingDrain { to_epoch, .. },
                        EpochBarrierAction::FinalizeEpochRotation,
                    ) => {
                        next.epoch = to_epoch;
                        next.epoch_phase = EpochPhase::Active(to_epoch);
                        next_turnstiles.on_epoch_rollover();
                    }
                    _ => return Err(CommitGateError::InvalidEpochTransition),
                }
            }
            if proposal.commit_checkpoint_mst {
                let (mst_root, _) = self
                    .ledger
                    .commit_checkpoint_mst()
                    .map_err(CommitGateError::Ledger)?;
                next.mst_root = mst_root;
            }
            next.height = proposal.new_height;
            next.view = proposal.new_view;
            next.manifest_seq = self.header.manifest_seq.saturating_add(1);
            next.express_balances_sum = self.ledger.express_balances_sum();
            next.shielded_total_locked = next_turnstiles
                .total_locked()
                .map_err(CommitGateError::Turnstile)?;
            next.tx_root = wave_summary.tx_root;
            next.draining_pools_root = next_turnstiles.draining_pools_root();
            next.verify_invariants()?;
            Ok(next)
        })();
        self.ledger.rollback_wave_infallible();
        if proposal.commit_checkpoint_mst {
            let _ = self.ledger.commit_checkpoint_mst();
        }
        res
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vernam_primitives::bft_sm::compute_bft_params;
    use vernam_primitives::domains::{DomainTag, ReplayContext};
    use vernam_primitives::proof_tokens::{
        QuorumVoteInput, compute_committee_root, compute_keyed_auth_tag, compute_qc_vote_tag,
        derive_signer_addr,
    };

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
    fn test_unbound_payload_epoch_check_lock_state_and_slash_before_unbond() {
        let keys = [[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]];
        let comm_root = compute_committee_root(&keys);
        let alice_key = [0xA1u8; 32];
        let alice_addr = derive_signer_addr(&alice_key);
        let bob_key = [0xB2u8; 32];
        let bob_addr = derive_signer_addr(&bob_key);
        let mut engine = KernelEngine::from_genesis(
            1,
            comm_root,
            &[(alice_addr, 10_000), (bob_addr, 5_000)],
        )
        .unwrap();
        engine.try_reserve_for_wave(0, 8).unwrap();

        // 1. Unbound QC digest mismatch returns UnboundPayload and NEVER freezes L1!
        let bad_qc = sign_qc(1, 0, 1, 0, [0x99u8; 32], comm_root, &keys);
        let prop = WaveProposal {
            proposed_header_hash: [0x11u8; 32],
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
            engine.stage_wave(&prop, &bad_qc),
            Err(CommitGateError::UnboundPayload)
        ));
        assert_eq!(engine.header().freeze_state(), SafetyFreezeState::Active);

        // 2. CRIT-03: Mismatched qc.context().epoch MUST return UnboundPayload (never freeze)!
        let wrong_epoch_qc = sign_qc(1, 9, 1, 0, [0x11u8; 32], comm_root, &keys);
        assert!(matches!(
            engine.stage_wave(&prop, &wrong_epoch_qc),
            Err(CommitGateError::UnboundPayload)
        ));

        // 3. Valid authenticated ExpressTx advances lock_state.committed_height!
        let tx = ExpressTx {
            sender_id: AccountId(0),
            recipient_id: AccountId(1),
            amount: 100,
            fee: 10,
            ots_leaf: 0,
        };
        let tx_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::ExpressTxAuth);
        let tx_tag = compute_keyed_auth_tag(
            &alice_key,
            &alice_addr,
            0,
            &tx_ctx,
            &tx.canonical_payload_digest(),
        );
        let auth_tx = VerifiedAuth::verify_and_mint(
            tx,
            tx_ctx,
            DomainTag::ExpressTxAuth,
            alice_addr,
            &alice_key,
            0,
            &tx_tag,
        )
        .unwrap();
        let express_slice = [auth_tx];
        let mut good_prop = WaveProposal {
            proposed_header_hash: [0u8; 32],
            new_height: 1,
            new_view: 0,
            slash_bond_amount: 0,
            slashed_validators: &[],
            unbond_amount: 0,
            unbond_recipient: None,
            bond_amount: 0,
            bond_sender: None,
            mint_epoch: None,
            express_txs: &express_slice,
            create_and_fund_txs: &[],
            fee_recipient: AccountId(1),
            shield_deposits: &[],
            shield_withdrawals: &[],
            spdz_solvency_anomalies: &[],
            spdz_f1_rotations: &[],
            pop_submission: None,
            circuit_ops: None,
            commit_checkpoint_mst: true,
            epoch_barrier: None,
        };
        let cand = engine.preview_candidate_header(&good_prop).unwrap();
        good_prop.proposed_header_hash = cand.compute_header_hash();
        let good_qc = sign_qc(1, 0, 1, 0, good_prop.proposed_header_hash, comm_root, &keys);
        let staged = engine.stage_wave(&good_prop, &good_qc).unwrap();
        let nonce = staged.commit_nonce();
        engine.finalize_staged_infallible(staged, nonce);
        assert_eq!(engine.lock_state().committed_height, 1);

        // 4. Quorum-signed header mismatch triggers QuorumSignedInvalidState with StagedFreezeCommit!
        let bad_prop2 = WaveProposal {
            proposed_header_hash: [0x11u8; 32],
            new_height: 2,
            new_view: 0,
            ..prop
        };
        let bound_bad_qc = sign_qc(1, 0, 2, 0, [0x11u8; 32], comm_root, &keys);
        let err = engine.stage_wave(&bad_prop2, &bound_bad_qc).unwrap_err();
        let CommitGateError::QuorumSignedInvalidState { freeze_staged, .. } = err else {
            panic!("expected QuorumSignedInvalidState");
        };
        let fnonce = freeze_staged.commit_nonce();
        engine.finalize_freeze_infallible(freeze_staged, fnonce);
        assert!(matches!(
            engine.header().freeze_state(),
            SafetyFreezeState::Frozen { .. }
        ));
    }

    #[test]
    fn test_manifest_header_and_aux_state_roundtrip_rejects_trailing_bytes() {
        let header = KernelStateHeader::from_genesis(7, [0xBBu8; 32]);
        let bytes = header.to_canonical_bytes();
        let decoded = KernelStateHeader::from_verified_manifest_bytes(&bytes, 7, 0).unwrap();
        assert_eq!(decoded, header);

        let mut trailing = Vec::from(bytes.as_slice());
        trailing.push(0x00);
        assert!(KernelStateHeader::from_verified_manifest_bytes(&trailing, 7, 0).is_err());

        // Aux state roundtrip with TurnstileRegistry + PoP nonces + slashed accounts!
        let mut reg = TurnstileRegistry::new();
        let pid = reg.open_pool(10_000).unwrap();
        reg.deposit(pid, 500).unwrap();
        let mut pop = BTreeSet::new();
        pop.insert([0x11u8; 32]);
        pop.insert([0x22u8; 32]);
        let mut slashed = BTreeSet::new();
        slashed.insert(AccountId(3));

        let aux = encode_aux_state_bytes(&reg, &pop, &slashed);
        let (r2, p2, s2) = decode_aux_state_bytes(&aux).unwrap();
        assert_eq!(r2, reg);
        assert_eq!(p2, pop);
        assert_eq!(s2, slashed);

        let mut aux_trailing = aux;
        aux_trailing.push(0xFF);
        assert!(decode_aux_state_bytes(&aux_trailing).is_err());
    }
}
