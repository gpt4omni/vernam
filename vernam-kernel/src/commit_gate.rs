//! Ring 2 `KernelCommitGate`: sealed `KernelStateHeader` (committing full `wave_ops_root` +
//! `aux_state_root`), 10 atomic invariants, canonical `Slash -> Unbond -> Transfers -> EpochBarrier`
//! order, `qc.digest()` + `epoch` + `shard_id` + `LockState` binding, asymmetric authenticated
//! transactions with OTS-leaf & withdrawal-nullifier anti-replay (`CRIT-01`, `CRIT-02`),
//! catch-up boot sync (`HIGH-01`, `HIGH-05`), non-freezing local capacity errors (`HIGH-04`),
//! wave-gated shielded pool creation (`MED-02`), and infallible Step 4 swap (`LOW-01`).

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

/// Exact canonical byte length of a serialized [`KernelStateHeader`] (`287 + 32 = 319` bytes,
/// including `aux_state_root` committing active pools, draining pools, PoP nonces, slashed
/// validators, and spent shielded withdrawal nullifiers) (`CRIT-02`).
pub const KERNEL_HEADER_BYTES: usize = 319;

const KERNEL_AUX_STATE_MAGIC: [u8; 8] = *b"VRNMKST2";

/// Authenticated shielded pool deposit payload bound inside [`VerifiedAuth<ShieldDepositTx>`].
///
/// Binds an explicit `ots_leaf` burned in `SealedShardLedger`'s OTS sliding window (`CRIT-01`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ShieldDepositTx {
    pub pool_id: ShieldedPoolId,
    pub sender_id: AccountId,
    pub amount: u64,
    pub ots_leaf: u64,
}

impl CanonicalAuthPayload for ShieldDepositTx {
    fn canonical_payload_digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-SHIELD-DEPOSIT-V2");
        h.update(&self.pool_id.0.to_le_bytes());
        h.update(&self.sender_id.0.to_le_bytes());
        h.update(&self.amount.to_le_bytes());
        h.update(&self.ots_leaf.to_le_bytes());
        h.finalize()
    }
}

/// Authenticated shielded pool withdrawal payload bound inside [`VerifiedAuth<ShieldWithdrawTx>`].
///
/// Binds BOTH an explicit `ots_leaf` burned in `SealedShardLedger`'s OTS sliding window AND a
/// unique persistent `withdraw_nullifier` recorded in `state_<s>.bin` (`CRIT-01`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ShieldWithdrawTx {
    pub pool_id: ShieldedPoolId,
    pub recipient_id: AccountId,
    pub amount: u64,
    pub ots_leaf: u64,
    pub withdraw_nullifier: [u8; 32],
}

impl CanonicalAuthPayload for ShieldWithdrawTx {
    fn canonical_payload_digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-SHIELD-WITHDRAW-V2");
        h.update(&self.pool_id.0.to_le_bytes());
        h.update(&self.recipient_id.0.to_le_bytes());
        h.update(&self.amount.to_le_bytes());
        h.update(&self.ots_leaf.to_le_bytes());
        h.update(&self.withdraw_nullifier);
        h.finalize()
    }
}

/// Dual-authenticated shielded pool withdrawal requiring BOTH recipient [`VerifiedAuth`]
/// AND active-committee [`VerifiedQuorumCert<PhaseShieldWithdraw>`] bound to the exact
/// `target_height`, `epoch`, `pool_id`, and `canonical_payload_digest()` (`CRIT-01`).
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

/// Node boot mode enforcing the Sybil-proof, deadlock-free Boot Catch-Up Barrier
/// (`CRIT-R2-04`, `HIGH-01`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BootMode {
    Active,
    BootSyncOnly {
        boot_nonce: [u8; 32],
        observed_peer_tip: Option<(u64, [u8; 32])>,
    },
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
    aux_state_root: [u8; 32],
    active_committee_root: [u8; 32],
}

/// Compute the canonical SHA3-256 commitment over serialized kernel auxiliary state bytes
/// (`TurnstileRegistry`, `pop_replay_nonces`, `slashed_accounts`, `spent_shield_nullifiers`)
/// (`CRIT-02`).
pub fn compute_aux_state_root(aux_bytes: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-AUX-STATE-ROOT-V1");
    h.update(aux_bytes);
    h.finalize()
}

/// Compute the complete canonical SHA3-256 commitment over ALL fields of [`WaveProposal`]
/// (`CRIT-02`), eliminating post-QC payload substitution on both checkpoint and micro-waves.
pub fn compute_wave_ops_root(proposal: &WaveProposal<'_>) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-WAVE-OPS-ROOT-V2");
    h.update(&proposal.new_height.to_le_bytes());
    h.update(&proposal.new_view.to_le_bytes());
    h.update(&proposal.slash_bond_amount.to_le_bytes());
    h.update(&(proposal.slashed_validators.len() as u64).to_le_bytes());
    for acc in proposal.slashed_validators {
        h.update(&acc.0.to_le_bytes());
    }
    h.update(&proposal.unbond_amount.to_le_bytes());
    match proposal.unbond_recipient {
        None => h.update(&[0u8]),
        Some(acc) => {
            h.update(&[1u8]);
            h.update(&acc.0.to_le_bytes());
        }
    }
    h.update(&proposal.bond_amount.to_le_bytes());
    match proposal.bond_sender {
        None => h.update(&[0u8]),
        Some(acc) => {
            h.update(&[1u8]);
            h.update(&acc.0.to_le_bytes());
        }
    }
    match proposal.mint_epoch {
        None => h.update(&[0u8]),
        Some((ep, acc)) => {
            h.update(&[1u8]);
            h.update(&ep.to_le_bytes());
            h.update(&acc.0.to_le_bytes());
        }
    }
    h.update(&proposal.fee_recipient.0.to_le_bytes());

    h.update(&(proposal.express_txs.len() as u64).to_le_bytes());
    for auth in proposal.express_txs {
        h.update(&auth.payload_digest());
        h.update(&auth.signer_addr());
        h.update(&auth.ots_leaf().to_le_bytes());
    }

    h.update(&(proposal.create_and_fund_txs.len() as u64).to_le_bytes());
    for auth in proposal.create_and_fund_txs {
        h.update(&auth.payload_digest());
        h.update(&auth.signer_addr());
        h.update(&auth.ots_leaf().to_le_bytes());
    }

    h.update(&(proposal.open_pools.len() as u64).to_le_bytes());
    for cap in proposal.open_pools {
        h.update(&cap.to_le_bytes());
    }

    h.update(&(proposal.shield_deposits.len() as u64).to_le_bytes());
    for auth in proposal.shield_deposits {
        h.update(&auth.payload_digest());
        h.update(&auth.signer_addr());
        h.update(&auth.ots_leaf().to_le_bytes());
    }

    h.update(&(proposal.shield_withdrawals.len() as u64).to_le_bytes());
    for wd in proposal.shield_withdrawals {
        h.update(&wd.auth.payload_digest());
        h.update(&wd.auth.signer_addr());
        h.update(&wd.auth.ots_leaf().to_le_bytes());
        h.update(&wd.withdraw_qc.digest());
        h.update(&wd.withdraw_qc.height().to_le_bytes());
        h.update(&wd.withdraw_qc.view().to_le_bytes());
    }

    h.update(&(proposal.spdz_solvency_anomalies.len() as u64).to_le_bytes());
    for anomaly in proposal.spdz_solvency_anomalies {
        h.update(&anomaly.transcript_digest());
    }

    h.update(&(proposal.spdz_f1_rotations.len() as u64).to_le_bytes());
    for pid in proposal.spdz_f1_rotations {
        h.update(&pid.0.to_le_bytes());
    }

    match proposal.pop_submission {
        None => h.update(&[0u8]),
        Some((commit_h, beacon_h, nonce)) => {
            h.update(&[1u8]);
            h.update(&commit_h.to_le_bytes());
            h.update(&beacon_h.to_le_bytes());
            h.update(&nonce);
        }
    }

    match proposal.circuit_ops {
        None => h.update(&[0u8]),
        Some((ops, regs, inputs)) => {
            h.update(&[1u8]);
            h.update(&(regs as u64).to_le_bytes());
            h.update(&(inputs as u64).to_le_bytes());
            h.update(&(ops.len() as u64).to_le_bytes());
            for op in ops {
                match *op {
                    KernelCircuitOpKind::LoadState => h.update(&[0u8]),
                    KernelCircuitOpKind::StoreState => h.update(&[1u8]),
                    KernelCircuitOpKind::LoadInput => h.update(&[2u8]),
                    KernelCircuitOpKind::LoadConst => h.update(&[3u8]),
                    KernelCircuitOpKind::Add => h.update(&[4u8]),
                    KernelCircuitOpKind::Sub => h.update(&[5u8]),
                    KernelCircuitOpKind::MulConst => h.update(&[6u8]),
                    KernelCircuitOpKind::Mul => h.update(&[7u8]),
                    KernelCircuitOpKind::Square => h.update(&[8u8]),
                    KernelCircuitOpKind::Mux => h.update(&[9u8]),
                    KernelCircuitOpKind::AssertZero => h.update(&[10u8]),
                    KernelCircuitOpKind::AssertBool => h.update(&[11u8]),
                    KernelCircuitOpKind::AssertRangeBits { bit_width } => {
                        h.update(&[12u8, bit_width]);
                    }
                    KernelCircuitOpKind::RevealOutput => h.update(&[13u8]),
                }
            }
        }
    }

    h.update(&[u8::from(proposal.commit_checkpoint_mst)]);
    let barrier_tag: u8 = match proposal.epoch_barrier {
        None => 0,
        Some(EpochBarrierAction::BeginResharingDrain) => 1,
        Some(EpochBarrierAction::FinalizeEpochRotation) => 2,
    };
    h.update(&[barrier_tag]);
    h.finalize()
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
        let empty_turnstiles = TurnstileRegistry::new();
        let draining_pools_root = empty_turnstiles.draining_pools_root();
        let empty_pop = BTreeSet::new();
        let empty_slashed = BTreeSet::new();
        let empty_nulls = BTreeSet::new();
        let aux_bytes = encode_aux_state_bytes(
            &empty_turnstiles,
            &empty_pop,
            &empty_slashed,
            &empty_nulls,
        );
        let aux_state_root = compute_aux_state_root(&aux_bytes);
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
            aux_state_root,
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
            EpochPhase::ResharingDrain {
                from_epoch,
                to_epoch,
            } if from_epoch == self.epoch && to_epoch == self.epoch.saturating_add(1) => {}
            _ => return Err(CommitGateError::InvalidEpochTransition),
        }
        Ok(())
    }

    /// Deterministic SHA3-256 header commitment digest bound into `VerifiedQuorumCert`.
    pub fn compute_header_hash(&self) -> [u8; 32] {
        let bytes = self.to_canonical_bytes();
        let mut h = Sha3_256::new();
        h.update(b"VRNM-KERNEL-HEADER-V2");
        h.update(&bytes);
        h.finalize()
    }

    /// Fixed-width 319-byte canonical little-endian serialization (0 trailing bytes).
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
        put(&self.aux_state_root);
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
        let aux_state_root = rd_32(&mut o);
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
            aux_state_root,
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
    pub const fn aux_state_root(&self) -> [u8; 32] { self.aux_state_root }
    pub const fn active_committee_root(&self) -> [u8; 32] { self.active_committee_root }
}

/// Errors produced by [`KernelEngine`].
#[derive(Debug)]
pub enum CommitGateError {
    KernelFrozen(SafetyFreezeState),
    BootSyncRequired,
    StageAlreadyInFlight,
    /// `qc.digest() != proposed_header_hash` or context mismatch: NEVER freezes L1.
    UnboundPayload,
    /// Local pre-reserved undo or slot capacity was insufficient: retryable after calling
    /// `try_reserve_for_wave`, NEVER freezes an honest node (`HIGH-04`).
    LocalCapacityExhausted,
    /// Quorum-signed proposal violated a deterministic L1 invariant: `vernam-persist` MUST
    /// atomically persist `freeze_staged` to `MANIFEST.current` BEFORE returning `Err`.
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
    DuplicateShieldNullifier,
}

fn header_tag_16(digest: &[u8; 32]) -> [u8; 16] {
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&digest[..16]);
    tag
}

/// Canonical encoding of persistent kernel auxiliary state (`TurnstileRegistry`,
/// `pop_replay_nonces`, `slashed_accounts`, `spent_shield_nullifiers`) for `state_<s>.bin`
/// (`CRIT-01`, `CRIT-02`).
pub fn encode_aux_state_bytes(
    turnstiles: &TurnstileRegistry,
    pop_replay_nonces: &BTreeSet<[u8; 32]>,
    slashed_accounts: &BTreeSet<AccountId>,
    spent_shield_nullifiers: &BTreeSet<[u8; 32]>,
) -> Vec<u8> {
    let t_bytes = turnstiles.encode_canonical_bytes();
    let cap = 8
        + 4
        + t_bytes.len()
        + 4
        + pop_replay_nonces.len() * 32
        + 4
        + slashed_accounts.len() * 4
        + 4
        + spent_shield_nullifiers.len() * 32;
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
    out.extend_from_slice(&(spent_shield_nullifiers.len() as u32).to_le_bytes());
    for nullifier in spent_shield_nullifiers {
        out.extend_from_slice(nullifier);
    }
    out
}

/// Decoded kernel auxiliary state tuple from `state_<s>.bin`.
pub type DecodedAuxState = (
    TurnstileRegistry,
    BTreeSet<[u8; 32]>,
    BTreeSet<AccountId>,
    BTreeSet<[u8; 32]>,
);

/// Strictly decode and re-verify persisted kernel auxiliary state (`state_<s>.bin`)
/// (`CRIT-01`, `CRIT-02`).
///
/// Rejects wrong magic, truncated buffers, unsorted/duplicate replay nonces, slashed IDs,
/// or spent shield nullifiers, corrupt turnstile entries, and trailing bytes.
pub fn decode_aux_state_bytes(bytes: &[u8]) -> Result<DecodedAuxState, CommitGateError> {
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
    if bytes.len() - off < slash_bytes {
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

    if bytes.len() - off < 4 {
        return Err(CommitGateError::CorruptAuxState);
    }
    let null_count = u32::from_le_bytes([
        bytes[off],
        bytes[off + 1],
        bytes[off + 2],
        bytes[off + 3],
    ]) as usize;
    off += 4;
    let null_bytes = null_count
        .checked_mul(32)
        .ok_or(CommitGateError::CorruptAuxState)?;
    if bytes.len() - off != null_bytes {
        return Err(CommitGateError::CorruptAuxState);
    }
    let mut spent_shield_nullifiers = BTreeSet::new();
    let mut prev_null: Option<[u8; 32]> = None;
    for _ in 0..null_count {
        let mut nullifier = [0u8; 32];
        nullifier.copy_from_slice(&bytes[off..off + 32]);
        off += 32;
        if let Some(prev) = prev_null {
            if nullifier <= prev {
                return Err(CommitGateError::CorruptAuxState);
            }
        }
        prev_null = Some(nullifier);
        spent_shield_nullifiers.insert(nullifier);
    }

    Ok((
        turnstiles,
        pop_replay_nonces,
        slashed_accounts,
        spent_shield_nullifiers,
    ))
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
    next_spent_shield_nullifiers: BTreeSet<[u8; 32]>,
    is_catchup: bool,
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
/// All Express transfers, account creations, shielded pool openings (`MED-02`), shielded
/// deposits, and shielded withdrawals are atomically committed into `tx_root` and
/// `aux_state_root` (`CRIT-01`, `CRIT-02`).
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
    /// Supply caps for brand-new active shielded pools opened atomically inside this wave
    /// (`MED-02`, replacing unauthenticated in-memory `open_shielded_pool`).
    pub open_pools: &'a [u64],
    pub shield_deposits: &'a [VerifiedAuth<ShieldDepositTx>],
    pub shield_withdrawals: &'a [AuthenticatedShieldWithdraw],
    pub spdz_solvency_anomalies: &'a [TurnstileSolvencyAnomaly],
    pub spdz_f1_rotations: &'a [ShieldedPoolId],
    pub pop_submission: Option<(u64, u64, [u8; 32])>,
    pub circuit_ops: Option<(&'a [KernelCircuitOpKind], usize, usize)>,
    pub commit_checkpoint_mst: bool,
    pub epoch_barrier: Option<EpochBarrierAction>,
}

impl WaveProposal<'_> {
    /// Exact `(extra_accounts, total_ops)` reservation required for [`KernelEngine::try_reserve_for_wave`]
    /// covering ALL wave operations so valid blocks never hit `LocalCapacityExhausted` (`HIGH-04`).
    pub fn required_reservation(&self) -> (usize, usize) {
        let extra_accounts = self.create_and_fund_txs.len();
        let total_ops = self
            .express_txs
            .len()
            .saturating_add(self.create_and_fund_txs.len())
            .saturating_add(self.shield_deposits.len())
            .saturating_add(self.shield_withdrawals.len())
            .saturating_add(usize::from(self.unbond_amount > 0))
            .saturating_add(usize::from(self.bond_amount > 0))
            .saturating_add(usize::from(self.mint_epoch.is_some()));
        (extra_accounts, total_ops)
    }
}

/// Core Ring 2 microkernel engine privately owned by `vernam-persist::DurableKernel`.
pub struct KernelEngine {
    header: KernelStateHeader,
    ledger: SealedShardLedger,
    turnstiles: TurnstileRegistry,
    lock_state: LockState,
    boot_mode: BootMode,
    staged_nonce: Option<[u8; 16]>,
    staged_mst_checkpointed: bool,
    pop_replay_nonces: BTreeSet<[u8; 32]>,
    slashed_accounts: BTreeSet<AccountId>,
    spent_shield_nullifiers: BTreeSet<[u8; 32]>,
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
        let mut ledger = SealedShardLedger::new(initial_accounts.len().max(16))
            .map_err(CommitGateError::Ledger)?;
        let mut total_init = 0u64;
        for &(addr, bal) in initial_accounts {
            ledger
                .register_account(addr, bal)
                .map_err(CommitGateError::Ledger)?;
            total_init = total_init
                .checked_add(bal)
                .ok_or(CommitGateError::Supply(SupplyError::ArithmeticOverflow))?;
        }
        let (mst_root, mst_sum) = ledger
            .commit_checkpoint_mst()
            .map_err(CommitGateError::Ledger)?;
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
            staged_mst_checkpointed: false,
            pop_replay_nonces: BTreeSet::new(),
            slashed_accounts: BTreeSet::new(),
            spent_shield_nullifiers: BTreeSet::new(),
        })
    }

    /// Restore a kernel from verified persisted header, ledger, turnstiles, PoP replay nonces,
    /// slashed validator set, and spent shield withdrawal nullifiers (`CRIT-01`, `CRIT-02`,
    /// `CRIT-R2-04`).
    ///
    /// Strictly verifies:
    /// - `header.verify_invariants()`
    /// - `ledger.express_balances_sum() == header.express_balances_sum`
    /// - `turnstiles.total_locked() == header.shielded_total_locked`
    /// - `ct_eq_32(&turnstiles.draining_pools_root(), &header.draining_pools_root)`
    /// - `ct_eq_32(&compute_aux_state_root(&aux_bytes), &header.aux_state_root)` (`CRIT-02`)
    pub fn from_verified_boot_state(
        header: KernelStateHeader,
        ledger: SealedShardLedger,
        turnstiles: TurnstileRegistry,
        pop_replay_nonces: BTreeSet<[u8; 32]>,
        slashed_accounts: BTreeSet<AccountId>,
        spent_shield_nullifiers: BTreeSet<[u8; 32]>,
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
        let aux_bytes = encode_aux_state_bytes(
            &turnstiles,
            &pop_replay_nonces,
            &slashed_accounts,
            &spent_shield_nullifiers,
        );
        let computed_aux_root = compute_aux_state_root(&aux_bytes);
        if !ct_eq_32(&computed_aux_root, &header.aux_state_root) {
            return Err(CommitGateError::CorruptAuxState);
        }
        let boot_mode = if header.height == 0 && header.manifest_seq == 0 {
            BootMode::Active
        } else {
            BootMode::BootSyncOnly {
                boot_nonce,
                observed_peer_tip: None,
            }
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
            staged_mst_checkpointed: false,
            pop_replay_nonces,
            slashed_accounts,
            spent_shield_nullifiers,
        })
    }

    /// Encode current auxiliary state (`TurnstileRegistry`, `pop_replay_nonces`,
    /// `slashed_accounts`, `spent_shield_nullifiers`) for durable manifest persistence.
    pub fn encode_aux_state_bytes(&self) -> Vec<u8> {
        encode_aux_state_bytes(
            &self.turnstiles,
            &self.pop_replay_nonces,
            &self.slashed_accounts,
            &self.spent_shield_nullifiers,
        )
    }

    /// Complete or anchor the Boot Catch-Up Barrier (`CRIT-R2-04`, `HIGH-01`, `HIGH-05`) using
    /// `>= f + 1` (active rejoin) or `>= 2f + 1` (coordinated total-network restart) fresh-nonce
    /// active-committee acks strictly bound to `(chain_id, shard_id, boot_nonce, committee_root)`.
    ///
    /// - If `peer_tip_height <= self.header.height`: verifies `peer_tip_qc_hash` against local
    ///   header hash when at equal height and transitions to `BootMode::Active`.
    /// - If `peer_tip_height > self.header.height`: records `observed_peer_tip` so subsequent
    ///   `stage_catchup_wave` commits advance height to `peer_tip_height` and automatically exit
    ///   `BootSyncOnly` upon matching `peer_tip_qc_hash` (`HIGH-01`), returning `BootSyncRequired`
    ///   until catch-up finishes.
    pub fn complete_boot_sync_with_acks(
        &mut self,
        acks: &[BootStatusAck],
        params: BftParams,
        mode: BootQuorumMode,
    ) -> Result<u64, CommitGateError> {
        let BootMode::BootSyncOnly { boot_nonce, .. } = self.boot_mode else {
            return Ok(self.header.height);
        };
        let verified_tip = verify_boot_ack_quorum(
            acks,
            params,
            mode,
            self.header.chain_id,
            self.header.shard_id,
            &boot_nonce,
            &self.header.active_committee_root,
        )
        .map_err(CommitGateError::ProofToken)?;

        if verified_tip.peer_tip_height > self.header.height {
            self.boot_mode = BootMode::BootSyncOnly {
                boot_nonce,
                observed_peer_tip: Some((
                    verified_tip.peer_tip_height,
                    verified_tip.peer_tip_qc_hash,
                )),
            };
            return Err(CommitGateError::BootSyncRequired);
        }
        if verified_tip.peer_tip_height == self.header.height {
            let local_hash = self.header.compute_header_hash();
            if !ct_eq_32(&verified_tip.peer_tip_qc_hash, &local_hash) {
                return Err(CommitGateError::ProofToken(
                    ProofTokenError::BootAckMismatch,
                ));
            }
        }
        self.boot_mode = BootMode::Active;
        Ok(verified_tip.peer_tip_height)
    }

    /// Record a verified BFT Prepare QC into `self.lock_state`.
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
            || !ct_eq_32(
                &prepare_qc.committee_root(),
                &self.header.active_committee_root,
            )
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

    pub fn try_reserve_for_wave(
        &mut self,
        extra_accounts: usize,
        max_wave_txs: usize,
    ) -> Result<(), CommitGateError> {
        self.ledger
            .try_reserve(extra_accounts, max_wave_txs)
            .map_err(|e| match e {
                LedgerError::CapacityExhausted => CommitGateError::LocalCapacityExhausted,
                other => CommitGateError::Ledger(other),
            })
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

    fn rollback_ledger_and_mst(&mut self) {
        self.ledger.rollback_wave_infallible();
        if self.staged_mst_checkpointed {
            // LOW-01: Re-fold rolled-back slots out of `self.mst` so `mst_root()` and
            // `mst_root_sum()` immediately reflect committed ledger state!
            let _ = self.ledger.commit_checkpoint_mst();
            self.staged_mst_checkpointed = false;
        }
    }

    fn build_freeze_error(&mut self, reason_code: u16, evidence: [u8; 32]) -> CommitGateError {
        self.rollback_ledger_and_mst();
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

    /// Map a ledger error inside staging: `LedgerError::CapacityExhausted` is ALWAYS a local
    /// non-freezing error (`HIGH-04`), while consensus-invalid ledger errors trigger freeze.
    fn map_stage_ledger_err(
        &mut self,
        err: LedgerError,
        reason_code: u16,
        qc_digest: [u8; 32],
    ) -> CommitGateError {
        if matches!(err, LedgerError::CapacityExhausted) {
            self.rollback_ledger_and_mst();
            CommitGateError::LocalCapacityExhausted
        } else {
            self.build_freeze_error(reason_code, qc_digest)
        }
    }

    fn validate_express_auth(
        &self,
        auth: &VerifiedAuth<ExpressTx>,
    ) -> Result<ExpressTx, CommitGateError> {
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
            || auth.ots_leaf() != dep.ots_leaf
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
        target_height: u64,
    ) -> Result<ShieldWithdrawTx, CommitGateError> {
        let ctx = wd.auth.context();
        let req = *wd.auth.payload();
        if ctx.domain != DomainTag::ShieldWithdrawAuth
            || ctx.chain_id != self.header.chain_id
            || ctx.shard_id != self.header.shard_id
            || ctx.epoch != self.header.epoch
            || ctx.pool_id != req.pool_id.0
            || wd.auth.ots_leaf() != req.ots_leaf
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
        if wd.withdraw_qc.height() != target_height
            || wqc_ctx.chain_id != self.header.chain_id
            || wqc_ctx.shard_id != self.header.shard_id
            || wqc_ctx.epoch != self.header.epoch
            || wqc_ctx.pool_id != req.pool_id.0
            || !ct_eq_32(
                &wd.withdraw_qc.committee_root(),
                &self.header.active_committee_root,
            )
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
            || !ct_eq_32(
                &anomaly.committee_root(),
                &self.header.active_committee_root,
            )
        {
            return Err(CommitGateError::InvalidAuthContext);
        }
        Ok(())
    }

    /// Stage one atomic wave transition in `BootMode::Active`.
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
        self.stage_wave_inner(proposal, qc, false)
    }

    /// Stage one historical QC-verified catch-up wave while in `BootMode::BootSyncOnly`
    /// (`HIGH-01`), advancing committed height up to `observed_peer_tip` without permitting
    /// local proposals or voting until caught up.
    pub fn stage_catchup_wave(
        &mut self,
        proposal: &WaveProposal<'_>,
        qc: &VerifiedQuorumCert<PhaseHeaderFinality>,
    ) -> Result<StagedKernelCommit, CommitGateError> {
        if matches!(self.header.freeze_state, SafetyFreezeState::Frozen { .. }) {
            return Err(CommitGateError::KernelFrozen(self.header.freeze_state));
        }
        if let BootMode::BootSyncOnly {
            observed_peer_tip: Some((target_h, _)),
            ..
        } = self.boot_mode
        {
            if proposal.new_height > target_h {
                return Err(CommitGateError::InvalidHeightOrView);
            }
        }
        self.stage_wave_inner(proposal, qc, true)
    }

    fn stage_wave_inner(
        &mut self,
        proposal: &WaveProposal<'_>,
        qc: &VerifiedQuorumCert<PhaseHeaderFinality>,
        is_catchup: bool,
    ) -> Result<StagedKernelCommit, CommitGateError> {
        if self.staged_nonce.is_some() {
            return Err(CommitGateError::StageAlreadyInFlight);
        }
        // Step 0: Check qc.digest() == proposed_header_hash, committee_root,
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

        if proposal.new_height != self.header.height.saturating_add(1) {
            return Err(self.build_freeze_error(101, qc.digest()));
        }

        // Advance and verify monotonic BFT LockState!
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
        self.staged_mst_checkpointed = false;
        let mut next = self.header;
        let mut next_turnstiles = self.turnstiles.clone();
        let mut next_slashed = self.slashed_accounts.clone();
        let mut next_spent_nulls = self.spent_shield_nullifiers.clone();

        // 1. Fraud & Slashing STRICTLY BEFORE Unbonding Payouts!
        for &acc in proposal.slashed_validators {
            next_slashed.insert(acc);
        }
        if proposal.slash_bond_amount > 0 {
            if next
                .supply
                .slash_and_burn_bond(proposal.slash_bond_amount)
                .is_err()
            {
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
            if next.supply.unbond(proposal.unbond_amount).is_err() {
                return Err(self.build_freeze_error(105, qc.digest()));
            }
            if let Err(err) = self
                .ledger
                .credit_existing_staged(recip, proposal.unbond_amount)
            {
                return Err(self.map_stage_ledger_err(err, 105, qc.digest()));
            }
        }
        if proposal.bond_amount > 0 {
            let Some(sender) = proposal.bond_sender else {
                return Err(self.build_freeze_error(106, qc.digest()));
            };
            if next.supply.bond(proposal.bond_amount).is_err() {
                return Err(self.build_freeze_error(106, qc.digest()));
            }
            if let Err(err) = self
                .ledger
                .debit_existing_staged(sender, proposal.bond_amount)
            {
                return Err(self.map_stage_ledger_err(err, 106, qc.digest()));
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
            if let Err(err) = self.ledger.credit_existing_staged(recip, subsidy) {
                return Err(self.map_stage_ledger_err(err, 107, qc.digest()));
            }
        }

        // 3b. Authenticated Hot Express Transfers + Cold CreateAndFundAccount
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
            Err(err) => return Err(self.map_stage_ledger_err(err, 108, qc.digest())),
        };
        if wave_summary.total_fees_burned > 0
            && next
                .supply
                .burn_from_liquid(wave_summary.total_fees_burned)
                .is_err()
        {
            return Err(self.build_freeze_error(108, qc.digest()));
        }
        for auth_c_tx in proposal.create_and_fund_txs {
            let Ok(c_tx) = self.validate_create_auth(auth_c_tx) else {
                return Err(self.build_freeze_error(109, qc.digest()));
            };
            let (_, burned) = match self
                .ledger
                .apply_create_and_fund_account(&c_tx, proposal.fee_recipient)
            {
                Ok(v) => v,
                Err(err) => return Err(self.map_stage_ledger_err(err, 109, qc.digest())),
            };
            if burned > 0 && next.supply.burn_from_liquid(burned).is_err() {
                return Err(self.build_freeze_error(109, qc.digest()));
            }
        }

        // 3c. Wave-Gated Shielded Pool Openings (`MED-02`)
        for &cap in proposal.open_pools {
            if next_turnstiles.open_pool(cap).is_err() {
                return Err(self.build_freeze_error(118, qc.digest()));
            }
        }

        // 3d. Authenticated Shielded Deposits & Withdrawals with OTS + Nullifier Anti-Replay (`CRIT-01`)
        for auth_dep in proposal.shield_deposits {
            let Ok(dep) = self.validate_deposit_auth(auth_dep) else {
                return Err(self.build_freeze_error(110, qc.digest()));
            };
            if next_turnstiles.deposit(dep.pool_id, dep.amount).is_err() {
                return Err(self.build_freeze_error(110, qc.digest()));
            }
            if let Err(err) = self
                .ledger
                .debit_existing_with_ots_staged(dep.sender_id, dep.amount, dep.ots_leaf)
            {
                return Err(self.map_stage_ledger_err(err, 110, qc.digest()));
            }
        }
        for auth_wd in proposal.shield_withdrawals {
            let Ok(req) = self.validate_withdraw_auth(auth_wd, proposal.new_height) else {
                return Err(self.build_freeze_error(111, qc.digest()));
            };
            if !next_spent_nulls.insert(req.withdraw_nullifier) {
                return Err(self.build_freeze_error(111, qc.digest()));
            }
            if next_turnstiles.withdraw(req.pool_id, req.amount).is_err() {
                return Err(self.build_freeze_error(111, qc.digest()));
            }
            if let Err(err) = self.ledger.credit_existing_with_ots_staged(
                req.recipient_id,
                req.amount,
                req.ots_leaf,
            ) {
                return Err(self.map_stage_ledger_err(err, 111, qc.digest()));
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
            self.staged_mst_checkpointed = true;
            if mst_sum != self.ledger.express_balances_sum() {
                return Err(self.build_freeze_error(114, qc.digest()));
            }
            next.mst_root = mst_root;
        }

        let mut next_pop_nonces = self.pop_replay_nonces.clone();
        if let Some((_, _, nonce)) = proposal.pop_submission {
            next_pop_nonces.insert(nonce);
        }

        let state_bytes = encode_aux_state_bytes(
            &next_turnstiles,
            &next_pop_nonces,
            &next_slashed,
            &next_spent_nulls,
        );

        next.height = proposal.new_height;
        next.view = proposal.new_view;
        next.manifest_seq = self.header.manifest_seq.saturating_add(1);
        next.express_balances_sum = self.ledger.express_balances_sum();
        next.shielded_total_locked = match next_turnstiles.total_locked() {
            Ok(v) => v,
            Err(_) => return Err(self.build_freeze_error(115, qc.digest())),
        };
        next.tx_root = compute_wave_ops_root(proposal);
        next.draining_pools_root = next_turnstiles.draining_pools_root();
        next.aux_state_root = compute_aux_state_root(&state_bytes);

        if next.verify_invariants().is_err() {
            return Err(self.build_freeze_error(116, qc.digest()));
        }

        let computed_hash = next.compute_header_hash();
        if !ct_eq_32(&computed_hash, &proposal.proposed_header_hash) {
            return Err(self.build_freeze_error(117, qc.digest()));
        }

        let commit_nonce = Self::derive_commit_nonce(&computed_hash, next.manifest_seq);
        let header_bytes = next.to_canonical_bytes();
        let delta_bytes = self.ledger.encode_dirty_snapshot_bytes();
        let hwm_bytes = self.ledger.encode_hwm_bytes();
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
            next_spent_shield_nullifiers: next_spent_nulls,
            is_catchup,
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
        self.spent_shield_nullifiers = staged.next_spent_shield_nullifiers;
        self.ledger.finalize_wave_infallible();
        self.staged_nonce = None;
        self.staged_mst_checkpointed = false;

        // HIGH-01: Smoothly exit BootSyncOnly -> Active once catch-up reaches the verified
        // peer_tip_height and matches peer_tip_qc_hash!
        if staged.is_catchup {
            if let BootMode::BootSyncOnly {
                observed_peer_tip: Some((target_h, target_hash)),
                ..
            } = self.boot_mode
            {
                if self.header.height >= target_h
                    && ct_eq_32(&self.header.compute_header_hash(), &target_hash)
                {
                    self.boot_mode = BootMode::Active;
                }
            }
        }
    }

    /// Infallible rollback called by `vernam-persist` if disk I/O fails before Step 4 (`LOW-01`).
    pub fn rollback_staged_infallible(&mut self, _staged: StagedKernelCommit) {
        self.rollback_ledger_and_mst();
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
    /// a disk I/O error, ensuring `staged_nonce` never gets stuck in `StageAlreadyInFlight`.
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
    pub fn spent_shield_nullifiers(&self) -> &BTreeSet<[u8; 32]> { &self.spent_shield_nullifiers }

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
            let mut next_spent_nulls = self.spent_shield_nullifiers.clone();

            let map_led = |e: LedgerError| match e {
                LedgerError::CapacityExhausted => CommitGateError::LocalCapacityExhausted,
                other => CommitGateError::Ledger(other),
            };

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
                    .map_err(map_led)?;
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
                    .map_err(map_led)?;
            }
            if let Some((mint_ep, recip)) = proposal.mint_epoch {
                if mint_ep != self.header.epoch {
                    return Err(CommitGateError::InvalidEpochTransition);
                }
                let subsidy = next
                    .supply
                    .mint_epoch(mint_ep)
                    .map_err(CommitGateError::Supply)?;
                self.ledger
                    .credit_existing_staged(recip, subsidy)
                    .map_err(map_led)?;
            }
            let mut verified_express: Vec<ExpressTx> =
                Vec::with_capacity(proposal.express_txs.len());
            for auth_tx in proposal.express_txs {
                verified_express.push(self.validate_express_auth(auth_tx)?);
            }
            let wave_summary = self
                .ledger
                .execute_wave_hot(&verified_express, proposal.fee_recipient)
                .map_err(map_led)?;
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
                    .map_err(map_led)?;
                if burned > 0 {
                    next.supply
                        .burn_from_liquid(burned)
                        .map_err(CommitGateError::Supply)?;
                }
            }
            for &cap in proposal.open_pools {
                next_turnstiles
                    .open_pool(cap)
                    .map_err(CommitGateError::Turnstile)?;
            }
            for auth_dep in proposal.shield_deposits {
                let dep = self.validate_deposit_auth(auth_dep)?;
                next_turnstiles
                    .deposit(dep.pool_id, dep.amount)
                    .map_err(CommitGateError::Turnstile)?;
                self.ledger
                    .debit_existing_with_ots_staged(dep.sender_id, dep.amount, dep.ots_leaf)
                    .map_err(map_led)?;
            }
            for auth_wd in proposal.shield_withdrawals {
                let req = self.validate_withdraw_auth(auth_wd, proposal.new_height)?;
                if !next_spent_nulls.insert(req.withdraw_nullifier) {
                    return Err(CommitGateError::DuplicateShieldNullifier);
                }
                next_turnstiles
                    .withdraw(req.pool_id, req.amount)
                    .map_err(CommitGateError::Turnstile)?;
                self.ledger
                    .credit_existing_with_ots_staged(req.recipient_id, req.amount, req.ots_leaf)
                    .map_err(map_led)?;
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
                        let next_e = e
                            .checked_add(1)
                            .ok_or(CommitGateError::InvalidEpochTransition)?;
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
                let (mst_root, _) = self.ledger.commit_checkpoint_mst().map_err(map_led)?;
                next.mst_root = mst_root;
            }
            let mut next_pop_nonces = self.pop_replay_nonces.clone();
            if let Some((_, _, nonce)) = proposal.pop_submission {
                next_pop_nonces.insert(nonce);
            }
            let state_bytes = encode_aux_state_bytes(
                &next_turnstiles,
                &next_pop_nonces,
                &next_slashed,
                &next_spent_nulls,
            );

            next.height = proposal.new_height;
            next.view = proposal.new_view;
            next.manifest_seq = self.header.manifest_seq.saturating_add(1);
            next.express_balances_sum = self.ledger.express_balances_sum();
            next.shielded_total_locked = next_turnstiles
                .total_locked()
                .map_err(CommitGateError::Turnstile)?;
            next.tx_root = compute_wave_ops_root(proposal);
            next.draining_pools_root = next_turnstiles.draining_pools_root();
            next.aux_state_root = compute_aux_state_root(&state_bytes);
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
        PqSignerKey, QuorumVoteInput, compute_committee_root,
    };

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
                    .sign_qc_vote(leaf, &ctx, height, view, &digest, &comm_root)
                    .unwrap(),
            },
            QuorumVoteInput {
                validator_id: 1,
                signature: signers[1]
                    .sign_qc_vote(leaf, &ctx, height, view, &digest, &comm_root)
                    .unwrap(),
            },
            QuorumVoteInput {
                validator_id: 2,
                signature: signers[2]
                    .sign_qc_vote(leaf, &ctx, height, view, &digest, &comm_root)
                    .unwrap(),
            },
        ];
        VerifiedQuorumCert::verify_and_mint(
            ctx, height, view, digest, comm_root, params, pubkeys, &votes,
        )
        .unwrap()
    }

    fn sign_withdraw_qc(
        chain_id: u64,
        epoch: u64,
        pool_id: ShieldedPoolId,
        height: u64,
        view: u64,
        digest: [u8; 32],
        comm_root: [u8; 32],
        signers: &[PqSignerKey; 4],
        pubkeys: &[[u8; 32]; 4],
        leaf: u64,
    ) -> VerifiedQuorumCert<PhaseShieldWithdraw> {
        let params = compute_bft_params(4).unwrap();
        let ctx = ReplayContext::new(chain_id, 0, epoch, pool_id.0, DomainTag::ShieldWithdrawAuth);
        let votes = [
            QuorumVoteInput {
                validator_id: 0,
                signature: signers[0]
                    .sign_qc_vote(leaf, &ctx, height, view, &digest, &comm_root)
                    .unwrap(),
            },
            QuorumVoteInput {
                validator_id: 1,
                signature: signers[1]
                    .sign_qc_vote(leaf, &ctx, height, view, &digest, &comm_root)
                    .unwrap(),
            },
            QuorumVoteInput {
                validator_id: 2,
                signature: signers[2]
                    .sign_qc_vote(leaf, &ctx, height, view, &digest, &comm_root)
                    .unwrap(),
            },
        ];
        VerifiedQuorumCert::verify_and_mint(
            ctx, height, view, digest, comm_root, params, pubkeys, &votes,
        )
        .unwrap()
    }

    fn empty_proposal(height: u64, view: u64) -> WaveProposal<'static> {
        WaveProposal {
            proposed_header_hash: [0u8; 32],
            new_height: height,
            new_view: view,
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
            open_pools: &[],
            shield_deposits: &[],
            shield_withdrawals: &[],
            spdz_solvency_anomalies: &[],
            spdz_f1_rotations: &[],
            pop_submission: None,
            circuit_ops: None,
            commit_checkpoint_mst: true,
            epoch_barrier: None,
        }
    }

    #[test]
    fn test_unbound_payload_epoch_check_lock_state_and_post_qc_tamper_rejection() {
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
        let alice = PqSignerKey::from_seed([0xA1u8; 32], 4).unwrap();
        let bob = PqSignerKey::from_seed([0xB2u8; 32], 4).unwrap();
        let alice_addr = alice.signer_addr();
        let bob_addr = bob.signer_addr();
        let mut engine = KernelEngine::from_genesis(
            1,
            comm_root,
            &[(alice_addr, 10_000), (bob_addr, 5_000)],
        )
        .unwrap();
        engine.try_reserve_for_wave(0, 8).unwrap();

        // 1. Unbound QC digest mismatch returns UnboundPayload and NEVER freezes L1!
        let bad_qc = sign_qc(1, 0, 1, 0, [0x99u8; 32], comm_root, &signers, &pubkeys, 0);
        let mut prop = empty_proposal(1, 0);
        prop.proposed_header_hash = [0x11u8; 32];
        assert!(matches!(
            engine.stage_wave(&prop, &bad_qc),
            Err(CommitGateError::UnboundPayload)
        ));
        assert_eq!(engine.header().freeze_state(), SafetyFreezeState::Active);

        // 2. Mismatched qc.context().epoch MUST return UnboundPayload (never freeze)!
        let wrong_epoch_qc = sign_qc(1, 9, 1, 0, [0x11u8; 32], comm_root, &signers, &pubkeys, 1);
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
        let tx_sig = alice.sign_auth(0, &tx_ctx, &tx.canonical_payload_digest()).unwrap();
        let auth_tx = VerifiedAuth::verify_and_mint(
            tx,
            tx_ctx,
            DomainTag::ExpressTxAuth,
            alice_addr,
            &alice.public_key(),
            0,
            &tx_sig,
        )
        .unwrap();
        let express_slice = [auth_tx];
        let mut good_prop = empty_proposal(1, 0);
        good_prop.express_txs = &express_slice;
        let cand = engine.preview_candidate_header(&good_prop).unwrap();
        good_prop.proposed_header_hash = cand.compute_header_hash();
        let good_qc = sign_qc(
            1,
            0,
            1,
            0,
            good_prop.proposed_header_hash,
            comm_root,
            &signers,
            &pubkeys,
            2,
        );

        // CRIT-02: Injecting an unauthorized slashed_validators entry into a finalized QC MUST
        // change tx_root and aux_state_root and FAIL header hash check (reason_code 117)!
        let mut tampered_prop = empty_proposal(1, 0);
        tampered_prop.proposed_header_hash = good_prop.proposed_header_hash;
        tampered_prop.express_txs = &express_slice;
        tampered_prop.slashed_validators = &[AccountId(1)];
        let err = engine.stage_wave(&tampered_prop, &good_qc).unwrap_err();
        assert!(matches!(
            err,
            CommitGateError::QuorumSignedInvalidState { reason_code: 117, .. }
        ));
        // LOW-01: After rollback on stage error, ledger.mst_root() MUST match committed header!
        assert_eq!(engine.ledger().mst_root(), engine.header().mst_root());
        assert_eq!(
            engine.ledger().mst_root_sum(),
            engine.header().express_balances_sum()
        );
        // Clear staged freeze nonce so we can test valid commit cleanly on a fresh engine.
        let mut engine2 = KernelEngine::from_genesis(
            1,
            comm_root,
            &[(alice_addr, 10_000), (bob_addr, 5_000)],
        )
        .unwrap();
        engine2.try_reserve_for_wave(0, 8).unwrap();
        let staged = engine2.stage_wave(&good_prop, &good_qc).unwrap();
        let nonce = staged.commit_nonce();
        engine2.finalize_staged_infallible(staged, nonce);
        assert_eq!(engine2.header().height(), 1);
        assert_eq!(engine2.lock_state().committed_height, 1);
    }

    #[test]
    fn test_crit01_shielded_deposit_and_withdraw_replay_rejected() {
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
        let alice = PqSignerKey::from_seed([0xA1u8; 32], 4).unwrap();
        let bob = PqSignerKey::from_seed([0xB2u8; 32], 4).unwrap();
        let mut engine = KernelEngine::from_genesis(
            1,
            comm_root,
            &[(alice.signer_addr(), 100_000), (bob.signer_addr(), 50_000)],
        )
        .unwrap();
        engine.try_reserve_for_wave(0, 32).unwrap();

        // Wave 1: Open pool 1 + deposit 10,000 from Alice using ots_leaf 0.
        let dep = ShieldDepositTx {
            pool_id: ShieldedPoolId(1),
            sender_id: AccountId(0),
            amount: 10_000,
            ots_leaf: 0,
        };
        let dep_ctx = ReplayContext::new(1, 0, 0, 1, DomainTag::ShieldDepositAuth);
        let dep_sig = alice
            .sign_auth(0, &dep_ctx, &dep.canonical_payload_digest())
            .unwrap();
        let auth_dep = VerifiedAuth::verify_and_mint(
            dep,
            dep_ctx,
            DomainTag::ShieldDepositAuth,
            alice.signer_addr(),
            &alice.public_key(),
            0,
            &dep_sig,
        )
        .unwrap();

        // Same-wave deposit replay MUST fail!
        let dup_deps = [auth_dep.clone(), auth_dep.clone()];
        let mut dup_prop = empty_proposal(1, 0);
        dup_prop.open_pools = &[1_000_000];
        dup_prop.shield_deposits = &dup_deps;
        assert!(engine.preview_candidate_header(&dup_prop).is_err());

        // Single valid deposit commits cleanly.
        let single_dep = [auth_dep.clone()];
        let mut p1 = empty_proposal(1, 0);
        p1.open_pools = &[1_000_000];
        p1.shield_deposits = &single_dep;
        p1.proposed_header_hash = engine.preview_candidate_header(&p1).unwrap().compute_header_hash();
        let qc1 = sign_qc(1, 0, 1, 0, p1.proposed_header_hash, comm_root, &signers, &pubkeys, 0);
        let st1 = engine.stage_wave(&p1, &qc1).unwrap();
        let n1 = st1.commit_nonce();
        engine.finalize_staged_infallible(st1, n1);
        assert_eq!(engine.header().shielded_total_locked(), 10_000);

        // Cross-wave replay of exact same auth_dep MUST fail!
        let mut p2_dep_replay = empty_proposal(2, 0);
        p2_dep_replay.shield_deposits = &single_dep;
        assert!(engine.preview_candidate_header(&p2_dep_replay).is_err());

        // Wave 2: Valid withdrawal to Bob at height 2 with ots_leaf 0 and unique nullifier.
        let wd_req = ShieldWithdrawTx {
            pool_id: ShieldedPoolId(1),
            recipient_id: AccountId(1),
            amount: 4_000,
            ots_leaf: 0,
            withdraw_nullifier: [0x55u8; 32],
        };
        let wd_ctx = ReplayContext::new(1, 0, 0, 1, DomainTag::ShieldWithdrawAuth);
        let wd_sig = bob
            .sign_auth(0, &wd_ctx, &wd_req.canonical_payload_digest())
            .unwrap();
        let wd_auth = VerifiedAuth::verify_and_mint(
            wd_req,
            wd_ctx,
            DomainTag::ShieldWithdrawAuth,
            bob.signer_addr(),
            &bob.public_key(),
            0,
            &wd_sig,
        )
        .unwrap();
        let wd_qc = sign_withdraw_qc(
            1,
            0,
            ShieldedPoolId(1),
            2,
            0,
            wd_auth.payload_digest(),
            comm_root,
            &signers,
            &pubkeys,
            1,
        );
        let wd = AuthenticatedShieldWithdraw {
            auth: wd_auth,
            withdraw_qc: wd_qc,
        };

        // Same-wave withdrawal replay MUST fail!
        let dup_wds = [wd.clone(), wd.clone()];
        let mut p2_dup_wd = empty_proposal(2, 0);
        p2_dup_wd.shield_withdrawals = &dup_wds;
        assert!(engine.preview_candidate_header(&p2_dup_wd).is_err());

        // Single valid withdrawal commits cleanly.
        let single_wd = [wd.clone()];
        let mut p2 = empty_proposal(2, 0);
        p2.shield_withdrawals = &single_wd;
        p2.proposed_header_hash = engine.preview_candidate_header(&p2).unwrap().compute_header_hash();
        let qc2 = sign_qc(1, 0, 2, 0, p2.proposed_header_hash, comm_root, &signers, &pubkeys, 2);
        let st2 = engine.stage_wave(&p2, &qc2).unwrap();
        let n2 = st2.commit_nonce();
        engine.finalize_staged_infallible(st2, n2);
        assert_eq!(engine.header().shielded_total_locked(), 6_000);
        assert!(engine.spent_shield_nullifiers().contains(&[0x55u8; 32]));

        // Cross-wave replay at height 3 (wrong withdraw_qc height AND spent nullifier + spent OTS)
        // MUST fail!
        let mut p3_replay = empty_proposal(3, 0);
        p3_replay.shield_withdrawals = &single_wd;
        assert!(engine.preview_candidate_header(&p3_replay).is_err());

        // Even a fresh OTS leaf + fresh height-3 QC reusing the same withdraw_nullifier MUST fail!
        let wd_reuse_null = ShieldWithdrawTx {
            pool_id: ShieldedPoolId(1),
            recipient_id: AccountId(1),
            amount: 1_000,
            ots_leaf: 1,
            withdraw_nullifier: [0x55u8; 32],
        };
        let wd_sig2 = bob
            .sign_auth(1, &wd_ctx, &wd_reuse_null.canonical_payload_digest())
            .unwrap();
        let wd_auth2 = VerifiedAuth::verify_and_mint(
            wd_reuse_null,
            wd_ctx,
            DomainTag::ShieldWithdrawAuth,
            bob.signer_addr(),
            &bob.public_key(),
            1,
            &wd_sig2,
        )
        .unwrap();
        let wd_qc2 = sign_withdraw_qc(
            1,
            0,
            ShieldedPoolId(1),
            3,
            0,
            wd_auth2.payload_digest(),
            comm_root,
            &signers,
            &pubkeys,
            3,
        );
        let reuse_slice = [AuthenticatedShieldWithdraw {
            auth: wd_auth2,
            withdraw_qc: wd_qc2,
        }];
        let mut p3_null_reuse = empty_proposal(3, 0);
        p3_null_reuse.shield_withdrawals = &reuse_slice;
        assert!(matches!(
            engine.preview_candidate_header(&p3_null_reuse),
            Err(CommitGateError::DuplicateShieldNullifier)
        ));
    }

    #[test]
    fn test_high04_local_capacity_exhausted_never_freezes_honest_node() {
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
        // 9 senders with tree_height=4 (16 leaves each -> 135 txs) keep test runtime < 0.3s!
        let mut senders: Vec<PqSignerKey> = Vec::with_capacity(9);
        let mut genesis_accts: Vec<([u8; 32], u64)> = Vec::with_capacity(10);
        for i in 0..9u8 {
            let s = PqSignerKey::from_seed([0xA0u8 + i; 32], 4).unwrap();
            genesis_accts.push((s.signer_addr(), 1_000_000));
            senders.push(s);
        }
        let bob = PqSignerKey::from_seed([0xB2u8; 32], 4).unwrap();
        genesis_accts.push((bob.signer_addr(), 5_000));

        let mut ref_eng = KernelEngine::from_genesis(1, comm_root, &genesis_accts).unwrap();
        let tx_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::ExpressTxAuth);
        // 130 Express txs exceed default 256 undo_journal capacity (needs >= 262 entries)!
        let mut txs = Vec::with_capacity(130);
        for idx in 0..130usize {
            let sender_idx = idx / 15;
            let leaf = (idx % 15) as u64;
            let tx = ExpressTx {
                sender_id: AccountId(sender_idx as u32),
                recipient_id: AccountId(9),
                amount: 100,
                fee: 10,
                ots_leaf: leaf,
            };
            let s = &senders[sender_idx];
            let sig = s
                .sign_auth(leaf, &tx_ctx, &tx.canonical_payload_digest())
                .unwrap();
            let auth = VerifiedAuth::verify_and_mint(
                tx,
                tx_ctx,
                DomainTag::ExpressTxAuth,
                s.signer_addr(),
                &s.public_key(),
                leaf,
                &sig,
            )
            .unwrap();
            txs.push(auth);
        }
        let mut prop = empty_proposal(1, 0);
        prop.express_txs = &txs;
        let (extra, ops) = prop.required_reservation();
        ref_eng.try_reserve_for_wave(extra, ops).unwrap();
        prop.proposed_header_hash = ref_eng
            .preview_candidate_header(&prop)
            .unwrap()
            .compute_header_hash();
        let qc = sign_qc(1, 0, 1, 0, prop.proposed_header_hash, comm_root, &signers, &pubkeys, 0);

        // Unreserved honest node receives the valid quorum-signed wave -> MUST return
        // LocalCapacityExhausted (NOT QuorumSignedInvalidState) and remain Active!
        let mut honest = KernelEngine::from_genesis(1, comm_root, &genesis_accts).unwrap();
        assert!(matches!(
            honest.stage_wave(&prop, &qc),
            Err(CommitGateError::LocalCapacityExhausted)
        ));
        assert_eq!(honest.header().freeze_state(), SafetyFreezeState::Active);

        // After reserving, the exact same (prop, qc) commits cleanly!
        honest.try_reserve_for_wave(extra, ops).unwrap();
        let staged = honest.stage_wave(&prop, &qc).unwrap();
        let nonce = staged.commit_nonce();
        honest.finalize_staged_infallible(staged, nonce);
        assert_eq!(honest.header().height(), 1);
        assert_eq!(honest.header().freeze_state(), SafetyFreezeState::Active);
    }
}
