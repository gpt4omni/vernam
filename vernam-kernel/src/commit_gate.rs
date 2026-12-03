//! Ring 2 `KernelCommitGate`: sealed `KernelStateHeader` (committing full `wave_ops_root` +
//! `aux_state_root`), 10 atomic invariants, canonical `Slash -> Unbond -> Transfers -> EpochBarrier`
//! order, `qc.digest()` + `epoch` + `shard_id` + `LockState` binding, asymmetric authenticated
//! transactions with OTS-leaf & withdrawal-nullifier anti-replay (`CRIT-01`, `CRIT-02`),
//! catch-up boot sync (`HIGH-01`, `HIGH-05`), non-freezing local capacity errors (`HIGH-04`),
//! wave-gated shielded pool creation (`MED-02`), and infallible Step 4 swap (`LOW-01`).

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use vernam_primitives::bft_sm::{BftParams, BftSmError, LockState};
use vernam_primitives::circuit::{KernelCircuitOpKind, validate_circuit_budget};
use vernam_primitives::crypto_suite::{CryptoSuiteError, CryptoSuiteId, CryptoSuitePolicy};
use vernam_primitives::domains::DomainTag;
use vernam_primitives::keccak256::{Sha3_256, ct_eq_32};
use vernam_primitives::multi_asset_turnstile::{AssetPolicyRegistry, MultiSubnetTurnstileRouter};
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

/// Exact canonical byte length of a serialized [`KernelStateHeader`] (`319 + 32 = 351` bytes,
/// including `aux_state_root` and `prev_header_hash` binding the cryptographic header chain)
/// (`CRIT-02`, `CRITICAL-01`).
pub const KERNEL_HEADER_BYTES: usize = 351;

const KERNEL_AUX_STATE_MAGIC: [u8; 8] = *b"VRNMKST4";

/// Authenticated v6.0 sovereign modular commitment persisted inside `state_<s>.bin` and bound
/// into `KernelStateHeader::aux_state_root` (`F-06`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SovereignKernelCommitment {
    pub crypto_policy: CryptoSuitePolicy,
    pub asset_registry_root: [u8; 32],
    pub subnet_turnstiles_root: [u8; 32],
}

impl SovereignKernelCommitment {
    /// Fixed canonical byte length: `crypto_policy(10) + asset_root(32) + turnstile_root(32) = 74`.
    pub const CANONICAL_BYTES: usize = CryptoSuitePolicy::CANONICAL_BYTES + 64;

    /// Construct the default v6.0 genesis commitment for empty asset/subnet registries.
    pub fn default_v6() -> Self {
        let assets: AssetPolicyRegistry<0> = AssetPolicyRegistry::new();
        let turnstiles: MultiSubnetTurnstileRouter<0, 0, 0> = MultiSubnetTurnstileRouter::new();
        Self {
            crypto_policy: CryptoSuitePolicy::default_v6(),
            asset_registry_root: assets.state_root(),
            subnet_turnstiles_root: turnstiles.state_root(),
        }
    }

    /// Serialize into 74 canonical little-endian bytes for `aux_state_root` commitment.
    pub const fn to_canonical_bytes(&self) -> [u8; Self::CANONICAL_BYTES] {
        let mut out = [0u8; Self::CANONICAL_BYTES];
        let pol = self.crypto_policy.to_canonical_bytes();
        let mut i = 0usize;
        while i < CryptoSuitePolicy::CANONICAL_BYTES {
            out[i] = pol[i];
            i += 1;
        }
        let mut j = 0usize;
        while j < 32 {
            out[CryptoSuitePolicy::CANONICAL_BYTES + j] = self.asset_registry_root[j];
            out[CryptoSuitePolicy::CANONICAL_BYTES + 32 + j] = self.subnet_turnstiles_root[j];
            j += 1;
        }
        out
    }

    /// Decode and strictly validate a 74-byte canonical [`SovereignKernelCommitment`].
    pub const fn from_verified_bytes(
        bytes: &[u8; Self::CANONICAL_BYTES],
    ) -> Result<Self, CommitGateError> {
        let pol_bytes = [
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
            bytes[8], bytes[9],
        ];
        let crypto_policy = match CryptoSuitePolicy::from_verified_bytes(&pol_bytes) {
            Ok(p) => p,
            Err(_) => return Err(CommitGateError::CorruptAuxState),
        };
        let mut asset_registry_root = [0u8; 32];
        let mut subnet_turnstiles_root = [0u8; 32];
        let mut j = 0usize;
        while j < 32 {
            asset_registry_root[j] = bytes[CryptoSuitePolicy::CANONICAL_BYTES + j];
            subnet_turnstiles_root[j] = bytes[CryptoSuitePolicy::CANONICAL_BYTES + 32 + j];
            j += 1;
        }
        Ok(Self {
            crypto_policy,
            asset_registry_root,
            subnet_turnstiles_root,
        })
    }
}

/// Authenticated staking bond payload bound inside [`VerifiedAuth<BondTx>`] (`HIGH-02`).
///
/// Binds `sender_id`, `amount`, and an explicit `ots_leaf` burned in `SealedShardLedger`'s
/// OTS sliding window so even a dishonest `>= 2f+1` validator quorum can NEVER drain arbitrary
/// user Express balances into the staking pool without a valid asymmetric user signature.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BondTx {
    pub sender_id: AccountId,
    pub amount: u64,
    pub ots_leaf: u64,
}

impl CanonicalAuthPayload for BondTx {
    fn canonical_payload_digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-BOND-TX-V1");
        h.update(&self.sender_id.0.to_le_bytes());
        h.update(&self.amount.to_le_bytes());
        h.update(&self.ots_leaf.to_le_bytes());
        h.finalize()
    }
}

/// Authenticated staking unbond payload bound inside [`VerifiedAuth<UnbondTx>`] (`HIGH-02`).
///
/// Binds `account_id`, `amount`, and an explicit `ots_leaf` burned in `SealedShardLedger`'s
/// OTS sliding window, and strictly debits ONLY `bonded_balances[account_id]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UnbondTx {
    pub account_id: AccountId,
    pub amount: u64,
    pub ots_leaf: u64,
}

impl CanonicalAuthPayload for UnbondTx {
    fn canonical_payload_digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-UNBOND-TX-V1");
        h.update(&self.account_id.0.to_le_bytes());
        h.update(&self.amount.to_le_bytes());
        h.update(&self.ots_leaf.to_le_bytes());
        h.finalize()
    }
}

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
    prev_header_hash: [u8; 32],
}

/// Compute the deterministic SHA3-256 commitment digest of a canonical 351-byte serialized
/// [`KernelStateHeader`] (`CRITICAL-01`).
pub fn compute_header_hash_from_bytes(bytes: &[u8; KERNEL_HEADER_BYTES]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-KERNEL-HEADER-V3");
    h.update(bytes);
    h.finalize()
}

struct ClaimedHeaderBinding {
    chain_id: u64,
    shard_id: u16,
    height: u64,
    view: u64,
    tx_root: [u8; 32],
    active_committee_root: [u8; 32],
    prev_header_hash: [u8; 32],
}

fn parse_claimed_header_binding(bytes: &[u8; KERNEL_HEADER_BYTES]) -> ClaimedHeaderBinding {
    let rd_u64 = |off: usize| -> u64 {
        u64::from_le_bytes([
            bytes[off],
            bytes[off + 1],
            bytes[off + 2],
            bytes[off + 3],
            bytes[off + 4],
            bytes[off + 5],
            bytes[off + 6],
            bytes[off + 7],
        ])
    };
    let rd_32 = |off: usize| -> [u8; 32] {
        let mut arr = [0u8; 32];
        arr.copy_from_slice(&bytes[off..off + 32]);
        arr
    };
    let chain_id = rd_u64(0);
    let shard_id = u16::from_le_bytes([bytes[8], bytes[9]]);
    let height = rd_u64(10);
    let view = rd_u64(26);
    let tx_root = rd_32(191);
    let active_committee_root = rd_32(287);
    let prev_header_hash = rd_32(319);
    ClaimedHeaderBinding {
        chain_id,
        shard_id,
        height,
        view,
        tx_root,
        active_committee_root,
        prev_header_hash,
    }
}

/// Compute the canonical SHA3-256 commitment over serialized kernel auxiliary state bytes
/// (`TurnstileRegistry`, `pop_replay_nonces`, `slashed_accounts`, `spent_shield_nullifiers`,
/// `bonded_balances`) (`CRIT-02`, `HIGH-02`).
pub fn compute_aux_state_root(aux_bytes: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-AUX-STATE-ROOT-V2");
    h.update(aux_bytes);
    h.finalize()
}

/// Checked sum of per-account bonded balances (`HIGH-02`).
pub fn sum_bonded_balances(bonded: &BTreeMap<AccountId, u64>) -> Option<u64> {
    let mut sum = 0u64;
    for &amt in bonded.values() {
        sum = sum.checked_add(amt)?;
    }
    Some(sum)
}

fn hash_verified_auth<T>(h: &mut Sha3_256, auth: &VerifiedAuth<T>) {
    h.update(&auth.auth_digest());
    h.update(&auth.context().to_canonical_bytes());
    h.update(&auth.payload_digest());
    h.update(&auth.signer_addr());
    h.update(&auth.ots_leaf().to_le_bytes());
}

/// Compute the complete canonical SHA3-256 commitment over ALL fields of [`WaveProposal`]
/// (`CRIT-02`, `HIGH-02`, `KRN-01`), including `VerifiedAuth::context()` across all 6
/// authenticated transaction lists and `withdraw_qc.{context, committee_root, bft_params}` on
/// `shield_withdrawals`, eliminating post-QC payload or auth-context substitution.
pub fn compute_wave_ops_root(proposal: &WaveProposal<'_>) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-WAVE-OPS-ROOT-V4");
    h.update(&proposal.new_height.to_le_bytes());
    h.update(&proposal.new_view.to_le_bytes());

    h.update(&(proposal.slash_actions.len() as u64).to_le_bytes());
    for &(acc, amt) in proposal.slash_actions {
        h.update(&acc.0.to_le_bytes());
        h.update(&amt.to_le_bytes());
    }

    h.update(&(proposal.unbond_txs.len() as u64).to_le_bytes());
    for auth in proposal.unbond_txs {
        hash_verified_auth(&mut h, auth);
    }

    h.update(&(proposal.bond_txs.len() as u64).to_le_bytes());
    for auth in proposal.bond_txs {
        hash_verified_auth(&mut h, auth);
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
        hash_verified_auth(&mut h, auth);
    }

    h.update(&(proposal.create_and_fund_txs.len() as u64).to_le_bytes());
    for auth in proposal.create_and_fund_txs {
        hash_verified_auth(&mut h, auth);
    }

    h.update(&(proposal.open_pools.len() as u64).to_le_bytes());
    for cap in proposal.open_pools {
        h.update(&cap.to_le_bytes());
    }

    h.update(&(proposal.shield_deposits.len() as u64).to_le_bytes());
    for auth in proposal.shield_deposits {
        hash_verified_auth(&mut h, auth);
    }

    h.update(&(proposal.shield_withdrawals.len() as u64).to_le_bytes());
    for wd in proposal.shield_withdrawals {
        hash_verified_auth(&mut h, &wd.auth);
        h.update(&wd.withdraw_qc.digest());
        h.update(&wd.withdraw_qc.height().to_le_bytes());
        h.update(&wd.withdraw_qc.view().to_le_bytes());
        h.update(&wd.withdraw_qc.context().to_canonical_bytes());
        h.update(&wd.withdraw_qc.committee_root());
        h.update(&(wd.withdraw_qc.bft_params().committee_size as u64).to_le_bytes());
        h.update(&(wd.withdraw_qc.bft_params().threshold as u64).to_le_bytes());
    }

    h.update(&(proposal.spdz_solvency_anomalies.len() as u64).to_le_bytes());
    for anomaly in proposal.spdz_solvency_anomalies {
        h.update(&anomaly.transcript_digest());
        h.update(&anomaly.chain_id().to_le_bytes());
        h.update(&anomaly.shard_id().to_le_bytes());
        h.update(&anomaly.audit_epoch().to_le_bytes());
        h.update(&anomaly.committee_root());
        h.update(&anomaly.pool_id().0.to_le_bytes());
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
        let empty_bonded = BTreeMap::new();
        let aux_bytes = encode_aux_state_bytes(
            &empty_turnstiles,
            &empty_pop,
            &empty_slashed,
            &empty_nulls,
            &empty_bonded,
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
            prev_header_hash: [0u8; 32],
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
        if matches!(self.supply.last_minted_epoch, Some(ep) if ep > self.epoch) {
            return Err(CommitGateError::InvalidEpochTransition);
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
        compute_header_hash_from_bytes(&bytes)
    }

    /// Fixed-width 351-byte canonical little-endian serialization (0 trailing bytes).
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
        put(&self.prev_header_hash);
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
            0 => {
                // AUD-LOW-01: Reject non-canonical non-zero padding when Active.
                if frozen_height != 0 || reason_code != 0 || evidence_digest != [0u8; 32] {
                    return Err(CommitGateError::CorruptManifestHeader);
                }
                SafetyFreezeState::Active
            }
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
            0 => {
                // AUD-LOW-01: Reject non-canonical non-zero mint_ep when None.
                if mint_ep != 0 {
                    return Err(CommitGateError::CorruptManifestHeader);
                }
                None
            }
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
        let prev_header_hash = rd_32(&mut o);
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
            prev_header_hash,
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
    pub const fn prev_header_hash(&self) -> [u8; 32] { self.prev_header_hash }
}

/// Errors produced by [`KernelEngine`].
#[derive(Debug)]
pub enum CommitGateError {
    KernelFrozen(SafetyFreezeState),
    BootSyncRequired,
    StageAlreadyInFlight,
    /// `qc.digest() != claimed_header` / `tx_root` / context mismatch: NEVER freezes L1.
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
    /// Quorum-signed canonically-bound proposal violated a deterministic L1 invariant (or
    /// explicit BFT equivocation was proven): `vernam-persist` MUST atomically persist
    /// `freeze_staged` to `MANIFEST.current` BEFORE returning `Err`.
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
    InsufficientBondedBalance,
    DuplicateShieldNullifier,
}

fn header_tag_16(digest: &[u8; 32]) -> [u8; 16] {
    let mut tag = [0u8; 16];
    tag.copy_from_slice(&digest[..16]);
    tag
}

/// Canonical encoding of persistent kernel auxiliary state (`TurnstileRegistry`,
/// `pop_replay_nonces`, `slashed_accounts`, `spent_shield_nullifiers`, `bonded_balances`,
/// and v6.0 [`SovereignKernelCommitment`]) for `state_<s>.bin` (`CRIT-01`, `CRIT-02`, `HIGH-02`, `F-06`).
pub fn encode_aux_state_bytes(
    turnstiles: &TurnstileRegistry,
    pop_replay_nonces: &BTreeSet<[u8; 32]>,
    slashed_accounts: &BTreeSet<AccountId>,
    spent_shield_nullifiers: &BTreeSet<[u8; 32]>,
    bonded_balances: &BTreeMap<AccountId, u64>,
) -> Vec<u8> {
    encode_aux_state_bytes_with_sovereign(
        turnstiles,
        pop_replay_nonces,
        slashed_accounts,
        spent_shield_nullifiers,
        bonded_balances,
        &SovereignKernelCommitment::default_v6(),
    )
}

/// Canonical encoding of persistent kernel auxiliary state with an explicit v6.0
/// [`SovereignKernelCommitment`] (`F-06`).
pub fn encode_aux_state_bytes_with_sovereign(
    turnstiles: &TurnstileRegistry,
    pop_replay_nonces: &BTreeSet<[u8; 32]>,
    slashed_accounts: &BTreeSet<AccountId>,
    spent_shield_nullifiers: &BTreeSet<[u8; 32]>,
    bonded_balances: &BTreeMap<AccountId, u64>,
    sovereign: &SovereignKernelCommitment,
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
        + spent_shield_nullifiers.len() * 32
        + 4
        + bonded_balances.len() * 12
        + SovereignKernelCommitment::CANONICAL_BYTES;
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
    out.extend_from_slice(&(bonded_balances.len() as u32).to_le_bytes());
    for (&acc, &amt) in bonded_balances {
        out.extend_from_slice(&acc.0.to_le_bytes());
        out.extend_from_slice(&amt.to_le_bytes());
    }
    out.extend_from_slice(&sovereign.to_canonical_bytes());
    out
}

/// Decoded kernel auxiliary state tuple from `state_<s>.bin` including the authenticated
/// v6.0 [`SovereignKernelCommitment`] (`SLICE-A-06`).
pub type DecodedAuxState = (
    TurnstileRegistry,
    BTreeSet<[u8; 32]>,
    BTreeSet<AccountId>,
    BTreeSet<[u8; 32]>,
    BTreeMap<AccountId, u64>,
    SovereignKernelCommitment,
);

/// Strictly decode and re-verify persisted kernel auxiliary state (`state_<s>.bin`)
/// (`CRIT-01`, `CRIT-02`, `HIGH-02`).
///
/// Rejects wrong magic, truncated buffers, unsorted/duplicate replay nonces, slashed IDs,
/// spent shield nullifiers, or bonded balances, zero bonded balance entries, corrupt turnstile
/// entries, and trailing bytes.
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
    if bytes.len() - off < null_bytes {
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

    if bytes.len() - off < 4 {
        return Err(CommitGateError::CorruptAuxState);
    }
    let bonded_count = u32::from_le_bytes([
        bytes[off],
        bytes[off + 1],
        bytes[off + 2],
        bytes[off + 3],
    ]) as usize;
    off += 4;
    let bonded_bytes = bonded_count
        .checked_mul(12)
        .ok_or(CommitGateError::CorruptAuxState)?;
    let expected_remaining = bonded_bytes
        .checked_add(SovereignKernelCommitment::CANONICAL_BYTES)
        .ok_or(CommitGateError::CorruptAuxState)?;
    if bytes.len() - off != expected_remaining {
        return Err(CommitGateError::CorruptAuxState);
    }
    let mut bonded_balances = BTreeMap::new();
    let mut prev_bonded_acc: Option<AccountId> = None;
    let mut bonded_sum = 0u64;
    for _ in 0..bonded_count {
        let acc = AccountId(u32::from_le_bytes([
            bytes[off],
            bytes[off + 1],
            bytes[off + 2],
            bytes[off + 3],
        ]));
        let amt = u64::from_le_bytes([
            bytes[off + 4],
            bytes[off + 5],
            bytes[off + 6],
            bytes[off + 7],
            bytes[off + 8],
            bytes[off + 9],
            bytes[off + 10],
            bytes[off + 11],
        ]);
        off += 12;
        if amt == 0 {
            return Err(CommitGateError::CorruptAuxState);
        }
        if let Some(prev) = prev_bonded_acc {
            if acc <= prev {
                return Err(CommitGateError::CorruptAuxState);
            }
        }
        bonded_sum = bonded_sum
            .checked_add(amt)
            .ok_or(CommitGateError::CorruptAuxState)?;
        prev_bonded_acc = Some(acc);
        bonded_balances.insert(acc, amt);
    }
    let _ = bonded_sum;
    let mut sov_raw = [0u8; SovereignKernelCommitment::CANONICAL_BYTES];
    sov_raw.copy_from_slice(&bytes[off..off + SovereignKernelCommitment::CANONICAL_BYTES]);
    let sovereign = SovereignKernelCommitment::from_verified_bytes(&sov_raw)?;

    Ok((
        turnstiles,
        pop_replay_nonces,
        slashed_accounts,
        spent_shield_nullifiers,
        bonded_balances,
        sovereign,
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
    next_bonded_balances: BTreeMap<AccountId, u64>,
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
/// All Express transfers, account creations, staking bonds/unbonds (`HIGH-02`), shielded pool
/// openings (`MED-02`), shielded deposits, and shielded withdrawals are atomically committed into
/// `tx_root` and `aux_state_root` (`CRIT-01`, `CRIT-02`, `CRITICAL-01`).
pub struct WaveProposal<'a> {
    pub proposed_header_hash: [u8; 32],
    /// Optional claimed canonical 351-byte post-state header (`CRITICAL-01`).
    ///
    /// Proves that `qc` cryptographically committed to THIS exact `WaveProposal` at `height + 1`
    /// extending `prev_header_hash` BEFORE any deterministic failure may trip permanent
    /// `SafetyFreezeState::Frozen`. If `None` (or mismatched), validation failures return
    /// non-freezing `CommitGateError::UnboundPayload`.
    pub claimed_header_bytes: Option<[u8; KERNEL_HEADER_BYTES]>,
    pub new_height: u64,
    pub new_view: u64,
    /// Per-validator slashing actions `(validator_account_id, slash_burn_amount)` (`HIGH-02`).
    /// Marks each account in `slashed_accounts` and burns `slash_burn_amount` strictly from that
    /// exact validator's own `bonded_balances[validator_account_id]`.
    pub slash_actions: &'a [(AccountId, u64)],
    /// Authenticated per-account unbonding requests (`HIGH-02`), each burning an OTS leaf and
    /// debiting strictly from `bonded_balances[account_id]`.
    pub unbond_txs: &'a [VerifiedAuth<UnbondTx>],
    /// Authenticated per-account bonding requests (`HIGH-02`), each burning an OTS leaf on
    /// `sender_id` and crediting strictly `bonded_balances[sender_id]`.
    pub bond_txs: &'a [VerifiedAuth<BondTx>],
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
            .saturating_add(self.unbond_txs.len())
            .saturating_add(self.bond_txs.len())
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
    bonded_balances: BTreeMap<AccountId, u64>,
    sovereign_crypto_policy: CryptoSuitePolicy,
    sovereign_assets: Box<AssetPolicyRegistry>,
    sovereign_turnstiles: Box<MultiSubnetTurnstileRouter>,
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
            bonded_balances: BTreeMap::new(),
            sovereign_crypto_policy: CryptoSuitePolicy::default_v6(),
            sovereign_assets: Box::new(AssetPolicyRegistry::new()),
            sovereign_turnstiles: Box::new(MultiSubnetTurnstileRouter::new()),
        })
    }

    /// Restore a kernel from verified persisted header, ledger, turnstiles, PoP replay nonces,
    /// slashed validator set, spent shield withdrawal nullifiers, and per-account bonded balances
    /// (`CRIT-01`, `CRIT-02`, `CRIT-R2-04`, `HIGH-02`).
    ///
    /// Strictly verifies:
    /// - `header.verify_invariants()`
    /// - `ledger.express_balances_sum() == header.express_balances_sum`
    /// - `turnstiles.total_locked() == header.shielded_total_locked`
    /// - `ct_eq_32(&turnstiles.draining_pools_root(), &header.draining_pools_root)`
    /// - `sum(bonded_balances) == header.supply.total_bonded` and all bonded accounts exist (`HIGH-02`)
    /// - `ct_eq_32(&compute_aux_state_root(&aux_bytes), &header.aux_state_root)` (`CRIT-02`)
    #[allow(clippy::too_many_arguments)]
    pub fn from_verified_boot_state(
        header: KernelStateHeader,
        ledger: SealedShardLedger,
        turnstiles: TurnstileRegistry,
        pop_replay_nonces: BTreeSet<[u8; 32]>,
        slashed_accounts: BTreeSet<AccountId>,
        spent_shield_nullifiers: BTreeSet<[u8; 32]>,
        bonded_balances: BTreeMap<AccountId, u64>,
        boot_nonce: [u8; 32],
    ) -> Result<Self, CommitGateError> {
        Self::from_verified_boot_state_with_sovereign(
            header,
            ledger,
            turnstiles,
            pop_replay_nonces,
            slashed_accounts,
            spent_shield_nullifiers,
            bonded_balances,
            SovereignKernelCommitment::default_v6(),
            boot_nonce,
        )
    }

    /// Restore a kernel from verified persisted state including its authenticated v6.0
    /// [`SovereignKernelCommitment`] (`SLICE-A-06`), restoring `sovereign_crypto_policy`
    /// and strictly verifying sovereign registry roots against `header.aux_state_root`.
    #[allow(clippy::too_many_arguments)]
    pub fn from_verified_boot_state_with_sovereign(
        header: KernelStateHeader,
        ledger: SealedShardLedger,
        turnstiles: TurnstileRegistry,
        pop_replay_nonces: BTreeSet<[u8; 32]>,
        slashed_accounts: BTreeSet<AccountId>,
        spent_shield_nullifiers: BTreeSet<[u8; 32]>,
        bonded_balances: BTreeMap<AccountId, u64>,
        sovereign: SovereignKernelCommitment,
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
        let Some(bonded_sum) = sum_bonded_balances(&bonded_balances) else {
            return Err(CommitGateError::ConservationMismatch);
        };
        if bonded_sum != header.supply.total_bonded {
            return Err(CommitGateError::ConservationMismatch);
        }
        for (&acc, &amt) in &bonded_balances {
            if amt == 0 || ledger.addr_of(acc).is_none() {
                return Err(CommitGateError::CorruptAuxState);
            }
        }
        let sovereign_assets = Box::new(AssetPolicyRegistry::new());
        let sovereign_turnstiles = Box::new(MultiSubnetTurnstileRouter::new());
        if !ct_eq_32(&sovereign.asset_registry_root, &sovereign_assets.state_root())
            || !ct_eq_32(
                &sovereign.subnet_turnstiles_root,
                &sovereign_turnstiles.state_root(),
            )
        {
            return Err(CommitGateError::CorruptAuxState);
        }
        let aux_bytes = encode_aux_state_bytes_with_sovereign(
            &turnstiles,
            &pop_replay_nonces,
            &slashed_accounts,
            &spent_shield_nullifiers,
            &bonded_balances,
            &sovereign,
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
            bonded_balances,
            sovereign_crypto_policy: sovereign.crypto_policy,
            sovereign_assets,
            sovereign_turnstiles,
        })
    }

    /// Active v6.0 crypto-suite policy enforced by this kernel (`F-06`).
    #[inline(always)]
    pub const fn sovereign_crypto_policy(&self) -> CryptoSuitePolicy {
        self.sovereign_crypto_policy
    }

    /// Validate a `(version, raw_suite)` wire pair against the kernel's active [`CryptoSuitePolicy`].
    #[inline]
    pub const fn validate_crypto_suite(
        &self,
        version: u16,
        raw_suite: u16,
    ) -> Result<CryptoSuiteId, CryptoSuiteError> {
        self.sovereign_crypto_policy.validate(version, raw_suite)
    }

    /// Borrow the kernel-owned immutable multi-asset policy registry (`F-06`).
    #[inline(always)]
    pub fn sovereign_assets(&self) -> &AssetPolicyRegistry {
        &self.sovereign_assets
    }

    /// Borrow the kernel-owned isolated multi-subnet turnstile router (`F-06`).
    #[inline(always)]
    pub fn sovereign_turnstiles(&self) -> &MultiSubnetTurnstileRouter {
        &self.sovereign_turnstiles
    }

    /// Compute the current authenticated [`SovereignKernelCommitment`] bound into `aux_state_root`.
    pub fn sovereign_commitment(&self) -> SovereignKernelCommitment {
        SovereignKernelCommitment {
            crypto_policy: self.sovereign_crypto_policy,
            asset_registry_root: self.sovereign_assets.state_root(),
            subnet_turnstiles_root: self.sovereign_turnstiles.state_root(),
        }
    }

    /// Encode current auxiliary state (`TurnstileRegistry`, `pop_replay_nonces`,
    /// `slashed_accounts`, `spent_shield_nullifiers`, `bonded_balances`, and v6.0
    /// [`SovereignKernelCommitment`]) for durable persistence.
    pub fn encode_aux_state_bytes(&self) -> Vec<u8> {
        let commitment = self.sovereign_commitment();
        encode_aux_state_bytes_with_sovereign(
            &self.turnstiles,
            &self.pop_replay_nonces,
            &self.slashed_accounts,
            &self.spent_shield_nullifiers,
            &self.bonded_balances,
            &commitment,
        )
    }

    /// Complete or anchor the Boot Catch-Up Barrier (`CRIT-R2-04`, `HIGH-01`, `HIGH-05`, `KRN-03`)
    /// using `>= params.threshold` (`>= 2f + 1`) fresh-nonce active-committee acks strictly bound
    /// to `(chain_id, shard_id, boot_nonce, committee_root)`.
    ///
    /// - If `peer_tip_height == self.header.height`: verifies `peer_tip_qc_hash` against local
    ///   header hash and transitions to `BootMode::Active`.
    /// - If `peer_tip_height < self.header.height`: fails closed with `BootAckMismatch` (`KRN-03`),
    ///   never blindly promoting a lone node claiming to be ahead of a `2f + 1` quorum.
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
        if verified_tip.peer_tip_height < self.header.height {
            return Err(CommitGateError::ProofToken(
                ProofTokenError::BootAckMismatch,
            ));
        }
        let local_hash = self.header.compute_header_hash();
        if !ct_eq_32(&verified_tip.peer_tip_qc_hash, &local_hash) {
            return Err(CommitGateError::ProofToken(
                ProofTokenError::BootAckMismatch,
            ));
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

    /// Return `QuorumSignedInvalidState` ONLY when `quorum_bound == true` (proving `>= threshold`
    /// committee validators cryptographically signed a canonically-bound header for this exact
    /// proposal at `height + 1` extending `prev_header_hash`); otherwise roll back and return
    /// non-freezing `CommitGateError::UnboundPayload` (`CRITICAL-01`).
    fn fail_or_freeze(
        &mut self,
        quorum_bound: bool,
        reason_code: u16,
        qc_digest: [u8; 32],
    ) -> CommitGateError {
        if quorum_bound {
            self.build_freeze_error(reason_code, qc_digest)
        } else {
            self.rollback_ledger_and_mst();
            CommitGateError::UnboundPayload
        }
    }

    /// Map a ledger error inside staging: `LedgerError::CapacityExhausted` is ALWAYS a local
    /// non-freezing error (`HIGH-04`), while consensus-invalid ledger errors freeze ONLY if
    /// `quorum_bound == true` (`CRITICAL-01`).
    fn map_stage_ledger_err(
        &mut self,
        quorum_bound: bool,
        err: LedgerError,
        reason_code: u16,
        qc_digest: [u8; 32],
    ) -> CommitGateError {
        if matches!(err, LedgerError::CapacityExhausted) {
            self.rollback_ledger_and_mst();
            CommitGateError::LocalCapacityExhausted
        } else {
            self.fail_or_freeze(quorum_bound, reason_code, qc_digest)
        }
    }

    /// Stage a permanent safety freeze upon an explicit cryptographic BFT equivocation proof:
    /// two verified `PhaseHeaderFinality` QCs from the active committee at the exact same height
    /// (matching `chain_id`, `shard_id`, `epoch`, `active_committee_root`) signing two distinct
    /// header digests (`CRITICAL-01`).
    pub fn stage_equivocation_freeze(
        &mut self,
        qc_a: &VerifiedQuorumCert<PhaseHeaderFinality>,
        qc_b: &VerifiedQuorumCert<PhaseHeaderFinality>,
    ) -> Result<StagedFreezeCommit, CommitGateError> {
        if matches!(self.header.freeze_state, SafetyFreezeState::Frozen { .. }) {
            return Err(CommitGateError::KernelFrozen(self.header.freeze_state));
        }
        if self.staged_nonce.is_some() {
            return Err(CommitGateError::StageAlreadyInFlight);
        }
        let ctx_a = qc_a.context();
        let ctx_b = qc_b.context();
        if ctx_a.chain_id != self.header.chain_id
            || ctx_b.chain_id != self.header.chain_id
            || ctx_a.shard_id != self.header.shard_id
            || ctx_b.shard_id != self.header.shard_id
            || ctx_a.epoch != self.header.epoch
            || ctx_b.epoch != self.header.epoch
            || !ct_eq_32(&qc_a.committee_root(), &self.header.active_committee_root)
            || !ct_eq_32(&qc_b.committee_root(), &self.header.active_committee_root)
            || qc_a.height() != qc_b.height()
            || ct_eq_32(&qc_a.digest(), &qc_b.digest())
        {
            return Err(CommitGateError::UnboundPayload);
        }
        let mut h = Sha3_256::new();
        h.update(b"VRNM-EQUIVOCATION-EVIDENCE-V1");
        h.update(&qc_a.height().to_le_bytes());
        h.update(&qc_a.view().to_le_bytes());
        h.update(&qc_a.digest());
        h.update(&qc_b.view().to_le_bytes());
        h.update(&qc_b.digest());
        let evidence = h.finalize();
        match self.build_freeze_error(101, evidence) {
            CommitGateError::QuorumSignedInvalidState { freeze_staged, .. } => Ok(freeze_staged),
            other => Err(other),
        }
    }

    fn validate_bond_auth(&self, auth: &VerifiedAuth<BondTx>) -> Result<BondTx, CommitGateError> {
        let ctx = auth.context();
        let tx = *auth.payload();
        if ctx.domain != DomainTag::BondStakeAuth
            || ctx.chain_id != self.header.chain_id
            || ctx.shard_id != self.header.shard_id
            || ctx.epoch != self.header.epoch
            || auth.ots_leaf() != tx.ots_leaf
            || tx.amount == 0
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

    fn validate_unbond_auth(
        &self,
        auth: &VerifiedAuth<UnbondTx>,
    ) -> Result<UnbondTx, CommitGateError> {
        let ctx = auth.context();
        let tx = *auth.payload();
        if ctx.domain != DomainTag::UnbondStakeAuth
            || ctx.chain_id != self.header.chain_id
            || ctx.shard_id != self.header.shard_id
            || ctx.epoch != self.header.epoch
            || auth.ots_leaf() != tx.ots_leaf
            || tx.amount == 0
        {
            return Err(CommitGateError::InvalidAuthContext);
        }
        let Some(acct_addr) = self.ledger.addr_of(tx.account_id) else {
            return Err(CommitGateError::Ledger(LedgerError::InvalidAccountId));
        };
        if !ct_eq_32(&acct_addr, &auth.signer_addr()) {
            return Err(CommitGateError::InvalidAuthContext);
        }
        Ok(tx)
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
        // Step 0a: Check qc.digest() == proposed_header_hash, committee_root,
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

        // Step 0b (CRITICAL-01): Stale historical replay or out-of-order future height
        // NEVER freezes L1!
        let Some(expected_height) = self.header.height.checked_add(1) else {
            return Err(CommitGateError::StaleOrOutOfOrderHeight);
        };
        if proposal.new_height != expected_height {
            return Err(CommitGateError::StaleOrOutOfOrderHeight);
        }

        // Step 0c (CRITICAL-01): Verify canonical header binding BEFORE ever permitting a freeze.
        // Only when `claimed_header_bytes` hashes to `qc.digest()` AND commits to THIS exact
        // `(chain_id, shard_id, expected_height, new_view, prev_header_hash, active_committee_root,
        // compute_wave_ops_root(proposal))` is `qc` cryptographically proven to bind `proposal`!
        let expected_tx_root = compute_wave_ops_root(proposal);
        let prev_header_hash = self.header.compute_header_hash();
        let quorum_bound_to_proposal = if let Some(ref raw_claimed) = proposal.claimed_header_bytes {
            if !ct_eq_32(&compute_header_hash_from_bytes(raw_claimed), &qc.digest()) {
                return Err(CommitGateError::UnboundPayload);
            }
            let claimed = parse_claimed_header_binding(raw_claimed);
            if claimed.chain_id != self.header.chain_id
                || claimed.shard_id != self.header.shard_id
                || claimed.height != expected_height
                || claimed.view != proposal.new_view
                || !ct_eq_32(&claimed.prev_header_hash, &prev_header_hash)
                || !ct_eq_32(
                    &claimed.active_committee_root,
                    &self.header.active_committee_root,
                )
                || !ct_eq_32(&claimed.tx_root, &expected_tx_root)
            {
                return Err(CommitGateError::UnboundPayload);
            }
            true
        } else {
            false
        };

        // Step 0d (CRITICAL-01): Advance and verify monotonic BFT LockState.
        // ViewRegression from a delayed lower-view Finality QC returns non-freezing StaleView!
        // Only ConflictingLockAtSameView (two verified QCs at same (height, view) with distinct
        // tags, proving >= f + 1 Byzantine equivocation) triggers SafetyFreezeState::Frozen.
        let mut next_lock_state = self.lock_state;
        let qc_tag16 = header_tag_16(&qc.digest());
        match next_lock_state.try_lock(
            qc.height(),
            qc.view(),
            qc_tag16,
            qc.signer_count(),
            qc.bft_params(),
        ) {
            Ok(()) => {}
            Err(BftSmError::ViewRegression) => return Err(CommitGateError::StaleView),
            Err(BftSmError::InvalidHeightTransition) => {
                return Err(CommitGateError::StaleOrOutOfOrderHeight);
            }
            Err(BftSmError::ConflictingLockAtSameView) => {
                return Err(self.build_freeze_error(101, qc.digest()));
            }
            Err(_) => return Err(CommitGateError::UnboundPayload),
        }
        match next_lock_state.try_commit(
            qc.height(),
            qc.view(),
            qc_tag16,
            qc.signer_count(),
            qc.bft_params(),
        ) {
            Ok(()) => {}
            Err(BftSmError::ViewRegression) => return Err(CommitGateError::StaleView),
            Err(BftSmError::InvalidHeightTransition) => {
                return Err(CommitGateError::StaleOrOutOfOrderHeight);
            }
            Err(_) => return Err(CommitGateError::UnboundPayload),
        }

        if let Some((ops, regs, inputs)) = proposal.circuit_ops {
            if validate_circuit_budget(ops, regs, inputs).is_err() {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 102, qc.digest()));
            }
        }
        if let Some((commit_h, beacon_h, receipt_nonce)) = proposal.pop_submission {
            if commit_h >= beacon_h || self.pop_replay_nonces.contains(&receipt_nonce) {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 103, qc.digest()));
            }
        }

        self.ledger.begin_staged_wave();
        self.staged_mst_checkpointed = false;
        let mut next = self.header;
        let mut next_turnstiles = self.turnstiles.clone();
        let mut next_slashed = self.slashed_accounts.clone();
        let mut next_spent_nulls = self.spent_shield_nullifiers.clone();
        let mut next_bonded = self.bonded_balances.clone();

        // 1. Fraud & Slashing STRICTLY BEFORE Unbonding Payouts (per-validator custody, HIGH-02)!
        for &(acc, burn_amt) in proposal.slash_actions {
            if self.ledger.addr_of(acc).is_none() {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 104, qc.digest()));
            }
            next_slashed.insert(acc);
            if burn_amt > 0 {
                let cur_bond = next_bonded.get(&acc).copied().unwrap_or(0);
                let Some(rem) = cur_bond.checked_sub(burn_amt) else {
                    return Err(self.fail_or_freeze(quorum_bound_to_proposal, 104, qc.digest()));
                };
                if next.supply.slash_and_burn_bond(burn_amt).is_err() {
                    return Err(self.fail_or_freeze(quorum_bound_to_proposal, 104, qc.digest()));
                }
                if rem == 0 {
                    next_bonded.remove(&acc);
                } else {
                    next_bonded.insert(acc, rem);
                }
            }
        }

        // 2a. Authenticated Per-Account Unbonding Payouts (forbidding any slashed validator,
        // burning an OTS leaf, and debiting STRICTLY from bonded_balances[account_id], HIGH-02)!
        for auth_unbond in proposal.unbond_txs {
            let Ok(tx) = self.validate_unbond_auth(auth_unbond) else {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 105, qc.digest()));
            };
            if next_slashed.contains(&tx.account_id) {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 105, qc.digest()));
            }
            let cur_bond = next_bonded.get(&tx.account_id).copied().unwrap_or(0);
            let Some(rem) = cur_bond.checked_sub(tx.amount) else {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 105, qc.digest()));
            };
            if next.supply.unbond(tx.amount).is_err() {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 105, qc.digest()));
            }
            if let Err(err) = self.ledger.credit_existing_with_ots_staged(
                tx.account_id,
                tx.amount,
                tx.ots_leaf,
            ) {
                return Err(self.map_stage_ledger_err(
                    quorum_bound_to_proposal,
                    err,
                    105,
                    qc.digest(),
                ));
            }
            if rem == 0 {
                next_bonded.remove(&tx.account_id);
            } else {
                next_bonded.insert(tx.account_id, rem);
            }
        }

        // 2b. Authenticated Per-Account Bonding (requiring VerifiedAuth<BondTx> + OTS leaf burn
        // and crediting STRICTLY bonded_balances[sender_id], HIGH-02)!
        for auth_bond in proposal.bond_txs {
            let Ok(tx) = self.validate_bond_auth(auth_bond) else {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 106, qc.digest()));
            };
            if next.supply.bond(tx.amount).is_err() {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 106, qc.digest()));
            }
            if let Err(err) = self.ledger.debit_existing_with_ots_staged(
                tx.sender_id,
                tx.amount,
                tx.ots_leaf,
            ) {
                return Err(self.map_stage_ledger_err(
                    quorum_bound_to_proposal,
                    err,
                    106,
                    qc.digest(),
                ));
            }
            let cur_bond = next_bonded.get(&tx.sender_id).copied().unwrap_or(0);
            let Some(new_bond) = cur_bond.checked_add(tx.amount) else {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 106, qc.digest()));
            };
            next_bonded.insert(tx.sender_id, new_bond);
        }

        // 3a. Epoch Mint
        if let Some((mint_ep, recip)) = proposal.mint_epoch {
            if mint_ep != self.header.epoch {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 107, qc.digest()));
            }
            let Ok(subsidy) = next.supply.mint_epoch(mint_ep) else {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 107, qc.digest()));
            };
            if let Err(err) = self.ledger.credit_existing_staged(recip, subsidy) {
                return Err(self.map_stage_ledger_err(
                    quorum_bound_to_proposal,
                    err,
                    107,
                    qc.digest(),
                ));
            }
        }

        // 3b. Authenticated Hot Express Transfers + Cold CreateAndFundAccount
        let mut verified_express: Vec<ExpressTx> = Vec::with_capacity(proposal.express_txs.len());
        for auth_tx in proposal.express_txs {
            match self.validate_express_auth(auth_tx) {
                Ok(tx) => verified_express.push(tx),
                Err(_) => {
                    return Err(self.fail_or_freeze(quorum_bound_to_proposal, 108, qc.digest()));
                }
            }
        }
        let wave_summary = match self
            .ledger
            .execute_wave_hot(&verified_express, proposal.fee_recipient)
        {
            Ok(s) => s,
            Err(err) => {
                return Err(self.map_stage_ledger_err(
                    quorum_bound_to_proposal,
                    err,
                    108,
                    qc.digest(),
                ));
            }
        };
        if wave_summary.total_fees_burned > 0
            && next
                .supply
                .burn_from_liquid(wave_summary.total_fees_burned)
                .is_err()
        {
            return Err(self.fail_or_freeze(quorum_bound_to_proposal, 108, qc.digest()));
        }
        for auth_c_tx in proposal.create_and_fund_txs {
            let Ok(c_tx) = self.validate_create_auth(auth_c_tx) else {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 109, qc.digest()));
            };
            let (_, burned) = match self
                .ledger
                .apply_create_and_fund_account(&c_tx, proposal.fee_recipient)
            {
                Ok(v) => v,
                Err(err) => {
                    return Err(self.map_stage_ledger_err(
                        quorum_bound_to_proposal,
                        err,
                        109,
                        qc.digest(),
                    ));
                }
            };
            if burned > 0 && next.supply.burn_from_liquid(burned).is_err() {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 109, qc.digest()));
            }
        }

        // 3c. Wave-Gated Shielded Pool Openings (`MED-02`)
        for &cap in proposal.open_pools {
            if next_turnstiles.open_pool(cap).is_err() {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 118, qc.digest()));
            }
        }

        // 3d. Authenticated Shielded Deposits & Withdrawals with OTS + Nullifier Anti-Replay (`CRIT-01`)
        for auth_dep in proposal.shield_deposits {
            let Ok(dep) = self.validate_deposit_auth(auth_dep) else {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 110, qc.digest()));
            };
            if next_turnstiles.deposit(dep.pool_id, dep.amount).is_err() {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 110, qc.digest()));
            }
            if let Err(err) = self
                .ledger
                .debit_existing_with_ots_staged(dep.sender_id, dep.amount, dep.ots_leaf)
            {
                return Err(self.map_stage_ledger_err(
                    quorum_bound_to_proposal,
                    err,
                    110,
                    qc.digest(),
                ));
            }
        }
        for auth_wd in proposal.shield_withdrawals {
            let Ok(req) = self.validate_withdraw_auth(auth_wd, proposal.new_height) else {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 111, qc.digest()));
            };
            if !next_spent_nulls.insert(req.withdraw_nullifier) {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 111, qc.digest()));
            }
            if next_turnstiles.withdraw(req.pool_id, req.amount).is_err() {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 111, qc.digest()));
            }
            if let Err(err) = self.ledger.credit_existing_with_ots_staged(
                req.recipient_id,
                req.amount,
                req.ots_leaf,
            ) {
                return Err(self.map_stage_ledger_err(
                    quorum_bound_to_proposal,
                    err,
                    111,
                    qc.digest(),
                ));
            }
        }
        for &pid in proposal.spdz_f1_rotations {
            // f=1 SPDZ abort rotates spdz_epoch WITHOUT freezing L1 or flipping drain_only!
            // KRN-06: Reject nonexistent/draining pool IDs or spdz_epoch overflow explicitly.
            if next_turnstiles.rotate_spdz_epoch(pid).is_err() {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 119, qc.digest()));
            }
        }
        for anomaly in proposal.spdz_solvency_anomalies {
            if self.validate_anomaly_context(anomaly).is_err()
                || next_turnstiles.freeze_pool_on_anomaly(anomaly).is_err()
            {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 112, qc.digest()));
            }
        }

        // 4. Two-Phase Epoch Barrier (HIGH-08)
        if let Some(action) = proposal.epoch_barrier {
            match (next.epoch_phase, action) {
                (EpochPhase::Active(e), EpochBarrierAction::BeginResharingDrain) => {
                    let Some(next_e) = e.checked_add(1) else {
                        return Err(self.fail_or_freeze(quorum_bound_to_proposal, 113, qc.digest()));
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
                _ => {
                    return Err(self.fail_or_freeze(quorum_bound_to_proposal, 113, qc.digest()));
                }
            }
        }

        // Optional Checkpoint MST fold (O(k log N), asserting mst.root_sum() == express_balances_sum)
        if proposal.commit_checkpoint_mst {
            let Ok((mst_root, mst_sum)) = self.ledger.commit_checkpoint_mst() else {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 114, qc.digest()));
            };
            self.staged_mst_checkpointed = true;
            if mst_sum != self.ledger.express_balances_sum() {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 114, qc.digest()));
            }
            next.mst_root = mst_root;
        }

        if sum_bonded_balances(&next_bonded) != Some(next.supply.total_bonded) {
            return Err(self.fail_or_freeze(quorum_bound_to_proposal, 116, qc.digest()));
        }

        let mut next_pop_nonces = self.pop_replay_nonces.clone();
        if let Some((_, _, nonce)) = proposal.pop_submission {
            next_pop_nonces.insert(nonce);
        }

        let sovereign_commitment = self.sovereign_commitment();
        let state_bytes = encode_aux_state_bytes_with_sovereign(
            &next_turnstiles,
            &next_pop_nonces,
            &next_slashed,
            &next_spent_nulls,
            &next_bonded,
            &sovereign_commitment,
        );

        next.height = proposal.new_height;
        next.view = proposal.new_view;
        next.manifest_seq = self.header.manifest_seq.saturating_add(1);
        next.express_balances_sum = self.ledger.express_balances_sum();
        next.shielded_total_locked = match next_turnstiles.total_locked() {
            Ok(v) => v,
            Err(_) => {
                return Err(self.fail_or_freeze(quorum_bound_to_proposal, 115, qc.digest()));
            }
        };
        next.tx_root = expected_tx_root;
        next.draining_pools_root = next_turnstiles.draining_pools_root();
        next.aux_state_root = compute_aux_state_root(&state_bytes);
        next.prev_header_hash = prev_header_hash;

        if next.verify_invariants().is_err() {
            return Err(self.fail_or_freeze(quorum_bound_to_proposal, 116, qc.digest()));
        }

        let computed_hash = next.compute_header_hash();
        if !ct_eq_32(&computed_hash, &proposal.proposed_header_hash) {
            return Err(self.fail_or_freeze(quorum_bound_to_proposal, 117, qc.digest()));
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
            next_bonded_balances: next_bonded,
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
        self.bonded_balances = staged.next_bonded_balances;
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
    pub fn bonded_balances(&self) -> &BTreeMap<AccountId, u64> { &self.bonded_balances }
    pub fn bonded_balance_of(&self, id: AccountId) -> u64 {
        self.bonded_balances.get(&id).copied().unwrap_or(0)
    }

    /// Dry-run a candidate wave proposal to compute its exact deterministic next
    /// [`KernelStateHeader`] (and hash) for QC signing, then infallibly roll back all
    /// ledger mutations without modifying committed state.
    pub fn preview_candidate_header(
        &mut self,
        proposal: &WaveProposal<'_>,
    ) -> Result<KernelStateHeader, CommitGateError> {
        if self.staged_nonce.is_some() {
            return Err(CommitGateError::StageAlreadyInFlight);
        }
        if matches!(self.header.freeze_state, SafetyFreezeState::Frozen { .. }) {
            return Err(CommitGateError::KernelFrozen(self.header.freeze_state));
        }
        if matches!(self.boot_mode, BootMode::BootSyncOnly { .. }) {
            return Err(CommitGateError::BootSyncRequired);
        }
        let Some(expected_height) = self.header.height.checked_add(1) else {
            return Err(CommitGateError::StaleOrOutOfOrderHeight);
        };
        if proposal.new_height != expected_height {
            return Err(CommitGateError::StaleOrOutOfOrderHeight);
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

        let prev_header_hash = self.header.compute_header_hash();
        self.ledger.begin_staged_wave();
        let res = (|| -> Result<KernelStateHeader, CommitGateError> {
            let mut next = self.header;
            let mut next_turnstiles = self.turnstiles.clone();
            let mut next_slashed = self.slashed_accounts.clone();
            let mut next_spent_nulls = self.spent_shield_nullifiers.clone();
            let mut next_bonded = self.bonded_balances.clone();

            let map_led = |e: LedgerError| match e {
                LedgerError::CapacityExhausted => CommitGateError::LocalCapacityExhausted,
                other => CommitGateError::Ledger(other),
            };

            for &(acc, burn_amt) in proposal.slash_actions {
                if self.ledger.addr_of(acc).is_none() {
                    return Err(CommitGateError::Ledger(LedgerError::InvalidAccountId));
                }
                next_slashed.insert(acc);
                if burn_amt > 0 {
                    let cur_bond = next_bonded.get(&acc).copied().unwrap_or(0);
                    let rem = cur_bond
                        .checked_sub(burn_amt)
                        .ok_or(CommitGateError::InsufficientBondedBalance)?;
                    next.supply
                        .slash_and_burn_bond(burn_amt)
                        .map_err(CommitGateError::Supply)?;
                    if rem == 0 {
                        next_bonded.remove(&acc);
                    } else {
                        next_bonded.insert(acc, rem);
                    }
                }
            }
            for auth_unbond in proposal.unbond_txs {
                let tx = self.validate_unbond_auth(auth_unbond)?;
                if next_slashed.contains(&tx.account_id) {
                    return Err(CommitGateError::SlashedValidatorUnbond);
                }
                let cur_bond = next_bonded.get(&tx.account_id).copied().unwrap_or(0);
                let rem = cur_bond
                    .checked_sub(tx.amount)
                    .ok_or(CommitGateError::InsufficientBondedBalance)?;
                next.supply
                    .unbond(tx.amount)
                    .map_err(CommitGateError::Supply)?;
                self.ledger
                    .credit_existing_with_ots_staged(tx.account_id, tx.amount, tx.ots_leaf)
                    .map_err(map_led)?;
                if rem == 0 {
                    next_bonded.remove(&tx.account_id);
                } else {
                    next_bonded.insert(tx.account_id, rem);
                }
            }
            for auth_bond in proposal.bond_txs {
                let tx = self.validate_bond_auth(auth_bond)?;
                next.supply
                    .bond(tx.amount)
                    .map_err(CommitGateError::Supply)?;
                self.ledger
                    .debit_existing_with_ots_staged(tx.sender_id, tx.amount, tx.ots_leaf)
                    .map_err(map_led)?;
                let cur_bond = next_bonded.get(&tx.sender_id).copied().unwrap_or(0);
                let new_bond = cur_bond
                    .checked_add(tx.amount)
                    .ok_or(CommitGateError::Supply(SupplyError::ArithmeticOverflow))?;
                next_bonded.insert(tx.sender_id, new_bond);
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
                next_turnstiles
                    .rotate_spdz_epoch(pid)
                    .map_err(CommitGateError::Turnstile)?;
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
            if sum_bonded_balances(&next_bonded) != Some(next.supply.total_bonded) {
                return Err(CommitGateError::ConservationMismatch);
            }
            let mut next_pop_nonces = self.pop_replay_nonces.clone();
            if let Some((_, _, nonce)) = proposal.pop_submission {
                next_pop_nonces.insert(nonce);
            }
            let sovereign_commitment = self.sovereign_commitment();
            let state_bytes = encode_aux_state_bytes_with_sovereign(
                &next_turnstiles,
                &next_pop_nonces,
                &next_slashed,
                &next_spent_nulls,
                &next_bonded,
                &sovereign_commitment,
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
            next.prev_header_hash = prev_header_hash;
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

    #[allow(clippy::too_many_arguments)]
    fn sign_prepare_qc(
        chain_id: u64,
        epoch: u64,
        height: u64,
        view: u64,
        digest: [u8; 32],
        comm_root: [u8; 32],
        signers: &[PqSignerKey; 4],
        pubkeys: &[[u8; 32]; 4],
        leaf: u64,
    ) -> VerifiedQuorumCert<PhasePrepare> {
        let params = compute_bft_params(4).unwrap();
        let ctx = ReplayContext::new(chain_id, 0, epoch, 0, DomainTag::BftVotePrepare);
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

    #[allow(clippy::too_many_arguments)]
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

    fn empty_proposal(height: u64, view: u64) -> WaveProposal<'static> {
        WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: height,
            new_view: view,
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
        }
    }

    /// Build canonically-bound raw header bytes for a proposal (used to simulate a malicious
    /// `>= 2f+1` Byzantine quorum genuinely signing an invalid proposal at `height + 1`).
    fn forge_quorum_bound_header_bytes(
        parent: &KernelStateHeader,
        proposal: &WaveProposal<'_>,
    ) -> [u8; KERNEL_HEADER_BYTES] {
        let mut h = *parent;
        h.height = proposal.new_height;
        h.view = proposal.new_view;
        h.manifest_seq = parent.manifest_seq.saturating_add(1);
        h.tx_root = compute_wave_ops_root(proposal);
        h.prev_header_hash = parent.compute_header_hash();
        h.to_canonical_bytes()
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

        // CRITICAL-01: An unprivileged peer (f = 0) injecting an unauthorized slash_actions entry
        // alongside good_qc MUST return non-freezing UnboundPayload (NEVER freeze L1!), both when
        // claimed_header_bytes is None AND when good_cand bytes are attached!
        let mut tampered_prop = empty_proposal(1, 0);
        tampered_prop.proposed_header_hash = good_prop.proposed_header_hash;
        tampered_prop.express_txs = &express_slice;
        tampered_prop.slash_actions = &[(AccountId(1), 0)];
        assert!(matches!(
            engine.stage_wave(&tampered_prop, &good_qc),
            Err(CommitGateError::UnboundPayload)
        ));
        assert_eq!(engine.header().freeze_state(), SafetyFreezeState::Active);
        tampered_prop.claimed_header_bytes = Some(cand.to_canonical_bytes());
        assert!(matches!(
            engine.stage_wave(&tampered_prop, &good_qc),
            Err(CommitGateError::UnboundPayload)
        ));
        assert_eq!(engine.header().freeze_state(), SafetyFreezeState::Active);
        // LOW-01: After rollback on stage error, ledger.mst_root() MUST match committed header!
        assert_eq!(engine.ledger().mst_root(), engine.header().mst_root());
        assert_eq!(
            engine.ledger().mst_root_sum(),
            engine.header().express_balances_sum()
        );

        // CRITICAL-01: Out-of-order future height (h = 2 when local is 0) returns non-freezing
        // StaleOrOutOfOrderHeight and NEVER freezes!
        let future_qc = sign_qc(1, 0, 2, 0, [0x22u8; 32], comm_root, &signers, &pubkeys, 3);
        let mut future_prop = empty_proposal(2, 0);
        future_prop.proposed_header_hash = [0x22u8; 32];
        assert!(matches!(
            engine.stage_wave(&future_prop, &future_qc),
            Err(CommitGateError::StaleOrOutOfOrderHeight)
        ));
        assert_eq!(engine.header().freeze_state(), SafetyFreezeState::Active);

        // CRITICAL-01: Delayed lower-view Finality QC (view 0) arriving after a local higher-view
        // Prepare QC lock (view 1) returns non-freezing StaleView and NEVER freezes!
        let mut good_v1 = empty_proposal(1, 1);
        good_v1.express_txs = &express_slice;
        let cand_v1 = engine.preview_candidate_header(&good_v1).unwrap();
        good_v1.proposed_header_hash = cand_v1.compute_header_hash();
        good_v1.claimed_header_bytes = Some(cand_v1.to_canonical_bytes());
        let higher_prep = sign_prepare_qc(
            1,
            0,
            1,
            1,
            good_v1.proposed_header_hash,
            comm_root,
            &signers,
            &pubkeys,
            4,
        );
        engine.record_prepare_qc(&higher_prep).unwrap();
        assert!(matches!(
            engine.stage_wave(&good_prop, &good_qc),
            Err(CommitGateError::StaleView)
        ));
        assert_eq!(engine.header().freeze_state(), SafetyFreezeState::Active);

        // Now commit valid wave 1 at view 1 on `engine` (matching lock view 1).
        let good_qc_v1 = sign_qc(
            1,
            0,
            1,
            1,
            good_v1.proposed_header_hash,
            comm_root,
            &signers,
            &pubkeys,
            5,
        );
        let staged = engine.stage_wave(&good_v1, &good_qc_v1).unwrap();
        let nonce = staged.commit_nonce();
        engine.finalize_staged_infallible(staged, nonce);
        assert_eq!(engine.header().height(), 1);
        assert_eq!(engine.lock_state().committed_height, 1);

        // CRITICAL-01: Replaying historical finalized wave 1 at height 1 MUST return non-freezing
        // StaleOrOutOfOrderHeight!
        assert!(matches!(
            engine.stage_wave(&good_v1, &good_qc_v1),
            Err(CommitGateError::StaleOrOutOfOrderHeight)
        ));
        assert_eq!(engine.header().freeze_state(), SafetyFreezeState::Active);

        // CRITICAL-01: ONLY when >= threshold Byzantine validators genuinely sign a canonically-
        // bound claimed header (extending prev_header_hash at height + 1 with matching tx_root)
        // for an invalid transition does the kernel trip QuorumSignedInvalidState!
        let mut bad_quorum_prop = empty_proposal(2, 0);
        bad_quorum_prop.pop_submission = Some((5, 5, [0xEEu8; 32])); // invalid commit_h >= beacon_h
        let forged_hdr = forge_quorum_bound_header_bytes(engine.header(), &bad_quorum_prop);
        let forged_hash = compute_header_hash_from_bytes(&forged_hdr);
        bad_quorum_prop.proposed_header_hash = forged_hash;
        bad_quorum_prop.claimed_header_bytes = Some(forged_hdr);
        let forged_qc = sign_qc(1, 0, 2, 0, forged_hash, comm_root, &signers, &pubkeys, 6);
        assert!(matches!(
            engine.stage_wave(&bad_quorum_prop, &forged_qc),
            Err(CommitGateError::QuorumSignedInvalidState { reason_code: 103, .. })
        ));
    }

    #[test]
    fn test_high02_authenticated_bond_unbond_and_per_account_custody() {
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
        engine.try_reserve_for_wave(0, 16).unwrap();

        // Bob cannot forge a BondTx signed by Bob's key to drain Alice's AccountId(0)!
        let bond_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BondStakeAuth);
        let steal_bond = BondTx {
            sender_id: AccountId(0), // Alice's account!
            amount: 50_000,
            ots_leaf: 0,
        };
        let bob_sig = bob
            .sign_auth(0, &bond_ctx, &steal_bond.canonical_payload_digest())
            .unwrap();
        let forged_auth = VerifiedAuth::verify_and_mint(
            steal_bond,
            bond_ctx,
            DomainTag::BondStakeAuth,
            bob.signer_addr(),
            &bob.public_key(),
            0,
            &bob_sig,
        )
        .unwrap();
        let forged_slice = [forged_auth];
        let mut steal_prop = empty_proposal(1, 0);
        steal_prop.bond_txs = &forged_slice;
        assert!(matches!(
            engine.preview_candidate_header(&steal_prop),
            Err(CommitGateError::InvalidAuthContext)
        ));

        // Legitimate authenticated bonds: Alice bonds 20,000 (leaf 0), Bob bonds 10,000 (leaf 0).
        let alice_bond = BondTx {
            sender_id: AccountId(0),
            amount: 20_000,
            ots_leaf: 0,
        };
        let alice_bond_sig = alice
            .sign_auth(0, &bond_ctx, &alice_bond.canonical_payload_digest())
            .unwrap();
        let alice_bond_auth = VerifiedAuth::verify_and_mint(
            alice_bond,
            bond_ctx,
            DomainTag::BondStakeAuth,
            alice.signer_addr(),
            &alice.public_key(),
            0,
            &alice_bond_sig,
        )
        .unwrap();
        let bob_bond = BondTx {
            sender_id: AccountId(1),
            amount: 10_000,
            ots_leaf: 0,
        };
        let bob_bond_sig = bob
            .sign_auth(0, &bond_ctx, &bob_bond.canonical_payload_digest())
            .unwrap();
        let bob_bond_auth = VerifiedAuth::verify_and_mint(
            bob_bond,
            bond_ctx,
            DomainTag::BondStakeAuth,
            bob.signer_addr(),
            &bob.public_key(),
            0,
            &bob_bond_sig,
        )
        .unwrap();
        let bond_slice = [alice_bond_auth.clone(), bob_bond_auth];
        let mut p1 = empty_proposal(1, 0);
        p1.bond_txs = &bond_slice;
        let cand1 = engine.preview_candidate_header(&p1).unwrap();
        p1.proposed_header_hash = cand1.compute_header_hash();
        p1.claimed_header_bytes = Some(cand1.to_canonical_bytes());
        let qc1 = sign_qc(1, 0, 1, 0, p1.proposed_header_hash, comm_root, &signers, &pubkeys, 0);
        let st1 = engine.stage_wave(&p1, &qc1).unwrap();
        let n1 = st1.commit_nonce();
        engine.finalize_staged_infallible(st1, n1);
        assert_eq!(engine.bonded_balance_of(AccountId(0)), 20_000);
        assert_eq!(engine.bonded_balance_of(AccountId(1)), 10_000);
        assert_eq!(engine.header().supply().total_bonded, 30_000);

        // Replaying Alice's BondTx (ots_leaf 0) MUST fail!
        let replay_bond = [alice_bond_auth];
        let mut p2_replay = empty_proposal(2, 0);
        p2_replay.bond_txs = &replay_bond;
        assert!(engine.preview_candidate_header(&p2_replay).is_err());

        // Bob CANNOT unbond more than Bob's own 10,000 bonded balance (cannot steal Alice's 20,000)!
        let unbond_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::UnbondStakeAuth);
        let over_unbond = UnbondTx {
            account_id: AccountId(1),
            amount: 15_000,
            ots_leaf: 1,
        };
        let over_sig = bob
            .sign_auth(1, &unbond_ctx, &over_unbond.canonical_payload_digest())
            .unwrap();
        let over_auth = VerifiedAuth::verify_and_mint(
            over_unbond,
            unbond_ctx,
            DomainTag::UnbondStakeAuth,
            bob.signer_addr(),
            &bob.public_key(),
            1,
            &over_sig,
        )
        .unwrap();
        let over_slice = [over_auth];
        let mut p2_over = empty_proposal(2, 0);
        p2_over.unbond_txs = &over_slice;
        assert!(matches!(
            engine.preview_candidate_header(&p2_over),
            Err(CommitGateError::InsufficientBondedBalance)
        ));

        // Slashing Bob for 12,000 (exceeding Bob's own 10,000 bond) MUST fail (cannot touch Alice's bond)!
        let mut p2_over_slash = empty_proposal(2, 0);
        p2_over_slash.slash_actions = &[(AccountId(1), 12_000)];
        assert!(matches!(
            engine.preview_candidate_header(&p2_over_slash),
            Err(CommitGateError::InsufficientBondedBalance)
        ));

        // Slashing Bob for 6,000 AND Alice unbonding 8,000 of Alice's own bond succeeds cleanly,
        // while Bob (now slashed) is blocked from unbonding Bob's remaining 4,000!
        let alice_unbond = UnbondTx {
            account_id: AccountId(0),
            amount: 8_000,
            ots_leaf: 1,
        };
        let alice_unbond_sig = alice
            .sign_auth(1, &unbond_ctx, &alice_unbond.canonical_payload_digest())
            .unwrap();
        let alice_unbond_auth = VerifiedAuth::verify_and_mint(
            alice_unbond,
            unbond_ctx,
            DomainTag::UnbondStakeAuth,
            alice.signer_addr(),
            &alice.public_key(),
            1,
            &alice_unbond_sig,
        )
        .unwrap();
        let alice_unbond_slice = [alice_unbond_auth];
        let mut p2 = empty_proposal(2, 0);
        p2.slash_actions = &[(AccountId(1), 6_000)];
        p2.unbond_txs = &alice_unbond_slice;
        let cand2 = engine.preview_candidate_header(&p2).unwrap();
        p2.proposed_header_hash = cand2.compute_header_hash();
        p2.claimed_header_bytes = Some(cand2.to_canonical_bytes());
        let qc2 = sign_qc(1, 0, 2, 0, p2.proposed_header_hash, comm_root, &signers, &pubkeys, 1);
        let st2 = engine.stage_wave(&p2, &qc2).unwrap();
        let n2 = st2.commit_nonce();
        engine.finalize_staged_infallible(st2, n2);
        assert_eq!(engine.bonded_balance_of(AccountId(0)), 12_000);
        assert_eq!(engine.bonded_balance_of(AccountId(1)), 4_000);
        assert_eq!(engine.header().supply().total_bonded, 16_000);

        // Slashed Bob trying to unbond remaining 4,000 MUST fail with SlashedValidatorUnbond!
        let bob_unbond = UnbondTx {
            account_id: AccountId(1),
            amount: 4_000,
            ots_leaf: 1,
        };
        let bob_unbond_sig = bob
            .sign_auth(1, &unbond_ctx, &bob_unbond.canonical_payload_digest())
            .unwrap();
        let bob_unbond_auth = VerifiedAuth::verify_and_mint(
            bob_unbond,
            unbond_ctx,
            DomainTag::UnbondStakeAuth,
            bob.signer_addr(),
            &bob.public_key(),
            1,
            &bob_unbond_sig,
        )
        .unwrap();
        let bob_unbond_slice = [bob_unbond_auth];
        let mut p3_slashed = empty_proposal(3, 0);
        p3_slashed.unbond_txs = &bob_unbond_slice;
        assert!(matches!(
            engine.preview_candidate_header(&p3_slashed),
            Err(CommitGateError::SlashedValidatorUnbond)
        ));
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

    #[test]
    fn test_krn01_context_or_withdraw_qc_swap_never_freezes_l1() {
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
        let (evil_signers, evil_pubkeys, evil_comm_root) =
            make_sorted_committee([[91u8; 32], [92u8; 32], [93u8; 32], [94u8; 32]]);
        let alice = PqSignerKey::from_seed([0xA1u8; 32], 4).unwrap();
        let bob = PqSignerKey::from_seed([0xB2u8; 32], 4).unwrap();
        let accts = [(alice.signer_addr(), 100_000), (bob.signer_addr(), 100_000)];

        // Variant B: Burner-account VerifiedAuth::context() swap on ExpressTx MUST change
        // compute_wave_ops_root and fail Step 0c with non-freezing UnboundPayload!
        let mut eng_b = KernelEngine::from_genesis(1, comm_root, &accts).unwrap();
        let tx = ExpressTx {
            sender_id: AccountId(0),
            recipient_id: AccountId(1),
            amount: 500,
            fee: 10,
            ots_leaf: 0,
        };
        let good_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::ExpressTxAuth);
        let good_sig = alice
            .sign_auth(0, &good_ctx, &tx.canonical_payload_digest())
            .unwrap();
        let good_auth = VerifiedAuth::verify_and_mint(
            tx,
            good_ctx,
            DomainTag::ExpressTxAuth,
            alice.signer_addr(),
            &alice.public_key(),
            0,
            &good_sig,
        )
        .unwrap();
        let good_slice = [good_auth];
        let mut honest_p = empty_proposal(1, 0);
        honest_p.express_txs = &good_slice;
        let cand_hdr = eng_b.preview_candidate_header(&honest_p).unwrap();
        let cand_bytes = cand_hdr.to_canonical_bytes();
        let cand_hash = cand_hdr.compute_header_hash();
        let honest_qc = sign_qc(1, 0, 1, 0, cand_hash, comm_root, &signers, &pubkeys, 0);

        let bad_ctx = ReplayContext::new(1, 0, 999, 0, DomainTag::ExpressTxAuth);
        let bad_sig = alice
            .sign_auth(0, &bad_ctx, &tx.canonical_payload_digest())
            .unwrap();
        let bad_auth = VerifiedAuth::verify_and_mint(
            tx,
            bad_ctx,
            DomainTag::ExpressTxAuth,
            alice.signer_addr(),
            &alice.public_key(),
            0,
            &bad_sig,
        )
        .unwrap();
        let bad_slice = [bad_auth];
        let mut poisoned_p = empty_proposal(1, 0);
        poisoned_p.express_txs = &bad_slice;
        poisoned_p.proposed_header_hash = cand_hash;
        poisoned_p.claimed_header_bytes = Some(cand_bytes);
        assert_ne!(
            compute_wave_ops_root(&honest_p),
            compute_wave_ops_root(&poisoned_p),
            "KRN-01: VerifiedAuth::context() swap MUST alter compute_wave_ops_root"
        );
        assert!(matches!(
            eng_b.stage_wave(&poisoned_p, &honest_qc),
            Err(CommitGateError::UnboundPayload)
        ));
        assert_eq!(eng_b.header().freeze_state(), SafetyFreezeState::Active);

        // Variant A: Anonymous zero-key withdraw_qc swap with throwaway committee MUST change
        // compute_wave_ops_root and fail Step 0c with non-freezing UnboundPayload!
        let mut eng_a = KernelEngine::from_genesis(1, comm_root, &accts).unwrap();
        // Wave 1: open pool 1 + deposit 10_000
        let open_caps = [50_000u64];
        let dep = ShieldDepositTx {
            sender_id: AccountId(0),
            pool_id: ShieldedPoolId(1),
            amount: 10_000,
            ots_leaf: 0,
        };
        let dep_ctx = ReplayContext::new(1, 0, 0, 1, DomainTag::ShieldDepositAuth);
        let dep_sig = alice
            .sign_auth(0, &dep_ctx, &dep.canonical_payload_digest())
            .unwrap();
        let dep_auth = VerifiedAuth::verify_and_mint(
            dep,
            dep_ctx,
            DomainTag::ShieldDepositAuth,
            alice.signer_addr(),
            &alice.public_key(),
            0,
            &dep_sig,
        )
        .unwrap();
        let dep_slice = [dep_auth];
        let mut p1 = empty_proposal(1, 0);
        p1.open_pools = &open_caps;
        p1.shield_deposits = &dep_slice;
        let h1 = eng_a.preview_candidate_header(&p1).unwrap().compute_header_hash();
        p1.proposed_header_hash = h1;
        let qc1 = sign_qc(1, 0, 1, 0, h1, comm_root, &signers, &pubkeys, 1);
        let st1 = eng_a.stage_wave(&p1, &qc1).unwrap();
        let n1 = st1.commit_nonce();
        eng_a.finalize_staged_infallible(st1, n1);

        // Wave 2: legitimate shield withdrawal
        let wd = ShieldWithdrawTx {
            recipient_id: AccountId(1),
            pool_id: ShieldedPoolId(1),
            amount: 500,
            ots_leaf: 0,
            withdraw_nullifier: [0x55u8; 32],
        };
        let wd_ctx = ReplayContext::new(1, 0, 0, 1, DomainTag::ShieldWithdrawAuth);
        let wd_sig = bob
            .sign_auth(0, &wd_ctx, &wd.canonical_payload_digest())
            .unwrap();
        let wd_auth = VerifiedAuth::verify_and_mint(
            wd,
            wd_ctx,
            DomainTag::ShieldWithdrawAuth,
            bob.signer_addr(),
            &bob.public_key(),
            0,
            &wd_sig,
        )
        .unwrap();
        let honest_wd_qc = sign_withdraw_qc(
            1,
            0,
            ShieldedPoolId(1),
            2,
            0,
            wd_auth.payload_digest(),
            comm_root,
            &signers,
            &pubkeys,
            2,
        );
        let honest_wd_slice = [AuthenticatedShieldWithdraw {
            auth: wd_auth.clone(),
            withdraw_qc: honest_wd_qc,
        }];
        let mut p2_honest = empty_proposal(2, 0);
        p2_honest.shield_withdrawals = &honest_wd_slice;
        let h2_hdr = eng_a.preview_candidate_header(&p2_honest).unwrap();
        let h2_bytes = h2_hdr.to_canonical_bytes();
        let h2_hash = h2_hdr.compute_header_hash();
        let qc2 = sign_qc(1, 0, 2, 0, h2_hash, comm_root, &signers, &pubkeys, 3);

        // Attacker with 0 keys generates throwaway committee QC over exact same (digest, height, view)!
        let fake_wd_qc = sign_withdraw_qc(
            1,
            0,
            ShieldedPoolId(1),
            2,
            0,
            wd_auth.payload_digest(),
            evil_comm_root,
            &evil_signers,
            &evil_pubkeys,
            0,
        );
        let poisoned_wd_slice = [AuthenticatedShieldWithdraw {
            auth: wd_auth,
            withdraw_qc: fake_wd_qc,
        }];
        let mut p2_poisoned = empty_proposal(2, 0);
        p2_poisoned.shield_withdrawals = &poisoned_wd_slice;
        p2_poisoned.proposed_header_hash = h2_hash;
        p2_poisoned.claimed_header_bytes = Some(h2_bytes);
        assert_ne!(
            compute_wave_ops_root(&p2_honest),
            compute_wave_ops_root(&p2_poisoned),
            "KRN-01: withdraw_qc committee_root swap MUST alter compute_wave_ops_root"
        );
        assert!(matches!(
            eng_a.stage_wave(&p2_poisoned, &qc2),
            Err(CommitGateError::UnboundPayload)
        ));
        assert_eq!(
            eng_a.header().freeze_state(),
            SafetyFreezeState::Active,
            "KRN-01: Variant A anonymous withdraw_qc swap MUST NOT freeze L1"
        );
    }

    #[test]
    fn test_krn02_skipped_mint_epoch_rotation_never_bricks_future_minting() {
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
        let alice = PqSignerKey::from_seed([0xA1u8; 32], 4).unwrap();
        let mut eng = KernelEngine::from_genesis(1, comm_root, &[(alice.signer_addr(), 1_000)]).unwrap();

        let commit_empty_step = |eng: &mut KernelEngine,
                                 h: u64,
                                 ep: u64,
                                 barrier: Option<EpochBarrierAction>,
                                 mint: Option<(u64, AccountId)>,
                                 leaf: u64| {
            let mut p = empty_proposal(h, 0);
            p.epoch_barrier = barrier;
            p.mint_epoch = mint;
            let cand = eng.preview_candidate_header(&p).unwrap();
            p.proposed_header_hash = cand.compute_header_hash();
            p.claimed_header_bytes = Some(cand.to_canonical_bytes());
            let qc = sign_qc(1, ep, h, 0, p.proposed_header_hash, comm_root, &signers, &pubkeys, leaf);
            let st = eng.stage_wave(&p, &qc).unwrap();
            let nonce = st.commit_nonce();
            eng.finalize_staged_infallible(st, nonce);
        };

        // Rotate epoch 0 -> 1 WITHOUT minting epoch 0.
        commit_empty_step(&mut eng, 1, 0, Some(EpochBarrierAction::BeginResharingDrain), None, 0);
        commit_empty_step(&mut eng, 2, 0, Some(EpochBarrierAction::FinalizeEpochRotation), None, 1);
        assert_eq!(eng.header().epoch(), 1);
        assert_eq!(eng.header().supply().last_minted_epoch, None);

        // Minting epoch 1 after skipping epoch 0 MUST succeed!
        commit_empty_step(&mut eng, 3, 1, None, Some((1, AccountId(0))), 2);
        assert_eq!(eng.header().supply().last_minted_epoch, Some(1));
        assert!(eng.header().supply().total_minted > 0);

        // Rotate epoch 1 -> 2 -> 3 skipping epoch 2 mint, then mint epoch 3.
        commit_empty_step(&mut eng, 4, 1, Some(EpochBarrierAction::BeginResharingDrain), None, 3);
        commit_empty_step(&mut eng, 5, 1, Some(EpochBarrierAction::FinalizeEpochRotation), None, 4);
        commit_empty_step(&mut eng, 6, 2, Some(EpochBarrierAction::BeginResharingDrain), None, 5);
        commit_empty_step(&mut eng, 7, 2, Some(EpochBarrierAction::FinalizeEpochRotation), None, 6);
        assert_eq!(eng.header().epoch(), 3);
        commit_empty_step(&mut eng, 8, 3, None, Some((3, AccountId(0))), 7);
        assert_eq!(eng.header().supply().last_minted_epoch, Some(3));
        assert_eq!(eng.header().freeze_state(), SafetyFreezeState::Active);
    }

    #[test]
    fn test_krn03_complete_boot_sync_rejects_f_plus_1_and_local_ahead_of_quorum() {
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
        let params = compute_bft_params(4).unwrap();
        let alice = PqSignerKey::from_seed([0xA1u8; 32], 4).unwrap();
        let mut eng = KernelEngine::from_genesis(1, comm_root, &[(alice.signer_addr(), 10_000)]).unwrap();

        // Advance to height 2.
        for h in 1..=2u64 {
            let mut p = empty_proposal(h, 0);
            let cand = eng.preview_candidate_header(&p).unwrap();
            p.proposed_header_hash = cand.compute_header_hash();
            let qc = sign_qc(1, 0, h, 0, p.proposed_header_hash, comm_root, &signers, &pubkeys, h);
            let st = eng.stage_wave(&p, &qc).unwrap();
            let nonce = st.commit_nonce();
            eng.finalize_staged_infallible(st, nonce);
        }
        let h2_hash = eng.header().compute_header_hash();
        let h1_hash = eng.header().prev_header_hash();
        let boot_nonce = [0x44u8; 32];
        let rebooted_ledger = SealedShardLedger::from_verified_snapshot_bytes(
            &eng.ledger().encode_dirty_snapshot_bytes(),
        )
        .unwrap();
        let mut rebooted = KernelEngine::from_verified_boot_state(
            *eng.header(),
            rebooted_ledger,
            eng.turnstiles().clone(),
            eng.pop_replay_nonces().clone(),
            eng.slashed_accounts().clone(),
            eng.spent_shield_nullifiers().clone(),
            eng.bonded_balances().clone(),
            boot_nonce,
        )
        .unwrap();

        let boot_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BootStatusAck);
        let qc_h1 = sign_qc(1, 0, 1, 0, h1_hash, comm_root, &signers, &pubkeys, 5);
        let qc_h2 = sign_qc(1, 0, 2, 0, h2_hash, comm_root, &signers, &pubkeys, 6);

        let mk_ack = |vid: u64, leaf: u64, h: u64, hash: [u8; 32], qc: VerifiedQuorumCert<PhaseHeaderFinality>| {
            let sig = signers[vid as usize]
                .sign_boot_ack(leaf, &boot_ctx, vid, &boot_nonce, h, &hash, &comm_root)
                .unwrap();
            BootStatusAck::verify_and_mint_with_tip_qc(
                vid, boot_ctx, boot_nonce, h, hash, comm_root, &pubkeys, &sig, qc,
            )
            .unwrap()
        };

        // 1. Only f + 1 = 2 acks at height 2 MUST fail with QuorumNotMet!
        let a0_h2 = mk_ack(0, 7, 2, h2_hash, qc_h2);
        let a1_h2 = mk_ack(1, 7, 2, h2_hash, qc_h2);
        assert!(matches!(
            rebooted.complete_boot_sync_with_acks(&[a0_h2, a1_h2], params, BootQuorumMode::ActiveCommitteeCatchUp),
            Err(CommitGateError::ProofToken(ProofTokenError::QuorumNotMet))
        ));

        // 2. 2f + 1 = 3 acks at stale height 1 < local height 2 MUST fail closed (BootAckMismatch)!
        let a0_h1 = mk_ack(0, 8, 1, h1_hash, qc_h1);
        let a1_h1 = mk_ack(1, 8, 1, h1_hash, qc_h1);
        let a2_h1 = mk_ack(2, 8, 1, h1_hash, qc_h1);
        assert!(matches!(
            rebooted.complete_boot_sync_with_acks(&[a0_h1, a1_h1, a2_h1], params, BootQuorumMode::ActiveCommitteeCatchUp),
            Err(CommitGateError::ProofToken(ProofTokenError::BootAckMismatch))
        ));
        assert!(matches!(rebooted.boot_mode(), BootMode::BootSyncOnly { .. }));

        // 3. 2f + 1 = 3 acks at exact matching height 2 + hash MUST unlock Active!
        let a2_h2 = mk_ack(2, 7, 2, h2_hash, qc_h2);
        assert!(matches!(
            rebooted.complete_boot_sync_with_acks(
                &[a0_h2, a1_h2, a2_h2],
                params,
                BootQuorumMode::ActiveCommitteeCatchUp,
            ),
            Ok(2)
        ));
        assert_eq!(rebooted.boot_mode(), BootMode::Active);
    }

    #[test]
    fn test_krn05_preview_candidate_header_rejects_when_stage_in_flight() {
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
        let alice = PqSignerKey::from_seed([0xA1u8; 32], 4).unwrap();
        let bob = PqSignerKey::from_seed([0xB2u8; 32], 4).unwrap();
        let mut eng = KernelEngine::from_genesis(
            1,
            comm_root,
            &[(alice.signer_addr(), 10_000), (bob.signer_addr(), 5_000)],
        )
        .unwrap();

        let tx = ExpressTx {
            sender_id: AccountId(0),
            recipient_id: AccountId(1),
            amount: 1_000,
            fee: 10,
            ots_leaf: 0,
        };
        let ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::ExpressTxAuth);
        let sig = alice.sign_auth(0, &ctx, &tx.canonical_payload_digest()).unwrap();
        let auth = VerifiedAuth::verify_and_mint(
            tx, ctx, DomainTag::ExpressTxAuth, alice.signer_addr(), &alice.public_key(), 0, &sig,
        )
        .unwrap();
        let txs = [auth];
        let mut prop = empty_proposal(1, 0);
        prop.express_txs = &txs;
        let cand = eng.preview_candidate_header(&prop).unwrap();
        prop.proposed_header_hash = cand.compute_header_hash();
        let qc = sign_qc(1, 0, 1, 0, prop.proposed_header_hash, comm_root, &signers, &pubkeys, 0);

        // Stage wave (leaving StagedKernelCommit in flight).
        let staged = eng.stage_wave(&prop, &qc).unwrap();
        // KRN-05: preview_candidate_header MUST return StageAlreadyInFlight without wiping undo_journal!
        assert!(matches!(
            eng.preview_candidate_header(&prop),
            Err(CommitGateError::StageAlreadyInFlight)
        ));
        // Rolling back staged commit MUST restore exact pre-wave balances!
        eng.rollback_staged_infallible(staged);
        assert_eq!(eng.ledger().balance_of(AccountId(0)), Some(10_000));
        assert_eq!(eng.ledger().balance_of(AccountId(1)), Some(5_000));
    }

    #[test]
    fn test_krn06_spdz_f1_rotations_rejects_invalid_pool_id() {
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
        let alice = PqSignerKey::from_seed([0xA1u8; 32], 4).unwrap();
        let mut eng = KernelEngine::from_genesis(1, comm_root, &[(alice.signer_addr(), 10_000)]).unwrap();

        let bad_rotations = [ShieldedPoolId(999)];
        let mut prop = empty_proposal(1, 0);
        prop.spdz_f1_rotations = &bad_rotations;

        // preview_candidate_header MUST explicitly fail with Turnstile(PoolNotFound) instead of no-op!
        assert!(matches!(
            eng.preview_candidate_header(&prop),
            Err(CommitGateError::Turnstile(vernam_primitives::turnstile::TurnstileError::PoolNotFound))
        ));

        // stage_wave MUST also reject invalid spdz_f1_rotations (non-freezing when unbound)!
        let fake_hash = [0x77u8; 32];
        prop.proposed_header_hash = fake_hash;
        let qc = sign_qc(1, 0, 1, 0, fake_hash, comm_root, &signers, &pubkeys, 0);
        assert!(matches!(
            eng.stage_wave(&prop, &qc),
            Err(CommitGateError::UnboundPayload)
        ));
        assert_eq!(eng.header().freeze_state(), SafetyFreezeState::Active);
    }

    #[test]
    fn test_aud_low01_manifest_rejects_noncanonical_padding_and_future_mint_epoch() {
        let mut hdr = KernelStateHeader::from_genesis(1, [0x11u8; 32]);
        hdr.epoch = 2;
        hdr.epoch_phase = EpochPhase::Active(2);
        hdr.verify_invariants().unwrap();

        let valid_raw = hdr.to_canonical_bytes();
        let decoded = KernelStateHeader::from_verified_manifest_bytes(&valid_raw, 1, 0).unwrap();
        assert_eq!(decoded, hdr);
        assert_eq!(decoded.to_canonical_bytes(), valid_raw);

        // Byte layout offsets:
        // freeze_tag=51, frozen_height=52..60, reason_code=60..62, evidence_digest=62..94
        // has_mint=134, mint_ep=135..143
        assert_eq!(valid_raw[51], 0);
        assert_eq!(valid_raw[134], 0);

        // 1. Non-zero frozen_height while freeze_tag == 0 MUST be rejected.
        let mut bad_fh = valid_raw;
        bad_fh[52..60].copy_from_slice(&1u64.to_le_bytes());
        assert!(matches!(
            KernelStateHeader::from_verified_manifest_bytes(&bad_fh, 1, 0),
            Err(CommitGateError::CorruptManifestHeader)
        ));

        // 2. Non-zero reason_code while freeze_tag == 0 MUST be rejected.
        let mut bad_rc = valid_raw;
        bad_rc[60..62].copy_from_slice(&7u16.to_le_bytes());
        assert!(matches!(
            KernelStateHeader::from_verified_manifest_bytes(&bad_rc, 1, 0),
            Err(CommitGateError::CorruptManifestHeader)
        ));

        // 3. Non-zero evidence_digest while freeze_tag == 0 MUST be rejected.
        let mut bad_ev = valid_raw;
        bad_ev[62] = 0xAA;
        assert!(matches!(
            KernelStateHeader::from_verified_manifest_bytes(&bad_ev, 1, 0),
            Err(CommitGateError::CorruptManifestHeader)
        ));

        // 4. Non-zero mint_ep while has_mint == 0 MUST be rejected.
        let mut bad_mint_pad = valid_raw;
        bad_mint_pad[135..143].copy_from_slice(&1u64.to_le_bytes());
        assert!(matches!(
            KernelStateHeader::from_verified_manifest_bytes(&bad_mint_pad, 1, 0),
            Err(CommitGateError::CorruptManifestHeader)
        ));

        // 5. last_minted_epoch > epoch MUST be rejected in verify_invariants and manifest decode.
        let mut bad_future_hdr = hdr;
        bad_future_hdr.supply.last_minted_epoch = Some(3);
        assert!(matches!(
            bad_future_hdr.verify_invariants(),
            Err(CommitGateError::InvalidEpochTransition)
        ));
        let bad_future_raw = bad_future_hdr.to_canonical_bytes();
        assert!(matches!(
            KernelStateHeader::from_verified_manifest_bytes(&bad_future_raw, 1, 0),
            Err(CommitGateError::InvalidEpochTransition)
        ));

        // 6. Valid last_minted_epoch <= epoch MUST be accepted.
        let mut ok_hdr = hdr;
        ok_hdr.supply.last_minted_epoch = Some(2);
        ok_hdr.verify_invariants().unwrap();
        let ok_raw = ok_hdr.to_canonical_bytes();
        let ok_decoded = KernelStateHeader::from_verified_manifest_bytes(&ok_raw, 1, 0).unwrap();
        assert_eq!(ok_decoded, ok_hdr);
    }

    #[test]
    fn test_slice_a06_sovereign_crypto_policy_preserved_across_boot_and_waves() {
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
        let eng = KernelEngine::from_genesis(1, comm_root, &[([1u8; 32], 10_000)]).unwrap();

        // Construct a persisted state with non-default strict_hybrid_v6() crypto policy.
        let strict_policy = CryptoSuitePolicy::strict_hybrid_v6();
        let strict_sov = SovereignKernelCommitment {
            crypto_policy: strict_policy,
            asset_registry_root: eng.sovereign_assets().state_root(),
            subnet_turnstiles_root: eng.sovereign_turnstiles().state_root(),
        };
        let aux_bytes = encode_aux_state_bytes_with_sovereign(
            eng.turnstiles(),
            eng.pop_replay_nonces(),
            eng.slashed_accounts(),
            eng.spent_shield_nullifiers(),
            eng.bonded_balances(),
            &strict_sov,
        );
        let (ts, pops, slashed, nulls, bonded, decoded_sov) =
            decode_aux_state_bytes(&aux_bytes).unwrap();
        assert_eq!(decoded_sov, strict_sov);

        let mut hdr = *eng.header();
        hdr.aux_state_root = compute_aux_state_root(&aux_bytes);

        let rebooted_ledger = SealedShardLedger::from_verified_snapshot_bytes(
            &eng.ledger().encode_dirty_snapshot_bytes(),
        )
        .unwrap();
        let mut rebooted = KernelEngine::from_verified_boot_state_with_sovereign(
            hdr,
            rebooted_ledger,
            ts,
            pops,
            slashed,
            nulls,
            bonded,
            decoded_sov,
            [0x11u8; 32],
        )
        .unwrap();

        // 1. Boot restored strict_hybrid_v6() instead of downgrading to default_v6()!
        assert_eq!(rebooted.sovereign_crypto_policy(), strict_policy);
        assert!(rebooted
            .validate_crypto_suite(
                vernam_primitives::crypto_suite::CRYPTO_SUITE_PROTOCOL_VERSION,
                CryptoSuiteId::WotsSha3_256.as_u16()
            )
            .is_err());

        // 2. preview_candidate_header and stage_wave preserve strict_hybrid_v6() in aux_state_root!
        let mut p1 = empty_proposal(1, 0);
        let cand = rebooted.preview_candidate_header(&p1).unwrap();
        p1.proposed_header_hash = cand.compute_header_hash();
        let qc1 = sign_qc(1, 0, 1, 0, p1.proposed_header_hash, comm_root, &signers, &pubkeys, 1);
        let staged = rebooted.stage_wave(&p1, &qc1).unwrap();
        let (_, _, _, _, _, staged_sov) = decode_aux_state_bytes(staged.state_bytes()).unwrap();
        assert_eq!(staged_sov.crypto_policy, strict_policy);
        assert_eq!(staged.next_header().aux_state_root(), cand.aux_state_root());
        let nonce = staged.commit_nonce();
        rebooted.finalize_staged_infallible(staged, nonce);
        assert_eq!(rebooted.sovereign_crypto_policy(), strict_policy);

        // 3. Mismatched sovereign asset/turnstile root fails boot closed with CorruptAuxState.
        let mut bad_sov = strict_sov;
        bad_sov.asset_registry_root[0] ^= 0xFF;
        let bad_aux = encode_aux_state_bytes_with_sovereign(
            eng.turnstiles(),
            eng.pop_replay_nonces(),
            eng.slashed_accounts(),
            eng.spent_shield_nullifiers(),
            eng.bonded_balances(),
            &bad_sov,
        );
        let mut bad_hdr = *eng.header();
        bad_hdr.aux_state_root = compute_aux_state_root(&bad_aux);
        let bad_ledger = SealedShardLedger::from_verified_snapshot_bytes(
            &eng.ledger().encode_dirty_snapshot_bytes(),
        )
        .unwrap();
        assert!(matches!(
            KernelEngine::from_verified_boot_state_with_sovereign(
                bad_hdr,
                bad_ledger,
                eng.turnstiles().clone(),
                eng.pop_replay_nonces().clone(),
                eng.slashed_accounts().clone(),
                eng.spent_shield_nullifiers().clone(),
                eng.bonded_balances().clone(),
                bad_sov,
                [0x22u8; 32],
            ),
            Err(CommitGateError::CorruptAuxState)
        ));
    }
}
