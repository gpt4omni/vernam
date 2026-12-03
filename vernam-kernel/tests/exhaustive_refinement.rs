#![forbid(unsafe_code)]

//! ASI-Gap-2 Exhaustive Compiled-Rust Refinement Suite for `vernam-kernel`:
//! Independent minimal Rust reference specification mirroring `formal/VernamKernel/CommitGate.lean`
//! and `formal/VernamKernel/SupplyTurnstile.lean`, differential-testing compiled:
//! - `ShieldedPoolLedger` + `TurnstileRegistry` + `SealedShardLedger` (4,800+ randomized &
//!   adversarial transitions, skipped-epoch mints, Q60 smooth decay parity, fee burns,
//!   active/draining shielded pools, and capacity-independent depth-32 MST root)
//! - `KernelEngine` (full PQ-authenticated waves covering transfers, `CreateAndFundAccount`,
//!   epoch barriers & skipped-epoch mints, canonical `Slash -> Unbond -> Bond` ordering,
//!   shielded open/deposit/withdraw/f=1 rotation/anomaly drain, unbound/swapped QC non-freezing
//!   rejection, stale-height/stale-view non-freezing rejection, and irreversible freeze monotonicity)
//! asserting bit-for-bit refinement equality on every single step!

use std::collections::{BTreeMap, BTreeSet};

use vernam_kernel::commit_gate::{
    AuthenticatedShieldWithdraw, BondTx, CommitGateError, EpochBarrierAction, EpochPhase,
    KERNEL_HEADER_BYTES, KernelEngine, SafetyFreezeState, ShieldDepositTx, ShieldWithdrawTx,
    UnbondTx, WaveProposal, compute_header_hash_from_bytes, compute_wave_ops_root,
};
use vernam_kernel::shard_ledger::{
    AccountId, CreateAndFundAccount, ExpressTx, MST_FIXED_DEPTH, SealedShardLedger,
    compute_account_leaf_hash, compute_mst_empty_hashes, compute_mst_internal_hash,
    empty_mst_leaf_hash,
};
use vernam_kernel::state_transition::{ShieldedPoolLedger, StateTransitionError};
use vernam_kernel::turnstile_registry::TurnstileRegistry;
use vernam_primitives::bft_sm::compute_bft_params;
use vernam_primitives::domains::{DomainTag, ReplayContext};
use vernam_primitives::field::{PublicField, SecretField};
use vernam_primitives::keccak256::Sha3_256;
use vernam_primitives::ots_window::MAX_OTS_JUMP;
use vernam_primitives::proof_tokens::{
    CanonicalAuthPayload, PhaseHeaderFinality, PhasePrepare, PhaseShieldWithdraw,
    PhaseTurnstileAudit, PqSignerKey, QuorumVoteInput, VerifiedAuth, VerifiedQuorumCert,
    compute_committee_root,
};
use vernam_primitives::spdz::{EpochTaintLatch, SpdzKernelError, verify_mac_residuals_with_token};
use vernam_primitives::supply::{
    INITIAL_EPOCH_REWARD, MAX_SUPPLY, MIN_ACCOUNT_RESERVE_VERN, MIN_BASE_FEE_VERN,
    SMOOTH_TAIL_REACHED_EPOCH, SupplyLedger, TAIL_EMISSION_FLOOR, VERN_PER_VRNM, epoch_reward,
    max_cumulative_supply_at_epoch, split_fee_burn,
};
use vernam_primitives::turnstile::{
    MAX_ACTIVE_POOLS, MIN_EPOCH_WITHDRAW_FLOOR, ShieldedPoolId, TurnstileError,
    TurnstileSolvencyAnomaly, compute_turnstile_audit_transcript_digest,
};

// ============================================================================
// Deterministic Zero-Dependency SplitMix64 PRNG
// ============================================================================

#[derive(Clone, Copy)]
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_range(&mut self, upper: u64) -> u64 {
        if upper == 0 {
            0
        } else {
            self.next_u64() % upper
        }
    }
}

// ============================================================================
// Independent Minimal Reference Specification (SupplyTurnstile.lean + CommitGate.lean)
// ============================================================================

const REF_Q60_SCALE: u128 = 1u128 << 60;
const REF_Q60_STEP: u128 = REF_Q60_SCALE - (REF_Q60_SCALE >> 14);
const REF_FEE_BURN_BPS: u128 = 2_000;
const REF_BPS_DENOM: u128 = 10_000;
const REF_VELOCITY_DIVISOR: u64 = 10;

/// Exact reference mirror of `SupplyTurnstile.lean::q60Mul`.
const fn ref_q60_mul(a: u128, b: u128) -> u128 {
    (a * b) / REF_Q60_SCALE
}

/// Exact reference mirror of `SupplyTurnstile.lean::smoothDecayFactorQ60`.
fn ref_smooth_decay_factor_q60(epoch: u64) -> u128 {
    if epoch == 0 {
        return REF_Q60_SCALE;
    }
    if epoch >= SMOOTH_TAIL_REACHED_EPOCH {
        return 0;
    }
    let mut acc = REF_Q60_SCALE;
    let mut base = REF_Q60_STEP;
    let mut exp = epoch;
    for _ in 0..18 {
        if exp == 0 {
            break;
        }
        if (exp & 1) == 1 {
            acc = ref_q60_mul(acc, base);
        }
        base = ref_q60_mul(base, base);
        exp >>= 1;
    }
    acc
}

/// Exact reference mirror of `SupplyTurnstile.lean::smoothEpochReward`.
fn ref_smooth_epoch_reward(epoch: u64) -> u64 {
    if epoch == 0 {
        return INITIAL_EPOCH_REWARD;
    }
    if epoch >= SMOOTH_TAIL_REACHED_EPOCH {
        return TAIL_EMISSION_FLOOR;
    }
    let factor = ref_smooth_decay_factor_q60(epoch);
    let decayed = ((INITIAL_EPOCH_REWARD as u128) * factor / REF_Q60_SCALE) as u64;
    decayed.max(TAIL_EMISSION_FLOOR)
}

/// Exact reference mirror of `SupplyTurnstile.lean::maxCumulativeSupplyAtEpoch`.
const fn ref_max_cumulative_supply_at_epoch(epoch: u64) -> u64 {
    if epoch < SMOOTH_TAIL_REACHED_EPOCH {
        MAX_SUPPLY
    } else {
        let tail_epochs = (epoch - SMOOTH_TAIL_REACHED_EPOCH).saturating_add(1);
        MAX_SUPPLY.saturating_add(tail_epochs.saturating_mul(TAIL_EMISSION_FLOOR))
    }
}

/// Exact reference mirror of `SupplyTurnstile.lean::splitFeeBurn`.
const fn ref_split_fee_burn(fee: u64) -> (u64, u64) {
    let burned = (((fee as u128) * REF_FEE_BURN_BPS) / REF_BPS_DENOM) as u64;
    (burned, fee - burned)
}

/// Exact reference mirror of `CommitGate.lean::OtsWindow`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct RefOtsWindow {
    hwm: u64,
    window: u64,
    spent: BTreeSet<u64>,
}

impl RefOtsWindow {
    fn empty() -> Self {
        Self {
            hwm: 0,
            window: 0,
            spent: BTreeSet::new(),
        }
    }

    fn consume_leaf(&mut self, leaf: u64) -> Result<(), ()> {
        if self.window == 0 {
            if leaf > MAX_OTS_JUMP {
                return Err(());
            }
            self.hwm = leaf;
            self.window = 1;
            assert!(self.spent.insert(leaf));
            return Ok(());
        }
        if leaf > self.hwm {
            let shift = leaf - self.hwm;
            if shift > MAX_OTS_JUMP {
                return Err(());
            }
            self.window = if shift >= 64 {
                1
            } else {
                (self.window << shift) | 1
            };
            self.hwm = leaf;
            assert!(self.spent.insert(leaf));
            Ok(())
        } else {
            let delta = self.hwm - leaf;
            if delta >= 64 {
                return Err(());
            }
            let mask = 1u64 << delta;
            if (self.window & mask) != 0 {
                return Err(());
            }
            self.window |= mask;
            assert!(self.spent.insert(leaf));
            Ok(())
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct RefAccount {
    addr: [u8; 32],
    balance: u64,
    ots: RefOtsWindow,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct RefActivePool {
    id: u64,
    locked: u64,
    locked_at_epoch_start: u64,
    withdrawn_this_epoch: u64,
    total_deposited: u64,
    total_withdrawn: u64,
    supply_cap: u64,
    spdz_epoch: u64,
}

impl RefActivePool {
    fn epoch_withdraw_limit(&self) -> u64 {
        MIN_EPOCH_WITHDRAW_FLOOR.max(self.locked_at_epoch_start / REF_VELOCITY_DIVISOR)
    }

    fn check_valid(&self) {
        assert_eq!(self.total_withdrawn + self.locked, self.total_deposited);
        assert!(self.locked <= self.supply_cap);
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct RefDrainingPool {
    id: u64,
    locked: u64,
    total_deposited: u64,
    total_withdrawn: u64,
    supply_cap: u64,
}

impl RefDrainingPool {
    fn check_valid(&self) {
        assert_eq!(self.total_withdrawn + self.locked, self.total_deposited);
        assert!(self.locked <= self.supply_cap);
    }
}

/// Independent reference sparse depth-32 Merkle Sum Tree matching `CommitGate` / `CRIT-03`.
fn ref_sparse_mst_root_and_sum(accounts: &[RefAccount]) -> ([u8; 32], u64) {
    let cap = accounts.len().max(1).next_power_of_two();
    let empty_hashes = compute_mst_empty_hashes();
    let mut level: Vec<([u8; 32], u64)> = Vec::with_capacity(cap);
    for idx in 0..cap {
        if idx < accounts.len() {
            let a = &accounts[idx];
            let lh = compute_account_leaf_hash(idx as u32, &a.addr, a.balance, a.ots.hwm, a.ots.window);
            level.push((lh, a.balance));
        } else {
            level.push((empty_mst_leaf_hash(), 0));
        }
    }
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len() / 2);
        for pair in level.chunks_exact(2) {
            let sum = pair[0].1.checked_add(pair[1].1).unwrap();
            let h = compute_mst_internal_hash(&pair[0].0, pair[0].1, &pair[1].0, pair[1].1);
            next.push((h, sum));
        }
        level = next;
    }
    let (mut acc, sum) = level[0];
    let mut depth = cap.trailing_zeros() as usize;
    while depth < MST_FIXED_DEPTH {
        acc = compute_mst_internal_hash(&acc, sum, &empty_hashes[depth], 0);
        depth += 1;
    }
    (acc, sum)
}

#[derive(Clone, Debug)]
struct RefKernelSpec {
    height: u64,
    epoch: u64,
    view: u64,
    manifest_seq: u64,
    epoch_phase: EpochPhase,
    freeze_state: SafetyFreezeState,
    supply: SupplyLedger,
    accounts: Vec<RefAccount>,
    bonded: BTreeMap<AccountId, u64>,
    slashed: BTreeSet<AccountId>,
    spent_shield_nullifiers: BTreeSet<[u8; 32]>,
    pop_nonces: BTreeSet<[u8; 32]>,
    active_pools: BTreeMap<u64, RefActivePool>,
    draining_pools: BTreeMap<u64, RefDrainingPool>,
    next_pool_id: u64,
    last_mst_root: [u8; 32],
}

impl RefKernelSpec {
    fn from_genesis(initial_accounts: &[([u8; 32], u64)]) -> Self {
        let mut accounts = Vec::with_capacity(initial_accounts.len());
        let mut total_init = 0u64;
        for &(addr, balance) in initial_accounts {
            accounts.push(RefAccount {
                addr,
                balance,
                ots: RefOtsWindow::empty(),
            });
            total_init += balance;
        }
        let (mst_root, mst_sum) = ref_sparse_mst_root_and_sum(&accounts);
        assert_eq!(mst_sum, total_init);
        Self {
            height: 0,
            epoch: 0,
            view: 0,
            manifest_seq: 0,
            epoch_phase: EpochPhase::Active(0),
            freeze_state: SafetyFreezeState::Active,
            supply: SupplyLedger {
                total_minted: total_init,
                circulating_supply: total_init,
                total_burned: 0,
                total_bonded: 0,
                liquid_supply: total_init,
                last_minted_epoch: None,
            },
            accounts,
            bonded: BTreeMap::new(),
            slashed: BTreeSet::new(),
            spent_shield_nullifiers: BTreeSet::new(),
            pop_nonces: BTreeSet::new(),
            active_pools: BTreeMap::new(),
            draining_pools: BTreeMap::new(),
            next_pool_id: 1,
            last_mst_root: mst_root,
        }
    }

    fn express_sum(&self) -> u64 {
        self.accounts.iter().map(|a| a.balance).sum()
    }

    fn total_shielded_locked(&self) -> u64 {
        let act: u64 = self.active_pools.values().map(|p| p.locked).sum();
        let drn: u64 = self.draining_pools.values().map(|d| d.locked).sum();
        act + drn
    }

    fn total_bonded_map(&self) -> u64 {
        self.bonded.values().copied().sum()
    }

    fn check_all_lean_invariants(&self) {
        assert_eq!(
            self.supply.circulating_supply + self.supply.total_burned,
            self.supply.total_minted,
            "Lean Invariant 1a: circulating + burned == minted"
        );
        assert_eq!(
            self.supply.liquid_supply + self.supply.total_bonded,
            self.supply.circulating_supply,
            "Lean Invariant 1b: liquid + bonded == circulating"
        );
        assert!(
            self.supply.total_minted <= ref_max_cumulative_supply_at_epoch(self.epoch),
            "Lean Invariant 1c: total_minted <= maxCumulativeSupplyAtEpoch"
        );
        assert_eq!(
            self.express_sum() + self.total_shielded_locked(),
            self.supply.liquid_supply,
            "Lean Invariant 1d: express + active + draining == liquid"
        );
        assert!(self.active_pools.len() <= MAX_ACTIVE_POOLS);
        for p in self.active_pools.values() {
            p.check_valid();
        }
        for d in self.draining_pools.values() {
            d.check_valid();
        }
        assert_eq!(
            self.total_bonded_map(),
            self.supply.total_bonded,
            "Lean Invariant 11: sum(bondedBalances) == totalBonded"
        );
        match self.epoch_phase {
            EpochPhase::Active(e) => assert_eq!(e, self.epoch),
            EpochPhase::ResharingDrain {
                from_epoch,
                to_epoch,
            } => {
                assert_eq!(from_epoch, self.epoch);
                assert_eq!(to_epoch, self.epoch + 1);
            }
        }
    }

    fn assert_refines_engine(&self, engine: &KernelEngine, label: &str) {
        self.check_all_lean_invariants();
        let hdr = engine.header();
        hdr.verify_invariants()
            .unwrap_or_else(|e| panic!("{label}: engine header invariants failed: {e:?}"));
        assert_eq!(hdr.height(), self.height, "{label}: height");
        assert_eq!(hdr.epoch(), self.epoch, "{label}: epoch");
        assert_eq!(hdr.view(), self.view, "{label}: view");
        assert_eq!(hdr.manifest_seq(), self.manifest_seq, "{label}: manifest_seq");
        assert_eq!(hdr.epoch_phase(), self.epoch_phase, "{label}: epoch_phase");
        assert_eq!(hdr.freeze_state(), self.freeze_state, "{label}: freeze_state");
        assert_eq!(hdr.supply(), self.supply, "{label}: supply");
        assert_eq!(
            hdr.express_balances_sum(),
            self.express_sum(),
            "{label}: express_balances_sum"
        );
        assert_eq!(
            hdr.shielded_total_locked(),
            self.total_shielded_locked(),
            "{label}: shielded_total_locked"
        );
        assert_eq!(hdr.mst_root(), self.last_mst_root, "{label}: mst_root");
        assert_eq!(
            engine.ledger().active_accounts(),
            self.accounts.len(),
            "{label}: active_accounts"
        );
        assert_eq!(
            engine.ledger().express_balances_sum(),
            self.express_sum(),
            "{label}: ledger express_balances_sum"
        );
        for (idx, ref_acct) in self.accounts.iter().enumerate() {
            let id = AccountId(idx as u32);
            assert_eq!(
                engine.ledger().balance_of(id),
                Some(ref_acct.balance),
                "{label}: account {idx} balance"
            );
            assert_eq!(
                engine.ledger().ots_hwm_of(id),
                Some(ref_acct.ots.hwm),
                "{label}: account {idx} ots_hwm"
            );
            assert_eq!(
                engine.ledger().ots_window_of(id),
                Some(ref_acct.ots.window),
                "{label}: account {idx} ots_window"
            );
            assert_eq!(
                engine.ledger().addr_of(id),
                Some(ref_acct.addr),
                "{label}: account {idx} addr"
            );
        }
        assert_eq!(
            engine.bonded_balances(),
            &self.bonded,
            "{label}: bonded_balances"
        );
        assert_eq!(
            engine.slashed_accounts(),
            &self.slashed,
            "{label}: slashed_accounts"
        );
        assert_eq!(
            engine.spent_shield_nullifiers(),
            &self.spent_shield_nullifiers,
            "{label}: spent_shield_nullifiers"
        );
        assert_eq!(
            engine.pop_replay_nonces(),
            &self.pop_nonces,
            "{label}: pop_replay_nonces"
        );
        assert_eq!(
            engine.turnstiles().active_pool_count(),
            self.active_pools.len(),
            "{label}: active_pool_count"
        );
        assert_eq!(
            engine.turnstiles().draining_pool_count(),
            self.draining_pools.len(),
            "{label}: draining_pool_count"
        );
        assert_eq!(
            engine.turnstiles().next_pool_id(),
            self.next_pool_id,
            "{label}: next_pool_id"
        );
        assert_eq!(
            engine.turnstiles().total_locked().unwrap(),
            self.total_shielded_locked(),
            "{label}: turnstiles total_locked"
        );
    }
}

// ============================================================================
// Cryptographic Test Helpers (PQ Signers, Committee, QCs, Anomalies)
// ============================================================================

fn make_sorted_committee(
    seeds: [[u8; 32]; 4],
    tree_height: u8,
) -> ([PqSignerKey; 4], [[u8; 32]; 4], [u8; 32]) {
    let mut signers = [
        PqSignerKey::from_seed(seeds[0], tree_height).unwrap(),
        PqSignerKey::from_seed(seeds[1], tree_height).unwrap(),
        PqSignerKey::from_seed(seeds[2], tree_height).unwrap(),
        PqSignerKey::from_seed(seeds[3], tree_height).unwrap(),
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
fn sign_finality_qc(
    chain_id: u64,
    shard_id: u16,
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
    let ctx = ReplayContext::new(chain_id, shard_id, epoch, 0, DomainTag::BftHeaderFinality);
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
    shard_id: u16,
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
    let ctx = ReplayContext::new(chain_id, shard_id, epoch, 0, DomainTag::BftVotePrepare);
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
    shard_id: u16,
    epoch: u64,
    pool_id: ShieldedPoolId,
    height: u64,
    view: u64,
    payload_digest: [u8; 32],
    comm_root: [u8; 32],
    signers: &[PqSignerKey; 4],
    pubkeys: &[[u8; 32]; 4],
    leaf: u64,
) -> VerifiedQuorumCert<PhaseShieldWithdraw> {
    let params = compute_bft_params(4).unwrap();
    let ctx = ReplayContext::new(
        chain_id,
        shard_id,
        epoch,
        pool_id.0,
        DomainTag::ShieldWithdrawAuth,
    );
    let votes = [
        QuorumVoteInput {
            validator_id: 0,
            signature: signers[0]
                .sign_qc_vote(leaf, &ctx, 0, height, view, &payload_digest, &comm_root)
                .unwrap(),
        },
        QuorumVoteInput {
            validator_id: 1,
            signature: signers[1]
                .sign_qc_vote(leaf, &ctx, 1, height, view, &payload_digest, &comm_root)
                .unwrap(),
        },
        QuorumVoteInput {
            validator_id: 2,
            signature: signers[2]
                .sign_qc_vote(leaf, &ctx, 2, height, view, &payload_digest, &comm_root)
                .unwrap(),
        },
    ];
    VerifiedQuorumCert::verify_and_mint(
        ctx,
        height,
        view,
        payload_digest,
        comm_root,
        params,
        pubkeys,
        &votes,
    )
    .unwrap()
}

fn sign_auth<T: CanonicalAuthPayload>(
    payload: T,
    ctx: ReplayContext,
    expected_domain: DomainTag,
    signer: &PqSignerKey,
    ots_leaf: u64,
) -> VerifiedAuth<T> {
    let addr = signer.signer_addr();
    let pubkey = signer.public_key();
    let dig = payload.canonical_payload_digest();
    let sig = signer.sign_auth(ots_leaf, &ctx, &dig).unwrap();
    VerifiedAuth::verify_and_mint(payload, ctx, expected_domain, addr, &pubkey, ots_leaf, &sig)
        .unwrap()
}

#[allow(clippy::too_many_arguments)]
fn mint_solvency_anomaly(
    chain_id: u64,
    shard_id: u16,
    audit_epoch: u64,
    spdz_epoch: u64,
    pid: ShieldedPoolId,
    comm_root: [u8; 32],
    signers: &[PqSignerKey; 4],
    pubkeys: &[[u8; 32]; 4],
    qc_leaf: u64,
) -> TurnstileSolvencyAnomaly {
    let latch = EpochTaintLatch::new(shard_id, spdz_epoch);
    let params = compute_bft_params(4).unwrap();
    let residuals = [
        SecretField::ZERO,
        SecretField::ZERO,
        SecretField::ZERO,
        SecretField::ZERO,
    ];
    let delta = PublicField::from_u64(1);
    latch
        .with_exclusive_opening(|tok| {
            let receipt = verify_mac_residuals_with_token(tok, &residuals)?;
            let transcript = compute_turnstile_audit_transcript_digest(
                chain_id,
                shard_id,
                audit_epoch,
                spdz_epoch,
                pid,
                receipt.opening_seq(),
                &comm_root,
                delta,
                receipt.residual_count(),
                &receipt.residuals_digest(),
            );
            let ctx = ReplayContext::new(
                chain_id,
                shard_id,
                audit_epoch,
                pid.0,
                DomainTag::FraudCertTurnstile,
            );
            let votes = [
                QuorumVoteInput {
                    validator_id: 0,
                    signature: signers[0]
                        .sign_qc_vote(qc_leaf, &ctx, 0, audit_epoch, 0, &transcript, &comm_root)
                        .unwrap(),
                },
                QuorumVoteInput {
                    validator_id: 1,
                    signature: signers[1]
                        .sign_qc_vote(qc_leaf, &ctx, 1, audit_epoch, 0, &transcript, &comm_root)
                        .unwrap(),
                },
                QuorumVoteInput {
                    validator_id: 2,
                    signature: signers[2]
                        .sign_qc_vote(qc_leaf, &ctx, 2, audit_epoch, 0, &transcript, &comm_root)
                        .unwrap(),
                },
            ];
            let qc = VerifiedQuorumCert::<PhaseTurnstileAudit>::verify_and_mint(
                ctx,
                audit_epoch,
                0,
                transcript,
                comm_root,
                params,
                pubkeys,
                &votes,
            )
            .unwrap();
            let anomaly = TurnstileSolvencyAnomaly::from_verified_audit(
                pid,
                audit_epoch,
                delta,
                &receipt,
                &qc,
            )
            .unwrap();
            Ok::<_, SpdzKernelError>((anomaly, receipt))
        })
        .unwrap()
}

// ============================================================================
// Test 1: Supply Schedule + ShieldedPoolLedger + TurnstileRegistry + SealedShardLedger
//         4,500+ Randomized & Adversarial Differential Refinement Steps
// ============================================================================

#[test]
fn test_exhaustive_supply_ledger_and_turnstile_refinement_5200_ops() {
    // 1a. Verify exact Q60 smooth decay, tail floor, cumulative cap, and fee burn parity
    //     against independent Lean reference model across boundary & skipped epochs.
    let probe_epochs: [u64; 18] = [
        0,
        1,
        2,
        3,
        10,
        100,
        1_000,
        16_384,
        32_768,
        65_535,
        79_998,
        79_999,
        SMOOTH_TAIL_REACHED_EPOCH,
        SMOOTH_TAIL_REACHED_EPOCH + 1,
        SMOOTH_TAIL_REACHED_EPOCH + 100,
        210_000,
        1_000_000,
        u64::MAX / 2,
    ];
    let mut prev_r = u64::MAX;
    for &ep in &probe_epochs {
        let r_sut = epoch_reward(ep);
        let r_ref = ref_smooth_epoch_reward(ep);
        assert_eq!(r_sut, r_ref, "epoch_reward parity mismatch at epoch {ep}");
        assert!(r_sut >= TAIL_EMISSION_FLOOR && r_sut <= INITIAL_EPOCH_REWARD);
        assert!(r_sut <= prev_r, "epoch_reward must be antitone");
        prev_r = r_sut;
        assert_eq!(
            max_cumulative_supply_at_epoch(ep),
            ref_max_cumulative_supply_at_epoch(ep),
            "max_cumulative_supply_at_epoch parity mismatch at epoch {ep}"
        );
    }
    for fee in [0u64, 1, 4, 5, 9, 10, 11, 99, 100, 10_001, u64::MAX / 4] {
        let (b_sut, v_sut) = split_fee_burn(fee);
        let (b_ref, v_ref) = ref_split_fee_burn(fee);
        assert_eq!((b_sut, v_sut), (b_ref, v_ref));
        assert_eq!(b_sut + v_sut, fee);
    }

    // 1b. Differential model test on ShieldedPoolLedger (2,200 randomized + adversarial steps,
    //     including skipped-epoch mints, over-schedule mints, overdraws, bond/unbond, fee burns).
    let mut rng = SplitMix64::new(0x5245_4649_4E45_3031);
    let mut sp_sut = ShieldedPoolLedger::new();
    let mut ref_supply = SupplyLedger::new();
    let mut ref_shielded: u64 = 0;
    let mut ref_accounts: [u64; 6] = [0; 6];
    let mut cur_epoch: u64 = 0;

    for step in 0..2_200usize {
        let before = sp_sut;
        let op = rng.next_range(9);
        match op {
            // Skipped & non-skipped epoch mints + adversarial duplicate/over-schedule probes
            0 | 1 => {
                let jump = match rng.next_range(8) {
                    0 => 0, // duplicate epoch probe
                    1 => 1,
                    2 => 2 + rng.next_range(5), // skipped epochs!
                    3 => 500,                   // large epoch skip
                    _ => 1 + rng.next_range(3),
                };
                let target_ep = if jump == 0 {
                    sp_sut.last_minted_epoch.unwrap_or(0)
                } else {
                    cur_epoch.saturating_add(jump)
                };
                let sched = ref_smooth_epoch_reward(target_ep);
                let claimed = match rng.next_range(6) {
                    0 => sched + 1, // adversarial over-schedule
                    1 => 0,         // zero-claim epoch advance
                    2 => sched / 2,
                    _ => sched,
                };
                let res = sp_sut.mint_epoch_checked(target_ep, claimed);
                let mono_ok = ref_supply
                    .last_minted_epoch
                    .is_none_or(|last| target_ep > last);
                let cap_ok = ref_supply
                    .total_minted
                    .checked_add(claimed)
                    .is_some_and(|m| m <= ref_max_cumulative_supply_at_epoch(target_ep));
                let expected_ok = mono_ok && claimed <= sched && cap_ok;
                assert_eq!(res.is_ok(), expected_ok, "sp step {step}: mint mismatch {res:?}");
                if res.is_ok() {
                    cur_epoch = target_ep;
                    ref_supply.total_minted += claimed;
                    ref_supply.circulating_supply += claimed;
                    ref_supply.liquid_supply += claimed;
                    ref_supply.last_minted_epoch = Some(target_ep);
                    ref_accounts[0] += claimed;
                } else {
                    assert_eq!(sp_sut, before);
                }
            }
            // Express transfers with fee burns (including self-transfer & zero-amount probes)
            2 | 3 => {
                let s = (rng.next_u64() as usize) % ref_accounts.len();
                let r = (rng.next_u64() as usize) % ref_accounts.len();
                let amt = if rng.next_range(10) == 0 {
                    0
                } else {
                    1 + rng.next_range(50_000)
                };
                let fee_burn = rng.next_range(500);
                let res = sp_sut.apply_express_transfer(
                    s == r,
                    ref_accounts[s],
                    ref_accounts[r],
                    amt,
                    fee_burn,
                );
                let expected_ok = amt > 0
                    && s != r
                    && ref_accounts[s] >= amt.saturating_add(fee_burn);
                assert_eq!(res.is_ok(), expected_ok, "sp step {step}: transfer mismatch {res:?}");
                if let Ok((ns, nr)) = res {
                    ref_accounts[s] = ns;
                    ref_accounts[r] = nr;
                    ref_supply.liquid_supply -= fee_burn;
                    ref_supply.circulating_supply -= fee_burn;
                    ref_supply.total_burned += fee_burn;
                } else {
                    assert_eq!(sp_sut, before);
                }
            }
            // Shield deposit
            4 | 5 => {
                let s = (rng.next_u64() as usize) % ref_accounts.len();
                let amt = if rng.next_range(10) == 0 {
                    0
                } else {
                    1 + rng.next_range(40_000)
                };
                let fee_burn = rng.next_range(200);
                let res = sp_sut.shield_deposit(ref_accounts[s], amt, fee_burn);
                let expected_ok = amt > 0 && ref_accounts[s] >= amt.saturating_add(fee_burn);
                assert_eq!(res.is_ok(), expected_ok);
                if let Ok(ns) = res {
                    ref_accounts[s] = ns;
                    ref_shielded += amt;
                    ref_supply.liquid_supply -= fee_burn;
                    ref_supply.circulating_supply -= fee_burn;
                    ref_supply.total_burned += fee_burn;
                } else {
                    assert_eq!(sp_sut, before);
                }
            }
            // Unshield withdraw (including overdraw probes!)
            6 => {
                let r = (rng.next_u64() as usize) % ref_accounts.len();
                let amt = if rng.next_range(6) == 0 {
                    ref_shielded.saturating_add(1)
                } else {
                    1 + rng.next_range(40_000)
                };
                let fee_burn = rng.next_range(200);
                let res = sp_sut.unshield_withdraw(ref_accounts[r], amt, fee_burn);
                let expected_ok = amt > 0 && ref_shielded >= amt.saturating_add(fee_burn);
                assert_eq!(res.is_ok(), expected_ok);
                if let Ok(nr) = res {
                    ref_accounts[r] = nr;
                    ref_shielded -= amt + fee_burn;
                    ref_supply.liquid_supply -= fee_burn;
                    ref_supply.circulating_supply -= fee_burn;
                    ref_supply.total_burned += fee_burn;
                } else {
                    assert_eq!(sp_sut, before);
                }
            }
            // Bond Express
            7 => {
                let s = (rng.next_u64() as usize) % ref_accounts.len();
                let amt = 1 + rng.next_range(30_000);
                let res = sp_sut.bond_express(ref_accounts[s], amt);
                let expected_ok = ref_accounts[s] >= amt;
                assert_eq!(res.is_ok(), expected_ok);
                if let Ok(ns) = res {
                    ref_accounts[s] = ns;
                    ref_supply.liquid_supply -= amt;
                    ref_supply.total_bonded += amt;
                } else {
                    assert_eq!(sp_sut, before);
                }
            }
            // Unbond Express
            _ => {
                let s = (rng.next_u64() as usize) % ref_accounts.len();
                let amt = if rng.next_range(6) == 0 {
                    ref_supply.total_bonded.saturating_add(1)
                } else {
                    1 + rng.next_range(30_000)
                };
                let res = sp_sut.unbond_express(ref_accounts[s], amt);
                let expected_ok = amt <= ref_supply.total_bonded;
                assert_eq!(res.is_ok(), expected_ok);
                if let Ok(ns) = res {
                    ref_accounts[s] = ns;
                    ref_supply.total_bonded -= amt;
                    ref_supply.liquid_supply += amt;
                } else {
                    assert_eq!(sp_sut, before);
                }
            }
        }

        // Exact bit-for-bit refinement check on every step.
        assert_eq!(sp_sut.check_full_conservation(), Ok(()));
        assert_eq!(sp_sut.supply, ref_supply);
        assert_eq!(sp_sut.shielded_pool_locked, ref_shielded);
        assert_eq!(sp_sut.express_balances_sum, ref_accounts.iter().sum::<u64>());
        assert_eq!(sp_sut.last_minted_epoch, ref_supply.last_minted_epoch);
    }

    // Also verify skipped-epoch mint directly across the SMOOTH_TAIL_REACHED_EPOCH boundary!
    {
        let mut tail_sut = ShieldedPoolLedger::new();
        let r0 = tail_sut
            .mint_epoch_checked(0, ref_smooth_epoch_reward(0))
            .unwrap();
        assert_eq!(r0, INITIAL_EPOCH_REWARD);
        let r_skip = tail_sut
            .mint_epoch_checked(SMOOTH_TAIL_REACHED_EPOCH + 5, TAIL_EMISSION_FLOOR)
            .unwrap();
        assert_eq!(r_skip, TAIL_EMISSION_FLOOR);
        assert_eq!(
            tail_sut.mint_epoch_checked(SMOOTH_TAIL_REACHED_EPOCH + 5, 1),
            Err(StateTransitionError::DuplicateEpochMint)
        );
        assert_eq!(
            tail_sut.mint_epoch_checked(SMOOTH_TAIL_REACHED_EPOCH + 4, 1),
            Err(StateTransitionError::DuplicateEpochMint)
        );
        assert_eq!(
            tail_sut.mint_epoch_checked(SMOOTH_TAIL_REACHED_EPOCH + 6, TAIL_EMISSION_FLOOR + 1),
            Err(StateTransitionError::MintExceedsSchedule)
        );
    }

    // 1c. Differential model test on TurnstileRegistry (1,000 randomized + adversarial steps:
    //     open up to 4 active pools, deposit, velocity-capped active withdraw, epoch rollover,
    //     f=1 SPDZ rotation, anomaly migration to unbounded draining map > 4 pools, draining
    //     withdrawals, canonical encode/decode roundtrip).
    let (signers, pubkeys, comm_root) =
        make_sorted_committee([[11u8; 32], [12u8; 32], [13u8; 32], [14u8; 32]], 5);
    let mut reg_sut = TurnstileRegistry::new();
    let mut ref_active: BTreeMap<u64, RefActivePool> = BTreeMap::new();
    let mut ref_draining: BTreeMap<u64, RefDrainingPool> = BTreeMap::new();
    let mut ref_next_id: u64 = 1;
    let mut qc_leaf_cursor: u64 = 0;

    for step in 0..1_000usize {
        let op = rng.next_range(8);
        match op {
            0 => {
                // open_pool
                let cap = 2 * VERN_PER_VRNM + rng.next_range(20 * VERN_PER_VRNM);
                let res = reg_sut.open_pool(cap);
                if ref_active.len() < MAX_ACTIVE_POOLS {
                    let pid = res.unwrap();
                    assert_eq!(pid.0, ref_next_id);
                    ref_active.insert(
                        pid.0,
                        RefActivePool {
                            id: pid.0,
                            locked: 0,
                            locked_at_epoch_start: 0,
                            withdrawn_this_epoch: 0,
                            total_deposited: 0,
                            total_withdrawn: 0,
                            supply_cap: cap,
                            spdz_epoch: 0,
                        },
                    );
                    ref_next_id += 1;
                } else {
                    assert_eq!(res, Err(TurnstileError::ActivePoolSlotsFull));
                }
            }
            1 | 2 => {
                // deposit into active or draining or nonexistent pool
                let target_id = if !ref_draining.is_empty() && rng.next_range(5) == 0 {
                    *ref_draining.keys().next().unwrap()
                } else if !ref_active.is_empty() {
                    let idx = (rng.next_u64() as usize) % ref_active.len();
                    *ref_active.keys().nth(idx).unwrap()
                } else {
                    999_999
                };
                let amt = if rng.next_range(10) == 0 {
                    0
                } else {
                    1 + rng.next_range(5 * VERN_PER_VRNM)
                };
                let res = reg_sut.deposit(ShieldedPoolId(target_id), amt);
                if let Some(p) = ref_active.get_mut(&target_id) {
                    let ok = amt > 0 && p.locked.checked_add(amt).is_some_and(|v| v <= p.supply_cap);
                    assert_eq!(res.is_ok(), ok);
                    if ok {
                        p.locked += amt;
                        p.total_deposited += amt;
                    }
                } else if ref_draining.contains_key(&target_id) {
                    assert_eq!(res, Err(TurnstileError::PoolDrainOnly));
                } else {
                    assert_eq!(res, Err(TurnstileError::PoolNotFound));
                }
            }
            3 | 4 => {
                // withdraw from active pool (subject to 10%/epoch velocity cap with floor!)
                if let Some(&pid) = ref_active
                    .keys()
                    .nth((rng.next_u64() as usize) % ref_active.len().max(1))
                {
                    let p = ref_active.get_mut(&pid).unwrap();
                    let amt = match rng.next_range(6) {
                        0 => 0,
                        1 => p.locked.saturating_add(1),
                        2 => p.epoch_withdraw_limit().saturating_add(1),
                        _ => 1 + rng.next_range(2 * VERN_PER_VRNM),
                    };
                    let res = reg_sut.withdraw(ShieldedPoolId(pid), amt);
                    let ok = amt > 0
                        && amt <= p.locked
                        && p.withdrawn_this_epoch
                            .checked_add(amt)
                            .is_some_and(|w| w <= p.epoch_withdraw_limit());
                    assert_eq!(res.is_ok(), ok, "turnstile step {step}: active withdraw mismatch");
                    if ok {
                        p.locked -= amt;
                        p.withdrawn_this_epoch += amt;
                        p.total_withdrawn += amt;
                    }
                }
            }
            5 => {
                // withdraw from draining pool (NO velocity cap, strict no-overdraw)
                if let Some(&pid) = ref_draining
                    .keys()
                    .nth((rng.next_u64() as usize) % ref_draining.len().max(1))
                {
                    let d = ref_draining.get_mut(&pid).unwrap();
                    let amt = match rng.next_range(5) {
                        0 => 0,
                        1 => d.locked.saturating_add(1),
                        _ => 1 + rng.next_range(3 * VERN_PER_VRNM),
                    };
                    let res = reg_sut.withdraw(ShieldedPoolId(pid), amt);
                    let ok = amt > 0 && amt <= d.locked;
                    assert_eq!(res.is_ok(), ok);
                    if ok {
                        d.locked -= amt;
                        d.total_withdrawn += amt;
                    }
                }
            }
            6 => {
                // epoch rollover or f=1 SPDZ rotation
                if rng.next_range(2) == 0 {
                    reg_sut.on_epoch_rollover();
                    for p in ref_active.values_mut() {
                        p.locked_at_epoch_start = p.locked;
                        p.withdrawn_this_epoch = 0;
                    }
                } else if let Some(&pid) = ref_active.keys().next() {
                    let next_ep = reg_sut.rotate_spdz_epoch(ShieldedPoolId(pid)).unwrap();
                    let p = ref_active.get_mut(&pid).unwrap();
                    p.spdz_epoch += 1;
                    assert_eq!(next_ep, p.spdz_epoch);
                }
            }
            _ => {
                // Freeze an active pool via objective quorum-authenticated anomaly (limit to 12 to keep PQ signing fast)
                if !ref_active.is_empty() && ref_draining.len() < 12 {
                    let pid = *ref_active.keys().next().unwrap();
                    let p = ref_active.get(&pid).unwrap().clone();
                    let anomaly = mint_solvency_anomaly(
                        1,
                        0,
                        step as u64,
                        p.spdz_epoch,
                        ShieldedPoolId(pid),
                        comm_root,
                        &signers,
                        &pubkeys,
                        qc_leaf_cursor % 32,
                    );
                    qc_leaf_cursor += 1;
                    reg_sut.freeze_pool_on_anomaly(&anomaly).unwrap();
                    ref_active.remove(&pid);
                    ref_draining.insert(
                        pid,
                        RefDrainingPool {
                            id: p.id,
                            locked: p.locked,
                            total_deposited: p.total_deposited,
                            total_withdrawn: p.total_withdrawn,
                            supply_cap: p.supply_cap,
                        },
                    );
                }
            }
        }

        // Exact bit-for-bit refinement check on TurnstileRegistry.
        let exp_draining_locked: u64 = ref_draining.values().map(|d| d.locked).sum();
        let exp_total_locked: u64 =
            exp_draining_locked + ref_active.values().map(|p| p.locked).sum::<u64>();
        assert_eq!(reg_sut.active_pool_count(), ref_active.len());
        assert_eq!(reg_sut.draining_pool_count(), ref_draining.len());
        assert_eq!(reg_sut.draining_pools_total_locked(), exp_draining_locked);
        assert_eq!(reg_sut.total_locked().unwrap(), exp_total_locked);
        assert_eq!(reg_sut.next_pool_id(), ref_next_id);

        if step % 100 == 0 {
            let enc = reg_sut.encode_canonical_bytes();
            let dec = TurnstileRegistry::from_verified_bytes(&enc).unwrap();
            assert_eq!(dec, reg_sut);
        }
    }
    assert!(
        ref_draining.len() > MAX_ACTIVE_POOLS,
        "must verify unbounded draining pool migration strictly exceeding MAX_ACTIVE_POOLS=4"
    );

    // 1d. Differential model test on SealedShardLedger (2,000 randomized + adversarial hot transfers,
    //     CreateAndFundAccount, OTS jumps/backfills/replays, capacity-independent MST root!).
    let mut led_cap16 = SealedShardLedger::new(16).unwrap();
    let mut led_cap256 = SealedShardLedger::new(256).unwrap();
    let mut ref_accts: Vec<RefAccount> = Vec::new();
    for i in 0..10u8 {
        let mut addr = [0u8; 32];
        addr[0] = 0xD0;
        addr[1] = i;
        let bal = 10_000_000u64 + (i as u64) * 500_000;
        let id1 = led_cap16.register_account(addr, bal).unwrap();
        let id2 = led_cap256.register_account(addr, bal).unwrap();
        assert_eq!(id1, id2);
        ref_accts.push(RefAccount {
            addr,
            balance: bal,
            ots: RefOtsWindow::empty(),
        });
    }
    let (r16, s16) = led_cap16.commit_checkpoint_mst().unwrap();
    let (r256, s256) = led_cap256.commit_checkpoint_mst().unwrap();
    let (r_ref, s_ref) = ref_sparse_mst_root_and_sum(&ref_accts);
    assert_eq!((r16, s16), (r_ref, s_ref));
    assert_eq!((r256, s256), (r_ref, s_ref));

    let mut next_new_addr_tag: u32 = 100;
    for step in 0..2_000usize {
        led_cap16.try_reserve(2, 8).unwrap();
        led_cap256.try_reserve(2, 8).unwrap();
        led_cap16.begin_staged_wave();
        led_cap256.begin_staged_wave();

        if step % 60 == 0 && ref_accts.len() < 40 {
            // CreateAndFundAccount (including adversarial below-min-reserve and duplicate addr probes!)
            let s_idx = (rng.next_u64() as usize) % ref_accts.len();
            let fee_idx = (rng.next_u64() as usize) % ref_accts.len();
            let dup_addr = rng.next_range(5) == 0;
            let recip_addr = if dup_addr {
                ref_accts[0].addr
            } else {
                let mut a = [0u8; 32];
                a[0..4].copy_from_slice(&next_new_addr_tag.to_le_bytes());
                next_new_addr_tag += 1;
                a
            };
            let amount = if rng.next_range(5) == 0 {
                MIN_ACCOUNT_RESERVE_VERN - 1
            } else {
                MIN_ACCOUNT_RESERVE_VERN + rng.next_range(50_000)
            };
            let fee = if rng.next_range(6) == 0 {
                MIN_BASE_FEE_VERN - 1
            } else {
                MIN_BASE_FEE_VERN + rng.next_range(500)
            };
            let leaf = if ref_accts[s_idx].ots.window == 0 {
                rng.next_range(3)
            } else {
                ref_accts[s_idx].ots.hwm + 1
            };
            let tx = CreateAndFundAccount {
                sender_id: AccountId(s_idx as u32),
                recipient_addr: recip_addr,
                amount,
                fee,
                ots_leaf: leaf,
            };
            let r1 = led_cap16.apply_create_and_fund_account(&tx, AccountId(fee_idx as u32));
            let r2 = led_cap256.apply_create_and_fund_account(&tx, AccountId(fee_idx as u32));
            assert_eq!(r1, r2);

            let mut sim_ots = ref_accts[s_idx].ots.clone();
            let ots_ok = sim_ots.consume_leaf(leaf).is_ok();
            let expected_ok = !dup_addr
                && amount >= MIN_ACCOUNT_RESERVE_VERN
                && fee >= MIN_BASE_FEE_VERN
                && ref_accts[s_idx].balance >= amount + fee
                && ots_ok;
            assert_eq!(r1.is_ok(), expected_ok);
            if let Ok((new_id, burned)) = r1 {
                let (ref_burn, ref_val) = ref_split_fee_burn(fee);
                assert_eq!(burned, ref_burn);
                assert_eq!(new_id.0 as usize, ref_accts.len());
                ref_accts[s_idx].balance -= amount + fee;
                ref_accts[s_idx].ots = sim_ots;
                ref_accts[fee_idx].balance += ref_val;
                ref_accts.push(RefAccount {
                    addr: recip_addr,
                    balance: amount,
                    ots: RefOtsWindow::empty(),
                });
                led_cap16.finalize_wave_infallible();
                led_cap256.finalize_wave_infallible();
            } else {
                led_cap16.rollback_wave_infallible();
                led_cap256.rollback_wave_infallible();
            }
        } else {
            // Hot ExpressTx (mix valid sequential, out-of-order backfill, forward jumps, and adversarial faults)
            let s_idx = (rng.next_u64() as usize) % ref_accts.len();
            let r_idx = (rng.next_u64() as usize) % ref_accts.len();
            let fee_idx = (rng.next_u64() as usize) % ref_accts.len();
            let amount = match rng.next_range(12) {
                0 => 0,
                1 => ref_accts[s_idx].balance.saturating_add(1),
                _ => 1 + rng.next_range(10_000),
            };
            let fee = if rng.next_range(10) == 0 {
                MIN_BASE_FEE_VERN - 1
            } else {
                MIN_BASE_FEE_VERN + rng.next_range(200)
            };
            let leaf = match rng.next_range(7) {
                0 if ref_accts[s_idx].ots.window != 0 => ref_accts[s_idx].ots.hwm, // duplicate replay
                1 if ref_accts[s_idx].ots.window != 0 => {
                    ref_accts[s_idx].ots.hwm + MAX_OTS_JUMP + 1 // jump too large
                }
                2 if ref_accts[s_idx].ots.window != 0 => {
                    ref_accts[s_idx].ots.hwm + 2 // leave gap for backfill
                }
                3 if ref_accts[s_idx].ots.window != 0 => {
                    ref_accts[s_idx].ots.hwm.saturating_sub(1) // backfill attempt
                }
                _ => {
                    if ref_accts[s_idx].ots.window == 0 {
                        0
                    } else {
                        ref_accts[s_idx].ots.hwm + 1
                    }
                }
            };
            let tx = ExpressTx {
                sender_id: AccountId(s_idx as u32),
                recipient_id: AccountId(r_idx as u32),
                amount,
                fee,
                ots_leaf: leaf,
            };
            let res1 = led_cap16.execute_wave_hot(&[tx], AccountId(fee_idx as u32));
            let res2 = led_cap256.execute_wave_hot(&[tx], AccountId(fee_idx as u32));
            assert_eq!(res1, res2);

            let mut sim_ots = ref_accts[s_idx].ots.clone();
            let ots_ok = sim_ots.consume_leaf(leaf).is_ok();
            let expected_ok = s_idx != r_idx
                && amount > 0
                && fee >= MIN_BASE_FEE_VERN
                && ref_accts[s_idx].balance >= amount.saturating_add(fee)
                && ots_ok;
            assert_eq!(res1.is_ok(), expected_ok);
            if let Ok(summary) = res1 {
                let (ref_burn, ref_val) = ref_split_fee_burn(fee);
                assert_eq!(summary.total_fees_burned, ref_burn);
                assert_eq!(summary.total_validator_fees, ref_val);
                ref_accts[s_idx].balance -= amount + fee;
                ref_accts[s_idx].ots = sim_ots;
                ref_accts[r_idx].balance += amount;
                ref_accts[fee_idx].balance += ref_val;
                led_cap16.finalize_wave_infallible();
                led_cap256.finalize_wave_infallible();
            } else {
                led_cap16.rollback_wave_infallible();
                led_cap256.rollback_wave_infallible();
            }
        }

        // Periodically verify capacity-independent MST root parity across cap16, cap256,
        // snapshot reboot, and independent depth-32 reference tree!
        if step % 90 == 0 || step == 1_999 {
            let (m16, sum16) = led_cap16.commit_checkpoint_mst().unwrap();
            let (m256, sum256) = led_cap256.commit_checkpoint_mst().unwrap();
            let (mref, sumref) = ref_sparse_mst_root_and_sum(&ref_accts);
            assert_eq!(m16, mref, "cap16 MST root diverged from ref at step {step}");
            assert_eq!(m256, mref, "cap256 MST root diverged from ref at step {step}");
            assert_eq!(sum16, sumref);
            assert_eq!(sum256, sumref);

            if step == 1_999 {
                // Force cap16 to grow to >= 1024 via try_reserve and verify bit-exact MST root!
                led_cap16.try_reserve(1_000, 16).unwrap();
                assert_eq!(led_cap16.mst_root(), mref);
                let snap = led_cap16.encode_dirty_snapshot_bytes();
                let rebooted = SealedShardLedger::from_verified_snapshot_bytes(&snap).unwrap();
                assert_eq!(rebooted.mst_root(), mref);
                assert_eq!(rebooted.mst_root_sum(), sumref);
            }
        }
    }
}

// ============================================================================
// Test 2: Full Compiled `KernelEngine` Differential Refinement Suite
//         (Transfers, Fee Burns, Skipped Epoch Mints, Slash->Unbond->Bond,
//          Shielded Deposit/Withdraw/Drain, Unbound/Swapped QC Rejection,
//          Stale Height/View Rejection, Freeze Monotonicity)
// ============================================================================

#[test]
fn test_exhaustive_kernel_engine_refinement_and_adversarial_freeze_matrix() {
    const CHAIN_ID: u64 = 77;
    const SHARD_ID: u16 = 2;

    let (signers, pubkeys, comm_root) =
        make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]], 5);
    let (other_signers, other_pubkeys, other_comm_root) =
        make_sorted_committee([[21u8; 32], [22u8; 32], [23u8; 32], [24u8; 32]], 5);

    // 4 genesis PQ user/validator accounts with height=6 (64 OTS leaves each).
    let users = [
        PqSignerKey::from_seed([0xA1u8; 32], 6).unwrap(),
        PqSignerKey::from_seed([0xB2u8; 32], 6).unwrap(),
        PqSignerKey::from_seed([0xC3u8; 32], 6).unwrap(),
        PqSignerKey::from_seed([0xD4u8; 32], 6).unwrap(),
    ];
    let init_accts: Vec<([u8; 32], u64)> = vec![
        (users[0].signer_addr(), 200 * VERN_PER_VRNM),
        (users[1].signer_addr(), 150 * VERN_PER_VRNM),
        (users[2].signer_addr(), 120 * VERN_PER_VRNM),
        (users[3].signer_addr(), 100 * VERN_PER_VRNM),
    ];

    let mut engine =
        KernelEngine::from_genesis_on_shard(CHAIN_ID, SHARD_ID, comm_root, &init_accts).unwrap();
    let mut spec = RefKernelSpec::from_genesis(&init_accts);
    spec.assert_refines_engine(&engine, "genesis");

    let mut next_user_leaf = [0u64; 4];
    let mut qc_leaf: u64 = 0;
    let mut next_nullifier_nonce: u64 = 1;

    // Helper closure to commit a valid wave on both `KernelEngine` and verify exact refinement.
    let commit_valid_wave = |engine: &mut KernelEngine,
                             prop: &mut WaveProposal<'_>,
                             spec: &mut RefKernelSpec,
                             qc_leaf_ref: &mut u64,
                             label: &str| {
        let (extra, ops) = prop.required_reservation();
        engine.try_reserve_for_wave(extra, ops).unwrap();
        let cand = engine.preview_candidate_header(prop).unwrap();
        let cand_bytes = cand.to_canonical_bytes();
        let cand_hash = cand.compute_header_hash();
        prop.proposed_header_hash = cand_hash;
        prop.claimed_header_bytes = Some(cand_bytes);

        let qc = sign_finality_qc(
            CHAIN_ID,
            SHARD_ID,
            engine.header().epoch(),
            prop.new_height,
            prop.new_view,
            cand_hash,
            comm_root,
            &signers,
            &pubkeys,
            *qc_leaf_ref % 32,
        );
        *qc_leaf_ref += 1;

        let staged = engine.stage_wave(prop, &qc).unwrap();
        let nonce = staged.commit_nonce();
        engine.finalize_staged_infallible(staged, nonce);

        // Update MST root on spec if checkpointed.
        if prop.commit_checkpoint_mst {
            let (mroot, msum) = ref_sparse_mst_root_and_sum(&spec.accounts);
            assert_eq!(msum, spec.express_sum());
            spec.last_mst_root = mroot;
        }
        spec.height = prop.new_height;
        spec.view = prop.new_view;
        spec.manifest_seq += 1;
        spec.assert_refines_engine(engine, label);
    };

    // ------------------------------------------------------------------------
    // Wave 1: Mint epoch 0 + Transfers + CreateAndFundAccount + Bond users[1] & users[2]
    //         + Open Shielded Pool 1 + Shielded Deposit + PoP submission
    // ------------------------------------------------------------------------
    {
        let ep = spec.epoch;
        let bond1 = sign_auth(
            BondTx {
                sender_id: AccountId(1),
                amount: 30 * VERN_PER_VRNM,
                ots_leaf: next_user_leaf[1],
            },
            ReplayContext::new(CHAIN_ID, SHARD_ID, ep, 0, DomainTag::BondStakeAuth),
            DomainTag::BondStakeAuth,
            &users[1],
            next_user_leaf[1],
        );
        next_user_leaf[1] += 1;

        let bond2 = sign_auth(
            BondTx {
                sender_id: AccountId(2),
                amount: 25 * VERN_PER_VRNM,
                ots_leaf: next_user_leaf[2],
            },
            ReplayContext::new(CHAIN_ID, SHARD_ID, ep, 0, DomainTag::BondStakeAuth),
            DomainTag::BondStakeAuth,
            &users[2],
            next_user_leaf[2],
        );
        next_user_leaf[2] += 1;

        let exp0 = sign_auth(
            ExpressTx {
                sender_id: AccountId(0),
                recipient_id: AccountId(3),
                amount: 12 * VERN_PER_VRNM,
                fee: 250,
                ots_leaf: next_user_leaf[0],
            },
            ReplayContext::new(CHAIN_ID, SHARD_ID, ep, 0, DomainTag::ExpressTxAuth),
            DomainTag::ExpressTxAuth,
            &users[0],
            next_user_leaf[0],
        );
        next_user_leaf[0] += 1;

        let new_user_addr = [0xEEu8; 32];
        let create0 = sign_auth(
            CreateAndFundAccount {
                sender_id: AccountId(0),
                recipient_addr: new_user_addr,
                amount: 4 * VERN_PER_VRNM,
                fee: 100,
                ots_leaf: next_user_leaf[0],
            },
            ReplayContext::new(CHAIN_ID, SHARD_ID, ep, 0, DomainTag::CreateAndFundAccountAuth),
            DomainTag::CreateAndFundAccountAuth,
            &users[0],
            next_user_leaf[0],
        );
        next_user_leaf[0] += 1;

        let dep0 = sign_auth(
            ShieldDepositTx {
                pool_id: ShieldedPoolId(1),
                sender_id: AccountId(3),
                amount: 40 * VERN_PER_VRNM,
                ots_leaf: next_user_leaf[3],
            },
            ReplayContext::new(CHAIN_ID, SHARD_ID, ep, 1, DomainTag::ShieldDepositAuth),
            DomainTag::ShieldDepositAuth,
            &users[3],
            next_user_leaf[3],
        );
        next_user_leaf[3] += 1;

        let bonds = [bond1, bond2];
        let expresses = [exp0];
        let creates = [create0];
        let open_caps = [500 * VERN_PER_VRNM];
        let deps = [dep0];
        let pop_nonce = [0x91u8; 32];

        let mut prop = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 1,
            new_view: 1,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &bonds,
            mint_epoch: Some((0, AccountId(0))),
            express_txs: &expresses,
            create_and_fund_txs: &creates,
            fee_recipient: AccountId(0),
            open_pools: &open_caps,
            shield_deposits: &deps,
            shield_withdrawals: &[],
            spdz_solvency_anomalies: &[],
            spdz_f1_rotations: &[],
            pop_submission: Some((10, 20, pop_nonce)),
            circuit_ops: None,
            commit_checkpoint_mst: true,
            epoch_barrier: None,
        };

        // Mirror exact transition in `RefKernelSpec`:
        // Bond users[1] (30 VRNM) & users[2] (25 VRNM)
        spec.accounts[1].balance -= 30 * VERN_PER_VRNM;
        spec.accounts[1].ots.consume_leaf(0).unwrap();
        spec.bonded.insert(AccountId(1), 30 * VERN_PER_VRNM);
        spec.supply.liquid_supply -= 30 * VERN_PER_VRNM;
        spec.supply.total_bonded += 30 * VERN_PER_VRNM;

        spec.accounts[2].balance -= 25 * VERN_PER_VRNM;
        spec.accounts[2].ots.consume_leaf(0).unwrap();
        spec.bonded.insert(AccountId(2), 25 * VERN_PER_VRNM);
        spec.supply.liquid_supply -= 25 * VERN_PER_VRNM;
        spec.supply.total_bonded += 25 * VERN_PER_VRNM;

        // Mint epoch 0 -> AccountId(0)
        let r0 = ref_smooth_epoch_reward(0);
        spec.supply.total_minted += r0;
        spec.supply.circulating_supply += r0;
        spec.supply.liquid_supply += r0;
        spec.supply.last_minted_epoch = Some(0);
        spec.accounts[0].balance += r0;

        // Express tx: 0 -> 3 (12 VRNM, fee 250 -> 50 burn, 200 fee_recipient=0)
        let (b1, v1) = ref_split_fee_burn(250);
        spec.accounts[0].balance -= 12 * VERN_PER_VRNM + 250;
        spec.accounts[0].ots.consume_leaf(0).unwrap();
        spec.accounts[3].balance += 12 * VERN_PER_VRNM;
        spec.accounts[0].balance += v1;
        spec.supply.liquid_supply -= b1;
        spec.supply.circulating_supply -= b1;
        spec.supply.total_burned += b1;

        // CreateAndFund: 0 -> new AccountId(4) (4 VRNM, fee 100 -> 20 burn, 80 fee_recipient=0)
        let (b2, v2) = ref_split_fee_burn(100);
        spec.accounts[0].balance -= 4 * VERN_PER_VRNM + 100;
        spec.accounts[0].ots.consume_leaf(1).unwrap();
        spec.accounts[0].balance += v2;
        spec.accounts.push(RefAccount {
            addr: new_user_addr,
            balance: 4 * VERN_PER_VRNM,
            ots: RefOtsWindow::empty(),
        });
        spec.supply.liquid_supply -= b2;
        spec.supply.circulating_supply -= b2;
        spec.supply.total_burned += b2;

        // Open pool 1 + deposit 40 VRNM from users[3]
        spec.active_pools.insert(
            1,
            RefActivePool {
                id: 1,
                locked: 40 * VERN_PER_VRNM,
                locked_at_epoch_start: 0,
                withdrawn_this_epoch: 0,
                total_deposited: 40 * VERN_PER_VRNM,
                total_withdrawn: 0,
                supply_cap: 500 * VERN_PER_VRNM,
                spdz_epoch: 0,
            },
        );
        spec.next_pool_id = 2;
        spec.accounts[3].balance -= 40 * VERN_PER_VRNM;
        spec.accounts[3].ots.consume_leaf(0).unwrap();
        spec.pop_nonces.insert(pop_nonce);

        commit_valid_wave(&mut engine, &mut prop, &mut spec, &mut qc_leaf, "wave1");
    }

    // ------------------------------------------------------------------------
    // Wave 2: Canonical Slash -> Unbond intra-block ordering verification!
    //         - First attempt slashing AccountId(1) AND unbonding AccountId(1) in SAME wave
    //           -> MUST FAIL (without freezing when unbound)!
    //         - Then slash AccountId(1) (burn 10 VRNM from its bond) while unbonding honest
    //           AccountId(2) (5 VRNM) + f=1 SPDZ rotation on pool 1 + BeginResharingDrain!
    // ------------------------------------------------------------------------
    {
        let ep = spec.epoch;
        let bad_unbond_slashed = [sign_auth(
            UnbondTx {
                account_id: AccountId(1),
                amount: 5 * VERN_PER_VRNM,
                ots_leaf: next_user_leaf[1],
            },
            ReplayContext::new(CHAIN_ID, SHARD_ID, ep, 0, DomainTag::UnbondStakeAuth),
            DomainTag::UnbondStakeAuth,
            &users[1],
            next_user_leaf[1],
        )];
        let bad_prop = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 2,
            new_view: 2,
            slash_actions: &[(AccountId(1), 10 * VERN_PER_VRNM)],
            unbond_txs: &bad_unbond_slashed,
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
        assert!(matches!(
            engine.preview_candidate_header(&bad_prop),
            Err(CommitGateError::SlashedValidatorUnbond)
        ));
        spec.assert_refines_engine(&engine, "after rejected slash+unbond race");

        // Now commit valid wave 2: slash AccountId(1) by 10 VRNM, unbond honest AccountId(2) by 5 VRNM,
        // rotate SPDZ f=1 epoch on pool 1 (does NOT freeze!), and BeginResharingDrain!
        let good_unbond = [sign_auth(
            UnbondTx {
                account_id: AccountId(2),
                amount: 5 * VERN_PER_VRNM,
                ots_leaf: next_user_leaf[2],
            },
            ReplayContext::new(CHAIN_ID, SHARD_ID, ep, 0, DomainTag::UnbondStakeAuth),
            DomainTag::UnbondStakeAuth,
            &users[2],
            next_user_leaf[2],
        )];
        next_user_leaf[2] += 1;

        let mut prop = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 2,
            new_view: 2,
            slash_actions: &[(AccountId(1), 10 * VERN_PER_VRNM)],
            unbond_txs: &good_unbond,
            bond_txs: &[],
            mint_epoch: None,
            express_txs: &[],
            create_and_fund_txs: &[],
            fee_recipient: AccountId(0),
            open_pools: &[],
            shield_deposits: &[],
            shield_withdrawals: &[],
            spdz_solvency_anomalies: &[],
            spdz_f1_rotations: &[ShieldedPoolId(1)],
            pop_submission: None,
            circuit_ops: None,
            commit_checkpoint_mst: true,
            epoch_barrier: Some(EpochBarrierAction::BeginResharingDrain),
        };

        // Update spec
        spec.slashed.insert(AccountId(1));
        *spec.bonded.get_mut(&AccountId(1)).unwrap() -= 10 * VERN_PER_VRNM;
        spec.supply.total_bonded -= 10 * VERN_PER_VRNM;
        spec.supply.circulating_supply -= 10 * VERN_PER_VRNM;
        spec.supply.total_burned += 10 * VERN_PER_VRNM;

        *spec.bonded.get_mut(&AccountId(2)).unwrap() -= 5 * VERN_PER_VRNM;
        spec.supply.total_bonded -= 5 * VERN_PER_VRNM;
        spec.supply.liquid_supply += 5 * VERN_PER_VRNM;
        spec.accounts[2].balance += 5 * VERN_PER_VRNM;
        spec.accounts[2].ots.consume_leaf(1).unwrap();

        spec.active_pools.get_mut(&1).unwrap().spdz_epoch += 1;
        spec.epoch_phase = EpochPhase::ResharingDrain {
            from_epoch: 0,
            to_epoch: 1,
        };

        commit_valid_wave(&mut engine, &mut prop, &mut spec, &mut qc_leaf, "wave2");
    }

    // ------------------------------------------------------------------------
    // Wave 3..=6: Skipped-Epoch Minting + Shielded Withdraw + Anomaly Drain!
    //   - Wave 3: FinalizeEpochRotation -> epoch = 1 (DO NOT mint epoch 1 -> skipped!)
    //   - Wave 4: BeginResharingDrain (1 -> 2) + Active Shielded Withdraw (3 VRNM from pool 1)
    //   - Wave 5: FinalizeEpochRotation -> epoch = 2
    //   - Wave 6: Mint epoch 2 (skipped epoch 1!), migrate pool 1 via SolvencyAnomaly -> drain
    //   - Wave 7: Withdraw remaining 37 VRNM from draining pool 1 (proving zero velocity lockout!)
    // ------------------------------------------------------------------------
    {
        // Wave 3: FinalizeEpochRotation (0 -> 1), skipping epoch 1 mint!
        let mut prop3 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 3,
            new_view: 3,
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
            epoch_barrier: Some(EpochBarrierAction::FinalizeEpochRotation),
        };
        spec.epoch = 1;
        spec.epoch_phase = EpochPhase::Active(1);
        for p in spec.active_pools.values_mut() {
            p.locked_at_epoch_start = p.locked;
            p.withdrawn_this_epoch = 0;
        }
        commit_valid_wave(&mut engine, &mut prop3, &mut spec, &mut qc_leaf, "wave3");

        // Wave 4: Active shielded withdraw (3 VRNM from pool 1, within 10% of 40 VRNM = 4 VRNM cap)
        //         + BeginResharingDrain (1 -> 2).
        let wd_null_1 = {
            let mut h = Sha3_256::new();
            h.update(&next_nullifier_nonce.to_le_bytes());
            next_nullifier_nonce += 1;
            h.finalize()
        };
        let wd_tx_1 = ShieldWithdrawTx {
            pool_id: ShieldedPoolId(1),
            recipient_id: AccountId(3),
            amount: 3 * VERN_PER_VRNM,
            ots_leaf: next_user_leaf[3],
            withdraw_nullifier: wd_null_1,
        };
        let wd_auth_1 = sign_auth(
            wd_tx_1,
            ReplayContext::new(CHAIN_ID, SHARD_ID, 1, 1, DomainTag::ShieldWithdrawAuth),
            DomainTag::ShieldWithdrawAuth,
            &users[3],
            next_user_leaf[3],
        );
        let wd_qc_1 = sign_withdraw_qc(
            CHAIN_ID,
            SHARD_ID,
            1,
            ShieldedPoolId(1),
            4,
            4,
            wd_auth_1.payload_digest(),
            comm_root,
            &signers,
            &pubkeys,
            qc_leaf % 32,
        );
        qc_leaf += 1;
        next_user_leaf[3] += 1;

        let wds = [AuthenticatedShieldWithdraw {
            auth: wd_auth_1,
            withdraw_qc: wd_qc_1,
        }];
        let mut prop4 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 4,
            new_view: 4,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch: None,
            express_txs: &[],
            create_and_fund_txs: &[],
            fee_recipient: AccountId(0),
            open_pools: &[],
            shield_deposits: &[],
            shield_withdrawals: &wds,
            spdz_solvency_anomalies: &[],
            spdz_f1_rotations: &[],
            pop_submission: None,
            circuit_ops: None,
            commit_checkpoint_mst: true,
            epoch_barrier: Some(EpochBarrierAction::BeginResharingDrain),
        };
        spec.spent_shield_nullifiers.insert(wd_null_1);
        {
            let p = spec.active_pools.get_mut(&1).unwrap();
            p.locked -= 3 * VERN_PER_VRNM;
            p.withdrawn_this_epoch += 3 * VERN_PER_VRNM;
            p.total_withdrawn += 3 * VERN_PER_VRNM;
        }
        spec.accounts[3].balance += 3 * VERN_PER_VRNM;
        spec.accounts[3].ots.consume_leaf(1).unwrap();
        spec.epoch_phase = EpochPhase::ResharingDrain {
            from_epoch: 1,
            to_epoch: 2,
        };
        commit_valid_wave(&mut engine, &mut prop4, &mut spec, &mut qc_leaf, "wave4");

        // Wave 5: FinalizeEpochRotation -> epoch = 2
        let mut prop5 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 5,
            new_view: 5,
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
            epoch_barrier: Some(EpochBarrierAction::FinalizeEpochRotation),
        };
        spec.epoch = 2;
        spec.epoch_phase = EpochPhase::Active(2);
        for p in spec.active_pools.values_mut() {
            p.locked_at_epoch_start = p.locked;
            p.withdrawn_this_epoch = 0;
        }
        commit_valid_wave(&mut engine, &mut prop5, &mut spec, &mut qc_leaf, "wave5");

        // Wave 6: Mint epoch 2 (after skipping epoch 1!) + Migrate pool 1 to DrainingPoolsMerkleMap!
        let anomaly = mint_solvency_anomaly(
            CHAIN_ID,
            SHARD_ID,
            2,
            spec.active_pools.get(&1).unwrap().spdz_epoch,
            ShieldedPoolId(1),
            comm_root,
            &signers,
            &pubkeys,
            qc_leaf % 32,
        );
        qc_leaf += 1;
        let anomalies = [anomaly];
        let mut prop6 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 6,
            new_view: 6,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch: Some((2, AccountId(0))),
            express_txs: &[],
            create_and_fund_txs: &[],
            fee_recipient: AccountId(0),
            open_pools: &[],
            shield_deposits: &[],
            shield_withdrawals: &[],
            spdz_solvency_anomalies: &anomalies,
            spdz_f1_rotations: &[],
            pop_submission: None,
            circuit_ops: None,
            commit_checkpoint_mst: true,
            epoch_barrier: None,
        };
        let r2 = ref_smooth_epoch_reward(2);
        spec.supply.total_minted += r2;
        spec.supply.circulating_supply += r2;
        spec.supply.liquid_supply += r2;
        spec.supply.last_minted_epoch = Some(2);
        spec.accounts[0].balance += r2;
        let migrated = spec.active_pools.remove(&1).unwrap();
        spec.draining_pools.insert(
            1,
            RefDrainingPool {
                id: migrated.id,
                locked: migrated.locked,
                total_deposited: migrated.total_deposited,
                total_withdrawn: migrated.total_withdrawn,
                supply_cap: migrated.supply_cap,
            },
        );
        commit_valid_wave(&mut engine, &mut prop6, &mut spec, &mut qc_leaf, "wave6");

        // Wave 7: Full 37 VRNM withdrawal from draining pool 1 (unconstrained by velocity cap!).
        let wd_null_2 = {
            let mut h = Sha3_256::new();
            h.update(&next_nullifier_nonce.to_le_bytes());
            h.finalize()
        };
        let wd_tx_2 = ShieldWithdrawTx {
            pool_id: ShieldedPoolId(1),
            recipient_id: AccountId(3),
            amount: 37 * VERN_PER_VRNM,
            ots_leaf: next_user_leaf[3],
            withdraw_nullifier: wd_null_2,
        };
        let wd_auth_2 = sign_auth(
            wd_tx_2,
            ReplayContext::new(CHAIN_ID, SHARD_ID, 2, 1, DomainTag::ShieldWithdrawAuth),
            DomainTag::ShieldWithdrawAuth,
            &users[3],
            next_user_leaf[3],
        );
        let wd_qc_2 = sign_withdraw_qc(
            CHAIN_ID,
            SHARD_ID,
            2,
            ShieldedPoolId(1),
            7,
            7,
            wd_auth_2.payload_digest(),
            comm_root,
            &signers,
            &pubkeys,
            qc_leaf % 32,
        );
        qc_leaf += 1;
        next_user_leaf[3] += 1;
        let wds2 = [AuthenticatedShieldWithdraw {
            auth: wd_auth_2,
            withdraw_qc: wd_qc_2,
        }];
        let mut prop7 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 7,
            new_view: 7,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch: None,
            express_txs: &[],
            create_and_fund_txs: &[],
            fee_recipient: AccountId(0),
            open_pools: &[],
            shield_deposits: &[],
            shield_withdrawals: &wds2,
            spdz_solvency_anomalies: &[],
            spdz_f1_rotations: &[],
            pop_submission: None,
            circuit_ops: None,
            commit_checkpoint_mst: true,
            epoch_barrier: None,
        };
        spec.spent_shield_nullifiers.insert(wd_null_2);
        {
            let d = spec.draining_pools.get_mut(&1).unwrap();
            d.locked -= 37 * VERN_PER_VRNM;
            d.total_withdrawn += 37 * VERN_PER_VRNM;
        }
        spec.accounts[3].balance += 37 * VERN_PER_VRNM;
        spec.accounts[3].ots.consume_leaf(2).unwrap();
        commit_valid_wave(&mut engine, &mut prop7, &mut spec, &mut qc_leaf, "wave7");
        assert_eq!(engine.header().shielded_total_locked(), 0);
    }

    // ------------------------------------------------------------------------
    // Waves 8..=60: 53 Randomized Multi-Tx PQ-Authenticated Waves (~200+ ops)
    //               exercising Express transfers, fee burns, bonds, unbonds,
    //               checkpoint MST toggles, and exact bit-for-bit refinement!
    // ------------------------------------------------------------------------
    let mut rng = SplitMix64::new(0x4B45_524E_454C_5756);
    for w in 8u64..=60u64 {
        let ep = spec.epoch;
        let mut express_auths: Vec<VerifiedAuth<ExpressTx>> = Vec::new();
        let batch_n = 1 + (rng.next_range(3) as usize);
        let fee_recip = AccountId((rng.next_u64() as u32) % 4);
        let mut temp_spec = spec.clone();

        for _ in 0..batch_n {
            let s = (rng.next_u64() as usize) % 4;
            let mut r = (rng.next_u64() as usize) % 4;
            if r == s {
                r = (s + 1) % 4;
            }
            if next_user_leaf[s] >= 60 {
                continue;
            }
            let amount = 100 + rng.next_range(100_000);
            let fee = MIN_BASE_FEE_VERN + rng.next_range(200);
            if temp_spec.accounts[s].balance < amount + fee {
                continue;
            }
            let leaf = next_user_leaf[s];
            next_user_leaf[s] += 1;
            let tx = ExpressTx {
                sender_id: AccountId(s as u32),
                recipient_id: AccountId(r as u32),
                amount,
                fee,
                ots_leaf: leaf,
            };
            express_auths.push(sign_auth(
                tx,
                ReplayContext::new(CHAIN_ID, SHARD_ID, ep, 0, DomainTag::ExpressTxAuth),
                DomainTag::ExpressTxAuth,
                &users[s],
                leaf,
            ));

            let (burned, val_share) = ref_split_fee_burn(fee);
            temp_spec.accounts[s].balance -= amount + fee;
            temp_spec.accounts[s].ots.consume_leaf(leaf).unwrap();
            temp_spec.accounts[r].balance += amount;
            temp_spec.accounts[fee_recip.0 as usize].balance += val_share;
            temp_spec.supply.liquid_supply -= burned;
            temp_spec.supply.circulating_supply -= burned;
            temp_spec.supply.total_burned += burned;
        }

        let ckpt = (w % 2) == 0;
        let mut prop = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: w,
            new_view: w,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch: None,
            express_txs: &express_auths,
            create_and_fund_txs: &[],
            fee_recipient: fee_recip,
            open_pools: &[],
            shield_deposits: &[],
            shield_withdrawals: &[],
            spdz_solvency_anomalies: &[],
            spdz_f1_rotations: &[],
            pop_submission: None,
            circuit_ops: None,
            commit_checkpoint_mst: ckpt,
            epoch_barrier: None,
        };
        spec = temp_spec;
        commit_valid_wave(
            &mut engine,
            &mut prop,
            &mut spec,
            &mut qc_leaf,
            &format!("rand_wave_{w}"),
        );
    }

    // ------------------------------------------------------------------------
    // Adversarial Unbound / Swapped QC, Stale Height, and Stale View Matrix
    // (100% MUST fail cleanly WITHOUT freezing the kernel!)
    // ------------------------------------------------------------------------
    {
        let next_h = spec.height + 1;
        let next_v = spec.view + 5;
        let empty_prop = |h: u64, v: u64, hash: [u8; 32], claimed: Option<[u8; KERNEL_HEADER_BYTES]>| {
            WaveProposal {
                proposed_header_hash: hash,
                claimed_header_bytes: claimed,
                new_height: h,
                new_view: v,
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
        };

        let cand_good = engine
            .preview_candidate_header(&empty_prop(next_h, next_v, [0u8; 32], None))
            .unwrap();
        let good_hash = cand_good.compute_header_hash();
        let good_bytes = cand_good.to_canonical_bytes();

        // 1. Wrong proposed_header_hash vs QC digest -> UnboundPayload (no freeze)
        let qc_good = sign_finality_qc(
            CHAIN_ID, SHARD_ID, spec.epoch, next_h, next_v, good_hash, comm_root, &signers, &pubkeys, 0,
        );
        let p_wrong_hash = empty_prop(next_h, next_v, [0xFFu8; 32], Some(good_bytes));
        assert!(matches!(
            engine.stage_wave(&p_wrong_hash, &qc_good),
            Err(CommitGateError::UnboundPayload)
        ));

        // 2. Wrong chain_id in QC -> UnboundPayload (no freeze)
        let qc_wrong_chain = sign_finality_qc(
            CHAIN_ID + 1, SHARD_ID, spec.epoch, next_h, next_v, good_hash, comm_root, &signers, &pubkeys, 1,
        );
        let p_good = empty_prop(next_h, next_v, good_hash, Some(good_bytes));
        assert!(matches!(
            engine.stage_wave(&p_good, &qc_wrong_chain),
            Err(CommitGateError::UnboundPayload)
        ));

        // 3. Wrong shard_id in QC -> UnboundPayload (no freeze)
        let qc_wrong_shard = sign_finality_qc(
            CHAIN_ID, SHARD_ID + 1, spec.epoch, next_h, next_v, good_hash, comm_root, &signers, &pubkeys, 2,
        );
        assert!(matches!(
            engine.stage_wave(&p_good, &qc_wrong_shard),
            Err(CommitGateError::UnboundPayload)
        ));

        // 4. Wrong epoch in QC -> UnboundPayload (no freeze)
        let qc_wrong_epoch = sign_finality_qc(
            CHAIN_ID, SHARD_ID, spec.epoch + 1, next_h, next_v, good_hash, comm_root, &signers, &pubkeys, 3,
        );
        assert!(matches!(
            engine.stage_wave(&p_good, &qc_wrong_epoch),
            Err(CommitGateError::UnboundPayload)
        ));

        // 5. Wrong committee_root in QC -> UnboundPayload (no freeze)
        let qc_wrong_comm = sign_finality_qc(
            CHAIN_ID, SHARD_ID, spec.epoch, next_h, next_v, good_hash, other_comm_root, &other_signers, &other_pubkeys, 0,
        );
        assert!(matches!(
            engine.stage_wave(&p_good, &qc_wrong_comm),
            Err(CommitGateError::UnboundPayload)
        ));

        // 6. Stale height (height == current) & future height (height == current + 2) -> StaleOrOutOfOrderHeight (no freeze)
        let qc_stale_h = sign_finality_qc(
            CHAIN_ID, SHARD_ID, spec.epoch, spec.height, next_v, good_hash, comm_root, &signers, &pubkeys, 4,
        );
        assert!(matches!(
            engine.stage_wave(&empty_prop(spec.height, next_v, good_hash, None), &qc_stale_h),
            Err(CommitGateError::StaleOrOutOfOrderHeight)
        ));
        let qc_future_h = sign_finality_qc(
            CHAIN_ID, SHARD_ID, spec.epoch, next_h + 1, next_v, good_hash, comm_root, &signers, &pubkeys, 5,
        );
        assert!(matches!(
            engine.stage_wave(&empty_prop(next_h + 1, next_v, good_hash, None), &qc_future_h),
            Err(CommitGateError::StaleOrOutOfOrderHeight)
        ));

        // 7. Swapped tx_root inside claimed_header_bytes -> UnboundPayload (no freeze)
        let mut swapped_tx = good_bytes;
        swapped_tx[191] ^= 0xFF;
        let swapped_tx_hash = compute_header_hash_from_bytes(&swapped_tx);
        let qc_swapped_tx = sign_finality_qc(
            CHAIN_ID, SHARD_ID, spec.epoch, next_h, next_v, swapped_tx_hash, comm_root, &signers, &pubkeys, 6,
        );
        assert!(matches!(
            engine.stage_wave(&empty_prop(next_h, next_v, swapped_tx_hash, Some(swapped_tx)), &qc_swapped_tx),
            Err(CommitGateError::UnboundPayload)
        ));

        // 8. Swapped prev_header_hash inside claimed_header_bytes -> UnboundPayload (no freeze)
        let mut swapped_prev = good_bytes;
        swapped_prev[319] ^= 0xFF;
        let swapped_prev_hash = compute_header_hash_from_bytes(&swapped_prev);
        let qc_swapped_prev = sign_finality_qc(
            CHAIN_ID, SHARD_ID, spec.epoch, next_h, next_v, swapped_prev_hash, comm_root, &signers, &pubkeys, 7,
        );
        assert!(matches!(
            engine.stage_wave(&empty_prop(next_h, next_v, swapped_prev_hash, Some(swapped_prev)), &qc_swapped_prev),
            Err(CommitGateError::UnboundPayload)
        ));

        // 9. Lock higher view via Prepare QC, then submit delayed lower-view Finality QC -> StaleView (no freeze!)
        let prep_qc = sign_prepare_qc(
            CHAIN_ID, SHARD_ID, spec.epoch, next_h, next_v + 10, good_hash, comm_root, &signers, &pubkeys, 8,
        );
        engine.record_prepare_qc(&prep_qc).unwrap();
        assert!(matches!(
            engine.stage_wave(&p_good, &qc_good),
            Err(CommitGateError::StaleView)
        ));

        // 10. Invalid proposal (bad PoP) WITHOUT claimed_header_bytes -> UnboundPayload (no freeze!)
        let mut bad_pop_prop = empty_prop(next_h, next_v + 11, [0u8; 32], None);
        bad_pop_prop.pop_submission = Some((10, 10, [0x55u8; 32]));
        let mut bad_claimed = engine.header().to_canonical_bytes();
        bad_claimed[10..18].copy_from_slice(&next_h.to_le_bytes());
        bad_claimed[26..34].copy_from_slice(&(next_v + 11).to_le_bytes());
        bad_claimed[34..42].copy_from_slice(&(spec.manifest_seq + 1).to_le_bytes());
        bad_claimed[191..223].copy_from_slice(&compute_wave_ops_root(&bad_pop_prop));
        bad_claimed[319..351].copy_from_slice(&engine.header().compute_header_hash());
        let bad_hash = compute_header_hash_from_bytes(&bad_claimed);
        bad_pop_prop.proposed_header_hash = bad_hash;
        let qc_bad_pop = sign_finality_qc(
            CHAIN_ID, SHARD_ID, spec.epoch, next_h, next_v + 11, bad_hash, comm_root, &signers, &pubkeys, 9,
        );
        assert!(matches!(
            engine.stage_wave(&bad_pop_prop, &qc_bad_pop),
            Err(CommitGateError::UnboundPayload)
        ));

        // Confirm ZERO of the 10 unbound/stale/swapped attacks froze the kernel or altered state!
        assert_eq!(engine.header().freeze_state(), SafetyFreezeState::Active);
        spec.assert_refines_engine(&engine, "after all 10 non-freezing adversarial attacks");

        // --------------------------------------------------------------------
        // Freeze Monotonicity: Canonically-bound invalid QC -> Frozen forever!
        // --------------------------------------------------------------------
        bad_pop_prop.claimed_header_bytes = Some(bad_claimed);
        let freeze_staged = match engine.stage_wave(&bad_pop_prop, &qc_bad_pop) {
            Err(CommitGateError::QuorumSignedInvalidState {
                reason_code: 103,
                freeze_staged,
            }) => freeze_staged,
            other => panic!("expected QuorumSignedInvalidState(103), got {other:?}"),
        };
        let freeze_nonce = freeze_staged.commit_nonce();
        let expected_frozen_state = freeze_staged.frozen_header().freeze_state();
        assert!(matches!(
            expected_frozen_state,
            SafetyFreezeState::Frozen {
                reason_code: 103,
                ..
            }
        ));
        engine.finalize_freeze_infallible(freeze_staged, freeze_nonce);

        spec.freeze_state = expected_frozen_state;
        spec.manifest_seq += 1;
        spec.assert_refines_engine(&engine, "after permanent safety freeze");

        // Post-freeze monotonicity: EVERY state-mutating / staging entrypoint MUST reject with KernelFrozen!
        assert!(matches!(
            engine.stage_wave(&p_good, &qc_good),
            Err(CommitGateError::KernelFrozen(_))
        ));
        assert!(matches!(
            engine.preview_candidate_header(&p_good),
            Err(CommitGateError::KernelFrozen(_))
        ));
        assert!(matches!(
            engine.record_prepare_qc(&prep_qc),
            Err(CommitGateError::KernelFrozen(_))
        ));
        assert!(matches!(
            engine.stage_equivocation_freeze(&qc_good, &qc_swapped_tx),
            Err(CommitGateError::KernelFrozen(_))
        ));
        assert_eq!(engine.header().freeze_state(), expected_frozen_state);
    }
}
