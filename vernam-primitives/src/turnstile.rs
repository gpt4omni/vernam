//! Ring 4 permissionless Shielded Pool Turnstile primitives: unbounded `ShieldedPoolId`,
//! `MAX_ACTIVE_POOLS = 4`, deterministic 10%/epoch velocity cap with `MIN_EPOCH_WITHDRAW_FLOOR`,
//! `DrainingPoolEntry`, and quorum-authenticated `VerifiedMacReceipt`-backed
//! `TurnstileSolvencyAnomaly` (`LOW-R3-02`, `CRIT-03`).

use crate::domains::DomainTag;
use crate::field::PublicField;
use crate::keccak256::{Sha3_256, ct_eq_32};
use crate::proof_tokens::{PhaseTurnstileAudit, VerifiedQuorumCert};
use crate::spdz::VerifiedMacReceipt;
use crate::supply::VERN_PER_VRNM;

/// Maximum number of inline active deposit-accepting shielded pools (`HIGH-R2-01`).
/// Any pool entering `drain_only` is immediately migrated into the unbounded
/// `DrainingPoolsMerkleMap` so abandoned dust never wedges an active slot.
pub const MAX_ACTIVE_POOLS: usize = 4;

/// Minimum single-epoch withdrawal floor (`1 VRNM` = `100_000_000 vern`) preventing
/// rounding-to-zero dust lockout when `locked_at_epoch_start < 10` (`HIGH-R2-02`).
pub const MIN_EPOCH_WITHDRAW_FLOOR: u64 = VERN_PER_VRNM;

/// Exact canonical serialized byte length of an active [`ShieldedPoolTurnstile`].
pub const ACTIVE_POOL_BYTES: usize = 65;

/// Exact canonical serialized byte length of a [`DrainingPoolEntry`].
pub const DRAINING_POOL_BYTES: usize = 56;

/// Monotonic unbounded shielded pool identifier.
#[repr(transparent)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ShieldedPoolId(pub u64);

/// Errors returned by shielded pool turnstile operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TurnstileError {
    /// Attempted deposit or withdrawal of 0 vern.
    ZeroAmount,
    /// Pool is in `drain_only` mode and rejects all new deposits.
    PoolDrainOnly,
    /// Deposit would exceed the pool's configured `supply_cap`.
    SupplyCapExceeded,
    /// Withdrawal exceeds the pool's locked escrow balance (turnstile invariant!).
    PoolOverdraw,
    /// Withdrawal exceeds the deterministic 10%/epoch velocity cap for an active pool.
    VelocityCapExceeded,
    /// Arithmetic overflow in cumulative pool accounting.
    ArithmeticOverflow,
    /// Attempted to construct `TurnstileSolvencyAnomaly` with `delta_solvency == 0`.
    ZeroAnomalyDelta,
    /// Anomaly proof was targeted at a different `ShieldedPoolId`, `spdz_epoch`, or committee.
    PoolIdMismatch,
    /// Anomaly proof failed quorum-authenticated opening transcript verification (`CRIT-03`).
    InvalidAuditQuorum,
    /// Active pool slots are full (`MAX_ACTIVE_POOLS = 4`).
    ActivePoolSlotsFull,
    /// Requested pool ID was not found in active or draining registries.
    PoolNotFound,
    /// Persisted pool bytes failed canonical decoding or invariant verification.
    CorruptPoolState,
}

/// Compute the canonical SHA3-256 opening transcript digest bound into
/// `VerifiedQuorumCert<PhaseTurnstileAudit>` and [`TurnstileSolvencyAnomaly`] (`CRIT-03`).
#[allow(clippy::too_many_arguments)]
pub fn compute_turnstile_audit_transcript_digest(
    chain_id: u64,
    shard_id: u16,
    audit_epoch: u64,
    spdz_epoch: u64,
    pool_id: ShieldedPoolId,
    opening_seq: u64,
    committee_root: &[u8; 32],
    delta_solvency: PublicField,
    residual_count: usize,
    residuals_digest: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM-TURNSTILE-AUDIT-V1");
    h.update(&chain_id.to_le_bytes());
    h.update(&shard_id.to_le_bytes());
    h.update(&audit_epoch.to_le_bytes());
    h.update(&spdz_epoch.to_le_bytes());
    h.update(&pool_id.0.to_le_bytes());
    h.update(&opening_seq.to_le_bytes());
    h.update(committee_root);
    h.update(&delta_solvency.as_u128().to_le_bytes());
    h.update(&(residual_count as u64).to_le_bytes());
    h.update(residuals_digest);
    h.finalize()
}

/// Objective, quorum-authenticated proof that an epoch-boundary SPDZ conservation sum audit
/// (`open([sum bal_i] - pool[k].locked)`) yielded a non-zero residual (`LOW-R3-02`, `CRIT-03`).
///
/// Can ONLY be minted from BOTH:
/// 1. An authenticated [`VerifiedMacReceipt<'a>`] produced inside
///    `EpochTaintLatch::with_exclusive_opening` covering all `committee_size` party residuals, AND
/// 2. A [`VerifiedQuorumCert<PhaseTurnstileAudit>`] signed by `>= 2f + 1` active committee
///    validators over the exact opening transcript digest bound to
///    `(chain_id, shard_id, audit_epoch, spdz_epoch, pool_id, committee_root, delta_solvency)`.
///
/// Therefore, neither an `f = 1` Byzantine `MacCheckFailed` nor a throwaway local
/// `EpochTaintLatch` can ever fabricate a `TurnstileSolvencyAnomaly`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TurnstileSolvencyAnomaly {
    chain_id: u64,
    pool_id: ShieldedPoolId,
    shard_id: u16,
    spdz_epoch: u64,
    opening_seq: u64,
    audit_epoch: u64,
    committee_root: [u8; 32],
    transcript_digest: [u8; 32],
    delta_solvency: PublicField,
}

impl TurnstileSolvencyAnomaly {
    /// Mint an objective, quorum-authenticated [`TurnstileSolvencyAnomaly`] backed by both
    /// a [`VerifiedMacReceipt<'a>`] and a [`VerifiedQuorumCert<PhaseTurnstileAudit>`] (`CRIT-03`).
    pub fn from_verified_audit<'a>(
        pool_id: ShieldedPoolId,
        audit_epoch: u64,
        delta_solvency: PublicField,
        receipt: &VerifiedMacReceipt<'a>,
        audit_qc: &VerifiedQuorumCert<PhaseTurnstileAudit>,
    ) -> Result<Self, TurnstileError> {
        if delta_solvency.is_zero() {
            return Err(TurnstileError::ZeroAnomalyDelta);
        }
        let ctx = audit_qc.context();
        if ctx.domain != DomainTag::FraudCertTurnstile
            || ctx.shard_id != receipt.shard_id()
            || ctx.epoch != audit_epoch
            || ctx.pool_id != pool_id.0
        {
            return Err(TurnstileError::InvalidAuditQuorum);
        }
        // Forbid trivial 1-element throwaway residual slices: the opening MUST cover the
        // full committee's SPDZ MAC residuals (`residual_count == committee_size >= 4`).
        if receipt.residual_count() != audit_qc.bft_params().committee_size {
            return Err(TurnstileError::InvalidAuditQuorum);
        }
        let committee_root = audit_qc.committee_root();
        let residuals_digest = receipt.residuals_digest();
        let expected_transcript = compute_turnstile_audit_transcript_digest(
            ctx.chain_id,
            receipt.shard_id(),
            audit_epoch,
            receipt.epoch_id(),
            pool_id,
            receipt.opening_seq(),
            &committee_root,
            delta_solvency,
            receipt.residual_count(),
            &residuals_digest,
        );
        if !ct_eq_32(&audit_qc.digest(), &expected_transcript) {
            return Err(TurnstileError::InvalidAuditQuorum);
        }
        Ok(Self {
            chain_id: ctx.chain_id,
            pool_id,
            shard_id: receipt.shard_id(),
            spdz_epoch: receipt.epoch_id(),
            opening_seq: receipt.opening_seq(),
            audit_epoch,
            committee_root,
            transcript_digest: expected_transcript,
            delta_solvency,
        })
    }

    #[inline(always)]
    pub const fn chain_id(&self) -> u64 {
        self.chain_id
    }

    #[inline(always)]
    pub const fn pool_id(&self) -> ShieldedPoolId {
        self.pool_id
    }

    #[inline(always)]
    pub const fn shard_id(&self) -> u16 {
        self.shard_id
    }

    #[inline(always)]
    pub const fn spdz_epoch(&self) -> u64 {
        self.spdz_epoch
    }

    #[inline(always)]
    pub const fn opening_seq(&self) -> u64 {
        self.opening_seq
    }

    #[inline(always)]
    pub const fn audit_epoch(&self) -> u64 {
        self.audit_epoch
    }

    #[inline(always)]
    pub const fn committee_root(&self) -> [u8; 32] {
        self.committee_root
    }

    #[inline(always)]
    pub const fn transcript_digest(&self) -> [u8; 32] {
        self.transcript_digest
    }

    #[inline(always)]
    pub const fn delta_solvency(&self) -> PublicField {
        self.delta_solvency
    }
}

/// Sealed per-pool shielded turnstile enforcing:
/// - Exact locked balance accounting (`locked + total_withdrawn == total_deposited`)
/// - Instantaneous supply cap on deposits (`locked + amount <= supply_cap`)
/// - Deterministic 10%/epoch withdrawal velocity cap (`max(MIN_EPOCH_WITHDRAW_FLOOR, locked_at_epoch_start / 10)`)
/// - Zero subjective committee kill-switches: `drain_only` flips ONLY on objective
///   [`TurnstileSolvencyAnomaly`]!
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ShieldedPoolTurnstile {
    id: ShieldedPoolId,
    locked: u64,
    locked_at_epoch_start: u64,
    withdrawn_this_epoch: u64,
    total_deposited: u64,
    total_withdrawn: u64,
    supply_cap: u64,
    spdz_epoch: u64,
    drain_only: bool,
}

impl ShieldedPoolTurnstile {
    /// Create a fresh active shielded pool with zero locked balance and given `supply_cap`.
    pub const fn new(id: ShieldedPoolId, supply_cap: u64) -> Self {
        Self {
            id,
            locked: 0,
            locked_at_epoch_start: 0,
            withdrawn_this_epoch: 0,
            total_deposited: 0,
            total_withdrawn: 0,
            supply_cap,
            spdz_epoch: 0,
            drain_only: false,
        }
    }

    /// Fixed 65-byte canonical little-endian serialization for durable state persistence (`CRIT-02`).
    pub const fn to_canonical_bytes(&self) -> [u8; ACTIVE_POOL_BYTES] {
        let mut out = [0u8; ACTIVE_POOL_BYTES];
        let b0 = self.id.0.to_le_bytes();
        let b1 = self.locked.to_le_bytes();
        let b2 = self.locked_at_epoch_start.to_le_bytes();
        let b3 = self.withdrawn_this_epoch.to_le_bytes();
        let b4 = self.total_deposited.to_le_bytes();
        let b5 = self.total_withdrawn.to_le_bytes();
        let b6 = self.supply_cap.to_le_bytes();
        let b7 = self.spdz_epoch.to_le_bytes();
        let mut i = 0usize;
        while i < 8 {
            out[i] = b0[i];
            out[8 + i] = b1[i];
            out[16 + i] = b2[i];
            out[24 + i] = b3[i];
            out[32 + i] = b4[i];
            out[40 + i] = b5[i];
            out[48 + i] = b6[i];
            out[56 + i] = b7[i];
            i += 1;
        }
        out[64] = if self.drain_only { 1 } else { 0 };
        out
    }

    /// Strictly decode and re-verify all turnstile invariants from 65 canonical bytes (`CRIT-02`).
    pub const fn from_verified_bytes(bytes: &[u8; ACTIVE_POOL_BYTES]) -> Result<Self, TurnstileError> {
        let id = ShieldedPoolId(u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]));
        let locked = u64::from_le_bytes([
            bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
        ]);
        let locked_at_epoch_start = u64::from_le_bytes([
            bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23],
        ]);
        let withdrawn_this_epoch = u64::from_le_bytes([
            bytes[24], bytes[25], bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31],
        ]);
        let total_deposited = u64::from_le_bytes([
            bytes[32], bytes[33], bytes[34], bytes[35], bytes[36], bytes[37], bytes[38], bytes[39],
        ]);
        let total_withdrawn = u64::from_le_bytes([
            bytes[40], bytes[41], bytes[42], bytes[43], bytes[44], bytes[45], bytes[46], bytes[47],
        ]);
        let supply_cap = u64::from_le_bytes([
            bytes[48], bytes[49], bytes[50], bytes[51], bytes[52], bytes[53], bytes[54], bytes[55],
        ]);
        let spdz_epoch = u64::from_le_bytes([
            bytes[56], bytes[57], bytes[58], bytes[59], bytes[60], bytes[61], bytes[62], bytes[63],
        ]);
        let drain_only = match bytes[64] {
            0 => false,
            1 => true,
            _ => return Err(TurnstileError::CorruptPoolState),
        };
        if id.0 == 0 || locked > supply_cap {
            return Err(TurnstileError::CorruptPoolState);
        }
        let Some(sum) = locked.checked_add(total_withdrawn) else {
            return Err(TurnstileError::CorruptPoolState);
        };
        if sum != total_deposited || withdrawn_this_epoch > total_withdrawn {
            return Err(TurnstileError::CorruptPoolState);
        }
        Ok(Self {
            id,
            locked,
            locked_at_epoch_start,
            withdrawn_this_epoch,
            total_deposited,
            total_withdrawn,
            supply_cap,
            spdz_epoch,
            drain_only,
        })
    }

    #[inline(always)]
    pub const fn id(&self) -> ShieldedPoolId {
        self.id
    }

    #[inline(always)]
    pub const fn locked(&self) -> u64 {
        self.locked
    }

    #[inline(always)]
    pub const fn locked_at_epoch_start(&self) -> u64 {
        self.locked_at_epoch_start
    }

    #[inline(always)]
    pub const fn withdrawn_this_epoch(&self) -> u64 {
        self.withdrawn_this_epoch
    }

    #[inline(always)]
    pub const fn total_deposited(&self) -> u64 {
        self.total_deposited
    }

    #[inline(always)]
    pub const fn total_withdrawn(&self) -> u64 {
        self.total_withdrawn
    }

    #[inline(always)]
    pub const fn supply_cap(&self) -> u64 {
        self.supply_cap
    }

    #[inline(always)]
    pub const fn spdz_epoch(&self) -> u64 {
        self.spdz_epoch
    }

    #[inline(always)]
    pub const fn is_drain_only(&self) -> bool {
        self.drain_only
    }

    /// Deterministic per-epoch withdrawal velocity limit:
    /// `max(MIN_EPOCH_WITHDRAW_FLOOR, locked_at_epoch_start / 10)`.
    #[inline(always)]
    pub const fn epoch_withdrawal_limit(&self) -> u64 {
        let ten_pct = self.locked_at_epoch_start / 10;
        if ten_pct > MIN_EPOCH_WITHDRAW_FLOOR {
            ten_pct
        } else {
            MIN_EPOCH_WITHDRAW_FLOOR
        }
    }

    /// Deposit `amount` vern from Express into this shielded pool.
    pub fn deposit(&mut self, amount: u64) -> Result<(), TurnstileError> {
        if amount == 0 {
            return Err(TurnstileError::ZeroAmount);
        }
        if self.drain_only {
            return Err(TurnstileError::PoolDrainOnly);
        }
        let new_locked = self
            .locked
            .checked_add(amount)
            .ok_or(TurnstileError::ArithmeticOverflow)?;
        if new_locked > self.supply_cap {
            return Err(TurnstileError::SupplyCapExceeded);
        }
        let new_deposited = self
            .total_deposited
            .checked_add(amount)
            .ok_or(TurnstileError::ArithmeticOverflow)?;
        self.locked = new_locked;
        self.total_deposited = new_deposited;
        Ok(())
    }

    /// Withdraw `amount` vern from this shielded pool back into Express, enforcing BOTH
    /// exact turnstile solvency (`amount <= locked`) AND the 10%/epoch velocity cap.
    pub fn withdraw(&mut self, amount: u64) -> Result<(), TurnstileError> {
        if amount == 0 {
            return Err(TurnstileError::ZeroAmount);
        }
        if amount > self.locked {
            return Err(TurnstileError::PoolOverdraw);
        }
        let next_epoch_withdrawn = self
            .withdrawn_this_epoch
            .checked_add(amount)
            .ok_or(TurnstileError::ArithmeticOverflow)?;
        if !self.drain_only && next_epoch_withdrawn > self.epoch_withdrawal_limit() {
            return Err(TurnstileError::VelocityCapExceeded);
        }
        let new_total_withdrawn = self
            .total_withdrawn
            .checked_add(amount)
            .ok_or(TurnstileError::ArithmeticOverflow)?;
        self.locked -= amount;
        self.withdrawn_this_epoch = next_epoch_withdrawn;
        self.total_withdrawn = new_total_withdrawn;
        Ok(())
    }

    /// Anchor `locked_at_epoch_start = locked` and reset `withdrawn_this_epoch = 0` at an
    /// L1 epoch boundary.
    pub fn on_epoch_rollover(&mut self) {
        self.locked_at_epoch_start = self.locked;
        self.withdrawn_this_epoch = 0;
    }

    /// Rotate `spdz_epoch` on an `f = 1` SPDZ MAC abort without touching `drain_only` or `id`.
    pub fn rotate_spdz_epoch(&mut self) -> Result<u64, TurnstileError> {
        let next = self
            .spdz_epoch
            .checked_add(1)
            .ok_or(TurnstileError::ArithmeticOverflow)?;
        self.spdz_epoch = next;
        Ok(next)
    }

    /// Permanently freeze new deposits on objective [`TurnstileSolvencyAnomaly`] and emit the
    /// [`DrainingPoolEntry`] for immediate migration into `DrainingPoolsMerkleMap`.
    pub fn freeze_to_draining_entry(
        &mut self,
        anomaly: &TurnstileSolvencyAnomaly,
    ) -> Result<DrainingPoolEntry, TurnstileError> {
        if anomaly.pool_id != self.id || anomaly.spdz_epoch != self.spdz_epoch {
            return Err(TurnstileError::PoolIdMismatch);
        }
        self.drain_only = true;
        Ok(DrainingPoolEntry {
            id: self.id,
            locked: self.locked,
            total_deposited: self.total_deposited,
            total_withdrawn: self.total_withdrawn,
            anomaly_delta: anomaly.delta_solvency.as_u128(),
            frozen_at_epoch: anomaly.audit_epoch,
        })
    }
}

/// Canonical entry stored in the unbounded kernel `DrainingPoolsMerkleMap` (`HIGH-R2-01`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DrainingPoolEntry {
    pub id: ShieldedPoolId,
    pub locked: u64,
    pub total_deposited: u64,
    pub total_withdrawn: u64,
    pub anomaly_delta: u128,
    pub frozen_at_epoch: u64,
}

impl DrainingPoolEntry {
    /// Fixed 56-byte canonical little-endian serialization for Merkle leaf hashing & persistence.
    pub const fn to_canonical_bytes(&self) -> [u8; DRAINING_POOL_BYTES] {
        let mut out = [0u8; DRAINING_POOL_BYTES];
        let b0 = self.id.0.to_le_bytes();
        let b1 = self.locked.to_le_bytes();
        let b2 = self.total_deposited.to_le_bytes();
        let b3 = self.total_withdrawn.to_le_bytes();
        let b4 = self.anomaly_delta.to_le_bytes();
        let b5 = self.frozen_at_epoch.to_le_bytes();

        let mut i = 0usize;
        while i < 8 {
            out[i] = b0[i];
            out[8 + i] = b1[i];
            out[16 + i] = b2[i];
            out[24 + i] = b3[i];
            out[48 + i] = b5[i];
            i += 1;
        }
        let mut i = 0usize;
        while i < 16 {
            out[32 + i] = b4[i];
            i += 1;
        }
        out
    }

    /// Strictly decode and re-verify invariants from 56 canonical bytes (`CRIT-02`).
    pub const fn from_verified_bytes(
        bytes: &[u8; DRAINING_POOL_BYTES],
    ) -> Result<Self, TurnstileError> {
        let id = ShieldedPoolId(u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]));
        let locked = u64::from_le_bytes([
            bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
        ]);
        let total_deposited = u64::from_le_bytes([
            bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23],
        ]);
        let total_withdrawn = u64::from_le_bytes([
            bytes[24], bytes[25], bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31],
        ]);
        let anomaly_delta = u128::from_le_bytes([
            bytes[32], bytes[33], bytes[34], bytes[35], bytes[36], bytes[37], bytes[38], bytes[39],
            bytes[40], bytes[41], bytes[42], bytes[43], bytes[44], bytes[45], bytes[46], bytes[47],
        ]);
        let frozen_at_epoch = u64::from_le_bytes([
            bytes[48], bytes[49], bytes[50], bytes[51], bytes[52], bytes[53], bytes[54], bytes[55],
        ]);
        if id.0 == 0 || anomaly_delta == 0 || !crate::field::is_canonical(anomaly_delta) {
            return Err(TurnstileError::CorruptPoolState);
        }
        let Some(sum) = locked.checked_add(total_withdrawn) else {
            return Err(TurnstileError::CorruptPoolState);
        };
        if sum != total_deposited {
            return Err(TurnstileError::CorruptPoolState);
        }
        Ok(Self {
            id,
            locked,
            total_deposited,
            total_withdrawn,
            anomaly_delta,
            frozen_at_epoch,
        })
    }

    /// Withdraw up to `locked` from a draining pool without allowing overdraw.
    pub fn withdraw(&mut self, amount: u64) -> Result<(), TurnstileError> {
        if amount == 0 {
            return Err(TurnstileError::ZeroAmount);
        }
        if amount > self.locked {
            return Err(TurnstileError::PoolOverdraw);
        }
        let new_withdrawn = self
            .total_withdrawn
            .checked_add(amount)
            .ok_or(TurnstileError::ArithmeticOverflow)?;
        self.locked -= amount;
        self.total_withdrawn = new_withdrawn;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bft_sm::compute_bft_params;
    use crate::domains::{DomainTag, ReplayContext};
    use crate::field::SecretField;
    use crate::proof_tokens::{
        PqSignerKey, QuorumVoteInput, compute_committee_root,
    };
    use crate::spdz::{EpochTaintLatch, SpdzKernelError, verify_mac_residuals_with_token};

    fn make_sorted_committee(seeds: [[u8; 32]; 4]) -> ([PqSignerKey; 4], [[u8; 32]; 4], [u8; 32]) {
        let mut signers = [
            PqSignerKey::from_seed(seeds[0], 3).unwrap(),
            PqSignerKey::from_seed(seeds[1], 3).unwrap(),
            PqSignerKey::from_seed(seeds[2], 3).unwrap(),
            PqSignerKey::from_seed(seeds[3], 3).unwrap(),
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

    #[test]
    fn test_turnstile_velocity_cap_and_verified_anomaly_migration() {
        let mut pool = ShieldedPoolTurnstile::new(ShieldedPoolId(1), 1_000 * VERN_PER_VRNM);
        pool.deposit(100 * VERN_PER_VRNM).unwrap();
        pool.on_epoch_rollover();
        // 10% of 100 VRNM = 10 VRNM > MIN_EPOCH_WITHDRAW_FLOOR (1 VRNM)
        assert_eq!(pool.epoch_withdrawal_limit(), 10 * VERN_PER_VRNM);
        assert_eq!(
            pool.withdraw(11 * VERN_PER_VRNM),
            Err(TurnstileError::VelocityCapExceeded)
        );
        pool.withdraw(10 * VERN_PER_VRNM).unwrap();
        assert_eq!(pool.locked(), 90 * VERN_PER_VRNM);

        // Roundtrip canonical serialization of active pool.
        let pool_bytes = pool.to_canonical_bytes();
        assert_eq!(
            ShieldedPoolTurnstile::from_verified_bytes(&pool_bytes).unwrap(),
            pool
        );

        // f=1 SPDZ abort rotates spdz_epoch without triggering drain_only.
        assert_eq!(pool.rotate_spdz_epoch().unwrap(), 1);
        assert!(!pool.is_drain_only());

        // Objective anomaly requires full-committee VerifiedMacReceipt + quorum-signed audit QC!
        let params = compute_bft_params(4).unwrap();
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
        let latch = EpochTaintLatch::new(0, 1);
        let delta = PublicField::from_u64(1);

        // 1-element throwaway residual slice MUST be rejected even with a QC!
        let throwaway_err = latch
            .with_exclusive_opening(|tok| {
                let receipt = verify_mac_residuals_with_token(tok, &[SecretField::ZERO])?;
                let transcript = compute_turnstile_audit_transcript_digest(
                    1,
                    0,
                    5,
                    1,
                    ShieldedPoolId(1),
                    receipt.opening_seq(),
                    &comm_root,
                    delta,
                    receipt.residual_count(),
                    &receipt.residuals_digest(),
                );
                let ctx = ReplayContext::new(1, 0, 5, 1, DomainTag::FraudCertTurnstile);
                let votes = [
                    QuorumVoteInput {
                        validator_id: 0,
                        signature: signers[0]
                            .sign_qc_vote(0, &ctx, 0, 5, 0, &transcript, &comm_root)
                            .unwrap(),
                    },
                    QuorumVoteInput {
                        validator_id: 1,
                        signature: signers[1]
                            .sign_qc_vote(0, &ctx, 1, 5, 0, &transcript, &comm_root)
                            .unwrap(),
                    },
                    QuorumVoteInput {
                        validator_id: 2,
                        signature: signers[2]
                            .sign_qc_vote(0, &ctx, 2, 5, 0, &transcript, &comm_root)
                            .unwrap(),
                    },
                ];
                let qc = VerifiedQuorumCert::<PhaseTurnstileAudit>::verify_and_mint(
                    ctx, 5, 0, transcript, comm_root, params, &pubkeys, &votes,
                )
                .unwrap();
                let res = TurnstileSolvencyAnomaly::from_verified_audit(
                    ShieldedPoolId(1),
                    5,
                    delta,
                    &receipt,
                    &qc,
                );
                Ok::<_, SpdzKernelError>((res, receipt))
            })
            .unwrap();
        assert_eq!(throwaway_err, Err(TurnstileError::InvalidAuditQuorum));

        // Full 4-party committee opening + valid quorum QC succeeds!
        let residuals = [
            SecretField::ZERO,
            SecretField::ZERO,
            SecretField::ZERO,
            SecretField::ZERO,
        ];
        let anomaly = latch
            .with_exclusive_opening(|tok| {
                let receipt = verify_mac_residuals_with_token(tok, &residuals)?;
                let transcript = compute_turnstile_audit_transcript_digest(
                    1,
                    0,
                    5,
                    1,
                    ShieldedPoolId(1),
                    receipt.opening_seq(),
                    &comm_root,
                    delta,
                    receipt.residual_count(),
                    &receipt.residuals_digest(),
                );
                let ctx = ReplayContext::new(1, 0, 5, 1, DomainTag::FraudCertTurnstile);
                let votes = [
                    QuorumVoteInput {
                        validator_id: 0,
                        signature: signers[0]
                            .sign_qc_vote(1, &ctx, 0, 5, 0, &transcript, &comm_root)
                            .unwrap(),
                    },
                    QuorumVoteInput {
                        validator_id: 1,
                        signature: signers[1]
                            .sign_qc_vote(1, &ctx, 1, 5, 0, &transcript, &comm_root)
                            .unwrap(),
                    },
                    QuorumVoteInput {
                        validator_id: 2,
                        signature: signers[2]
                            .sign_qc_vote(1, &ctx, 2, 5, 0, &transcript, &comm_root)
                            .unwrap(),
                    },
                ];
                let qc = VerifiedQuorumCert::<PhaseTurnstileAudit>::verify_and_mint(
                    ctx, 5, 0, transcript, comm_root, params, &pubkeys, &votes,
                )
                .unwrap();
                let a = TurnstileSolvencyAnomaly::from_verified_audit(
                    ShieldedPoolId(1),
                    5,
                    delta,
                    &receipt,
                    &qc,
                )
                .unwrap();
                Ok::<_, SpdzKernelError>((a, receipt))
            })
            .unwrap();

        let mut draining = pool.freeze_to_draining_entry(&anomaly).unwrap();
        assert!(pool.is_drain_only());
        assert_eq!(pool.deposit(1), Err(TurnstileError::PoolDrainOnly));
        assert_eq!(draining.locked, 90 * VERN_PER_VRNM);
        let draining_bytes = draining.to_canonical_bytes();
        assert_eq!(
            DrainingPoolEntry::from_verified_bytes(&draining_bytes).unwrap(),
            draining
        );
        // F-09 regression: non-canonical anomaly_delta >= PRIME_P MUST be rejected on decode!
        let mut bad_noncanon = draining_bytes;
        bad_noncanon[32..48].copy_from_slice(&crate::field::PRIME_P.to_le_bytes());
        assert_eq!(
            DrainingPoolEntry::from_verified_bytes(&bad_noncanon),
            Err(TurnstileError::CorruptPoolState)
        );
        bad_noncanon[32..48].copy_from_slice(&u128::MAX.to_le_bytes());
        assert_eq!(
            DrainingPoolEntry::from_verified_bytes(&bad_noncanon),
            Err(TurnstileError::CorruptPoolState)
        );
        draining.withdraw(90 * VERN_PER_VRNM).unwrap();
        assert_eq!(draining.locked, 0);
        assert_eq!(draining.withdraw(1), Err(TurnstileError::PoolOverdraw));
    }
}
