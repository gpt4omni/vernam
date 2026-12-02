//! Ring 4 permissionless Shielded Pool Turnstile primitives: unbounded `ShieldedPoolId`,
//! `MAX_ACTIVE_POOLS = 4`, deterministic 10%/epoch velocity cap with `MIN_EPOCH_WITHDRAW_FLOOR`,
//! `DrainingPoolEntry`, and `VerifiedMacReceipt`-backed `TurnstileSolvencyAnomaly` (`LOW-R3-02`).

use crate::field::PublicField;
use crate::spdz::VerifiedMacReceipt;
use crate::supply::VERN_PER_VRNM;

/// Maximum number of inline active deposit-accepting shielded pools (`HIGH-R2-01`).
/// Any pool entering `drain_only` is immediately migrated into the unbounded
/// `DrainingPoolsMerkleMap` so abandoned dust never wedges an active slot.
pub const MAX_ACTIVE_POOLS: usize = 4;

/// Minimum single-epoch withdrawal floor (`1 VRNM` = `100_000_000 vern`) preventing
/// rounding-to-zero dust lockout when `locked_at_epoch_start < 10` (`HIGH-R2-02`).
pub const MIN_EPOCH_WITHDRAW_FLOOR: u64 = VERN_PER_VRNM;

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
    /// Anomaly proof was targeted at a different `ShieldedPoolId`.
    PoolIdMismatch,
    /// Active pool slots are full (`MAX_ACTIVE_POOLS = 4`).
    ActivePoolSlotsFull,
    /// Requested pool ID was not found in active or draining registries.
    PoolNotFound,
}

/// Objective, permissionless proof that an epoch-boundary SPDZ conservation sum audit
/// (`open([sum bal_i] - pool[k].locked)`) yielded a non-zero residual (`LOW-R3-02`).
///
/// Can ONLY be minted from an authenticated [`VerifiedMacReceipt<'a>`] produced inside
/// `EpochTaintLatch::with_exclusive_opening` AND strictly non-zero `delta_solvency`.
/// Therefore, an `f = 1` Byzantine `MacCheckFailed` can NEVER produce a
/// `TurnstileSolvencyAnomaly` (it routes strictly to `BlameCertificate` + `spdz_epoch + 1`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TurnstileSolvencyAnomaly {
    pool_id: ShieldedPoolId,
    shard_id: u16,
    spdz_epoch: u64,
    opening_seq: u64,
    audit_epoch: u64,
    delta_solvency: PublicField,
}

impl TurnstileSolvencyAnomaly {
    /// Mint an objective [`TurnstileSolvencyAnomaly`] backed by an authenticated
    /// [`VerifiedMacReceipt<'a>`] from the epoch-boundary SPDZ sum audit (`LOW-R3-02`).
    pub fn from_verified_audit<'a>(
        pool_id: ShieldedPoolId,
        audit_epoch: u64,
        delta_solvency: PublicField,
        receipt: &VerifiedMacReceipt<'a>,
    ) -> Result<Self, TurnstileError> {
        if delta_solvency.is_zero() {
            return Err(TurnstileError::ZeroAnomalyDelta);
        }
        Ok(Self {
            pool_id,
            shard_id: receipt.shard_id(),
            spdz_epoch: receipt.epoch_id(),
            opening_seq: receipt.opening_seq(),
            audit_epoch,
            delta_solvency,
        })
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
    pub const fn delta_solvency(&self) -> PublicField {
        self.delta_solvency
    }
}

/// Sealed per-pool shielded turnstile enforcing:
/// - Exact locked balance accounting (`locked + total_withdrawn == total_deposited`)
/// - Supply cap on deposits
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
        if anomaly.pool_id != self.id {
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
    /// Fixed 56-byte canonical little-endian serialization for Merkle leaf hashing.
    pub const fn to_canonical_bytes(&self) -> [u8; 56] {
        let mut out = [0u8; 56];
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
    use crate::field::SecretField;
    use crate::spdz::{EpochTaintLatch, SpdzKernelError, verify_mac_residuals_with_token};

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

        // f=1 SPDZ abort rotates spdz_epoch without triggering drain_only.
        assert_eq!(pool.rotate_spdz_epoch().unwrap(), 1);
        assert!(!pool.is_drain_only());

        // Objective anomaly requires VerifiedMacReceipt + delta != 0.
        let latch = EpochTaintLatch::new(0, 1);
        let anomaly = latch
            .with_exclusive_opening(|tok| {
                let receipt = verify_mac_residuals_with_token(tok, &[SecretField::ZERO])?;
                let a = TurnstileSolvencyAnomaly::from_verified_audit(
                    ShieldedPoolId(1),
                    5,
                    PublicField::from_u64(1),
                    &receipt,
                )
                .unwrap();
                Ok::<_, SpdzKernelError>((a, receipt))
            })
            .unwrap();

        let mut draining = pool.freeze_to_draining_entry(&anomaly).unwrap();
        assert!(pool.is_drain_only());
        assert_eq!(pool.deposit(1), Err(TurnstileError::PoolDrainOnly));
        assert_eq!(draining.locked, 90 * VERN_PER_VRNM);
        draining.withdraw(90 * VERN_PER_VRNM).unwrap();
        assert_eq!(draining.locked, 0);
        assert_eq!(draining.withdraw(1), Err(TurnstileError::PoolOverdraw));
    }
}
