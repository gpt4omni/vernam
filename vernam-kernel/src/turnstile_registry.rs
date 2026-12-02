//! Ring 4 Kernel `TurnstileRegistry` + unbounded `DrainingPoolsMerkleMap` (`HIGH-R2-01`,
//! `HIGH-R2-02`, `LOW-R3-02`, `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`).

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use vernam_primitives::keccak256::{Sha3_256, sha3_256};
use vernam_primitives::turnstile::{
    DrainingPoolEntry, MAX_ACTIVE_POOLS, ShieldedPoolId, ShieldedPoolTurnstile, TurnstileError,
    TurnstileSolvencyAnomaly,
};

/// Unbounded kernel-owned Merkle map of all `drain_only` shielded pools (`HIGH-R2-01`).
///
/// Immediately absorbs any frozen active pool so abandoned 1-vern dust NEVER wedges
/// an inline active pool slot (`MAX_ACTIVE_POOLS = 4`).
#[derive(Debug, Clone, Default)]
pub struct DrainingPoolsMerkleMap {
    entries: BTreeMap<u64, DrainingPoolEntry>,
    total_locked: u64,
}

impl DrainingPoolsMerkleMap {
    pub const fn new() -> Self {
        Self {
            entries: BTreeMap::new(),
            total_locked: 0,
        }
    }

    /// Insert a newly frozen pool entry migrated out of the active inline window.
    pub fn insert_draining(&mut self, entry: DrainingPoolEntry) -> Result<(), TurnstileError> {
        let new_total = self
            .total_locked
            .checked_add(entry.locked)
            .ok_or(TurnstileError::ArithmeticOverflow)?;
        self.entries.insert(entry.id.0, entry);
        self.total_locked = new_total;
        Ok(())
    }

    /// Process a withdrawal from a draining pool without allowing overdraw.
    pub fn withdraw(&mut self, pool_id: ShieldedPoolId, amount: u64) -> Result<(), TurnstileError> {
        let entry = self
            .entries
            .get_mut(&pool_id.0)
            .ok_or(TurnstileError::PoolNotFound)?;
        entry.withdraw(amount)?;
        self.total_locked -= amount;
        Ok(())
    }

    #[inline(always)]
    pub const fn total_locked(&self) -> u64 {
        self.total_locked
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn get(&self, pool_id: ShieldedPoolId) -> Option<&DrainingPoolEntry> {
        self.entries.get(&pool_id.0)
    }

    /// Deterministic SHA3-256 Merkle root over all draining pools in ascending `ShieldedPoolId` order.
    pub fn root(&self) -> [u8; 32] {
        if self.entries.is_empty() {
            return sha3_256(b"VRNM-DRAINING-POOLS-EMPTY-V1");
        }
        let mut level: Vec<[u8; 32]> = Vec::with_capacity(self.entries.len());
        for entry in self.entries.values() {
            let mut h = Sha3_256::new();
            h.update(&[0x00]);
            h.update(&entry.to_canonical_bytes());
            level.push(h.finalize());
        }
        while level.len() > 1 {
            let mut next = Vec::with_capacity(level.len().div_ceil(2));
            let mut i = 0usize;
            while i < level.len() {
                let left = level[i];
                let right = if i + 1 < level.len() {
                    level[i + 1]
                } else {
                    left
                };
                let mut h = Sha3_256::new();
                h.update(&[0x01]);
                h.update(&left);
                h.update(&right);
                next.push(h.finalize());
                i += 2;
            }
            level = next;
        }
        level[0]
    }
}

/// Kernel registry managing `MAX_ACTIVE_POOLS = 4` inline deposit-accepting shielded pools
/// plus an unbounded [`DrainingPoolsMerkleMap`].
#[derive(Debug, Clone)]
pub struct TurnstileRegistry {
    active_pools: [Option<ShieldedPoolTurnstile>; MAX_ACTIVE_POOLS],
    next_pool_id: u64,
    draining_map: DrainingPoolsMerkleMap,
}

impl TurnstileRegistry {
    pub const fn new() -> Self {
        Self {
            active_pools: [None; MAX_ACTIVE_POOLS],
            next_pool_id: 1,
            draining_map: DrainingPoolsMerkleMap::new(),
        }
    }

    /// Open a new active shielded pool if a slot in `MAX_ACTIVE_POOLS = 4` is free.
    pub fn open_pool(&mut self, supply_cap: u64) -> Result<ShieldedPoolId, TurnstileError> {
        for slot in &mut self.active_pools {
            if slot.is_none() {
                let id = ShieldedPoolId(self.next_pool_id);
                self.next_pool_id = self
                    .next_pool_id
                    .checked_add(1)
                    .ok_or(TurnstileError::ArithmeticOverflow)?;
                *slot = Some(ShieldedPoolTurnstile::new(id, supply_cap));
                return Ok(id);
            }
        }
        Err(TurnstileError::ActivePoolSlotsFull)
    }

    fn find_active_mut(&mut self, pool_id: ShieldedPoolId) -> Option<&mut ShieldedPoolTurnstile> {
        for slot in &mut self.active_pools {
            if let Some(pool) = slot.as_mut() {
                if pool.id() == pool_id {
                    return Some(pool);
                }
            }
        }
        None
    }

    pub fn deposit(&mut self, pool_id: ShieldedPoolId, amount: u64) -> Result<(), TurnstileError> {
        if let Some(pool) = self.find_active_mut(pool_id) {
            return pool.deposit(amount);
        }
        if self.draining_map.get(pool_id).is_some() {
            return Err(TurnstileError::PoolDrainOnly);
        }
        Err(TurnstileError::PoolNotFound)
    }

    pub fn withdraw(&mut self, pool_id: ShieldedPoolId, amount: u64) -> Result<(), TurnstileError> {
        if let Some(pool) = self.find_active_mut(pool_id) {
            return pool.withdraw(amount);
        }
        self.draining_map.withdraw(pool_id, amount)
    }

    /// Rotate `spdz_epoch` on an `f = 1` SPDZ MAC abort without freezing or migrating the pool.
    pub fn rotate_spdz_epoch(&mut self, pool_id: ShieldedPoolId) -> Result<u64, TurnstileError> {
        let pool = self
            .find_active_mut(pool_id)
            .ok_or(TurnstileError::PoolNotFound)?;
        pool.rotate_spdz_epoch()
    }

    /// Immediately migrate an active pool into the unbounded `DrainingPoolsMerkleMap` upon
    /// an objective, `VerifiedMacReceipt`-backed [`TurnstileSolvencyAnomaly`] (`HIGH-R2-01`,
    /// `LOW-R3-02`), freeing its active inline slot immediately!
    pub fn freeze_pool_on_anomaly(
        &mut self,
        anomaly: &TurnstileSolvencyAnomaly,
    ) -> Result<(), TurnstileError> {
        for slot in &mut self.active_pools {
            if let Some(pool) = slot.as_mut() {
                if pool.id() == anomaly.pool_id() {
                    let draining_entry = pool.freeze_to_draining_entry(anomaly)?;
                    self.draining_map.insert_draining(draining_entry)?;
                    *slot = None; // Active slot freed immediately: 0 dust wedging!
                    return Ok(());
                }
            }
        }
        Err(TurnstileError::PoolNotFound)
    }

    /// Anchor 10%/epoch withdrawal velocity caps on all active pools at epoch rollover.
    pub fn on_epoch_rollover(&mut self) {
        for slot in &mut self.active_pools {
            if let Some(pool) = slot.as_mut() {
                pool.on_epoch_rollover();
            }
        }
    }

    /// Exact total locked vern across all inline active pools + unbounded draining pools.
    pub fn total_locked(&self) -> Result<u64, TurnstileError> {
        let mut sum = self.draining_map.total_locked();
        for slot in &self.active_pools {
            if let Some(pool) = slot {
                sum = sum
                    .checked_add(pool.locked())
                    .ok_or(TurnstileError::ArithmeticOverflow)?;
            }
        }
        Ok(sum)
    }

    pub fn active_pool_count(&self) -> usize {
        self.active_pools.iter().filter(|s| s.is_some()).count()
    }

    pub fn draining_pools_root(&self) -> [u8; 32] {
        self.draining_map.root()
    }

    pub fn draining_pools_total_locked(&self) -> u64 {
        self.draining_map.total_locked()
    }

    pub fn draining_pool_count(&self) -> usize {
        self.draining_map.len()
    }
}

impl Default for TurnstileRegistry {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vernam_primitives::field::{PublicField, SecretField};
    use vernam_primitives::spdz::{EpochTaintLatch, SpdzKernelError, verify_mac_residuals_with_token};

    #[test]
    fn test_unbounded_draining_migration_prevents_dust_wedging() {
        let mut reg = TurnstileRegistry::new();
        let latch = EpochTaintLatch::new(0, 1);

        // Open, deposit 1-vern dust, and freeze 10 pools sequentially (exceeding MAX_ACTIVE_POOLS=4!)
        for i in 0..10u64 {
            let pid = reg.open_pool(10_000).unwrap();
            reg.deposit(pid, 1).unwrap();
            let anomaly = latch
                .with_exclusive_opening(|tok| {
                    let receipt = verify_mac_residuals_with_token(tok, &[SecretField::ZERO])?;
                    let a = TurnstileSolvencyAnomaly::from_verified_audit(
                        pid,
                        i,
                        PublicField::from_u64(1),
                        &receipt,
                    )
                    .unwrap();
                    Ok::<_, SpdzKernelError>((a, receipt))
                })
                .unwrap();
            reg.freeze_pool_on_anomaly(&anomaly).unwrap();
            assert_eq!(reg.active_pool_count(), 0);
        }
        assert_eq!(reg.draining_pool_count(), 10);
        assert_eq!(reg.draining_pools_total_locked(), 10);
        assert_eq!(reg.total_locked().unwrap(), 10);
        // Active slots remain 100% free!
        assert!(reg.open_pool(10_000).is_ok());
    }
}
