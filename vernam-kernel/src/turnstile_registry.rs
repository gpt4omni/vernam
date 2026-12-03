//! Ring 4 Kernel `TurnstileRegistry` + unbounded `DrainingPoolsMerkleMap` (`HIGH-R2-01`,
//! `HIGH-R2-02`, `LOW-R3-02`, `CRIT-02`, `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`).

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use vernam_primitives::keccak256::{Sha3_256, sha3_256};
use vernam_primitives::turnstile::{
    ACTIVE_POOL_BYTES, DRAINING_POOL_BYTES, DrainingPoolEntry, MAX_ACTIVE_POOLS, ShieldedPoolId,
    ShieldedPoolTurnstile, TurnstileError, TurnstileSolvencyAnomaly,
};

const TURNSTILE_REGISTRY_MAGIC: [u8; 8] = *b"VRNMTRN1";

/// Unbounded kernel-owned Merkle map of all `drain_only` shielded pools (`HIGH-R2-01`).
///
/// Immediately absorbs any frozen active pool so abandoned 1-vern dust NEVER wedges
/// an inline active pool slot (`MAX_ACTIVE_POOLS = 4`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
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
        if self.entries.contains_key(&entry.id.0) {
            return Err(TurnstileError::CorruptPoolState);
        }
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
#[derive(Debug, Clone, PartialEq, Eq)]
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

    /// Canonical little-endian encoding of all active pools, `next_pool_id`, and draining pools
    /// for durable persistence in `vernam-persist` (`CRIT-02`).
    pub fn encode_canonical_bytes(&self) -> Vec<u8> {
        let active_count = self.active_pool_count();
        let cap = 8
            + 8
            + MAX_ACTIVE_POOLS
            + active_count * ACTIVE_POOL_BYTES
            + 4
            + self.draining_map.len() * DRAINING_POOL_BYTES;
        let mut out = Vec::with_capacity(cap);
        out.extend_from_slice(&TURNSTILE_REGISTRY_MAGIC);
        out.extend_from_slice(&self.next_pool_id.to_le_bytes());
        for slot in &self.active_pools {
            match slot {
                None => out.push(0u8),
                Some(pool) => {
                    out.push(1u8);
                    out.extend_from_slice(&pool.to_canonical_bytes());
                }
            }
        }
        let draining_count = self.draining_map.len() as u32;
        out.extend_from_slice(&draining_count.to_le_bytes());
        for entry in self.draining_map.entries.values() {
            out.extend_from_slice(&entry.to_canonical_bytes());
        }
        out
    }

    /// Strictly decode and re-verify a persisted [`TurnstileRegistry`] (`CRIT-02`).
    ///
    /// Rejects trailing bytes, duplicate or non-ascending draining pool IDs, active pools
    /// marked `drain_only`, pool IDs `>= next_pool_id`, and any conservation/cap violation.
    pub fn from_verified_bytes(bytes: &[u8]) -> Result<Self, TurnstileError> {
        if bytes.len() < 16 || bytes[..8] != TURNSTILE_REGISTRY_MAGIC {
            return Err(TurnstileError::CorruptPoolState);
        }
        let mut off = 8usize;
        let next_pool_id = u64::from_le_bytes([
            bytes[off],
            bytes[off + 1],
            bytes[off + 2],
            bytes[off + 3],
            bytes[off + 4],
            bytes[off + 5],
            bytes[off + 6],
            bytes[off + 7],
        ]);
        off += 8;
        if next_pool_id == 0 {
            return Err(TurnstileError::CorruptPoolState);
        }

        let mut active_pools: [Option<ShieldedPoolTurnstile>; MAX_ACTIVE_POOLS] =
            [None; MAX_ACTIVE_POOLS];
        let mut seen_active_ids: [u64; MAX_ACTIVE_POOLS] = [0u64; MAX_ACTIVE_POOLS];
        let mut seen_active_len = 0usize;

        for slot in &mut active_pools {
            if off >= bytes.len() {
                return Err(TurnstileError::CorruptPoolState);
            }
            let tag = bytes[off];
            off += 1;
            match tag {
                0 => {}
                1 => {
                    if bytes.len() - off < ACTIVE_POOL_BYTES {
                        return Err(TurnstileError::CorruptPoolState);
                    }
                    let mut raw = [0u8; ACTIVE_POOL_BYTES];
                    raw.copy_from_slice(&bytes[off..off + ACTIVE_POOL_BYTES]);
                    off += ACTIVE_POOL_BYTES;
                    let pool = ShieldedPoolTurnstile::from_verified_bytes(&raw)?;
                    if pool.is_drain_only() || pool.id().0 >= next_pool_id {
                        return Err(TurnstileError::CorruptPoolState);
                    }
                    let mut i = 0usize;
                    while i < seen_active_len {
                        if seen_active_ids[i] == pool.id().0 {
                            return Err(TurnstileError::CorruptPoolState);
                        }
                        i += 1;
                    }
                    seen_active_ids[seen_active_len] = pool.id().0;
                    seen_active_len += 1;
                    *slot = Some(pool);
                }
                _ => return Err(TurnstileError::CorruptPoolState),
            }
        }

        if bytes.len() - off < 4 {
            return Err(TurnstileError::CorruptPoolState);
        }
        let draining_count = u32::from_le_bytes([
            bytes[off],
            bytes[off + 1],
            bytes[off + 2],
            bytes[off + 3],
        ]) as usize;
        off += 4;

        let expected_draining_bytes = draining_count
            .checked_mul(DRAINING_POOL_BYTES)
            .ok_or(TurnstileError::CorruptPoolState)?;
        if bytes.len() - off != expected_draining_bytes {
            return Err(TurnstileError::CorruptPoolState);
        }

        let mut draining_map = DrainingPoolsMerkleMap::new();
        let mut prev_id = 0u64;
        for idx in 0..draining_count {
            let mut raw = [0u8; DRAINING_POOL_BYTES];
            raw.copy_from_slice(&bytes[off..off + DRAINING_POOL_BYTES]);
            off += DRAINING_POOL_BYTES;
            let entry = DrainingPoolEntry::from_verified_bytes(&raw)?;
            if entry.id.0 >= next_pool_id || (idx > 0 && entry.id.0 <= prev_id) {
                return Err(TurnstileError::CorruptPoolState);
            }
            let mut i = 0usize;
            while i < seen_active_len {
                if seen_active_ids[i] == entry.id.0 {
                    return Err(TurnstileError::CorruptPoolState);
                }
                i += 1;
            }
            prev_id = entry.id.0;
            draining_map.insert_draining(entry)?;
        }

        let reg = Self {
            active_pools,
            next_pool_id,
            draining_map,
        };
        // Ensure total_locked across active + draining does not overflow u64.
        let _ = reg.total_locked()?;
        Ok(reg)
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
    /// an objective, quorum-authenticated [`TurnstileSolvencyAnomaly`] (`HIGH-R2-01`,
    /// `LOW-R3-02`, `CRIT-03`), freeing its active inline slot immediately!
    pub fn freeze_pool_on_anomaly(
        &mut self,
        anomaly: &TurnstileSolvencyAnomaly,
    ) -> Result<(), TurnstileError> {
        for slot in &mut self.active_pools {
            if let Some(pool) = slot.as_ref() {
                if pool.id() == anomaly.pool_id() {
                    // AUD-LOW-03: Mutate a local copy first so a fallible `insert_draining`
                    // never leaves an active pool marked `drain_only == true`.
                    let mut pool_copy = *pool;
                    let draining_entry = pool_copy.freeze_to_draining_entry(anomaly)?;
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

    pub const fn next_pool_id(&self) -> u64 {
        self.next_pool_id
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
    use vernam_primitives::bft_sm::compute_bft_params;
    use vernam_primitives::domains::{DomainTag, ReplayContext};
    use vernam_primitives::field::{PublicField, SecretField};
    use vernam_primitives::proof_tokens::{
        PhaseTurnstileAudit, PqSignerKey, QuorumVoteInput, VerifiedQuorumCert,
        compute_committee_root,
    };
    use vernam_primitives::spdz::{EpochTaintLatch, SpdzKernelError, verify_mac_residuals_with_token};
    use vernam_primitives::turnstile::compute_turnstile_audit_transcript_digest;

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

    #[test]
    fn test_unbounded_draining_migration_prevents_dust_wedging_and_roundtrips() {
        let mut reg = TurnstileRegistry::new();
        let latch = EpochTaintLatch::new(0, 0);
        let params = compute_bft_params(4).unwrap();
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
        let residuals = [
            SecretField::ZERO,
            SecretField::ZERO,
            SecretField::ZERO,
            SecretField::ZERO,
        ];

        // Open, deposit 1-vern dust, and freeze 10 pools sequentially (exceeding MAX_ACTIVE_POOLS=4!)
        for i in 0..10u64 {
            let pid = reg.open_pool(10_000).unwrap();
            reg.deposit(pid, 1).unwrap();
            let delta = PublicField::from_u64(1);
            let anomaly = latch
                .with_exclusive_opening(|tok| {
                    let receipt = verify_mac_residuals_with_token(tok, &residuals)?;
                    let transcript = compute_turnstile_audit_transcript_digest(
                        1,
                        0,
                        i,
                        0,
                        pid,
                        receipt.opening_seq(),
                        &comm_root,
                        delta,
                        receipt.residual_count(),
                        &receipt.residuals_digest(),
                    );
                    let ctx = ReplayContext::new(1, 0, i, pid.0, DomainTag::FraudCertTurnstile);
                    let votes = [
                        QuorumVoteInput {
                            validator_id: 0,
                            signature: signers[0]
                                .sign_qc_vote(i, &ctx, 0, i, 0, &transcript, &comm_root)
                                .unwrap(),
                        },
                        QuorumVoteInput {
                            validator_id: 1,
                            signature: signers[1]
                                .sign_qc_vote(i, &ctx, 1, i, 0, &transcript, &comm_root)
                                .unwrap(),
                        },
                        QuorumVoteInput {
                            validator_id: 2,
                            signature: signers[2]
                                .sign_qc_vote(i, &ctx, 2, i, 0, &transcript, &comm_root)
                                .unwrap(),
                        },
                    ];
                    let qc = VerifiedQuorumCert::<PhaseTurnstileAudit>::verify_and_mint(
                        ctx, i, 0, transcript, comm_root, params, &pubkeys, &votes,
                    )
                    .unwrap();
                    let a = TurnstileSolvencyAnomaly::from_verified_audit(
                        pid, i, delta, &receipt, &qc,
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

        // Open an active pool with deposit and verify full TurnstileRegistry encode/decode roundtrip!
        let active_pid = reg.open_pool(10_000).unwrap();
        reg.deposit(active_pid, 500).unwrap();
        let encoded = reg.encode_canonical_bytes();
        let decoded = TurnstileRegistry::from_verified_bytes(&encoded).unwrap();
        assert_eq!(decoded, reg);
        assert_eq!(decoded.total_locked().unwrap(), 510);
        assert_eq!(decoded.draining_pools_root(), reg.draining_pools_root());

        // Trailing bytes rejected!
        let mut with_trailing = encoded.clone();
        with_trailing.push(0x00);
        assert_eq!(
            TurnstileRegistry::from_verified_bytes(&with_trailing),
            Err(TurnstileError::CorruptPoolState)
        );
    }

    #[test]
    fn test_aud_low03_freeze_pool_on_anomaly_is_transactional_on_error() {
        let mut reg = TurnstileRegistry::new();
        let latch = EpochTaintLatch::new(0, 0);
        let params = compute_bft_params(4).unwrap();
        let (signers, pubkeys, comm_root) =
            make_sorted_committee([[5u8; 32], [6u8; 32], [7u8; 32], [8u8; 32]]);
        let residuals = [
            SecretField::ZERO,
            SecretField::ZERO,
            SecretField::ZERO,
            SecretField::ZERO,
        ];

        let mint_anomaly = |pid: ShieldedPoolId, audit_epoch: u64, leaf: u64| {
            let delta = PublicField::from_u64(1);
            latch
                .with_exclusive_opening(|tok| {
                    let receipt = verify_mac_residuals_with_token(tok, &residuals)?;
                    let transcript = compute_turnstile_audit_transcript_digest(
                        1,
                        0,
                        audit_epoch,
                        0,
                        pid,
                        receipt.opening_seq(),
                        &comm_root,
                        delta,
                        receipt.residual_count(),
                        &receipt.residuals_digest(),
                    );
                    let ctx = ReplayContext::new(
                        1,
                        0,
                        audit_epoch,
                        pid.0,
                        DomainTag::FraudCertTurnstile,
                    );
                    let votes = [
                        QuorumVoteInput {
                            validator_id: 0,
                            signature: signers[0]
                                .sign_qc_vote(leaf, &ctx, 0, audit_epoch, 0, &transcript, &comm_root)
                                .unwrap(),
                        },
                        QuorumVoteInput {
                            validator_id: 1,
                            signature: signers[1]
                                .sign_qc_vote(leaf, &ctx, 1, audit_epoch, 0, &transcript, &comm_root)
                                .unwrap(),
                        },
                        QuorumVoteInput {
                            validator_id: 2,
                            signature: signers[2]
                                .sign_qc_vote(leaf, &ctx, 2, audit_epoch, 0, &transcript, &comm_root)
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
                        &pubkeys,
                        &votes,
                    )
                    .unwrap();
                    let a = TurnstileSolvencyAnomaly::from_verified_audit(
                        pid,
                        audit_epoch,
                        delta,
                        &receipt,
                        &qc,
                    )
                    .unwrap();
                    Ok::<_, SpdzKernelError>((a, receipt))
                })
                .unwrap()
        };

        // 1. Trigger ArithmeticOverflow inside draining_map.insert_draining:
        let p_big = reg.open_pool(u64::MAX).unwrap();
        reg.deposit(p_big, u64::MAX - 50).unwrap();
        let anom_big = mint_anomaly(p_big, 1, 0);
        reg.freeze_pool_on_anomaly(&anom_big).unwrap();
        assert_eq!(reg.draining_pools_total_locked(), u64::MAX - 50);

        let p_active = reg.open_pool(1_000).unwrap();
        reg.deposit(p_active, 100).unwrap();
        let anom_active = mint_anomaly(p_active, 2, 1);

        assert_eq!(
            reg.freeze_pool_on_anomaly(&anom_active),
            Err(TurnstileError::ArithmeticOverflow)
        );
        // Active pool MUST remain intact and NOT marked drain_only!
        assert_eq!(reg.active_pool_count(), 1);
        assert_eq!(reg.draining_pool_count(), 1);
        let active_pool = reg
            .active_pools
            .iter()
            .flatten()
            .find(|p| p.id() == p_active)
            .expect("active pool preserved");
        assert!(!active_pool.is_drain_only());
        reg.deposit(p_active, 25).unwrap();

        // Drain enough from p_big so total_locked fits in u64 and verify strict canonical decode!
        reg.withdraw(p_big, 500).unwrap();
        let encoded = reg.encode_canonical_bytes();
        let decoded = TurnstileRegistry::from_verified_bytes(&encoded).unwrap();
        assert_eq!(decoded, reg);

        // 2. Trigger CorruptPoolState (duplicate pool ID in draining_map):
        let mut dup_copy = *reg
            .active_pools
            .iter()
            .flatten()
            .find(|p| p.id() == p_active)
            .expect("active pool present");
        let dup_entry = dup_copy.freeze_to_draining_entry(&anom_active).unwrap();
        reg.draining_map.insert_draining(dup_entry).unwrap();
        assert_eq!(
            reg.freeze_pool_on_anomaly(&anom_active),
            Err(TurnstileError::CorruptPoolState)
        );
        let active_pool_after = reg
            .active_pools
            .iter()
            .flatten()
            .find(|p| p.id() == p_active)
            .expect("active pool preserved on duplicate key error");
        assert!(!active_pool_after.is_drain_only());
        reg.deposit(p_active, 10).unwrap();
    }
}
