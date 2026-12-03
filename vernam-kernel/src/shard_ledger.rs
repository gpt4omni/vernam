//! Ring 2 Zero-Aliasing `SealedShardLedger`, 16-byte L1d-hot `AccountSlot`,
//! 0-safe underflow-free OTS sliding window (`LOW-R3-02`), cold-path
//! `CreateAndFundAccount` (`LOW-R3-01`), dual dirty bitsets (`wave_dirty` + `ckpt_dirty`),
//! and `O(k log N)` SHA3-256 `IncrementalMerkleSumTree` (`#![no_std]` + `alloc`,
//! `#![forbid(unsafe_code)]`).

use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::mem::size_of;

use vernam_primitives::keccak256::{Sha3_256, sha3_256};
use vernam_primitives::proof_tokens::CanonicalAuthPayload;
use vernam_primitives::supply::{MIN_ACCOUNT_RESERVE_VERN, MIN_BASE_FEE_VERN, split_fee_burn};

/// Maximum forward OTS leaf jump allowed per transaction (`HIGH-R2-06`).
pub const MAX_OTS_JUMP: u64 = 64;

/// Cryptographically signed canonical account index (`AccountId(u32)`).
#[repr(transparent)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AccountId(pub u32);

/// 16-byte L1d-hot canonical account slot (4 slots per 64B cache line).
///
/// PRIVATE fields, `!Clone`, `!Copy` to prevent outer mutation or aliasing.
#[repr(C)]
#[derive(Debug)]
pub struct AccountSlot {
    balance: u64,
    ots_hwm: u64,
}

const _: () = {
    assert!(size_of::<AccountSlot>() == 16);
    assert!(size_of::<AccountId>() == 4);
};

/// Errors produced by `SealedShardLedger` execution and pre-flight reservation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LedgerError {
    /// Pre-flight capacity allocation failed or hot-path undo buffer lacked capacity.
    CapacityExhausted,
    /// `AccountId` was out of range (`>= active_accounts`) or self-transfer (`sender == recipient`).
    InvalidAccountId,
    /// Recipient address was already registered when attempting `CreateAndFundAccount`.
    AddressAlreadyRegistered,
    /// Transfer amount was 0 or below `MIN_ACCOUNT_RESERVE_VERN` for new account creation.
    InvalidAmount,
    /// Transaction fee was below `MIN_BASE_FEE_VERN`.
    FeeBelowMinimum,
    /// Sender lacked sufficient balance for `amount + fee`.
    InsufficientBalance,
    /// Balance or global sum arithmetic overflow.
    BalanceOverflow,
    /// OTS leaf exceeded `ots_hwm + MAX_OTS_JUMP` (or `MAX_OTS_JUMP` on a fresh account).
    OtsJumpTooLarge,
    /// OTS leaf was older than the 64-leaf sliding window (`ots_hwm - leaf >= 64`).
    ExpiredOrReplayedLeaf,
    /// OTS leaf bit was already marked spent inside `ots_window_64`.
    DuplicateNullifier,
    /// Incremental Merkle Sum Tree `root_sum()` diverged from `express_balances_sum`.
    MstSumMismatch,
}

/// Hot-path Express transfer between two registered `AccountId`s.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExpressTx {
    pub sender_id: AccountId,
    pub recipient_id: AccountId,
    pub amount: u64,
    pub fee: u64,
    pub ots_leaf: u64,
}

impl CanonicalAuthPayload for ExpressTx {
    fn canonical_payload_digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-EXPRESS-TX-V1");
        h.update(&self.sender_id.0.to_le_bytes());
        h.update(&self.recipient_id.0.to_le_bytes());
        h.update(&self.amount.to_le_bytes());
        h.update(&self.fee.to_le_bytes());
        h.update(&self.ots_leaf.to_le_bytes());
        h.finalize()
    }
}

/// Cold-path atomic first-time recipient onboarding (`LOW-R3-01`).
///
/// Debits `sender_id` by `amount + fee` (requiring `amount >= MIN_ACCOUNT_RESERVE_VERN` and
/// `fee >= MIN_BASE_FEE_VERN`), creates a brand-new `AccountId` bound to `recipient_addr`,
/// and funds it atomically in one transaction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CreateAndFundAccount {
    pub sender_id: AccountId,
    pub recipient_addr: [u8; 32],
    pub amount: u64,
    pub fee: u64,
    pub ots_leaf: u64,
}

impl CanonicalAuthPayload for CreateAndFundAccount {
    fn canonical_payload_digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-CREATE-FUND-TX-V1");
        h.update(&self.sender_id.0.to_le_bytes());
        h.update(&self.recipient_addr);
        h.update(&self.amount.to_le_bytes());
        h.update(&self.fee.to_le_bytes());
        h.update(&self.ots_leaf.to_le_bytes());
        h.finalize()
    }
}

/// Summary emitted by [`SealedShardLedger::execute_wave_hot`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WaveExecSummary {
    pub tx_count: usize,
    pub total_fees_collected: u64,
    pub total_fees_burned: u64,
    pub total_validator_fees: u64,
    pub dirty_slot_count: usize,
    pub tx_root: [u8; 32],
}

/// Exact 0-safe, underflow-free bit-0=`ots_hwm` sliding-window OTS nullifier verifier
/// (`HIGH-R2-06` + `LOW-R3-02`).
///
/// Invariant:
/// - `window == 0` is the fresh-account empty sentinel (accepts `leaf == 0..=MAX_OTS_JUMP`).
/// - Once `window != 0`, bit `k` (`0 <= k < 64`) of `window` is `1` iff `ots_hwm - k` was spent.
/// - Sequential fast path uses overflow-free `leaf > *ots_hwm && leaf - *ots_hwm == 1` (`LOW-R3-02`).
#[inline]
pub fn check_and_mark_ots_leaf(
    ots_hwm: &mut u64,
    window: &mut u64,
    leaf: u64,
) -> Result<(), LedgerError> {
    vernam_primitives::ots_window::check_and_mark_ots_leaf(ots_hwm, window, leaf).map_err(|e| match e {
        vernam_primitives::ots_window::OtsWindowError::JumpTooLarge => LedgerError::OtsJumpTooLarge,
        vernam_primitives::ots_window::OtsWindowError::ExpiredOrReplayed => {
            LedgerError::ExpiredOrReplayedLeaf
        }
        vernam_primitives::ots_window::OtsWindowError::DuplicateNullifier => {
            LedgerError::DuplicateNullifier
        }
    })
}

/// Compute the canonical 32-byte SHA3-256 leaf digest for an account slot.
pub fn compute_account_leaf_hash(
    account_id: u32,
    addr: &[u8; 32],
    balance: u64,
    ots_hwm: u64,
    ots_window: u64,
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(&[0x00]);
    h.update(&account_id.to_le_bytes());
    h.update(addr);
    h.update(&balance.to_le_bytes());
    h.update(&ots_hwm.to_le_bytes());
    h.update(&ots_window.to_le_bytes());
    h.finalize()
}

/// Compute the canonical empty-leaf digest for unused power-of-two MST slots.
pub fn empty_mst_leaf_hash() -> [u8; 32] {
    sha3_256(b"VRNM-MST-EMPTY-LEAF-V1")
}

/// Compute the canonical internal MST node digest from left/right children.
pub fn compute_mst_internal_hash(
    left_hash: &[u8; 32],
    left_sum: u64,
    right_hash: &[u8; 32],
    right_sum: u64,
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(&[0x01]);
    h.update(left_hash);
    h.update(&left_sum.to_le_bytes());
    h.update(right_hash);
    h.update(&right_sum.to_le_bytes());
    h.finalize()
}

/// Canonical fixed depth of the sparse [`IncrementalMerkleSumTree`] covering all
/// `2^32` `AccountId(u32)` slots (`CRIT-03`).
///
/// Guarantees `IncrementalMerkleSumTree::root()` is 100% invariant to physical buffer
/// `capacity` growth (`try_reserve`, rolled-back `CreateAndFundAccount`, or reboot).
pub const MST_FIXED_DEPTH: usize = 32;

/// Precompute the canonical empty-subtree hashes for levels `0..=MST_FIXED_DEPTH` (`sum = 0`).
pub fn compute_mst_empty_hashes() -> [[u8; 32]; MST_FIXED_DEPTH + 1] {
    let mut table = [[0u8; 32]; MST_FIXED_DEPTH + 1];
    table[0] = empty_mst_leaf_hash();
    let mut d = 1usize;
    while d <= MST_FIXED_DEPTH {
        table[d] = compute_mst_internal_hash(&table[d - 1], 0, &table[d - 1], 0);
        d += 1;
    }
    table
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MstNode {
    hash: [u8; 32],
    sum: u64,
}

/// `O(k log N)` SHA3-256 Incremental Merkle Sum Tree (`mst.root_sum() == express_balances_sum`)
/// with canonical capacity-independent fixed depth `MST_FIXED_DEPTH = 32` (`CRIT-03`).
#[derive(Debug, Clone)]
pub struct IncrementalMerkleSumTree {
    capacity: usize, // Always a power of two >= 1 and <= 2^MST_FIXED_DEPTH
    nodes: Vec<MstNode>,
    empty_hashes: [[u8; 32]; MST_FIXED_DEPTH + 1],
}

impl IncrementalMerkleSumTree {
    /// Create a fresh empty MST with power-of-two physical capacity `>= min_capacity`.
    pub fn with_capacity(min_capacity: usize) -> Result<Self, LedgerError> {
        let cap = min_capacity.max(1).next_power_of_two();
        if (cap.trailing_zeros() as usize) > MST_FIXED_DEPTH {
            return Err(LedgerError::CapacityExhausted);
        }
        let total = cap.checked_mul(2).ok_or(LedgerError::CapacityExhausted)?;
        let empty_hashes = compute_mst_empty_hashes();
        let empty_leaf = MstNode {
            hash: empty_hashes[0],
            sum: 0,
        };
        let mut nodes = Vec::new();
        nodes
            .try_reserve_exact(total)
            .map_err(|_| LedgerError::CapacityExhausted)?;
        nodes.resize(total, empty_leaf);
        let mut tree = Self {
            capacity: cap,
            nodes,
            empty_hashes,
        };
        tree.rebuild_internal_nodes()?;
        Ok(tree)
    }

    /// Grow the tree to hold at least `min_capacity` leaves without losing existing leaves
    /// or changing `self.root()` (`CRIT-03`).
    pub fn ensure_capacity(&mut self, min_capacity: usize) -> Result<(), LedgerError> {
        if min_capacity <= self.capacity {
            return Ok(());
        }
        let new_cap = min_capacity.next_power_of_two();
        if (new_cap.trailing_zeros() as usize) > MST_FIXED_DEPTH {
            return Err(LedgerError::CapacityExhausted);
        }
        let new_total = new_cap.checked_mul(2).ok_or(LedgerError::CapacityExhausted)?;
        let empty_leaf = MstNode {
            hash: self.empty_hashes[0],
            sum: 0,
        };
        let mut new_nodes = Vec::new();
        new_nodes
            .try_reserve_exact(new_total)
            .map_err(|_| LedgerError::CapacityExhausted)?;
        new_nodes.resize(new_total, empty_leaf);
        let old_cap = self.capacity;
        new_nodes[new_cap..new_cap + old_cap].copy_from_slice(&self.nodes[old_cap..old_cap * 2]);
        self.capacity = new_cap;
        self.nodes = new_nodes;
        self.rebuild_internal_nodes()
    }

    fn rebuild_internal_nodes(&mut self) -> Result<(), LedgerError> {
        let mut idx = self.capacity;
        while idx > 1 {
            idx -= 1;
            let left = self.nodes[idx * 2];
            let right = self.nodes[idx * 2 + 1];
            let sum = left
                .sum
                .checked_add(right.sum)
                .ok_or(LedgerError::BalanceOverflow)?;
            let hash = compute_mst_internal_hash(&left.hash, left.sum, &right.hash, right.sum);
            self.nodes[idx] = MstNode { hash, sum };
        }
        Ok(())
    }

    /// Incrementally update leaf `leaf_idx` and its `O(log capacity)` ancestors up to the root.
    pub fn update_leaf(
        &mut self,
        leaf_idx: usize,
        leaf_hash: [u8; 32],
        balance: u64,
    ) -> Result<(), LedgerError> {
        if leaf_idx >= self.capacity {
            return Err(LedgerError::InvalidAccountId);
        }
        let mut pos = self.capacity + leaf_idx;
        self.nodes[pos] = MstNode {
            hash: leaf_hash,
            sum: balance,
        };
        pos >>= 1;
        while pos >= 1 {
            let left = self.nodes[pos * 2];
            let right = self.nodes[pos * 2 + 1];
            let sum = left
                .sum
                .checked_add(right.sum)
                .ok_or(LedgerError::BalanceOverflow)?;
            let hash = compute_mst_internal_hash(&left.hash, left.sum, &right.hash, right.sum);
            self.nodes[pos] = MstNode { hash, sum };
            pos >>= 1;
        }
        Ok(())
    }

    #[inline(always)]
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// Canonical capacity-independent fixed-depth (`MST_FIXED_DEPTH = 32`) sparse Merkle Sum
    /// Tree root (`CRIT-03`). Folds the populated lower subtree of height `log2(capacity)`
    /// against precomputed empty-subtree hashes up to level 32 with ZERO heap allocations.
    #[inline]
    pub fn root(&self) -> [u8; 32] {
        let mut level = self.capacity.trailing_zeros() as usize;
        let mut acc = self.nodes[1].hash;
        let sum = self.nodes[1].sum;
        while level < MST_FIXED_DEPTH {
            acc = compute_mst_internal_hash(&acc, sum, &self.empty_hashes[level], 0);
            level += 1;
        }
        acc
    }

    #[inline(always)]
    pub fn root_sum(&self) -> u64 {
        self.nodes[1].sum
    }
}

#[derive(Debug, Clone, Copy)]
enum UndoEntry {
    SlotMut {
        slot_idx: usize,
        prev_balance: u64,
        prev_ots_hwm: u64,
        prev_ots_window: u64,
    },
    AccountCreated {
        slot_idx: usize,
        addr: [u8; 32],
    },
    ExpressSum {
        prev_sum: u64,
    },
}

/// Kernel-owned canonical Express shard ledger.
pub struct SealedShardLedger {
    slots: Vec<AccountSlot>,
    ots_window_64: Vec<u64>,
    slot_to_addr: Vec<[u8; 32]>,
    addr_to_slot: BTreeMap<[u8; 32], AccountId>,
    active_accounts: usize,

    // Dual dirty bitsets + 2-level hierarchical summary (O(k) up to 10M+ accounts).
    wave_dirty_l0: Vec<u64>,
    wave_dirty_l1: Vec<u64>,
    ckpt_dirty_l0: Vec<u64>,
    ckpt_dirty_l1: Vec<u64>,

    mst: IncrementalMerkleSumTree,
    express_balances_sum: u64,
    undo_journal: Vec<UndoEntry>,
}

impl SealedShardLedger {
    /// Construct an empty shard ledger with initial pre-reserved capacity.
    pub fn new(initial_account_capacity: usize) -> Result<Self, LedgerError> {
        let cap = initial_account_capacity.max(16);
        let l0_words = cap.div_ceil(64);
        let l1_words = l0_words.div_ceil(64);

        let mut slots = Vec::new();
        slots
            .try_reserve_exact(cap)
            .map_err(|_| LedgerError::CapacityExhausted)?;
        let mut ots_window_64 = Vec::new();
        ots_window_64
            .try_reserve_exact(cap)
            .map_err(|_| LedgerError::CapacityExhausted)?;
        let mut slot_to_addr = Vec::new();
        slot_to_addr
            .try_reserve_exact(cap)
            .map_err(|_| LedgerError::CapacityExhausted)?;

        let mut wave_dirty_l0 = Vec::new();
        wave_dirty_l0
            .try_reserve_exact(l0_words)
            .map_err(|_| LedgerError::CapacityExhausted)?;
        wave_dirty_l0.resize(l0_words, 0);

        let mut wave_dirty_l1 = Vec::new();
        wave_dirty_l1
            .try_reserve_exact(l1_words)
            .map_err(|_| LedgerError::CapacityExhausted)?;
        wave_dirty_l1.resize(l1_words, 0);

        let mut ckpt_dirty_l0 = Vec::new();
        ckpt_dirty_l0
            .try_reserve_exact(l0_words)
            .map_err(|_| LedgerError::CapacityExhausted)?;
        ckpt_dirty_l0.resize(l0_words, 0);

        let mut ckpt_dirty_l1 = Vec::new();
        ckpt_dirty_l1
            .try_reserve_exact(l1_words)
            .map_err(|_| LedgerError::CapacityExhausted)?;
        ckpt_dirty_l1.resize(l1_words, 0);

        let mut undo_journal = Vec::new();
        undo_journal
            .try_reserve_exact(256)
            .map_err(|_| LedgerError::CapacityExhausted)?;

        let mst = IncrementalMerkleSumTree::with_capacity(cap)?;

        Ok(Self {
            slots,
            ots_window_64,
            slot_to_addr,
            addr_to_slot: BTreeMap::new(),
            active_accounts: 0,
            wave_dirty_l0,
            wave_dirty_l1,
            ckpt_dirty_l0,
            ckpt_dirty_l1,
            mst,
            express_balances_sum: 0,
            undo_journal,
        })
    }

    /// Pre-flight capacity reservation (`MED-R2-01`) returning `Err(CapacityExhausted)`
    /// cleanly instead of aborting on OOM, and ensuring ZERO heap allocations inside
    /// [`SealedShardLedger::execute_wave_hot`].
    pub fn try_reserve(
        &mut self,
        extra_accounts: usize,
        max_wave_txs: usize,
    ) -> Result<(), LedgerError> {
        let target_accts = self
            .active_accounts
            .checked_add(extra_accounts)
            .ok_or(LedgerError::CapacityExhausted)?;
        let need_l0 = target_accts.div_ceil(64);
        let need_l1 = need_l0.div_ceil(64);

        self.slots
            .try_reserve(extra_accounts)
            .map_err(|_| LedgerError::CapacityExhausted)?;
        self.ots_window_64
            .try_reserve(extra_accounts)
            .map_err(|_| LedgerError::CapacityExhausted)?;
        self.slot_to_addr
            .try_reserve(extra_accounts)
            .map_err(|_| LedgerError::CapacityExhausted)?;

        if need_l0 > self.wave_dirty_l0.len() {
            let add_l0 = need_l0 - self.wave_dirty_l0.len();
            self.wave_dirty_l0
                .try_reserve(add_l0)
                .map_err(|_| LedgerError::CapacityExhausted)?;
            self.ckpt_dirty_l0
                .try_reserve(add_l0)
                .map_err(|_| LedgerError::CapacityExhausted)?;
            self.wave_dirty_l0.resize(need_l0, 0);
            self.ckpt_dirty_l0.resize(need_l0, 0);
        }
        if need_l1 > self.wave_dirty_l1.len() {
            let add_l1 = need_l1 - self.wave_dirty_l1.len();
            self.wave_dirty_l1
                .try_reserve(add_l1)
                .map_err(|_| LedgerError::CapacityExhausted)?;
            self.ckpt_dirty_l1
                .try_reserve(add_l1)
                .map_err(|_| LedgerError::CapacityExhausted)?;
            self.wave_dirty_l1.resize(need_l1, 0);
            self.ckpt_dirty_l1.resize(need_l1, 0);
        }

        // Worst-case 2 slot mutations per tx + 1 fee recipient + 1 sum entry + margin.
        // HIGH-04: Account for existing `undo_journal.len()` when checking remaining capacity!
        let need_undo = max_wave_txs
            .checked_mul(3)
            .and_then(|v| v.checked_add(16))
            .ok_or(LedgerError::CapacityExhausted)?;
        let required_total = self
            .undo_journal
            .len()
            .checked_add(need_undo)
            .ok_or(LedgerError::CapacityExhausted)?;
        if required_total > self.undo_journal.capacity() {
            self.undo_journal
                .try_reserve(need_undo)
                .map_err(|_| LedgerError::CapacityExhausted)?;
        }
        self.mst.ensure_capacity(target_accts)?;
        Ok(())
    }

    #[inline(always)]
    fn mark_wave_dirty(&mut self, slot_idx: usize) {
        let w = slot_idx >> 6;
        let bit = 1u64 << (slot_idx & 63);
        self.wave_dirty_l0[w] |= bit;
        let g = w >> 6;
        let gbit = 1u64 << (w & 63);
        self.wave_dirty_l1[g] |= gbit;
    }

    #[inline(always)]
    fn mark_ckpt_dirty(&mut self, slot_idx: usize) {
        let w = slot_idx >> 6;
        let bit = 1u64 << (slot_idx & 63);
        self.ckpt_dirty_l0[w] |= bit;
        let g = w >> 6;
        let gbit = 1u64 << (w & 63);
        self.ckpt_dirty_l1[g] |= gbit;
    }

    /// Clear ONLY `wave_dirty_l0/l1` (never `ckpt_dirty_l0/l1`, which is cleared strictly
    /// inside `commit_checkpoint_mst()`!).
    fn merge_wave_into_ckpt_and_clear_wave(&mut self) -> usize {
        let mut dirty_count = 0usize;
        let mut g = 0usize;
        while g < self.wave_dirty_l1.len() {
            let mut l1_word = self.wave_dirty_l1[g];
            if l1_word != 0 {
                self.ckpt_dirty_l1[g] |= l1_word;
                self.wave_dirty_l1[g] = 0;
                while l1_word != 0 {
                    let tz = l1_word.trailing_zeros() as usize;
                    let w = (g << 6) + tz;
                    if w < self.wave_dirty_l0.len() {
                        let l0_word = self.wave_dirty_l0[w];
                        dirty_count += l0_word.count_ones() as usize;
                        self.ckpt_dirty_l0[w] |= l0_word;
                        self.wave_dirty_l0[w] = 0;
                    }
                    l1_word &= l1_word - 1;
                }
            }
            g += 1;
        }
        dirty_count
    }

    /// Register an initial or genesis account and fold it into the MST immediately.
    pub fn register_account(
        &mut self,
        addr: [u8; 32],
        initial_balance: u64,
    ) -> Result<AccountId, LedgerError> {
        if self.addr_to_slot.contains_key(&addr) {
            return Err(LedgerError::AddressAlreadyRegistered);
        }
        let next_idx = self.active_accounts;
        let next_id_u32 = u32::try_from(next_idx).map_err(|_| LedgerError::CapacityExhausted)?;
        let new_sum = self
            .express_balances_sum
            .checked_add(initial_balance)
            .ok_or(LedgerError::BalanceOverflow)?;

        self.try_reserve(1, 0)?;

        self.slots.push(AccountSlot {
            balance: initial_balance,
            ots_hwm: 0,
        });
        self.ots_window_64.push(0);
        self.slot_to_addr.push(addr);
        let id = AccountId(next_id_u32);
        self.addr_to_slot.insert(addr, id);
        self.active_accounts += 1;
        self.express_balances_sum = new_sum;
        self.mark_ckpt_dirty(next_idx);
        Ok(id)
    }

    /// Credit an existing registered account (e.g., epoch subsidy, unbond payout, shielded
    /// withdrawal) while recording undo state and updating `express_balances_sum`.
    pub(crate) fn credit_existing_staged(
        &mut self,
        id: AccountId,
        amount: u64,
    ) -> Result<(), LedgerError> {
        let idx = id.0 as usize;
        if idx >= self.active_accounts {
            return Err(LedgerError::InvalidAccountId);
        }
        if self.undo_journal.len() + 2 > self.undo_journal.capacity() {
            return Err(LedgerError::CapacityExhausted);
        }
        let prev_bal = self.slots[idx].balance;
        let new_bal = prev_bal
            .checked_add(amount)
            .ok_or(LedgerError::BalanceOverflow)?;
        let prev_sum = self.express_balances_sum;
        let new_sum = prev_sum
            .checked_add(amount)
            .ok_or(LedgerError::BalanceOverflow)?;

        self.undo_journal.push(UndoEntry::SlotMut {
            slot_idx: idx,
            prev_balance: prev_bal,
            prev_ots_hwm: self.slots[idx].ots_hwm,
            prev_ots_window: self.ots_window_64[idx],
        });
        self.undo_journal.push(UndoEntry::ExpressSum { prev_sum });

        self.slots[idx].balance = new_bal;
        self.express_balances_sum = new_sum;
        self.mark_wave_dirty(idx);
        self.mark_ckpt_dirty(idx);
        Ok(())
    }

    /// Atomically burn `ots_leaf` in `id`'s OTS sliding window AND debit `amount` from
    /// `id` (used for authenticated shielded deposits and authenticated staking bonds,
    /// preventing replay and unauthorized balance drainage) (`CRIT-01`, `HIGH-02`).
    pub(crate) fn debit_existing_with_ots_staged(
        &mut self,
        id: AccountId,
        amount: u64,
        ots_leaf: u64,
    ) -> Result<(), LedgerError> {
        let idx = id.0 as usize;
        if idx >= self.active_accounts {
            return Err(LedgerError::InvalidAccountId);
        }
        if self.undo_journal.len() + 2 > self.undo_journal.capacity() {
            return Err(LedgerError::CapacityExhausted);
        }
        let prev_bal = self.slots[idx].balance;
        let new_bal = prev_bal
            .checked_sub(amount)
            .ok_or(LedgerError::InsufficientBalance)?;
        let prev_sum = self.express_balances_sum;
        let new_sum = prev_sum
            .checked_sub(amount)
            .ok_or(LedgerError::BalanceOverflow)?;
        let prev_hwm = self.slots[idx].ots_hwm;
        let prev_win = self.ots_window_64[idx];
        let mut next_hwm = prev_hwm;
        let mut next_win = prev_win;
        check_and_mark_ots_leaf(&mut next_hwm, &mut next_win, ots_leaf)?;

        self.undo_journal.push(UndoEntry::SlotMut {
            slot_idx: idx,
            prev_balance: prev_bal,
            prev_ots_hwm: prev_hwm,
            prev_ots_window: prev_win,
        });
        self.undo_journal.push(UndoEntry::ExpressSum { prev_sum });

        self.slots[idx].balance = new_bal;
        self.slots[idx].ots_hwm = next_hwm;
        self.ots_window_64[idx] = next_win;
        self.express_balances_sum = new_sum;
        self.mark_wave_dirty(idx);
        self.mark_ckpt_dirty(idx);
        Ok(())
    }

    /// Atomically burn `ots_leaf` in `id`'s OTS sliding window AND credit `amount` to
    /// `id` (used for authenticated shielded withdrawals, preventing withdrawal replay)
    /// (`CRIT-01`).
    pub(crate) fn credit_existing_with_ots_staged(
        &mut self,
        id: AccountId,
        amount: u64,
        ots_leaf: u64,
    ) -> Result<(), LedgerError> {
        let idx = id.0 as usize;
        if idx >= self.active_accounts {
            return Err(LedgerError::InvalidAccountId);
        }
        if self.undo_journal.len() + 2 > self.undo_journal.capacity() {
            return Err(LedgerError::CapacityExhausted);
        }
        let prev_bal = self.slots[idx].balance;
        let new_bal = prev_bal
            .checked_add(amount)
            .ok_or(LedgerError::BalanceOverflow)?;
        let prev_sum = self.express_balances_sum;
        let new_sum = prev_sum
            .checked_add(amount)
            .ok_or(LedgerError::BalanceOverflow)?;
        let prev_hwm = self.slots[idx].ots_hwm;
        let prev_win = self.ots_window_64[idx];
        let mut next_hwm = prev_hwm;
        let mut next_win = prev_win;
        check_and_mark_ots_leaf(&mut next_hwm, &mut next_win, ots_leaf)?;

        self.undo_journal.push(UndoEntry::SlotMut {
            slot_idx: idx,
            prev_balance: prev_bal,
            prev_ots_hwm: prev_hwm,
            prev_ots_window: prev_win,
        });
        self.undo_journal.push(UndoEntry::ExpressSum { prev_sum });

        self.slots[idx].balance = new_bal;
        self.slots[idx].ots_hwm = next_hwm;
        self.ots_window_64[idx] = next_win;
        self.express_balances_sum = new_sum;
        self.mark_wave_dirty(idx);
        self.mark_ckpt_dirty(idx);
        Ok(())
    }

    /// Begin a new staged wave by clearing only the undo journal (does NOT touch `ckpt_dirty`).
    #[inline]
    pub fn begin_staged_wave(&mut self) {
        self.undo_journal.clear();
    }

    /// Execute a verified batch of hot-path Express transactions with **ZERO heap allocations**
    /// and **ZERO `& mask` aliasing** (`CRIT-R2-02`, `MED-R2-01`).
    ///
    /// Precondition: caller invoked `try_reserve(0, txs.len())` ahead of the hot path.
    /// On any error, atomically rolls back all mutations in this batch.
    pub fn execute_wave_hot(
        &mut self,
        txs: &[ExpressTx],
        fee_recipient: AccountId,
    ) -> Result<WaveExecSummary, LedgerError> {
        let active = self.active_accounts;
        let fee_idx = fee_recipient.0 as usize;
        if fee_idx >= active {
            return Err(LedgerError::InvalidAccountId);
        }
        // Require pre-reserved undo capacity so this function NEVER heap-allocates!
        let needed_undo = txs
            .len()
            .checked_mul(2)
            .and_then(|v| v.checked_add(2))
            .ok_or(LedgerError::CapacityExhausted)?;
        if self.undo_journal.len() + needed_undo > self.undo_journal.capacity() {
            return Err(LedgerError::CapacityExhausted);
        }

        let undo_mark = self.undo_journal.len();
        let prev_sum = self.express_balances_sum;
        let mut total_fees_collected = 0u64;
        let mut total_fees_burned = 0u64;
        let mut total_validator_fees = 0u64;
        let mut tx_hasher = Sha3_256::new();
        tx_hasher.update(b"VRNM-TXROOT-V1");

        let mut i = 0usize;
        while i < txs.len() {
            let tx = txs[i];
            let s_idx = tx.sender_id.0 as usize;
            let r_idx = tx.recipient_id.0 as usize;

            // Strict bounds check: ZERO `& mask` wrapping!
            if s_idx >= active || r_idx >= active || s_idx == r_idx {
                self.rollback_to_mark(undo_mark);
                return Err(LedgerError::InvalidAccountId);
            }
            if tx.amount == 0 {
                self.rollback_to_mark(undo_mark);
                return Err(LedgerError::InvalidAmount);
            }
            if tx.fee < MIN_BASE_FEE_VERN {
                self.rollback_to_mark(undo_mark);
                return Err(LedgerError::FeeBelowMinimum);
            }

            let total_debit = match tx.amount.checked_add(tx.fee) {
                Some(v) => v,
                None => {
                    self.rollback_to_mark(undo_mark);
                    return Err(LedgerError::BalanceOverflow);
                }
            };

            let s_prev_bal = self.slots[s_idx].balance;
            let s_prev_hwm = self.slots[s_idx].ots_hwm;
            let s_prev_win = self.ots_window_64[s_idx];
            if s_prev_bal < total_debit {
                self.rollback_to_mark(undo_mark);
                return Err(LedgerError::InsufficientBalance);
            }

            let mut next_hwm = s_prev_hwm;
            let mut next_win = s_prev_win;
            if let Err(err) = check_and_mark_ots_leaf(&mut next_hwm, &mut next_win, tx.ots_leaf) {
                self.rollback_to_mark(undo_mark);
                return Err(err);
            }

            let r_prev_bal = self.slots[r_idx].balance;
            let r_new_bal = match r_prev_bal.checked_add(tx.amount) {
                Some(v) => v,
                None => {
                    self.rollback_to_mark(undo_mark);
                    return Err(LedgerError::BalanceOverflow);
                }
            };

            let (burned, val_share) = split_fee_burn(tx.fee);
            let Some(next_collected) = total_fees_collected.checked_add(tx.fee) else {
                self.rollback_to_mark(undo_mark);
                return Err(LedgerError::BalanceOverflow);
            };
            let Some(next_burned) = total_fees_burned.checked_add(burned) else {
                self.rollback_to_mark(undo_mark);
                return Err(LedgerError::BalanceOverflow);
            };
            let Some(next_val) = total_validator_fees.checked_add(val_share) else {
                self.rollback_to_mark(undo_mark);
                return Err(LedgerError::BalanceOverflow);
            };

            // Record undo entries (guaranteed within pre-reserved capacity -> 0 allocs!).
            self.undo_journal.push(UndoEntry::SlotMut {
                slot_idx: s_idx,
                prev_balance: s_prev_bal,
                prev_ots_hwm: s_prev_hwm,
                prev_ots_window: s_prev_win,
            });
            self.undo_journal.push(UndoEntry::SlotMut {
                slot_idx: r_idx,
                prev_balance: r_prev_bal,
                prev_ots_hwm: self.slots[r_idx].ots_hwm,
                prev_ots_window: self.ots_window_64[r_idx],
            });

            self.slots[s_idx].balance = s_prev_bal - total_debit;
            self.slots[s_idx].ots_hwm = next_hwm;
            self.ots_window_64[s_idx] = next_win;
            self.slots[r_idx].balance = r_new_bal;

            self.mark_wave_dirty(s_idx);
            self.mark_wave_dirty(r_idx);

            total_fees_collected = next_collected;
            total_fees_burned = next_burned;
            total_validator_fees = next_val;

            tx_hasher.update(&tx.sender_id.0.to_le_bytes());
            tx_hasher.update(&tx.recipient_id.0.to_le_bytes());
            tx_hasher.update(&tx.amount.to_le_bytes());
            tx_hasher.update(&tx.fee.to_le_bytes());
            tx_hasher.update(&tx.ots_leaf.to_le_bytes());
            i += 1;
        }

        if total_validator_fees > 0 {
            let f_prev_bal = self.slots[fee_idx].balance;
            let Some(f_new_bal) = f_prev_bal.checked_add(total_validator_fees) else {
                self.rollback_to_mark(undo_mark);
                return Err(LedgerError::BalanceOverflow);
            };
            self.undo_journal.push(UndoEntry::SlotMut {
                slot_idx: fee_idx,
                prev_balance: f_prev_bal,
                prev_ots_hwm: self.slots[fee_idx].ots_hwm,
                prev_ots_window: self.ots_window_64[fee_idx],
            });
            self.slots[fee_idx].balance = f_new_bal;
            self.mark_wave_dirty(fee_idx);
        }

        if total_fees_burned > 0 {
            let Some(new_sum) = prev_sum.checked_sub(total_fees_burned) else {
                self.rollback_to_mark(undo_mark);
                return Err(LedgerError::BalanceOverflow);
            };
            self.undo_journal.push(UndoEntry::ExpressSum { prev_sum });
            self.express_balances_sum = new_sum;
        }

        let dirty_slot_count = self.merge_wave_into_ckpt_and_clear_wave();
        let tx_root = tx_hasher.finalize();

        Ok(WaveExecSummary {
            tx_count: txs.len(),
            total_fees_collected,
            total_fees_burned,
            total_validator_fees,
            dirty_slot_count,
            tx_root,
        })
    }

    /// Cold-path atomic creation and funding of a brand-new recipient account (`LOW-R3-01`).
    ///
    /// Returns `(new_recipient_id, burned_fee_vern)`.
    pub fn apply_create_and_fund_account(
        &mut self,
        tx: &CreateAndFundAccount,
        fee_recipient: AccountId,
    ) -> Result<(AccountId, u64), LedgerError> {
        let s_idx = tx.sender_id.0 as usize;
        let f_idx = fee_recipient.0 as usize;
        if s_idx >= self.active_accounts || f_idx >= self.active_accounts {
            return Err(LedgerError::InvalidAccountId);
        }
        if tx.amount < MIN_ACCOUNT_RESERVE_VERN {
            return Err(LedgerError::InvalidAmount);
        }
        if tx.fee < MIN_BASE_FEE_VERN {
            return Err(LedgerError::FeeBelowMinimum);
        }
        if self.addr_to_slot.contains_key(&tx.recipient_addr) {
            return Err(LedgerError::AddressAlreadyRegistered);
        }
        let total_debit = tx
            .amount
            .checked_add(tx.fee)
            .ok_or(LedgerError::BalanceOverflow)?;
        let s_prev_bal = self.slots[s_idx].balance;
        if s_prev_bal < total_debit {
            return Err(LedgerError::InsufficientBalance);
        }

        let mut next_hwm = self.slots[s_idx].ots_hwm;
        let mut next_win = self.ots_window_64[s_idx];
        check_and_mark_ots_leaf(&mut next_hwm, &mut next_win, tx.ots_leaf)?;

        let (burned, val_share) = split_fee_burn(tx.fee);
        let new_sum = self
            .express_balances_sum
            .checked_sub(burned)
            .ok_or(LedgerError::BalanceOverflow)?;

        // MED-15: Validate fee_recipient balance addition BEFORE mutating ANY state so
        // apply_create_and_fund_account is 100% transactional with zero partial mutation!
        let s_new_bal = s_prev_bal - total_debit;
        let f_new_bal_opt = if val_share > 0 {
            let f_base_bal = if f_idx == s_idx {
                s_new_bal
            } else {
                self.slots[f_idx].balance
            };
            Some(
                f_base_bal
                    .checked_add(val_share)
                    .ok_or(LedgerError::BalanceOverflow)?,
            )
        } else {
            None
        };

        self.try_reserve(1, 2)?;
        let new_idx = self.active_accounts;
        let new_id = AccountId(u32::try_from(new_idx).map_err(|_| LedgerError::CapacityExhausted)?);

        // From here on every operation is infallible. Record undo before mutating.
        self.undo_journal.push(UndoEntry::SlotMut {
            slot_idx: s_idx,
            prev_balance: s_prev_bal,
            prev_ots_hwm: self.slots[s_idx].ots_hwm,
            prev_ots_window: self.ots_window_64[s_idx],
        });
        self.slots[s_idx].balance = s_new_bal;
        self.slots[s_idx].ots_hwm = next_hwm;
        self.ots_window_64[s_idx] = next_win;

        if let Some(f_new_bal) = f_new_bal_opt {
            let f_prev_bal = self.slots[f_idx].balance;
            self.undo_journal.push(UndoEntry::SlotMut {
                slot_idx: f_idx,
                prev_balance: f_prev_bal,
                prev_ots_hwm: self.slots[f_idx].ots_hwm,
                prev_ots_window: self.ots_window_64[f_idx],
            });
            self.slots[f_idx].balance = f_new_bal;
            self.mark_ckpt_dirty(f_idx);
        }

        self.slots.push(AccountSlot {
            balance: tx.amount,
            ots_hwm: 0,
        });
        self.ots_window_64.push(0);
        self.slot_to_addr.push(tx.recipient_addr);
        self.addr_to_slot.insert(tx.recipient_addr, new_id);
        self.active_accounts += 1;

        self.undo_journal.push(UndoEntry::AccountCreated {
            slot_idx: new_idx,
            addr: tx.recipient_addr,
        });
        self.undo_journal.push(UndoEntry::ExpressSum {
            prev_sum: self.express_balances_sum,
        });
        self.express_balances_sum = new_sum;

        self.mark_ckpt_dirty(s_idx);
        self.mark_ckpt_dirty(new_idx);
        Ok((new_id, burned))
    }

    /// Fold ONLY slots marked in `ckpt_dirty_l1 -> ckpt_dirty_l0` into the Incremental
    /// SHA3-256 Merkle Sum Tree in `O(k log N)`, clear `ckpt_dirty_l0/l1`, and assert
    /// `mst.root_sum() == express_balances_sum` (`CRIT-R2-02`, `CRIT-R2-03`).
    pub fn commit_checkpoint_mst(&mut self) -> Result<([u8; 32], u64), LedgerError> {
        let mut g = 0usize;
        while g < self.ckpt_dirty_l1.len() {
            let mut l1_word = self.ckpt_dirty_l1[g];
            if l1_word != 0 {
                self.ckpt_dirty_l1[g] = 0;
                while l1_word != 0 {
                    let tz_g = l1_word.trailing_zeros() as usize;
                    let w = (g << 6) + tz_g;
                    if w < self.ckpt_dirty_l0.len() {
                        let mut l0_word = self.ckpt_dirty_l0[w];
                        self.ckpt_dirty_l0[w] = 0;
                        while l0_word != 0 {
                            let tz_w = l0_word.trailing_zeros() as usize;
                            let idx = (w << 6) + tz_w;
                            if idx < self.active_accounts {
                                let slot = &self.slots[idx];
                                let leaf_hash = compute_account_leaf_hash(
                                    idx as u32,
                                    &self.slot_to_addr[idx],
                                    slot.balance,
                                    slot.ots_hwm,
                                    self.ots_window_64[idx],
                                );
                                self.mst.update_leaf(idx, leaf_hash, slot.balance)?;
                            }
                            l0_word &= l0_word - 1;
                        }
                    }
                    l1_word &= l1_word - 1;
                }
            }
            g += 1;
        }
        let root_sum = self.mst.root_sum();
        if root_sum != self.express_balances_sum {
            return Err(LedgerError::MstSumMismatch);
        }
        Ok((self.mst.root(), root_sum))
    }

    /// Serialize canonical dirty-slot delta records for `vernam-persist` WAL/manifest commits.
    pub fn encode_dirty_snapshot_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(self.active_accounts as u64).to_le_bytes());
        out.extend_from_slice(&self.express_balances_sum.to_le_bytes());
        for idx in 0..self.active_accounts {
            out.extend_from_slice(&(idx as u32).to_le_bytes());
            out.extend_from_slice(&self.slot_to_addr[idx]);
            out.extend_from_slice(&self.slots[idx].balance.to_le_bytes());
            out.extend_from_slice(&self.slots[idx].ots_hwm.to_le_bytes());
            out.extend_from_slice(&self.ots_window_64[idx].to_le_bytes());
        }
        out
    }

    /// Serialize canonical per-account OTS HWM + sliding window records for `hwm_<s>.bin`.
    pub fn encode_hwm_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(self.active_accounts as u64).to_le_bytes());
        for idx in 0..self.active_accounts {
            out.extend_from_slice(&self.slots[idx].ots_hwm.to_le_bytes());
            out.extend_from_slice(&self.ots_window_64[idx].to_le_bytes());
        }
        out
    }

    /// Reconstruct a `SealedShardLedger` from verified persisted snapshot bytes on boot.
    pub fn from_verified_snapshot_bytes(bytes: &[u8]) -> Result<Self, LedgerError> {
        if bytes.len() < 16 {
            return Err(LedgerError::InvalidAmount);
        }
        let count_u64 =
            u64::from_le_bytes(bytes[0..8].try_into().map_err(|_| LedgerError::InvalidAmount)?);
        let count = usize::try_from(count_u64).map_err(|_| LedgerError::CapacityExhausted)?;
        let expected_sum =
            u64::from_le_bytes(bytes[8..16].try_into().map_err(|_| LedgerError::InvalidAmount)?);
        let record_len = 4 + 32 + 8 + 8 + 8; // 60 bytes
        let expected_len = 16usize
            .checked_add(
                count
                    .checked_mul(record_len)
                    .ok_or(LedgerError::CapacityExhausted)?,
            )
            .ok_or(LedgerError::CapacityExhausted)?;
        if bytes.len() != expected_len {
            return Err(LedgerError::InvalidAmount);
        }

        let mut ledger = Self::new(count.max(16))?;
        let mut offset = 16usize;
        let mut actual_sum = 0u64;
        for expected_idx in 0..count {
            let idx = u32::from_le_bytes(
                bytes[offset..offset + 4]
                    .try_into()
                    .map_err(|_| LedgerError::InvalidAccountId)?,
            ) as usize;
            if idx != expected_idx {
                return Err(LedgerError::InvalidAccountId);
            }
            let mut addr = [0u8; 32];
            addr.copy_from_slice(&bytes[offset + 4..offset + 36]);
            let bal = u64::from_le_bytes(
                bytes[offset + 36..offset + 44]
                    .try_into()
                    .map_err(|_| LedgerError::InvalidAmount)?,
            );
            let hwm = u64::from_le_bytes(
                bytes[offset + 44..offset + 52]
                    .try_into()
                    .map_err(|_| LedgerError::InvalidAmount)?,
            );
            let win = u64::from_le_bytes(
                bytes[offset + 52..offset + 60]
                    .try_into()
                    .map_err(|_| LedgerError::InvalidAmount)?,
            );
            offset += record_len;

            // AUD-LOW-01 / F-09: Enforce exact OTS sliding-window structural invariant on boot
            // (matching Lean `restoreVerifiedBootState`): either fresh `(hwm == 0, win == 0)`
            // or non-empty with bit 0 (`hwm`) set (`(win & 1) == 1`) and zero unreachable bits
            // strictly above `hwm` when `hwm < 63`.
            if (win == 0 && hwm != 0)
                || (win != 0 && (win & 1) == 0)
                || (win != 0 && hwm < 63 && (win >> (hwm + 1)) != 0)
            {
                return Err(LedgerError::ExpiredOrReplayedLeaf);
            }

            actual_sum = actual_sum
                .checked_add(bal)
                .ok_or(LedgerError::BalanceOverflow)?;
            let id = ledger.register_account(addr, bal)?;
            ledger.slots[id.0 as usize].ots_hwm = hwm;
            ledger.ots_window_64[id.0 as usize] = win;
        }
        if actual_sum != expected_sum {
            return Err(LedgerError::MstSumMismatch);
        }
        let _ = ledger.commit_checkpoint_mst()?;
        Ok(ledger)
    }

    fn rollback_to_mark(&mut self, mark: usize) {
        while self.undo_journal.len() > mark {
            if let Some(entry) = self.undo_journal.pop() {
                match entry {
                    UndoEntry::SlotMut {
                        slot_idx,
                        prev_balance,
                        prev_ots_hwm,
                        prev_ots_window,
                    } => {
                        if slot_idx < self.active_accounts {
                            self.slots[slot_idx].balance = prev_balance;
                            self.slots[slot_idx].ots_hwm = prev_ots_hwm;
                            self.ots_window_64[slot_idx] = prev_ots_window;
                            self.mark_ckpt_dirty(slot_idx);
                        }
                    }
                    UndoEntry::AccountCreated { slot_idx, addr } => {
                        if slot_idx + 1 == self.active_accounts {
                            self.slots.pop();
                            self.ots_window_64.pop();
                            self.slot_to_addr.pop();
                            self.addr_to_slot.remove(&addr);
                            self.active_accounts -= 1;
                            let _ = self.mst.update_leaf(slot_idx, empty_mst_leaf_hash(), 0);
                        }
                    }
                    UndoEntry::ExpressSum { prev_sum } => {
                        self.express_balances_sum = prev_sum;
                    }
                }
            }
        }
        // Clear wave dirty markers on rollback.
        for w in &mut self.wave_dirty_l0 {
            *w = 0;
        }
        for g in &mut self.wave_dirty_l1 {
            *g = 0;
        }
    }

    /// Infallibly clear the undo journal after `vernam-persist` confirms durable disk commit.
    #[inline]
    pub fn finalize_wave_infallible(&mut self) {
        self.undo_journal.clear();
    }

    /// Infallibly restore every slot mutated during the current staged wave (used on I/O failure).
    #[inline]
    pub fn rollback_wave_infallible(&mut self) {
        self.rollback_to_mark(0);
    }

    #[inline(always)]
    pub fn active_accounts(&self) -> usize {
        self.active_accounts
    }

    #[inline(always)]
    pub fn express_balances_sum(&self) -> u64 {
        self.express_balances_sum
    }

    #[inline(always)]
    pub fn balance_of(&self, id: AccountId) -> Option<u64> {
        let idx = id.0 as usize;
        if idx < self.active_accounts {
            Some(self.slots[idx].balance)
        } else {
            None
        }
    }

    #[inline(always)]
    pub fn ots_hwm_of(&self, id: AccountId) -> Option<u64> {
        let idx = id.0 as usize;
        if idx < self.active_accounts {
            Some(self.slots[idx].ots_hwm)
        } else {
            None
        }
    }

    #[inline(always)]
    pub fn ots_window_of(&self, id: AccountId) -> Option<u64> {
        let idx = id.0 as usize;
        if idx < self.active_accounts {
            Some(self.ots_window_64[idx])
        } else {
            None
        }
    }

    #[inline(always)]
    pub fn addr_of(&self, id: AccountId) -> Option<[u8; 32]> {
        let idx = id.0 as usize;
        if idx < self.active_accounts {
            Some(self.slot_to_addr[idx])
        } else {
            None
        }
    }

    #[inline(always)]
    pub fn lookup_addr(&self, addr: &[u8; 32]) -> Option<AccountId> {
        self.addr_to_slot.get(addr).copied()
    }

    #[inline(always)]
    pub fn mst_root(&self) -> [u8; 32] {
        self.mst.root()
    }

    #[inline(always)]
    pub fn mst_root_sum(&self) -> u64 {
        self.mst.root_sum()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Naive full-tree O(N) SHA3-256 Merkle Sum Tree reference for bit-exact differential checks.
    fn naive_mst_root_and_sum(ledger: &SealedShardLedger) -> ([u8; 32], u64) {
        let cap = ledger.mst.capacity();
        let mut level: Vec<MstNode> = Vec::with_capacity(cap);
        let empty = MstNode {
            hash: empty_mst_leaf_hash(),
            sum: 0,
        };
        for idx in 0..cap {
            if idx < ledger.active_accounts() {
                let id = AccountId(idx as u32);
                let bal = ledger.balance_of(id).unwrap();
                let hwm = ledger.ots_hwm_of(id).unwrap();
                let win = ledger.ots_window_of(id).unwrap();
                let addr = ledger.addr_of(id).unwrap();
                level.push(MstNode {
                    hash: compute_account_leaf_hash(idx as u32, &addr, bal, hwm, win),
                    sum: bal,
                });
            } else {
                level.push(empty);
            }
        }
        while level.len() > 1 {
            let mut next = Vec::with_capacity(level.len() / 2);
            for pair in level.chunks_exact(2) {
                let sum = pair[0].sum + pair[1].sum;
                let hash = compute_mst_internal_hash(
                    &pair[0].hash,
                    pair[0].sum,
                    &pair[1].hash,
                    pair[1].sum,
                );
                next.push(MstNode { hash, sum });
            }
            level = next;
        }
        // Fold up to canonical fixed depth MST_FIXED_DEPTH = 32 (CRIT-03).
        let empty_hashes = compute_mst_empty_hashes();
        let mut h = cap.trailing_zeros() as usize;
        let mut acc = level[0].hash;
        let sum = level[0].sum;
        while h < MST_FIXED_DEPTH {
            acc = compute_mst_internal_hash(&acc, sum, &empty_hashes[h], 0);
            h += 1;
        }
        (acc, sum)
    }

    #[test]
    fn test_mst_root_is_capacity_independent_across_reserve_rollback_and_reboot() {
        // CRIT-03: 15 accounts fit in cap=16. Growing cap -> 32 -> 256 via try_reserve or
        // rolled-back CreateAndFundAccount MUST yield bit-exact identical mst_root() as a
        // freshly rebooted ledger!
        let mut ledger = SealedShardLedger::new(16).unwrap();
        for i in 0..15u8 {
            let mut addr = [0u8; 32];
            addr[0] = i + 1;
            ledger.register_account(addr, 10_000 + (i as u64) * 100).unwrap();
        }
        let (root_cap16, sum_cap16) = ledger.commit_checkpoint_mst().unwrap();
        assert_eq!(ledger.mst.capacity(), 16);

        // Node A calls try_reserve pushing physical capacity from 16 -> 128!
        ledger.try_reserve(100, 32).unwrap();
        assert!(ledger.mst.capacity() >= 128);
        assert_eq!(ledger.mst_root(), root_cap16);
        assert_eq!(ledger.mst_root_sum(), sum_cap16);

        // Rolled-back CreateAndFundAccount that grows capacity further MUST preserve mst_root()!
        ledger.begin_staged_wave();
        let _ = ledger
            .apply_create_and_fund_account(
                &CreateAndFundAccount {
                    sender_id: AccountId(0),
                    recipient_addr: [0xEEu8; 32],
                    amount: 2_000,
                    fee: 50,
                    ots_leaf: 0,
                },
                AccountId(1),
            )
            .unwrap();
        let _ = ledger.commit_checkpoint_mst().unwrap();
        ledger.rollback_wave_infallible();
        let (root_after_rb, sum_after_rb) = ledger.commit_checkpoint_mst().unwrap();
        assert_eq!(root_after_rb, root_cap16);
        assert_eq!(sum_after_rb, sum_cap16);

        // Node B reboots from snapshot bytes with initial capacity 16 -> bit-exact same root!
        let snap = ledger.encode_dirty_snapshot_bytes();
        let rebooted = SealedShardLedger::from_verified_snapshot_bytes(&snap).unwrap();
        assert_eq!(rebooted.mst.capacity(), 16);
        assert_eq!(rebooted.mst_root(), root_cap16);
        assert_eq!(rebooted.mst_root_sum(), sum_cap16);
    }

    #[test]
    fn test_ots_sliding_window_all_edge_cases() {
        // Fresh account accepts leaf 0 and rejects replay 0.
        let (mut hwm, mut win) = (0u64, 0u64);
        check_and_mark_ots_leaf(&mut hwm, &mut win, 0).unwrap();
        assert_eq!((hwm, win), (0, 1));
        assert_eq!(
            check_and_mark_ots_leaf(&mut hwm, &mut win, 0),
            Err(LedgerError::DuplicateNullifier)
        );

        // 0 -> 63 marks both bit 0 (63) and bit 63 (0).
        check_and_mark_ots_leaf(&mut hwm, &mut win, 63).unwrap();
        assert_eq!(hwm, 63);
        assert_eq!(win, (1u64 << 63) | 1u64);
        assert_eq!(
            check_and_mark_ots_leaf(&mut hwm, &mut win, 0),
            Err(LedgerError::DuplicateNullifier)
        );
        // Out-of-order leaf 1..=62 accepted once!
        check_and_mark_ots_leaf(&mut hwm, &mut win, 1).unwrap();
        assert_eq!(
            check_and_mark_ots_leaf(&mut hwm, &mut win, 1),
            Err(LedgerError::DuplicateNullifier)
        );

        // Fresh account + leaf 64 accepted, leaf 0 expires without underflow.
        let (mut h2, mut w2) = (0u64, 0u64);
        check_and_mark_ots_leaf(&mut h2, &mut w2, 64).unwrap();
        assert_eq!((h2, w2), (64, 1));
        assert_eq!(
            check_and_mark_ots_leaf(&mut h2, &mut w2, 0),
            Err(LedgerError::ExpiredOrReplayedLeaf)
        );
        check_and_mark_ots_leaf(&mut h2, &mut w2, 63).unwrap();

        // 0 -> 64 jump (shift == 64) never overflows shift!
        let (mut h3, mut w3) = (0u64, 0u64);
        check_and_mark_ots_leaf(&mut h3, &mut w3, 0).unwrap();
        check_and_mark_ots_leaf(&mut h3, &mut w3, 64).unwrap();
        assert_eq!((h3, w3), (64, 1));

        // u64::MAX boundary: zero overflow/underflow!
        let (mut h4, mut w4) = (u64::MAX - 2, 1u64);
        check_and_mark_ots_leaf(&mut h4, &mut w4, u64::MAX - 1).unwrap();
        check_and_mark_ots_leaf(&mut h4, &mut w4, u64::MAX).unwrap();
        assert_eq!(h4, u64::MAX);
        assert_eq!(
            check_and_mark_ots_leaf(&mut h4, &mut w4, u64::MAX),
            Err(LedgerError::DuplicateNullifier)
        );
    }

    #[test]
    fn test_dual_dirty_bitsets_create_and_fund_and_mst_exact_parity() {
        let mut ledger = SealedShardLedger::new(64).unwrap();
        let a = ledger.register_account([1u8; 32], 1_000_000).unwrap();
        let b = ledger.register_account([2u8; 32], 500_000).unwrap();
        let fee_acc = ledger.register_account([3u8; 32], 0).unwrap();

        let (r0, s0) = ledger.commit_checkpoint_mst().unwrap();
        assert_eq!((r0, s0), naive_mst_root_and_sum(&ledger));

        // Run TWO micro-waves BEFORE checkpointing MST (verifies ckpt_dirty is NOT wiped on wave 1!).
        ledger.try_reserve(2, 16).unwrap();
        ledger.begin_staged_wave();
        let w1 = ledger
            .execute_wave_hot(
                &[ExpressTx {
                    sender_id: a,
                    recipient_id: b,
                    amount: 10_000,
                    fee: 100,
                    ots_leaf: 0,
                }],
                fee_acc,
            )
            .unwrap();
        assert_eq!(w1.total_fees_burned, 20);
        assert_eq!(w1.total_validator_fees, 80);
        ledger.finalize_wave_infallible();

        // Wave 2 mutates b -> a + cold CreateAndFundAccount (LOW-R3-01).
        ledger.begin_staged_wave();
        ledger
            .execute_wave_hot(
                &[ExpressTx {
                    sender_id: b,
                    recipient_id: a,
                    amount: 5_000,
                    fee: 100,
                    ots_leaf: 0,
                }],
                fee_acc,
            )
            .unwrap();
        let (c, burned_c) = ledger
            .apply_create_and_fund_account(
                &CreateAndFundAccount {
                    sender_id: a,
                    recipient_addr: [9u8; 32],
                    amount: 5_000,
                    fee: 50,
                    ots_leaf: 1,
                },
                fee_acc,
            )
            .unwrap();
        assert_eq!(burned_c, 10);
        assert_eq!(ledger.balance_of(c), Some(5_000));
        ledger.finalize_wave_infallible();

        // Out-of-bounds AccountId MUST fail (zero `& mask` aliasing!).
        ledger.begin_staged_wave();
        assert_eq!(
            ledger.execute_wave_hot(
                &[ExpressTx {
                    sender_id: AccountId(2048),
                    recipient_id: b,
                    amount: 10,
                    fee: 10,
                    ots_leaf: 0,
                }],
                fee_acc
            ),
            Err(LedgerError::InvalidAccountId)
        );

        // Checkpoint MST MUST match naive O(N) full SHA3-256 MST bit-for-bit!
        let (mst_root, mst_sum) = ledger.commit_checkpoint_mst().unwrap();
        assert_eq!(mst_sum, ledger.express_balances_sum());
        assert_eq!((mst_root, mst_sum), naive_mst_root_and_sum(&ledger));
    }

    #[test]
    fn test_apply_create_and_fund_account_transactional_on_fee_overflow() {
        let mut ledger = SealedShardLedger::new(16).unwrap();
        let sender = ledger.register_account([1u8; 32], 10_000).unwrap();
        let fee_recip = ledger.register_account([2u8; 32], 0).unwrap();
        // Force fee_recip balance near u64::MAX without overflowing express_balances_sum
        // by mutating the slot directly inside unit test to exercise the overflow path.
        ledger.slots[fee_recip.0 as usize].balance = u64::MAX - 5;

        let prev_sender_bal = ledger.balance_of(sender).unwrap();
        let prev_hwm = ledger.slots[sender.0 as usize].ots_hwm;
        let prev_win = ledger.ots_window_64[sender.0 as usize];
        let prev_accounts = ledger.active_accounts();
        let prev_sum = ledger.express_balances_sum();

        let res = ledger.apply_create_and_fund_account(
            &CreateAndFundAccount {
                sender_id: sender,
                recipient_addr: [9u8; 32],
                amount: 2_000,
                fee: 100, // val_share = 80 -> overflows u64::MAX - 5
                ots_leaf: 0,
            },
            fee_recip,
        );
        assert_eq!(res, Err(LedgerError::BalanceOverflow));
        // MED-15: Zero partial mutation to sender balance, OTS state, accounts, or sum!
        assert_eq!(ledger.balance_of(sender), Some(prev_sender_bal));
        assert_eq!(ledger.slots[sender.0 as usize].ots_hwm, prev_hwm);
        assert_eq!(ledger.ots_window_64[sender.0 as usize], prev_win);
        assert_eq!(ledger.active_accounts(), prev_accounts);
        assert_eq!(ledger.express_balances_sum(), prev_sum);
        assert_eq!(ledger.lookup_addr(&[9u8; 32]), None);
    }

    #[test]
    fn test_medium01_snapshot_rejects_high_bit_count() {
        let mut raw = [0u8; 16];
        raw[0..8].copy_from_slice(&(1u64 << 32).to_le_bytes());
        assert!(SealedShardLedger::from_verified_snapshot_bytes(&raw).is_err());

        raw[0..8].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(SealedShardLedger::from_verified_snapshot_bytes(&raw).is_err());
    }

    #[test]
    fn test_aud_low01_snapshot_enforces_ots_window_invariant() {
        let mut ledger = SealedShardLedger::new(16).unwrap();
        let a0 = ledger.register_account([0x11u8; 32], 50_000).unwrap();
        let a1 = ledger.register_account([0x22u8; 32], 50_000).unwrap();
        let fee_acc = ledger.register_account([0x33u8; 32], 0).unwrap();

        // Advance a1's OTS window validly (leaves 0 and 5 -> hwm = 5, win = 0b100001).
        ledger.try_reserve(0, 8).unwrap();
        ledger.begin_staged_wave();
        ledger
            .execute_wave_hot(
                &[
                    ExpressTx {
                        sender_id: a1,
                        recipient_id: a0,
                        amount: 100,
                        fee: 10,
                        ots_leaf: 0,
                    },
                    ExpressTx {
                        sender_id: a1,
                        recipient_id: a0,
                        amount: 100,
                        fee: 10,
                        ots_leaf: 5,
                    },
                ],
                fee_acc,
            )
            .unwrap();
        ledger.finalize_wave_infallible();
        let _ = ledger.commit_checkpoint_mst().unwrap();

        let valid_snap = ledger.encode_dirty_snapshot_bytes();
        let restored = SealedShardLedger::from_verified_snapshot_bytes(&valid_snap).unwrap();
        assert_eq!(restored.slots[a0.0 as usize].ots_hwm, 0);
        assert_eq!(restored.ots_window_64[a0.0 as usize], 0);
        assert_eq!(restored.slots[a1.0 as usize].ots_hwm, 5);
        assert_eq!(restored.ots_window_64[a1.0 as usize], (1u64 << 5) | 1u64);

        // Record layout: 16-byte header + N * 60-byte records (idx[4], addr[32], bal[8], hwm[8], win[8]).
        // Case 1: non-zero hwm with zero window (a0 record starts at offset 16; hwm at +44, win at +52).
        let mut bad_hwm_zero_win = valid_snap.clone();
        bad_hwm_zero_win[16 + 44..16 + 52].copy_from_slice(&5u64.to_le_bytes());
        bad_hwm_zero_win[16 + 52..16 + 60].copy_from_slice(&0u64.to_le_bytes());
        assert!(matches!(
            SealedShardLedger::from_verified_snapshot_bytes(&bad_hwm_zero_win),
            Err(LedgerError::ExpiredOrReplayedLeaf)
        ));

        // Case 2: non-zero window with bit 0 clear (a1 record starts at offset 16 + 60 = 76).
        let mut bad_win_bit0_clear = valid_snap.clone();
        bad_win_bit0_clear[76 + 44..76 + 52].copy_from_slice(&5u64.to_le_bytes());
        bad_win_bit0_clear[76 + 52..76 + 60].copy_from_slice(&0b10u64.to_le_bytes());
        assert!(matches!(
            SealedShardLedger::from_verified_snapshot_bytes(&bad_win_bit0_clear),
            Err(LedgerError::ExpiredOrReplayedLeaf)
        ));

        // Case 3: hwm == 0 with non-zero window having bit 0 clear.
        let mut bad_zero_hwm_even_win = valid_snap.clone();
        bad_zero_hwm_even_win[16 + 44..16 + 52].copy_from_slice(&0u64.to_le_bytes());
        bad_zero_hwm_even_win[16 + 52..16 + 60].copy_from_slice(&0b100u64.to_le_bytes());
        assert!(matches!(
            SealedShardLedger::from_verified_snapshot_bytes(&bad_zero_hwm_even_win),
            Err(LedgerError::ExpiredOrReplayedLeaf)
        ));

        // Case 4 (F-09): hwm < 63 with unreachable set bit strictly above hwm (negative leaf index).
        let mut bad_unreachable_bit = valid_snap;
        bad_unreachable_bit[76 + 44..76 + 52].copy_from_slice(&5u64.to_le_bytes());
        bad_unreachable_bit[76 + 52..76 + 60]
            .copy_from_slice(&((1u64 << 6) | 1u64).to_le_bytes());
        assert!(matches!(
            SealedShardLedger::from_verified_snapshot_bytes(&bad_unreachable_bit),
            Err(LedgerError::ExpiredOrReplayedLeaf)
        ));
    }
}
