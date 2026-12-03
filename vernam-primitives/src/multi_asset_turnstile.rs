//! Per-`(SubnetId, AssetId)` gross `Delta_out` supply turnstile, `T_maturity` exit window,
//! monotonic `cum_refunded`, `TeleportNullifier` deduplication, isolated per-subnet freeze,
//! and immutable `AssetPolicyFlags` (`#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation).
//!
//! Hard L1 containment invariants enforced on every state transition:
//! 1. `gross_withdrawn <= gross_deposited`
//! 2. `escrowed_balance == gross_deposited - gross_withdrawn`
//! 3. `pending_reserved <= escrowed_balance`
//! 4. `cum_refunded <= gross_withdrawn` and `cum_refunded` is strictly monotonic
//! 5. Any exit claim with `now_secs < initiated_secs + maturity_secs` is unconditionally rejected
//! 6. Freezing a subnet affects ONLY that subnet and NEVER propagates to L1 or other subnets
//! 7. Once an `AssetId` is registered with `AssetPolicyFlags`, its policy flags are immutable.

use crate::keccak256::{Sha3_256, ct_eq_32};

/// Canonical 32-byte asset identifier (`[0u8; 32]` denotes native `VRNM`).
pub type AssetId = [u8; 32];

/// Canonical asset identifier for native L1 `VRNM`.
pub const NATIVE_VRNM_ASSET_ID: AssetId = [0u8; 32];

/// Default bounded capacity for concurrent pending exits per `(SubnetId, AssetId)` turnstile.
pub const DEFAULT_MAX_PENDING_EXITS: usize = 32;

/// Default bounded capacity for spent teleport nullifiers per `(SubnetId, AssetId)` turnstile.
pub const DEFAULT_MAX_TELEPORT_NULLIFIERS: usize = 128;

/// Default bounded capacity for immutable asset policy records.
pub const DEFAULT_MAX_REGISTERED_ASSETS: usize = 32;

/// Default bounded capacity for turnstiles in a fixed-size multi-subnet registry.
pub const DEFAULT_MAX_SUBNET_TURNSTILES: usize = 8;

/// Errors returned by multi-asset policy and subnet turnstile transitions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MultiAssetTurnstileError {
    /// Attempted deposit, mint, burn, refund, or exit of zero units.
    ZeroAmount,
    /// Checked arithmetic overflow or underflow.
    ArithmeticOverflow,
    /// Withdrawal or refund would exceed `gross_deposited` or available `escrowed_balance`.
    TurnstileOverdraw,
    /// Target subnet is locally frozen (isolated to that subnet; L1 remains active).
    SubnetFrozen(u32),
    /// Pending exit maturity window has not elapsed (`now_secs < ready_at_secs`).
    ExitNotMature {
        now_secs: u64,
        ready_at_secs: u64,
    },
    /// Teleport nullifier was already spent or is already pending.
    DuplicateNullifier,
    /// Requested pending exit was not found.
    PendingExitNotFound,
    /// Fixed-capacity pending exit table is full.
    PendingExitCapacityFull,
    /// Fixed-capacity spent nullifier table is full.
    NullifierTableFull,
    /// Unknown or reserved bits present in [`AssetPolicyFlags`].
    InvalidPolicyFlags(u32),
    /// Asset is already registered; policy flags are immutable after creation.
    AssetAlreadyRegistered,
    /// Requested asset is not registered.
    AssetNotFound,
    /// Fixed-capacity asset policy registry is full.
    AssetRegistryFull,
    /// Minting is disabled by the asset's immutable [`AssetPolicyFlags`].
    MintDisabled,
    /// Burning is disabled by the asset's immutable [`AssetPolicyFlags`].
    BurnDisabled,
    /// Mint would exceed the asset's immutable `max_supply` under `FIXED_CAP`.
    FixedCapExceeded,
    /// Burn exceeds current circulating supply of the asset.
    InsufficientCirculatingSupply,
    /// Turnstile for `(subnet_id, asset_id)` is already registered.
    TurnstileAlreadyRegistered,
    /// Fixed-capacity multi-subnet turnstile registry is full.
    TurnstileRegistryFull,
    /// Requested `(subnet_id, asset_id)` turnstile was not found.
    TurnstileNotFound,
    /// Internal accounting invariant failure (fail-closed defensive check).
    InvariantViolation,
}

/// Immutable creation-time bitmask governing an L1 multi-asset's permanent rules.
///
/// Once bound to an `AssetId` inside [`AssetPolicyRegistry`], no transition can flip any bit.
#[repr(transparent)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct AssetPolicyFlags(u32);

impl AssetPolicyFlags {
    /// Supply can never exceed creation-time `max_supply`.
    pub const FIXED_CAP: u32 = 1 << 0;
    /// Authorized issuer may mint new units (subject to `FIXED_CAP` if also set).
    pub const MINTABLE: u32 = 1 << 1;
    /// Holders/protocol may permanently burn units.
    pub const BURN_ENABLED: u32 = 1 << 2;
    /// Transfers require sender/recipient allowlist membership.
    pub const ALLOWLIST_ONLY: u32 = 1 << 3;
    /// Asset transfers may be paused by asset-level governance (never pauses L1).
    pub const PAUSABLE: u32 = 1 << 4;

    /// Union of all defined flag bits.
    pub const ALL_KNOWN_MASK: u32 = Self::FIXED_CAP
        | Self::MINTABLE
        | Self::BURN_ENABLED
        | Self::ALLOWLIST_ONLY
        | Self::PAUSABLE;

    /// Construct validated [`AssetPolicyFlags`], rejecting any unknown or reserved bit.
    #[inline]
    pub const fn from_bits(bits: u32) -> Result<Self, MultiAssetTurnstileError> {
        if (bits & !Self::ALL_KNOWN_MASK) != 0 {
            return Err(MultiAssetTurnstileError::InvalidPolicyFlags(bits));
        }
        Ok(Self(bits))
    }

    /// Empty policy bitmask (no flags enabled).
    #[inline(always)]
    pub const fn empty() -> Self {
        Self(0)
    }

    /// Raw bitmask value.
    #[inline(always)]
    pub const fn bits(self) -> u32 {
        self.0
    }

    /// Returns `true` if all bits in `mask` are set.
    #[inline(always)]
    pub const fn contains(self, mask: u32) -> bool {
        (self.0 & mask) == mask
    }

    #[inline(always)]
    pub const fn is_fixed_cap(self) -> bool {
        self.contains(Self::FIXED_CAP)
    }

    #[inline(always)]
    pub const fn is_mintable(self) -> bool {
        self.contains(Self::MINTABLE)
    }

    #[inline(always)]
    pub const fn is_burn_enabled(self) -> bool {
        self.contains(Self::BURN_ENABLED)
    }

    #[inline(always)]
    pub const fn is_allowlist_only(self) -> bool {
        self.contains(Self::ALLOWLIST_ONLY)
    }

    #[inline(always)]
    pub const fn is_pausable(self) -> bool {
        self.contains(Self::PAUSABLE)
    }
}

/// Registered multi-asset ledger record with immutable `flags` and `max_supply`.
///
/// Exact conservation invariant: `circulating + burned == minted`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ImmutableAssetRecord {
    asset_id: AssetId,
    flags: AssetPolicyFlags,
    max_supply: u64,
    minted: u64,
    burned: u64,
    circulating: u64,
}

impl ImmutableAssetRecord {
    #[inline(always)]
    pub const fn asset_id(&self) -> AssetId {
        self.asset_id
    }

    #[inline(always)]
    pub const fn flags(&self) -> AssetPolicyFlags {
        self.flags
    }

    #[inline(always)]
    pub const fn max_supply(&self) -> u64 {
        self.max_supply
    }

    #[inline(always)]
    pub const fn minted(&self) -> u64 {
        self.minted
    }

    #[inline(always)]
    pub const fn burned(&self) -> u64 {
        self.burned
    }

    #[inline(always)]
    pub const fn circulating(&self) -> u64 {
        self.circulating
    }

    /// Check exact supply conservation (`circulating + burned == minted`) and cap bound.
    #[inline]
    pub const fn check_invariants(&self) -> bool {
        let cap_ok = !self.flags.is_fixed_cap() || self.minted <= self.max_supply;
        match self.circulating.checked_add(self.burned) {
            Some(total) => total == self.minted && cap_ok,
            None => false,
        }
    }

    fn mint(&mut self, amount: u64) -> Result<(), MultiAssetTurnstileError> {
        if amount == 0 {
            return Err(MultiAssetTurnstileError::ZeroAmount);
        }
        if !self.flags.is_mintable() {
            return Err(MultiAssetTurnstileError::MintDisabled);
        }
        let new_minted = self
            .minted
            .checked_add(amount)
            .ok_or(MultiAssetTurnstileError::ArithmeticOverflow)?;
        if self.flags.is_fixed_cap() && new_minted > self.max_supply {
            return Err(MultiAssetTurnstileError::FixedCapExceeded);
        }
        let new_circulating = self
            .circulating
            .checked_add(amount)
            .ok_or(MultiAssetTurnstileError::ArithmeticOverflow)?;
        self.minted = new_minted;
        self.circulating = new_circulating;
        Ok(())
    }

    fn burn(&mut self, amount: u64) -> Result<(), MultiAssetTurnstileError> {
        if amount == 0 {
            return Err(MultiAssetTurnstileError::ZeroAmount);
        }
        if !self.flags.is_burn_enabled() {
            return Err(MultiAssetTurnstileError::BurnDisabled);
        }
        let new_circulating = self
            .circulating
            .checked_sub(amount)
            .ok_or(MultiAssetTurnstileError::InsufficientCirculatingSupply)?;
        let new_burned = self
            .burned
            .checked_add(amount)
            .ok_or(MultiAssetTurnstileError::ArithmeticOverflow)?;
        self.circulating = new_circulating;
        self.burned = new_burned;
        Ok(())
    }
}

/// Fixed-capacity, zero-allocation registry enforcing asset policy immutability after creation
/// and strict per-asset supply isolation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssetPolicyRegistry<const MAX_ASSETS: usize = DEFAULT_MAX_REGISTERED_ASSETS> {
    entries: [Option<ImmutableAssetRecord>; MAX_ASSETS],
    count: usize,
}

impl<const MAX_ASSETS: usize> Default for AssetPolicyRegistry<MAX_ASSETS> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const MAX_ASSETS: usize> AssetPolicyRegistry<MAX_ASSETS> {
    /// Create an empty fixed-capacity asset policy registry.
    pub const fn new() -> Self {
        Self {
            entries: [None; MAX_ASSETS],
            count: 0,
        }
    }

    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.count
    }

    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.count == 0
    }

    fn find_index(&self, asset_id: &AssetId) -> Option<usize> {
        let mut i = 0usize;
        while i < MAX_ASSETS {
            if let Some(rec) = &self.entries[i] {
                if ct_eq_32(&rec.asset_id, asset_id) {
                    return Some(i);
                }
            }
            i += 1;
        }
        None
    }

    /// Register a new asset with immutable [`AssetPolicyFlags`] and `max_supply`.
    ///
    /// Re-registering an existing `asset_id` is unconditionally rejected so policy flags can
    /// never be mutated after creation.
    pub fn register(
        &mut self,
        asset_id: AssetId,
        flags: AssetPolicyFlags,
        max_supply: u64,
    ) -> Result<&ImmutableAssetRecord, MultiAssetTurnstileError> {
        if self.find_index(&asset_id).is_some() {
            return Err(MultiAssetTurnstileError::AssetAlreadyRegistered);
        }
        let mut free_slot = None;
        let mut i = 0usize;
        while i < MAX_ASSETS {
            if self.entries[i].is_none() {
                free_slot = Some(i);
                break;
            }
            i += 1;
        }
        let idx = free_slot.ok_or(MultiAssetTurnstileError::AssetRegistryFull)?;
        self.entries[idx] = Some(ImmutableAssetRecord {
            asset_id,
            flags,
            max_supply,
            minted: 0,
            burned: 0,
            circulating: 0,
        });
        self.count += 1;
        self.entries[idx]
            .as_ref()
            .ok_or(MultiAssetTurnstileError::InvariantViolation)
    }

    /// Look up an immutable asset record by `asset_id`.
    pub fn get(&self, asset_id: &AssetId) -> Option<&ImmutableAssetRecord> {
        let idx = self.find_index(asset_id)?;
        self.entries[idx].as_ref()
    }

    /// Mint `amount` units of `asset_id`, preserving conservation and leaving all other assets untouched.
    pub fn mint(&mut self, asset_id: &AssetId, amount: u64) -> Result<(), MultiAssetTurnstileError> {
        let idx = self
            .find_index(asset_id)
            .ok_or(MultiAssetTurnstileError::AssetNotFound)?;
        let rec = self.entries[idx]
            .as_mut()
            .ok_or(MultiAssetTurnstileError::AssetNotFound)?;
        rec.mint(amount)
    }

    /// Burn `amount` units of `asset_id`, preserving conservation and leaving all other assets untouched.
    pub fn burn(&mut self, asset_id: &AssetId, amount: u64) -> Result<(), MultiAssetTurnstileError> {
        let idx = self
            .find_index(asset_id)
            .ok_or(MultiAssetTurnstileError::AssetNotFound)?;
        let rec = self.entries[idx]
            .as_mut()
            .ok_or(MultiAssetTurnstileError::AssetNotFound)?;
        rec.burn(amount)
    }
}

/// Unique 32-byte anti-replay nullifier for cross-subnet teleport exits and refunds.
#[repr(transparent)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TeleportNullifier(pub [u8; 32]);

impl TeleportNullifier {
    /// Deterministically derive a domain-separated [`TeleportNullifier`] using `SHA3-256`.
    pub fn derive(
        chain_id: u64,
        subnet_id: u32,
        asset_id: &AssetId,
        exit_seq: u64,
        recipient: &[u8; 32],
        amount: u64,
    ) -> Self {
        let mut hasher = Sha3_256::new();
        hasher.update(b"VRNM-TELEPORT-NULLIFIER-V6");
        hasher.update(&chain_id.to_le_bytes());
        hasher.update(&subnet_id.to_le_bytes());
        hasher.update(asset_id);
        hasher.update(&exit_seq.to_le_bytes());
        hasher.update(recipient);
        hasher.update(&amount.to_le_bytes());
        Self(hasher.finalize())
    }

    #[inline(always)]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    #[inline]
    pub fn ct_eq(&self, other: &Self) -> bool {
        ct_eq_32(&self.0, &other.0)
    }
}

/// Pending exit claim waiting for its `T_maturity` challenge window to elapse on L1.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PendingExit {
    pub nullifier: TeleportNullifier,
    pub subnet_id: u32,
    pub asset_id: AssetId,
    pub amount: u64,
    pub initiated_secs: u64,
    pub maturity_secs: u64,
}

impl PendingExit {
    /// Earliest timestamp (`initiated_secs + maturity_secs`) at which this exit may finalize.
    /// Returns `None` on `u64` overflow (fail-closed).
    #[inline]
    pub const fn ready_at_secs(&self) -> Option<u64> {
        self.initiated_secs.checked_add(self.maturity_secs)
    }

    /// Returns `true` iff `now_secs >= initiated_secs + maturity_secs` without overflow.
    #[inline]
    pub const fn is_mature(&self, now_secs: u64) -> bool {
        match self.ready_at_secs() {
            Some(ready_at) => now_secs >= ready_at,
            None => false,
        }
    }
}

/// Fixed-capacity, `#![no_std]` per-`(SubnetId, AssetId)` L1 containment turnstile.
///
/// Enforces:
/// - `gross_withdrawn <= gross_deposited`
/// - `escrowed_balance == gross_deposited - gross_withdrawn`
/// - `pending_reserved <= escrowed_balance`
/// - `cum_refunded <= gross_withdrawn` (monotonic)
/// - `PendingExit` maturity check (`now_secs >= initiated_secs + maturity_secs`)
/// - `TeleportNullifier` deduplication across both pending and finalized/refunded sets
/// - Isolated per-subnet `frozen` latch that NEVER propagates to L1 or other subnets.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubnetAssetTurnstile<
    const MAX_PENDING: usize = DEFAULT_MAX_PENDING_EXITS,
    const MAX_NULLIFIERS: usize = DEFAULT_MAX_TELEPORT_NULLIFIERS,
> {
    subnet_id: u32,
    asset_id: AssetId,
    escrowed_balance: u64,
    gross_deposited: u64,
    gross_withdrawn: u64,
    cum_refunded: u64,
    maturity_secs: u64,
    frozen: bool,
    pending_exits: [Option<PendingExit>; MAX_PENDING],
    pending_count: usize,
    pending_reserved: u64,
    spent_nullifiers: [Option<TeleportNullifier>; MAX_NULLIFIERS],
    spent_count: usize,
}

impl<const MAX_PENDING: usize, const MAX_NULLIFIERS: usize>
    SubnetAssetTurnstile<MAX_PENDING, MAX_NULLIFIERS>
{
    /// Create a fresh, active `(subnet_id, asset_id)` turnstile with configured `maturity_secs`.
    pub const fn new(subnet_id: u32, asset_id: AssetId, maturity_secs: u64) -> Self {
        Self {
            subnet_id,
            asset_id,
            escrowed_balance: 0,
            gross_deposited: 0,
            gross_withdrawn: 0,
            cum_refunded: 0,
            maturity_secs,
            frozen: false,
            pending_exits: [None; MAX_PENDING],
            pending_count: 0,
            pending_reserved: 0,
            spent_nullifiers: [None; MAX_NULLIFIERS],
            spent_count: 0,
        }
    }

    #[inline(always)]
    pub const fn subnet_id(&self) -> u32 {
        self.subnet_id
    }

    #[inline(always)]
    pub const fn asset_id(&self) -> AssetId {
        self.asset_id
    }

    #[inline(always)]
    pub const fn escrowed_balance(&self) -> u64 {
        self.escrowed_balance
    }

    #[inline(always)]
    pub const fn gross_deposited(&self) -> u64 {
        self.gross_deposited
    }

    #[inline(always)]
    pub const fn gross_withdrawn(&self) -> u64 {
        self.gross_withdrawn
    }

    #[inline(always)]
    pub const fn cum_refunded(&self) -> u64 {
        self.cum_refunded
    }

    #[inline(always)]
    pub const fn maturity_secs(&self) -> u64 {
        self.maturity_secs
    }

    #[inline(always)]
    pub const fn is_frozen(&self) -> bool {
        self.frozen
    }

    #[inline(always)]
    pub const fn pending_reserved(&self) -> u64 {
        self.pending_reserved
    }

    #[inline(always)]
    pub const fn pending_count(&self) -> usize {
        self.pending_count
    }

    #[inline(always)]
    pub const fn spent_nullifier_count(&self) -> usize {
        self.spent_count
    }

    /// Verify all core containment and accounting invariants in `O(1)`.
    #[inline]
    pub const fn check_invariants(&self) -> bool {
        self.gross_withdrawn <= self.gross_deposited
            && self.escrowed_balance == self.gross_deposited - self.gross_withdrawn
            && self.pending_reserved <= self.escrowed_balance
            && self.cum_refunded <= self.gross_withdrawn
    }

    /// Check whether `nullifier` has already been spent (finalized or refunded).
    pub fn is_nullifier_spent(&self, nullifier: &TeleportNullifier) -> bool {
        let mut i = 0usize;
        while i < MAX_NULLIFIERS {
            if let Some(spent) = &self.spent_nullifiers[i] {
                if spent.ct_eq(nullifier) {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// Check whether `nullifier` is currently queued as a pending exit.
    pub fn is_nullifier_pending(&self, nullifier: &TeleportNullifier) -> bool {
        self.find_pending_slot(nullifier).is_some()
    }

    fn find_pending_slot(&self, nullifier: &TeleportNullifier) -> Option<usize> {
        let mut i = 0usize;
        while i < MAX_PENDING {
            if let Some(p) = &self.pending_exits[i] {
                if p.nullifier.ct_eq(nullifier) {
                    return Some(i);
                }
            }
            i += 1;
        }
        None
    }

    fn find_free_pending_slot(&self) -> Option<usize> {
        let mut i = 0usize;
        while i < MAX_PENDING {
            if self.pending_exits[i].is_none() {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    fn find_free_nullifier_slot(&self) -> Option<usize> {
        let mut i = 0usize;
        while i < MAX_NULLIFIERS {
            if self.spent_nullifiers[i].is_none() {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// Freeze ONLY this subnet's turnstile. Isolated by construction: cannot touch L1 or any other subnet.
    #[inline]
    pub const fn freeze_subnet(&mut self) {
        self.frozen = true;
    }

    /// Lock `amount` of `asset_id` into L1 escrow for `subnet_id`.
    pub fn deposit(&mut self, amount: u64) -> Result<u64, MultiAssetTurnstileError> {
        if self.frozen {
            return Err(MultiAssetTurnstileError::SubnetFrozen(self.subnet_id));
        }
        if amount == 0 {
            return Err(MultiAssetTurnstileError::ZeroAmount);
        }
        let new_gross_deposited = self
            .gross_deposited
            .checked_add(amount)
            .ok_or(MultiAssetTurnstileError::ArithmeticOverflow)?;
        let new_escrowed = self
            .escrowed_balance
            .checked_add(amount)
            .ok_or(MultiAssetTurnstileError::ArithmeticOverflow)?;
        if new_escrowed != new_gross_deposited - self.gross_withdrawn {
            return Err(MultiAssetTurnstileError::InvariantViolation);
        }
        self.gross_deposited = new_gross_deposited;
        self.escrowed_balance = new_escrowed;
        Ok(self.escrowed_balance)
    }

    /// Queue a [`PendingExit`] subject to `T_maturity` challenge window, escrow reservation,
    /// and strict [`TeleportNullifier`] deduplication.
    pub fn initiate_exit(
        &mut self,
        nullifier: TeleportNullifier,
        amount: u64,
        initiated_secs: u64,
    ) -> Result<PendingExit, MultiAssetTurnstileError> {
        if self.frozen {
            return Err(MultiAssetTurnstileError::SubnetFrozen(self.subnet_id));
        }
        if amount == 0 {
            return Err(MultiAssetTurnstileError::ZeroAmount);
        }
        if initiated_secs.checked_add(self.maturity_secs).is_none() {
            return Err(MultiAssetTurnstileError::ArithmeticOverflow);
        }
        if self.is_nullifier_spent(&nullifier) || self.is_nullifier_pending(&nullifier) {
            return Err(MultiAssetTurnstileError::DuplicateNullifier);
        }
        let new_pending_reserved = self
            .pending_reserved
            .checked_add(amount)
            .ok_or(MultiAssetTurnstileError::ArithmeticOverflow)?;
        if new_pending_reserved > self.escrowed_balance {
            return Err(MultiAssetTurnstileError::TurnstileOverdraw);
        }
        let slot = self
            .find_free_pending_slot()
            .ok_or(MultiAssetTurnstileError::PendingExitCapacityFull)?;

        let exit = PendingExit {
            nullifier,
            subnet_id: self.subnet_id,
            asset_id: self.asset_id,
            amount,
            initiated_secs,
            maturity_secs: self.maturity_secs,
        };
        self.pending_exits[slot] = Some(exit);
        self.pending_count += 1;
        self.pending_reserved = new_pending_reserved;
        Ok(exit)
    }

    /// Finalize a queued [`PendingExit`] once `now_secs >= initiated_secs + maturity_secs`.
    ///
    /// Atomically verifies maturity, nullifier uniqueness, capacity, and exact turnstile
    /// containment (`gross_withdrawn <= gross_deposited`, `escrowed_balance == gross_deposited - gross_withdrawn`)
    /// before mutating any field.
    pub fn finalize_exit(
        &mut self,
        nullifier: TeleportNullifier,
        now_secs: u64,
    ) -> Result<u64, MultiAssetTurnstileError> {
        if self.frozen {
            return Err(MultiAssetTurnstileError::SubnetFrozen(self.subnet_id));
        }
        if self.is_nullifier_spent(&nullifier) {
            return Err(MultiAssetTurnstileError::DuplicateNullifier);
        }
        let nullifier_slot = self
            .find_free_nullifier_slot()
            .ok_or(MultiAssetTurnstileError::NullifierTableFull)?;
        let pending_slot = self
            .find_pending_slot(&nullifier)
            .ok_or(MultiAssetTurnstileError::PendingExitNotFound)?;
        let pending = self.pending_exits[pending_slot]
            .ok_or(MultiAssetTurnstileError::PendingExitNotFound)?;

        let ready_at = pending
            .ready_at_secs()
            .ok_or(MultiAssetTurnstileError::ArithmeticOverflow)?;
        if now_secs < ready_at {
            return Err(MultiAssetTurnstileError::ExitNotMature {
                now_secs,
                ready_at_secs: ready_at,
            });
        }

        let new_gross_withdrawn = self
            .gross_withdrawn
            .checked_add(pending.amount)
            .ok_or(MultiAssetTurnstileError::ArithmeticOverflow)?;
        if new_gross_withdrawn > self.gross_deposited {
            return Err(MultiAssetTurnstileError::TurnstileOverdraw);
        }
        let new_escrowed = self
            .escrowed_balance
            .checked_sub(pending.amount)
            .ok_or(MultiAssetTurnstileError::TurnstileOverdraw)?;
        let new_pending_reserved = self
            .pending_reserved
            .checked_sub(pending.amount)
            .ok_or(MultiAssetTurnstileError::InvariantViolation)?;
        if new_escrowed != self.gross_deposited - new_gross_withdrawn
            || new_pending_reserved > new_escrowed
        {
            return Err(MultiAssetTurnstileError::InvariantViolation);
        }

        self.pending_exits[pending_slot] = None;
        self.pending_count -= 1;
        self.pending_reserved = new_pending_reserved;
        self.spent_nullifiers[nullifier_slot] = Some(nullifier);
        self.spent_count += 1;
        self.gross_withdrawn = new_gross_withdrawn;
        self.escrowed_balance = new_escrowed;
        Ok(pending.amount)
    }

    /// Cancel a disputed [`PendingExit`] during its challenge window, releasing its escrow
    /// reservation back to unreserved escrow. If `burn_nullifier` is `true`, permanently
    /// records the nullifier as spent so the disputed exit can never be re-initiated.
    pub fn cancel_pending_exit(
        &mut self,
        nullifier: TeleportNullifier,
        burn_nullifier: bool,
    ) -> Result<PendingExit, MultiAssetTurnstileError> {
        let pending_slot = self
            .find_pending_slot(&nullifier)
            .ok_or(MultiAssetTurnstileError::PendingExitNotFound)?;
        let pending = self.pending_exits[pending_slot]
            .ok_or(MultiAssetTurnstileError::PendingExitNotFound)?;
        let nullifier_slot = if burn_nullifier {
            if self.is_nullifier_spent(&nullifier) {
                return Err(MultiAssetTurnstileError::DuplicateNullifier);
            }
            Some(
                self.find_free_nullifier_slot()
                    .ok_or(MultiAssetTurnstileError::NullifierTableFull)?,
            )
        } else {
            None
        };
        let new_pending_reserved = self
            .pending_reserved
            .checked_sub(pending.amount)
            .ok_or(MultiAssetTurnstileError::InvariantViolation)?;

        self.pending_exits[pending_slot] = None;
        self.pending_count -= 1;
        self.pending_reserved = new_pending_reserved;
        if let Some(slot) = nullifier_slot {
            self.spent_nullifiers[slot] = Some(nullifier);
            self.spent_count += 1;
        }
        Ok(pending)
    }

    /// Execute a monotonic refund from unreserved escrow, counting against `gross_withdrawn`
    /// and deduplicating via `TeleportNullifier`.
    pub fn record_refund(
        &mut self,
        nullifier: TeleportNullifier,
        amount: u64,
    ) -> Result<u64, MultiAssetTurnstileError> {
        if self.frozen {
            return Err(MultiAssetTurnstileError::SubnetFrozen(self.subnet_id));
        }
        if amount == 0 {
            return Err(MultiAssetTurnstileError::ZeroAmount);
        }
        if self.is_nullifier_spent(&nullifier) || self.is_nullifier_pending(&nullifier) {
            return Err(MultiAssetTurnstileError::DuplicateNullifier);
        }
        let nullifier_slot = self
            .find_free_nullifier_slot()
            .ok_or(MultiAssetTurnstileError::NullifierTableFull)?;

        let unreserved = self
            .escrowed_balance
            .checked_sub(self.pending_reserved)
            .ok_or(MultiAssetTurnstileError::InvariantViolation)?;
        if amount > unreserved {
            return Err(MultiAssetTurnstileError::TurnstileOverdraw);
        }

        let new_gross_withdrawn = self
            .gross_withdrawn
            .checked_add(amount)
            .ok_or(MultiAssetTurnstileError::ArithmeticOverflow)?;
        if new_gross_withdrawn > self.gross_deposited {
            return Err(MultiAssetTurnstileError::TurnstileOverdraw);
        }
        let new_escrowed = self
            .escrowed_balance
            .checked_sub(amount)
            .ok_or(MultiAssetTurnstileError::TurnstileOverdraw)?;
        let new_cum_refunded = self
            .cum_refunded
            .checked_add(amount)
            .ok_or(MultiAssetTurnstileError::ArithmeticOverflow)?;
        if new_escrowed != self.gross_deposited - new_gross_withdrawn
            || new_cum_refunded > new_gross_withdrawn
        {
            return Err(MultiAssetTurnstileError::InvariantViolation);
        }

        self.spent_nullifiers[nullifier_slot] = Some(nullifier);
        self.spent_count += 1;
        self.gross_withdrawn = new_gross_withdrawn;
        self.escrowed_balance = new_escrowed;
        self.cum_refunded = new_cum_refunded;
        Ok(self.cum_refunded)
    }
}

/// Fixed-capacity multi-subnet turnstile router demonstrating structural isolation between
/// custom subnets and L1 liveness (`l1_frozen` is NEVER mutated by subnet freezes).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MultiSubnetTurnstileRouter<
    const MAX_TURNSTILES: usize = DEFAULT_MAX_SUBNET_TURNSTILES,
    const MAX_PENDING: usize = DEFAULT_MAX_PENDING_EXITS,
    const MAX_NULLIFIERS: usize = DEFAULT_MAX_TELEPORT_NULLIFIERS,
> {
    l1_frozen: bool,
    turnstiles: [Option<SubnetAssetTurnstile<MAX_PENDING, MAX_NULLIFIERS>>; MAX_TURNSTILES],
    count: usize,
}

impl<const MAX_TURNSTILES: usize, const MAX_PENDING: usize, const MAX_NULLIFIERS: usize> Default
    for MultiSubnetTurnstileRouter<MAX_TURNSTILES, MAX_PENDING, MAX_NULLIFIERS>
{
    fn default() -> Self {
        Self::new()
    }
}

impl<const MAX_TURNSTILES: usize, const MAX_PENDING: usize, const MAX_NULLIFIERS: usize>
    MultiSubnetTurnstileRouter<MAX_TURNSTILES, MAX_PENDING, MAX_NULLIFIERS>
{
    /// Create a fresh multi-subnet router with L1 active (`l1_frozen == false`).
    pub const fn new() -> Self {
        Self {
            l1_frozen: false,
            turnstiles: [const { None }; MAX_TURNSTILES],
            count: 0,
        }
    }

    #[inline(always)]
    pub const fn is_l1_frozen(&self) -> bool {
        self.l1_frozen
    }

    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.count
    }

    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.count == 0
    }

    fn find_slot(&self, subnet_id: u32, asset_id: &AssetId) -> Option<usize> {
        let mut i = 0usize;
        while i < MAX_TURNSTILES {
            if let Some(t) = &self.turnstiles[i] {
                if t.subnet_id == subnet_id && ct_eq_32(&t.asset_id, asset_id) {
                    return Some(i);
                }
            }
            i += 1;
        }
        None
    }

    /// Register a new `(subnet_id, asset_id)` turnstile with maturity window `maturity_secs`.
    pub fn register_turnstile(
        &mut self,
        subnet_id: u32,
        asset_id: AssetId,
        maturity_secs: u64,
    ) -> Result<(), MultiAssetTurnstileError> {
        if self.find_slot(subnet_id, &asset_id).is_some() {
            return Err(MultiAssetTurnstileError::TurnstileAlreadyRegistered);
        }
        let mut free_slot = None;
        let mut i = 0usize;
        while i < MAX_TURNSTILES {
            if self.turnstiles[i].is_none() {
                free_slot = Some(i);
                break;
            }
            i += 1;
        }
        let idx = free_slot.ok_or(MultiAssetTurnstileError::TurnstileRegistryFull)?;
        self.turnstiles[idx] = Some(SubnetAssetTurnstile::new(subnet_id, asset_id, maturity_secs));
        self.count += 1;
        Ok(())
    }

    /// Borrow a registered `(subnet_id, asset_id)` turnstile immutably.
    pub fn get(
        &self,
        subnet_id: u32,
        asset_id: &AssetId,
    ) -> Option<&SubnetAssetTurnstile<MAX_PENDING, MAX_NULLIFIERS>> {
        let idx = self.find_slot(subnet_id, asset_id)?;
        self.turnstiles[idx].as_ref()
    }

    /// Borrow a registered `(subnet_id, asset_id)` turnstile mutably.
    pub fn get_mut(
        &mut self,
        subnet_id: u32,
        asset_id: &AssetId,
    ) -> Option<&mut SubnetAssetTurnstile<MAX_PENDING, MAX_NULLIFIERS>> {
        let idx = self.find_slot(subnet_id, asset_id)?;
        self.turnstiles[idx].as_mut()
    }

    /// Freeze ONLY turnstiles belonging to `subnet_id`.
    ///
    /// Guarantees `self.l1_frozen` and every turnstile with `other_subnet_id != subnet_id`
    /// remain completely untouched. Returns the number of frozen asset turnstiles for `subnet_id`.
    pub fn freeze_subnet(&mut self, subnet_id: u32) -> usize {
        let mut frozen_count = 0usize;
        let mut i = 0usize;
        while i < MAX_TURNSTILES {
            if let Some(t) = &mut self.turnstiles[i] {
                if t.subnet_id == subnet_id {
                    t.freeze_subnet();
                    frozen_count += 1;
                }
            }
            i += 1;
        }
        frozen_count
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_asset(tag: u8) -> AssetId {
        [tag; 32]
    }

    fn test_nullifier(seq: u64) -> TeleportNullifier {
        TeleportNullifier::derive(1, 7, &test_asset(0xAA), seq, &[0x11; 32], 100)
    }

    #[test]
    fn test_turnstile_deposit_maturity_and_containment() {
        let mut t = SubnetAssetTurnstile::<8, 16>::new(7, test_asset(0xAA), 3600);
        assert!(t.check_invariants());
        assert_eq!(t.deposit(0), Err(MultiAssetTurnstileError::ZeroAmount));
        assert_eq!(t.deposit(1_000), Ok(1_000));
        assert_eq!(t.escrowed_balance(), 1_000);
        assert_eq!(t.gross_deposited(), 1_000);
        assert_eq!(t.gross_withdrawn(), 0);
        assert!(t.check_invariants());

        let n1 = test_nullifier(1);
        let n2 = test_nullifier(2);

        // Overdraw on initiate is unconditionally rejected
        assert_eq!(
            t.initiate_exit(n1, 1_001, 10_000),
            Err(MultiAssetTurnstileError::TurnstileOverdraw)
        );
        assert!(t.check_invariants());

        // Valid initiate reserves 600
        let p1 = t.initiate_exit(n1, 600, 10_000).unwrap();
        assert_eq!(p1.ready_at_secs(), Some(13_600));
        assert!(!p1.is_mature(13_599));
        assert!(p1.is_mature(13_600));
        assert_eq!(t.pending_reserved(), 600);

        // Duplicate pending nullifier rejected
        assert_eq!(
            t.initiate_exit(n1, 100, 10_000),
            Err(MultiAssetTurnstileError::DuplicateNullifier)
        );

        // Second exit cannot over-reserve past escrowed_balance
        assert_eq!(
            t.initiate_exit(n2, 401, 10_000),
            Err(MultiAssetTurnstileError::TurnstileOverdraw)
        );

        // Premature finalization rejected at t = 13_599
        assert_eq!(
            t.finalize_exit(n1, 13_599),
            Err(MultiAssetTurnstileError::ExitNotMature {
                now_secs: 13_599,
                ready_at_secs: 13_600,
            })
        );
        assert_eq!(t.gross_withdrawn(), 0);
        assert_eq!(t.escrowed_balance(), 1_000);

        // Finalize at exact maturity boundary t = 13_600 succeeds
        assert_eq!(t.finalize_exit(n1, 13_600), Ok(600));
        assert_eq!(t.gross_withdrawn(), 600);
        assert_eq!(t.escrowed_balance(), 400);
        assert_eq!(t.pending_reserved(), 0);
        assert!(t.is_nullifier_spent(&n1));
        assert!(t.check_invariants());

        // Replaying spent nullifier fails on both finalize and initiate
        assert_eq!(
            t.finalize_exit(n1, 20_000),
            Err(MultiAssetTurnstileError::DuplicateNullifier)
        );
        assert_eq!(
            t.initiate_exit(n1, 100, 20_000),
            Err(MultiAssetTurnstileError::DuplicateNullifier)
        );
    }

    #[test]
    fn test_monotonic_refund_and_cancel_pending() {
        let mut t = SubnetAssetTurnstile::<8, 16>::new(3, NATIVE_VRNM_ASSET_ID, 600);
        t.deposit(500).unwrap();

        let n_exit = test_nullifier(10);
        let n_ref1 = test_nullifier(11);
        let n_ref2 = test_nullifier(12);

        // Reserve 300 in pending exit -> only 200 unreserved for refund
        t.initiate_exit(n_exit, 300, 1_000).unwrap();
        assert_eq!(
            t.record_refund(n_ref1, 201),
            Err(MultiAssetTurnstileError::TurnstileOverdraw)
        );
        assert_eq!(t.record_refund(n_ref1, 150), Ok(150));
        assert_eq!(t.cum_refunded(), 150);
        assert_eq!(t.gross_withdrawn(), 150);
        assert_eq!(t.escrowed_balance(), 350);
        assert!(t.check_invariants());

        // Duplicate refund nullifier rejected
        assert_eq!(
            t.record_refund(n_ref1, 10),
            Err(MultiAssetTurnstileError::DuplicateNullifier)
        );

        // Cancel pending exit burning its nullifier releases 300 back to unreserved escrow
        let cancelled = t.cancel_pending_exit(n_exit, true).unwrap();
        assert_eq!(cancelled.amount, 300);
        assert!(t.is_nullifier_spent(&n_exit));
        assert_eq!(t.pending_reserved(), 0);

        // Now refund remaining 350 succeeds and cum_refunded grows monotonically to 500
        assert_eq!(t.record_refund(n_ref2, 350), Ok(500));
        assert_eq!(t.cum_refunded(), 500);
        assert_eq!(t.gross_withdrawn(), 500);
        assert_eq!(t.escrowed_balance(), 0);
        assert!(t.check_invariants());
    }

    #[test]
    fn test_isolated_subnet_freeze_never_touches_l1_or_other_subnets() {
        let mut router = MultiSubnetTurnstileRouter::<4, 8, 16>::new();
        let asset_a = test_asset(1);
        let asset_b = test_asset(2);

        router.register_turnstile(10, asset_a, 60).unwrap();
        router.register_turnstile(10, asset_b, 60).unwrap();
        router.register_turnstile(20, asset_a, 60).unwrap();

        router.get_mut(10, &asset_a).unwrap().deposit(1_000).unwrap();
        router.get_mut(20, &asset_a).unwrap().deposit(2_000).unwrap();

        assert!(!router.is_l1_frozen());
        let frozen_cnt = router.freeze_subnet(10);
        assert_eq!(frozen_cnt, 2);

        // L1 stays active and subnet 20 stays completely active and untouched
        assert!(!router.is_l1_frozen());
        assert!(router.get(10, &asset_a).unwrap().is_frozen());
        assert!(router.get(10, &asset_b).unwrap().is_frozen());
        assert!(!router.get(20, &asset_a).unwrap().is_frozen());

        // Subnet 10 rejects new deposits while subnet 20 continues operating normally
        assert_eq!(
            router.get_mut(10, &asset_a).unwrap().deposit(100),
            Err(MultiAssetTurnstileError::SubnetFrozen(10))
        );
        assert_eq!(router.get_mut(20, &asset_a).unwrap().deposit(500), Ok(2_500));
    }

    #[test]
    fn test_asset_policy_flags_immutable_and_isolated() {
        assert_eq!(
            AssetPolicyFlags::from_bits(1 << 5),
            Err(MultiAssetTurnstileError::InvalidPolicyFlags(1 << 5))
        );

        let flags_a = AssetPolicyFlags::from_bits(
            AssetPolicyFlags::FIXED_CAP | AssetPolicyFlags::MINTABLE | AssetPolicyFlags::BURN_ENABLED,
        )
        .unwrap();
        let flags_b = AssetPolicyFlags::from_bits(
            AssetPolicyFlags::ALLOWLIST_ONLY | AssetPolicyFlags::PAUSABLE,
        )
        .unwrap();

        let mut reg = AssetPolicyRegistry::<4>::new();
        let a = test_asset(0xA1);
        let b = test_asset(0xB2);

        reg.register(a, flags_a, 1_000).unwrap();
        reg.register(b, flags_b, 500).unwrap();

        // Attempting to re-register asset `a` with different policy flags MUST fail
        assert_eq!(
            reg.register(a, flags_b, 999_999),
            Err(MultiAssetTurnstileError::AssetAlreadyRegistered)
        );
        assert_eq!(reg.get(&a).unwrap().flags(), flags_a);
        assert_eq!(reg.get(&a).unwrap().max_supply(), 1_000);

        // Mint and burn on `a` preserve invariants and leave `b` untouched
        reg.mint(&a, 600).unwrap();
        assert_eq!(
            reg.mint(&a, 401),
            Err(MultiAssetTurnstileError::FixedCapExceeded)
        );
        reg.burn(&a, 250).unwrap();
        let rec_a = reg.get(&a).unwrap();
        assert_eq!(rec_a.minted(), 600);
        assert_eq!(rec_a.burned(), 250);
        assert_eq!(rec_a.circulating(), 350);
        assert!(rec_a.check_invariants());

        let rec_b = reg.get(&b).unwrap();
        assert_eq!(rec_b.minted(), 0);
        assert_eq!(rec_b.burned(), 0);
        assert_eq!(rec_b.circulating(), 0);
        assert_eq!(reg.mint(&b, 1), Err(MultiAssetTurnstileError::MintDisabled));
        assert_eq!(reg.burn(&b, 1), Err(MultiAssetTurnstileError::BurnDisabled));
    }
}
