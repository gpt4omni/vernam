//! Per-`(SubnetId, AssetId)` gross `Delta_out` supply turnstile, `T_maturity` exit window,
//! monotonic `cum_refunded`, watermark-pruned `TeleportNullifier` deduplication + monotonic
//! sliding sequence bitmap, isolated per-subnet `DrainOnly` freeze recovery, and enforced
//! immutable `AssetPolicyFlags` (`#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation).
//!
//! Hard L1 containment invariants enforced on every state transition:
//! 1. `gross_withdrawn <= gross_deposited`
//! 2. `escrowed_balance == gross_deposited - gross_withdrawn`
//! 3. `pending_reserved <= escrowed_balance`
//! 4. `cum_refunded <= gross_withdrawn` and `cum_refunded` is strictly monotonic
//! 5. `spent_count + pending_count <= MAX_NULLIFIERS` and expired nullifiers past `retention_secs`
//!    are pruned behind the monotonic `min_accepted_secs` watermark (`F-02`)
//! 6. Any exit claim with `now_secs < initiated_secs + maturity_secs` is unconditionally rejected
//! 7. Freezing a subnet transitions ONLY that subnet to `TurnstileStatus::DrainOnly`, permanently
//!    blocking new deposits and exits while allowing L1-verified escape-hatch refunds up to
//!    `escrowed_balance` (`F-05`) and NEVER propagating to L1 or other subnets
//! 8. Once an `AssetId` is registered with `AssetPolicyFlags`, its policy flags are immutable,
//!    with `FIXED_CAP` initial supply, `PAUSABLE`, and `ALLOWLIST_ONLY` actively enforced (`F-04`).

use crate::keccak256::{Sha3_256, ct_eq_32};
use crate::ots_window::check_and_mark_ots_leaf;

/// Canonical 32-byte asset identifier (`[0u8; 32]` denotes native `VRNM`).
pub type AssetId = [u8; 32];

/// Canonical asset identifier for native L1 `VRNM`.
pub const NATIVE_VRNM_ASSET_ID: AssetId = [0u8; 32];

/// Default bounded capacity for concurrent pending exits per `(SubnetId, AssetId)` turnstile.
pub const DEFAULT_MAX_PENDING_EXITS: usize = 32;

/// Default bounded capacity for retained spent teleport nullifiers per `(SubnetId, AssetId)` turnstile.
pub const DEFAULT_MAX_TELEPORT_NULLIFIERS: usize = 128;

/// Default retention window (seconds) before spent nullifiers may be pruned behind `min_accepted_secs`.
pub const DEFAULT_NULLIFIER_RETENTION_SECS: u64 = 86_400;

/// Default bounded capacity for immutable asset policy records.
pub const DEFAULT_MAX_REGISTERED_ASSETS: usize = 32;

/// Default bounded capacity for per-asset `ALLOWLIST_ONLY` accounts (`F-04`).
pub const DEFAULT_MAX_ASSET_ALLOWLIST: usize = 16;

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
    /// Target subnet is locally frozen in `DrainOnly` mode (deposits/normal exits blocked; L1 active).
    SubnetFrozen(u32),
    /// Pending exit maturity window has not elapsed (`now_secs < ready_at_secs`).
    ExitNotMature {
        now_secs: u64,
        ready_at_secs: u64,
    },
    /// Exit initiation timestamp fell strictly behind the pruned monotonic watermark (`F-02`).
    ExpiredExitWindow {
        initiated_secs: u64,
        min_accepted_secs: u64,
    },
    /// Teleport nullifier was already spent or is already pending.
    DuplicateNullifier,
    /// Legacy unbound teleport nullifier (`issued_secs == None`) rejected on strict timestamped paths (`MED-A02`).
    UnboundNullifier,
    /// Timestamp-bound teleport nullifier does not match the presented exit/refund timestamp (`SLICE-A-01`).
    NullifierTimestampMismatch {
        bound_secs: u64,
        presented_secs: u64,
    },
    /// Attempted to mix incompatible hash-nullifier and sequenced anti-replay paths on one turnstile (`SLICE-A-01`).
    ReplayModeMismatch,
    /// Monotonic sliding sequence index was already spent, expired, or jumped past window width.
    DuplicateOrExpiredExitSeq,
    /// Requested pending exit was not found.
    PendingExitNotFound,
    /// Fixed-capacity pending exit table is full.
    PendingExitCapacityFull,
    /// Fixed-capacity retained nullifier table is currently saturated until pruning (`F-02`).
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
    /// Pausing is disabled by the asset's immutable [`AssetPolicyFlags`] (`F-04`).
    PauseDisabled,
    /// Asset is currently paused by asset-level governance (`F-04`).
    AssetPaused,
    /// Allowlist management is disabled because `ALLOWLIST_ONLY` was not set at creation (`F-04`).
    AllowlistDisabled,
    /// Fixed-capacity per-asset allowlist is full (`F-04`).
    AllowlistFull,
    /// Sender or recipient is not on the asset's allowlist (`F-04`).
    AllowlistRequired,
    /// Mint or initial supply would exceed the asset's immutable `max_supply` under `FIXED_CAP`.
    FixedCapExceeded,
    /// Burn or transfer exceeds current circulating supply of the asset.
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

/// Lifecycle state of a per-`(SubnetId, AssetId)` turnstile (`F-05`).
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TurnstileStatus {
    /// Normal active operation: deposits, exits, cancellations, and refunds permitted.
    Active = 0,
    /// Isolated subnet freeze escape hatch: deposits and normal exits permanently disabled,
    /// while pending cancellations and L1-verified `record_refund*` recovery up to
    /// `escrowed_balance` remain enabled without inflation.
    DrainOnly = 1,
}

/// Active anti-replay regime locked on a per-`(SubnetId, AssetId)` turnstile (`SLICE-A-01`).
///
/// Prevents cross-path double-spending of the same exit sequence across the hash-nullifier
/// and monotonic-sequence paths.
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TurnstileReplayMode {
    /// No exit or refund has locked the turnstile's anti-replay regime yet.
    Unset = 0,
    /// Hash-nullifier regime (`initiate_exit`/`finalize_exit`/`record_refund*`).
    /// Both `finalize_exit_sequenced` and `record_refund_sequenced` are permanently forbidden
    /// (including in `DrainOnly` and saturated states) to prevent cross-path namespace mixing
    /// (`SLICE-A-01`, `LOW-A01`).
    HashNullifier = 1,
    /// Monotonic sliding-sequence regime (`finalize_exit_sequenced`/`record_refund_sequenced`).
    /// Hash-nullifier exit and refund paths are permanently forbidden.
    Sequenced = 2,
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

/// Registered multi-asset ledger record with immutable `flags` and `max_supply`,
/// active `PAUSABLE` pause state, and bounded `ALLOWLIST_ONLY` membership (`F-04`).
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
    paused: bool,
    allowlist: [[u8; 32]; DEFAULT_MAX_ASSET_ALLOWLIST],
    allowlist_len: usize,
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

    #[inline(always)]
    pub const fn is_paused(&self) -> bool {
        self.paused
    }

    #[inline(always)]
    pub const fn allowlist_len(&self) -> usize {
        self.allowlist_len
    }

    /// Check whether `account` is present on this asset's allowlist.
    pub fn is_allowlisted(&self, account: &[u8; 32]) -> bool {
        let mut i = 0usize;
        while i < self.allowlist_len {
            if ct_eq_32(&self.allowlist[i], account) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Check exact supply conservation (`circulating + burned == minted`), cap bound,
    /// and pause/allowlist flag coherence.
    #[inline]
    pub const fn check_invariants(&self) -> bool {
        let cap_ok = !self.flags.is_fixed_cap() || self.minted <= self.max_supply;
        let pause_ok = !self.paused || self.flags.is_pausable();
        let al_ok = self.allowlist_len <= DEFAULT_MAX_ASSET_ALLOWLIST
            && (self.allowlist_len == 0 || self.flags.is_allowlist_only());
        match self.circulating.checked_add(self.burned) {
            Some(total) => total == self.minted && cap_ok && pause_ok && al_ok,
            None => false,
        }
    }

    fn set_paused(&mut self, paused: bool) -> Result<(), MultiAssetTurnstileError> {
        if !self.flags.is_pausable() {
            return Err(MultiAssetTurnstileError::PauseDisabled);
        }
        self.paused = paused;
        Ok(())
    }

    fn allowlist_add(&mut self, account: [u8; 32]) -> Result<(), MultiAssetTurnstileError> {
        if !self.flags.is_allowlist_only() {
            return Err(MultiAssetTurnstileError::AllowlistDisabled);
        }
        if self.is_allowlisted(&account) {
            return Ok(());
        }
        if self.allowlist_len >= DEFAULT_MAX_ASSET_ALLOWLIST {
            return Err(MultiAssetTurnstileError::AllowlistFull);
        }
        // Maintain canonical ascending lexicographical order (zero-alloc insertion, `MED-A01`).
        let mut pos = self.allowlist_len;
        while pos > 0 && self.allowlist[pos - 1] > account {
            self.allowlist[pos] = self.allowlist[pos - 1];
            pos -= 1;
        }
        self.allowlist[pos] = account;
        self.allowlist_len += 1;
        Ok(())
    }

    fn allowlist_remove(&mut self, account: &[u8; 32]) -> Result<(), MultiAssetTurnstileError> {
        if !self.flags.is_allowlist_only() {
            return Err(MultiAssetTurnstileError::AllowlistDisabled);
        }
        let mut i = 0usize;
        while i < self.allowlist_len {
            if ct_eq_32(&self.allowlist[i], account) {
                // Shift-remove preserves canonical ascending order (`MED-A01`).
                let last = self.allowlist_len - 1;
                let mut j = i;
                while j < last {
                    self.allowlist[j] = self.allowlist[j + 1];
                    j += 1;
                }
                self.allowlist[last] = [0u8; 32];
                self.allowlist_len = last;
                return Ok(());
            }
            i += 1;
        }
        Ok(())
    }

    fn authorize_transfer(
        &self,
        sender: &[u8; 32],
        recipient: &[u8; 32],
        amount: u64,
    ) -> Result<(), MultiAssetTurnstileError> {
        if amount == 0 {
            return Err(MultiAssetTurnstileError::ZeroAmount);
        }
        if self.paused {
            return Err(MultiAssetTurnstileError::AssetPaused);
        }
        if self.flags.is_allowlist_only()
            && (!self.is_allowlisted(sender) || !self.is_allowlisted(recipient))
        {
            return Err(MultiAssetTurnstileError::AllowlistRequired);
        }
        if amount > self.circulating {
            return Err(MultiAssetTurnstileError::InsufficientCirculatingSupply);
        }
        Ok(())
    }

    fn mint(
        &mut self,
        recipient: Option<&[u8; 32]>,
        amount: u64,
    ) -> Result<(), MultiAssetTurnstileError> {
        if amount == 0 {
            return Err(MultiAssetTurnstileError::ZeroAmount);
        }
        if self.paused {
            return Err(MultiAssetTurnstileError::AssetPaused);
        }
        if !self.flags.is_mintable() {
            return Err(MultiAssetTurnstileError::MintDisabled);
        }
        if self.flags.is_allowlist_only() {
            match recipient {
                Some(dst) if self.is_allowlisted(dst) => {}
                _ => return Err(MultiAssetTurnstileError::AllowlistRequired),
            }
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
        if self.paused {
            return Err(MultiAssetTurnstileError::AssetPaused);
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

/// Fixed-capacity, zero-allocation registry enforcing asset policy immutability after creation,
/// active `PAUSABLE` / `ALLOWLIST_ONLY` enforcement, and strict per-asset supply isolation.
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

    /// Register a new asset with immutable [`AssetPolicyFlags`], `max_supply`, and
    /// creation-time `initial_supply` (`F-04`).
    ///
    /// - Enforces `initial_supply <= max_supply` whenever `FIXED_CAP` is set, allowing
    ///   non-mintable fixed-supply genesis assets (`FIXED_CAP` without `MINTABLE`) to carry
    ///   non-zero circulating supply while rejecting all subsequent `mint()` calls.
    /// - Re-registering an existing `asset_id` is unconditionally rejected so policy flags can
    ///   never be mutated after creation.
    pub fn register(
        &mut self,
        asset_id: AssetId,
        flags: AssetPolicyFlags,
        max_supply: u64,
        initial_supply: u64,
    ) -> Result<&ImmutableAssetRecord, MultiAssetTurnstileError> {
        if self.find_index(&asset_id).is_some() {
            return Err(MultiAssetTurnstileError::AssetAlreadyRegistered);
        }
        if flags.is_fixed_cap() && initial_supply > max_supply {
            return Err(MultiAssetTurnstileError::FixedCapExceeded);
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
            minted: initial_supply,
            burned: 0,
            circulating: initial_supply,
            paused: false,
            allowlist: [[0u8; 32]; DEFAULT_MAX_ASSET_ALLOWLIST],
            allowlist_len: 0,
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

    /// Pause or unpause `asset_id` (requires `PAUSABLE` flag set at creation; never pauses L1).
    pub fn set_paused(
        &mut self,
        asset_id: &AssetId,
        paused: bool,
    ) -> Result<(), MultiAssetTurnstileError> {
        let idx = self
            .find_index(asset_id)
            .ok_or(MultiAssetTurnstileError::AssetNotFound)?;
        let rec = self.entries[idx]
            .as_mut()
            .ok_or(MultiAssetTurnstileError::AssetNotFound)?;
        rec.set_paused(paused)
    }

    /// Add `account` to `asset_id`'s allowlist (requires `ALLOWLIST_ONLY` flag set at creation).
    pub fn allowlist_add(
        &mut self,
        asset_id: &AssetId,
        account: [u8; 32],
    ) -> Result<(), MultiAssetTurnstileError> {
        let idx = self
            .find_index(asset_id)
            .ok_or(MultiAssetTurnstileError::AssetNotFound)?;
        let rec = self.entries[idx]
            .as_mut()
            .ok_or(MultiAssetTurnstileError::AssetNotFound)?;
        rec.allowlist_add(account)
    }

    /// Remove `account` from `asset_id`'s allowlist (requires `ALLOWLIST_ONLY` flag).
    pub fn allowlist_remove(
        &mut self,
        asset_id: &AssetId,
        account: &[u8; 32],
    ) -> Result<(), MultiAssetTurnstileError> {
        let idx = self
            .find_index(asset_id)
            .ok_or(MultiAssetTurnstileError::AssetNotFound)?;
        let rec = self.entries[idx]
            .as_mut()
            .ok_or(MultiAssetTurnstileError::AssetNotFound)?;
        rec.allowlist_remove(account)
    }

    /// Query allowlist membership for `(asset_id, account)`.
    pub fn is_allowlisted(
        &self,
        asset_id: &AssetId,
        account: &[u8; 32],
    ) -> Result<bool, MultiAssetTurnstileError> {
        let rec = self
            .get(asset_id)
            .ok_or(MultiAssetTurnstileError::AssetNotFound)?;
        Ok(rec.is_allowlisted(account))
    }

    /// Authorize an asset transfer `(sender -> recipient, amount)`, actively enforcing
    /// `PAUSABLE`, `ALLOWLIST_ONLY`, non-zero amount, and circulating supply bounds (`F-04`).
    pub fn authorize_transfer(
        &self,
        asset_id: &AssetId,
        sender: &[u8; 32],
        recipient: &[u8; 32],
        amount: u64,
    ) -> Result<(), MultiAssetTurnstileError> {
        let rec = self
            .get(asset_id)
            .ok_or(MultiAssetTurnstileError::AssetNotFound)?;
        rec.authorize_transfer(sender, recipient, amount)
    }

    /// Mint `amount` units of `asset_id` to `recipient`, enforcing `PAUSABLE`, `MINTABLE`,
    /// `ALLOWLIST_ONLY`, and `FIXED_CAP` in exact parity with Lean `SovereignModular.lean`.
    pub fn mint_to(
        &mut self,
        asset_id: &AssetId,
        recipient: &[u8; 32],
        amount: u64,
    ) -> Result<(), MultiAssetTurnstileError> {
        let idx = self
            .find_index(asset_id)
            .ok_or(MultiAssetTurnstileError::AssetNotFound)?;
        let rec = self.entries[idx]
            .as_mut()
            .ok_or(MultiAssetTurnstileError::AssetNotFound)?;
        rec.mint(Some(recipient), amount)
    }

    /// Mint `amount` units of `asset_id` without a recipient, preserving conservation and
    /// leaving all other assets untouched.
    ///
    /// Fails closed with [`MultiAssetTurnstileError::AllowlistRequired`] whenever the asset
    /// has `ALLOWLIST_ONLY` set (callers MUST use [`Self::mint_to`] with an allowlisted
    /// recipient) (`SLICE-A-05`).
    pub fn mint(&mut self, asset_id: &AssetId, amount: u64) -> Result<(), MultiAssetTurnstileError> {
        let idx = self
            .find_index(asset_id)
            .ok_or(MultiAssetTurnstileError::AssetNotFound)?;
        let rec = self.entries[idx]
            .as_mut()
            .ok_or(MultiAssetTurnstileError::AssetNotFound)?;
        rec.mint(None, amount)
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

    /// Verify conservation and flag coherence across every registered asset.
    pub fn check_all_invariants(&self) -> bool {
        let mut i = 0usize;
        let mut seen = 0usize;
        while i < MAX_ASSETS {
            if let Some(rec) = &self.entries[i] {
                if !rec.check_invariants() {
                    return false;
                }
                seen += 1;
            }
            i += 1;
        }
        seen == self.count
    }

    /// Canonical SHA3-256 commitment root over all registered asset policy records (`MED-A01`).
    ///
    /// Performs zero-allocation `#![no_std]` insertion-sorts of occupied `entries` by `asset_id`
    /// and of each record's `allowlist` lexicographically so `state_root()` is 100% independent
    /// of asset registration order and allowlist add/remove history.
    pub fn state_root(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-ASSET-POLICY-REGISTRY-V6");
        h.update(&(self.count as u64).to_le_bytes());

        // Collect and insertion-sort occupied entry slots by `asset_id` ascending.
        let mut e_indices = [0usize; MAX_ASSETS];
        let mut e_len = 0usize;
        let mut i = 0usize;
        while i < MAX_ASSETS {
            if self.entries[i].is_some() {
                e_indices[e_len] = i;
                e_len += 1;
            }
            i += 1;
        }
        let mut ea = 1usize;
        while ea < e_len {
            let key_idx = e_indices[ea];
            let mut eb = ea;
            while eb > 0 {
                let prev_idx = e_indices[eb - 1];
                let swap = match (&self.entries[prev_idx], &self.entries[key_idx]) {
                    (Some(prev), Some(curr)) => prev.asset_id > curr.asset_id,
                    _ => false,
                };
                if !swap {
                    break;
                }
                e_indices[eb] = prev_idx;
                eb -= 1;
            }
            e_indices[eb] = key_idx;
            ea += 1;
        }

        let mut ei = 0usize;
        while ei < e_len {
            if let Some(rec) = &self.entries[e_indices[ei]] {
                h.update(&rec.asset_id);
                h.update(&rec.flags.bits().to_le_bytes());
                h.update(&rec.max_supply.to_le_bytes());
                h.update(&rec.minted.to_le_bytes());
                h.update(&rec.burned.to_le_bytes());
                h.update(&rec.circulating.to_le_bytes());
                h.update(&[u8::from(rec.paused)]);
                h.update(&(rec.allowlist_len as u32).to_le_bytes());

                // Defense-in-depth canonical insertion-sort of `allowlist[0..allowlist_len]`.
                let al_len = if rec.allowlist_len <= DEFAULT_MAX_ASSET_ALLOWLIST {
                    rec.allowlist_len
                } else {
                    DEFAULT_MAX_ASSET_ALLOWLIST
                };
                let mut a_indices = [0usize; DEFAULT_MAX_ASSET_ALLOWLIST];
                let mut ai = 0usize;
                while ai < al_len {
                    a_indices[ai] = ai;
                    ai += 1;
                }
                let mut aa = 1usize;
                while aa < al_len {
                    let key_idx = a_indices[aa];
                    let mut ab = aa;
                    while ab > 0 {
                        let prev_idx = a_indices[ab - 1];
                        if rec.allowlist[prev_idx] <= rec.allowlist[key_idx] {
                            break;
                        }
                        a_indices[ab] = prev_idx;
                        ab -= 1;
                    }
                    a_indices[ab] = key_idx;
                    aa += 1;
                }
                let mut ak = 0usize;
                while ak < al_len {
                    h.update(&rec.allowlist[a_indices[ak]]);
                    ak += 1;
                }
            }
            ei += 1;
        }
        h.finalize()
    }
}

/// Unique 32-byte anti-replay nullifier for cross-subnet teleport exits and refunds,
/// carrying optional cryptographic timestamp binding (`issued_secs`) so watermark pruning
/// can NEVER enable cross-prune replay (`SLICE-A-01`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TeleportNullifier {
    digest: [u8; 32],
    issued_secs: Option<u64>,
}

impl TeleportNullifier {
    /// Deterministically derive a timestamp-bound [`TeleportNullifier`] using `SHA3-256`
    /// that cryptographically commits to `initiated_secs` (`SLICE-A-01`).
    ///
    /// Recommended for all watermark-pruned `SubnetAssetTurnstile` exits. Because `issued_secs`
    /// is bound inside the hash preimage AND retained on the type, an evicted nullifier can
    /// NEVER be replayed with a fresh `initiated_secs' >= min_accepted_secs`.
    pub fn derive_timestamped(
        chain_id: u64,
        subnet_id: u32,
        asset_id: &AssetId,
        exit_seq: u64,
        recipient: &[u8; 32],
        amount: u64,
        initiated_secs: u64,
    ) -> Self {
        let mut hasher = Sha3_256::new();
        hasher.update(b"VRNM-TELEPORT-NULLIFIER-V6-TS");
        hasher.update(&chain_id.to_le_bytes());
        hasher.update(&subnet_id.to_le_bytes());
        hasher.update(asset_id);
        hasher.update(&exit_seq.to_le_bytes());
        hasher.update(recipient);
        hasher.update(&amount.to_le_bytes());
        hasher.update(&initiated_secs.to_le_bytes());
        Self {
            digest: hasher.finalize(),
            issued_secs: Some(initiated_secs),
        }
    }

    /// Deterministically derive a domain-separated, timestamp-bound refund [`TeleportNullifier`]
    /// using `SHA3-256` that cryptographically commits to `refund_secs` (`SLICE-A-01`).
    pub fn derive_refund_timestamped(
        chain_id: u64,
        subnet_id: u32,
        asset_id: &AssetId,
        refund_seq: u64,
        recipient: &[u8; 32],
        amount: u64,
        refund_secs: u64,
    ) -> Self {
        let mut hasher = Sha3_256::new();
        hasher.update(b"VRNM-TELEPORT-REFUND-V6-TS");
        hasher.update(&chain_id.to_le_bytes());
        hasher.update(&subnet_id.to_le_bytes());
        hasher.update(asset_id);
        hasher.update(&refund_seq.to_le_bytes());
        hasher.update(recipient);
        hasher.update(&amount.to_le_bytes());
        hasher.update(&refund_secs.to_le_bytes());
        Self {
            digest: hasher.finalize(),
            issued_secs: Some(refund_secs),
        }
    }

    /// Bind an explicit `issued_secs` timestamp into an existing nullifier digest using
    /// `SHA3-256`, producing a prunable timestamp-bound [`TeleportNullifier`] (`SLICE-A-01`).
    pub fn bind_timestamp(&self, issued_secs: u64) -> Self {
        let mut hasher = Sha3_256::new();
        hasher.update(b"VRNM-TELEPORT-NULLIFIER-V6-BIND-TS");
        hasher.update(&self.digest);
        hasher.update(&issued_secs.to_le_bytes());
        Self {
            digest: hasher.finalize(),
            issued_secs: Some(issued_secs),
        }
    }

    /// Deterministically derive a legacy unbound [`TeleportNullifier`] using `SHA3-256`.
    ///
    /// Preserved for callers that maintain an external permanent replay bitmap or per-channel
    /// settlement ledger (such as `vernam-subnet-kit`). Inside [`SubnetAssetTurnstile`]:
    /// - `initiate_exit` automatically binds `issued_secs = Some(initiated_secs)` on the stored
    ///   entry so NO un-evictable `None` entry can ever permanently wedge `spent_nullifiers`
    ///   (`MED-A02`, 1:1 parity with Lean 4 Theorem 8).
    /// - `initiate_exit_timestamped`, `record_refund`, and `record_refund_at` strictly require
    ///   a pre-bound nullifier (`issued_secs == Some(_)`) and reject `None` with
    ///   [`MultiAssetTurnstileError::UnboundNullifier`].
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
        Self {
            digest: hasher.finalize(),
            issued_secs: None,
        }
    }

    #[inline(always)]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.digest
    }

    /// Cryptographically bound issuance timestamp, if derived via a timestamped constructor.
    #[inline(always)]
    pub const fn issued_secs(&self) -> Option<u64> {
        self.issued_secs
    }

    #[inline]
    pub fn ct_eq(&self, other: &Self) -> bool {
        ct_eq_32(&self.digest, &other.digest) && self.issued_secs == other.issued_secs
    }
}

/// Timestamped spent nullifier record supporting monotonic watermark pruning past `retention_secs` (`F-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SpentNullifierEntry {
    pub nullifier: TeleportNullifier,
    pub recorded_secs: u64,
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
/// - `spent_count + pending_count <= MAX_NULLIFIERS` with monotonic `min_accepted_secs`
///   watermark pruning past `retention_secs` AND unbounded 64-bit sliding sequence bitmap
///   (`exit_seq_hwm`, `exit_seq_window`) so dust exits can NEVER brick escrow (`F-02`)
/// - `PendingExit` maturity check (`now_secs >= initiated_secs + maturity_secs`)
/// - Isolated per-subnet `TurnstileStatus::DrainOnly` freeze allowing L1-verified escape-hatch
///   refunds while permanently blocking new deposits/normal exits and never touching L1 (`F-05`).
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
    retention_secs: u64,
    min_accepted_secs: u64,
    status: TurnstileStatus,
    replay_mode: TurnstileReplayMode,
    pending_exits: [Option<PendingExit>; MAX_PENDING],
    pending_count: usize,
    pending_reserved: u64,
    spent_nullifiers: [Option<SpentNullifierEntry>; MAX_NULLIFIERS],
    spent_count: usize,
    exit_seq_hwm: u64,
    exit_seq_window: u64,
}

impl<const MAX_PENDING: usize, const MAX_NULLIFIERS: usize>
    SubnetAssetTurnstile<MAX_PENDING, MAX_NULLIFIERS>
{
    /// Create a fresh, active `(subnet_id, asset_id)` turnstile with configured `maturity_secs`
    /// and default nullifier retention window (`max(DEFAULT_NULLIFIER_RETENTION_SECS, 2 * maturity_secs)`).
    pub const fn new(subnet_id: u32, asset_id: AssetId, maturity_secs: u64) -> Self {
        let doubled = maturity_secs.saturating_mul(2);
        let retention_secs = if doubled > DEFAULT_NULLIFIER_RETENTION_SECS {
            doubled
        } else {
            DEFAULT_NULLIFIER_RETENTION_SECS
        };
        Self::new_with_retention(subnet_id, asset_id, maturity_secs, retention_secs)
    }

    /// Create a fresh, active `(subnet_id, asset_id)` turnstile with explicit `maturity_secs`
    /// and `retention_secs` nullifier pruning window (`F-02`, `SLICE-A-01`).
    ///
    /// Enforces `effective_retention >= maturity_secs.saturating_add(1)` so matured exits
    /// always retain strictly positive post-finalization protection above `min_accepted_secs`.
    pub const fn new_with_retention(
        subnet_id: u32,
        asset_id: AssetId,
        maturity_secs: u64,
        retention_secs: u64,
    ) -> Self {
        let min_retention = maturity_secs.saturating_add(1);
        let effective_retention = if retention_secs < min_retention {
            min_retention
        } else {
            retention_secs
        };
        Self {
            subnet_id,
            asset_id,
            escrowed_balance: 0,
            gross_deposited: 0,
            gross_withdrawn: 0,
            cum_refunded: 0,
            maturity_secs,
            retention_secs: effective_retention,
            min_accepted_secs: 0,
            status: TurnstileStatus::Active,
            replay_mode: TurnstileReplayMode::Unset,
            pending_exits: [None; MAX_PENDING],
            pending_count: 0,
            pending_reserved: 0,
            spent_nullifiers: [None; MAX_NULLIFIERS],
            spent_count: 0,
            exit_seq_hwm: 0,
            exit_seq_window: 0,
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
    pub const fn retention_secs(&self) -> u64 {
        self.retention_secs
    }

    #[inline(always)]
    pub const fn min_accepted_secs(&self) -> u64 {
        self.min_accepted_secs
    }

    #[inline(always)]
    pub const fn status(&self) -> TurnstileStatus {
        self.status
    }

    #[inline(always)]
    pub const fn replay_mode(&self) -> TurnstileReplayMode {
        self.replay_mode
    }

    #[inline(always)]
    pub const fn is_frozen(&self) -> bool {
        matches!(self.status, TurnstileStatus::DrainOnly)
    }

    #[inline(always)]
    pub const fn is_drain_only(&self) -> bool {
        matches!(self.status, TurnstileStatus::DrainOnly)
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

    #[inline(always)]
    pub const fn exit_seq_hwm(&self) -> u64 {
        self.exit_seq_hwm
    }

    #[inline(always)]
    pub const fn exit_seq_window(&self) -> u64 {
        self.exit_seq_window
    }

    /// Verify all core containment, bounded-capacity, timestamp-binding, and sliding-window
    /// invariants in exact parity with Lean `SubnetAssetTurnstile.Valid` (`MED-A02`).
    #[inline]
    pub const fn check_invariants(&self) -> bool {
        let seq_win_ok = (self.exit_seq_window == 0 && self.exit_seq_hwm == 0)
            || (self.exit_seq_window != 0 && (self.exit_seq_window & 1) == 1);
        let retention_ok = self.retention_secs > self.maturity_secs || self.maturity_secs == u64::MAX;
        if !(self.gross_withdrawn <= self.gross_deposited
            && self.escrowed_balance == self.gross_deposited - self.gross_withdrawn
            && self.pending_reserved <= self.escrowed_balance
            && self.cum_refunded <= self.gross_withdrawn
            && self.spent_count + self.pending_count <= MAX_NULLIFIERS
            && self.pending_count <= MAX_PENDING
            && seq_win_ok
            && retention_ok)
        {
            return false;
        }
        // Every pending exit must carry a bound timestamp equal to `initiated_secs`.
        let mut pi = 0usize;
        let mut p_seen = 0usize;
        let mut p_sum = 0u64;
        while pi < MAX_PENDING {
            if let Some(p) = self.pending_exits[pi] {
                match p.nullifier.issued_secs() {
                    Some(ts) if ts == p.initiated_secs => {}
                    _ => return false,
                }
                match p_sum.checked_add(p.amount) {
                    Some(next) => p_sum = next,
                    None => return false,
                }
                p_seen += 1;
            }
            pi += 1;
        }
        if p_seen != self.pending_count || p_sum != self.pending_reserved {
            return false;
        }
        // Every spent nullifier must carry a bound timestamp `<= recorded_secs` and
        // `recorded_secs >= min_accepted_secs` (guaranteeing 100% watermark evictability).
        let mut si = 0usize;
        let mut s_seen = 0usize;
        while si < MAX_NULLIFIERS {
            if let Some(e) = self.spent_nullifiers[si] {
                if e.recorded_secs < self.min_accepted_secs {
                    return false;
                }
                match e.nullifier.issued_secs() {
                    Some(ts) if ts <= e.recorded_secs => {}
                    _ => return false,
                }
                s_seen += 1;
            }
            si += 1;
        }
        s_seen == self.spent_count
    }

    /// Check whether `nullifier` has already been spent (retained in the active window).
    pub fn is_nullifier_spent(&self, nullifier: &TeleportNullifier) -> bool {
        let mut i = 0usize;
        while i < MAX_NULLIFIERS {
            if let Some(spent) = &self.spent_nullifiers[i] {
                if ct_eq_32(spent.nullifier.as_bytes(), nullifier.as_bytes()) {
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
                if ct_eq_32(p.nullifier.as_bytes(), nullifier.as_bytes()) {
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

    /// Compute the effective monotonic watermark `min_accepted_secs` if pruned at `now_secs`
    /// WITHOUT mutating `self` (`SLICE-A-02`).
    #[inline]
    const fn projected_min_accepted_secs(&self, now_secs: u64) -> u64 {
        let cutoff = now_secs.saturating_sub(self.retention_secs);
        if cutoff > self.min_accepted_secs {
            cutoff
        } else {
            self.min_accepted_secs
        }
    }

    /// Determine whether a spent nullifier entry is safely evictable at `new_min_accepted_secs`.
    ///
    /// Every stored entry carries a bound timestamp (`issued_secs == Some(bound_ts)` with
    /// `bound_ts <= recorded_secs`, enforced by `initiate_exit` and `record_refund_inner` per
    /// `MED-A02`) and is evicted once both `recorded_secs` and `bound_ts` fall strictly below
    /// `new_min_accepted_secs`.
    #[inline]
    const fn is_entry_evictable_at(
        entry: &SpentNullifierEntry,
        new_min_accepted_secs: u64,
    ) -> bool {
        if entry.recorded_secs >= new_min_accepted_secs {
            return false;
        }
        match entry.nullifier.issued_secs() {
            Some(bound_ts) => bound_ts < new_min_accepted_secs,
            None => false,
        }
    }

    /// Count retained spent nullifiers after a hypothetical prune at `now_secs` without mutating
    /// `self` (`SLICE-A-02`).
    fn projected_spent_count_at(&self, now_secs: u64) -> usize {
        let new_min = self.projected_min_accepted_secs(now_secs);
        if new_min <= self.min_accepted_secs {
            return self.spent_count;
        }
        let mut remaining = 0usize;
        let mut i = 0usize;
        while i < MAX_NULLIFIERS {
            if let Some(entry) = &self.spent_nullifiers[i] {
                if !Self::is_entry_evictable_at(entry, new_min) {
                    remaining += 1;
                }
            }
            i += 1;
        }
        remaining
    }

    /// Check whether `nullifier` would remain spent after a hypothetical prune at `now_secs`
    /// without mutating `self` (`SLICE-A-02`).
    fn is_nullifier_spent_after_prune(
        &self,
        nullifier: &TeleportNullifier,
        now_secs: u64,
    ) -> bool {
        let new_min = self.projected_min_accepted_secs(now_secs);
        let mut i = 0usize;
        while i < MAX_NULLIFIERS {
            if let Some(entry) = &self.spent_nullifiers[i] {
                let evicted = new_min > self.min_accepted_secs
                    && Self::is_entry_evictable_at(entry, new_min);
                if !evicted && ct_eq_32(entry.nullifier.as_bytes(), nullifier.as_bytes()) {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// Monotonically advance `min_accepted_secs` to `now_secs.saturating_sub(retention_secs)`
    /// and evict all spent nullifiers strictly older than `min_accepted_secs` (`F-02`,
    /// `SLICE-A-01`, `MED-A02`).
    ///
    /// Guarantees (in 1:1 parity with Lean 4 Theorem 8):
    /// - Because every stored entry is timestamp-bound (`issued_secs == Some(ts)` with
    ///   `ts <= recorded_secs`), dust exits can NEVER permanently wedge `spent_nullifiers`:
    ///   once `now_secs` advances past `retention_secs` beyond all entries, 100% are evicted.
    /// - Any replay of an evicted timestamp-bound nullifier fails either `ExpiredExitWindow`
    ///   (with its original `issued_secs < min_accepted_secs`) or `NullifierTimestampMismatch`
    ///   (with any forged newer timestamp).
    pub fn prune_expired_nullifiers(&mut self, now_secs: u64) -> usize {
        let cutoff = now_secs.saturating_sub(self.retention_secs);
        if cutoff <= self.min_accepted_secs {
            return 0;
        }
        self.min_accepted_secs = cutoff;
        let mut pruned = 0usize;
        let mut i = 0usize;
        while i < MAX_NULLIFIERS {
            if let Some(entry) = self.spent_nullifiers[i] {
                if Self::is_entry_evictable_at(&entry, self.min_accepted_secs) {
                    self.spent_nullifiers[i] = None;
                    self.spent_count -= 1;
                    pruned += 1;
                }
            }
            i += 1;
        }
        pruned
    }

    /// Transition ONLY this subnet's turnstile irreversibly to [`TurnstileStatus::DrainOnly`] (`F-05`).
    ///
    /// Permanently disables `deposit`, `initiate_exit`, and normal `finalize_exit`, while
    /// keeping `cancel_pending_exit` and L1-verified `record_refund*` recovery active so honest
    /// users' escrowed funds are never permanently stranded. Isolated by construction: cannot
    /// touch L1 or any other subnet.
    #[inline]
    pub const fn freeze_subnet(&mut self) {
        self.status = TurnstileStatus::DrainOnly;
    }

    /// Lock `amount` of `asset_id` into L1 escrow for `subnet_id`.
    ///
    /// Rejects deposits if the turnstile is frozen (`DrainOnly`) or if the retained nullifier
    /// table has zero remaining unreserved exit slots (`spent_count + pending_count >= MAX_NULLIFIERS`),
    /// preventing funds from ever entering a saturated escrow (`F-02`).
    pub fn deposit(&mut self, amount: u64) -> Result<u64, MultiAssetTurnstileError> {
        if self.is_frozen() {
            return Err(MultiAssetTurnstileError::SubnetFrozen(self.subnet_id));
        }
        if amount == 0 {
            return Err(MultiAssetTurnstileError::ZeroAmount);
        }
        if self.spent_count.saturating_add(self.pending_count) >= MAX_NULLIFIERS {
            return Err(MultiAssetTurnstileError::NullifierTableFull);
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

    /// Validate deposit preconditions first, then prune expired nullifiers at `now_secs` and
    /// lock `amount` into L1 escrow (`F-02`, `SLICE-A-02`).
    ///
    /// Strictly transactional: any failing call leaves `self` (including `min_accepted_secs`
    /// and `spent_nullifiers`) completely unmodified.
    pub fn deposit_at(
        &mut self,
        amount: u64,
        now_secs: u64,
    ) -> Result<u64, MultiAssetTurnstileError> {
        if self.is_frozen() {
            return Err(MultiAssetTurnstileError::SubnetFrozen(self.subnet_id));
        }
        if amount == 0 {
            return Err(MultiAssetTurnstileError::ZeroAmount);
        }
        if now_secs < self.min_accepted_secs {
            return Err(MultiAssetTurnstileError::ExpiredExitWindow {
                initiated_secs: now_secs,
                min_accepted_secs: self.min_accepted_secs,
            });
        }
        let proj_spent = self.projected_spent_count_at(now_secs);
        if proj_spent.saturating_add(self.pending_count) >= MAX_NULLIFIERS {
            return Err(MultiAssetTurnstileError::NullifierTableFull);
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

        // All preconditions verified: infallible commit phase.
        let _ = self.prune_expired_nullifiers(now_secs);
        self.gross_deposited = new_gross_deposited;
        self.escrowed_balance = new_escrowed;
        Ok(self.escrowed_balance)
    }

    /// Queue a [`PendingExit`] strictly requiring a pre-bound timestamped [`TeleportNullifier`]
    /// (`issued_secs == Some(initiated_secs)`) (`MED-A02`).
    ///
    /// Rejects legacy unbound nullifiers (`issued_secs == None`) with
    /// [`MultiAssetTurnstileError::UnboundNullifier`].
    pub fn initiate_exit_timestamped(
        &mut self,
        nullifier: TeleportNullifier,
        amount: u64,
        initiated_secs: u64,
    ) -> Result<PendingExit, MultiAssetTurnstileError> {
        if nullifier.issued_secs().is_none() {
            return Err(MultiAssetTurnstileError::UnboundNullifier);
        }
        self.initiate_exit(nullifier, amount, initiated_secs)
    }

    /// Queue a [`PendingExit`] subject to `T_maturity` challenge window, timestamp-bound
    /// nullifier authentication, monotonic watermark floor, reserved nullifier-slot budget,
    /// escrow reservation, and strict [`TeleportNullifier`] deduplication (`F-02`, `SLICE-A-01`,
    /// `SLICE-A-02`, `MED-A02`).
    ///
    /// Legacy callers passing an unbound [`TeleportNullifier::derive`] (`issued_secs == None`)
    /// have `issued_secs` bound to `Some(initiated_secs)` on the stored entry so no un-evictable
    /// `None` entry can ever permanently wedge `spent_nullifiers` (1:1 parity with Lean Theorem 8).
    /// Strictly transactional: any failing call leaves `self` completely unmodified.
    pub fn initiate_exit(
        &mut self,
        nullifier: TeleportNullifier,
        amount: u64,
        initiated_secs: u64,
    ) -> Result<PendingExit, MultiAssetTurnstileError> {
        if self.is_frozen() {
            return Err(MultiAssetTurnstileError::SubnetFrozen(self.subnet_id));
        }
        if self.replay_mode == TurnstileReplayMode::Sequenced {
            return Err(MultiAssetTurnstileError::ReplayModeMismatch);
        }
        if amount == 0 {
            return Err(MultiAssetTurnstileError::ZeroAmount);
        }
        let bound_nullifier = match nullifier.issued_secs() {
            Some(bound_secs) => {
                if bound_secs != initiated_secs {
                    return Err(MultiAssetTurnstileError::NullifierTimestampMismatch {
                        bound_secs,
                        presented_secs: initiated_secs,
                    });
                }
                nullifier
            }
            None => TeleportNullifier {
                digest: nullifier.digest,
                issued_secs: Some(initiated_secs),
            },
        };
        if initiated_secs < self.min_accepted_secs {
            return Err(MultiAssetTurnstileError::ExpiredExitWindow {
                initiated_secs,
                min_accepted_secs: self.min_accepted_secs,
            });
        }
        if initiated_secs.checked_add(self.maturity_secs).is_none() {
            return Err(MultiAssetTurnstileError::ArithmeticOverflow);
        }
        if self.is_nullifier_spent_after_prune(&bound_nullifier, initiated_secs)
            || self.is_nullifier_pending(&bound_nullifier)
        {
            return Err(MultiAssetTurnstileError::DuplicateNullifier);
        }
        let proj_spent = self.projected_spent_count_at(initiated_secs);
        if proj_spent.saturating_add(self.pending_count) >= MAX_NULLIFIERS {
            return Err(MultiAssetTurnstileError::NullifierTableFull);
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

        // All preconditions verified: infallible commit phase.
        let _ = self.prune_expired_nullifiers(initiated_secs);
        self.replay_mode = TurnstileReplayMode::HashNullifier;
        let exit = PendingExit {
            nullifier: bound_nullifier,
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
    /// Strictly transactional (`SLICE-A-02`): validates frozen status, replay mode, watermark
    /// floor, pending exit existence, maturity, nullifier capacity, and containment BEFORE
    /// pruning or mutating any field of `self`.
    pub fn finalize_exit(
        &mut self,
        nullifier: TeleportNullifier,
        now_secs: u64,
    ) -> Result<u64, MultiAssetTurnstileError> {
        if self.is_frozen() {
            return Err(MultiAssetTurnstileError::SubnetFrozen(self.subnet_id));
        }
        if self.replay_mode == TurnstileReplayMode::Sequenced {
            return Err(MultiAssetTurnstileError::ReplayModeMismatch);
        }
        if now_secs < self.min_accepted_secs {
            return Err(MultiAssetTurnstileError::ExpiredExitWindow {
                initiated_secs: now_secs,
                min_accepted_secs: self.min_accepted_secs,
            });
        }
        if self.is_nullifier_spent_after_prune(&nullifier, now_secs) {
            return Err(MultiAssetTurnstileError::DuplicateNullifier);
        }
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

        let proj_spent = self.projected_spent_count_at(now_secs);
        if proj_spent >= MAX_NULLIFIERS {
            return Err(MultiAssetTurnstileError::NullifierTableFull);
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

        let new_min = self.projected_min_accepted_secs(now_secs);
        // Never clamp to `min_accepted_secs` (1-second eviction floor): if `initiated_secs`
        // already fell behind `new_min`, retain the entry for a full `retention_secs` at `now_secs`.
        let recorded_secs = if pending.initiated_secs < new_min {
            now_secs
        } else {
            pending.initiated_secs
        };

        // All preconditions verified: infallible commit phase.
        let _ = self.prune_expired_nullifiers(now_secs);
        let nullifier_slot = self
            .find_free_nullifier_slot()
            .ok_or(MultiAssetTurnstileError::InvariantViolation)?;
        self.pending_exits[pending_slot] = None;
        self.pending_count -= 1;
        self.pending_reserved = new_pending_reserved;
        self.spent_nullifiers[nullifier_slot] = Some(SpentNullifierEntry {
            nullifier: pending.nullifier,
            recorded_secs,
        });
        self.spent_count += 1;
        self.gross_withdrawn = new_gross_withdrawn;
        self.escrowed_balance = new_escrowed;
        Ok(pending.amount)
    }

    /// Execute a mature exit authenticated by a monotonic sliding-window `exit_seq` bitmap
    /// (`F-02`, `SLICE-A-01`), consuming ZERO fixed nullifier table slots.
    ///
    /// Mutually exclusive with `TurnstileReplayMode::HashNullifier` so the same `exit_seq`
    /// can NEVER be double-spent across hash-nullifier and sequenced exit paths, and enforces
    /// `initiated_secs >= min_accepted_secs`.
    pub fn finalize_exit_sequenced(
        &mut self,
        exit_seq: u64,
        amount: u64,
        initiated_secs: u64,
        now_secs: u64,
    ) -> Result<u64, MultiAssetTurnstileError> {
        if self.is_frozen() {
            return Err(MultiAssetTurnstileError::SubnetFrozen(self.subnet_id));
        }
        if self.replay_mode == TurnstileReplayMode::HashNullifier {
            return Err(MultiAssetTurnstileError::ReplayModeMismatch);
        }
        if amount == 0 {
            return Err(MultiAssetTurnstileError::ZeroAmount);
        }
        if initiated_secs < self.min_accepted_secs {
            return Err(MultiAssetTurnstileError::ExpiredExitWindow {
                initiated_secs,
                min_accepted_secs: self.min_accepted_secs,
            });
        }
        if now_secs < self.min_accepted_secs {
            return Err(MultiAssetTurnstileError::ExpiredExitWindow {
                initiated_secs: now_secs,
                min_accepted_secs: self.min_accepted_secs,
            });
        }
        let ready_at = initiated_secs
            .checked_add(self.maturity_secs)
            .ok_or(MultiAssetTurnstileError::ArithmeticOverflow)?;
        if now_secs < ready_at {
            return Err(MultiAssetTurnstileError::ExitNotMature {
                now_secs,
                ready_at_secs: ready_at,
            });
        }
        let mut new_hwm = self.exit_seq_hwm;
        let mut new_win = self.exit_seq_window;
        check_and_mark_ots_leaf(&mut new_hwm, &mut new_win, exit_seq)
            .map_err(|_| MultiAssetTurnstileError::DuplicateOrExpiredExitSeq)?;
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
        if new_escrowed != self.gross_deposited - new_gross_withdrawn {
            return Err(MultiAssetTurnstileError::InvariantViolation);
        }
        self.replay_mode = TurnstileReplayMode::Sequenced;
        self.exit_seq_hwm = new_hwm;
        self.exit_seq_window = new_win;
        self.gross_withdrawn = new_gross_withdrawn;
        self.escrowed_balance = new_escrowed;
        Ok(amount)
    }

    /// Cancel a disputed or frozen [`PendingExit`], releasing its escrow reservation back to
    /// unreserved escrow. If `burn_nullifier` is `true`, records the nullifier as spent.
    /// Permitted in both `Active` and `DrainOnly` states so honest users can unlock reserved
    /// funds for refund recovery after a subnet freeze (`F-05`).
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

        // Never store `recorded_secs == min_accepted_secs` when `initiated_secs` already fell
        // behind the watermark (`SLICE-A-01`).
        let recorded_secs = if pending.initiated_secs < self.min_accepted_secs {
            self.min_accepted_secs.saturating_add(self.retention_secs)
        } else {
            pending.initiated_secs
        };

        self.pending_exits[pending_slot] = None;
        self.pending_count -= 1;
        self.pending_reserved = new_pending_reserved;
        if let Some(slot) = nullifier_slot {
            self.spent_nullifiers[slot] = Some(SpentNullifierEntry {
                nullifier: pending.nullifier,
                recorded_secs,
            });
            self.spent_count += 1;
        }
        Ok(pending)
    }

    /// Execute a monotonic L1-verified refund from unreserved escrow at explicit `refund_secs`,
    /// counting against `gross_withdrawn` and deduplicating via timestamp-bound `TeleportNullifier`
    /// (`SLICE-A-01`, `SLICE-A-02`).
    ///
    /// Strictly rejects `refund_secs < min_accepted_secs` (never clamps to `min_accepted_secs`)
    /// and validates all preconditions before any state mutation.
    /// Permitted in BOTH [`TurnstileStatus::Active`] and [`TurnstileStatus::DrainOnly`] (`F-05`).
    pub fn record_refund(
        &mut self,
        nullifier: TeleportNullifier,
        amount: u64,
        refund_secs: u64,
    ) -> Result<u64, MultiAssetTurnstileError> {
        self.record_refund_inner(nullifier, amount, refund_secs, false)
    }

    /// Validate all preconditions, prune expired nullifiers at `now_secs`, and execute a
    /// monotonic L1-verified refund (permitted in both `Active` and `DrainOnly` states; `F-02`,
    /// `F-05`, `SLICE-A-01`, `SLICE-A-02`).
    ///
    /// Strictly transactional: any failing call leaves `self` completely unmodified, and
    /// stale timestamps `now_secs < min_accepted_secs` are unconditionally rejected.
    pub fn record_refund_at(
        &mut self,
        nullifier: TeleportNullifier,
        amount: u64,
        now_secs: u64,
    ) -> Result<u64, MultiAssetTurnstileError> {
        self.record_refund_inner(nullifier, amount, now_secs, true)
    }

    fn record_refund_inner(
        &mut self,
        nullifier: TeleportNullifier,
        amount: u64,
        refund_secs: u64,
        prune_at_refund_secs: bool,
    ) -> Result<u64, MultiAssetTurnstileError> {
        if self.replay_mode == TurnstileReplayMode::Sequenced {
            return Err(MultiAssetTurnstileError::ReplayModeMismatch);
        }
        if amount == 0 {
            return Err(MultiAssetTurnstileError::ZeroAmount);
        }
        let bound_secs = nullifier
            .issued_secs()
            .ok_or(MultiAssetTurnstileError::UnboundNullifier)?;
        if bound_secs != refund_secs {
            return Err(MultiAssetTurnstileError::NullifierTimestampMismatch {
                bound_secs,
                presented_secs: refund_secs,
            });
        }
        if refund_secs < self.min_accepted_secs {
            return Err(MultiAssetTurnstileError::ExpiredExitWindow {
                initiated_secs: refund_secs,
                min_accepted_secs: self.min_accepted_secs,
            });
        }
        let is_spent = if prune_at_refund_secs {
            self.is_nullifier_spent_after_prune(&nullifier, refund_secs)
        } else {
            self.is_nullifier_spent(&nullifier)
        };
        if is_spent || self.is_nullifier_pending(&nullifier) {
            return Err(MultiAssetTurnstileError::DuplicateNullifier);
        }
        let proj_spent = if prune_at_refund_secs {
            self.projected_spent_count_at(refund_secs)
        } else {
            self.spent_count
        };
        if proj_spent.saturating_add(self.pending_count) >= MAX_NULLIFIERS {
            return Err(MultiAssetTurnstileError::NullifierTableFull);
        }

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

        // All preconditions verified: infallible commit phase.
        if prune_at_refund_secs {
            let _ = self.prune_expired_nullifiers(refund_secs);
        }
        let nullifier_slot = self
            .find_free_nullifier_slot()
            .ok_or(MultiAssetTurnstileError::InvariantViolation)?;
        self.replay_mode = TurnstileReplayMode::HashNullifier;
        self.spent_nullifiers[nullifier_slot] = Some(SpentNullifierEntry {
            nullifier,
            recorded_secs: refund_secs,
        });
        self.spent_count += 1;
        self.gross_withdrawn = new_gross_withdrawn;
        self.escrowed_balance = new_escrowed;
        self.cum_refunded = new_cum_refunded;
        Ok(self.cum_refunded)
    }

    /// Execute a monotonic L1-verified escape-hatch refund deduplicated via the unbounded
    /// 64-bit sliding sequence bitmap (`exit_seq_hwm`, `exit_seq_window`) (`F-02`, `F-05`,
    /// `SLICE-A-01`, `LOW-A01`).
    ///
    /// Strict replay-mode mutual exclusion:
    /// - Permanently rejected with [`MultiAssetTurnstileError::ReplayModeMismatch`] whenever
    ///   `replay_mode == TurnstileReplayMode::HashNullifier` (including under `DrainOnly` or
    ///   table saturation), eliminating all cross-path anti-replay namespace mixing.
    /// - Unconditionally latches `replay_mode = TurnstileReplayMode::Sequenced` (including from
    ///   `Unset` in `DrainOnly` mode) so no subsequent `record_refund*` call can mix namespaces.
    pub fn record_refund_sequenced(
        &mut self,
        exit_seq: u64,
        amount: u64,
    ) -> Result<u64, MultiAssetTurnstileError> {
        if self.replay_mode == TurnstileReplayMode::HashNullifier {
            return Err(MultiAssetTurnstileError::ReplayModeMismatch);
        }
        if amount == 0 {
            return Err(MultiAssetTurnstileError::ZeroAmount);
        }
        let mut new_hwm = self.exit_seq_hwm;
        let mut new_win = self.exit_seq_window;
        check_and_mark_ots_leaf(&mut new_hwm, &mut new_win, exit_seq)
            .map_err(|_| MultiAssetTurnstileError::DuplicateOrExpiredExitSeq)?;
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
        self.replay_mode = TurnstileReplayMode::Sequenced;
        self.exit_seq_hwm = new_hwm;
        self.exit_seq_window = new_win;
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

    /// Freeze ONLY turnstiles belonging to `subnet_id` into `DrainOnly` recovery mode.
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

    /// Verify containment and capacity invariants across all registered turnstiles.
    pub fn check_all_invariants(&self) -> bool {
        let mut i = 0usize;
        let mut seen = 0usize;
        while i < MAX_TURNSTILES {
            if let Some(t) = &self.turnstiles[i] {
                if !t.check_invariants() {
                    return false;
                }
                seen += 1;
            }
            i += 1;
        }
        seen == self.count
    }

    /// Deterministic SHA3-256 commitment root over all registered subnet turnstiles,
    /// including canonical sorted encodings of all `pending_exits` and `spent_nullifiers`
    /// (`SLICE-A-03`). Zero heap allocation (`#![no_std]`).
    pub fn state_root(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM-SUBNET-TURNSTILE-ROUTER-V6");
        h.update(&[u8::from(self.l1_frozen)]);
        h.update(&(self.count as u64).to_le_bytes());

        // Collect and insertion-sort active turnstile slots by `(subnet_id, asset_id)`.
        let mut t_indices = [0usize; MAX_TURNSTILES];
        let mut t_len = 0usize;
        let mut i = 0usize;
        while i < MAX_TURNSTILES {
            if self.turnstiles[i].is_some() {
                t_indices[t_len] = i;
                t_len += 1;
            }
            i += 1;
        }
        let mut a = 1usize;
        while a < t_len {
            let key_idx = t_indices[a];
            let mut b = a;
            while b > 0 {
                let prev_idx = t_indices[b - 1];
                let swap = match (&self.turnstiles[prev_idx], &self.turnstiles[key_idx]) {
                    (Some(prev), Some(curr)) => {
                        (prev.subnet_id, prev.asset_id) > (curr.subnet_id, curr.asset_id)
                    }
                    _ => false,
                };
                if !swap {
                    break;
                }
                t_indices[b] = prev_idx;
                b -= 1;
            }
            t_indices[b] = key_idx;
            a += 1;
        }

        let mut ti = 0usize;
        while ti < t_len {
            if let Some(t) = &self.turnstiles[t_indices[ti]] {
                h.update(&t.subnet_id.to_le_bytes());
                h.update(&t.asset_id);
                h.update(&t.escrowed_balance.to_le_bytes());
                h.update(&t.gross_deposited.to_le_bytes());
                h.update(&t.gross_withdrawn.to_le_bytes());
                h.update(&t.cum_refunded.to_le_bytes());
                h.update(&t.maturity_secs.to_le_bytes());
                h.update(&t.retention_secs.to_le_bytes());
                h.update(&t.min_accepted_secs.to_le_bytes());
                h.update(&[t.status as u8]);
                h.update(&[t.replay_mode as u8]);
                h.update(&t.pending_reserved.to_le_bytes());
                h.update(&t.exit_seq_hwm.to_le_bytes());
                h.update(&t.exit_seq_window.to_le_bytes());

                // Canonically sort and hash all active `pending_exits`.
                let mut p_indices = [0usize; MAX_PENDING];
                let mut p_len = 0usize;
                let mut pi = 0usize;
                while pi < MAX_PENDING {
                    if t.pending_exits[pi].is_some() {
                        p_indices[p_len] = pi;
                        p_len += 1;
                    }
                    pi += 1;
                }
                let mut pa = 1usize;
                while pa < p_len {
                    let key_idx = p_indices[pa];
                    let mut pb = pa;
                    while pb > 0 {
                        let prev_idx = p_indices[pb - 1];
                        let swap = match (&t.pending_exits[prev_idx], &t.pending_exits[key_idx]) {
                            (Some(prev), Some(curr)) => {
                                (
                                    prev.nullifier.as_bytes(),
                                    prev.nullifier.issued_secs(),
                                    prev.initiated_secs,
                                    prev.amount,
                                    prev.maturity_secs,
                                ) > (
                                    curr.nullifier.as_bytes(),
                                    curr.nullifier.issued_secs(),
                                    curr.initiated_secs,
                                    curr.amount,
                                    curr.maturity_secs,
                                )
                            }
                            _ => false,
                        };
                        if !swap {
                            break;
                        }
                        p_indices[pb] = prev_idx;
                        pb -= 1;
                    }
                    p_indices[pb] = key_idx;
                    pa += 1;
                }
                h.update(&(p_len as u64).to_le_bytes());
                let mut pk = 0usize;
                while pk < p_len {
                    if let Some(p) = &t.pending_exits[p_indices[pk]] {
                        h.update(p.nullifier.as_bytes());
                        match p.nullifier.issued_secs() {
                            None => h.update(&[0u8]),
                            Some(ts) => {
                                h.update(&[1u8]);
                                h.update(&ts.to_le_bytes());
                            }
                        }
                        h.update(&p.amount.to_le_bytes());
                        h.update(&p.initiated_secs.to_le_bytes());
                        h.update(&p.maturity_secs.to_le_bytes());
                    }
                    pk += 1;
                }

                // Canonically sort and hash all retained `spent_nullifiers`.
                let mut s_indices = [0usize; MAX_NULLIFIERS];
                let mut s_len = 0usize;
                let mut si = 0usize;
                while si < MAX_NULLIFIERS {
                    if t.spent_nullifiers[si].is_some() {
                        s_indices[s_len] = si;
                        s_len += 1;
                    }
                    si += 1;
                }
                let mut sa = 1usize;
                while sa < s_len {
                    let key_idx = s_indices[sa];
                    let mut sb = sa;
                    while sb > 0 {
                        let prev_idx = s_indices[sb - 1];
                        let swap =
                            match (&t.spent_nullifiers[prev_idx], &t.spent_nullifiers[key_idx]) {
                                (Some(prev), Some(curr)) => {
                                    (
                                        prev.nullifier.as_bytes(),
                                        prev.nullifier.issued_secs(),
                                        prev.recorded_secs,
                                    ) > (
                                        curr.nullifier.as_bytes(),
                                        curr.nullifier.issued_secs(),
                                        curr.recorded_secs,
                                    )
                                }
                                _ => false,
                            };
                        if !swap {
                            break;
                        }
                        s_indices[sb] = prev_idx;
                        sb -= 1;
                    }
                    s_indices[sb] = key_idx;
                    sa += 1;
                }
                h.update(&(s_len as u64).to_le_bytes());
                let mut sk = 0usize;
                while sk < s_len {
                    if let Some(s) = &t.spent_nullifiers[s_indices[sk]] {
                        h.update(s.nullifier.as_bytes());
                        match s.nullifier.issued_secs() {
                            None => h.update(&[0u8]),
                            Some(ts) => {
                                h.update(&[1u8]);
                                h.update(&ts.to_le_bytes());
                            }
                        }
                        h.update(&s.recorded_secs.to_le_bytes());
                    }
                    sk += 1;
                }
            }
            ti += 1;
        }
        h.finalize()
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

    fn test_nullifier_ts(seq: u64, issued_secs: u64) -> TeleportNullifier {
        TeleportNullifier::derive_timestamped(
            1,
            7,
            &test_asset(0xAA),
            seq,
            &[0x11; 32],
            100,
            issued_secs,
        )
    }

    fn test_refund_nullifier_ts(seq: u64, refund_secs: u64) -> TeleportNullifier {
        TeleportNullifier::derive_refund_timestamped(
            1,
            7,
            &test_asset(0xAA),
            seq,
            &[0x11; 32],
            100,
            refund_secs,
        )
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
    fn test_f02_dust_exits_never_brick_escrow_via_watermark_pruning_and_sequenced_window() {
        // Small table (MAX_NULLIFIERS = 4) with short retention (600s) and maturity (60s).
        let mut t = SubnetAssetTurnstile::<4, 4>::new_with_retention(7, test_asset(0xAA), 60, 600);
        t.deposit(10_000).unwrap();

        // Attacker performs 4 dust exits at t = 1000, filling all 4 nullifier slots.
        for i in 0..4u64 {
            let nf = test_nullifier_ts(100 + i, 1_000);
            t.initiate_exit(nf, 1, 1_000).unwrap();
            t.finalize_exit(nf, 1_060).unwrap();
        }
        assert_eq!(t.spent_nullifier_count(), 4);
        assert!(t.check_invariants());

        // While saturated before retention expires, unguarded deposits and new hash exits are rejected.
        assert_eq!(t.deposit(500), Err(MultiAssetTurnstileError::NullifierTableFull));
        assert_eq!(
            t.initiate_exit(test_nullifier_ts(200, 1_100), 100, 1_100),
            Err(MultiAssetTurnstileError::NullifierTableFull)
        );
        // LOW-A01: Strict replay-mode mutual exclusion blocks record_refund_sequenced even when
        // a HashNullifier turnstile is saturated (no cross-path namespace mixing).
        assert_eq!(
            t.record_refund_sequenced(0, 1_000),
            Err(MultiAssetTurnstileError::ReplayModeMismatch)
        );

        // Once retention_secs (600s) elapses past t = 1000 -> at t = 1601, pruning clears all 4 dust slots!
        let pruned = t.prune_expired_nullifiers(1_601);
        assert_eq!(pruned, 4);
        assert_eq!(t.spent_nullifier_count(), 0);
        assert_eq!(t.min_accepted_secs(), 1_001);

        // Replaying an evicted dust nullifier with its original timestamp is unconditionally rejected!
        let evicted_nf = test_nullifier_ts(100, 1_000);
        assert_eq!(
            t.initiate_exit(evicted_nf, 1, 1_000),
            Err(MultiAssetTurnstileError::ExpiredExitWindow {
                initiated_secs: 1_000,
                min_accepted_secs: 1_001,
            })
        );
        // SLICE-A-01: Replaying the same evicted nullifier with a forged fresh timestamp is ALSO rejected!
        assert_eq!(
            t.initiate_exit(evicted_nf, 1, 1_700),
            Err(MultiAssetTurnstileError::NullifierTimestampMismatch {
                bound_secs: 1_000,
                presented_secs: 1_700,
            })
        );

        // Honest deposits and exits resume seamlessly with zero permanent lockout!
        assert_eq!(t.deposit_at(500, 1_700), Ok(10_496));
        let honest_nf = test_nullifier_ts(999, 1_700);
        t.initiate_exit(honest_nf, 10_496, 1_700).unwrap();
        assert_eq!(t.finalize_exit(honest_nf, 1_760), Ok(10_496));
        assert_eq!(t.escrowed_balance(), 0);
        assert!(t.check_invariants());

        // On a Sequenced/Unset turnstile, record_refund_sequenced drains without nullifier slots!
        let mut t_seq = SubnetAssetTurnstile::<4, 0>::new_with_retention(8, test_asset(0xBB), 60, 600);
        // MAX_NULLIFIERS = 0 cannot accept deposits; test with MAX_NULLIFIERS = 1 and active sequenced mode.
        assert_eq!(t_seq.deposit(100), Err(MultiAssetTurnstileError::NullifierTableFull));
        let mut t_seq1 = SubnetAssetTurnstile::<4, 1>::new_with_retention(8, test_asset(0xBB), 60, 600);
        t_seq1.deposit(1_000).unwrap();
        assert_eq!(t_seq1.record_refund_sequenced(0, 1_000), Ok(1_000));
        assert_eq!(t_seq1.replay_mode(), TurnstileReplayMode::Sequenced);
        assert_eq!(
            t_seq1.record_refund_sequenced(0, 1),
            Err(MultiAssetTurnstileError::DuplicateOrExpiredExitSeq)
        );
        assert!(t_seq1.check_invariants());
    }

    #[test]
    fn test_f05_frozen_subnet_drain_only_recovery_never_strands_honest_funds() {
        let mut t = SubnetAssetTurnstile::<4, 8>::new(10, test_asset(0x11), 600);
        t.deposit(1_000).unwrap();

        let pending_nf = test_nullifier_ts(1, 5_000);
        t.initiate_exit(pending_nf, 400, 5_000).unwrap();
        assert_eq!(t.pending_reserved(), 400);

        // Freeze subnet into DrainOnly mode.
        t.freeze_subnet();
        assert!(t.is_frozen());
        assert!(t.is_drain_only());
        assert_eq!(t.status(), TurnstileStatus::DrainOnly);

        // Deposits, new exits, and normal finalizations are permanently blocked.
        assert_eq!(t.deposit(1), Err(MultiAssetTurnstileError::SubnetFrozen(10)));
        assert_eq!(
            t.initiate_exit(test_nullifier_ts(2, 5_000), 100, 5_000),
            Err(MultiAssetTurnstileError::SubnetFrozen(10))
        );
        assert_eq!(
            t.finalize_exit(pending_nf, 9_000),
            Err(MultiAssetTurnstileError::SubnetFrozen(10))
        );

        // Honest user recovers unreserved 600 via DrainOnly record_refund.
        assert_eq!(
            t.record_refund(test_refund_nullifier_ts(3, 5_500), 600, 5_500),
            Ok(600)
        );
        // Overdrawing past unreserved fails closed.
        assert_eq!(
            t.record_refund(test_refund_nullifier_ts(4, 5_500), 1, 5_500),
            Err(MultiAssetTurnstileError::TurnstileOverdraw)
        );
        // Cancel stuck pending exit to release 400.
        t.cancel_pending_exit(pending_nf, true).unwrap();
        // LOW-A01: HashNullifier turnstile in DrainOnly still rejects record_refund_sequenced!
        assert_eq!(
            t.record_refund_sequenced(0, 400),
            Err(MultiAssetTurnstileError::ReplayModeMismatch)
        );
        // Recover exact remaining 400 via timestamp-bound record_refund in HashNullifier mode.
        assert_eq!(
            t.record_refund(test_refund_nullifier_ts(5, 5_500), 400, 5_500),
            Ok(1_000)
        );
        assert_eq!(t.escrowed_balance(), 0);
        assert_eq!(t.gross_withdrawn(), 1_000);
        assert_eq!(t.cum_refunded(), 1_000);
        assert!(t.check_invariants());

        // Attempting 1 additional unit fails with TurnstileOverdraw (zero escape inflation).
        assert_eq!(
            t.record_refund(test_refund_nullifier_ts(6, 5_500), 1, 5_500),
            Err(MultiAssetTurnstileError::TurnstileOverdraw)
        );
    }

    #[test]
    fn test_monotonic_refund_and_cancel_pending() {
        let mut t = SubnetAssetTurnstile::<8, 16>::new(3, NATIVE_VRNM_ASSET_ID, 600);
        t.deposit(500).unwrap();

        let n_exit = test_nullifier_ts(10, 1_000);
        let n_ref1 = test_refund_nullifier_ts(11, 1_100);
        let n_ref2 = test_refund_nullifier_ts(12, 1_200);

        // Reserve 300 in pending exit -> only 200 unreserved for refund
        t.initiate_exit(n_exit, 300, 1_000).unwrap();
        assert_eq!(
            t.record_refund(n_ref1, 201, 1_100),
            Err(MultiAssetTurnstileError::TurnstileOverdraw)
        );
        assert_eq!(t.record_refund(n_ref1, 150, 1_100), Ok(150));
        assert_eq!(t.cum_refunded(), 150);
        assert_eq!(t.gross_withdrawn(), 150);
        assert_eq!(t.escrowed_balance(), 350);
        assert!(t.check_invariants());

        // Duplicate refund nullifier rejected
        assert_eq!(
            t.record_refund(n_ref1, 10, 1_100),
            Err(MultiAssetTurnstileError::DuplicateNullifier)
        );

        // Cancel pending exit burning its nullifier releases 300 back to unreserved escrow
        let cancelled = t.cancel_pending_exit(n_exit, true).unwrap();
        assert_eq!(cancelled.amount, 300);
        assert!(t.is_nullifier_spent(&n_exit));
        assert_eq!(t.pending_reserved(), 0);

        // Now refund remaining 350 succeeds and cum_refunded grows monotonically to 500
        assert_eq!(t.record_refund(n_ref2, 350, 1_200), Ok(500));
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

        // Subnet 10 rejects new deposits while allowing DrainOnly refund recovery, and subnet 20 stays active
        assert_eq!(
            router.get_mut(10, &asset_a).unwrap().deposit(100),
            Err(MultiAssetTurnstileError::SubnetFrozen(10))
        );
        assert_eq!(
            router
                .get_mut(10, &asset_a)
                .unwrap()
                .record_refund_sequenced(0, 1_000),
            Ok(1_000)
        );
        assert_eq!(router.get_mut(20, &asset_a).unwrap().deposit(500), Ok(2_500));
        assert!(router.check_all_invariants());
    }

    #[test]
    fn test_f04_asset_policy_initial_supply_allowlist_and_pause_enforcement() {
        assert_eq!(
            AssetPolicyFlags::from_bits(1 << 5),
            Err(MultiAssetTurnstileError::InvalidPolicyFlags(1 << 5))
        );

        let flags_a = AssetPolicyFlags::from_bits(
            AssetPolicyFlags::FIXED_CAP | AssetPolicyFlags::MINTABLE | AssetPolicyFlags::BURN_ENABLED,
        )
        .unwrap();
        let flags_b = AssetPolicyFlags::from_bits(
            AssetPolicyFlags::FIXED_CAP
                | AssetPolicyFlags::ALLOWLIST_ONLY
                | AssetPolicyFlags::PAUSABLE,
        )
        .unwrap();

        let mut reg = AssetPolicyRegistry::<4>::new();
        let a = test_asset(0xA1);
        let b = test_asset(0xB2);
        let alice = [0x01u8; 32];
        let bob = [0x02u8; 32];
        let eve = [0x03u8; 32];

        // Exceeding FIXED_CAP on initial_supply is rejected
        assert_eq!(
            reg.register(a, flags_a, 1_000, 1_001),
            Err(MultiAssetTurnstileError::FixedCapExceeded)
        );

        reg.register(a, flags_a, 1_000, 200).unwrap();
        // Non-mintable FIXED_CAP asset with initial_supply = 500 is immediately usable!
        reg.register(b, flags_b, 500, 500).unwrap();

        // Attempting to re-register asset `a` with different policy flags MUST fail
        assert_eq!(
            reg.register(a, flags_b, 999_999, 0),
            Err(MultiAssetTurnstileError::AssetAlreadyRegistered)
        );
        assert_eq!(reg.get(&a).unwrap().flags(), flags_a);
        assert_eq!(reg.get(&a).unwrap().max_supply(), 1_000);

        // Non-pausable and non-allowlist asset `a` rejects pause and allowlist mutations
        assert_eq!(
            reg.set_paused(&a, true),
            Err(MultiAssetTurnstileError::PauseDisabled)
        );
        assert_eq!(
            reg.allowlist_add(&a, alice),
            Err(MultiAssetTurnstileError::AllowlistDisabled)
        );

        // Mint and burn on `a` preserve invariants and leave `b` untouched
        reg.mint(&a, 600).unwrap();
        assert_eq!(
            reg.mint(&a, 201),
            Err(MultiAssetTurnstileError::FixedCapExceeded)
        );
        reg.burn(&a, 250).unwrap();
        let rec_a = reg.get(&a).unwrap();
        assert_eq!(rec_a.minted(), 800);
        assert_eq!(rec_a.burned(), 250);
        assert_eq!(rec_a.circulating(), 550);
        assert!(rec_a.check_invariants());

        // Non-mintable FIXED_CAP asset `b` has circulating == 500, rejects mint/burn
        let rec_b = reg.get(&b).unwrap();
        assert_eq!(rec_b.minted(), 500);
        assert_eq!(rec_b.burned(), 0);
        assert_eq!(rec_b.circulating(), 500);
        assert_eq!(reg.mint(&b, 1), Err(MultiAssetTurnstileError::MintDisabled));
        assert_eq!(reg.burn(&b, 1), Err(MultiAssetTurnstileError::BurnDisabled));

        // ALLOWLIST_ONLY enforcement on `b`: rejects unlisted sender/recipient
        assert_eq!(
            reg.authorize_transfer(&b, &alice, &bob, 100),
            Err(MultiAssetTurnstileError::AllowlistRequired)
        );
        reg.allowlist_add(&b, alice).unwrap();
        assert_eq!(
            reg.authorize_transfer(&b, &alice, &bob, 100),
            Err(MultiAssetTurnstileError::AllowlistRequired)
        );
        reg.allowlist_add(&b, bob).unwrap();
        assert_eq!(reg.authorize_transfer(&b, &alice, &bob, 100), Ok(()));
        assert_eq!(
            reg.authorize_transfer(&b, &alice, &eve, 100),
            Err(MultiAssetTurnstileError::AllowlistRequired)
        );

        // PAUSABLE enforcement on `b`: pause blocks transfer, unpause restores transfer, `a` unaffected
        reg.set_paused(&b, true).unwrap();
        assert!(reg.get(&b).unwrap().is_paused());
        assert_eq!(
            reg.authorize_transfer(&b, &alice, &bob, 100),
            Err(MultiAssetTurnstileError::AssetPaused)
        );
        assert_eq!(reg.authorize_transfer(&a, &alice, &eve, 100), Ok(()));

        reg.set_paused(&b, false).unwrap();
        assert_eq!(reg.authorize_transfer(&b, &alice, &bob, 100), Ok(()));
        assert!(reg.check_all_invariants());
    }

    #[test]
    fn test_slice_a01_cross_prune_replay_and_disjoint_mode_blocked() {
        // 1. Retention floor strictly exceeds maturity_secs.
        let mut t = SubnetAssetTurnstile::<4, 4>::new_with_retention(7, test_asset(0xAA), 60, 10);
        assert_eq!(t.retention_secs(), 61);
        assert!(t.check_invariants());
        t.deposit(10_000).unwrap();

        // 2. Timestamp-bound exit finalized at t=1060 and pruned at t=1100 (cutoff=1039).
        let nf_ts = test_nullifier_ts(1, 1_000);
        t.initiate_exit(nf_ts, 500, 1_000).unwrap();
        t.finalize_exit(nf_ts, 1_060).unwrap();
        assert_eq!(t.prune_expired_nullifiers(1_100), 1);
        assert_eq!(t.spent_nullifier_count(), 0);
        assert_eq!(t.min_accepted_secs(), 1_039);

        // Cross-prune replay with original timestamp fails ExpiredExitWindow.
        assert_eq!(
            t.initiate_exit(nf_ts, 500, 1_000),
            Err(MultiAssetTurnstileError::ExpiredExitWindow {
                initiated_secs: 1_000,
                min_accepted_secs: 1_039,
            })
        );
        // Cross-prune replay with forged fresh timestamp fails NullifierTimestampMismatch.
        assert_eq!(
            t.initiate_exit(nf_ts, 500, 1_100),
            Err(MultiAssetTurnstileError::NullifierTimestampMismatch {
                bound_secs: 1_000,
                presented_secs: 1_100,
            })
        );
        // Cross-prune replay into record_refund / record_refund_at also fails both ways.
        assert_eq!(
            t.record_refund(nf_ts, 500, 1_000),
            Err(MultiAssetTurnstileError::ExpiredExitWindow {
                initiated_secs: 1_000,
                min_accepted_secs: 1_039,
            })
        );
        assert_eq!(
            t.record_refund_at(nf_ts, 500, 1_100),
            Err(MultiAssetTurnstileError::NullifierTimestampMismatch {
                bound_secs: 1_000,
                presented_secs: 1_100,
            })
        );

        // 3. Refund nullifier is NOT stored at min_accepted_secs (no 1-second eviction)
        //    and stale record_refund_at is strictly rejected (never clamped).
        let nf_ref = test_refund_nullifier_ts(2, 1_100);
        assert_eq!(t.record_refund_at(nf_ref, 200, 1_100), Ok(200));
        // Advancing watermark by 1 second (now=1101 -> cutoff=1040) MUST NOT evict nf_ref!
        assert_eq!(t.prune_expired_nullifiers(1_101), 0);
        assert!(t.is_nullifier_spent(&nf_ref));
        assert_eq!(
            t.record_refund_at(test_refund_nullifier_ts(3, 500), 100, 500),
            Err(MultiAssetTurnstileError::ExpiredExitWindow {
                initiated_secs: 500,
                min_accepted_secs: 1_040,
            })
        );
        // Even after retention expires (now=1162 -> cutoff=1101 > 1100), nf_ref cannot replay!
        assert_eq!(t.prune_expired_nullifiers(1_162), 1);
        assert_eq!(
            t.record_refund_at(nf_ref, 200, 1_100),
            Err(MultiAssetTurnstileError::ExpiredExitWindow {
                initiated_secs: 1_100,
                min_accepted_secs: 1_101,
            })
        );
        assert_eq!(
            t.record_refund_at(nf_ref, 200, 1_200),
            Err(MultiAssetTurnstileError::NullifierTimestampMismatch {
                bound_secs: 1_100,
                presented_secs: 1_200,
            })
        );

        // 4. MED-A02: Legacy unbound nullifiers passed to initiate_exit are automatically bound
        //    to `Some(initiated_secs)` so they are 100% evictable after `retention_secs` (never
        //    permanently wedging `spent_nullifiers`), while strict timestamped APIs reject `None`.
        let nf_legacy = test_nullifier(99);
        assert_eq!(
            t.initiate_exit_timestamped(nf_legacy, 100, 1_200),
            Err(MultiAssetTurnstileError::UnboundNullifier)
        );
        assert_eq!(
            t.record_refund(nf_legacy, 100, 1_200),
            Err(MultiAssetTurnstileError::UnboundNullifier)
        );
        assert_eq!(
            t.record_refund_at(nf_legacy, 100, 1_200),
            Err(MultiAssetTurnstileError::UnboundNullifier)
        );
        let p_legacy = t.initiate_exit(nf_legacy, 100, 1_200).unwrap();
        assert_eq!(p_legacy.nullifier.issued_secs(), Some(1_200));
        t.finalize_exit(nf_legacy, 1_260).unwrap();
        assert!(t.is_nullifier_spent(&nf_legacy));
        assert!(t.check_invariants());
        // Within retention window, replay is rejected as DuplicateNullifier.
        assert_eq!(
            t.initiate_exit(nf_legacy, 100, 1_260),
            Err(MultiAssetTurnstileError::DuplicateNullifier)
        );
        // Past retention window, pruning evicts 100% of entries (Lean Theorem 8 parity).
        assert_eq!(t.prune_expired_nullifiers(10_000), 1);
        assert_eq!(t.spent_nullifier_count(), 0);
        assert!(t.check_invariants());

        // 5. Cross-path double-spend between HashNullifier and Sequenced modes is blocked.
        assert_eq!(
            t.finalize_exit_sequenced(1, 100, 10_000, 10_060),
            Err(MultiAssetTurnstileError::ReplayModeMismatch)
        );
        assert_eq!(
            t.record_refund_sequenced(1, 100),
            Err(MultiAssetTurnstileError::ReplayModeMismatch)
        );

        // And conversely, a Sequenced turnstile rejects hash-nullifier paths and stale timestamps.
        let mut t_seq = SubnetAssetTurnstile::<4, 4>::new_with_retention(8, test_asset(0xBB), 60, 600);
        t_seq.deposit(1_000).unwrap();
        t_seq.prune_expired_nullifiers(2_000); // min_accepted_secs = 1400
        assert_eq!(
            t_seq.finalize_exit_sequenced(0, 100, 1_399, 2_000),
            Err(MultiAssetTurnstileError::ExpiredExitWindow {
                initiated_secs: 1_399,
                min_accepted_secs: 1_400,
            })
        );
        assert_eq!(t_seq.finalize_exit_sequenced(0, 100, 1_500, 1_560), Ok(100));
        assert_eq!(
            t_seq.initiate_exit(test_nullifier_ts(0, 1_600), 100, 1_600),
            Err(MultiAssetTurnstileError::ReplayModeMismatch)
        );
        assert_eq!(
            t_seq.record_refund(test_refund_nullifier_ts(0, 1_600), 100, 1_600),
            Err(MultiAssetTurnstileError::ReplayModeMismatch)
        );
        assert_eq!(
            t_seq.record_refund_sequenced(0, 100),
            Err(MultiAssetTurnstileError::DuplicateOrExpiredExitSeq)
        );
    }

    #[test]
    fn test_slice_a02_failing_calls_never_mutate_watermark_or_wipe_nullifiers() {
        let mut t = SubnetAssetTurnstile::<4, 4>::new_with_retention(7, test_asset(0xAA), 60, 600);
        t.deposit(1_000).unwrap();

        let nf1 = test_nullifier_ts(1, 1_000);
        t.initiate_exit(nf1, 100, 1_000).unwrap();
        t.finalize_exit(nf1, 1_060).unwrap();
        let snapshot = t.clone();

        // Failing finalize_exit with u64::MAX must NOT advance min_accepted_secs or wipe nf1!
        assert_eq!(
            t.finalize_exit(test_nullifier_ts(999, 1_000), u64::MAX),
            Err(MultiAssetTurnstileError::PendingExitNotFound)
        );
        assert_eq!(t, snapshot);

        // Failing initiate_exit (overdraw) with huge timestamp must NOT mutate state!
        assert_eq!(
            t.initiate_exit(test_nullifier_ts(2, u64::MAX - 60), u64::MAX, u64::MAX - 60),
            Err(MultiAssetTurnstileError::TurnstileOverdraw)
        );
        assert_eq!(t, snapshot);

        // Failing deposit_at (zero amount or overflow) with u64::MAX must NOT mutate state!
        assert_eq!(
            t.deposit_at(0, u64::MAX),
            Err(MultiAssetTurnstileError::ZeroAmount)
        );
        assert_eq!(t, snapshot);
        assert_eq!(
            t.deposit_at(u64::MAX, u64::MAX),
            Err(MultiAssetTurnstileError::ArithmeticOverflow)
        );
        assert_eq!(t, snapshot);

        // Failing record_refund_at (zero amount or overdraw) with u64::MAX must NOT mutate state!
        assert_eq!(
            t.record_refund_at(test_refund_nullifier_ts(3, u64::MAX), 0, u64::MAX),
            Err(MultiAssetTurnstileError::ZeroAmount)
        );
        assert_eq!(t, snapshot);
        assert_eq!(
            t.record_refund_at(test_refund_nullifier_ts(4, u64::MAX), u64::MAX, u64::MAX),
            Err(MultiAssetTurnstileError::TurnstileOverdraw)
        );
        assert_eq!(t, snapshot);
    }

    #[test]
    fn test_slice_a03_router_state_root_commits_pending_and_spent_nullifiers() {
        let asset = test_asset(0x55);

        // Two routers with identical scalar balances and pending_reserved, but DIFFERENT pending nullifiers.
        let mut r1 = MultiSubnetTurnstileRouter::<4, 8, 16>::new();
        let mut r2 = MultiSubnetTurnstileRouter::<4, 8, 16>::new();
        r1.register_turnstile(10, asset, 60).unwrap();
        r2.register_turnstile(10, asset, 60).unwrap();
        r1.get_mut(10, &asset).unwrap().deposit(1_000).unwrap();
        r2.get_mut(10, &asset).unwrap().deposit(1_000).unwrap();
        assert_eq!(r1.state_root(), r2.state_root());

        let nf_a = test_nullifier_ts(1, 1_000);
        let nf_b = test_nullifier_ts(2, 1_000);
        r1.get_mut(10, &asset).unwrap().initiate_exit(nf_a, 300, 1_000).unwrap();
        r2.get_mut(10, &asset).unwrap().initiate_exit(nf_b, 300, 1_000).unwrap();
        assert_ne!(
            r1.state_root(),
            r2.state_root(),
            "SLICE-A-03: distinct pending_exits with equal pending_reserved must produce distinct roots"
        );

        // After finalizing both, identical scalar balances/gross_withdrawn, but DIFFERENT spent nullifiers.
        r1.get_mut(10, &asset).unwrap().finalize_exit(nf_a, 1_060).unwrap();
        r2.get_mut(10, &asset).unwrap().finalize_exit(nf_b, 1_060).unwrap();
        assert_ne!(
            r1.state_root(),
            r2.state_root(),
            "SLICE-A-03: distinct spent_nullifiers must produce distinct state_root digests"
        );

        // Canonical slot-order independence: inserting nf_a then nf_b vs nf_b then nf_a gives identical root!
        let mut s1 = MultiSubnetTurnstileRouter::<4, 8, 16>::new();
        let mut s2 = MultiSubnetTurnstileRouter::<4, 8, 16>::new();
        s1.register_turnstile(10, asset, 60).unwrap();
        s2.register_turnstile(10, asset, 60).unwrap();
        s1.get_mut(10, &asset).unwrap().deposit(1_000).unwrap();
        s2.get_mut(10, &asset).unwrap().deposit(1_000).unwrap();
        s1.get_mut(10, &asset).unwrap().initiate_exit(nf_a, 100, 1_000).unwrap();
        s1.get_mut(10, &asset).unwrap().initiate_exit(nf_b, 100, 1_000).unwrap();
        s2.get_mut(10, &asset).unwrap().initiate_exit(nf_b, 100, 1_000).unwrap();
        s2.get_mut(10, &asset).unwrap().initiate_exit(nf_a, 100, 1_000).unwrap();
        assert_eq!(s1.state_root(), s2.state_root());
    }

    #[test]
    fn test_slice_a05_mint_enforces_allowlist_only_parity_with_lean() {
        let flags = AssetPolicyFlags::from_bits(
            AssetPolicyFlags::MINTABLE
                | AssetPolicyFlags::ALLOWLIST_ONLY
                | AssetPolicyFlags::FIXED_CAP,
        )
        .unwrap();
        let mut reg = AssetPolicyRegistry::<4>::new();
        let asset = test_asset(0xC3);
        let alice = [0x01u8; 32];
        let bob = [0x02u8; 32];

        reg.register(asset, flags, 1_000, 0).unwrap();

        // Non-recipient mint() MUST fail closed with AllowlistRequired on ALLOWLIST_ONLY assets!
        assert_eq!(
            reg.mint(&asset, 100),
            Err(MultiAssetTurnstileError::AllowlistRequired)
        );
        // mint_to() with non-allowlisted recipient also fails with AllowlistRequired.
        assert_eq!(
            reg.mint_to(&asset, &bob, 100),
            Err(MultiAssetTurnstileError::AllowlistRequired)
        );
        // After allowlisting alice, mint_to(&asset, &alice, 100) succeeds while mint() STILL rejects.
        reg.allowlist_add(&asset, alice).unwrap();
        assert_eq!(reg.mint_to(&asset, &alice, 100), Ok(()));
        assert_eq!(
            reg.mint(&asset, 100),
            Err(MultiAssetTurnstileError::AllowlistRequired)
        );
        assert_eq!(reg.get(&asset).unwrap().minted(), 100);
        assert!(reg.check_all_invariants());
    }

    #[test]
    fn test_med_a01_asset_policy_registry_state_root_canonical() {
        let flags_al = AssetPolicyFlags::from_bits(
            AssetPolicyFlags::FIXED_CAP
                | AssetPolicyFlags::ALLOWLIST_ONLY
                | AssetPolicyFlags::PAUSABLE,
        )
        .unwrap();
        let flags_plain = AssetPolicyFlags::from_bits(AssetPolicyFlags::MINTABLE).unwrap();

        let asset_a = test_asset(0x10);
        let asset_b = test_asset(0x20);
        let asset_c = test_asset(0x30);
        let acct_a = [0x01u8; 32];
        let acct_b = [0x02u8; 32];
        let acct_c = [0x03u8; 32];

        // 1. Registration order independence: (A, B, C) vs (C, A, B).
        let mut r1 = AssetPolicyRegistry::<8>::new();
        let mut r2 = AssetPolicyRegistry::<8>::new();
        r1.register(asset_a, flags_al, 1_000, 500).unwrap();
        r1.register(asset_b, flags_plain, 0, 100).unwrap();
        r1.register(asset_c, flags_al, 2_000, 200).unwrap();

        r2.register(asset_c, flags_al, 2_000, 200).unwrap();
        r2.register(asset_a, flags_al, 1_000, 500).unwrap();
        r2.register(asset_b, flags_plain, 0, 100).unwrap();
        assert_eq!(r1.state_root(), r2.state_root());

        // 2. Allowlist add/remove history independence:
        //    add(A), add(B), add(C), remove(A) vs add(C), add(B).
        r1.allowlist_add(&asset_a, acct_a).unwrap();
        r1.allowlist_add(&asset_a, acct_b).unwrap();
        r1.allowlist_add(&asset_a, acct_c).unwrap();
        r1.allowlist_remove(&asset_a, &acct_a).unwrap();

        r2.allowlist_add(&asset_a, acct_c).unwrap();
        r2.allowlist_add(&asset_a, acct_b).unwrap();

        assert_eq!(r1.get(&asset_a), r2.get(&asset_a));
        assert_eq!(r1.state_root(), r2.state_root());

        // 3. Distinct allowlist membership still produces distinct roots.
        r2.allowlist_add(&asset_a, acct_a).unwrap();
        assert_ne!(r1.state_root(), r2.state_root());
        assert!(r1.check_all_invariants());
        assert!(r2.check_all_invariants());
    }

    #[test]
    fn test_med_a02_legacy_unbound_dust_exits_never_permanently_wedge_table() {
        let mut t = SubnetAssetTurnstile::<4, 4>::new_with_retention(7, test_asset(0xAA), 60, 600);
        t.deposit(10_000).unwrap();

        // Fill all 4 slots with legacy `TeleportNullifier::derive` (`issued_secs: None`) exits.
        for i in 0..4u64 {
            let nf = test_nullifier(500 + i);
            assert!(nf.issued_secs().is_none());
            let pending = t.initiate_exit(nf, 1, 1_000).unwrap();
            assert_eq!(pending.nullifier.issued_secs(), Some(1_000));
            t.finalize_exit(nf, 1_060).unwrap();
        }
        assert_eq!(t.spent_nullifier_count(), 4);
        assert!(t.check_invariants());
        assert_eq!(t.deposit(1), Err(MultiAssetTurnstileError::NullifierTableFull));

        // Once retention elapses (t = 1601), 100% of legacy entries are evicted (Lean Theorem 8 parity).
        assert_eq!(t.prune_expired_nullifiers(1_601), 4);
        assert_eq!(t.spent_nullifier_count(), 0);
        assert_eq!(t.deposit_at(100, 1_700), Ok(10_096));
        assert!(t.check_invariants());

        // Strict timestamped refund paths unconditionally reject unbound nullifiers.
        assert_eq!(
            t.record_refund(test_nullifier(999), 10, 1_700),
            Err(MultiAssetTurnstileError::UnboundNullifier)
        );
        assert_eq!(
            t.record_refund_at(test_nullifier(999), 10, 1_700),
            Err(MultiAssetTurnstileError::UnboundNullifier)
        );
    }

    #[test]
    fn test_low_a01_drain_only_unset_latches_sequenced_and_blocks_hash_mixing() {
        // Fresh Unset turnstile frozen directly into DrainOnly.
        let mut t = SubnetAssetTurnstile::<4, 4>::new_with_retention(9, test_asset(0xDD), 60, 600);
        t.deposit(1_000).unwrap();
        assert_eq!(t.replay_mode(), TurnstileReplayMode::Unset);
        t.freeze_subnet();
        assert!(t.is_drain_only());

        // First sequenced refund in DrainOnly MUST latch replay_mode = Sequenced.
        assert_eq!(t.record_refund_sequenced(0, 400), Ok(400));
        assert_eq!(t.replay_mode(), TurnstileReplayMode::Sequenced);

        // Subsequent hash-nullifier refunds MUST be rejected with ReplayModeMismatch.
        assert_eq!(
            t.record_refund(test_refund_nullifier_ts(1, 2_000), 100, 2_000),
            Err(MultiAssetTurnstileError::ReplayModeMismatch)
        );
        assert_eq!(
            t.record_refund_at(test_refund_nullifier_ts(1, 2_000), 100, 2_000),
            Err(MultiAssetTurnstileError::ReplayModeMismatch)
        );

        // Remaining balance drains cleanly via Sequenced path.
        assert_eq!(t.record_refund_sequenced(1, 600), Ok(1_000));
        assert_eq!(t.escrowed_balance(), 0);
        assert!(t.check_invariants());
    }
}
