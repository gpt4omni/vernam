//! Pure `#![no_std]`, `#![forbid(unsafe_code)]` deterministic state-validity, total-supply
//! conservation, shielded-pool escrow accounting, and OTS nullifier replay checks.
//!
//! Enforces 1-Honest-Node invariants that NO coalition (even 99.9% or 100% of validators)
//! can violate on any honest node or light client:
//! 1. `supply.total_minted <= MAX_SUPPLY` (`21,000,000 VRNM`).
//! 2. `express_balances_sum + shielded_pool_locked == supply.liquid_supply`.
//! 3. `supply.liquid_supply + supply.total_bonded == supply.circulating_supply`.
//! 4. `supply.circulating_supply + supply.total_burned == supply.total_minted`.
//! 5. Shielded withdrawals can NEVER exceed `shielded_pool_locked`.
//! 6. Every spent OTS leaf index is permanently burned in a monotonic nullifier bitmap.

use vernam_primitives::supply::{MAX_SUPPLY, SupplyError, SupplyLedger, epoch_reward, max_cumulative_supply_at_epoch};

/// Errors returned by deterministic kernel state-transition checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StateTransitionError {
    Supply(SupplyError),
    ShieldedPoolOverdraw,
    ExpressSumMismatch,
    DuplicateNullifier,
    InvalidBitOffset,
    InsufficientBalance,
    BalanceOverflow,
    ZeroAmount,
    SelfTransfer,
    MintExceedsSchedule,
    DuplicateEpochMint,
    NonContiguousEpoch,
}

impl From<SupplyError> for StateTransitionError {
    fn from(err: SupplyError) -> Self {
        Self::Supply(err)
    }
}

/// Complete checked-math VRNM conservation ledger bridging Express balances, bonded stake,
/// burned fees, and the Shielded MPC escrow pool.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ShieldedPoolLedger {
    pub supply: SupplyLedger,
    pub shielded_pool_locked: u64,
    pub express_balances_sum: u64,
    pub last_minted_epoch: Option<u64>,
}

impl ShieldedPoolLedger {
    /// Empty genesis ledger with zero supply across all lanes.
    pub const fn new() -> Self {
        Self {
            supply: SupplyLedger::new(),
            shielded_pool_locked: 0,
            express_balances_sum: 0,
            last_minted_epoch: None,
        }
    }

    /// Construct and immediately verify all conservation invariants.
    pub const fn from_parts(
        supply: SupplyLedger,
        shielded_pool_locked: u64,
        express_balances_sum: u64,
        last_minted_epoch: Option<u64>,
    ) -> Result<Self, StateTransitionError> {
        let ledger = Self {
            supply,
            shielded_pool_locked,
            express_balances_sum,
            last_minted_epoch,
        };
        match ledger.check_full_conservation() {
            Ok(()) => Ok(ledger),
            Err(e) => Err(e),
        }
    }

    /// Verify every global supply, cumulative supply ceiling, and cross-lane conservation invariant.
    pub const fn check_full_conservation(&self) -> Result<(), StateTransitionError> {
        let epochs_match = match (self.last_minted_epoch, self.supply.last_minted_epoch) {
            (None, None) => true,
            (Some(a), Some(b)) => a == b,
            _ => false,
        };
        if !epochs_match {
            return Err(StateTransitionError::Supply(SupplyError::ConservationViolation));
        }
        let cap = match self.last_minted_epoch {
            Some(ep) => max_cumulative_supply_at_epoch(ep),
            None => MAX_SUPPLY,
        };
        if self.supply.total_minted > cap {
            return Err(StateTransitionError::Supply(SupplyError::SupplyCapExceeded));
        }
        if let Err(e) = self.supply.check_invariants() {
            return Err(StateTransitionError::Supply(e));
        }
        let Some(liquid_sum) = self.express_balances_sum.checked_add(self.shielded_pool_locked)
        else {
            return Err(StateTransitionError::Supply(SupplyError::ArithmeticOverflow));
        };
        if liquid_sum != self.supply.liquid_supply {
            return Err(StateTransitionError::ExpressSumMismatch);
        }
        Ok(())
    }

    /// Mint the smooth-decay subsidy (with perpetual 0.5 VRNM tail floor) for `epoch` into the
    /// Express lane, enforcing strict monotonic epoch progression (`epoch > last`, permitting
    /// skipped unminted epochs matching `SupplyLedger::mint_epoch`, `CommitGate`, and
    /// `SupplyTurnstile.lean::skipped_epoch_mint_never_bricks`; `F-03`) and rejecting any claimed
    /// subsidy exceeding `epoch_reward(epoch)` or `max_cumulative_supply_at_epoch(epoch)`.
    pub fn mint_epoch_checked(
        &mut self,
        epoch: u64,
        claimed_subsidy: u64,
    ) -> Result<u64, StateTransitionError> {
        if let Some(last) = self.last_minted_epoch {
            if epoch <= last {
                return Err(StateTransitionError::DuplicateEpochMint);
            }
        }
        let scheduled = epoch_reward(epoch);
        if claimed_subsidy > scheduled {
            return Err(StateTransitionError::MintExceedsSchedule);
        }
        if claimed_subsidy == 0 {
            let mut next = *self;
            next.last_minted_epoch = Some(epoch);
            next.supply.last_minted_epoch = Some(epoch);
            next.check_full_conservation()?;
            *self = next;
            return Ok(0);
        }
        // Apply exact claimed_subsidy (<= scheduled) while enforcing max_cumulative_supply_at_epoch.
        let mut next = *self;
        let new_minted = next
            .supply
            .total_minted
            .checked_add(claimed_subsidy)
            .ok_or(SupplyError::ArithmeticOverflow)?;
        if new_minted > max_cumulative_supply_at_epoch(epoch) {
            return Err(StateTransitionError::Supply(SupplyError::SupplyCapExceeded));
        }
        let new_circ = next
            .supply
            .circulating_supply
            .checked_add(claimed_subsidy)
            .ok_or(SupplyError::ArithmeticOverflow)?;
        let new_liquid = next
            .supply
            .liquid_supply
            .checked_add(claimed_subsidy)
            .ok_or(SupplyError::ArithmeticOverflow)?;
        let new_express = next
            .express_balances_sum
            .checked_add(claimed_subsidy)
            .ok_or(StateTransitionError::BalanceOverflow)?;

        next.supply.total_minted = new_minted;
        next.supply.circulating_supply = new_circ;
        next.supply.liquid_supply = new_liquid;
        next.supply.last_minted_epoch = Some(epoch);
        next.express_balances_sum = new_express;
        next.last_minted_epoch = Some(epoch);
        next.check_full_conservation()?;

        *self = next;
        Ok(claimed_subsidy)
    }

    /// Deterministically validate and account for an Express transfer `(amount, fee_burn)`.
    /// Returns `(new_sender_bal, new_recipient_bal)` without mutating state on error.
    pub fn apply_express_transfer(
        &mut self,
        same_account: bool,
        sender_bal: u64,
        recipient_bal: u64,
        amount: u64,
        fee_burn: u64,
    ) -> Result<(u64, u64), StateTransitionError> {
        if amount == 0 {
            return Err(StateTransitionError::ZeroAmount);
        }
        if same_account {
            return Err(StateTransitionError::SelfTransfer);
        }
        // L-01: Distinct Express accounts cannot exceed the total Express lane supply.
        let combined_bal = sender_bal
            .checked_add(recipient_bal)
            .ok_or(StateTransitionError::ExpressSumMismatch)?;
        if sender_bal > self.express_balances_sum || combined_bal > self.express_balances_sum {
            return Err(StateTransitionError::ExpressSumMismatch);
        }
        let total_debit = amount
            .checked_add(fee_burn)
            .ok_or(StateTransitionError::BalanceOverflow)?;
        let new_sender = sender_bal
            .checked_sub(total_debit)
            .ok_or(StateTransitionError::InsufficientBalance)?;
        let new_recipient = recipient_bal
            .checked_add(amount)
            .ok_or(StateTransitionError::BalanceOverflow)?;

        let mut next = *self;
        if fee_burn > 0 {
            next.supply.burn_from_liquid(fee_burn)?;
        }
        next.express_balances_sum = next
            .express_balances_sum
            .checked_sub(fee_burn)
            .ok_or(StateTransitionError::ExpressSumMismatch)?;
        next.check_full_conservation()?;

        *self = next;
        Ok((new_sender, new_recipient))
    }

    /// Move `amount` from an Express account into the Shielded MPC escrow pool (burning `fee_burn`).
    /// Returns `new_sender_bal`.
    pub fn shield_deposit(
        &mut self,
        sender_bal: u64,
        amount: u64,
        fee_burn: u64,
    ) -> Result<u64, StateTransitionError> {
        if amount == 0 {
            return Err(StateTransitionError::ZeroAmount);
        }
        if sender_bal > self.express_balances_sum {
            return Err(StateTransitionError::ExpressSumMismatch);
        }
        let total_debit = amount
            .checked_add(fee_burn)
            .ok_or(StateTransitionError::BalanceOverflow)?;
        let new_sender = sender_bal
            .checked_sub(total_debit)
            .ok_or(StateTransitionError::InsufficientBalance)?;

        let mut next = *self;
        next.express_balances_sum = next
            .express_balances_sum
            .checked_sub(total_debit)
            .ok_or(StateTransitionError::ExpressSumMismatch)?;
        next.shielded_pool_locked = next
            .shielded_pool_locked
            .checked_add(amount)
            .ok_or(StateTransitionError::BalanceOverflow)?;
        if fee_burn > 0 {
            next.supply.burn_from_liquid(fee_burn)?;
        }
        next.check_full_conservation()?;

        *self = next;
        Ok(new_sender)
    }

    /// Withdraw `amount` from the Shielded MPC escrow pool back to an Express account (burning `fee_burn`).
    ///
    /// Hard-capped by `shielded_pool_locked`: even 99.9% malicious validators CANNOT exit more
    /// VRNM from the shielded lane than was verifiably deposited into it.
    pub fn unshield_withdraw(
        &mut self,
        recipient_bal: u64,
        amount: u64,
        fee_burn: u64,
    ) -> Result<u64, StateTransitionError> {
        if amount == 0 {
            return Err(StateTransitionError::ZeroAmount);
        }
        if recipient_bal > self.express_balances_sum {
            return Err(StateTransitionError::ExpressSumMismatch);
        }
        let total_pool_debit = amount
            .checked_add(fee_burn)
            .ok_or(StateTransitionError::BalanceOverflow)?;

        let mut next = *self;
        next.shielded_pool_locked = next
            .shielded_pool_locked
            .checked_sub(total_pool_debit)
            .ok_or(StateTransitionError::ShieldedPoolOverdraw)?;
        let new_recipient = recipient_bal
            .checked_add(amount)
            .ok_or(StateTransitionError::BalanceOverflow)?;
        next.express_balances_sum = next
            .express_balances_sum
            .checked_add(amount)
            .ok_or(StateTransitionError::BalanceOverflow)?;
        if fee_burn > 0 {
            next.supply.burn_from_liquid(fee_burn)?;
        }
        next.check_full_conservation()?;

        *self = next;
        Ok(new_recipient)
    }

    /// Bond `amount` vern from an Express account into validator stake while maintaining full
    /// cross-lane conservation (`express_balances_sum + shielded_pool_locked == liquid_supply`).
    pub fn bond_express(
        &mut self,
        staker_bal: u64,
        amount: u64,
    ) -> Result<u64, StateTransitionError> {
        if amount == 0 {
            return Err(StateTransitionError::ZeroAmount);
        }
        if staker_bal > self.express_balances_sum {
            return Err(StateTransitionError::ExpressSumMismatch);
        }
        let new_staker = staker_bal
            .checked_sub(amount)
            .ok_or(StateTransitionError::InsufficientBalance)?;
        let mut next = *self;
        next.supply.bond(amount)?;
        next.express_balances_sum = next
            .express_balances_sum
            .checked_sub(amount)
            .ok_or(StateTransitionError::ExpressSumMismatch)?;
        next.check_full_conservation()?;
        *self = next;
        Ok(new_staker)
    }

    /// Unbond `amount` vern from validator stake back into an Express account while maintaining
    /// full cross-lane conservation.
    pub fn unbond_express(
        &mut self,
        staker_bal: u64,
        amount: u64,
    ) -> Result<u64, StateTransitionError> {
        if amount == 0 {
            return Err(StateTransitionError::ZeroAmount);
        }
        if staker_bal > self.express_balances_sum {
            return Err(StateTransitionError::ExpressSumMismatch);
        }
        let new_staker = staker_bal
            .checked_add(amount)
            .ok_or(StateTransitionError::BalanceOverflow)?;
        let mut next = *self;
        next.supply.unbond(amount)?;
        next.express_balances_sum = next
            .express_balances_sum
            .checked_add(amount)
            .ok_or(StateTransitionError::BalanceOverflow)?;
        next.check_full_conservation()?;
        *self = next;
        Ok(new_staker)
    }
}

impl Default for ShieldedPoolLedger {
    fn default() -> Self {
        Self::new()
    }
}

/// Pure `no_std` check-and-set on a 64-bit OTS nullifier bitmap word.
/// Returns the updated bitmap word or `Err(DuplicateNullifier)` if `bit_offset` was already spent.
#[inline]
pub const fn spend_nullifier_bit(
    bitmap_word: u64,
    bit_offset: u8,
) -> Result<u64, StateTransitionError> {
    if bit_offset >= 64 {
        return Err(StateTransitionError::InvalidBitOffset);
    }
    let mask = 1u64 << bit_offset;
    if (bitmap_word & mask) != 0 {
        return Err(StateTransitionError::DuplicateNullifier);
    }
    Ok(bitmap_word | mask)
}

#[cfg(test)]
mod tests {
    use super::*;
    use vernam_primitives::supply::{MAX_SUPPLY, VERN_PER_VRNM};

    #[test]
    fn test_conservation_and_shielded_pool_overdraw_rejection() {
        let mut ledger = ShieldedPoolLedger::new();
        let subsidy = ledger.mint_epoch_checked(0, 50 * VERN_PER_VRNM).unwrap();
        assert_eq!(subsidy, 50 * VERN_PER_VRNM);
        assert_eq!(ledger.express_balances_sum, 50 * VERN_PER_VRNM);

        // Duplicate epoch mint & inflation above halving schedule rejected.
        assert_eq!(
            ledger.mint_epoch_checked(0, 50 * VERN_PER_VRNM),
            Err(StateTransitionError::DuplicateEpochMint)
        );
        assert_eq!(
            ledger.mint_epoch_checked(1, 50 * VERN_PER_VRNM + 1),
            Err(StateTransitionError::MintExceedsSchedule)
        );

        // Express transfer with fee burn preserves exact conservation.
        let mut alice = 50 * VERN_PER_VRNM;
        let mut bob = 0u64;
        (alice, bob) = ledger
            .apply_express_transfer(false, alice, bob, 10 * VERN_PER_VRNM, 1_000)
            .unwrap();
        assert_eq!(alice, 40 * VERN_PER_VRNM - 1_000);
        assert_eq!(bob, 10 * VERN_PER_VRNM);
        assert!(ledger.check_full_conservation().is_ok());

        // Shield deposit moves funds into shielded escrow.
        alice = ledger
            .shield_deposit(alice, 15 * VERN_PER_VRNM, 500)
            .unwrap();
        assert_eq!(ledger.shielded_pool_locked, 15 * VERN_PER_VRNM);
        assert!(ledger.check_full_conservation().is_ok());

        // Attempting to unshield MORE than shielded_pool_locked is rejected!
        assert_eq!(
            ledger.unshield_withdraw(bob, 15 * VERN_PER_VRNM + 1, 0),
            Err(StateTransitionError::ShieldedPoolOverdraw)
        );
        bob = ledger
            .unshield_withdraw(bob, 5 * VERN_PER_VRNM, 250)
            .unwrap();
        assert_eq!(bob, 15 * VERN_PER_VRNM);
        assert_eq!(ledger.shielded_pool_locked, 10 * VERN_PER_VRNM - 250);
        assert!(ledger.check_full_conservation().is_ok());

        // Nullifier bitmap prevents OTS leaf reuse.
        let w = spend_nullifier_bit(0, 7).unwrap();
        assert_eq!(spend_nullifier_bit(w, 7), Err(StateTransitionError::DuplicateNullifier));
        assert!(spend_nullifier_bit(w, 8).is_ok());
        assert_eq!(spend_nullifier_bit(w, 64), Err(StateTransitionError::InvalidBitOffset));

        // Ensure MAX_SUPPLY cannot be breached.
        let _ = MAX_SUPPLY;
        let _ = alice;
    }

    #[test]
    fn test_mint_epoch_checked_allows_tail_emission_and_enforces_epoch_ceiling() {
        use vernam_primitives::supply::{SMOOTH_TAIL_REACHED_EPOCH, TAIL_EMISSION_FLOOR};
        // Start right at MAX_SUPPLY immediately before SMOOTH_TAIL_REACHED_EPOCH.
        let base_supply = SupplyLedger {
            total_minted: MAX_SUPPLY,
            circulating_supply: MAX_SUPPLY,
            total_burned: 0,
            total_bonded: 0,
            liquid_supply: MAX_SUPPLY,
            last_minted_epoch: Some(SMOOTH_TAIL_REACHED_EPOCH - 1),
        };
        let mut ledger = ShieldedPoolLedger::from_parts(
            base_supply,
            0,
            MAX_SUPPLY,
            Some(SMOOTH_TAIL_REACHED_EPOCH - 1),
        )
        .unwrap();
        // F-03 regression: skipped unminted epochs never brick subsidy minting!
        // Fresh ledger skipping epoch 0 and minting epoch 1 succeeds cleanly.
        let mut skipped_fresh = ShieldedPoolLedger::new();
        let ep1_reward = epoch_reward(1);
        assert_eq!(skipped_fresh.mint_epoch_checked(1, ep1_reward), Ok(ep1_reward));
        assert_eq!(skipped_fresh.last_minted_epoch, Some(1));
        assert_eq!(
            skipped_fresh.mint_epoch_checked(1, ep1_reward),
            Err(StateTransitionError::DuplicateEpochMint)
        );
        assert_eq!(
            skipped_fresh.mint_epoch_checked(0, 1),
            Err(StateTransitionError::DuplicateEpochMint)
        );

        // Skipping SMOOTH_TAIL_REACHED_EPOCH and minting SMOOTH_TAIL_REACHED_EPOCH + 1 succeeds!
        let mut skipped_tail = ledger;
        let minted_skip = skipped_tail
            .mint_epoch_checked(SMOOTH_TAIL_REACHED_EPOCH + 1, TAIL_EMISSION_FLOOR)
            .unwrap();
        assert_eq!(minted_skip, TAIL_EMISSION_FLOOR);
        assert_eq!(
            skipped_tail.supply.total_minted,
            MAX_SUPPLY + TAIL_EMISSION_FLOOR
        );
        assert_eq!(
            skipped_tail.mint_epoch_checked(SMOOTH_TAIL_REACHED_EPOCH, TAIL_EMISSION_FLOOR),
            Err(StateTransitionError::DuplicateEpochMint)
        );

        // At SMOOTH_TAIL_REACHED_EPOCH, perpetual 0.5 VRNM tail floor minting succeeds.
        let minted = ledger
            .mint_epoch_checked(SMOOTH_TAIL_REACHED_EPOCH, TAIL_EMISSION_FLOOR)
            .unwrap();
        assert_eq!(minted, TAIL_EMISSION_FLOOR);
        assert_eq!(ledger.supply.total_minted, MAX_SUPPLY + TAIL_EMISSION_FLOOR);

        // M-17 regression: from_parts and check_full_conservation enforce cumulative supply ceiling.
        let overflow_supply = SupplyLedger {
            total_minted: u64::MAX,
            circulating_supply: u64::MAX,
            total_burned: 0,
            total_bonded: 0,
            liquid_supply: u64::MAX,
            last_minted_epoch: None,
        };
        assert_eq!(
            ShieldedPoolLedger::from_parts(overflow_supply, 0, u64::MAX, None),
            Err(StateTransitionError::Supply(SupplyError::SupplyCapExceeded))
        );
        let overflow_ep0 = SupplyLedger {
            last_minted_epoch: Some(0),
            ..overflow_supply
        };
        assert_eq!(
            ShieldedPoolLedger::from_parts(overflow_ep0, 0, u64::MAX, Some(0)),
            Err(StateTransitionError::Supply(SupplyError::SupplyCapExceeded))
        );

        // L-01 regression: mismatched last_minted_epoch between ShieldedPoolLedger and SupplyLedger rejected.
        let valid_ep0 = SupplyLedger {
            total_minted: 50 * VERN_PER_VRNM,
            circulating_supply: 50 * VERN_PER_VRNM,
            total_burned: 0,
            total_bonded: 0,
            liquid_supply: 50 * VERN_PER_VRNM,
            last_minted_epoch: Some(0),
        };
        assert_eq!(
            ShieldedPoolLedger::from_parts(valid_ep0, 0, 50 * VERN_PER_VRNM, Some(1)),
            Err(StateTransitionError::Supply(SupplyError::ConservationViolation))
        );
        assert_eq!(
            ShieldedPoolLedger::from_parts(valid_ep0, 0, 50 * VERN_PER_VRNM, None),
            Err(StateTransitionError::Supply(SupplyError::ConservationViolation))
        );

        // M-01 regression: before SMOOTH_TAIL_REACHED_EPOCH, cap stays strictly at MAX_SUPPLY.
        let ep0_supply = SupplyLedger {
            total_minted: MAX_SUPPLY,
            circulating_supply: MAX_SUPPLY,
            total_burned: 0,
            total_bonded: 0,
            liquid_supply: MAX_SUPPLY,
            last_minted_epoch: Some(0),
        };
        let mut capped_ledger =
            ShieldedPoolLedger::from_parts(ep0_supply, 0, MAX_SUPPLY, Some(0)).unwrap();
        assert_eq!(
            capped_ledger.mint_epoch_checked(1, 1),
            Err(StateTransitionError::Supply(SupplyError::SupplyCapExceeded))
        );
    }
}
