//! Checked-math `VRNM` smooth continuous decay curve, perpetual tail emission floor,
//! 20% permanent fee burn, and exact conservation invariant kernel (`no_std`, zero `unsafe`,
//! panic-free).
//!
//! Aligned bit-for-bit with `src/tokenomics.rs` (H-27):
//! - Initial epoch subsidy: `50 VRNM` (`5_000_000_000 vern`)
//! - Smooth per-epoch decay: `r_{e+1} = r_e * (1 - 2^-14)` via Q60 integer exponentiation
//! - Perpetual security budget floor: `0.5 VRNM` (`50_000_000 vern`) (`TAIL_EMISSION_FLOOR`)
//! - Permanent 20% fee burn (`DEFAULT_FEE_BURN_BPS = 2_000` / `10_000`)
//! - Exact conservation across every transition:
//!   `circulating_supply + total_burned == total_minted`
//!   `liquid_supply + total_bonded == circulating_supply`

/// Base unit subdivision: `1 VRNM = 100,000,000 vern`.
pub const VERN_PER_VRNM: u64 = 100_000_000;

/// Initial emission reference scale: 21,000,000 VRNM (`2_100_000_000_000_000 vern`).
pub const MAX_SUPPLY: u64 = 21_000_000 * VERN_PER_VRNM;

/// Alias documenting `MAX_SUPPLY` as the initial emission reference scale.
pub const INITIAL_EMISSION_REFERENCE: u64 = MAX_SUPPLY;

/// Legacy halving era length retained as a reference constant.
pub const EPOCHS_PER_HALVING: u64 = 210_000;

/// Initial epoch subsidy: 50 VRNM (`5_000_000_000 vern`).
pub const INITIAL_EPOCH_REWARD: u64 = 50 * VERN_PER_VRNM;

/// Perpetual tail emission floor: 0.5 VRNM (`50_000_000 vern`) per epoch.
pub const TAIL_EMISSION_FLOOR: u64 = 50_000_000;

/// Integer fixed-point per-epoch smooth decay shift (`r_{e+1} = r_e * (1 - 2^-14)`).
pub const SMOOTH_DECAY_SHIFT: u32 = 14;

/// Fixed-point Q60 scale (`2^60`) used for overflow-free deterministic integer exponentiation.
const SMOOTH_DECAY_Q60_SCALE: u128 = 1u128 << 60;

/// Single-epoch Q60 decay multiplier (`1 - 2^-14` in Q60).
const SMOOTH_DECAY_Q60_STEP: u128 =
    SMOOTH_DECAY_Q60_SCALE - (SMOOTH_DECAY_Q60_SCALE >> SMOOTH_DECAY_SHIFT);

/// Epoch beyond which `(1 - 2^-14)^epoch * INITIAL_EPOCH_REWARD` is guaranteed below
/// `TAIL_EMISSION_FLOOR` (`ln(100) * 2^14 ~= 75_451` epochs).
pub const SMOOTH_TAIL_REACHED_EPOCH: u64 = 80_000;

/// Basis-point denominator (100% = 10,000 bps).
pub const BPS_DENOMINATOR: u16 = 10_000;

/// Default fee burn ratio: 20% permanently burned (`2_000` bps), 80% distributed to validators.
pub const DEFAULT_FEE_BURN_BPS: u16 = 2_000;

/// Errors produced by supply accounting transitions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SupplyError {
    SupplyCapExceeded,
    InsufficientLiquidSupply,
    InsufficientBondedSupply,
    ArithmeticOverflow,
    ConservationViolation,
    DuplicateEpochMint,
    NonContiguousEpoch,
}

/// Deterministic integer-only Q60 exponentiation `(1 - 2^-14)^exp` (zero floating point,
/// zero overflow, O(log exp) worst-case, O(1) once tail floor is reached).
#[inline]
const fn smooth_decay_factor_q60(epoch: u64) -> u128 {
    if epoch == 0 {
        return SMOOTH_DECAY_Q60_SCALE;
    }
    if epoch >= SMOOTH_TAIL_REACHED_EPOCH {
        return 0;
    }
    let mut acc: u128 = SMOOTH_DECAY_Q60_SCALE;
    let mut base: u128 = SMOOTH_DECAY_Q60_STEP;
    let mut exp: u64 = epoch;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = (acc * base) >> 60;
        }
        base = (base * base) >> 60;
        exp >>= 1;
    }
    acc
}

/// Deterministic integer-only smooth continuous decay epoch reward with perpetual
/// `0.5 VRNM` (`TAIL_EMISSION_FLOOR`) security budget floor.
#[inline]
pub const fn smooth_epoch_reward(epoch: u64) -> u64 {
    if epoch == 0 {
        return INITIAL_EPOCH_REWARD;
    }
    if epoch >= SMOOTH_TAIL_REACHED_EPOCH {
        return TAIL_EMISSION_FLOOR;
    }
    let factor = smooth_decay_factor_q60(epoch);
    let decayed = (((INITIAL_EPOCH_REWARD as u128) * factor) >> 60) as u64;
    if decayed < TAIL_EMISSION_FLOOR {
        TAIL_EMISSION_FLOOR
    } else {
        decayed
    }
}

/// Canonical epoch issuance in `vern`: delegates directly to [`smooth_epoch_reward`].
#[inline]
pub const fn epoch_reward(epoch: u64) -> u64 {
    smooth_epoch_reward(epoch)
}

/// Cumulative smooth-decay issuance over the initial transition window
/// `0..SMOOTH_TAIL_REACHED_EPOCH` before steady-state perpetual `TAIL_EMISSION_FLOOR`.
pub const fn total_scheduled_issuance() -> u64 {
    let mut total: u64 = 0;
    let mut ep: u64 = 0;
    while ep < SMOOTH_TAIL_REACHED_EPOCH {
        total = total.saturating_add(smooth_epoch_reward(ep));
        ep += 1;
    }
    total
}

/// Upper bound on cumulative minted supply at `epoch` (`MAX_SUPPLY` initial reference plus
/// perpetual `TAIL_EMISSION_FLOOR` allowance only for epochs at or past
/// `SMOOTH_TAIL_REACHED_EPOCH`, closing M-01).
#[inline]
pub const fn max_cumulative_supply_at_epoch(epoch: u64) -> u64 {
    if epoch < SMOOTH_TAIL_REACHED_EPOCH {
        MAX_SUPPLY
    } else {
        let tail_epochs = (epoch - SMOOTH_TAIL_REACHED_EPOCH).saturating_add(1);
        MAX_SUPPLY.saturating_add(tail_epochs.saturating_mul(TAIL_EMISSION_FLOOR))
    }
}

/// Split a transaction fee into `(burned_amount, validator_reward_amount)` using the canonical
/// permanent 20% fee burn (`DEFAULT_FEE_BURN_BPS = 2_000` / `10_000`).
#[inline]
pub const fn split_fee_burn(fee_amount: u64) -> (u64, u64) {
    let burned = (((fee_amount as u128) * (DEFAULT_FEE_BURN_BPS as u128))
        / (BPS_DENOMINATOR as u128)) as u64;
    (burned, fee_amount - burned)
}

/// Pure checked-math VRNM supply conservation state.
///
/// Invariants preserved across every transition:
/// 1. `circulating_supply + total_burned == total_minted`
/// 2. `liquid_supply + total_bonded == circulating_supply`
/// 3. `total_minted <= max_cumulative_supply_at_epoch(epoch)` on epoch-bound mints
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SupplyLedger {
    pub total_minted: u64,
    pub circulating_supply: u64,
    pub total_burned: u64,
    pub total_bonded: u64,
    pub liquid_supply: u64,
    pub last_minted_epoch: Option<u64>,
}

impl SupplyLedger {
    /// Create an empty genesis supply ledger.
    pub const fn new() -> Self {
        Self {
            total_minted: 0,
            circulating_supply: 0,
            total_burned: 0,
            total_bonded: 0,
            liquid_supply: 0,
            last_minted_epoch: None,
        }
    }

    /// Explicitly verify exact supply conservation invariants.
    pub const fn check_invariants(&self) -> Result<(), SupplyError> {
        let Some(minted_check) = self.circulating_supply.checked_add(self.total_burned) else {
            return Err(SupplyError::ArithmeticOverflow);
        };
        if minted_check != self.total_minted {
            return Err(SupplyError::ConservationViolation);
        }
        let Some(circ_check) = self.liquid_supply.checked_add(self.total_bonded) else {
            return Err(SupplyError::ArithmeticOverflow);
        };
        if circ_check != self.circulating_supply {
            return Err(SupplyError::ConservationViolation);
        }
        Ok(())
    }

    /// Explicitly verify exact conservation AND the epoch-indexed cumulative supply ceiling.
    pub const fn check_invariants_at_epoch(&self, epoch: u64) -> Result<(), SupplyError> {
        if self.total_minted > max_cumulative_supply_at_epoch(epoch) {
            return Err(SupplyError::SupplyCapExceeded);
        }
        self.check_invariants()
    }

    /// Mint the smooth-decay epoch subsidy (with permanent `TAIL_EMISSION_FLOOR`) into
    /// `liquid_supply`, enforcing contiguous epoch progression (`epoch == last + 1`, or `0` on
    /// first mint), `<= max_cumulative_supply_at_epoch(epoch)`, and exact conservation (M-01).
    pub fn mint_epoch(&mut self, epoch: u64) -> Result<u64, SupplyError> {
        let expected_epoch = match self.last_minted_epoch {
            Some(last) => {
                if epoch <= last {
                    return Err(SupplyError::DuplicateEpochMint);
                }
                last.checked_add(1).ok_or(SupplyError::NonContiguousEpoch)?
            }
            None => 0,
        };
        if epoch != expected_epoch {
            return Err(SupplyError::NonContiguousEpoch);
        }
        let subsidy = epoch_reward(epoch);
        let new_minted = self
            .total_minted
            .checked_add(subsidy)
            .ok_or(SupplyError::ArithmeticOverflow)?;
        if new_minted > max_cumulative_supply_at_epoch(epoch) {
            return Err(SupplyError::SupplyCapExceeded);
        }
        let new_circ = self
            .circulating_supply
            .checked_add(subsidy)
            .ok_or(SupplyError::ArithmeticOverflow)?;
        let new_liquid = self
            .liquid_supply
            .checked_add(subsidy)
            .ok_or(SupplyError::ArithmeticOverflow)?;

        let mut next = *self;
        next.total_minted = new_minted;
        next.circulating_supply = new_circ;
        next.liquid_supply = new_liquid;
        next.last_minted_epoch = Some(epoch);
        next.check_invariants_at_epoch(epoch)?;
        *self = next;
        Ok(subsidy)
    }

    /// Apply a transaction fee from `liquid_supply`, permanently burning 20% and returning
    /// `(burned, validator_share)` while preserving exact `circulating + burned == minted`.
    pub fn apply_fee_burn(&mut self, fee_amount: u64) -> Result<(u64, u64), SupplyError> {
        if self.liquid_supply < fee_amount {
            return Err(SupplyError::InsufficientLiquidSupply);
        }
        let (burned, validator_share) = split_fee_burn(fee_amount);
        self.burn_from_liquid(burned)?;
        Ok((burned, validator_share))
    }

    /// Lock `amount` vern from `liquid_supply` into `total_bonded`.
    pub fn bond(&mut self, amount: u64) -> Result<(), SupplyError> {
        let new_liquid = self
            .liquid_supply
            .checked_sub(amount)
            .ok_or(SupplyError::InsufficientLiquidSupply)?;
        let new_bonded = self
            .total_bonded
            .checked_add(amount)
            .ok_or(SupplyError::ArithmeticOverflow)?;
        let mut next = *self;
        next.liquid_supply = new_liquid;
        next.total_bonded = new_bonded;
        next.check_invariants()?;
        *self = next;
        Ok(())
    }

    /// Release `amount` vern from `total_bonded` back into `liquid_supply`.
    pub fn unbond(&mut self, amount: u64) -> Result<(), SupplyError> {
        let new_bonded = self
            .total_bonded
            .checked_sub(amount)
            .ok_or(SupplyError::InsufficientBondedSupply)?;
        let new_liquid = self
            .liquid_supply
            .checked_add(amount)
            .ok_or(SupplyError::ArithmeticOverflow)?;
        let mut next = *self;
        next.total_bonded = new_bonded;
        next.liquid_supply = new_liquid;
        next.check_invariants()?;
        *self = next;
        Ok(())
    }

    /// Permanently burn `amount` vern from `liquid_supply` (e.g., 20% fee burn).
    pub fn burn_from_liquid(&mut self, amount: u64) -> Result<(), SupplyError> {
        let new_liquid = self
            .liquid_supply
            .checked_sub(amount)
            .ok_or(SupplyError::InsufficientLiquidSupply)?;
        let new_circ = self
            .circulating_supply
            .checked_sub(amount)
            .ok_or(SupplyError::ConservationViolation)?;
        let new_burned = self
            .total_burned
            .checked_add(amount)
            .ok_or(SupplyError::ArithmeticOverflow)?;
        let mut next = *self;
        next.liquid_supply = new_liquid;
        next.circulating_supply = new_circ;
        next.total_burned = new_burned;
        next.check_invariants()?;
        *self = next;
        Ok(())
    }

    /// Permanently slash and burn `amount` vern from `total_bonded`.
    pub fn slash_and_burn_bond(&mut self, amount: u64) -> Result<(), SupplyError> {
        let new_bonded = self
            .total_bonded
            .checked_sub(amount)
            .ok_or(SupplyError::InsufficientBondedSupply)?;
        let new_circ = self
            .circulating_supply
            .checked_sub(amount)
            .ok_or(SupplyError::ConservationViolation)?;
        let new_burned = self
            .total_burned
            .checked_add(amount)
            .ok_or(SupplyError::ArithmeticOverflow)?;
        let mut next = *self;
        next.total_bonded = new_bonded;
        next.circulating_supply = new_circ;
        next.total_burned = new_burned;
        next.check_invariants()?;
        *self = next;
        Ok(())
    }
}

impl Default for SupplyLedger {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_smooth_decay_tail_floor_fee_burn_and_conservation() {
        assert_eq!(epoch_reward(0), 50 * VERN_PER_VRNM);
        // Smooth decay starts immediately at epoch 1 (matching src/tokenomics.rs bit-for-bit).
        let ep1 = epoch_reward(1);
        assert!(ep1 < INITIAL_EPOCH_REWARD);
        assert!(ep1 > 49_9900_0000);
        // Strictly monotonic non-increasing down to permanent 0.5 VRNM TAIL_EMISSION_FLOOR.
        let ep1000 = epoch_reward(1_000);
        let ep10000 = epoch_reward(10_000);
        assert!(ep1000 < ep1);
        assert!(ep10000 < ep1000);
        assert_eq!(epoch_reward(SMOOTH_TAIL_REACHED_EPOCH), TAIL_EMISSION_FLOOR);
        assert_eq!(epoch_reward(EPOCHS_PER_HALVING * 64), TAIL_EMISSION_FLOOR);
        assert!(total_scheduled_issuance() > 0);

        let mut ledger = SupplyLedger::new();
        let minted = ledger.mint_epoch(0).unwrap();
        assert_eq!(minted, 50 * VERN_PER_VRNM);
        ledger.bond(20 * VERN_PER_VRNM).unwrap();
        // Permanent 20% fee burn check.
        let (burned_fee, val_fee) = ledger.apply_fee_burn(10 * VERN_PER_VRNM).unwrap();
        assert_eq!(burned_fee, 2 * VERN_PER_VRNM);
        assert_eq!(val_fee, 8 * VERN_PER_VRNM);
        ledger.burn_from_liquid(3 * VERN_PER_VRNM).unwrap();
        ledger.slash_and_burn_bond(10 * VERN_PER_VRNM).unwrap();
        ledger.unbond(10 * VERN_PER_VRNM).unwrap();

        assert_eq!(ledger.total_minted, 50 * VERN_PER_VRNM);
        assert_eq!(ledger.total_burned, 15 * VERN_PER_VRNM);
        assert_eq!(ledger.circulating_supply, 35 * VERN_PER_VRNM);
        assert_eq!(ledger.total_bonded, 0);
        assert_eq!(ledger.liquid_supply, 35 * VERN_PER_VRNM);
        assert!(ledger.check_invariants().is_ok());
        assert!(ledger.check_invariants_at_epoch(0).is_ok());

        // Attempting to exceed epoch-indexed cumulative supply ceiling fails cleanly without mutating state.
        let mut near_cap = SupplyLedger {
            total_minted: MAX_SUPPLY - 1,
            circulating_supply: MAX_SUPPLY - 1,
            total_burned: 0,
            total_bonded: 0,
            liquid_supply: MAX_SUPPLY - 1,
            last_minted_epoch: None,
        };
        assert_eq!(near_cap.mint_epoch(0), Err(SupplyError::SupplyCapExceeded));
        assert_eq!(near_cap.total_minted, MAX_SUPPLY - 1);

        // M-01 regression: repeated same-epoch and non-contiguous mints fail closed.
        assert_eq!(ledger.mint_epoch(0), Err(SupplyError::DuplicateEpochMint));
        assert_eq!(ledger.mint_epoch(2), Err(SupplyError::NonContiguousEpoch));
        assert_eq!(max_cumulative_supply_at_epoch(1), MAX_SUPPLY);
        assert_eq!(
            max_cumulative_supply_at_epoch(SMOOTH_TAIL_REACHED_EPOCH),
            MAX_SUPPLY + TAIL_EMISSION_FLOOR
        );

        // At epoch >= SMOOTH_TAIL_REACHED_EPOCH, perpetual tail emission allowance raises the epoch ceiling.
        let mut tail_ledger = SupplyLedger {
            total_minted: MAX_SUPPLY,
            circulating_supply: MAX_SUPPLY,
            total_burned: 0,
            total_bonded: 0,
            liquid_supply: MAX_SUPPLY,
            last_minted_epoch: Some(SMOOTH_TAIL_REACHED_EPOCH - 1),
        };
        let tail_minted = tail_ledger.mint_epoch(SMOOTH_TAIL_REACHED_EPOCH).unwrap();
        assert_eq!(tail_minted, TAIL_EMISSION_FLOOR);
        assert!(tail_ledger
            .check_invariants_at_epoch(SMOOTH_TAIL_REACHED_EPOCH)
            .is_ok());
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    fn prove_supply_conservation_under_arbitrary_ops() {
        let mut ledger = SupplyLedger::new();
        let epoch: u64 = kani::any();
        let bond_amt: u64 = kani::any();
        let fee_amt: u64 = kani::any();
        let burn_amt: u64 = kani::any();
        let slash_amt: u64 = kani::any();

        let _ = ledger.mint_epoch(epoch);
        let _ = ledger.bond(bond_amt);
        let _ = ledger.apply_fee_burn(fee_amt);
        let _ = ledger.burn_from_liquid(burn_amt);
        let _ = ledger.slash_and_burn_bond(slash_amt);
        assert!(ledger.check_invariants().is_ok());
    }
}
