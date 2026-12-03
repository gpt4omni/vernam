//! Checked-math `VRNM` smooth continuous decay curve, perpetual tail emission floor,
//! 20% permanent fee burn, and exact conservation invariant kernel (`#![no_std]`,
//! `#![forbid(unsafe_code)]`, panic-free).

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

const SMOOTH_DECAY_Q60_SCALE: u128 = 1u128 << 60;
const SMOOTH_DECAY_Q60_STEP: u128 =
    SMOOTH_DECAY_Q60_SCALE - (SMOOTH_DECAY_Q60_SCALE >> SMOOTH_DECAY_SHIFT);

/// Epoch beyond which `(1 - 2^-14)^epoch * INITIAL_EPOCH_REWARD` is guaranteed below
/// `TAIL_EMISSION_FLOOR`.
pub const SMOOTH_TAIL_REACHED_EPOCH: u64 = 80_000;

/// Basis-point denominator (100% = 10,000 bps).
pub const BPS_DENOMINATOR: u16 = 10_000;

/// Default fee burn ratio: 20% permanently burned (`2_000` bps), 80% distributed to validators.
pub const DEFAULT_FEE_BURN_BPS: u16 = 2_000;

/// Minimum Express transaction base fee in `vern` (`HIGH-07`).
pub const MIN_BASE_FEE_VERN: u64 = 10;

/// Minimum creation reserve in `vern` when creating a new Express account (`LOW-R3-01`, `HIGH-07`).
pub const MIN_ACCOUNT_RESERVE_VERN: u64 = 1_000;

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

/// Cumulative smooth-decay issuance over `0..SMOOTH_TAIL_REACHED_EPOCH`.
pub const fn total_scheduled_issuance() -> u64 {
    let mut total: u64 = 0;
    let mut ep: u64 = 0;
    while ep < SMOOTH_TAIL_REACHED_EPOCH {
        total = total.saturating_add(smooth_epoch_reward(ep));
        ep += 1;
    }
    total
}

/// Upper bound on cumulative minted supply at `epoch`.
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

    pub const fn check_invariants_at_epoch(&self, epoch: u64) -> Result<(), SupplyError> {
        if self.total_minted > max_cumulative_supply_at_epoch(epoch) {
            return Err(SupplyError::SupplyCapExceeded);
        }
        self.check_invariants()
    }

    pub fn mint_epoch(&mut self, epoch: u64) -> Result<u64, SupplyError> {
        if let Some(last) = self.last_minted_epoch {
            if epoch <= last {
                return Err(SupplyError::DuplicateEpochMint);
            }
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

    pub fn apply_fee_burn(&mut self, fee_amount: u64) -> Result<(u64, u64), SupplyError> {
        if self.liquid_supply < fee_amount {
            return Err(SupplyError::InsufficientLiquidSupply);
        }
        let (burned, validator_share) = split_fee_burn(fee_amount);
        self.burn_from_liquid(burned)?;
        Ok((burned, validator_share))
    }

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
    fn test_supply_conservation_and_tail_floor() {
        let mut ledger = SupplyLedger::new();
        assert_eq!(ledger.mint_epoch(0).unwrap(), 50 * VERN_PER_VRNM);
        ledger.bond(20 * VERN_PER_VRNM).unwrap();
        let (b, v) = ledger.apply_fee_burn(10 * VERN_PER_VRNM).unwrap();
        assert_eq!((b, v), (2 * VERN_PER_VRNM, 8 * VERN_PER_VRNM));
        ledger.slash_and_burn_bond(5 * VERN_PER_VRNM).unwrap();
        ledger.unbond(15 * VERN_PER_VRNM).unwrap();
        assert!(ledger.check_invariants_at_epoch(0).is_ok());
        assert_eq!(epoch_reward(SMOOTH_TAIL_REACHED_EPOCH), TAIL_EMISSION_FLOOR);
    }

    #[test]
    fn test_krn02_skipped_epoch_mint_remains_monotonic_and_never_bricks() {
        // Skipping genesis epoch 0 and minting epoch 1 must succeed.
        let mut ledger = SupplyLedger::new();
        let r1 = ledger.mint_epoch(1).unwrap();
        assert_eq!(r1, epoch_reward(1));
        assert_eq!(ledger.last_minted_epoch, Some(1));
        assert!(ledger.check_invariants_at_epoch(1).is_ok());

        // Duplicate or regressing epoch mints remain strictly forbidden.
        assert_eq!(ledger.mint_epoch(0), Err(SupplyError::DuplicateEpochMint));
        assert_eq!(ledger.mint_epoch(1), Err(SupplyError::DuplicateEpochMint));

        // Skipping epochs 2 and 3 and minting epoch 4 must succeed while staying under cap.
        let r4 = ledger.mint_epoch(4).unwrap();
        assert_eq!(r4, epoch_reward(4));
        assert_eq!(ledger.last_minted_epoch, Some(4));
        assert_eq!(ledger.total_minted, r1 + r4);
        assert!(ledger.total_minted <= max_cumulative_supply_at_epoch(4));
        assert!(ledger.check_invariants_at_epoch(4).is_ok());
    }
}
