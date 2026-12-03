//! Vernam (VRNM) Proof-of-Pad (PoP) Tokenomics, Pad-Burn Fee Model & Validator Slashing.
//!
//! Zero external crates, zero computational cryptography (no SHA-256/RSA/ECDSA/AES).
//! All settlement and slashing audit tags use information-theoretic Carter-Wegman
//! polynomial MACs over the Mersenne prime field F_(2^127 - 1) from `crate::field`.
//!
//! # Core Economic Invariants
//! - **Smooth Continuous Decay + Perpetual Tail Emission**: Starts at `50 VRNM` per epoch,
//!   decays smoothly by `(1 - 2^-14)` per epoch down to perpetual `0.5 VRNM` (`TAIL_EMISSION_FLOOR`)
//!   with permanent 20% fee burn and exact `circulating + burned == minted` conservation.
//! - **Exact Conservation**: `circulating_supply + total_burned == total_minted`.
//! - **Sub-Ledger Balance**: `liquid_supply + total_bonded + pending_fee_rewards + total_validator_rewards == circulating_supply`.
//! - **Anti-Plutocracy**: Every active validator posts the exact same flat bond (`1 seat = 1 vote`);
//!   epoch rewards pay equal honest participation plus capped verified entropy/MPC availability,
//!   never stake-compounding wealth.

use std::collections::{BTreeMap, VecDeque};
use std::fmt;

use crate::field::{
    PRIME_P, add_mod, ct_eq_16, mul_mod, random_field_elem, random_nonzero_field_elem, zeroize_u128,
};

/// Base unit subdivision: `1 VRNM = 100_000_000 vern` (8 decimal places).
pub const VERN_PER_VRNM: u64 = vernam_primitives::supply::VERN_PER_VRNM;

/// Initial emission reference scale: 21,000,000 VRNM (`2_100_000_000_000_000 vern`).
///
/// Retained as `MAX_SUPPLY` for genesis/reference compatibility across modules while v4.1
/// monetary policy uses smooth continuous decay down to perpetual [`TAIL_EMISSION_FLOOR`]
/// offset by permanent 20% fee burn (`DEFAULT_FEE_BURN_BPS = 2_000`).
pub const MAX_SUPPLY: u64 = vernam_primitives::supply::MAX_SUPPLY;

/// Alias documenting `MAX_SUPPLY` as the initial emission reference scale.
pub const INITIAL_EMISSION_REFERENCE: u64 = vernam_primitives::supply::INITIAL_EMISSION_REFERENCE;

/// Legacy halving era length retained as a reference constant.
pub const EPOCHS_PER_HALVING: u64 = vernam_primitives::supply::EPOCHS_PER_HALVING;

/// Initial epoch block subsidy: 50 VRNM (`5_000_000_000 vern`).
pub const INITIAL_EPOCH_REWARD: u64 = vernam_primitives::supply::INITIAL_EPOCH_REWARD;

/// Perpetual tail emission floor: 0.5 VRNM (`50_000_000 vern`) per epoch.
///
/// Replaces Bitcoin's zero-subsidy halving cliff with a permanent validator security budget
/// automatically balanced (or turned net deflationary) by permanent 20% fee burn.
pub const TAIL_EMISSION_FLOOR: u64 = vernam_primitives::supply::TAIL_EMISSION_FLOOR;

/// Canonical alias for [`TAIL_EMISSION_FLOOR`] (`0.5 VRNM = 50_000_000 vern` per epoch).
pub const TAIL_EMISSION_PER_EPOCH: u64 = TAIL_EMISSION_FLOOR;

/// Integer fixed-point per-epoch smooth decay shift (`r_{e+1} = r_e * (1 - 2^-14)`).
pub const SMOOTH_DECAY_SHIFT: u32 = vernam_primitives::supply::SMOOTH_DECAY_SHIFT;

/// Epoch beyond which `(1 - 2^-14)^epoch * INITIAL_EPOCH_REWARD` is guaranteed below
/// [`TAIL_EMISSION_FLOOR`] (`ln(100) * 2^14 ~= 75_451` epochs).
pub const SMOOTH_TAIL_REACHED_EPOCH: u64 = vernam_primitives::supply::SMOOTH_TAIL_REACHED_EPOCH;

/// Basis-point denominator (100% = 10,000 bps).
pub const BPS_DENOMINATOR: u16 = vernam_primitives::supply::BPS_DENOMINATOR;

/// Default fee burn ratio: 20% permanently burned (`2_000` bps), 80% distributed to validators.
pub const DEFAULT_FEE_BURN_BPS: u16 = vernam_primitives::supply::DEFAULT_FEE_BURN_BPS;

/// Default flat validator bond: 10,000 VRNM per seat (equal for all validators).
pub const DEFAULT_REQUIRED_BOND: u64 = 10_000 * VERN_PER_VRNM;

/// Express lane OTP frame size in bytes (256 B).
pub const EXPRESS_FRAME_BYTES: u32 = 256;

/// Shielded lane OTP frame size in bytes (4096 B).
pub const SHIELDED_FRAME_BYTES: u32 = 4_096;

/// Default Beaver triples consumed per Shielded lane transaction.
pub const SHIELDED_BEAVER_TRIPLES: u32 = 16;

/// Default Express lane base fee: 0.0001 VRNM (`10_000 vern`).
pub const DEFAULT_EXPRESS_FEE: u64 = 10_000;

/// Default Shielded lane base fee: 0.0025 VRNM (`250_000 vern`).
pub const DEFAULT_SHIELDED_FEE: u64 = 250_000;

/// Default equal honest participation share of Proof-of-Pad epoch rewards (70%).
pub const DEFAULT_EQUAL_PARTICIPATION_BPS: u16 = 7_000;

/// Default per-validator cap on entropy availability score (anti-monopoly ceiling).
pub const DEFAULT_MAX_ENTROPY_SCORE_CAP: u64 = 1_000;

/// Unique validator identifier.
pub type ValidatorId = u64;

/// 128-bit information-theoretic Carter-Wegman MAC tag over F_(2^127 - 1).
pub type AuditTag = [u8; 16];

/// Deterministic integer-only smooth continuous decay epoch reward with perpetual
/// `0.5 VRNM` ([`TAIL_EMISSION_FLOOR`]) security budget floor.
/// Delegates strictly to Ring 0 `vernam_primitives::supply::smooth_epoch_reward`.
#[inline]
pub const fn smooth_epoch_reward(epoch: u64) -> u64 {
    vernam_primitives::supply::smooth_epoch_reward(epoch)
}

/// Canonical epoch issuance in `vern`: delegates directly to [`smooth_epoch_reward`].
#[inline]
pub const fn epoch_reward(epoch: u64) -> u64 {
    vernam_primitives::supply::epoch_reward(epoch)
}

/// Cumulative smooth-decay issuance over the initial transition window `0..SMOOTH_TAIL_REACHED_EPOCH`
/// before steady-state perpetual `TAIL_EMISSION_FLOOR` (`0.5 VRNM` / epoch).
/// Delegates strictly to Ring 0 `vernam_primitives::supply::total_scheduled_issuance`.
pub const fn total_scheduled_issuance() -> u64 {
    vernam_primitives::supply::total_scheduled_issuance()
}

/// Upper bound on cumulative minted supply at `epoch`.
/// Delegates strictly to Ring 0 `vernam_primitives::supply::max_cumulative_supply_at_epoch`
/// (`MAX_SUPPLY` for `epoch < SMOOTH_TAIL_REACHED_EPOCH`, plus perpetual tail emission afterwards).
#[inline]
pub const fn max_cumulative_supply_at_epoch(epoch: u64) -> u64 {
    vernam_primitives::supply::max_cumulative_supply_at_epoch(epoch)
}

/// Split a transaction fee into `(burned_amount, validator_reward_amount)` using the canonical
/// permanent 20% fee burn (`DEFAULT_FEE_BURN_BPS = 2_000` / `10_000`).
/// Delegates strictly to Ring 0 `vernam_primitives::supply::split_fee_burn`.
#[inline]
pub const fn split_fee_burn(fee_amount: u64) -> (u64, u64) {
    vernam_primitives::supply::split_fee_burn(fee_amount)
}

/// Errors returned by the Vernam tokenomics engine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenomicsError {
    /// Invalid configuration parameter.
    InvalidConfig(&'static str),
    /// Minting would exceed the allowed per-epoch or genesis emission cap.
    SupplyCapExceeded,
    /// Validator already registered.
    ValidatorAlreadyExists(ValidatorId),
    /// Validator not found in vault registry.
    ValidatorNotFound(ValidatorId),
    /// Flat equal-bond rule violated (bond must equal `config.required_bond`).
    InvalidBondAmount { expected: u64, provided: u64 },
    /// Validator was permanently ejected (e.g., due to equivocation).
    ValidatorEjected(ValidatorId),
    /// Validator cannot be activated without holding the full required flat bond.
    InsufficientBond { required: u64, actual: u64 },
    /// Not enough liquid/circulating supply to fund bond or fee burn.
    InsufficientLiquidSupply { required: u64, available: u64 },
    /// Attempted to slash a validator that has already been ejected with zero bond.
    AlreadyEjected(ValidatorId),
    /// Internal accounting invariant failure.
    InvariantViolation(&'static str),
}

impl fmt::Display for TokenomicsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidConfig(msg) => write!(f, "invalid tokenomics config: {msg}"),
            Self::SupplyCapExceeded => write!(
                f,
                "minting would exceed allowed per-epoch or genesis emission cap"
            ),
            Self::ValidatorAlreadyExists(id) => write!(f, "validator {id} already registered"),
            Self::ValidatorNotFound(id) => write!(f, "validator {id} not found"),
            Self::InvalidBondAmount { expected, provided } => {
                write!(f, "flat bond mismatch: expected {expected} vern, got {provided} vern")
            }
            Self::ValidatorEjected(id) => write!(f, "validator {id} is permanently ejected"),
            Self::InsufficientBond { required, actual } => {
                write!(f, "insufficient bond: required {required} vern, actual {actual} vern")
            }
            Self::InsufficientLiquidSupply { required, available } => {
                write!(f, "insufficient liquid supply: required {required} vern, available {available} vern")
            }
            Self::AlreadyEjected(id) => write!(f, "validator {id} is already ejected"),
            Self::InvariantViolation(msg) => write!(f, "accounting invariant violated: {msg}"),
        }
    }
}

impl std::error::Error for TokenomicsError {}

/// Pad-Burn transaction fee lanes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FeeLane {
    /// Low-fee lane: 256-byte OTP frame, no MPC Beaver triples or shielded bucket.
    Express,
    /// Shielded privacy lane: 4096-byte OTP frame + Beaver triples + MPC anonymity bucket.
    Shielded,
}

/// Fee schedule & burn configuration for Express and Shielded lanes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FeeSchedule {
    /// Base fee in `vern` for an Express lane transaction (256B OTP frame).
    pub express_fee: u64,
    /// Base fee in `vern` for a Shielded lane transaction (4096B frames + Beaver triples + MPC bucket).
    pub shielded_fee: u64,
    /// Fraction of every fee permanently burned, in basis points (default 2,000 = 20%).
    /// The remaining `10_000 - burn_bps` (default 80%) is distributed to active honest validators.
    pub burn_bps: u16,
    /// Beaver triples consumed by a Shielded lane transaction.
    pub shielded_beaver_triples: u32,
}

impl Default for FeeSchedule {
    fn default() -> Self {
        Self {
            express_fee: DEFAULT_EXPRESS_FEE,
            shielded_fee: DEFAULT_SHIELDED_FEE,
            burn_bps: DEFAULT_FEE_BURN_BPS,
            shielded_beaver_triples: SHIELDED_BEAVER_TRIPLES,
        }
    }
}

impl FeeSchedule {
    /// Validate fee schedule parameters.
    pub fn validate(&self) -> Result<(), TokenomicsError> {
        if self.burn_bps > BPS_DENOMINATOR {
            return Err(TokenomicsError::InvalidConfig("burn_bps must be <= 10_000"));
        }
        if self.express_fee == 0 || self.shielded_fee == 0 {
            return Err(TokenomicsError::InvalidConfig("lane fees must be non-zero"));
        }
        if self.shielded_fee < self.express_fee {
            return Err(TokenomicsError::InvalidConfig(
                "shielded_fee must be >= express_fee",
            ));
        }
        Ok(())
    }

    /// Compute the deterministic reward/burn breakdown for a transaction lane.
    pub fn breakdown(&self, lane: FeeLane) -> FeeBreakdown {
        let (total_fee, otp_frame_bytes, beaver_triples_used, mpc_buckets_used) = match lane {
            FeeLane::Express => (self.express_fee, EXPRESS_FRAME_BYTES, 0, 0),
            FeeLane::Shielded => (
                self.shielded_fee,
                SHIELDED_FRAME_BYTES,
                self.shielded_beaver_triples,
                1,
            ),
        };
        let effective_burn_bps = self.burn_bps.min(BPS_DENOMINATOR);
        let (burn_share, validator_reward_share) = if effective_burn_bps == DEFAULT_FEE_BURN_BPS {
            split_fee_burn(total_fee)
        } else {
            let burn =
                ((total_fee as u128 * effective_burn_bps as u128) / BPS_DENOMINATOR as u128) as u64;
            (burn, total_fee - burn)
        };
        FeeBreakdown {
            lane,
            total_fee,
            validator_reward_share,
            burn_share,
            otp_frame_bytes,
            beaver_triples_used,
            mpc_buckets_used,
        }
    }
}

/// Detailed accounting breakdown for a Pad-Burn transaction fee.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FeeBreakdown {
    pub lane: FeeLane,
    pub total_fee: u64,
    pub validator_reward_share: u64,
    pub burn_share: u64,
    pub otp_frame_bytes: u32,
    pub beaver_triples_used: u32,
    pub mpc_buckets_used: u32,
}

/// Proof-of-Pad (PoP) anti-plutocracy reward policy.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PopRewardPolicy {
    /// Share of each epoch's reward pool split strictly equally across all qualifying
    /// honest active validators (basis points; default 7,000 = 70%).
    /// The remaining `10_000 - equal_participation_bps` (default 30%) rewards verified
    /// QKD/QRNG pad pages and Beaver triple availability, capped per validator.
    pub equal_participation_bps: u16,
    /// Minimum BFT blocks finalized in an epoch to qualify as actively participating.
    pub min_blocks_finalized: u64,
    /// Minimum PSS (Proactive Secret Sharing) epoch refreshes completed to qualify.
    pub min_pss_refreshes: u64,
    /// Weight per verified QKD/QRNG pad page supplied toward the entropy availability score.
    pub pad_page_weight: u64,
    /// Weight per verified Beaver triple contributed toward the entropy availability score.
    pub beaver_triple_weight: u64,
    /// Per-validator ceiling on entropy availability score to prevent datacenter monopolization.
    pub max_entropy_score_cap: u64,
}

impl Default for PopRewardPolicy {
    fn default() -> Self {
        Self {
            equal_participation_bps: DEFAULT_EQUAL_PARTICIPATION_BPS,
            min_blocks_finalized: 1,
            min_pss_refreshes: 1,
            pad_page_weight: 2,
            beaver_triple_weight: 1,
            max_entropy_score_cap: DEFAULT_MAX_ENTROPY_SCORE_CAP,
        }
    }
}

impl PopRewardPolicy {
    /// Validate PoP reward policy parameters.
    pub fn validate(&self) -> Result<(), TokenomicsError> {
        if self.equal_participation_bps > BPS_DENOMINATOR {
            return Err(TokenomicsError::InvalidConfig(
                "equal_participation_bps must be <= 10_000",
            ));
        }
        if self.max_entropy_score_cap == 0 {
            return Err(TokenomicsError::InvalidConfig(
                "max_entropy_score_cap must be > 0",
            ));
        }
        Ok(())
    }

    /// Compute a validator's capped entropy & MPC availability score.
    pub fn capped_entropy_score(&self, contrib: &EpochContribution) -> u64 {
        let pad_pts = contrib.pad_pages_supplied.saturating_mul(self.pad_page_weight);
        let triple_pts = contrib
            .beaver_triples_contributed
            .saturating_mul(self.beaver_triple_weight);
        pad_pts
            .saturating_add(triple_pts)
            .min(self.max_entropy_score_cap)
    }

    /// Check whether a validator met honest consensus & PSS liveness thresholds for the epoch.
    pub fn meets_liveness(&self, contrib: &EpochContribution) -> bool {
        contrib.blocks_finalized >= self.min_blocks_finalized
            && contrib.pss_refreshes_completed >= self.min_pss_refreshes
    }
}

/// Top-level configuration for the Vernam tokenomics engine.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TokenomicsConfig {
    /// Flat equal bond required per validator seat (NOT stake-weighted voting power).
    pub required_bond: u64,
    /// Pad-Burn fee schedule.
    pub fee_schedule: FeeSchedule,
    /// Proof-of-Pad epoch reward distribution policy.
    pub pop_policy: PopRewardPolicy,
}

impl Default for TokenomicsConfig {
    fn default() -> Self {
        Self {
            required_bond: DEFAULT_REQUIRED_BOND,
            fee_schedule: FeeSchedule::default(),
            pop_policy: PopRewardPolicy::default(),
        }
    }
}

impl TokenomicsConfig {
    /// Validate all tokenomics settings.
    pub fn validate(&self) -> Result<(), TokenomicsError> {
        if self.required_bond == 0 || self.required_bond > MAX_SUPPLY {
            return Err(TokenomicsError::InvalidConfig(
                "required_bond must be in 1..=MAX_SUPPLY",
            ));
        }
        self.fee_schedule.validate()?;
        self.pop_policy.validate()?;
        Ok(())
    }
}

/// Per-validator Proof-of-Pad contributions tracked during an epoch.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EpochContribution {
    /// Verified QKD/QRNG one-time pad pages supplied and attested.
    pub pad_pages_supplied: u64,
    /// Verified IT-MPC Beaver triples contributed to the shared pool.
    pub beaver_triples_contributed: u64,
    /// BFT blocks finalized in the current epoch.
    pub blocks_finalized: u64,
    /// Proactive Secret Sharing (PSS) refreshes completed in the current epoch.
    pub pss_refreshes_completed: u64,
}

impl EpochContribution {
    /// Accumulate another contribution record into this epoch tally.
    pub fn add_assign(&mut self, other: EpochContribution) {
        self.pad_pages_supplied = self.pad_pages_supplied.saturating_add(other.pad_pages_supplied);
        self.beaver_triples_contributed = self
            .beaver_triples_contributed
            .saturating_add(other.beaver_triples_contributed);
        self.blocks_finalized = self.blocks_finalized.saturating_add(other.blocks_finalized);
        self.pss_refreshes_completed = self
            .pss_refreshes_completed
            .saturating_add(other.pss_refreshes_completed);
    }
}

/// Lifecycle status of a bonded validator vault.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValidatorStatus {
    /// Fully bonded with the flat seat bond and eligible for consensus & epoch rewards.
    Active,
    /// Temporarily offline (e.g., downtime); ineligible for consensus & epoch rewards.
    Offline,
    /// Jailed after a slashable fault; must restore full flat bond to re-enter `Active`.
    Jailed,
    /// Permanently ejected after equivocation; cannot rejoin.
    Ejected,
    /// Bonded in the outer probation pool awaiting PoP admission; 0 voting power & 0 epoch rewards.
    Probation,
}

/// Slashable protocol offenses and their permanent burn penalties.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SlashingOffense {
    /// Double-signing or conflicting BFT prepare/commit votes: 100% bond burn + permanent ejection.
    Equivocation,
    /// Submitting an invalid/inconsistent IT-MPC Shamir or Beaver share: 50% bond burn + jail.
    InconsistentMpcShare,
    /// Failing liveness / pad replenishment beyond grace window: 10% bond burn + offline/jail.
    ExtendedDowntime,
}

impl SlashingOffense {
    /// Slash severity in basis points (`10_000` = 100%).
    #[inline]
    pub const fn slash_bps(self) -> u16 {
        match self {
            Self::Equivocation => 10_000,
            Self::InconsistentMpcShare => 5_000,
            Self::ExtendedDowntime => 1_000,
        }
    }
}

/// Default minimum probation duration in epochs before a probation validator may promote (H-27).
pub const DEFAULT_PROBATION_EPOCHS: u64 = 1;

/// Bonded validator vault holding a flat, equal security bond (non-plutocratic).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatorVault {
    pub validator_id: ValidatorId,
    /// Current locked bond in `vern`.
    pub bond: u64,
    /// Required flat bond for an active validator seat.
    pub required_bond: u64,
    /// Accumulated withdrawable Proof-of-Pad epoch rewards in `vern`.
    pub reward_balance: u64,
    /// Current validator lifecycle status.
    pub status: ValidatorStatus,
    /// Total number of slashing events incurred.
    pub slashing_events: u32,
    /// Cumulative bond burned by slashing.
    pub total_slashed: u64,
    /// Whether rewards for the in-progress epoch are forfeited due to slashing.
    pub forfeited_current_epoch: bool,
    /// Epoch at which an unbonding validator's bond may be released back to liquid supply.
    /// While `Some(unlock_epoch)`, the bond remains locked in `total_bonded` and 100% slashable.
    pub unbonding_unlock_epoch: Option<u64>,
    /// True iff this validator was admitted directly as core/genesis or explicitly promoted via
    /// `promote_validator_from_probation` (H-27: blocks Probation -> Offline/Jailed -> Active bypass).
    pub promoted_to_core: bool,
    /// Earliest epoch at which this validator's probation window expires (H-27).
    pub probation_end_epoch: u64,
}

impl ValidatorVault {
    /// Returns true if the validator is active and holds the full flat seat bond.
    #[inline]
    pub const fn is_eligible_for_consensus(&self) -> bool {
        matches!(self.status, ValidatorStatus::Active) && self.bond == self.required_bond
    }

    /// Anti-plutocracy voting power: strictly 1 for any active bonded seat, 0 otherwise.
    #[inline]
    pub const fn voting_power(&self) -> u64 {
        if self.is_eligible_for_consensus() {
            1
        } else {
            0
        }
    }
}

/// Receipt emitted whenever a validator is slashed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SlashingReceipt {
    pub validator_id: ValidatorId,
    pub offense: SlashingOffense,
    pub epoch: u64,
    pub slashed_amount: u64,
    pub remaining_bond: u64,
    pub new_status: ValidatorStatus,
    pub epoch_rewards_forfeited: bool,
}

/// Per-validator payout summary produced during epoch settlement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ValidatorPayout {
    pub validator_id: ValidatorId,
    pub equal_participation_reward: u64,
    pub entropy_availability_reward: u64,
    pub total_reward: u64,
}

/// Summary of a settled Proof-of-Pad epoch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EpochSettlement {
    pub epoch: u64,
    pub subsidy_minted: u64,
    pub fee_rewards_distributed: u64,
    pub fees_burned_in_epoch: u64,
    pub total_distributed: u64,
    pub dust_rolled_over: u64,
    pub circulating_supply: u64,
    pub total_burned: u64,
    pub total_minted: u64,
    pub payouts: Vec<ValidatorPayout>,
}

/// Deterministic supply and emission audit snapshot returned by
/// [`TokenomicsEngine::audit_emission_invariants`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EmissionAuditSummary {
    /// Current tokenomics epoch counter.
    pub current_epoch: u64,
    /// Cumulative minted supply in `vern`.
    pub total_minted: u64,
    /// Cumulative permanently burned supply in `vern` (fee burns + slashing burns).
    pub total_burned: u64,
    /// Current circulating supply in `vern` (`total_minted - total_burned`).
    pub circulating_supply: u64,
    /// Immediately spendable liquid supply in `vern`.
    pub liquid_supply: u64,
    /// Total locked validator bonds in `vern`.
    pub total_bonded: u64,
    /// Pending fee rewards and integer-division dust awaiting next settlement in `vern`.
    pub pending_fee_rewards: u64,
    /// Unwithdrawn validator PoP rewards held in vaults in `vern`.
    pub total_validator_rewards: u64,
    /// Upper cumulative supply bound `max_cumulative_supply_at_epoch(current_epoch)`.
    pub max_cumulative_supply_cap: u64,
    /// Canonical smooth-decay reward `smooth_epoch_reward(current_epoch)`.
    pub current_epoch_reward: u64,
    /// Perpetual tail emission floor (`TAIL_EMISSION_PER_EPOCH = 50_000_000 vern`).
    pub tail_emission_per_epoch: u64,
    /// Configured fee burn ratio in basis points (verified == `DEFAULT_FEE_BURN_BPS` = 2000).
    pub fee_burn_bps: u16,
    /// True once `current_epoch >= SMOOTH_TAIL_REACHED_EPOCH` (perpetual tail regime).
    pub in_tail_emission: bool,
}

/// One-time information-theoretic authentication key over F_(2^127 - 1) for audit receipts.
///
/// Key material is volatile-zeroized on drop via `crate::field::zeroize_u128`.
/// Every signing and verification method consumes `self` so a one-time Carter-Wegman key
/// cannot accidentally be reused across two distinct messages.
pub struct OneTimeAuditKey {
    r: u128,
    s: u128,
}

impl fmt::Debug for OneTimeAuditKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("OneTimeAuditKey([REDACTED])")
    }
}

impl OneTimeAuditKey {
    /// Generate a fresh uniform one-time key in F_(2^127 - 1) using OS randomness, enforcing
    /// non-zero multiplier `r in [1, PRIME_P - 1]` so the polynomial MAC never degenerates (L-05).
    pub fn generate() -> Self {
        Self {
            r: random_nonzero_field_elem(),
            s: random_field_elem(),
        }
    }

    /// Construct from explicit field elements (reduced modulo `PRIME_P`), rejecting degenerate
    /// `r % PRIME_P == 0` which would collapse `mac_u64_slice` to constant `s` (L-05).
    pub const fn from_elements(r: u128, s: u128) -> Result<Self, TokenomicsError> {
        let r_red = r % PRIME_P;
        if r_red == 0 {
            return Err(TokenomicsError::InvalidConfig(
                "OneTimeAuditKey multiplier r must be non-zero mod PRIME_P",
            ));
        }
        Ok(Self {
            r: r_red,
            s: s % PRIME_P,
        })
    }

    /// Create a paired one-time verifier copy (analogous to `PadPage::duplicate_for_peer`)
    /// so signer and verifier can each consume their own single-use `OneTimeAuditKey`.
    pub fn duplicate_for_verifier(&self) -> Self {
        Self {
            r: self.r,
            s: self.s,
        }
    }

    fn settlement_words(settlement: &EpochSettlement) -> Vec<u64> {
        let cap = settlement
            .payouts
            .len()
            .saturating_mul(4)
            .saturating_add(11);
        let mut words = Vec::with_capacity(cap);
        // Domain tag = 1 for EpochSettlement.
        words.push(1);
        words.push(settlement.epoch);
        words.push(settlement.subsidy_minted);
        words.push(settlement.fee_rewards_distributed);
        words.push(settlement.fees_burned_in_epoch);
        words.push(settlement.total_distributed);
        words.push(settlement.dust_rolled_over);
        words.push(settlement.circulating_supply);
        words.push(settlement.total_burned);
        words.push(settlement.total_minted);
        words.push(settlement.payouts.len() as u64);
        for p in &settlement.payouts {
            words.push(p.validator_id);
            words.push(p.equal_participation_reward);
            words.push(p.entropy_availability_reward);
            words.push(p.total_reward);
        }
        words
    }

    fn slashing_words(receipt: &SlashingReceipt) -> [u64; 8] {
        let offense_code = match receipt.offense {
            SlashingOffense::Equivocation => 1,
            SlashingOffense::InconsistentMpcShare => 2,
            SlashingOffense::ExtendedDowntime => 3,
        };
        let status_code = match receipt.new_status {
            ValidatorStatus::Active => 1,
            ValidatorStatus::Offline => 2,
            ValidatorStatus::Jailed => 3,
            ValidatorStatus::Ejected => 4,
            ValidatorStatus::Probation => 5,
        };
        [
            // Domain tag = 2 for SlashingReceipt.
            2,
            receipt.validator_id,
            offense_code,
            receipt.epoch,
            receipt.slashed_amount,
            receipt.remaining_bond,
            status_code,
            receipt.epoch_rewards_forfeited as u64,
        ]
    }

    /// Compute a one-time Carter-Wegman polynomial MAC over EVERY field of an `EpochSettlement`
    /// (including `total_minted` and all `payouts` entries), consuming `self` so the key is zeroized.
    pub fn tag_settlement(self, settlement: &EpochSettlement) -> AuditTag {
        let words = Self::settlement_words(settlement);
        self.mac_u64_slice(&words)
    }

    /// Verify an `EpochSettlement` audit tag in constant time via `ct_eq_16`, consuming `self`.
    pub fn verify_settlement(self, settlement: &EpochSettlement, tag: &AuditTag) -> bool {
        let words = Self::settlement_words(settlement);
        let expected = self.mac_u64_slice(&words);
        ct_eq_16(&expected, tag)
    }

    /// Compute a one-time Carter-Wegman polynomial MAC over EVERY field of a `SlashingReceipt`
    /// (including `epoch_rewards_forfeited`), consuming `self` so the key is zeroized.
    pub fn tag_slashing(self, receipt: &SlashingReceipt) -> AuditTag {
        let words = Self::slashing_words(receipt);
        self.mac_u64_slice(&words)
    }

    /// Verify a `SlashingReceipt` audit tag in constant time via `ct_eq_16`, consuming `self`.
    pub fn verify_slashing(self, receipt: &SlashingReceipt, tag: &AuditTag) -> bool {
        let words = Self::slashing_words(receipt);
        let expected = self.mac_u64_slice(&words);
        ct_eq_16(&expected, tag)
    }

    fn mac_u64_slice(&self, words: &[u64]) -> AuditTag {
        let mut acc: u128 = 0;
        for &w in words {
            // Horner evaluation: acc = (acc + w) * r mod PRIME_P
            acc = mul_mod(add_mod(acc, w as u128), self.r);
        }
        let mac = add_mod(acc, self.s);
        mac.to_le_bytes()
    }
}

impl Drop for OneTimeAuditKey {
    fn drop(&mut self) {
        zeroize_u128(&mut self.r);
        zeroize_u128(&mut self.s);
    }
}

/// Core Vernam (VRNM) Proof-of-Pad tokenomics, Pad-Burn fee, and slashing engine.
#[derive(Debug, Clone)]
pub struct TokenomicsEngine {
    config: TokenomicsConfig,
    current_epoch: u64,
    total_minted: u64,
    total_burned: u64,
    circulating_supply: u64,
    liquid_supply: u64,
    total_bonded: u64,
    pending_fee_rewards: u64,
    total_validator_rewards: u64,
    fees_burned_in_current_epoch: u64,
    total_fees_collected: u64,
    total_fees_burned: u64,
    total_fees_rewarded: u64,
    total_slashed_burned: u64,
    express_tx_count: u64,
    shielded_tx_count: u64,
    /// Cumulative PoP subsidy/direct-payout vern minted within `current_epoch` (M-23).
    minted_in_current_epoch: u64,
    vaults: BTreeMap<ValidatorId, ValidatorVault>,
    epoch_contributions: BTreeMap<ValidatorId, EpochContribution>,
}

impl TokenomicsEngine {
    /// Create a new tokenomics engine starting at epoch 0 with zero supply.
    pub fn new(config: TokenomicsConfig) -> Result<Self, TokenomicsError> {
        config.validate()?;
        Ok(Self {
            config,
            current_epoch: 0,
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            liquid_supply: 0,
            total_bonded: 0,
            pending_fee_rewards: 0,
            total_validator_rewards: 0,
            fees_burned_in_current_epoch: 0,
            total_fees_collected: 0,
            total_fees_burned: 0,
            total_fees_rewarded: 0,
            total_slashed_burned: 0,
            express_tx_count: 0,
            shielded_tx_count: 0,
            minted_in_current_epoch: 0,
            vaults: BTreeMap::new(),
            epoch_contributions: BTreeMap::new(),
        })
    }

    /// Create an engine with default Vernam parameters.
    pub fn with_defaults() -> Self {
        Self::new(TokenomicsConfig::default()).expect("default config is always valid")
    }

    /// Mint genesis liquid supply (strictly restricted to epoch 0 before any epoch minting,
    /// and strictly bounded by `max_cumulative_supply_at_epoch(0)` / `MAX_SUPPLY`, HIGH-04).
    pub fn mint_genesis_supply(&mut self, amount: u64) -> Result<(), TokenomicsError> {
        if self.current_epoch != 0 || self.minted_in_current_epoch > 0 {
            return Err(TokenomicsError::SupplyCapExceeded);
        }
        let cap = max_cumulative_supply_at_epoch(self.current_epoch).min(MAX_SUPPLY);
        let new_minted = self
            .total_minted
            .checked_add(amount)
            .ok_or(TokenomicsError::SupplyCapExceeded)?;
        if new_minted > cap {
            return Err(TokenomicsError::SupplyCapExceeded);
        }
        let new_circ = self
            .circulating_supply
            .checked_add(amount)
            .ok_or(TokenomicsError::InvariantViolation(
                "circulating_supply overflow",
            ))?;
        let new_liquid = self
            .liquid_supply
            .checked_add(amount)
            .ok_or(TokenomicsError::InvariantViolation("liquid_supply overflow"))?;
        self.total_minted = new_minted;
        self.circulating_supply = new_circ;
        self.liquid_supply = new_liquid;
        Ok(())
    }

    /// Register a validator by locking the exact flat `required_bond` from liquid supply.
    pub fn register_validator(
        &mut self,
        validator_id: ValidatorId,
        bond: u64,
    ) -> Result<&ValidatorVault, TokenomicsError> {
        self.register_validator_with_status(validator_id, bond, ValidatorStatus::Active)
    }

    /// Register a probation validator with zero voting power and zero epoch rewards until promoted (H-23, H-27).
    /// Accepts `bond >= self.config.required_bond` to support `CoreBondPolicy::demand_scaled_bond`.
    pub fn register_validator_probation(
        &mut self,
        validator_id: ValidatorId,
        bond: u64,
    ) -> Result<&ValidatorVault, TokenomicsError> {
        self.register_validator_probation_with_duration(validator_id, bond, DEFAULT_PROBATION_EPOCHS)
    }

    /// Register a probation validator with an explicit probation duration in epochs (H-27).
    pub fn register_validator_probation_with_duration(
        &mut self,
        validator_id: ValidatorId,
        bond: u64,
        probation_epochs: u64,
    ) -> Result<&ValidatorVault, TokenomicsError> {
        let base_epoch = self.current_epoch;
        self.register_validator_probation_at_epoch(validator_id, bond, base_epoch, probation_epochs)
    }

    /// Register a probation validator with an explicit starting epoch and probation duration (H-27).
    pub fn register_validator_probation_at_epoch(
        &mut self,
        validator_id: ValidatorId,
        bond: u64,
        effective_epoch: u64,
        probation_epochs: u64,
    ) -> Result<&ValidatorVault, TokenomicsError> {
        if self.vaults.contains_key(&validator_id) {
            return Err(TokenomicsError::ValidatorAlreadyExists(validator_id));
        }
        if bond < self.config.required_bond {
            return Err(TokenomicsError::InvalidBondAmount {
                expected: self.config.required_bond,
                provided: bond,
            });
        }
        if self.liquid_supply < bond {
            return Err(TokenomicsError::InsufficientLiquidSupply {
                required: bond,
                available: self.liquid_supply,
            });
        }
        let new_bonded = self
            .total_bonded
            .checked_add(bond)
            .ok_or(TokenomicsError::InvariantViolation("total_bonded overflow"))?;
        self.liquid_supply = self
            .liquid_supply
            .checked_sub(bond)
            .ok_or(TokenomicsError::InvariantViolation("liquid_supply underflow"))?;
        self.total_bonded = new_bonded;
        let base_epoch = effective_epoch.max(self.current_epoch);
        let vault = ValidatorVault {
            validator_id,
            bond,
            required_bond: bond,
            reward_balance: 0,
            status: ValidatorStatus::Probation,
            slashing_events: 0,
            total_slashed: 0,
            forfeited_current_epoch: false,
            unbonding_unlock_epoch: None,
            promoted_to_core: false,
            probation_end_epoch: base_epoch.saturating_add(probation_epochs),
        };
        self.vaults.insert(validator_id, vault);
        Ok(self.vaults.get(&validator_id).expect("just inserted"))
    }

    fn register_validator_with_status(
        &mut self,
        validator_id: ValidatorId,
        bond: u64,
        initial_status: ValidatorStatus,
    ) -> Result<&ValidatorVault, TokenomicsError> {
        if self.vaults.contains_key(&validator_id) {
            return Err(TokenomicsError::ValidatorAlreadyExists(validator_id));
        }
        if bond != self.config.required_bond {
            return Err(TokenomicsError::InvalidBondAmount {
                expected: self.config.required_bond,
                provided: bond,
            });
        }
        if self.liquid_supply < bond {
            return Err(TokenomicsError::InsufficientLiquidSupply {
                required: bond,
                available: self.liquid_supply,
            });
        }
        let new_bonded = self
            .total_bonded
            .checked_add(bond)
            .ok_or(TokenomicsError::InvariantViolation("total_bonded overflow"))?;
        self.liquid_supply = self
            .liquid_supply
            .checked_sub(bond)
            .ok_or(TokenomicsError::InvariantViolation("liquid_supply underflow"))?;
        self.total_bonded = new_bonded;
        let is_core = initial_status == ValidatorStatus::Active;
        let vault = ValidatorVault {
            validator_id,
            bond,
            required_bond: self.config.required_bond,
            reward_balance: 0,
            status: initial_status,
            slashing_events: 0,
            total_slashed: 0,
            forfeited_current_epoch: false,
            unbonding_unlock_epoch: None,
            promoted_to_core: is_core,
            probation_end_epoch: if is_core {
                0
            } else {
                self.current_epoch.saturating_add(DEFAULT_PROBATION_EPOCHS)
            },
        };
        self.vaults.insert(validator_id, vault);
        Ok(self.vaults.get(&validator_id).expect("just inserted"))
    }

    /// Promote a fully bonded `Probation` validator into `Active` consensus participation (H-23, H-27).
    pub fn promote_validator_from_probation(
        &mut self,
        validator_id: ValidatorId,
    ) -> Result<(), TokenomicsError> {
        let current_epoch = self.current_epoch;
        self.promote_validator_from_probation_at_epoch(validator_id, current_epoch)
    }

    /// Promote a fully bonded `Probation` validator at an explicitly verified consensus `effective_epoch`
    /// (used by `ValidatorRegistry` epoch rotation where beacon epoch may advance independently of
    /// `settle_epoch`, while still strictly enforcing `effective_epoch >= vault.probation_end_epoch`, H-27).
    pub fn promote_validator_from_probation_at_epoch(
        &mut self,
        validator_id: ValidatorId,
        effective_epoch: u64,
    ) -> Result<(), TokenomicsError> {
        let current_epoch = effective_epoch.max(self.current_epoch);
        let vault = self
            .vaults
            .get_mut(&validator_id)
            .ok_or(TokenomicsError::ValidatorNotFound(validator_id))?;
        if vault.status == ValidatorStatus::Ejected {
            return Err(TokenomicsError::ValidatorEjected(validator_id));
        }
        if vault.bond != vault.required_bond {
            return Err(TokenomicsError::InsufficientBond {
                required: vault.required_bond,
                actual: vault.bond,
            });
        }
        if vault.status != ValidatorStatus::Probation && vault.status != ValidatorStatus::Active {
            return Err(TokenomicsError::InvalidConfig(
                "validator is not eligible for promotion from probation",
            ));
        }
        if !vault.promoted_to_core && current_epoch < vault.probation_end_epoch {
            return Err(TokenomicsError::InvalidConfig(
                "probation period has not elapsed yet",
            ));
        }
        vault.promoted_to_core = true;
        vault.probation_end_epoch = 0;
        vault.status = ValidatorStatus::Active;
        Ok(())
    }

    /// Demote an `Active` validator back into `Probation` (zero voting power while retaining full bond).
    pub fn demote_validator_to_probation(
        &mut self,
        validator_id: ValidatorId,
    ) -> Result<(), TokenomicsError> {
        let current_epoch = self.current_epoch;
        let vault = self
            .vaults
            .get_mut(&validator_id)
            .ok_or(TokenomicsError::ValidatorNotFound(validator_id))?;
        if vault.status == ValidatorStatus::Ejected {
            return Err(TokenomicsError::ValidatorEjected(validator_id));
        }
        if vault.status == ValidatorStatus::Active {
            vault.status = ValidatorStatus::Probation;
            vault.promoted_to_core = false;
            vault.probation_end_epoch = current_epoch.saturating_add(DEFAULT_PROBATION_EPOCHS);
        }
        Ok(())
    }

    /// Register a genesis validator by minting its exact flat bond (bounded by `MAX_SUPPLY`).
    pub fn register_genesis_validator(
        &mut self,
        validator_id: ValidatorId,
    ) -> Result<&ValidatorVault, TokenomicsError> {
        if self.vaults.contains_key(&validator_id) {
            return Err(TokenomicsError::ValidatorAlreadyExists(validator_id));
        }
        let bond = self.config.required_bond;
        self.mint_genesis_supply(bond)?;
        self.register_validator(validator_id, bond)
    }

    /// Mark an active validator offline (e.g., planned maintenance or detected disconnect).
    pub fn set_validator_offline(&mut self, validator_id: ValidatorId) -> Result<(), TokenomicsError> {
        let vault = self
            .vaults
            .get_mut(&validator_id)
            .ok_or(TokenomicsError::ValidatorNotFound(validator_id))?;
        if vault.status == ValidatorStatus::Ejected {
            return Err(TokenomicsError::ValidatorEjected(validator_id));
        }
        vault.status = ValidatorStatus::Offline;
        Ok(())
    }

    /// Top up a non-ejected, non-probation validator's bond back to `required_bond` and reactivate it.
    pub fn top_up_bond_and_reactivate(
        &mut self,
        validator_id: ValidatorId,
        top_up: u64,
    ) -> Result<(), TokenomicsError> {
        let (status, bond, required, unbonding_unlock) = {
            let v = self
                .vaults
                .get(&validator_id)
                .ok_or(TokenomicsError::ValidatorNotFound(validator_id))?;
            (v.status, v.bond, v.required_bond, v.unbonding_unlock_epoch)
        };
        if status == ValidatorStatus::Ejected {
            return Err(TokenomicsError::ValidatorEjected(validator_id));
        }
        // H-30: Never allow Probation validators to jump straight to Active via top_up(vid, 0).
        if status == ValidatorStatus::Probation {
            return Err(TokenomicsError::InvalidConfig(
                "probation validator cannot reactivate via top_up_bond_and_reactivate",
            ));
        }
        // H-30: Never allow an unbonding validator to silently cancel its slashable lockup window.
        if unbonding_unlock.is_some() {
            return Err(TokenomicsError::InvalidConfig(
                "unbonding validator cannot reactivate before lockup window completes",
            ));
        }
        // M-28: When re-entering from bond == 0 (after finalize_unbonding), refresh required_bond
        // to current config floor and enforce fresh probation (promoted_to_core = false).
        let is_reentry_from_zero = bond == 0;
        let effective_required = if is_reentry_from_zero {
            required.max(self.config.required_bond)
        } else {
            required
        };
        let needed = effective_required.saturating_sub(bond);
        if top_up != needed {
            return Err(TokenomicsError::InvalidBondAmount {
                expected: needed,
                provided: top_up,
            });
        }
        if self.liquid_supply < top_up {
            return Err(TokenomicsError::InsufficientLiquidSupply {
                required: top_up,
                available: self.liquid_supply,
            });
        }
        let new_bonded = self
            .total_bonded
            .checked_add(top_up)
            .ok_or(TokenomicsError::InvariantViolation("total_bonded overflow"))?;
        let new_vault_bond = bond
            .checked_add(top_up)
            .ok_or(TokenomicsError::InvariantViolation("vault bond overflow"))?;
        self.liquid_supply = self
            .liquid_supply
            .checked_sub(top_up)
            .ok_or(TokenomicsError::InvariantViolation("liquid_supply underflow"))?;
        self.total_bonded = new_bonded;
        let current_epoch = self.current_epoch;
        let vault = self.vaults.get_mut(&validator_id).expect("checked above");
        vault.bond = new_vault_bond;
        vault.required_bond = effective_required;
        if is_reentry_from_zero {
            vault.promoted_to_core = false;
            vault.probation_end_epoch = current_epoch.saturating_add(DEFAULT_PROBATION_EPOCHS);
        }
        // H-27 & M-28: Never allow an unpromoted or re-entering probation validator (or one with
        // current_epoch < probation_end_epoch) to skip straight to Active!
        vault.status = if !vault.promoted_to_core || current_epoch < vault.probation_end_epoch {
            ValidatorStatus::Probation
        } else {
            ValidatorStatus::Active
        };
        vault.unbonding_unlock_epoch = None;
        Ok(())
    }

    /// Initiate permissionless validator unbonding with an explicit slashable lockup window.
    ///
    /// Transitions the validator to `Offline` (so it immediately stops voting and earning rewards)
    /// while keeping its full bond locked in `total_bonded` and 100% slashable until `unlock_epoch`.
    pub fn initiate_unbonding(
        &mut self,
        validator_id: ValidatorId,
        unlock_epoch: u64,
    ) -> Result<(), TokenomicsError> {
        let current_epoch = self.current_epoch;
        let vault = self
            .vaults
            .get_mut(&validator_id)
            .ok_or(TokenomicsError::ValidatorNotFound(validator_id))?;
        if vault.status == ValidatorStatus::Ejected {
            return Err(TokenomicsError::ValidatorEjected(validator_id));
        }
        // H-30: Forbid overwriting/shortening an already-active unbonding lockup window.
        if vault.unbonding_unlock_epoch.is_some() {
            return Err(TokenomicsError::InvalidConfig(
                "validator is already unbonding",
            ));
        }
        // H-30: Enforce strictly future unlock_epoch (> current_epoch) so lockup is non-zero.
        if unlock_epoch <= current_epoch {
            return Err(TokenomicsError::InvalidConfig(
                "unlock_epoch must be strictly greater than current_epoch",
            ));
        }
        vault.status = ValidatorStatus::Offline;
        vault.unbonding_unlock_epoch = Some(unlock_epoch);
        Ok(())
    }

    /// Finalize validator unbonding once `self.current_epoch >= unlock_epoch` (and not ejected).
    ///
    /// Moves the validator's remaining locked bond from `total_bonded` back into `liquid_supply`.
    pub fn finalize_unbonding(
        &mut self,
        validator_id: ValidatorId,
        current_epoch: u64,
    ) -> Result<u64, TokenomicsError> {
        let (status, bond, unlock_epoch) = {
            let v = self
                .vaults
                .get(&validator_id)
                .ok_or(TokenomicsError::ValidatorNotFound(validator_id))?;
            (v.status, v.bond, v.unbonding_unlock_epoch)
        };
        if status == ValidatorStatus::Ejected {
            return Err(TokenomicsError::ValidatorEjected(validator_id));
        }
        let unlock_epoch = unlock_epoch.ok_or(TokenomicsError::InvalidConfig(
            "validator is not currently unbonding",
        ))?;
        // H-30: Enforce authoritative engine `self.current_epoch` (never trust caller alone).
        if self.current_epoch < unlock_epoch || current_epoch < unlock_epoch {
            return Err(TokenomicsError::InvalidConfig(
                "unbonding lockup window has not elapsed yet",
            ));
        }
        let new_total_bonded = self
            .total_bonded
            .checked_sub(bond)
            .ok_or(TokenomicsError::InvariantViolation("total_bonded underflow"))?;
        let new_liquid = self
            .liquid_supply
            .checked_add(bond)
            .ok_or(TokenomicsError::InvariantViolation("liquid_supply overflow"))?;

        let current_ep = self.current_epoch;
        let cfg_required_bond = self.config.required_bond;
        let vault = self.vaults.get_mut(&validator_id).expect("checked above");
        vault.bond = 0;
        vault.status = ValidatorStatus::Offline;
        vault.unbonding_unlock_epoch = None;
        // M-28: Clear promoted_to_core and enforce fresh probation + updated required_bond on re-entry!
        vault.promoted_to_core = false;
        vault.probation_end_epoch = current_ep.saturating_add(DEFAULT_PROBATION_EPOCHS);
        vault.required_bond = cfg_required_bond;
        self.total_bonded = new_total_bonded;
        self.liquid_supply = new_liquid;
        Ok(bond)
    }

    /// Withdraw a validator's earned Proof-of-Pad rewards into liquid supply.
    ///
    /// Permanently ejected equivocators are blocked from withdrawing rewards (M-12).
    pub fn withdraw_validator_rewards(
        &mut self,
        validator_id: ValidatorId,
    ) -> Result<u64, TokenomicsError> {
        let (status, amount) = {
            let v = self
                .vaults
                .get(&validator_id)
                .ok_or(TokenomicsError::ValidatorNotFound(validator_id))?;
            (v.status, v.reward_balance)
        };
        if status == ValidatorStatus::Ejected {
            return Err(TokenomicsError::ValidatorEjected(validator_id));
        }
        let new_total_rewards = self
            .total_validator_rewards
            .checked_sub(amount)
            .ok_or(TokenomicsError::InvariantViolation(
                "total_validator_rewards underflow",
            ))?;
        let new_liquid = self
            .liquid_supply
            .checked_add(amount)
            .ok_or(TokenomicsError::InvariantViolation("liquid_supply overflow"))?;
        let vault = self.vaults.get_mut(&validator_id).expect("checked above");
        vault.reward_balance = 0;
        self.total_validator_rewards = new_total_rewards;
        self.liquid_supply = new_liquid;
        Ok(amount)
    }

    /// Withdraw up to `max_amount` of a validator's earned Proof-of-Pad rewards into liquid supply.
    ///
    /// Permanently ejected equivocators are blocked from withdrawing rewards (M-12).
    pub fn withdraw_validator_reward_amount(
        &mut self,
        validator_id: ValidatorId,
        max_amount: u64,
    ) -> Result<u64, TokenomicsError> {
        let (status, available) = {
            let v = self
                .vaults
                .get(&validator_id)
                .ok_or(TokenomicsError::ValidatorNotFound(validator_id))?;
            (v.status, v.reward_balance)
        };
        if status == ValidatorStatus::Ejected {
            return Err(TokenomicsError::ValidatorEjected(validator_id));
        }
        let amount = available.min(max_amount);
        let new_total_rewards = self
            .total_validator_rewards
            .checked_sub(amount)
            .ok_or(TokenomicsError::InvariantViolation(
                "total_validator_rewards underflow",
            ))?;
        let new_liquid = self
            .liquid_supply
            .checked_add(amount)
            .ok_or(TokenomicsError::InvariantViolation("liquid_supply overflow"))?;
        let vault = self.vaults.get_mut(&validator_id).expect("checked above");
        vault.reward_balance = vault
            .reward_balance
            .checked_sub(amount)
            .ok_or(TokenomicsError::InvariantViolation("reward_balance underflow"))?;
        self.total_validator_rewards = new_total_rewards;
        self.liquid_supply = new_liquid;
        Ok(amount)
    }

    /// Mint a deterministic verified Proof-of-Pad mining payout directly into `liquid_supply`,
    /// strictly capped at the remaining `smooth_epoch_reward(self.current_epoch)` budget for
    /// the current epoch (M-23) while preserving exact conservation
    /// `circulating_supply + total_burned == total_minted`.
    pub fn mint_pop_mining_payout(&mut self, requested_amount: u64) -> Result<u64, TokenomicsError> {
        let max_epoch_mint = smooth_epoch_reward(self.current_epoch);
        let remaining_epoch_budget = max_epoch_mint.saturating_sub(self.minted_in_current_epoch);
        if requested_amount == 0 || requested_amount > remaining_epoch_budget {
            return Err(TokenomicsError::SupplyCapExceeded);
        }
        let cap = max_cumulative_supply_at_epoch(self.current_epoch);
        let new_minted = self
            .total_minted
            .checked_add(requested_amount)
            .ok_or(TokenomicsError::SupplyCapExceeded)?;
        if new_minted > cap {
            return Err(TokenomicsError::SupplyCapExceeded);
        }
        let new_circ = self
            .circulating_supply
            .checked_add(requested_amount)
            .ok_or(TokenomicsError::InvariantViolation(
                "circulating_supply overflow",
            ))?;
        let new_liquid = self
            .liquid_supply
            .checked_add(requested_amount)
            .ok_or(TokenomicsError::InvariantViolation("liquid_supply overflow"))?;
        self.total_minted = new_minted;
        self.circulating_supply = new_circ;
        self.liquid_supply = new_liquid;
        self.minted_in_current_epoch = self
            .minted_in_current_epoch
            .saturating_add(requested_amount);
        Ok(requested_amount)
    }

    /// Collect a transaction fee under the Pad-Burn fee model (`Express` vs `Shielded`).
    ///
    /// Deducts `total_fee` from liquid supply, permanently burns `burn_share` (default 20%),
    /// and credits `validator_reward_share` (default 80%) into the current epoch's reward pool.
    pub fn collect_fee(&mut self, lane: FeeLane) -> Result<FeeBreakdown, TokenomicsError> {
        let breakdown = self.config.fee_schedule.breakdown(lane);
        if self.liquid_supply < breakdown.total_fee {
            return Err(TokenomicsError::InsufficientLiquidSupply {
                required: breakdown.total_fee,
                available: self.liquid_supply,
            });
        }

        let new_liquid = self
            .liquid_supply
            .checked_sub(breakdown.total_fee)
            .ok_or(TokenomicsError::InvariantViolation("liquid_supply underflow"))?;
        let new_pending = self
            .pending_fee_rewards
            .checked_add(breakdown.validator_reward_share)
            .ok_or(TokenomicsError::InvariantViolation(
                "pending_fee_rewards overflow",
            ))?;
        let new_burned = self
            .total_burned
            .checked_add(breakdown.burn_share)
            .ok_or(TokenomicsError::InvariantViolation("total_burned overflow"))?;
        let new_circ = self
            .circulating_supply
            .checked_sub(breakdown.burn_share)
            .ok_or(TokenomicsError::InvariantViolation(
                "circulating_supply underflow",
            ))?;
        // R12 M-04: Guard cumulative fee/burn counters with `checked_add` BEFORE mutating state so
        // `total_fees_collected` can never saturate ahead of its components and break
        // `check_invariants()` / `from_bytes()`!
        let new_fees_burned_epoch = self
            .fees_burned_in_current_epoch
            .checked_add(breakdown.burn_share)
            .ok_or(TokenomicsError::InvariantViolation(
                "fees_burned_in_current_epoch overflow",
            ))?;
        let new_total_fees_collected = self
            .total_fees_collected
            .checked_add(breakdown.total_fee)
            .ok_or(TokenomicsError::InvariantViolation(
                "total_fees_collected overflow",
            ))?;
        let new_total_fees_burned = self
            .total_fees_burned
            .checked_add(breakdown.burn_share)
            .ok_or(TokenomicsError::InvariantViolation(
                "total_fees_burned overflow",
            ))?;
        let new_total_fees_rewarded = self
            .total_fees_rewarded
            .checked_add(breakdown.validator_reward_share)
            .ok_or(TokenomicsError::InvariantViolation(
                "total_fees_rewarded overflow",
            ))?;

        self.liquid_supply = new_liquid;
        self.pending_fee_rewards = new_pending;
        self.total_burned = new_burned;
        self.circulating_supply = new_circ;

        self.fees_burned_in_current_epoch = new_fees_burned_epoch;
        self.total_fees_collected = new_total_fees_collected;
        self.total_fees_burned = new_total_fees_burned;
        self.total_fees_rewarded = new_total_fees_rewarded;

        match lane {
            FeeLane::Express => self.express_tx_count = self.express_tx_count.saturating_add(1),
            FeeLane::Shielded => self.shielded_tx_count = self.shielded_tx_count.saturating_add(1),
        }

        Ok(breakdown)
    }

    /// Record verified Proof-of-Pad contributions for a validator in the current epoch.
    pub fn record_contribution(
        &mut self,
        validator_id: ValidatorId,
        contribution: EpochContribution,
    ) -> Result<(), TokenomicsError> {
        if !self.vaults.contains_key(&validator_id) {
            return Err(TokenomicsError::ValidatorNotFound(validator_id));
        }
        self.epoch_contributions
            .entry(validator_id)
            .or_default()
            .add_assign(contribution);
        Ok(())
    }

    /// Slash a misbehaving validator, permanently burning the slashed bond and forfeiting
    /// its rewards for the current epoch.
    pub fn slash_validator(
        &mut self,
        validator_id: ValidatorId,
        offense: SlashingOffense,
    ) -> Result<SlashingReceipt, TokenomicsError> {
        let vault = self
            .vaults
            .get_mut(&validator_id)
            .ok_or(TokenomicsError::ValidatorNotFound(validator_id))?;

        if vault.status == ValidatorStatus::Ejected && vault.bond == 0 && vault.reward_balance == 0 {
            return Err(TokenomicsError::AlreadyEjected(validator_id));
        }

        let slash_amount =
            ((vault.bond as u128 * offense.slash_bps() as u128) / BPS_DENOMINATOR as u128) as u64;
        // M-12: On permanent ejection (Equivocation), also confiscate & burn any unwithdrawn rewards!
        let confiscated_rewards = if matches!(offense, SlashingOffense::Equivocation) {
            vault.reward_balance
        } else {
            0
        };
        let total_burn_delta = slash_amount
            .checked_add(confiscated_rewards)
            .ok_or(TokenomicsError::InvariantViolation("slash burn overflow"))?;

        let remaining_bond = vault
            .bond
            .checked_sub(slash_amount)
            .ok_or(TokenomicsError::InvariantViolation("vault bond underflow"))?;
        let new_total_bonded = self
            .total_bonded
            .checked_sub(slash_amount)
            .ok_or(TokenomicsError::InvariantViolation("total_bonded underflow"))?;
        let new_total_rewards = self
            .total_validator_rewards
            .checked_sub(confiscated_rewards)
            .ok_or(TokenomicsError::InvariantViolation(
                "total_validator_rewards underflow",
            ))?;
        let new_circ = self
            .circulating_supply
            .checked_sub(total_burn_delta)
            .ok_or(TokenomicsError::InvariantViolation(
                "circulating_supply underflow",
            ))?;
        let new_total_burned = self
            .total_burned
            .checked_add(total_burn_delta)
            .ok_or(TokenomicsError::InvariantViolation("total_burned overflow"))?;

        vault.bond = remaining_bond;
        if confiscated_rewards > 0 {
            vault.reward_balance = 0;
        }
        vault.slashing_events = vault.slashing_events.saturating_add(1);
        vault.total_slashed = vault.total_slashed.saturating_add(total_burn_delta);
        vault.forfeited_current_epoch = true;

        vault.status = match offense {
            SlashingOffense::Equivocation => {
                vault.unbonding_unlock_epoch = None;
                ValidatorStatus::Ejected
            }
            SlashingOffense::InconsistentMpcShare => ValidatorStatus::Jailed,
            SlashingOffense::ExtendedDowntime => ValidatorStatus::Offline,
        };

        let new_status = vault.status;

        self.total_bonded = new_total_bonded;
        self.total_validator_rewards = new_total_rewards;
        self.total_burned = new_total_burned;
        self.total_slashed_burned = self.total_slashed_burned.saturating_add(total_burn_delta);
        self.circulating_supply = new_circ;

        Ok(SlashingReceipt {
            validator_id,
            offense,
            epoch: self.current_epoch,
            // L-10: Report total burned delta (bond slash + confiscated rewards on equivocation).
            slashed_amount: total_burn_delta,
            remaining_bond,
            new_status,
            epoch_rewards_forfeited: true,
        })
    }

    /// Settle the current Proof-of-Pad epoch:
    /// 1. Identifies all qualifying active honest validators (active + full flat bond +
    ///    unslashed in this epoch + meets BFT/PSS liveness thresholds).
    /// 2. Mints the remaining smooth-decay epoch subsidy (`smooth_epoch_reward(epoch)` with
    ///    perpetual `0.5 VRNM` tail emission floor) only when at least one active validator qualified.
    ///    least one qualifying validator exists.
    /// 3. Distributes `subsidy + pending_fee_rewards` via anti-plutocracy weighting:
    ///    - Equal active honest participation tranche (`equal_participation_bps`, default 70%),
    ///    - Capped verified entropy & Beaver triple availability tranche (default 30%).
    ///    If every qualifying validator has zero entropy score, 100% is split equally.
    /// 4. Rolls any integer-division dust into `pending_fee_rewards` for the next epoch,
    ///    resets per-epoch tallies, and increments `current_epoch`.
    pub fn settle_epoch(&mut self) -> EpochSettlement {
        let epoch = self.current_epoch;
        let fees_burned_in_epoch = self.fees_burned_in_current_epoch;
        let policy = self.config.pop_policy;

        // Gather qualifying active honest validators in deterministic ValidatorId order.
        let mut eligible: Vec<(ValidatorId, u64)> = Vec::new();
        for (&id, vault) in &self.vaults {
            if !vault.is_eligible_for_consensus() || vault.forfeited_current_epoch {
                continue;
            }
            let contrib = self
                .epoch_contributions
                .get(&id)
                .copied()
                .unwrap_or_default();
            if policy.meets_liveness(&contrib) {
                let score = policy.capped_entropy_score(&contrib);
                eligible.push((id, score));
            }
        }

        let mut payouts = Vec::with_capacity(eligible.len());
        let mut subsidy_minted: u64 = 0;
        let mut fee_rewards_distributed: u64 = 0;
        let mut total_distributed: u64 = 0;

        if !eligible.is_empty() {
            let scheduled = smooth_epoch_reward(epoch).saturating_sub(self.minted_in_current_epoch);
            let supply_cap = max_cumulative_supply_at_epoch(epoch);
            let supply_headroom = supply_cap.saturating_sub(self.total_minted);
            let remaining_u64_headroom = u64::MAX.saturating_sub(self.total_minted);
            let circ_headroom = u64::MAX.saturating_sub(self.circulating_supply);
            let fee_headroom = u64::MAX.saturating_sub(self.pending_fee_rewards);
            let reward_headroom = u64::MAX
                .saturating_sub(self.total_validator_rewards)
                .saturating_sub(self.pending_fee_rewards);
            subsidy_minted = scheduled
                .min(supply_headroom)
                .min(remaining_u64_headroom)
                .min(circ_headroom)
                .min(fee_headroom)
                .min(reward_headroom);

            self.total_minted = self
                .total_minted
                .checked_add(subsidy_minted)
                .expect("clamped to u64 headroom");
            self.circulating_supply = self
                .circulating_supply
                .checked_add(subsidy_minted)
                .expect("clamped to u64 headroom");

            let available_fees = self.pending_fee_rewards;
            let total_pool_u128 = (subsidy_minted as u128) + (available_fees as u128);
            let total_pool = u64::try_from(total_pool_u128).expect("bounded by u64::MAX");

            let count = eligible.len() as u128;
            let total_entropy_score: u128 = eligible.iter().map(|&(_, s)| s as u128).sum();

            let effective_equal_bps = policy.equal_participation_bps.min(BPS_DENOMINATOR);
            let (equal_pool, entropy_pool) = if total_entropy_score == 0 {
                (total_pool, 0u64)
            } else {
                let eq = ((total_pool as u128 * effective_equal_bps as u128)
                    / BPS_DENOMINATOR as u128) as u64;
                (eq, total_pool - eq)
            };

            let equal_each = (equal_pool as u128 / count) as u64;

            for &(id, score) in &eligible {
                let entropy_share = if total_entropy_score == 0 {
                    0
                } else {
                    ((entropy_pool as u128 * score as u128) / total_entropy_score) as u64
                };
                let total_reward = equal_each
                    .checked_add(entropy_share)
                    .expect("bounded by total_pool");
                total_distributed = total_distributed
                    .checked_add(total_reward)
                    .expect("bounded by total_pool");

                let vault = self.vaults.get_mut(&id).expect("eligible validator exists");
                vault.reward_balance = vault
                    .reward_balance
                    .checked_add(total_reward)
                    .expect("bounded by reward_headroom");
                self.total_validator_rewards = self
                    .total_validator_rewards
                    .checked_add(total_reward)
                    .expect("bounded by reward_headroom");

                payouts.push(ValidatorPayout {
                    validator_id: id,
                    equal_participation_reward: equal_each,
                    entropy_availability_reward: entropy_share,
                    total_reward,
                });
            }

            let dust = total_pool
                .checked_sub(total_distributed)
                .expect("total_distributed <= total_pool");
            // Subsidy is paid first, then fee rewards; any integer-division dust stays in pending_fee_rewards.
            fee_rewards_distributed = total_distributed.saturating_sub(subsidy_minted);
            self.pending_fee_rewards = dust;
        }

        // Reset epoch state and advance epoch counter without overflowing at u64::MAX.
        self.epoch_contributions.clear();
        self.fees_burned_in_current_epoch = 0;
        self.minted_in_current_epoch = 0;
        for vault in self.vaults.values_mut() {
            vault.forfeited_current_epoch = false;
        }
        self.current_epoch = self.current_epoch.saturating_add(1);

        EpochSettlement {
            epoch,
            subsidy_minted,
            fee_rewards_distributed,
            fees_burned_in_epoch,
            total_distributed,
            dust_rolled_over: self.pending_fee_rewards,
            circulating_supply: self.circulating_supply,
            total_burned: self.total_burned,
            total_minted: self.total_minted,
            payouts,
        }
    }

    /// Verify all supply and accounting invariants to the exact `vern` (panic-free via u128).
    pub fn check_invariants(&self) -> Result<(), TokenomicsError> {
        if (self.circulating_supply as u128) + (self.total_burned as u128)
            != (self.total_minted as u128)
        {
            return Err(TokenomicsError::InvariantViolation(
                "circulating_supply + total_burned != total_minted",
            ));
        }
        if (self.total_fees_burned as u128) + (self.total_slashed_burned as u128)
            != (self.total_burned as u128)
        {
            return Err(TokenomicsError::InvariantViolation(
                "total_fees_burned + total_slashed_burned != total_burned",
            ));
        }
        if (self.total_fees_burned as u128) + (self.total_fees_rewarded as u128)
            != (self.total_fees_collected as u128)
        {
            return Err(TokenomicsError::InvariantViolation(
                "total_fees_burned + total_fees_rewarded != total_fees_collected",
            ));
        }
        let sum_vault_bonds: u128 = self.vaults.values().map(|v| v.bond as u128).sum();
        if sum_vault_bonds != (self.total_bonded as u128) {
            return Err(TokenomicsError::InvariantViolation(
                "sum(vault.bond) != total_bonded",
            ));
        }
        let sum_vault_rewards: u128 = self
            .vaults
            .values()
            .map(|v| v.reward_balance as u128)
            .sum();
        if sum_vault_rewards != (self.total_validator_rewards as u128) {
            return Err(TokenomicsError::InvariantViolation(
                "sum(vault.reward_balance) != total_validator_rewards",
            ));
        }
        // M-21: Enforce supply schedule ceilings and ejected-vault zero-balance invariants!
        if self.total_minted > max_cumulative_supply_at_epoch(self.current_epoch) {
            return Err(TokenomicsError::InvariantViolation(
                "total_minted exceeds max_cumulative_supply_at_epoch",
            ));
        }
        if self.minted_in_current_epoch > smooth_epoch_reward(self.current_epoch) {
            return Err(TokenomicsError::InvariantViolation(
                "minted_in_current_epoch exceeds smooth_epoch_reward(current_epoch)",
            ));
        }
        for vault in self.vaults.values() {
            if vault.status == ValidatorStatus::Ejected
                && (vault.bond != 0 || vault.reward_balance != 0)
            {
                return Err(TokenomicsError::InvariantViolation(
                    "ejected vault must have zero bond and zero reward_balance",
                ));
            }
        }
        let sub_ledger_total: u128 = (self.liquid_supply as u128)
            + (self.total_bonded as u128)
            + (self.pending_fee_rewards as u128)
            + (self.total_validator_rewards as u128);
        if sub_ledger_total != (self.circulating_supply as u128) {
            return Err(TokenomicsError::InvariantViolation(
                "sub-ledger sum != circulating_supply",
            ));
        }
        Ok(())
    }

    /// Perform a full deterministic emission, fee-burn, and tail-supply invariant audit.
    ///
    /// Verifies:
    /// 1. Exact supply conservation: `circulating_supply + total_burned == total_minted`.
    /// 2. Cumulative emission ceiling: `total_minted <= max_cumulative_supply_at_epoch(current_epoch)`.
    /// 3. Exact sub-ledger accounting: `liquid_supply + total_bonded + pending_fee_rewards + total_validator_rewards == circulating_supply`
    ///    (collapsing to `liquid_supply + total_bonded == circulating_supply` when no rewards are pending/unclaimed).
    /// 4. Canonical fee burn policy: `fee_burn_bps == DEFAULT_FEE_BURN_BPS` (`2_000` bps = 20%).
    /// 5. Monotonic smooth-decay schedule floor: `smooth_epoch_reward(epoch) >= TAIL_EMISSION_PER_EPOCH`
    ///    from genesis (`epoch = 0`) through perpetual tail emission (`SMOOTH_TAIL_REACHED_EPOCH..=u64::MAX`).
    pub fn audit_emission_invariants(&self) -> Result<EmissionAuditSummary, TokenomicsError> {
        self.check_invariants()?;

        if self.config.fee_schedule.burn_bps != DEFAULT_FEE_BURN_BPS {
            return Err(TokenomicsError::InvariantViolation(
                "fee_burn_bps differs from canonical default 2000 bps",
            ));
        }

        let max_cumulative_supply_cap = max_cumulative_supply_at_epoch(self.current_epoch);
        if self.total_minted > max_cumulative_supply_cap {
            return Err(TokenomicsError::InvariantViolation(
                "total_minted exceeds max_cumulative_supply_at_epoch",
            ));
        }

        let current_epoch_reward = smooth_epoch_reward(self.current_epoch);
        if current_epoch_reward < TAIL_EMISSION_PER_EPOCH {
            return Err(TokenomicsError::InvariantViolation(
                "smooth_epoch_reward(current_epoch) fell below TAIL_EMISSION_PER_EPOCH",
            ));
        }

        // Verify schedule floor and monotonicity across genesis through perpetual tail emission.
        let schedule_checkpoints = [
            0u64,
            1,
            1_000,
            EPOCHS_PER_HALVING,
            SMOOTH_TAIL_REACHED_EPOCH.saturating_sub(1),
            SMOOTH_TAIL_REACHED_EPOCH,
            SMOOTH_TAIL_REACHED_EPOCH.saturating_add(1_000),
            u64::MAX,
        ];
        let mut prev_reward = u64::MAX;
        for ep in schedule_checkpoints {
            let r = smooth_epoch_reward(ep);
            if r < TAIL_EMISSION_PER_EPOCH {
                return Err(TokenomicsError::InvariantViolation(
                    "smooth_epoch_reward fell below TAIL_EMISSION_PER_EPOCH",
                ));
            }
            if r > prev_reward {
                return Err(TokenomicsError::InvariantViolation(
                    "smooth_epoch_reward violated monotonic non-increasing decay",
                ));
            }
            if ep >= SMOOTH_TAIL_REACHED_EPOCH && r != TAIL_EMISSION_PER_EPOCH {
                return Err(TokenomicsError::InvariantViolation(
                    "tail epoch reward differs from TAIL_EMISSION_PER_EPOCH",
                ));
            }
            prev_reward = r;
        }

        if self.pending_fee_rewards == 0
            && self.total_validator_rewards == 0
            && (self.liquid_supply as u128) + (self.total_bonded as u128)
                != (self.circulating_supply as u128)
        {
            return Err(TokenomicsError::InvariantViolation(
                "liquid_supply + total_bonded != circulating_supply",
            ));
        }

        Ok(EmissionAuditSummary {
            current_epoch: self.current_epoch,
            total_minted: self.total_minted,
            total_burned: self.total_burned,
            circulating_supply: self.circulating_supply,
            liquid_supply: self.liquid_supply,
            total_bonded: self.total_bonded,
            pending_fee_rewards: self.pending_fee_rewards,
            total_validator_rewards: self.total_validator_rewards,
            max_cumulative_supply_cap,
            current_epoch_reward,
            tail_emission_per_epoch: TAIL_EMISSION_PER_EPOCH,
            fee_burn_bps: self.config.fee_schedule.burn_bps,
            in_tail_emission: self.current_epoch >= SMOOTH_TAIL_REACHED_EPOCH,
        })
    }

    // --- Read-only accessors ---

    pub const fn config(&self) -> &TokenomicsConfig {
        &self.config
    }

    pub const fn current_epoch(&self) -> u64 {
        self.current_epoch
    }

    pub const fn total_minted(&self) -> u64 {
        self.total_minted
    }

    pub const fn total_burned(&self) -> u64 {
        self.total_burned
    }

    pub const fn circulating_supply(&self) -> u64 {
        self.circulating_supply
    }

    pub const fn liquid_supply(&self) -> u64 {
        self.liquid_supply
    }

    pub const fn total_bonded(&self) -> u64 {
        self.total_bonded
    }

    pub const fn pending_fee_rewards(&self) -> u64 {
        self.pending_fee_rewards
    }

    pub const fn total_fees_collected(&self) -> u64 {
        self.total_fees_collected
    }

    pub const fn total_fees_burned(&self) -> u64 {
        self.total_fees_burned
    }

    pub const fn total_fees_rewarded(&self) -> u64 {
        self.total_fees_rewarded
    }

    pub const fn total_slashed_burned(&self) -> u64 {
        self.total_slashed_burned
    }

    pub const fn express_tx_count(&self) -> u64 {
        self.express_tx_count
    }

    pub const fn shielded_tx_count(&self) -> u64 {
        self.shielded_tx_count
    }

    pub fn vault(&self, validator_id: ValidatorId) -> Option<&ValidatorVault> {
        self.vaults.get(&validator_id)
    }

    pub fn vaults(&self) -> &BTreeMap<ValidatorId, ValidatorVault> {
        &self.vaults
    }

    pub const fn minted_in_current_epoch(&self) -> u64 {
        self.minted_in_current_epoch
    }

    /// Total consensus voting power across all active bonded validators (1 per seat).
    pub fn total_voting_power(&self) -> u64 {
        self.vaults
            .values()
            .fold(0u64, |acc, v| acc.saturating_add(v.voting_power()))
    }

    /// Deterministic binary serialization of the full `TokenomicsEngine` state (H-21, H-27).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(256 + self.vaults.len() * 73);
        out.extend_from_slice(b"VTOK02");
        out.extend_from_slice(&self.config.required_bond.to_le_bytes());
        out.extend_from_slice(&self.config.fee_schedule.express_fee.to_le_bytes());
        out.extend_from_slice(&self.config.fee_schedule.shielded_fee.to_le_bytes());
        out.extend_from_slice(&self.config.fee_schedule.burn_bps.to_le_bytes());
        out.extend_from_slice(&self.config.fee_schedule.shielded_beaver_triples.to_le_bytes());
        out.extend_from_slice(&self.config.pop_policy.equal_participation_bps.to_le_bytes());
        out.extend_from_slice(&self.config.pop_policy.min_blocks_finalized.to_le_bytes());
        out.extend_from_slice(&self.config.pop_policy.min_pss_refreshes.to_le_bytes());
        out.extend_from_slice(&self.config.pop_policy.pad_page_weight.to_le_bytes());
        out.extend_from_slice(&self.config.pop_policy.beaver_triple_weight.to_le_bytes());
        out.extend_from_slice(&self.config.pop_policy.max_entropy_score_cap.to_le_bytes());
        out.extend_from_slice(&self.current_epoch.to_le_bytes());
        out.extend_from_slice(&self.total_minted.to_le_bytes());
        out.extend_from_slice(&self.total_burned.to_le_bytes());
        out.extend_from_slice(&self.circulating_supply.to_le_bytes());
        out.extend_from_slice(&self.liquid_supply.to_le_bytes());
        out.extend_from_slice(&self.total_bonded.to_le_bytes());
        out.extend_from_slice(&self.pending_fee_rewards.to_le_bytes());
        out.extend_from_slice(&self.total_validator_rewards.to_le_bytes());
        out.extend_from_slice(&self.fees_burned_in_current_epoch.to_le_bytes());
        out.extend_from_slice(&self.total_fees_collected.to_le_bytes());
        out.extend_from_slice(&self.total_fees_burned.to_le_bytes());
        out.extend_from_slice(&self.total_fees_rewarded.to_le_bytes());
        out.extend_from_slice(&self.total_slashed_burned.to_le_bytes());
        out.extend_from_slice(&self.express_tx_count.to_le_bytes());
        out.extend_from_slice(&self.shielded_tx_count.to_le_bytes());
        out.extend_from_slice(&self.minted_in_current_epoch.to_le_bytes());
        out.extend_from_slice(&(self.vaults.len() as u32).to_le_bytes());
        for v in self.vaults.values() {
            out.extend_from_slice(&v.validator_id.to_le_bytes());
            out.extend_from_slice(&v.bond.to_le_bytes());
            out.extend_from_slice(&v.required_bond.to_le_bytes());
            out.extend_from_slice(&v.reward_balance.to_le_bytes());
            let st: u8 = match v.status {
                ValidatorStatus::Active => 0,
                ValidatorStatus::Offline => 1,
                ValidatorStatus::Jailed => 2,
                ValidatorStatus::Ejected => 3,
                ValidatorStatus::Probation => 4,
            };
            out.push(st);
            out.extend_from_slice(&v.slashing_events.to_le_bytes());
            out.extend_from_slice(&v.total_slashed.to_le_bytes());
            out.push(u8::from(v.forfeited_current_epoch));
            match v.unbonding_unlock_epoch {
                Some(ep) => {
                    out.push(1);
                    out.extend_from_slice(&ep.to_le_bytes());
                }
                None => out.push(0),
            }
            out.push(u8::from(v.promoted_to_core));
            out.extend_from_slice(&v.probation_end_epoch.to_le_bytes());
        }
        out.extend_from_slice(&(self.epoch_contributions.len() as u32).to_le_bytes());
        for (&vid, c) in &self.epoch_contributions {
            out.extend_from_slice(&vid.to_le_bytes());
            out.extend_from_slice(&c.pad_pages_supplied.to_le_bytes());
            out.extend_from_slice(&c.beaver_triples_contributed.to_le_bytes());
            out.extend_from_slice(&c.blocks_finalized.to_le_bytes());
            out.extend_from_slice(&c.pss_refreshes_completed.to_le_bytes());
        }
        out
    }

    /// Deserialize a `TokenomicsEngine` from bytes written by [`Self::to_bytes`] and verify invariants (H-21).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, TokenomicsError> {
        let mut pos = 0usize;
        let read_exact = |p: &mut usize, n: usize| -> Result<&[u8], TokenomicsError> {
            let end = p
                .checked_add(n)
                .ok_or(TokenomicsError::InvalidConfig("truncated tokenomics state"))?;
            if end > bytes.len() {
                return Err(TokenomicsError::InvalidConfig("truncated tokenomics state"));
            }
            let slice = &bytes[*p..end];
            *p = end;
            Ok(slice)
        };
        let read_u64 = |p: &mut usize| -> Result<u64, TokenomicsError> {
            let b = read_exact(p, 8)?;
            Ok(u64::from_le_bytes(b.try_into().unwrap()))
        };
        let read_u32 = |p: &mut usize| -> Result<u32, TokenomicsError> {
            let b = read_exact(p, 4)?;
            Ok(u32::from_le_bytes(b.try_into().unwrap()))
        };
        let read_u16 = |p: &mut usize| -> Result<u16, TokenomicsError> {
            let b = read_exact(p, 2)?;
            Ok(u16::from_le_bytes(b.try_into().unwrap()))
        };
        let read_u8 = |p: &mut usize| -> Result<u8, TokenomicsError> {
            Ok(read_exact(p, 1)?[0])
        };

        let magic = read_exact(&mut pos, 6)?;
        let is_v2 = match magic {
            b"VTOK02" => true,
            b"VTOK01" => false,
            _ => return Err(TokenomicsError::InvalidConfig("invalid tokenomics magic")),
        };
        let required_bond = read_u64(&mut pos)?;
        let express_fee = read_u64(&mut pos)?;
        let shielded_fee = read_u64(&mut pos)?;
        let burn_bps = read_u16(&mut pos)?;
        let shielded_beaver_triples = read_u32(&mut pos)?;
        let equal_participation_bps = read_u16(&mut pos)?;
        let min_blocks_finalized = read_u64(&mut pos)?;
        let min_pss_refreshes = read_u64(&mut pos)?;
        let pad_page_weight = read_u64(&mut pos)?;
        let beaver_triple_weight = read_u64(&mut pos)?;
        let max_entropy_score_cap = read_u64(&mut pos)?;
        let config = TokenomicsConfig {
            required_bond,
            fee_schedule: FeeSchedule {
                express_fee,
                shielded_fee,
                burn_bps,
                shielded_beaver_triples,
            },
            pop_policy: PopRewardPolicy {
                equal_participation_bps,
                min_blocks_finalized,
                min_pss_refreshes,
                pad_page_weight,
                beaver_triple_weight,
                max_entropy_score_cap,
            },
        };
        config.validate()?;

        let current_epoch = read_u64(&mut pos)?;
        let total_minted = read_u64(&mut pos)?;
        let total_burned = read_u64(&mut pos)?;
        let circulating_supply = read_u64(&mut pos)?;
        let liquid_supply = read_u64(&mut pos)?;
        let total_bonded = read_u64(&mut pos)?;
        let pending_fee_rewards = read_u64(&mut pos)?;
        let total_validator_rewards = read_u64(&mut pos)?;
        let fees_burned_in_current_epoch = read_u64(&mut pos)?;
        let total_fees_collected = read_u64(&mut pos)?;
        let total_fees_burned = read_u64(&mut pos)?;
        let total_fees_rewarded = read_u64(&mut pos)?;
        let total_slashed_burned = read_u64(&mut pos)?;
        let express_tx_count = read_u64(&mut pos)?;
        let shielded_tx_count = read_u64(&mut pos)?;
        let minted_in_current_epoch = read_u64(&mut pos)?;

        let vault_count = read_u32(&mut pos)? as usize;
        if vault_count > 100_000 {
            return Err(TokenomicsError::InvalidConfig("vault count exceeds limit"));
        }
        let mut vaults = BTreeMap::new();
        for _ in 0..vault_count {
            let validator_id = read_u64(&mut pos)?;
            let bond = read_u64(&mut pos)?;
            let v_req = read_u64(&mut pos)?;
            let reward_balance = read_u64(&mut pos)?;
            let status = match read_u8(&mut pos)? {
                0 => ValidatorStatus::Active,
                1 => ValidatorStatus::Offline,
                2 => ValidatorStatus::Jailed,
                3 => ValidatorStatus::Ejected,
                4 => ValidatorStatus::Probation,
                _ => return Err(TokenomicsError::InvalidConfig("invalid validator status")),
            };
            let slashing_events = read_u32(&mut pos)?;
            let total_slashed = read_u64(&mut pos)?;
            let forfeited_current_epoch = read_u8(&mut pos)? != 0;
            let unbonding_unlock_epoch = match read_u8(&mut pos)? {
                0 => None,
                1 => Some(read_u64(&mut pos)?),
                _ => return Err(TokenomicsError::InvalidConfig("invalid unbonding tag")),
            };
            let (promoted_to_core, probation_end_epoch) = if is_v2 {
                let p = match read_u8(&mut pos)? {
                    0 => false,
                    1 => true,
                    _ => return Err(TokenomicsError::InvalidConfig("invalid promoted_to_core flag")),
                };
                let end_ep = read_u64(&mut pos)?;
                (p, end_ep)
            } else {
                // M-21: Fail closed on legacy VTOK01: only Active vaults are guaranteed already
                // promoted to core; never clear probation tracking on Offline/Jailed vaults.
                (status == ValidatorStatus::Active, 0)
            };
            if status == ValidatorStatus::Active && !promoted_to_core {
                return Err(TokenomicsError::InvalidConfig(
                    "active vault cannot have promoted_to_core == false",
                ));
            }
            // M-16: Enforce full vault invariants on deserialization.
            if vaults.contains_key(&validator_id) {
                return Err(TokenomicsError::InvalidConfig(
                    "duplicate validator_id in serialized tokenomics vaults",
                ));
            }
            if v_req == 0 || v_req < config.required_bond {
                return Err(TokenomicsError::InvalidConfig(
                    "vault required_bond below config.required_bond or zero",
                ));
            }
            match status {
                ValidatorStatus::Active | ValidatorStatus::Probation => {
                    if bond != v_req || unbonding_unlock_epoch.is_some() {
                        return Err(TokenomicsError::InvalidConfig(
                            "active/probation vault must hold exact required_bond with no unbonding lockup",
                        ));
                    }
                }
                ValidatorStatus::Ejected => {
                    if bond != 0 || reward_balance != 0 || unbonding_unlock_epoch.is_some() {
                        return Err(TokenomicsError::InvalidConfig(
                            "ejected vault must have zero bond, zero reward_balance, and no unbonding lockup",
                        ));
                    }
                }
                ValidatorStatus::Offline | ValidatorStatus::Jailed => {
                    if bond > v_req {
                        return Err(TokenomicsError::InvalidConfig(
                            "offline/jailed vault bond exceeds required_bond",
                        ));
                    }
                }
            }
            vaults.insert(
                validator_id,
                ValidatorVault {
                    validator_id,
                    bond,
                    required_bond: v_req,
                    reward_balance,
                    status,
                    slashing_events,
                    total_slashed,
                    forfeited_current_epoch,
                    unbonding_unlock_epoch,
                    promoted_to_core,
                    probation_end_epoch,
                },
            );
        }

        let contrib_count = read_u32(&mut pos)? as usize;
        if contrib_count > 100_000 {
            return Err(TokenomicsError::InvalidConfig("contrib count exceeds limit"));
        }
        let mut epoch_contributions = BTreeMap::new();
        for _ in 0..contrib_count {
            let vid = read_u64(&mut pos)?;
            if epoch_contributions.contains_key(&vid) {
                return Err(TokenomicsError::InvalidConfig(
                    "duplicate validator_id in serialized epoch_contributions",
                ));
            }
            let pad_pages_supplied = read_u64(&mut pos)?;
            let beaver_triples_contributed = read_u64(&mut pos)?;
            let blocks_finalized = read_u64(&mut pos)?;
            let pss_refreshes_completed = read_u64(&mut pos)?;
            epoch_contributions.insert(
                vid,
                EpochContribution {
                    pad_pages_supplied,
                    beaver_triples_contributed,
                    blocks_finalized,
                    pss_refreshes_completed,
                },
            );
        }

        if pos != bytes.len() {
            return Err(TokenomicsError::InvalidConfig("trailing bytes in tokenomics state"));
        }
        let engine = Self {
            config,
            current_epoch,
            total_minted,
            total_burned,
            circulating_supply,
            liquid_supply,
            total_bonded,
            pending_fee_rewards,
            total_validator_rewards,
            fees_burned_in_current_epoch,
            total_fees_collected,
            total_fees_burned,
            total_fees_rewarded,
            total_slashed_burned,
            express_tx_count,
            shielded_tx_count,
            minted_in_current_epoch,
            vaults,
            epoch_contributions,
        };
        engine.check_invariants()?;
        Ok(engine)
    }
}

// ============================================================================
// v4.0 Per-Shard Dynamic 1-Vern Micro-Fee Market (Anti-Spam Congestion Ramp)
// ============================================================================

/// v4.0 Express / Owned Fast-Path micro-fee floor: `1 vern` (`10^-8 VRNM`).
pub const SHARD_EXPRESS_FEE_FLOOR_VERN: u64 = 1;

/// v4.0 Shielded SPDZ micro-fee floor: `25 vern` (`2.5 * 10^-7 VRNM`).
pub const SHARD_SHIELDED_FEE_FLOOR_VERN: u64 = 25;

/// Utilization threshold above which a shard's fee multiplier ramps exponentially (`5,000 bps = 50%`).
pub const SHARD_CONGESTION_THRESHOLD_BPS: u16 = 5_000;

/// Maximum per-shard fee multiplier (`1_000_000x` -> `10^6 vern = 0.01 VRNM` ceiling under extreme spam)
/// preventing `u64` overflow while making sustained DoS spam economically prohibitive.
pub const SHARD_MAX_FEE_MULTIPLIER: u64 = 1_000_000;

/// Per-shard dynamic fee state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ShardFeeState {
    pub shard_id: u16,
    /// Current integer congestion multiplier (`1` at idle up to `SHARD_MAX_FEE_MULTIPLIER`).
    pub multiplier: u64,
    /// Last observed shard utilization in basis points (`0..=10_000`).
    pub last_utilization_bps: u16,
    /// Cumulative fees permanently burned on this shard (`20%` of collected fees).
    pub total_burned_vern: u64,
    /// Cumulative fees routed to honest active validators on this shard (`80%` of collected fees).
    pub total_validator_rewards_vern: u64,
    /// Fractional basis-point remainder carried across 1-vern micro-fees so even the 1-vern
    /// floor burns an exact long-run 20% instead of truncating to 0 (M-12).
    pub burn_remainder_bps: u64,
}

impl ShardFeeState {
    pub const fn new(shard_id: u16) -> Self {
        Self {
            shard_id,
            multiplier: 1,
            last_utilization_bps: 0,
            total_burned_vern: 0,
            total_validator_rewards_vern: 0,
            burn_remainder_bps: 0,
        }
    }
}

/// Receipt emitted by [`ShardDynamicFeeMarket::collect_shard_fee`] with exact `20% / 80%` conservation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ShardFeeReceipt {
    pub shard_id: u16,
    pub lane: FeeLane,
    pub total_fee_vern: u64,
    pub burned_vern: u64,
    pub validator_reward_vern: u64,
    pub active_multiplier: u64,
}

/// Per-shard dynamic micro-fee market (`1 vern` Express/Owned floor, `25 vern` Shielded floor,
/// `20%` permanent burn / `80%` honest validator reward).
///
/// Spamming one shard ramps ONLY that congested shard's fee multiplier exponentially while every
/// other healthy shard remains strictly at `1 vern` (`10^-8 VRNM`), and L2 `ItStreamChannel`
/// off-chain ticks stay `0 vern` (feeless!).
#[derive(Debug, Clone)]
pub struct ShardDynamicFeeMarket {
    pub express_floor_vern: u64,
    pub shielded_floor_vern: u64,
    pub burn_bps: u16,
    pub congestion_threshold_bps: u16,
    pub max_multiplier: u64,
    shards: BTreeMap<u16, ShardFeeState>,
}

impl Default for ShardDynamicFeeMarket {
    fn default() -> Self {
        Self {
            express_floor_vern: SHARD_EXPRESS_FEE_FLOOR_VERN,
            shielded_floor_vern: SHARD_SHIELDED_FEE_FLOOR_VERN,
            burn_bps: DEFAULT_FEE_BURN_BPS,
            congestion_threshold_bps: SHARD_CONGESTION_THRESHOLD_BPS,
            max_multiplier: SHARD_MAX_FEE_MULTIPLIER,
            shards: BTreeMap::new(),
        }
    }
}

impl ShardDynamicFeeMarket {
    pub fn new() -> Self {
        Self::default()
    }

    /// Inspect current per-shard fee state (returns default idle `1x` state if untouched).
    pub fn shard_state(&self, shard_id: u16) -> ShardFeeState {
        self.shards
            .get(&shard_id)
            .copied()
            .unwrap_or_else(|| ShardFeeState::new(shard_id))
    }

    /// Quote the exact current fee (in `vern`) for `shard_id` and `lane`.
    #[inline]
    pub fn quote_fee(&self, shard_id: u16, lane: FeeLane) -> u64 {
        let base = match lane {
            FeeLane::Express => self.express_floor_vern,
            FeeLane::Shielded => self.shielded_floor_vern,
        };
        let mult = self.shard_state(shard_id).multiplier.max(1);
        base.saturating_mul(mult)
    }

    /// Validate market parameters (`burn_bps <= 10_000`, `max_multiplier >= 1`, M-12).
    pub fn validate(&self) -> Result<(), TokenomicsError> {
        if self.burn_bps > BPS_DENOMINATOR {
            return Err(TokenomicsError::InvalidConfig(
                "shard fee market burn_bps must be <= 10_000",
            ));
        }
        if self.max_multiplier == 0 {
            return Err(TokenomicsError::InvalidConfig(
                "shard fee market max_multiplier must be >= 1",
            ));
        }
        Ok(())
    }

    /// Update ONE shard's congestion multiplier from its observed utilization (`0..=10_000` bps)
    /// without affecting any other shard!
    ///
    /// - `utilization_bps > 5000` (50%): exponential ramp (`2x` per step above 50%, `4x` above 85%),
    ///   capped safely at `max_multiplier.max(1)` (zero overflow, M-12).
    /// - `utilization_bps <= 5000`: exponential decay (`multiplier / 2`, floor `1`) back to `1 vern`.
    pub fn update_shard_utilization(&mut self, shard_id: u16, utilization_bps: u16) -> u64 {
        let clamped_util = utilization_bps.min(BPS_DENOMINATOR);
        let max_mult = self.max_multiplier.max(1);
        let entry = self
            .shards
            .entry(shard_id)
            .or_insert_with(|| ShardFeeState::new(shard_id));
        entry.last_utilization_bps = clamped_util;
        if clamped_util > 8_500 {
            entry.multiplier = entry.multiplier.saturating_mul(4).clamp(1, max_mult);
        } else if clamped_util > self.congestion_threshold_bps {
            entry.multiplier = entry.multiplier.saturating_mul(2).clamp(1, max_mult);
        } else {
            entry.multiplier = (entry.multiplier / 2).max(1);
        }
        entry.multiplier
    }

    /// Collect and split a fee on `shard_id` with exact conservation
    /// (`burned_vern + validator_reward_vern == total_fee_vern`, exact long-run `20%` burn / `80%`
    /// reward even at the `1 vern` floor via fractional bps accumulation, M-12).
    pub fn collect_shard_fee(&mut self, shard_id: u16, lane: FeeLane) -> ShardFeeReceipt {
        let total = self.quote_fee(shard_id, lane);
        let effective_burn_bps = self.burn_bps.min(BPS_DENOMINATOR) as u128;
        let entry = self
            .shards
            .entry(shard_id)
            .or_insert_with(|| ShardFeeState::new(shard_id));
        let denom = BPS_DENOMINATOR as u128;
        let acc_bps = (entry.burn_remainder_bps as u128)
            .saturating_add((total as u128).saturating_mul(effective_burn_bps));
        let burned_raw = (acc_bps / denom) as u64;
        let burned = burned_raw.min(total);
        entry.burn_remainder_bps = (acc_bps - (burned as u128 * denom)).min(denom - 1) as u64;
        let reward = total - burned; // Exact conservation: burned + reward == total!
        entry.total_burned_vern = entry.total_burned_vern.saturating_add(burned);
        entry.total_validator_rewards_vern =
            entry.total_validator_rewards_vern.saturating_add(reward);
        ShardFeeReceipt {
            shard_id,
            lane,
            total_fee_vern: total,
            burned_vern: burned,
            validator_reward_vern: reward,
            active_multiplier: entry.multiplier,
        }
    }
}

// ============================================================================
// v4.1 LWMA-1 Proof-of-Pad Network Difficulty Controller (Integer-Only)
// ============================================================================

/// Default LWMA-1 rolling window length (60 solved rounds).
pub const DEFAULT_DIFFICULTY_WINDOW: usize = 60;

/// Default target PoP round interval in seconds (10 seconds).
pub const DEFAULT_POP_TARGET_INTERVAL_SECS: u64 = 10;

/// Minimum allowed network difficulty floor (`1`).
pub const MIN_NETWORK_DIFFICULTY: u64 = 1;

/// Default testnet starting difficulty (`4` expected hashes -> <1ms on 1 CPU, scales smoothly up).
pub const DEFAULT_TESTNET_INITIAL_DIFFICULTY: u64 = 4;

/// Maximum network difficulty ceiling (`u64::MAX / 4`) preventing overflow in LWMA arithmetic.
pub const MAX_NETWORK_DIFFICULTY: u64 = u64::MAX / 4;

/// Deterministic integer-only clamped **LWMA-1** (Linear Weighted Moving Average) network
/// difficulty controller for Proof-of-Pad (`PoP`) mining.
///
/// - Smoothly scales difficulty UP when fast CPUs / clusters submit rounds faster than
///   `target_interval_secs` and DOWN when submissions slow down.
/// - Clamps every inter-round solve time to `[1, 6 * target_interval_secs]` so negative,
///   reordered, or extreme future timestamps cannot exploit difficulty (time-warp proof).
/// - Uses zero floating-point operations and overflow-safe `u128` arithmetic.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NetworkDifficultyController {
    window: usize,
    target_interval_secs: u64,
    min_difficulty: u64,
    max_difficulty: u64,
    current_difficulty: u64,
    timestamps: VecDeque<u64>,
    difficulties: VecDeque<u64>,
}

impl Default for NetworkDifficultyController {
    fn default() -> Self {
        Self::testnet_default()
    }
}

/// Maximum permitted future timestamp drift beyond local wall clock for LWMA-1 solves (H-28).
pub const MAX_FUTURE_DRIFT_SECS: u64 = 120;

/// Rolling Median-Time-Past (MTP) window size (last 11 solves, H-28).
const LWMA_MTP_WINDOW: usize = 11;

impl NetworkDifficultyController {
    /// Create a new LWMA-1 difficulty controller with explicit parameters.
    pub fn new(window: usize, target_interval_secs: u64, initial_difficulty: u64) -> Self {
        let clamped_window = window.clamp(2, 1_024);
        let target = target_interval_secs.max(1);
        let init_d = initial_difficulty.clamp(MIN_NETWORK_DIFFICULTY, MAX_NETWORK_DIFFICULTY);
        Self {
            window: clamped_window,
            target_interval_secs: target,
            min_difficulty: MIN_NETWORK_DIFFICULTY,
            max_difficulty: MAX_NETWORK_DIFFICULTY,
            current_difficulty: init_d,
            timestamps: VecDeque::with_capacity(clamped_window + 1),
            difficulties: VecDeque::with_capacity(clamped_window + 1),
        }
    }

    /// Testnet default: 60-round LWMA window, 10s target interval, initial difficulty 4.
    pub fn testnet_default() -> Self {
        Self::new(
            DEFAULT_DIFFICULTY_WINDOW,
            DEFAULT_POP_TARGET_INTERVAL_SECS,
            DEFAULT_TESTNET_INITIAL_DIFFICULTY,
        )
    }

    /// Current required difficulty for the next Proof-of-Pad round (`>= 1`).
    #[inline]
    pub const fn current_difficulty(&self) -> u64 {
        self.current_difficulty
    }

    /// Configured target interval between solved rounds in seconds.
    #[inline]
    pub const fn target_interval_secs(&self) -> u64 {
        self.target_interval_secs
    }

    /// Configured rolling LWMA window length.
    #[inline]
    pub const fn window(&self) -> usize {
        self.window
    }

    /// Number of solved rounds currently retained in the rolling window.
    #[inline]
    pub fn sample_count(&self) -> usize {
        self.timestamps.len()
    }

    /// Rolling Median-Time-Past (MTP) over the most recent `min(len, 11)` solve timestamps (H-28).
    /// Returns `0` if no solves have been recorded yet.
    pub fn median_time_past(&self) -> u64 {
        if self.timestamps.is_empty() {
            return 0;
        }
        let take = self.timestamps.len().min(LWMA_MTP_WINDOW);
        let start = self.timestamps.len() - take;
        let mut recent: Vec<u64> = self.timestamps.iter().skip(start).copied().collect();
        recent.sort_unstable();
        recent[recent.len() / 2]
    }

    /// Validate `timestamp_secs` strictly against BOTH rolling Median-Time-Past (`>= MTP`, or
    /// `>= wall_clock_secs - MAX_FUTURE_DRIFT_SECS` on the initial solve) AND wall-clock future
    /// drift (`<= wall_clock_secs + MAX_FUTURE_DRIFT_SECS`) BEFORE recording the solve into
    /// LWMA-1 (H-28 & R12 H-06).
    pub fn record_solve_validated(
        &mut self,
        timestamp_secs: u64,
        wall_clock_secs: u64,
    ) -> Result<u64, TokenomicsError> {
        let max_allowed_future = wall_clock_secs.saturating_add(MAX_FUTURE_DRIFT_SECS);
        if timestamp_secs > max_allowed_future {
            return Err(TokenomicsError::InvalidConfig(
                "solve timestamp exceeds wall_clock + MAX_FUTURE_DRIFT_SECS",
            ));
        }
        if self.timestamps.is_empty() {
            // R12 H-06: Enforce lower bound on initial solve so timestamp_secs = 0 cannot seed a
            // massive wall-clock gap.
            let min_initial_ts = wall_clock_secs.saturating_sub(MAX_FUTURE_DRIFT_SECS);
            if timestamp_secs < min_initial_ts {
                return Err(TokenomicsError::InvalidConfig(
                    "initial solve timestamp is older than wall_clock - MAX_FUTURE_DRIFT_SECS",
                ));
            }
        } else if timestamp_secs < self.median_time_past() {
            return Err(TokenomicsError::InvalidConfig(
                "solve timestamp is older than rolling Median-Time-Past (MTP)",
            ));
        }
        Ok(self.record_solve(timestamp_secs))
    }

    /// Record a newly verified PoP round solved at `timestamp_secs` and compute the next
    /// clamped LWMA-1 difficulty. Returns the updated `current_difficulty`.
    ///
    /// H-28 & R12 H-06 Hardening:
    /// - Floors stored timestamps at rolling `MTP` without capping at `last_ts + 6*T` (eliminating
    ///   multi-round catch-up debt after legitimate outages or Glass-Break freezes),
    /// - Clamps each LWMA interval `raw_dt` to `[1, 6*T]` and per-round difficulty change strictly
    ///   to `[0.5x, 2.0x]` within `[min, max]`.
    pub fn record_solve(&mut self, timestamp_secs: u64) -> u64 {
        let solved_diff = self.current_difficulty;
        let max_dt = self.target_interval_secs.saturating_mul(6).max(1);
        let stored_ts = if !self.timestamps.is_empty() {
            let mtp = self.median_time_past();
            timestamp_secs.max(mtp)
        } else {
            timestamp_secs
        };

        if self.timestamps.len() >= self.window + 1 {
            self.timestamps.pop_front();
            self.difficulties.pop_front();
        }
        self.timestamps.push_back(stored_ts);
        self.difficulties.push_back(solved_diff);

        let len = self.timestamps.len();
        if len < 2 {
            return self.current_difficulty;
        }

        let mut weighted_solvetimes: u128 = 0;
        let mut sum_difficulties: u128 = 0;
        let mut sum_weights: u128 = 0;

        // H-18: Track a monotonic running max_seen_timestamp baseline across the LWMA window so
        // oscillating timestamps [T, T+60, T+1, T+61, ...] cannot pull prev_t backward and
        // collapse difficulty down to 1!
        let mut prev_t = self.timestamps[0];
        for i in 1..len {
            let cur_t = self.timestamps[i].max(prev_t);
            // Clamp solve time to [1, 6 * T]: defeats negative, oscillating, and future warps.
            let raw_dt = cur_t.saturating_sub(prev_t);
            let clamped_dt = raw_dt.clamp(1, max_dt);
            prev_t = cur_t;
            let w = i as u128;
            weighted_solvetimes =
                weighted_solvetimes.saturating_add(w.saturating_mul(clamped_dt as u128));
            sum_difficulties = sum_difficulties.saturating_add(self.difficulties[i] as u128);
            sum_weights = sum_weights.saturating_add(w);
        }

        let k = (len - 1) as u128;
        let expected_weighted = sum_weights.saturating_mul(self.target_interval_secs as u128);
        let avg_d = sum_difficulties / k;
        let rem_d = sum_difficulties % k;
        let numerator = avg_d
            .saturating_mul(expected_weighted)
            .saturating_add(rem_d.saturating_mul(expected_weighted) / k);
        let denom = weighted_solvetimes.max(1);
        let raw_next = numerator / denom;
        // H-28: Clamp per-round difficulty adjustment strictly to [0.5x, 2.0x] of solved_diff!
        let step_floor = (solved_diff / 2).max(self.min_difficulty);
        let step_ceil = solved_diff.saturating_mul(2).min(self.max_difficulty);
        let next = raw_next.clamp(step_floor as u128, step_ceil as u128) as u64;
        self.current_difficulty = next.clamp(self.min_difficulty, self.max_difficulty);
        self.current_difficulty
    }

    /// Integer-only deterministic difficulty target check:
    /// interprets the leading 64 big-endian bits of `digest` and checks
    /// `top64 <= u64::MAX / difficulty.max(1)`.
    #[inline]
    pub fn meets_target(digest: &[u8; 32], difficulty: u64) -> bool {
        let d = difficulty.max(MIN_NETWORK_DIFFICULTY);
        let target = u64::MAX / d;
        let top64 = u64::from_be_bytes([
            digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
        ]);
        top64 <= target
    }

    /// Deterministic binary serialization of the LWMA-1 controller (H-21).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(48 + self.timestamps.len() * 16);
        out.extend_from_slice(b"VDIF01");
        out.extend_from_slice(&(self.window as u32).to_le_bytes());
        out.extend_from_slice(&self.target_interval_secs.to_le_bytes());
        out.extend_from_slice(&self.min_difficulty.to_le_bytes());
        out.extend_from_slice(&self.max_difficulty.to_le_bytes());
        out.extend_from_slice(&self.current_difficulty.to_le_bytes());
        let len = self.timestamps.len().min(self.difficulties.len()) as u32;
        out.extend_from_slice(&len.to_le_bytes());
        for i in 0..(len as usize) {
            out.extend_from_slice(&self.timestamps[i].to_le_bytes());
            out.extend_from_slice(&self.difficulties[i].to_le_bytes());
        }
        out
    }

    /// Deserialize a `NetworkDifficultyController` from [`Self::to_bytes`] (H-21).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, TokenomicsError> {
        if bytes.len() < 46 || &bytes[0..6] != b"VDIF01" {
            return Err(TokenomicsError::InvalidConfig("invalid difficulty controller bytes"));
        }
        let window = (u32::from_le_bytes(bytes[6..10].try_into().unwrap()) as usize).clamp(2, 1_024);
        let target = u64::from_le_bytes(bytes[10..18].try_into().unwrap()).max(1);
        let raw_min_d = u64::from_le_bytes(bytes[18..26].try_into().unwrap());
        // M-29: Reject min_difficulty > MAX_NETWORK_DIFFICULTY so clamp() can never panic!
        if raw_min_d > MAX_NETWORK_DIFFICULTY {
            return Err(TokenomicsError::InvalidConfig(
                "min_difficulty exceeds MAX_NETWORK_DIFFICULTY",
            ));
        }
        let min_d = raw_min_d.max(MIN_NETWORK_DIFFICULTY);
        let max_d = u64::from_le_bytes(bytes[26..34].try_into().unwrap())
            .clamp(min_d, MAX_NETWORK_DIFFICULTY);
        let cur_d = u64::from_le_bytes(bytes[34..42].try_into().unwrap()).clamp(min_d, max_d);
        let len = u32::from_le_bytes(bytes[42..46].try_into().unwrap()) as usize;
        if len > window + 1 || bytes.len() != 46 + len * 16 {
            return Err(TokenomicsError::InvalidConfig("invalid difficulty sample length"));
        }
        let mut timestamps = VecDeque::with_capacity(window + 1);
        let mut difficulties = VecDeque::with_capacity(window + 1);
        let mut pos = 46;
        for _ in 0..len {
            let t = u64::from_le_bytes(bytes[pos..pos + 8].try_into().unwrap());
            let d = u64::from_le_bytes(bytes[pos + 8..pos + 16].try_into().unwrap())
                .clamp(min_d, max_d);
            pos += 16;
            timestamps.push_back(t);
            difficulties.push_back(d);
        }
        let ctrl = Self {
            window,
            target_interval_secs: target,
            min_difficulty: min_d,
            max_difficulty: max_d,
            current_difficulty: cur_d,
            timestamps,
            difficulties,
        };
        // M-16: Reject malformed serialized timestamp windows where last_ts + 6*T < MTP.
        if let Some(&last_ts) = ctrl.timestamps.back() {
            let max_dt = ctrl.target_interval_secs.saturating_mul(6).max(1);
            if last_ts.saturating_add(max_dt) < ctrl.median_time_past() {
                return Err(TokenomicsError::InvalidConfig(
                    "deserialized difficulty timestamps violate MTP monotonicity bound",
                ));
            }
        }
        Ok(ctrl)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_smooth_continuous_decay_tail_emission_and_net_deflation() {
        assert_eq!(MAX_SUPPLY, 2_100_000_000_000_000);
        assert_eq!(TAIL_EMISSION_FLOOR, 50_000_000);
        assert_eq!(smooth_epoch_reward(0), INITIAL_EPOCH_REWARD);
        assert_eq!(epoch_reward(0), 50 * VERN_PER_VRNM);

        // Smooth monotonic decay across epochs with ZERO 50% cliff drops!
        let mut prev = smooth_epoch_reward(0);
        for ep in 1..=2_000u64 {
            let cur = smooth_epoch_reward(ep);
            assert!(cur <= prev, "decay must be monotonically non-increasing at ep {ep}");
            let drop = prev - cur;
            // Per-epoch drop must be tiny (< 0.1% of prev, never a 50% cliff!).
            assert!(
                drop * 1_000 < prev,
                "cliff drop detected at epoch {ep}: prev={prev}, cur={cur}"
            );
            prev = cur;
        }

        // Permanent convergence to TAIL_EMISSION_FLOOR (0.5 VRNM) forever (including u64::MAX).
        assert_eq!(smooth_epoch_reward(SMOOTH_TAIL_REACHED_EPOCH), TAIL_EMISSION_FLOOR);
        assert_eq!(smooth_epoch_reward(10 * EPOCHS_PER_HALVING), TAIL_EMISSION_FLOOR);
        assert_eq!(smooth_epoch_reward(u64::MAX), TAIL_EMISSION_FLOOR);

        // Prove net deflation when 20% fee burn exceeds 0.5 VRNM tail emission!
        let mut engine = TokenomicsEngine::with_defaults();
        engine.mint_genesis_supply(100_000 * VERN_PER_VRNM).unwrap();
        engine.register_validator(1, DEFAULT_REQUIRED_BOND).unwrap();
        engine.current_epoch = SMOOTH_TAIL_REACHED_EPOCH;
        let circ_before = engine.circulating_supply();

        // 1,500 Shielded txs -> 1,500 * 50,000 vern burned = 75,000,000 vern (0.75 VRNM burned > 0.5 VRNM tail!).
        for _ in 0..1_500 {
            engine.collect_fee(FeeLane::Shielded).unwrap();
        }
        engine
            .record_contribution(
                1,
                EpochContribution {
                    pad_pages_supplied: 10,
                    beaver_triples_contributed: 20,
                    blocks_finalized: 5,
                    pss_refreshes_completed: 1,
                },
            )
            .unwrap();
        let settlement = engine.settle_epoch();
        assert_eq!(settlement.subsidy_minted, TAIL_EMISSION_FLOOR);
        assert_eq!(settlement.fees_burned_in_epoch, 75_000_000);
        assert!(
            engine.circulating_supply() < circ_before,
            "net supply must deflate when 20% fee burn ({}) exceeds 0.5 VRNM tail ({})",
            settlement.fees_burned_in_epoch,
            settlement.subsidy_minted
        );
        assert_eq!(
            circ_before - engine.circulating_supply(),
            75_000_000 - TAIL_EMISSION_FLOOR
        );
        engine.check_invariants().unwrap();
    }

    #[test]
    fn test_supply_cap_genesis_and_perpetual_tail_conservation() {
        let mut engine = TokenomicsEngine::with_defaults();
        // Genesis mint is still bounded by MAX_SUPPLY.
        assert_eq!(
            engine.mint_genesis_supply(MAX_SUPPLY + 1),
            Err(TokenomicsError::SupplyCapExceeded)
        );
        let near_cap = MAX_SUPPLY - DEFAULT_REQUIRED_BOND - (10 * VERN_PER_VRNM);
        engine.mint_genesis_supply(near_cap).unwrap();
        engine.register_genesis_validator(1).unwrap();

        engine
            .record_contribution(
                1,
                EpochContribution {
                    pad_pages_supplied: 10,
                    beaver_triples_contributed: 20,
                    blocks_finalized: 5,
                    pss_refreshes_completed: 1,
                },
            )
            .unwrap();

        // HIGH-04: Epoch 0 has only 10 VRNM headroom below MAX_SUPPLY, so settle_epoch MUST clamp
        // subsidy_minted to 10 VRNM (never exceeding max_cumulative_supply_at_epoch(0) == MAX_SUPPLY!).
        let settlement = engine.settle_epoch();
        assert_eq!(settlement.subsidy_minted, 10 * VERN_PER_VRNM);
        assert_eq!(engine.total_minted(), MAX_SUPPLY);
        engine.check_invariants().unwrap();
        // Genesis minting after epoch 0 MUST be rejected (HIGH-04)!
        assert_eq!(
            engine.mint_genesis_supply(1),
            Err(TokenomicsError::SupplyCapExceeded)
        );
        // PoP mining payout exceeding max_cumulative_supply_at_epoch MUST be rejected (HIGH-04)!
        assert_eq!(
            engine.mint_pop_mining_payout(1),
            Err(TokenomicsError::SupplyCapExceeded)
        );

        // Advance to tail era: perpetual 0.5 VRNM tail emission continues cleanly.
        engine.current_epoch = SMOOTH_TAIL_REACHED_EPOCH;
        engine
            .record_contribution(
                1,
                EpochContribution {
                    pad_pages_supplied: 10,
                    beaver_triples_contributed: 20,
                    blocks_finalized: 5,
                    pss_refreshes_completed: 1,
                },
            )
            .unwrap();
        let next = engine.settle_epoch();
        assert_eq!(next.subsidy_minted, TAIL_EMISSION_FLOOR);
        engine.check_invariants().unwrap();
    }

    #[test]
    fn test_express_and_shielded_fee_80_20_burn_accounting() {
        let mut engine = TokenomicsEngine::with_defaults();
        let initial_liquid = 100 * VERN_PER_VRNM;
        engine.mint_genesis_supply(initial_liquid).unwrap();

        // Express lane fee (256B OTP frame, 10_000 vern -> 8_000 reward, 2_000 burned).
        let exp = engine.collect_fee(FeeLane::Express).unwrap();
        assert_eq!(exp.otp_frame_bytes, EXPRESS_FRAME_BYTES);
        assert_eq!(exp.beaver_triples_used, 0);
        assert_eq!(exp.mpc_buckets_used, 0);
        assert_eq!(exp.total_fee, DEFAULT_EXPRESS_FEE);
        assert_eq!(exp.validator_reward_share, 8_000);
        assert_eq!(exp.burn_share, 2_000);

        // Shielded lane fee (4096B frame + Beaver triples + MPC bucket, 250_000 vern -> 200_000 reward, 50_000 burned).
        let sh = engine.collect_fee(FeeLane::Shielded).unwrap();
        assert_eq!(sh.otp_frame_bytes, SHIELDED_FRAME_BYTES);
        assert_eq!(sh.beaver_triples_used, SHIELDED_BEAVER_TRIPLES);
        assert_eq!(sh.mpc_buckets_used, 1);
        assert_eq!(sh.total_fee, DEFAULT_SHIELDED_FEE);
        assert_eq!(sh.validator_reward_share, 200_000);
        assert_eq!(sh.burn_share, 50_000);

        assert_eq!(engine.express_tx_count(), 1);
        assert_eq!(engine.shielded_tx_count(), 1);
        assert_eq!(engine.total_fees_collected(), 260_000);
        assert_eq!(engine.total_fees_rewarded(), 208_000);
        assert_eq!(engine.total_fees_burned(), 52_000);
        assert_eq!(engine.pending_fee_rewards(), 208_000);
        assert_eq!(engine.total_burned(), 52_000);
        assert_eq!(engine.circulating_supply(), initial_liquid - 52_000);
        engine.check_invariants().unwrap();
    }

    #[test]
    fn test_pop_epoch_distribution_skips_offline_and_slashed_rewards_honest_equally() {
        let mut engine = TokenomicsEngine::with_defaults();
        engine.mint_genesis_supply(10 * VERN_PER_VRNM).unwrap();

        // Register 4 flat-bonded validators (equal 1 seat = 1 vote).
        for id in 1..=4 {
            engine.register_genesis_validator(id).unwrap();
            assert_eq!(engine.vault(id).unwrap().voting_power(), 1);
        }
        assert_eq!(engine.total_voting_power(), 4);

        // Collect 10 Express + 4 Shielded fees.
        for _ in 0..10 {
            engine.collect_fee(FeeLane::Express).unwrap();
        }
        for _ in 0..4 {
            engine.collect_fee(FeeLane::Shielded).unwrap();
        }
        let expected_fee_rewards = 10 * 8_000 + 4 * 200_000;
        assert_eq!(engine.pending_fee_rewards(), expected_fee_rewards);

        // Equal honest contributions from validators 1, 2, 3, and 4.
        let honest_contrib = EpochContribution {
            pad_pages_supplied: 100,
            beaver_triples_contributed: 200,
            blocks_finalized: 10,
            pss_refreshes_completed: 2,
        };
        for id in 1..=4 {
            engine.record_contribution(id, honest_contrib).unwrap();
        }

        // Validator 3 goes offline before settlement.
        engine.set_validator_offline(3).unwrap();
        assert_eq!(engine.vault(3).unwrap().voting_power(), 0);

        // Validator 4 commits InconsistentMpcShare -> 50% slash + forfeited epoch rewards.
        let slash = engine
            .slash_validator(4, SlashingOffense::InconsistentMpcShare)
            .unwrap();
        assert_eq!(slash.slashed_amount, DEFAULT_REQUIRED_BOND / 2);
        assert!(slash.epoch_rewards_forfeited);
        assert_eq!(engine.vault(4).unwrap().voting_power(), 0);

        // Settle epoch 0: ONLY honest active validators 1 and 2 should be paid, and equally!
        let settlement = engine.settle_epoch();
        assert_eq!(settlement.epoch, 0);
        assert_eq!(settlement.payouts.len(), 2);
        assert_eq!(settlement.payouts[0].validator_id, 1);
        assert_eq!(settlement.payouts[1].validator_id, 2);
        assert_eq!(
            settlement.payouts[0].total_reward,
            settlement.payouts[1].total_reward
        );

        let expected_pool = INITIAL_EPOCH_REWARD + expected_fee_rewards;
        assert_eq!(
            settlement.total_distributed + settlement.dust_rolled_over,
            expected_pool
        );
        assert_eq!(engine.vault(3).unwrap().reward_balance, 0);
        assert_eq!(engine.vault(4).unwrap().reward_balance, 0);
        assert_eq!(
            engine.vault(1).unwrap().reward_balance,
            settlement.payouts[0].total_reward
        );
        engine.check_invariants().unwrap();
    }

    #[test]
    fn test_anti_plutocracy_flat_bond_and_entropy_cap() {
        let mut engine = TokenomicsEngine::with_defaults();
        engine.mint_genesis_supply(100_000 * VERN_PER_VRNM).unwrap();

        // Attempt to post 2x bond for plutocratic weight must be rejected.
        let err = engine
            .register_validator(1, DEFAULT_REQUIRED_BOND * 2)
            .unwrap_err();
        assert_eq!(
            err,
            TokenomicsError::InvalidBondAmount {
                expected: DEFAULT_REQUIRED_BOND,
                provided: DEFAULT_REQUIRED_BOND * 2,
            }
        );

        // Register two valid equal-bond validators.
        engine.register_validator(1, DEFAULT_REQUIRED_BOND).unwrap();
        engine.register_validator(2, DEFAULT_REQUIRED_BOND).unwrap();

        // Validator 1 supplies moderate entropy; validator 2 tries to flood 1,000,000 pages
        // to monopolize rewards, but is capped by `max_entropy_score_cap`.
        engine
            .record_contribution(
                1,
                EpochContribution {
                    pad_pages_supplied: 500, // score = 500*2 = 1000 (hits cap)
                    beaver_triples_contributed: 0,
                    blocks_finalized: 5,
                    pss_refreshes_completed: 1,
                },
            )
            .unwrap();
        engine
            .record_contribution(
                2,
                EpochContribution {
                    pad_pages_supplied: 1_000_000, // capped at 1000
                    beaver_triples_contributed: 1_000_000,
                    blocks_finalized: 5,
                    pss_refreshes_completed: 1,
                },
            )
            .unwrap();

        let settlement = engine.settle_epoch();
        assert_eq!(settlement.payouts.len(), 2);
        assert_eq!(
            settlement.payouts[0].total_reward,
            settlement.payouts[1].total_reward,
            "entropy cap prevents datacenter monopolization"
        );
        engine.check_invariants().unwrap();
    }

    #[test]
    fn test_slashing_offenses_burn_bond_and_eject_equivocators() {
        let mut engine = TokenomicsEngine::with_defaults();
        engine.mint_genesis_supply(50_000 * VERN_PER_VRNM).unwrap();
        engine.register_validator(1, DEFAULT_REQUIRED_BOND).unwrap();
        engine.register_validator(2, DEFAULT_REQUIRED_BOND).unwrap();
        engine.register_validator(3, DEFAULT_REQUIRED_BOND).unwrap();

        let supply_before = engine.circulating_supply();

        // 1. ExtendedDowntime -> 10% bond burned, Offline, can top up & reactivate.
        let r1 = engine
            .slash_validator(1, SlashingOffense::ExtendedDowntime)
            .unwrap();
        assert_eq!(r1.slashed_amount, DEFAULT_REQUIRED_BOND / 10);
        assert_eq!(r1.remaining_bond, DEFAULT_REQUIRED_BOND * 9 / 10);
        assert_eq!(r1.new_status, ValidatorStatus::Offline);
        assert_eq!(engine.vault(1).unwrap().voting_power(), 0);

        engine
            .top_up_bond_and_reactivate(1, DEFAULT_REQUIRED_BOND / 10)
            .unwrap();
        assert_eq!(engine.vault(1).unwrap().status, ValidatorStatus::Active);
        assert_eq!(engine.vault(1).unwrap().bond, DEFAULT_REQUIRED_BOND);
        assert_eq!(engine.vault(1).unwrap().voting_power(), 1);

        // 2. InconsistentMpcShare -> 50% bond burned, Jailed.
        let r2 = engine
            .slash_validator(2, SlashingOffense::InconsistentMpcShare)
            .unwrap();
        assert_eq!(r2.slashed_amount, DEFAULT_REQUIRED_BOND / 2);
        assert_eq!(r2.remaining_bond, DEFAULT_REQUIRED_BOND / 2);
        assert_eq!(r2.new_status, ValidatorStatus::Jailed);

        // 3. Equivocation -> 100% bond burned, permanently Ejected.
        let r3 = engine
            .slash_validator(3, SlashingOffense::Equivocation)
            .unwrap();
        assert_eq!(r3.slashed_amount, DEFAULT_REQUIRED_BOND);
        assert_eq!(r3.remaining_bond, 0);
        assert_eq!(r3.new_status, ValidatorStatus::Ejected);
        assert_eq!(engine.vault(3).unwrap().voting_power(), 0);

        // Ejected validator cannot top up or reactivate.
        assert_eq!(
            engine.top_up_bond_and_reactivate(3, DEFAULT_REQUIRED_BOND),
            Err(TokenomicsError::ValidatorEjected(3))
        );

        let total_burned_expected =
            (DEFAULT_REQUIRED_BOND / 10) + (DEFAULT_REQUIRED_BOND / 2) + DEFAULT_REQUIRED_BOND;
        assert_eq!(engine.total_slashed_burned(), total_burned_expected);
        assert_eq!(engine.total_burned(), total_burned_expected);
        assert_eq!(
            engine.circulating_supply(),
            supply_before - total_burned_expected
        );
        engine.check_invariants().unwrap();
    }

    #[test]
    fn test_it_mac_audit_tags_over_mersenne_field() {
        let mut engine = TokenomicsEngine::with_defaults();
        engine.register_genesis_validator(1).unwrap();
        engine
            .record_contribution(
                1,
                EpochContribution {
                    pad_pages_supplied: 50,
                    beaver_triples_contributed: 100,
                    blocks_finalized: 4,
                    pss_refreshes_completed: 1,
                },
            )
            .unwrap();

        let settlement = engine.settle_epoch();
        let key = OneTimeAuditKey::generate();
        let vkey_ok = key.duplicate_for_verifier();
        let vkey_burned = key.duplicate_for_verifier();
        let vkey_minted = key.duplicate_for_verifier();
        let vkey_payout = key.duplicate_for_verifier();
        let tag = key.tag_settlement(&settlement);
        assert!(vkey_ok.verify_settlement(&settlement, &tag));

        // Tampering with total_burned invalidates the Carter-Wegman MAC.
        let mut bad_burned = settlement.clone();
        bad_burned.total_burned += 1;
        assert!(!vkey_burned.verify_settlement(&bad_burned, &tag));

        // Tampering with total_minted invalidates the Carter-Wegman MAC.
        let mut bad_minted = settlement.clone();
        bad_minted.total_minted += 1;
        assert!(!vkey_minted.verify_settlement(&bad_minted, &tag));

        // Tampering with any payout entry invalidates the Carter-Wegman MAC.
        let mut bad_payout = settlement.clone();
        bad_payout.payouts[0].total_reward += 1;
        assert!(!vkey_payout.verify_settlement(&bad_payout, &tag));

        // Slashing receipt IT-MAC verification (including epoch_rewards_forfeited).
        let receipt = engine
            .slash_validator(1, SlashingOffense::ExtendedDowntime)
            .unwrap();
        let key2 = OneTimeAuditKey::generate();
        let vkey2_ok = key2.duplicate_for_verifier();
        let vkey2_forfeit = key2.duplicate_for_verifier();
        let slash_tag = key2.tag_slashing(&receipt);
        assert!(vkey2_ok.verify_slashing(&receipt, &slash_tag));

        let mut bad_receipt = receipt.clone();
        bad_receipt.epoch_rewards_forfeited = false;
        assert!(!vkey2_forfeit.verify_slashing(&bad_receipt, &slash_tag));
    }

    #[test]
    fn test_adversarial_tokenomics_extreme_epochs_and_fuzz_invariants() {
        // 1. Defensive clamping on unvalidated FeeSchedule (no underflow panic).
        let extreme_sched = FeeSchedule {
            express_fee: 10_000,
            shielded_fee: 250_000,
            burn_bps: u16::MAX,
            shielded_beaver_triples: 16,
        };
        let bd = extreme_sched.breakdown(FeeLane::Express);
        assert_eq!(bd.burn_share + bd.validator_reward_share, bd.total_fee);
        assert_eq!(bd.burn_share, bd.total_fee);

        // 2. Deterministic adversarial fuzz over epochs 0..1000 + extreme boundary epochs.
        let mut rng_state: u64 = 0x5652_4E4D_70C0_2026;
        let mut next_u64 = || -> u64 {
            let mut x = rng_state;
            x ^= x >> 12;
            x ^= x << 25;
            x ^= x >> 27;
            rng_state = x;
            x.wrapping_mul(0x2545_F491_4F6C_DD1D)
        };

        let mut engine = TokenomicsEngine::with_defaults();
        engine.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        for id in 1..=7u64 {
            engine.register_validator(id, DEFAULT_REQUIRED_BOND).unwrap();
        }
        engine.check_invariants().unwrap();

        // Fuzz epochs 0..1000 with random fees, contributions, slashing, top-ups, and withdrawals.
        for _ in 0..1_000u64 {
            // Collect 0..5 random Express & Shielded fees.
            let num_fees = next_u64() % 6;
            for _ in 0..num_fees {
                let lane = if next_u64() % 2 == 0 {
                    FeeLane::Express
                } else {
                    FeeLane::Shielded
                };
                let _ = engine.collect_fee(lane);
                engine.check_invariants().unwrap();
            }

            // Record random contributions across validators 1..=7.
            for id in 1..=7u64 {
                if next_u64() % 4 != 0 {
                    engine
                        .record_contribution(
                            id,
                            EpochContribution {
                                pad_pages_supplied: next_u64() % 2_000,
                                beaver_triples_contributed: next_u64() % 2_000,
                                blocks_finalized: (next_u64() % 3),
                                pss_refreshes_completed: (next_u64() % 2),
                            },
                        )
                        .unwrap();
                }
            }

            // Occasionally slash, reactivate, or test double-withdrawal.
            let event = next_u64() % 12;
            let vid = (next_u64() % 7) + 1;
            if event == 0 {
                let offense = match next_u64() % 2 {
                    0 => SlashingOffense::ExtendedDowntime,
                    _ => SlashingOffense::InconsistentMpcShare,
                };
                let _ = engine.slash_validator(vid, offense);
            } else if event == 1 {
                if let Some(v) = engine.vault(vid)
                    && v.status != ValidatorStatus::Ejected
                {
                    let needed = v.required_bond.saturating_sub(v.bond);
                    let _ = engine.top_up_bond_and_reactivate(vid, needed);
                }
            } else if event == 2 {
                let withdrawn = engine.withdraw_validator_rewards(vid).unwrap();
                // Immediate second withdrawal must yield 0 (no double-payout!).
                let second = engine.withdraw_validator_rewards(vid).unwrap();
                assert_eq!(second, 0, "double withdrawal must never pay out twice");
                let _ = withdrawn;
            }

            let settlement = engine.settle_epoch();
            assert!(settlement.subsidy_minted <= smooth_epoch_reward(settlement.epoch));
            engine.check_invariants().unwrap();
        }

        // 3. Test extreme epoch numbers: transition boundaries, tail era, u64::MAX / 2, and u64::MAX!
        let extreme_epochs = [
            SMOOTH_TAIL_REACHED_EPOCH - 1,
            SMOOTH_TAIL_REACHED_EPOCH,
            EPOCHS_PER_HALVING,
            33 * EPOCHS_PER_HALVING,
            100 * EPOCHS_PER_HALVING,
            u64::MAX / 2,
            u64::MAX - 2,
            u64::MAX - 1,
            u64::MAX,
        ];
        for &ep in &extreme_epochs {
            engine.current_epoch = ep;
            for id in 1..=7u64 {
                let _ = engine.record_contribution(
                    id,
                    EpochContribution {
                        pad_pages_supplied: 100,
                        beaver_triples_contributed: 100,
                        blocks_finalized: 5,
                        pss_refreshes_completed: 1,
                    },
                );
            }
            let _ = engine.collect_fee(FeeLane::Shielded);
            let s = engine.settle_epoch();
            if ep >= SMOOTH_TAIL_REACHED_EPOCH {
                assert_eq!(
                    s.subsidy_minted, TAIL_EMISSION_FLOOR,
                    "tail-era epoch {ep} must mint exact TAIL_EMISSION_FLOOR"
                );
            }
            engine.check_invariants().unwrap();
        }
        // Repeated settle_epoch at u64::MAX must never panic or overflow!
        assert_eq!(engine.current_epoch(), u64::MAX);
        let s_max = engine.settle_epoch();
        assert_eq!(s_max.subsidy_minted, 0);
        assert_eq!(engine.current_epoch(), u64::MAX);
        engine.check_invariants().unwrap();

        // 4. Slash & permanently eject ALL validators -> zero active validators edge case!
        for id in 1..=7u64 {
            let receipt = engine
                .slash_validator(id, SlashingOffense::Equivocation)
                .unwrap();
            assert_eq!(receipt.remaining_bond, 0);
            assert_eq!(receipt.new_status, ValidatorStatus::Ejected);
            // M-12: Ejected validator cannot withdraw confiscated rewards!
            assert_eq!(
                engine.withdraw_validator_rewards(id),
                Err(TokenomicsError::ValidatorEjected(id))
            );
            // Re-slashing an already-ejected validator must fail cleanly with AlreadyEjected.
            assert_eq!(
                engine.slash_validator(id, SlashingOffense::Equivocation),
                Err(TokenomicsError::AlreadyEjected(id))
            );
            engine.check_invariants().unwrap();
        }
        assert_eq!(engine.total_voting_power(), 0);
        assert_eq!(engine.total_bonded(), 0);

        // Settle with zero active validators (reset epoch to 0 to prove subsidy is NOT minted when 0 eligible).
        engine.current_epoch = 0;
        let _ = engine.collect_fee(FeeLane::Express);
        let pending_before = engine.pending_fee_rewards();
        let zero_val_settlement = engine.settle_epoch();
        assert_eq!(zero_val_settlement.subsidy_minted, 0);
        assert_eq!(zero_val_settlement.total_distributed, 0);
        assert!(zero_val_settlement.payouts.is_empty());
        assert_eq!(engine.pending_fee_rewards(), pending_before);
        engine.check_invariants().unwrap();
    }

    #[test]
    fn test_v4_shard_dynamic_fee_market_1_vern_floor_isolation_spam_ramp_and_conservation() {
        let mut mkt = ShardDynamicFeeMarket::new();
        assert_eq!(mkt.quote_fee(0, FeeLane::Express), 1);
        assert_eq!(mkt.quote_fee(0, FeeLane::Shielded), 25);
        assert_eq!(mkt.quote_fee(7, FeeLane::Express), 1);

        // Sustained spam (> 85% utilization) on Shard 7 exponentially ramps ONLY Shard 7!
        for _ in 0..8 {
            mkt.update_shard_utilization(7, 9_500);
        }
        assert!(mkt.quote_fee(7, FeeLane::Express) >= 65_536);
        assert_eq!(
            mkt.quote_fee(0, FeeLane::Express),
            1,
            "Healthy Shard 0 must remain strictly at 1 vern while Shard 7 is spammed!"
        );
        assert_eq!(mkt.quote_fee(0, FeeLane::Shielded), 25);

        // Verify exact 20% burn / 80% validator reward conservation & zero overflow at ceiling.
        for _ in 0..20 {
            mkt.update_shard_utilization(7, 10_000);
        }
        assert_eq!(mkt.shard_state(7).multiplier, SHARD_MAX_FEE_MULTIPLIER);
        let rcpt = mkt.collect_shard_fee(7, FeeLane::Express);
        assert_eq!(rcpt.total_fee_vern, SHARD_MAX_FEE_MULTIPLIER);
        assert_eq!(rcpt.burned_vern, SHARD_MAX_FEE_MULTIPLIER / 5); // exact 20%
        assert_eq!(rcpt.validator_reward_vern, (SHARD_MAX_FEE_MULTIPLIER * 4) / 5); // exact 80%
        assert_eq!(rcpt.burned_vern + rcpt.validator_reward_vern, rcpt.total_fee_vern);

        // When spam stops on Shard 7 (<= 50% utilization), fee smoothly relaxes back to 1 vern!
        for _ in 0..30 {
            mkt.update_shard_utilization(7, 2_000);
        }
        assert_eq!(mkt.quote_fee(7, FeeLane::Express), 1);
        assert_eq!(mkt.quote_fee(7, FeeLane::Shielded), 25);

        // M-12: Even at the 1-vern floor, 5 Express txs burn exactly 1 vern (exact 20% long-run burn!).
        let mut floor_burned = 0u64;
        for _ in 0..5 {
            let r = mkt.collect_shard_fee(0, FeeLane::Express);
            assert_eq!(r.burned_vern + r.validator_reward_vern, r.total_fee_vern);
            floor_burned += r.burned_vern;
        }
        assert_eq!(floor_burned, 1, "5x 1-vern txs at 20% burn must burn 1 vern");
    }

    #[test]
    fn test_lwma1_network_difficulty_controller_ramps_and_clamps_timewarp() {
        let mut ctrl = NetworkDifficultyController::new(10, 10, 16);
        assert_eq!(ctrl.current_difficulty(), 16);

        // 1. Fast submissions (1s intervals vs 10s target) MUST ramp difficulty UP!
        let mut ts = 1_700_000_000u64;
        ctrl.record_solve(ts);
        for _ in 0..10 {
            ts += 1;
            ctrl.record_solve(ts);
        }
        let fast_diff = ctrl.current_difficulty();
        assert!(
            fast_diff > 100,
            "fast 1s submissions must ramp difficulty sharply UP, got {fast_diff}"
        );

        // 2. Slow submissions (50s intervals vs 10s target) MUST ramp difficulty DOWN!
        for _ in 0..15 {
            ts += 50;
            ctrl.record_solve(ts);
        }
        let slow_diff = ctrl.current_difficulty();
        assert!(
            slow_diff < fast_diff,
            "slow 50s submissions must ramp difficulty DOWN: {slow_diff} vs {fast_diff}"
        );

        // 3. Negative (backward) and extreme (+100 years) timestamp warps are clamped safely!
        let before_warp = ctrl.current_difficulty();
        let after_backwards = ctrl.record_solve(ts.saturating_sub(999_999));
        assert!(after_backwards >= MIN_NETWORK_DIFFICULTY);
        let after_future = ctrl.record_solve(ts.saturating_add(3_000_000_000));
        assert!(after_future >= MIN_NETWORK_DIFFICULTY);
        assert!(after_future <= before_warp.saturating_mul(10).max(100));

        // 4. meets_target checks leading 64-bit work bound accurately!
        let zero_digest = [0u8; 32];
        let max_digest = [0xFFu8; 32];
        assert!(NetworkDifficultyController::meets_target(&zero_digest, 1_000_000));
        assert!(NetworkDifficultyController::meets_target(&max_digest, 1));
        assert!(!NetworkDifficultyController::meets_target(&max_digest, 2));
        assert!(!NetworkDifficultyController::meets_target(&max_digest, 16));
    }

    #[test]
    fn test_h18_lwma1_timestamp_oscillation_cannot_collapse_difficulty() {
        let mut ctrl = NetworkDifficultyController::new(20, 10, 1_000);
        let base = 1_700_000_000u64;
        ctrl.record_solve(base);
        // Classic LWMA-1 oscillation attack: [T, T+60, T+1, T+61, T+2, T+62, ...]
        // Without a monotonic max_seen_timestamp baseline, difficulty collapses to 1.
        for k in 0..40u64 {
            let ts = if k % 2 == 0 { base + 60 + (k / 2) } else { base + 1 + (k / 2) };
            ctrl.record_solve(ts);
        }
        assert!(
            ctrl.current_difficulty() >= 1_000,
            "H-18: oscillating timestamps must NOT collapse difficulty (got {})",
            ctrl.current_difficulty()
        );
        // Serialization roundtrip check
        let encoded = ctrl.to_bytes();
        let decoded = NetworkDifficultyController::from_bytes(&encoded).unwrap();
        assert_eq!(ctrl, decoded);
    }

    #[test]
    fn test_m23_and_h23_epoch_mint_cap_probation_and_roundtrip() {
        let mut engine = TokenomicsEngine::with_defaults();
        engine.mint_genesis_supply(50_000 * VERN_PER_VRNM).unwrap();

        // H-23: Probation validator has 0 voting power and earns 0 epoch rewards.
        engine.register_validator(1, DEFAULT_REQUIRED_BOND).unwrap();
        engine.register_validator_probation(2, DEFAULT_REQUIRED_BOND).unwrap();
        assert_eq!(engine.vault(2).unwrap().status, ValidatorStatus::Probation);
        assert_eq!(engine.vault(2).unwrap().voting_power(), 0);
        assert_eq!(engine.total_voting_power(), 1);

        // M-23: Cumulative mint_pop_mining_payout in an epoch cannot exceed smooth_epoch_reward(0).
        let cap = smooth_epoch_reward(0);
        engine.mint_pop_mining_payout(cap / 2).unwrap();
        assert!(engine.mint_pop_mining_payout(cap / 2 + 1).is_err());
        engine.mint_pop_mining_payout(cap - cap / 2).unwrap();
        assert!(engine.mint_pop_mining_payout(1).is_err());

        // settle_epoch must NOT mint additional subsidy once epoch budget is already spent.
        engine
            .record_contribution(
                1,
                EpochContribution {
                    pad_pages_supplied: 10,
                    beaver_triples_contributed: 10,
                    blocks_finalized: 5,
                    pss_refreshes_completed: 2,
                },
            )
            .unwrap();
        engine
            .record_contribution(
                2,
                EpochContribution {
                    pad_pages_supplied: 10,
                    beaver_triples_contributed: 10,
                    blocks_finalized: 5,
                    pss_refreshes_completed: 2,
                },
            )
            .unwrap();
        let settlement = engine.settle_epoch();
        assert_eq!(settlement.subsidy_minted, 0);
        assert_eq!(settlement.payouts.len(), 1);
        assert_eq!(settlement.payouts[0].validator_id, 1);

        // Promote validator 2 and verify serialization roundtrip.
        engine.promote_validator_from_probation(2).unwrap();
        assert_eq!(engine.total_voting_power(), 2);
        let bytes = engine.to_bytes();
        let restored = TokenomicsEngine::from_bytes(&bytes).unwrap();
        assert_eq!(restored.current_epoch(), engine.current_epoch());
        assert_eq!(restored.total_voting_power(), 2);
        assert_eq!(restored.total_minted(), engine.total_minted());
        restored.check_invariants().unwrap();
    }

    #[test]
    fn test_h30_probation_and_unbonding_lockup_bypass_blocked() {
        let mut engine = TokenomicsEngine::with_defaults();
        engine.mint_genesis_supply(100_000 * VERN_PER_VRNM).unwrap();
        engine.register_validator(1, DEFAULT_REQUIRED_BOND).unwrap();
        engine.register_validator_probation(2, DEFAULT_REQUIRED_BOND).unwrap();

        // H-30: Probation validator MUST NOT jump to Active via top_up_bond_and_reactivate(2, 0).
        assert!(engine.top_up_bond_and_reactivate(2, 0).is_err());
        assert_eq!(engine.vault(2).unwrap().status, ValidatorStatus::Probation);
        assert_eq!(engine.vault(2).unwrap().voting_power(), 0);

        // H-30: initiate_unbonding must reject unlock_epoch <= current_epoch (0).
        assert!(engine.initiate_unbonding(1, 0).is_err());
        engine.initiate_unbonding(1, 3).unwrap();
        // Cannot overwrite/shorten active unbonding lockup window.
        assert!(engine.initiate_unbonding(1, 1).is_err());
        // Cannot cancel lockup via top_up_bond_and_reactivate.
        assert!(engine.top_up_bond_and_reactivate(1, 0).is_err());
        // Cannot finalize early by spoofing caller current_epoch >= unlock_epoch while engine epoch < 3!
        assert!(engine.finalize_unbonding(1, 999).is_err());

        // Advance authoritative engine epochs to 3 -> finalization now succeeds!
        for _ in 0..3 {
            let _ = engine.settle_epoch();
        }
        assert_eq!(engine.current_epoch(), 3);
        let released = engine.finalize_unbonding(1, 3).unwrap();
        assert_eq!(released, DEFAULT_REQUIRED_BOND);
    }

    #[test]
    fn test_m16_clamp_panic_guard_and_from_bytes_vault_invariants() {
        // 1. Out-of-order timestamps where mtp > last_ts + max_dt must not panic in record_solve
        //    and must be rejected by from_bytes.
        let mut bad_dif = NetworkDifficultyController::new(10, 10, 4);
        bad_dif.timestamps.push_back(10_000);
        bad_dif.difficulties.push_back(4);
        bad_dif.timestamps.push_back(10_010);
        bad_dif.difficulties.push_back(4);
        bad_dif.timestamps.push_back(100);
        bad_dif.difficulties.push_back(4);
        let raw_bad_dif = bad_dif.to_bytes();
        assert!(NetworkDifficultyController::from_bytes(&raw_bad_dif).is_err());
        // Even if constructed directly in memory, record_solve must not panic!
        let _ = bad_dif.record_solve(500);

        // 2. TokenomicsEngine::from_bytes must reject Active vault with bond == 0 / required_bond == 0
        //    and Ejected vault with non-zero bond.
        let mut engine = TokenomicsEngine::with_defaults();
        engine.mint_genesis_supply(50_000 * VERN_PER_VRNM).unwrap();
        engine.register_validator(1, DEFAULT_REQUIRED_BOND).unwrap();
        // Manually corrupt vault 1 to Active with 0 bond & 0 required_bond.
        let mut tampered = engine.clone();
        tampered.total_bonded = 0;
        tampered.liquid_supply += DEFAULT_REQUIRED_BOND;
        {
            let v = tampered.vaults.get_mut(&1).unwrap();
            v.bond = 0;
            v.required_bond = 0;
            v.status = ValidatorStatus::Active;
        }
        let raw_zero_active = tampered.to_bytes();
        assert!(TokenomicsEngine::from_bytes(&raw_zero_active).is_err());

        let mut tampered_ejected = engine.clone();
        {
            let v = tampered_ejected.vaults.get_mut(&1).unwrap();
            v.status = ValidatorStatus::Ejected;
            // bond is still DEFAULT_REQUIRED_BOND != 0
        }
        let raw_nonzero_ejected = tampered_ejected.to_bytes();
        assert!(TokenomicsEngine::from_bytes(&raw_nonzero_ejected).is_err());
    }

    #[test]
    fn test_h27_probation_offline_jailed_reactivation_never_skips_to_active() {
        let mut engine = TokenomicsEngine::with_defaults();
        engine.mint_genesis_supply(200_000 * VERN_PER_VRNM).unwrap();
        engine.register_validator(1, DEFAULT_REQUIRED_BOND).unwrap();
        // Register probation validators with 5-epoch probation window.
        engine
            .register_validator_probation_with_duration(2, DEFAULT_REQUIRED_BOND, 5)
            .unwrap();
        engine
            .register_validator_probation_with_duration(3, DEFAULT_REQUIRED_BOND, 5)
            .unwrap();

        // Bypass attempt 1: Probation -> set_validator_offline -> top_up_bond_and_reactivate(0).
        // MUST restore Probation (NOT Active!), keeping voting_power() == 0!
        engine.set_validator_offline(2).unwrap();
        assert_eq!(engine.vault(2).unwrap().status, ValidatorStatus::Offline);
        engine.top_up_bond_and_reactivate(2, 0).unwrap();
        assert_eq!(
            engine.vault(2).unwrap().status,
            ValidatorStatus::Probation,
            "H-27: Probation -> Offline -> reactivate MUST restore Probation, NOT Active"
        );
        assert_eq!(engine.vault(2).unwrap().voting_power(), 0);
        assert!(!engine.vault(2).unwrap().promoted_to_core);

        // Bypass attempt 2: Probation -> slash(InconsistentMpcShare -> Jailed) -> top_up_bond_and_reactivate.
        let slash_rec = engine
            .slash_validator(3, SlashingOffense::InconsistentMpcShare)
            .unwrap();
        assert_eq!(slash_rec.new_status, ValidatorStatus::Jailed);
        engine
            .top_up_bond_and_reactivate(3, slash_rec.slashed_amount)
            .unwrap();
        assert_eq!(
            engine.vault(3).unwrap().status,
            ValidatorStatus::Probation,
            "H-27: Probation -> Jailed -> top_up MUST restore Probation, NOT Active"
        );
        assert_eq!(engine.vault(3).unwrap().voting_power(), 0);

        // Premature promotion before probation_end_epoch (5) MUST be rejected!
        assert!(engine.promote_validator_from_probation(2).is_err());

        // Roundtrip persistence preserves promoted_to_core == false & probation_end_epoch == 5!
        let restored = TokenomicsEngine::from_bytes(&engine.to_bytes()).unwrap();
        assert!(!restored.vault(2).unwrap().promoted_to_core);
        assert_eq!(restored.vault(2).unwrap().probation_end_epoch, 5);
        assert_eq!(restored.vault(2).unwrap().status, ValidatorStatus::Probation);

        // Once current_epoch reaches probation_end_epoch (5), explicit promotion succeeds!
        for _ in 0..5 {
            let _ = engine.settle_epoch();
        }
        engine.promote_validator_from_probation(2).unwrap();
        assert_eq!(engine.vault(2).unwrap().status, ValidatorStatus::Active);
        assert!(engine.vault(2).unwrap().promoted_to_core);
        assert_eq!(engine.vault(2).unwrap().voting_power(), 1);
    }

    #[test]
    fn test_m28_m29_unbonding_reentry_requires_probation_and_difficulty_no_panic() {
        // M-28: Active validator unbonds -> finalize_unbonding -> top_up_bond_and_reactivate
        // MUST reset promoted_to_core = false and enter Probation (NOT jump straight to Active!).
        let mut engine = TokenomicsEngine::with_defaults();
        engine.mint_genesis_supply(200_000 * VERN_PER_VRNM).unwrap();
        engine.register_validator(1, DEFAULT_REQUIRED_BOND).unwrap();
        assert!(engine.vault(1).unwrap().promoted_to_core);
        engine.initiate_unbonding(1, 2).unwrap();
        let _ = engine.settle_epoch();
        let _ = engine.settle_epoch();
        let released = engine.finalize_unbonding(1, 2).unwrap();
        assert_eq!(released, DEFAULT_REQUIRED_BOND);
        assert!(!engine.vault(1).unwrap().promoted_to_core);
        assert!(engine.vault(1).unwrap().probation_end_epoch > 2);

        engine.top_up_bond_and_reactivate(1, DEFAULT_REQUIRED_BOND).unwrap();
        assert_eq!(
            engine.vault(1).unwrap().status,
            ValidatorStatus::Probation,
            "M-28: re-entry after finalize_unbonding MUST require Probation, never instant Active"
        );
        assert_eq!(engine.vault(1).unwrap().voting_power(), 0);

        // M-29: NetworkDifficultyController::from_bytes with min_difficulty > MAX_NETWORK_DIFFICULTY
        // MUST return Err cleanly (NEVER panic in clamp)!
        let mut ctrl = NetworkDifficultyController::default();
        let _ = ctrl.record_solve(100);
        let mut bad_bytes = ctrl.to_bytes();
        bad_bytes[18..26].copy_from_slice(&(MAX_NETWORK_DIFFICULTY + 1).to_le_bytes());
        assert!(
            NetworkDifficultyController::from_bytes(&bad_bytes).is_err(),
            "M-29: min_difficulty > MAX_NETWORK_DIFFICULTY must return Err without panicking"
        );
    }

    #[test]
    fn test_r9_m21_l10_invariants_vtok01_probation_and_reward_slashing_receipt() {
        // M-21: check_invariants() and from_bytes() MUST reject over-schedule minting,
        // over-epoch minting, and ejected vaults holding non-zero rewards!
        let mut eng = TokenomicsEngine::with_defaults();
        eng.mint_genesis_supply(200_000 * VERN_PER_VRNM).unwrap();
        eng.register_validator_probation(2, DEFAULT_REQUIRED_BOND).unwrap();
        eng.check_invariants().unwrap();

        // Tamper serialized total_minted / circulating_supply / liquid_supply past max_cumulative_supply_at_epoch(0).
        // Header layout: 6B magic + 11 config fields (72B) + current_epoch(8B) = offset 86 for total_minted.
        let mut bytes = eng.to_bytes();
        let over_cap = max_cumulative_supply_at_epoch(0) + 1;
        let cur_minted = u64::from_le_bytes(bytes[86..94].try_into().unwrap());
        let delta = over_cap - cur_minted;
        let cur_circ = u64::from_le_bytes(bytes[102..110].try_into().unwrap());
        let cur_liq = u64::from_le_bytes(bytes[110..118].try_into().unwrap());
        bytes[86..94].copy_from_slice(&over_cap.to_le_bytes());
        bytes[102..110].copy_from_slice(&(cur_circ + delta).to_le_bytes());
        bytes[110..118].copy_from_slice(&(cur_liq + delta).to_le_bytes());
        assert!(
            TokenomicsEngine::from_bytes(&bytes).is_err(),
            "M-21: from_bytes must reject total_minted > max_cumulative_supply_at_epoch"
        );

        // M-21: check_invariants rejects minted_in_current_epoch > smooth_epoch_reward(current_epoch).
        let mut eng_bad_ep = TokenomicsEngine::with_defaults();
        eng_bad_ep.mint_genesis_supply(200_000 * VERN_PER_VRNM).unwrap();
        eng_bad_ep.minted_in_current_epoch = smooth_epoch_reward(0) + 1;
        assert!(eng_bad_ep.check_invariants().is_err());

        // L-10: Slashing an active validator with accrued rewards MUST report total_burn_delta
        // (bond + confiscated_rewards) in SlashingReceipt.slashed_amount!
        let mut eng_l10 = TokenomicsEngine::with_defaults();
        eng_l10.mint_genesis_supply(200_000 * VERN_PER_VRNM).unwrap();
        eng_l10.register_genesis_validator(1).unwrap();
        eng_l10
            .record_contribution(
                1,
                EpochContribution {
                    pad_pages_supplied: 5,
                    beaver_triples_contributed: 5,
                    blocks_finalized: 2,
                    pss_refreshes_completed: 1,
                },
            )
            .unwrap();
        let settlement = eng_l10.settle_epoch();
        assert!(settlement.subsidy_minted > 0);
        let expected_reward = eng_l10.vault(1).unwrap().reward_balance;
        assert!(expected_reward > 0);
        let receipt = eng_l10
            .slash_validator(1, SlashingOffense::Equivocation)
            .unwrap();
        assert_eq!(
            receipt.slashed_amount,
            DEFAULT_REQUIRED_BOND + expected_reward,
            "L-10: SlashingReceipt.slashed_amount MUST include confiscated_rewards"
        );
        assert_eq!(eng_l10.vault(1).unwrap().reward_balance, 0);
        eng_l10.check_invariants().unwrap();
    }

    #[test]
    fn test_r11_l05_one_time_audit_key_rejects_zero_multiplier() {
        assert!(matches!(
            OneTimeAuditKey::from_elements(0, 42),
            Err(TokenomicsError::InvalidConfig(_))
        ));
        assert!(matches!(
            OneTimeAuditKey::from_elements(PRIME_P, 42),
            Err(TokenomicsError::InvalidConfig(_))
        ));
        let k1 = OneTimeAuditKey::from_elements(7, 99).expect("non-zero r must succeed");
        let k2 = k1.duplicate_for_verifier();
        let rcpt_a = SlashingReceipt {
            validator_id: 1,
            offense: SlashingOffense::Equivocation,
            epoch: 1,
            slashed_amount: 100,
            remaining_bond: 0,
            new_status: ValidatorStatus::Ejected,
            epoch_rewards_forfeited: true,
        };
        let mut rcpt_b = rcpt_a.clone();
        rcpt_b.slashed_amount = 101;
        let tag_a = k1.tag_slashing(&rcpt_a);
        assert!(k2.verify_slashing(&rcpt_a, &tag_a));
        let k3 = OneTimeAuditKey::from_elements(7, 99).unwrap();
        assert!(!k3.verify_slashing(&rcpt_b, &tag_a));
        for _ in 0..32 {
            let g = OneTimeAuditKey::generate();
            assert_ne!(g.r % PRIME_P, 0);
        }
    }

    #[test]
    fn test_r12_h06_m04_difficulty_outage_and_fee_overflow_regressions() {
        // 1. R12 H-06: Malicious initial timestamp_secs = 0 MUST be rejected by record_solve_validated!
        let mut ctrl = NetworkDifficultyController::new(20, 10, 10_000);
        let wall_now = 1_700_000_000u64;
        assert!(
            ctrl.record_solve_validated(0, wall_now).is_err(),
            "R12 H-06: initial solve timestamp 0 far behind wall_clock MUST be rejected"
        );
        assert!(
            ctrl.record_solve_validated(wall_now - MAX_FUTURE_DRIFT_SECS - 1, wall_now)
                .is_err(),
            "R12 H-06: initial solve timestamp below wall_clock - MAX_FUTURE_DRIFT_SECS MUST be rejected"
        );

        // Seed 20 steady 10s rounds at difficulty 10_000.
        let mut ts = wall_now;
        ctrl.record_solve_validated(ts, ts).unwrap();
        for _ in 0..20 {
            ts += 10;
            ctrl.record_solve_validated(ts, ts).unwrap();
        }
        let pre_outage_diff = ctrl.current_difficulty();
        assert!(pre_outage_diff >= 8_000);

        // Simulate a legitimate 1-hour (3600s) outage / Glass-Break freeze followed by 25 normal 10s rounds.
        // Without R12 H-06 fix, stored_ts clamped to last_ts + 60 created 60 rounds of catch-up debt,
        // collapsing difficulty by 2^60 down to MIN_NETWORK_DIFFICULTY = 1!
        ts += 3_600;
        ctrl.record_solve_validated(ts, ts).unwrap();
        for _ in 0..25 {
            ts += 10;
            ctrl.record_solve_validated(ts, ts).unwrap();
        }
        let post_outage_diff = ctrl.current_difficulty();
        assert!(
            post_outage_diff >= pre_outage_diff / 4,
            "R12 H-06: 1-hour outage followed by normal 10s solves MUST NOT collapse difficulty (pre={pre_outage_diff}, post={post_outage_diff})"
        );

        // 2. R12 M-04: Near-u64::MAX `total_fees_collected` MUST fail closed in `collect_fee`
        // BEFORE mutating state, preserving `check_invariants()` and `from_bytes()`!
        let mut eng = TokenomicsEngine::with_defaults();
        eng.mint_genesis_supply(50_000 * VERN_PER_VRNM).unwrap();
        eng.total_fees_burned = 1_000_000;
        eng.total_fees_rewarded = u64::MAX - 1_000_005;
        eng.total_fees_collected = u64::MAX - 5;
        eng.total_burned = 1_000_000;
        eng.circulating_supply = eng.total_minted - eng.total_burned;
        eng.liquid_supply = eng.circulating_supply;
        eng.check_invariants().unwrap();
        let before = eng.clone();
        assert!(
            matches!(
                eng.collect_fee(FeeLane::Express),
                Err(TokenomicsError::InvariantViolation(_))
            ),
            "R12 M-04: collect_fee MUST reject total_fees_collected u64 overflow cleanly"
        );
        assert_eq!(eng.total_fees_collected(), before.total_fees_collected());
        assert_eq!(eng.total_fees_burned(), before.total_fees_burned());
        assert_eq!(eng.total_fees_rewarded(), before.total_fees_rewarded());
        assert_eq!(eng.liquid_supply(), before.liquid_supply());
        eng.check_invariants().unwrap();
        let roundtrip = TokenomicsEngine::from_bytes(&eng.to_bytes())
            .expect("R12 M-04: snapshot must still deserialize cleanly after overflow guard");
        roundtrip.check_invariants().unwrap();
    }

    #[test]
    fn test_v62_emission_audit_helper_zero_drift_1000_epochs() {
        let mut eng = TokenomicsEngine::with_defaults();
        let genesis_liquid = 100_000 * VERN_PER_VRNM;
        eng.mint_genesis_supply(genesis_liquid).unwrap();

        // Register 4 active validators with equal flat bonds (40,000 VRNM bonded, 60,000 VRNM liquid).
        for vid in 0..4u64 {
            eng.register_validator(vid, DEFAULT_REQUIRED_BOND).unwrap();
        }

        // Before any fees or pending rewards, liquid + bonded == circulating holds strictly.
        let init_audit = eng.audit_emission_invariants().unwrap();
        assert_eq!(
            init_audit.liquid_supply + init_audit.total_bonded,
            init_audit.circulating_supply
        );
        assert_eq!(init_audit.circulating_supply + init_audit.total_burned, init_audit.total_minted);
        assert_eq!(init_audit.fee_burn_bps, DEFAULT_FEE_BURN_BPS);
        assert_eq!(init_audit.tail_emission_per_epoch, TAIL_EMISSION_PER_EPOCH);
        assert!(!init_audit.in_tail_emission);

        let mut expected_minted: u64 = genesis_liquid;
        let mut expected_burned: u64 = 0;

        // Simulate 1,000 full epochs of Express/Shielded fee burns + PoP settlement + withdrawals.
        for ep in 0..1_000u64 {
            assert_eq!(eng.current_epoch(), ep);
            let scheduled = smooth_epoch_reward(ep);
            assert!(scheduled >= TAIL_EMISSION_PER_EPOCH);

            // Collect 2 Express + 1 Shielded fee every epoch (20% permanently burned).
            let b1 = eng.collect_fee(FeeLane::Express).unwrap();
            let b2 = eng.collect_fee(FeeLane::Express).unwrap();
            let b3 = eng.collect_fee(FeeLane::Shielded).unwrap();
            expected_burned += b1.burn_share + b2.burn_share + b3.burn_share;

            // Record honest PoP contributions for all 4 active validators.
            for vid in 0..4u64 {
                eng.record_contribution(
                    vid,
                    EpochContribution {
                        pad_pages_supplied: 4 + vid,
                        beaver_triples_contributed: 16,
                        blocks_finalized: 1,
                        pss_refreshes_completed: 1,
                    },
                )
                .unwrap();
            }

            let settlement = eng.settle_epoch();
            assert_eq!(settlement.subsidy_minted, scheduled);
            expected_minted += settlement.subsidy_minted;

            // Audit immediately after settlement (while validator rewards are still unwithdrawn).
            let mid_audit = eng.audit_emission_invariants().unwrap();
            assert_eq!(mid_audit.total_minted, expected_minted);
            assert_eq!(mid_audit.total_burned, expected_burned);
            assert_eq!(
                mid_audit.circulating_supply + mid_audit.total_burned,
                mid_audit.total_minted
            );
            assert!(mid_audit.total_minted <= mid_audit.max_cumulative_supply_cap);
            assert_eq!(
                mid_audit.liquid_supply
                    + mid_audit.total_bonded
                    + mid_audit.pending_fee_rewards
                    + mid_audit.total_validator_rewards,
                mid_audit.circulating_supply
            );

            // Withdraw all validator rewards back to liquid supply and re-audit.
            for vid in 0..4u64 {
                eng.withdraw_validator_rewards(vid).unwrap();
            }
            let post_audit = eng.audit_emission_invariants().unwrap();
            assert_eq!(post_audit.total_validator_rewards, 0);
            assert_eq!(post_audit.total_minted, expected_minted);
            assert_eq!(post_audit.total_burned, expected_burned);
            assert_eq!(post_audit.fee_burn_bps, 2_000);
        }

        // Verify pure liquid + bonded == circulating conservation on a zero-dust mining engine.
        let mut mining_eng = TokenomicsEngine::with_defaults();
        mining_eng.mint_genesis_supply(50_000 * VERN_PER_VRNM).unwrap();
        mining_eng.register_validator(0, DEFAULT_REQUIRED_BOND).unwrap();
        mining_eng.mint_pop_mining_payout(1_000_000_000).unwrap();
        let mining_audit = mining_eng.audit_emission_invariants().unwrap();
        assert_eq!(mining_audit.pending_fee_rewards, 0);
        assert_eq!(mining_audit.total_validator_rewards, 0);
        assert_eq!(
            mining_audit.liquid_supply + mining_audit.total_bonded,
            mining_audit.circulating_supply
        );

        // Verify tail-emission regime convergence and 0-drift audit.
        let mut tail_eng = TokenomicsEngine::with_defaults();
        tail_eng.mint_genesis_supply(50_000 * VERN_PER_VRNM).unwrap();
        tail_eng.register_validator(0, DEFAULT_REQUIRED_BOND).unwrap();
        tail_eng.current_epoch = SMOOTH_TAIL_REACHED_EPOCH;
        for _ in 0..25 {
            tail_eng
                .record_contribution(
                    0,
                    EpochContribution {
                        pad_pages_supplied: 2,
                        beaver_triples_contributed: 4,
                        blocks_finalized: 1,
                        pss_refreshes_completed: 1,
                    },
                )
                .unwrap();
            let s = tail_eng.settle_epoch();
            assert_eq!(s.subsidy_minted, TAIL_EMISSION_PER_EPOCH);
            tail_eng.withdraw_validator_rewards(0).unwrap();
            let a = tail_eng.audit_emission_invariants().unwrap();
            assert!(a.in_tail_emission);
            assert_eq!(a.current_epoch_reward, TAIL_EMISSION_PER_EPOCH);
            assert_eq!(a.liquid_supply + a.total_bonded, a.circulating_supply);
        }

        // Negative test 1: non-default fee_burn_bps must fail audit_emission_invariants.
        let mut custom_cfg = TokenomicsConfig::default();
        custom_cfg.fee_schedule.burn_bps = 1_500;
        let bad_burn_eng = TokenomicsEngine::new(custom_cfg).unwrap();
        assert!(matches!(
            bad_burn_eng.audit_emission_invariants(),
            Err(TokenomicsError::InvariantViolation(_))
        ));

        // Negative test 2: conservation drift must fail audit_emission_invariants.
        let mut drifted = TokenomicsEngine::with_defaults();
        drifted.mint_genesis_supply(10_000 * VERN_PER_VRNM).unwrap();
        drifted.circulating_supply += 1;
        assert!(matches!(
            drifted.audit_emission_invariants(),
            Err(TokenomicsError::InvariantViolation(_))
        ));
    }
}
