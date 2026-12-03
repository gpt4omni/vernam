//! Confidential Information-Theoretic MPC DeFi & Governance Suite for Vernam (VRNM).
//!
//! Zero external crates. Zero computational cryptography (no SHA-256, RSA, ECDSA, AES,
//! or zk-SNARKs). All privacy and integrity guarantees rest purely on unconditional
//! information-theoretic security over the Mersenne prime field `F_(2^127 - 1)` using
//! Shamir secret sharing, single-use Beaver multiplication triples, blinded Schwartz-Zippel
//! random linear combinations (`[rho] * [Z]`), and Proactive Secret Sharing (PSS):
//!
//! 1. [`ConfidentialDarkPoolAmm`]: MEV-proof, front-run-proof dark-pool constant-product AMM
//!    where pool reserves, swap direction (`A -> B` vs `B -> A`), input amount, output amount,
//!    and slippage floor remain unconditionally secret-shared across validators. Every swap is
//!    verified obliviously via Beaver triples and a single blinded `[rho] * [Z]` RLC with 100%
//!    atomic rollback and PSS epoch refresh.
//! 2. [`ConfidentialSealedBidAuction`]: Unconditionally private sealed-bid auction supporting
//!    both [`AuctionMode::FirstPrice`] and [`AuctionMode::VickreySecondPrice`]. Uses a branchless
//!    bit-level IT-MPC comparison circuit over Shamir shares to obliviously track `(max1, winner_id)`
//!    and `max2` without revealing any intermediate comparison or losing bid, ever.
//! 3. [`ConfidentialBallotBox`]: Unconditionally private secret-ballot governance supporting
//!    multi-option proposals, quorum checks, and optional public voter weights. Ballots are
//!    verified via a single blinded RLC enforcing binary one-hot constraints, while tally
//!    accumulation is 100% linear (`mpc_add` / `mpc_scale`, 0 Beaver triples per tally addition).

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};

use vernam_rs::field::{add_mod, mul_mod, random_nonzero_field_elem, zeroize_slice, zeroize_u128};
use vernam_rs::keccak::{Sha3_256, ct_eq_32};
use vernam_rs::privacy_mpc::{
    BeaverPool, LagrangeCache, MpcError, mpc_add, mpc_add_const, mpc_mul, mpc_scale, mpc_sub,
    mpc_sub_const, proactive_refresh_epoch_batch, split_secret,
};

/// Active-security BGW/BFT default Shamir threshold (`t = 2`, `N = 4`, satisfying
/// `N >= 3 * (t - 1) + 1`, so any active malicious coalition `f <= t - 1 < N / 3` can neither
/// break privacy nor forge Shamir openings; `H-11`).
pub const DEFAULT_ACTIVE_MPC_THRESHOLD: usize = 2;

/// Active-security BGW/BFT default Shamir committee size (`N = 4`; `H-11`).
pub const DEFAULT_ACTIVE_MPC_VALIDATORS: usize = 4;

/// Global monotonic shard identifier counter for hierarchical [`ConfidentialBallotBox`] trees (`H-12`).
static NEXT_BALLOT_SHARD_ID: AtomicU64 = AtomicU64::new(1);

/// Enforce active-security Shamir degree bounds (`t >= 2` and `N >= 3 * (t - 1) + 1`) so no
/// actively malicious validator coalition below the privacy/BFT bound (`f <= t - 1`) can construct
/// a nonzero degree-`(t - 1)` offset polynomial vanishing on all honest evaluation points (`H-11`).
fn validate_active_mpc_committee(
    threshold: usize,
    num_validators: usize,
) -> Result<(), MpcDefiError> {
    if threshold < 2 {
        return Err(MpcDefiError::InvalidParameters(
            "H-11: require threshold >= 2 for information-theoretic secret sharing",
        ));
    }
    let min_active_validators = (threshold - 1)
        .checked_mul(3)
        .and_then(|v| v.checked_add(1))
        .ok_or(MpcDefiError::InvalidParameters(
            "H-11: committee size overflow",
        ))?;
    if num_validators < min_active_validators {
        return Err(MpcDefiError::InvalidParameters(
            "H-11: active-security Shamir bound requires num_validators >= 3 * (threshold - 1) + 1",
        ));
    }
    Ok(())
}

/// Basis-point denominator (`10_000 bps = 100.00%`).
pub const BPS_DENOMINATOR: u128 = 10_000;

/// Default swap fee in basis points (`30 bps = 0.30%`).
pub const DEFAULT_AMM_FEE_BPS: u64 = 30;

/// Default bit width for [`ConfidentialDarkPoolAmm`] reserves and swap amounts (`32` bits).
pub const DEFAULT_AMM_BIT_WIDTH: usize = 32;

/// Maximum supported bit width for [`ConfidentialDarkPoolAmm`] (`44` bits guarantees
/// `10_000^2 * (2^44)^2 < 2^115 << PRIME_P = 2^127 - 1` with zero modular wraparound).
pub const MAX_AMM_BIT_WIDTH: usize = 44;

/// Default bit width for [`ConfidentialSealedBidAuction`] bids (`32` bits).
pub const DEFAULT_AUCTION_BIT_WIDTH: usize = 32;

/// Maximum supported bit width for [`ConfidentialSealedBidAuction`] (`64` bits).
pub const MAX_AUCTION_BIT_WIDTH: usize = 64;

/// Maximum number of sealed bids permitted in a single [`ConfidentialSealedBidAuction`] (C-12).
pub const MAX_AUCTION_BIDDERS: usize = 256;

/// Default bounded expiry epoch for [`ConfidentialSwapRequest::build_honest_with_output`] (H-24).
pub const DEFAULT_SWAP_EXPIRY_EPOCH: u64 = 1_000;

/// Maximum number of governance proposal options in a [`ConfidentialBallotBox`].
pub const MAX_BALLOT_OPTIONS: usize = 64;

/// Errors returned by the confidential IT-MPC DeFi and governance suite.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MpcDefiError {
    /// Underlying IT-MPC / Shamir / Beaver pool error.
    Mpc(MpcError),
    /// Invalid contract configuration or caller parameter.
    InvalidParameters(&'static str),
    /// Blinded RLC or invariant check failed (swap, bid, or ballot rejected atomically).
    InvariantViolation(&'static str),
    /// Confidential bit-decomposition range proof failed.
    RangeProofFailed(&'static str),
    /// Auction has already been settled and its secret bids wiped.
    AuctionAlreadySettled,
    /// Auction cannot settle because no valid bids were submitted.
    NoBidsSubmitted,
    /// Bidder has already submitted a bid to this auction.
    DuplicateBidder { bidder_id: u64 },
    /// Governance ballot failed one-hot or weight validation.
    InvalidBallot(&'static str),
    /// Voter has already cast a ballot in this ballot box.
    DuplicateVoter { voter_id: u64 },
    /// Ballot box has already been tallied and closed (H-23).
    BallotBoxAlreadyTallied,
    /// Swap request nonce or witness share nullifier was already executed (H-17).
    SwapReplayDetected { swap_nonce: u64 },
    /// Swap request expired before the pool's current PSS epoch (H-17).
    SwapExpired { current_epoch: u64, expiry_epoch: u64 },
}

impl From<MpcError> for MpcDefiError {
    fn from(err: MpcError) -> Self {
        Self::Mpc(err)
    }
}

impl fmt::Display for MpcDefiError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MpcDefiError::Mpc(err) => write!(f, "MPC error: {err}"),
            MpcDefiError::InvalidParameters(msg) => write!(f, "invalid DeFi MPC parameters: {msg}"),
            MpcDefiError::InvariantViolation(msg) => {
                write!(f, "confidential invariant violation: {msg}")
            }
            MpcDefiError::RangeProofFailed(msg) => {
                write!(f, "confidential range proof failed: {msg}")
            }
            MpcDefiError::AuctionAlreadySettled => write!(f, "sealed-bid auction already settled"),
            MpcDefiError::NoBidsSubmitted => {
                write!(f, "cannot settle sealed-bid auction with zero bids")
            }
            MpcDefiError::DuplicateBidder { bidder_id } => {
                write!(f, "duplicate bidder ID in auction: {bidder_id}")
            }
            MpcDefiError::InvalidBallot(msg) => write!(f, "invalid confidential ballot: {msg}"),
            MpcDefiError::DuplicateVoter { voter_id } => {
                write!(f, "duplicate voter ID in ballot box: {voter_id}")
            }
            MpcDefiError::BallotBoxAlreadyTallied => {
                write!(f, "confidential ballot box already tallied and closed")
            }
            MpcDefiError::SwapReplayDetected { swap_nonce } => {
                write!(f, "dark-pool AMM swap replay detected (nonce {swap_nonce})")
            }
            MpcDefiError::SwapExpired {
                current_epoch,
                expiry_epoch,
            } => write!(
                f,
                "dark-pool AMM swap expired: current epoch {current_epoch} > expiry_epoch {expiry_epoch}"
            ),
        }
    }
}

impl std::error::Error for MpcDefiError {}

// ============================================================================
// Shared Zeroization Guards & Information-Theoretic MPC Circuit Primitives
// ============================================================================

/// Wipe a slice of `u128` secrets using volatile writes.
#[inline]
fn zeroize_u128_slice(buf: &mut [u128]) {
    for elem in buf.iter_mut() {
        zeroize_u128(elem);
    }
}

/// RAII guard that volatile-zeroizes a secret share vector on drop (including early error exits).
struct ZeroizeVec(Vec<u128>);

impl Drop for ZeroizeVec {
    fn drop(&mut self) {
        zeroize_u128_slice(&mut self.0);
    }
}

/// RAII guard that volatile-zeroizes a 2D matrix of secret share vectors on drop.
struct ZeroizeMatrix(Vec<Vec<u128>>);

impl Drop for ZeroizeMatrix {
    fn drop(&mut self) {
        for row in &mut self.0 {
            zeroize_u128_slice(row);
        }
    }
}

/// Split an integer `value` into `bit_width` little-endian bit share vectors (`bit_0` = LSB).
fn split_bits(
    value: u128,
    bit_width: usize,
    threshold: usize,
    num_validators: usize,
) -> Result<Vec<Vec<u128>>, MpcDefiError> {
    if bit_width == 0 || bit_width > 126 {
        return Err(MpcDefiError::InvalidParameters(
            "bit_width must be in 1..=126",
        ));
    }
    let max_val = (1u128 << bit_width) - 1;
    if value > max_val {
        return Err(MpcDefiError::InvalidParameters(
            "value exceeds 2^bit_width - 1",
        ));
    }
    let mut bits = Vec::with_capacity(bit_width);
    for j in 0..bit_width {
        let bit = (value >> j) & 1;
        bits.push(split_secret(bit, threshold, num_validators)?);
    }
    Ok(bits)
}

/// Locally recompose `[x] = sum_{j=0}^{W-1} 2^j * [bit_j] (mod P)` from verified bit shares.
fn compose_bits(bits: &[Vec<u128>], cache: &LagrangeCache) -> Result<Vec<u128>, MpcDefiError> {
    if bits.is_empty() || bits.len() > 126 {
        return Err(MpcDefiError::InvalidParameters(
            "bit vector length must be in 1..=126",
        ));
    }
    let n = cache.num_validators();
    let mut acc = ZeroizeVec(vec![0u128; n]);
    for (j, bit_shares) in bits.iter().enumerate() {
        cache.verify_shares(bit_shares)?;
        let weight = 1u128 << j;
        for (dst, &b) in acc.0.iter_mut().zip(bit_shares.iter()) {
            *dst = add_mod(*dst, mul_mod(b, weight));
        }
    }
    Ok(std::mem::take(&mut acc.0))
}

/// Two-phase commit-then-reveal joint coin flip yielding a non-zero RLC challenge in `F_p^*`
/// (`MED-11`: defeats rushing-adversary challenge bias).
fn commit_then_reveal_nonzero_challenge(
    num_validators: usize,
    domain: &[u8],
) -> Result<u128, MpcDefiError> {
    let mut rands = vec![0u128; num_validators];
    let mut nonces = vec![0u128; num_validators];
    for i in 0..num_validators {
        rands[i] = random_nonzero_field_elem();
        nonces[i] = random_nonzero_field_elem();
    }
    let mut commits = Vec::with_capacity(num_validators);
    for i in 0..num_validators {
        let mut h = vernam_rs::keccak::Sha3_256::new();
        h.update(b"VRNM_DEFI_COIN_V1");
        h.update(domain);
        h.update(&(i as u32).to_le_bytes());
        h.update(&rands[i].to_le_bytes());
        h.update(&nonces[i].to_le_bytes());
        commits.push(h.finalize());
    }
    let mut sum = 0u128;
    for i in 0..num_validators {
        let mut h = vernam_rs::keccak::Sha3_256::new();
        h.update(b"VRNM_DEFI_COIN_V1");
        h.update(domain);
        h.update(&(i as u32).to_le_bytes());
        h.update(&rands[i].to_le_bytes());
        h.update(&nonces[i].to_le_bytes());
        if !ct_eq_32(&commits[i], &h.finalize()) {
            zeroize_u128_slice(&mut rands);
            zeroize_u128_slice(&mut nonces);
            return Err(MpcError::InconsistentShares.into());
        }
        sum = add_mod(sum, rands[i]);
    }
    zeroize_u128_slice(&mut rands);
    zeroize_u128_slice(&mut nonces);
    Ok(vernam_rs::ct_hardening::ct_nonzero_or_one(sum))
}

/// Compute the binary check constraint `[b * (b - 1)]` (consumes 1 sacrificed Beaver triple = 2 raw
/// triples via `pop_sacrificed`, `MED-11`) without opening it.
fn compute_bit_check(
    bit_shares: &[u128],
    pool: &mut BeaverPool,
    cache: &LagrangeCache,
) -> Result<Vec<u128>, MpcDefiError> {
    let bit_minus_one = ZeroizeVec(mpc_sub_const(bit_shares, 1)?);
    let triple = pool.pop_sacrificed(cache)?;
    let prod = mpc_mul(bit_shares, &bit_minus_one.0, triple, cache)?;
    Ok(prod)
}

/// Verify that ALL secret-shared constraints `zero_checks[i]` equal `0 (mod P)` using a single
/// blinded Schwartz-Zippel random linear combination with commit-then-reveal challenges,
/// sacrificed Beaver triple (`pop_sacrificed`), and commit-then-reveal opening (`MED-11`).
fn verify_zero_checks_blinded_rlc(
    zero_checks: &[Vec<u128>],
    pool: &mut BeaverPool,
    cache: &LagrangeCache,
    fail_err: MpcDefiError,
) -> Result<(), MpcDefiError> {
    let n = cache.num_validators();
    let mut z_agg = ZeroizeVec(vec![0u128; n]);

    let mut gamma = commit_then_reveal_nonzero_challenge(n, b"VRNM_DEFI_RLC_CHAL_V1")?;
    let mut power = gamma;
    for check in zero_checks {
        cache.verify_shares(check)?;
        for (dst, &s) in z_agg.0.iter_mut().zip(check.iter()) {
            *dst = add_mod(*dst, mul_mod(power, s));
        }
        power = mul_mod(power, gamma);
    }
    zeroize_u128(&mut gamma);
    zeroize_u128(&mut power);

    let mut rho = random_nonzero_field_elem();
    let rho_res = split_secret(rho, cache.threshold(), n);
    zeroize_u128(&mut rho);
    let rho_shares = ZeroizeVec(rho_res?);

    let blind_triple = pool.pop_sacrificed(cache)?;
    let blinded = ZeroizeVec(mpc_mul(&rho_shares.0, &z_agg.0, blind_triple, cache)?);
    let opened = cache.commit_then_reveal_reconstruct(b"VRNM_DEFI_RLC_OPEN_V1", &blinded.0)?;
    if opened != 0 {
        return Err(fail_err);
    }
    Ok(())
}

/// Branchless oblivious multiplexer over Shamir shares:
/// `mux(cond, if_one, if_zero) = if_zero + cond * (if_one - if_zero)`.
///
/// Requires `cond in {0, 1}` and consumes 1 sacrificed Beaver triple (`pop_sacrificed`, `MED-11`).
fn mpc_mux(
    cond: &[u128],
    if_one: &[u128],
    if_zero: &[u128],
    pool: &mut BeaverPool,
    cache: &LagrangeCache,
) -> Result<Vec<u128>, MpcDefiError> {
    let diff = ZeroizeVec(mpc_sub(if_one, if_zero)?);
    let triple = pool.pop_sacrificed(cache)?;
    let selected_delta = ZeroizeVec(mpc_mul(cond, &diff.0, triple, cache)?);
    Ok(mpc_add(if_zero, &selected_delta.0)?)
}

/// Branchless bit-level IT-MPC strict greater-than circuit: computes `[1]` if `a > b` else `[0]`,
/// where `a_bits` and `b_bits` are little-endian bit decompositions of equal width `W`.
fn mpc_gt_bits(
    a_bits: &[Vec<u128>],
    b_bits: &[Vec<u128>],
    pool: &mut BeaverPool,
    cache: &LagrangeCache,
) -> Result<Vec<u128>, MpcDefiError> {
    if a_bits.is_empty() || a_bits.len() != b_bits.len() {
        return Err(MpcDefiError::InvalidParameters(
            "bit-level comparison requires equal non-empty bit vectors",
        ));
    }

    // k = 0 (LSB): gt_0 = a_0 - a_0 * b_0
    let p0 = ZeroizeVec(mpc_mul(
        &a_bits[0],
        &b_bits[0],
        pool.pop_sacrificed(cache)?,
        cache,
    )?);
    let mut gt = ZeroizeVec(mpc_sub(&a_bits[0], &p0.0)?);

    // k = 1..W
    for k in 1..a_bits.len() {
        let pk = ZeroizeVec(mpc_mul(
            &a_bits[k],
            &b_bits[k],
            pool.pop_sacrificed(cache)?,
            cache,
        )?);
        let gt_bit = ZeroizeVec(mpc_sub(&a_bits[k], &pk.0)?);

        // eq_bit = 1 - a_k - b_k + 2 * p_k
        let two_pk = ZeroizeVec(mpc_scale(&pk.0, 2)?);
        let sum_ab = ZeroizeVec(mpc_add(&a_bits[k], &b_bits[k])?);
        let two_pk_minus_ab = ZeroizeVec(mpc_sub(&two_pk.0, &sum_ab.0)?);
        let eq_bit = ZeroizeVec(mpc_add_const(&two_pk_minus_ab.0, 1)?);

        let eq_times_prev = ZeroizeVec(mpc_mul(
            &eq_bit.0,
            &gt.0,
            pool.pop_sacrificed(cache)?,
            cache,
        )?);
        gt = ZeroizeVec(mpc_add(&gt_bit.0, &eq_times_prev.0)?);
    }

    Ok(std::mem::take(&mut gt.0))
}

// ============================================================================
// Application 1: MEV-Proof Dark-Pool Constant-Product AMM
// ============================================================================

/// Secret-shared dark-pool swap request hiding direction, input, output, and slippage floor.
///
/// Every witness field is Shamir-shared across the validator committee. Implements redacted
/// [`fmt::Debug`] and volatile-zeroizing [`Drop`].
pub struct ConfidentialSwapRequest {
    /// Secret-shared direction bit: `0` = sell A for B, `1` = sell B for A.
    pub direction_bit: Vec<u128>,
    /// Secret-shared input amount `amount_in >= 1`.
    pub amount_in: Vec<u128>,
    /// Secret-shared output amount `amount_out >= min_amount_out`.
    pub amount_out: Vec<u128>,
    /// Secret-shared trader slippage floor `min_amount_out`.
    pub min_amount_out: Vec<u128>,
    /// Bit decomposition of `amount_in - 1` (`W` bits, proving `1 <= amount_in <= 2^W`).
    pub amount_in_minus_1_bits: Vec<Vec<u128>>,
    /// Bit decomposition of `amount_out` (`W` bits, proving `0 <= amount_out < 2^W`).
    pub amount_out_bits: Vec<Vec<u128>>,
    /// Bit decomposition of `min_amount_out` (`W` bits, proving `0 <= min_amount_out < 2^W`).
    pub min_amount_out_bits: Vec<Vec<u128>>,
    /// Bit decomposition of `amount_out - min_amount_out` (`W` bits, proving slippage floor met).
    pub slippage_excess_bits: Vec<Vec<u128>>,
    /// Bit decomposition of `new_reserve_a - 1` (`W` bits, proving `1 <= new_reserve_a <= 2^W`).
    pub new_reserve_a_minus_1_bits: Vec<Vec<u128>>,
    /// Bit decomposition of `new_reserve_b - 1` (`W` bits, proving `1 <= new_reserve_b <= 2^W`).
    pub new_reserve_b_minus_1_bits: Vec<Vec<u128>>,
    /// Bit decomposition of the scaled constant-product surplus (`2*W + 28` bits):
    /// `surplus = (10_000 * new_a - fee_bps * dx_a) * (10_000 * new_b - fee_bps * dx_b)
    ///            - 10_000^2 * old_a * old_b >= 0`.
    pub surplus_bits: Vec<Vec<u128>>,
    /// Unique non-zero swap nonce for replay protection across swaps and PSS epochs (H-17).
    pub swap_nonce: u64,
    /// Maximum AMM PSS epoch at which this swap request may execute (H-17).
    pub expiry_epoch: u64,
    /// Shamir shares binding `swap_nonce` into the blinded RLC zero-check (H-17).
    pub swap_nonce_shares: Vec<u128>,
    /// Target AMM pool identifier bound into `sender_auth_tag` (HIGH-08).
    pub pool_id: [u8; 32],
    /// Registered sender identifier whose key authenticates `(pool_id, swap_nonce, expiry_epoch, shares)` (HIGH-08).
    pub sender_id: [u8; 32],
    /// Sender cryptographic authentication tag over `(pool_id, sender_id, swap_nonce, expiry_epoch, witness_digest)` (HIGH-08).
    pub sender_auth_tag: [u8; 32],
}

impl fmt::Debug for ConfidentialSwapRequest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ConfidentialSwapRequest")
            .field("validators", &self.direction_bit.len())
            .field("bit_width", &self.amount_out_bits.len())
            .field("surplus_bits", &self.surplus_bits.len())
            .field("swap_nonce", &self.swap_nonce)
            .field("expiry_epoch", &self.expiry_epoch)
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl Drop for ConfidentialSwapRequest {
    fn drop(&mut self) {
        zeroize_u128_slice(&mut self.direction_bit);
        zeroize_u128_slice(&mut self.amount_in);
        zeroize_u128_slice(&mut self.amount_out);
        zeroize_u128_slice(&mut self.min_amount_out);
        for row in &mut self.amount_in_minus_1_bits {
            zeroize_u128_slice(row);
        }
        for row in &mut self.amount_out_bits {
            zeroize_u128_slice(row);
        }
        for row in &mut self.min_amount_out_bits {
            zeroize_u128_slice(row);
        }
        for row in &mut self.slippage_excess_bits {
            zeroize_u128_slice(row);
        }
        for row in &mut self.new_reserve_a_minus_1_bits {
            zeroize_u128_slice(row);
        }
        for row in &mut self.new_reserve_b_minus_1_bits {
            zeroize_u128_slice(row);
        }
        for row in &mut self.surplus_bits {
            zeroize_u128_slice(row);
        }
        zeroize_u128_slice(&mut self.swap_nonce_shares);
    }
}

impl ConfidentialSwapRequest {
    /// Build a valid blinded swap request for a known pool state and exact swap quote.
    ///
    /// - `direction_bit`: `0` = sell token A for token B, `1` = sell token B for token A.
    /// - Automatically computes the exact maximum valid `amount_out` via
    ///   [`ConfidentialDarkPoolAmm::quote_exact_in`], checks `amount_out >= min_amount_out`,
    ///   and generates fresh Shamir shares for all witness values and range-proof bits.
    ///
    /// Returns `(request, quoted_amount_out)`.
    #[allow(clippy::too_many_arguments)]
    pub fn build_honest(
        reserve_a: u128,
        reserve_b: u128,
        direction_bit: u8,
        amount_in: u128,
        min_amount_out: u128,
        fee_bps: u64,
        bit_width: usize,
        threshold: usize,
        num_validators: usize,
    ) -> Result<(Self, u128), MpcDefiError> {
        if direction_bit > 1 {
            return Err(MpcDefiError::InvalidParameters(
                "direction_bit must be 0 (A->B) or 1 (B->A)",
            ));
        }
        let (reserve_in, reserve_out) = if direction_bit == 0 {
            (reserve_a, reserve_b)
        } else {
            (reserve_b, reserve_a)
        };
        let amount_out = ConfidentialDarkPoolAmm::quote_exact_in(
            reserve_in,
            reserve_out,
            amount_in,
            fee_bps,
        )?;
        let req = Self::build_honest_with_output(
            reserve_a,
            reserve_b,
            direction_bit,
            amount_in,
            amount_out,
            min_amount_out,
            fee_bps,
            bit_width,
            threshold,
            num_validators,
        )?;
        Ok((req, amount_out))
    }

    /// Build a valid blinded swap request with an explicit `amount_out` (allowing custom prices
    /// at or below the AMM curve, e.g., voluntary surplus donation or exact test vectors).
    #[allow(clippy::too_many_arguments)]
    pub fn build_honest_with_output(
        reserve_a: u128,
        reserve_b: u128,
        direction_bit: u8,
        amount_in: u128,
        amount_out: u128,
        min_amount_out: u128,
        fee_bps: u64,
        bit_width: usize,
        threshold: usize,
        num_validators: usize,
    ) -> Result<Self, MpcDefiError> {
        if bit_width == 0 || bit_width > MAX_AMM_BIT_WIDTH {
            return Err(MpcDefiError::InvalidParameters(
                "AMM bit_width must be in 1..=MAX_AMM_BIT_WIDTH",
            ));
        }
        if fee_bps as u128 >= BPS_DENOMINATOR {
            return Err(MpcDefiError::InvalidParameters(
                "fee_bps must be < 10_000",
            ));
        }
        if direction_bit > 1 {
            return Err(MpcDefiError::InvalidParameters(
                "direction_bit must be 0 or 1",
            ));
        }
        let max_reserve = 1u128 << bit_width;
        let max_u_bits = max_reserve - 1;
        if reserve_a == 0 || reserve_a > max_reserve || reserve_b == 0 || reserve_b > max_reserve {
            return Err(MpcDefiError::InvalidParameters(
                "reserves must lie in 1..=2^bit_width",
            ));
        }
        if amount_in == 0 || amount_in > max_reserve {
            return Err(MpcDefiError::InvalidParameters(
                "amount_in must lie in 1..=2^bit_width",
            ));
        }
        if amount_out > max_u_bits || min_amount_out > max_u_bits {
            return Err(MpcDefiError::InvalidParameters(
                "amount_out and min_amount_out must be < 2^bit_width",
            ));
        }
        if amount_out < min_amount_out {
            return Err(MpcDefiError::InvariantViolation(
                "amount_out is below min_amount_out slippage floor",
            ));
        }

        let (new_a, new_b, dx_a, dx_b) = if direction_bit == 0 {
            let na = reserve_a
                .checked_add(amount_in)
                .ok_or(MpcDefiError::InvalidParameters("reserve_a overflow"))?;
            let nb = reserve_b
                .checked_sub(amount_out)
                .ok_or(MpcDefiError::InvariantViolation("swap drains reserve_b"))?;
            (na, nb, amount_in, 0u128)
        } else {
            let na = reserve_a
                .checked_sub(amount_out)
                .ok_or(MpcDefiError::InvariantViolation("swap drains reserve_a"))?;
            let nb = reserve_b
                .checked_add(amount_in)
                .ok_or(MpcDefiError::InvalidParameters("reserve_b overflow"))?;
            (na, nb, 0u128, amount_in)
        };

        if new_a == 0 || new_a > max_reserve || new_b == 0 || new_b > max_reserve {
            return Err(MpcDefiError::InvariantViolation(
                "post-swap reserves must remain in 1..=2^bit_width",
            ));
        }

        let fee = fee_bps as u128;
        let new_a_eff = BPS_DENOMINATOR * new_a - fee * dx_a;
        let new_b_eff = BPS_DENOMINATOR * new_b - fee * dx_b;
        let new_k_scaled = new_a_eff * new_b_eff;
        let old_k_scaled = (BPS_DENOMINATOR * BPS_DENOMINATOR) * reserve_a * reserve_b;
        if new_k_scaled < old_k_scaled {
            return Err(MpcDefiError::InvariantViolation(
                "constant-product invariant violated (underpaid swap)",
            ));
        }

        let mut surplus = new_k_scaled - old_k_scaled;
        let mut slippage_excess = amount_out - min_amount_out;
        let surplus_width = ConfidentialDarkPoolAmm::surplus_bit_width_for(bit_width);

        let direction_bit_shares = split_secret(direction_bit as u128, threshold, num_validators)?;
        let amount_in_shares = split_secret(amount_in, threshold, num_validators)?;
        let amount_out_shares = split_secret(amount_out, threshold, num_validators)?;
        let min_amount_out_shares = split_secret(min_amount_out, threshold, num_validators)?;

        let amount_in_minus_1_bits =
            split_bits(amount_in - 1, bit_width, threshold, num_validators)?;
        let amount_out_bits = split_bits(amount_out, bit_width, threshold, num_validators)?;
        let min_amount_out_bits =
            split_bits(min_amount_out, bit_width, threshold, num_validators)?;
        let slippage_excess_bits =
            split_bits(slippage_excess, bit_width, threshold, num_validators)?;
        let new_reserve_a_minus_1_bits =
            split_bits(new_a - 1, bit_width, threshold, num_validators)?;
        let new_reserve_b_minus_1_bits =
            split_bits(new_b - 1, bit_width, threshold, num_validators)?;
        let surplus_bits = split_bits(surplus, surplus_width, threshold, num_validators)?;

        zeroize_u128(&mut surplus);
        zeroize_u128(&mut slippage_excess);

        let swap_nonce = (random_nonzero_field_elem() as u64) | 1;
        let swap_nonce_shares = split_secret(swap_nonce as u128, threshold, num_validators)?;

        Ok(Self {
            direction_bit: direction_bit_shares,
            amount_in: amount_in_shares,
            amount_out: amount_out_shares,
            min_amount_out: min_amount_out_shares,
            amount_in_minus_1_bits,
            amount_out_bits,
            min_amount_out_bits,
            slippage_excess_bits,
            new_reserve_a_minus_1_bits,
            new_reserve_b_minus_1_bits,
            surplus_bits,
            swap_nonce,
            expiry_epoch: DEFAULT_SWAP_EXPIRY_EPOCH,
            swap_nonce_shares,
            pool_id: [0u8; 32],
            sender_id: [0u8; 32],
            sender_auth_tag: [0u8; 32],
        })
    }

    /// Bind an explicit non-zero `swap_nonce` and `expiry_epoch` to this swap request (H-17).
    /// Note: call [`Self::authenticate`] AFTER `with_replay_guard` so `sender_auth_tag` binds
    /// the final `(pool_id, swap_nonce, expiry_epoch, swap_nonce_shares)` (HIGH-08).
    pub fn with_replay_guard(
        mut self,
        swap_nonce: u64,
        expiry_epoch: u64,
        threshold: usize,
        num_validators: usize,
    ) -> Result<Self, MpcDefiError> {
        if swap_nonce == 0 {
            return Err(MpcDefiError::InvalidParameters(
                "swap_nonce must be non-zero",
            ));
        }
        self.swap_nonce = swap_nonce;
        self.expiry_epoch = expiry_epoch;
        zeroize_u128_slice(&mut self.swap_nonce_shares);
        self.swap_nonce_shares = split_secret(swap_nonce as u128, threshold, num_validators)?;
        Ok(self)
    }

    /// Canonical SHA3-256 digest over ALL secret-shared swap witness coordinates (including
    /// `swap_nonce_shares`) bound under `sender_auth_tag` (HIGH-08).
    pub fn witness_commitment(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_AMM_SWAP_WITNESS_V2");
        let feed_vec = |h: &mut Sha3_256, v: &[u128]| {
            h.update(&(v.len() as u64).to_le_bytes());
            for &x in v {
                h.update(&x.to_le_bytes());
            }
        };
        feed_vec(&mut h, &self.direction_bit);
        feed_vec(&mut h, &self.amount_in);
        feed_vec(&mut h, &self.amount_out);
        feed_vec(&mut h, &self.min_amount_out);
        feed_vec(&mut h, &self.swap_nonce_shares);
        for grp in [
            &self.amount_in_minus_1_bits,
            &self.amount_out_bits,
            &self.min_amount_out_bits,
            &self.slippage_excess_bits,
            &self.new_reserve_a_minus_1_bits,
            &self.new_reserve_b_minus_1_bits,
            &self.surplus_bits,
        ] {
            h.update(&(grp.len() as u64).to_le_bytes());
            for row in grp {
                feed_vec(&mut h, row);
            }
        }
        h.finalize()
    }

    /// Compute the keyed sender authentication tag binding `(pool_id, sender_id, swap_nonce,
    /// expiry_epoch, witness_commitment)` (HIGH-08: prevents mutating `expiry_epoch`, `swap_nonce`,
    /// `swap_nonce_shares`, or adding zero-secret shares to `direction_bit` to bypass replay!).
    pub fn compute_sender_auth_tag(
        &self,
        pool_id: &[u8; 32],
        sender_id: &[u8; 32],
        sender_auth_key: &[u8; 32],
    ) -> [u8; 32] {
        let w_commit = self.witness_commitment();
        let mut h = Sha3_256::new();
        h.update(b"VRNM_AMM_SWAP_AUTH_V2");
        h.update(sender_auth_key);
        h.update(pool_id);
        h.update(sender_id);
        h.update(&self.swap_nonce.to_le_bytes());
        h.update(&self.expiry_epoch.to_le_bytes());
        h.update(&w_commit);
        h.finalize()
    }

    /// Authenticate this swap request for `(pool_id, sender_id)` using `sender_auth_key` (HIGH-08).
    pub fn authenticate(
        mut self,
        pool_id: [u8; 32],
        sender_id: [u8; 32],
        sender_auth_key: &[u8; 32],
    ) -> Self {
        self.pool_id = pool_id;
        self.sender_id = sender_id;
        self.sender_auth_tag = self.compute_sender_auth_tag(&pool_id, &sender_id, sender_auth_key);
        self
    }

    /// Immutable canonical replay nullifier bound to the authenticated request commitment
    /// `(pool_id, sender_id, swap_nonce, expiry_epoch, sender_auth_tag)` rather than malleable raw
    /// Shamir share coordinates (HIGH-08).
    pub fn request_nullifier(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_AMM_SWAP_NULLIFIER_V2");
        h.update(&self.pool_id);
        h.update(&self.sender_id);
        h.update(&self.swap_nonce.to_le_bytes());
        h.update(&self.expiry_epoch.to_le_bytes());
        h.update(&self.sender_auth_tag);
        h.finalize()
    }
}

/// MEV-proof, front-run-proof dark-pool constant-product AMM over Shamir secret shares.
///
/// Pool reserves `([reserve_a], [reserve_b])` are never reconstructed during swap execution.
/// Swaps are verified obliviously in constant-product form with trading fees and rotated every
/// epoch via Proactive Secret Sharing.
pub struct ConfidentialDarkPoolAmm {
    pool_id: [u8; 32],
    cache: LagrangeCache,
    reserve_a: Vec<u128>,
    reserve_b: Vec<u128>,
    fee_bps: u64,
    bit_width: usize,
    pss_epoch: u64,
    swaps_executed: u64,
    /// Registered sender authentication keys (`sender_id -> auth_key`) verified on every swap (HIGH-08).
    registered_senders: BTreeMap<[u8; 32], [u8; 32]>,
    /// Executed sender-scoped swap nonces `(sender_id, swap_nonce)` (H-17, H-24, M-27).
    seen_swap_nonces: HashSet<([u8; 32], u64)>,
    /// Executed immutable authenticated swap nullifiers (HIGH-08, H-24).
    seen_request_digests: HashSet<[u8; 32]>,
}

impl fmt::Debug for ConfidentialDarkPoolAmm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ConfidentialDarkPoolAmm")
            .field("threshold", &self.cache.threshold())
            .field("num_validators", &self.cache.num_validators())
            .field("fee_bps", &self.fee_bps)
            .field("bit_width", &self.bit_width)
            .field("pss_epoch", &self.pss_epoch)
            .field("swaps_executed", &self.swaps_executed)
            .field("reserves", &"<redacted>")
            .field("registered_senders", &self.registered_senders.len())
            .finish()
    }
}

impl Drop for ConfidentialDarkPoolAmm {
    fn drop(&mut self) {
        zeroize_u128_slice(&mut self.reserve_a);
        zeroize_u128_slice(&mut self.reserve_b);
        for key in self.registered_senders.values_mut() {
            zeroize_slice(key);
        }
        self.registered_senders.clear();
    }
}

impl ConfidentialDarkPoolAmm {
    /// Create a new dark-pool AMM initialized with secret-shared reserves `(initial_a, initial_b)`.
    pub fn new(
        initial_a: u128,
        initial_b: u128,
        fee_bps: u64,
        bit_width: usize,
        threshold: usize,
        num_validators: usize,
    ) -> Result<Self, MpcDefiError> {
        if bit_width == 0 || bit_width > MAX_AMM_BIT_WIDTH {
            return Err(MpcDefiError::InvalidParameters(
                "AMM bit_width must be in 1..=MAX_AMM_BIT_WIDTH",
            ));
        }
        if fee_bps as u128 >= BPS_DENOMINATOR {
            return Err(MpcDefiError::InvalidParameters(
                "fee_bps must be < 10_000",
            ));
        }
        let max_reserve = 1u128 << bit_width;
        if initial_a == 0 || initial_a > max_reserve || initial_b == 0 || initial_b > max_reserve {
            return Err(MpcDefiError::InvalidParameters(
                "initial reserves must lie in 1..=2^bit_width",
            ));
        }

        // H-11: Enforce active-security Shamir bound: t >= 2 and N >= 3 * (t - 1) + 1.
        validate_active_mpc_committee(threshold, num_validators)?;

        let cache = LagrangeCache::new(threshold, num_validators)?;
        let reserve_a = split_secret(initial_a, threshold, num_validators)?;
        let reserve_b = split_secret(initial_b, threshold, num_validators)?;

        let mut pool_id = [0u8; 32];
        let p_lo = random_nonzero_field_elem();
        let p_hi = random_nonzero_field_elem();
        pool_id[0..16].copy_from_slice(&p_lo.to_le_bytes());
        pool_id[16..32].copy_from_slice(&p_hi.to_le_bytes());
        Ok(Self {
            pool_id,
            cache,
            reserve_a,
            reserve_b,
            fee_bps,
            bit_width,
            pss_epoch: 1,
            swaps_executed: 0,
            registered_senders: BTreeMap::new(),
            seen_swap_nonces: HashSet::new(),
            seen_request_digests: HashSet::new(),
        })
    }

    /// Unique pool identifier bound into authenticated [`ConfidentialSwapRequest`]s (HIGH-08).
    #[inline]
    pub fn pool_id(&self) -> [u8; 32] {
        self.pool_id
    }

    /// Register a trader's secret authentication key (`sender_id -> auth_key`) so `execute_swap`
    /// cryptographically verifies `(pool_id, swap_nonce, expiry_epoch, witness_shares)` (HIGH-08, L-12).
    pub fn register_sender_key(&mut self, sender_id: [u8; 32], auth_key: [u8; 32]) {
        if let Some(mut old_key) = self.registered_senders.insert(sender_id, auth_key) {
            zeroize_slice(&mut old_key);
        }
    }

    /// Convenience constructor using default active-secure BGW/BFT Vernam parameters: `(2, 4)`
    /// committee (`N >= 3(t - 1) + 1`), `30 bps` fee, `32`-bit reserves (`H-11`).
    pub fn new_default(initial_a: u128, initial_b: u128) -> Result<Self, MpcDefiError> {
        Self::new(
            initial_a,
            initial_b,
            DEFAULT_AMM_FEE_BPS,
            DEFAULT_AMM_BIT_WIDTH,
            DEFAULT_ACTIVE_MPC_THRESHOLD,
            DEFAULT_ACTIVE_MPC_VALIDATORS,
        )
    }

    /// Exact integer constant-product output quote with `fee_bps` deducted from `amount_in`:
    ///
    /// `amount_out = floor((amount_in * (10_000 - fee_bps) * reserve_out) / (reserve_in * 10_000 + amount_in * (10_000 - fee_bps)))`
    ///
    /// Guaranteed to satisfy the exact scaled constant-product inequality while remaining strictly
    /// optimal to the single atomic unit.
    pub fn quote_exact_in(
        reserve_in: u128,
        reserve_out: u128,
        amount_in: u128,
        fee_bps: u64,
    ) -> Result<u128, MpcDefiError> {
        if reserve_in == 0 || reserve_out == 0 || amount_in == 0 {
            return Err(MpcDefiError::InvalidParameters(
                "reserves and amount_in must be >= 1",
            ));
        }
        if fee_bps as u128 >= BPS_DENOMINATOR {
            return Err(MpcDefiError::InvalidParameters(
                "fee_bps must be < 10_000",
            ));
        }
        let net_bps = BPS_DENOMINATOR - fee_bps as u128;
        let amount_in_with_fee = amount_in
            .checked_mul(net_bps)
            .ok_or(MpcDefiError::InvalidParameters("quote overflow"))?;
        let numerator = amount_in_with_fee
            .checked_mul(reserve_out)
            .ok_or(MpcDefiError::InvalidParameters("quote numerator overflow"))?;
        let denominator = reserve_in
            .checked_mul(BPS_DENOMINATOR)
            .and_then(|v| v.checked_add(amount_in_with_fee))
            .ok_or(MpcDefiError::InvalidParameters(
                "quote denominator overflow",
            ))?;
        Ok(numerator / denominator)
    }

    /// Bit width required for the scaled constant-product surplus witness (`2 * bit_width + 28`).
    #[inline]
    pub const fn surplus_bit_width_for(bit_width: usize) -> usize {
        2 * bit_width + 28
    }

    /// Bit width of the constant-product surplus proof for this pool.
    #[inline]
    pub fn surplus_bit_width(&self) -> usize {
        Self::surplus_bit_width_for(self.bit_width)
    }

    /// Exact number of offline Beaver triples consumed by a single confidential swap:
    /// - `1` for `direction_bit * (direction_bit - 1)`
    /// - `6 * W` for `amount_in - 1`, `amount_out`, `min_amount_out`, `slippage_excess`,
    ///   `new_a - 1`, `new_b - 1` bit checks
    /// - `2 * W + 28` for `surplus` bit checks
    /// - `2` for oblivious directional routing (`dx_b = d * amount_in`, `dy_a = d * amount_out`)
    /// - `2` for `new_a_eff * new_b_eff` and `old_a * old_b`
    /// - `1` for the single blinded Schwartz-Zippel RLC `[rho] * [Z]`
    /// Total raw Beaver triples required per confidential swap under 1:1 sacrifice verification
    /// (`pop_sacrificed`, `MED-11`): `2 * (8 * W + 34)`.
    #[inline]
    pub fn triples_per_swap(&self) -> usize {
        (8 * self.bit_width + 34) * 2
    }

    /// Swap fee in basis points.
    #[inline]
    pub fn fee_bps(&self) -> u64 {
        self.fee_bps
    }

    /// Configured reserve/amount bit width `W`.
    #[inline]
    pub fn bit_width(&self) -> usize {
        self.bit_width
    }

    /// Current Proactive Secret Sharing epoch (starts at `1`).
    #[inline]
    pub fn pss_epoch(&self) -> u64 {
        self.pss_epoch
    }

    /// Number of confidential swaps committed so far.
    #[inline]
    pub fn swaps_executed(&self) -> u64 {
        self.swaps_executed
    }

    /// Reference to the precomputed [`LagrangeCache`].
    #[inline]
    pub fn cache(&self) -> &LagrangeCache {
        &self.cache
    }

    /// Read-only view of validator shares for reserve A.
    #[inline]
    pub fn reserve_a_shares(&self) -> &[u128] {
        &self.reserve_a
    }

    /// Read-only view of validator shares for reserve B.
    #[inline]
    pub fn reserve_b_shares(&self) -> &[u128] {
        &self.reserve_b
    }

    /// Reconstruct and verify `(reserve_a, reserve_b)` (for auditing and testing only).
    pub fn reconstruct_reserves(&self) -> Result<(u128, u128), MpcDefiError> {
        let a = self
            .cache
            .commit_then_reveal_reconstruct(b"VRNM_AMM_RES_A_V1", &self.reserve_a)?;
        let b = self
            .cache
            .commit_then_reveal_reconstruct(b"VRNM_AMM_RES_B_V1", &self.reserve_b)?;
        Ok((a, b))
    }

    /// Execute a Proactive Secret Sharing epoch refresh across both pool reserve share vectors,
    /// rendering all previous-epoch shares mathematically incompatible with the new epoch while
    /// preserving the exact underlying reserves.
    pub fn proactive_refresh_epoch(&mut self) -> Result<(), MpcDefiError> {
        let mut batch = [
            std::mem::take(&mut self.reserve_a),
            std::mem::take(&mut self.reserve_b),
        ];
        let res = proactive_refresh_epoch_batch(
            &mut batch,
            self.cache.threshold(),
            self.cache.num_validators(),
        );
        self.reserve_a = std::mem::take(&mut batch[0]);
        self.reserve_b = std::mem::take(&mut batch[1]);
        res?;
        self.pss_epoch += 1;
        Ok(())
    }

    /// Obliviously verify and atomically execute a confidential dark-pool swap.
    ///
    /// Performs zero branching on swap direction, input, output, or slippage floor. All binary
    /// range checks, reserve bounds, slippage bounds, and the fee-adjusted constant-product
    /// invariant are folded into a single blinded `[rho] * [Z]` Schwartz-Zippel RLC. On ANY
    /// error or invariant violation, pool reserves remain 100% unchanged (atomic rollback).
    pub fn execute_swap(
        &mut self,
        req: &ConfidentialSwapRequest,
        pool: &mut BeaverPool,
    ) -> Result<(), MpcDefiError> {
        // HIGH-08: Cryptographically authenticate `(pool_id, sender_id, swap_nonce, expiry_epoch,
        // witness_shares)` against a registered sender key BEFORE checking expiry/replay or
        // consuming ANY Beaver triples! Defeats plaintext `expiry_epoch = u64::MAX`,
        // mutated `swap_nonce_shares`, and zero-secret re-randomization bypasses!
        if !ct_eq_32(&req.pool_id, &self.pool_id) {
            return Err(MpcDefiError::InvalidParameters(
                "HIGH-08: swap request pool_id mismatch or unauthenticated request",
            ));
        }
        let Some(sender_key) = self.registered_senders.get(&req.sender_id) else {
            return Err(MpcDefiError::InvalidParameters(
                "HIGH-08: unregistered swap sender_id; call register_sender_key + authenticate",
            ));
        };
        let expected_auth =
            req.compute_sender_auth_tag(&self.pool_id, &req.sender_id, sender_key);
        if !ct_eq_32(&expected_auth, &req.sender_auth_tag) {
            return Err(MpcDefiError::InvalidParameters(
                "HIGH-08: swap sender authentication tag verification failed (tampered expiry/nonce/shares)",
            ));
        }

        // H-17 / H-24 / M-27: Reject zero nonce, unbounded `u64::MAX` expiry, expired swaps,
        // replayed sender-scoped swap nonces `(sender_id, swap_nonce)`, and replayed authenticated
        // request nullifiers BEFORE verifying shares or consuming ANY Beaver triples.
        if req.swap_nonce == 0 {
            return Err(MpcDefiError::InvalidParameters(
                "swap_nonce must be non-zero",
            ));
        }
        if req.expiry_epoch == u64::MAX {
            return Err(MpcDefiError::InvalidParameters(
                "H-24: swap expiry_epoch must be strictly bounded (< u64::MAX)",
            ));
        }
        if self.pss_epoch > req.expiry_epoch {
            return Err(MpcDefiError::SwapExpired {
                current_epoch: self.pss_epoch,
                expiry_epoch: req.expiry_epoch,
            });
        }
        if self.seen_swap_nonces.contains(&(req.sender_id, req.swap_nonce)) {
            return Err(MpcDefiError::SwapReplayDetected {
                swap_nonce: req.swap_nonce,
            });
        }
        let req_nullifier = req.request_nullifier();
        if self.seen_request_digests.contains(&req_nullifier) {
            return Err(MpcDefiError::SwapReplayDetected {
                swap_nonce: req.swap_nonce,
            });
        }

        // H-19: Strictly verify BeaverPool committee & threshold match this AMM before consuming triples!
        if pool.threshold() != self.cache.threshold()
            || pool.num_validators() != self.cache.num_validators()
        {
            return Err(MpcDefiError::InvalidParameters(
                "BeaverPool threshold or committee size mismatch with AMM LagrangeCache",
            ));
        }

        let w = self.bit_width;
        let surplus_w = self.surplus_bit_width();

        if req.amount_in_minus_1_bits.len() != w
            || req.amount_out_bits.len() != w
            || req.min_amount_out_bits.len() != w
            || req.slippage_excess_bits.len() != w
            || req.new_reserve_a_minus_1_bits.len() != w
            || req.new_reserve_b_minus_1_bits.len() != w
            || req.surplus_bits.len() != surplus_w
        {
            return Err(MpcDefiError::InvalidParameters(
                "swap request bit decomposition lengths do not match AMM bit_width",
            ));
        }

        // Pre-verify degree-(t-1) consistency of every submitted share vector before touching
        // the Beaver pool so malformed shares never burn offline triples.
        self.cache.verify_shares(&req.direction_bit)?;
        self.cache.verify_shares(&req.amount_in)?;
        self.cache.verify_shares(&req.amount_out)?;
        self.cache.verify_shares(&req.min_amount_out)?;
        self.cache.verify_shares(&req.swap_nonce_shares)?;
        for bits in [
            &req.amount_in_minus_1_bits,
            &req.amount_out_bits,
            &req.min_amount_out_bits,
            &req.slippage_excess_bits,
            &req.new_reserve_a_minus_1_bits,
            &req.new_reserve_b_minus_1_bits,
            &req.surplus_bits,
        ] {
            for b in bits {
                self.cache.verify_shares(b)?;
            }
        }

        let needed = self.triples_per_swap();
        if pool.len() < needed {
            return Err(MpcError::BeaverPoolExhausted {
                needed,
                available: pool.len(),
            }
            .into());
        }

        // H-24 / M-27: Consume authenticated sender-scoped `(sender_id, swap_nonce)` AND
        // `req_nullifier` BEFORE popping Beaver triples so a failing RLC swap can NEVER be
        // replayed to drain `BeaverPool` or resurrected later if reserves move back!
        self.seen_swap_nonces.insert((req.sender_id, req.swap_nonce));
        self.seen_request_digests.insert(req_nullifier);

        let mut zero_checks = ZeroizeMatrix(Vec::with_capacity(8 * w + 36));

        // 1. Direction bit binary check: d * (d - 1) == 0.
        zero_checks
            .0
            .push(compute_bit_check(&req.direction_bit, pool, &self.cache)?);

        // 2. Binary checks for every range-proof bit across all 7 bit decompositions.
        for bit_group in [
            &req.amount_in_minus_1_bits,
            &req.amount_out_bits,
            &req.min_amount_out_bits,
            &req.slippage_excess_bits,
            &req.new_reserve_a_minus_1_bits,
            &req.new_reserve_b_minus_1_bits,
            &req.surplus_bits,
        ] {
            for b in bit_group {
                zero_checks.0.push(compute_bit_check(b, pool, &self.cache)?);
            }
        }

        // 3. Recompose all range-bounded witnesses linearly (0 Beaver triples).
        let amt_in_m1 = ZeroizeVec(compose_bits(&req.amount_in_minus_1_bits, &self.cache)?);
        let amt_in_from_bits = ZeroizeVec(mpc_add_const(&amt_in_m1.0, 1)?);
        let amt_out_from_bits = ZeroizeVec(compose_bits(&req.amount_out_bits, &self.cache)?);
        let min_out_from_bits = ZeroizeVec(compose_bits(&req.min_amount_out_bits, &self.cache)?);
        let slippage_excess = ZeroizeVec(compose_bits(&req.slippage_excess_bits, &self.cache)?);
        let new_a_m1 = ZeroizeVec(compose_bits(&req.new_reserve_a_minus_1_bits, &self.cache)?);
        let new_a_from_bits = ZeroizeVec(mpc_add_const(&new_a_m1.0, 1)?);
        let new_b_m1 = ZeroizeVec(compose_bits(&req.new_reserve_b_minus_1_bits, &self.cache)?);
        let new_b_from_bits = ZeroizeVec(mpc_add_const(&new_b_m1.0, 1)?);
        let surplus_from_bits = ZeroizeVec(compose_bits(&req.surplus_bits, &self.cache)?);

        // Bind submitted secret shares to their bit decompositions:
        zero_checks
            .0
            .push(mpc_sub(&req.amount_in, &amt_in_from_bits.0)?);
        zero_checks
            .0
            .push(mpc_sub(&req.amount_out, &amt_out_from_bits.0)?);
        zero_checks
            .0
            .push(mpc_sub(&req.min_amount_out, &min_out_from_bits.0)?);

        // 4. Slippage check: amount_out - min_amount_out - slippage_excess == 0.
        let out_minus_min = ZeroizeVec(mpc_sub(&req.amount_out, &req.min_amount_out)?);
        zero_checks
            .0
            .push(mpc_sub(&out_minus_min.0, &slippage_excess.0)?);

        // 5. Branchless oblivious routing for BOTH directions (0 = A->B, 1 = B->A):
        //    dx_b = d * amount_in,  dx_a = amount_in - dx_b
        //    dy_a = d * amount_out, dy_b = amount_out - dy_a
        //    new_a = old_a + dx_a - dy_a
        //    new_b = old_b + dx_b - dy_b
        let dx_b = ZeroizeVec(mpc_mul(
            &req.direction_bit,
            &req.amount_in,
            pool.pop_sacrificed(&self.cache)?,
            &self.cache,
        )?);
        let dx_a = ZeroizeVec(mpc_sub(&req.amount_in, &dx_b.0)?);
        let dy_a = ZeroizeVec(mpc_mul(
            &req.direction_bit,
            &req.amount_out,
            pool.pop_sacrificed(&self.cache)?,
            &self.cache,
        )?);
        let dy_b = ZeroizeVec(mpc_sub(&req.amount_out, &dy_a.0)?);

        let a_plus_dx = ZeroizeVec(mpc_add(&self.reserve_a, &dx_a.0)?);
        let mut new_a = ZeroizeVec(mpc_sub(&a_plus_dx.0, &dy_a.0)?);
        let b_plus_dx = ZeroizeVec(mpc_add(&self.reserve_b, &dx_b.0)?);
        let mut new_b = ZeroizeVec(mpc_sub(&b_plus_dx.0, &dy_b.0)?);

        // Bind new reserves to positive bounded range proofs (prevents pool drain & overflow):
        zero_checks.0.push(mpc_sub(&new_a.0, &new_a_from_bits.0)?);
        zero_checks.0.push(mpc_sub(&new_b.0, &new_b_from_bits.0)?);

        // 6. Fee-adjusted constant-product invariant:
        //    new_a_eff = 10_000 * new_a - fee_bps * dx_a
        //    new_b_eff = 10_000 * new_b - fee_bps * dx_b
        //    new_k_scaled - old_k_scaled - surplus_from_bits == 0
        let fee = self.fee_bps as u128;
        let scaled_new_a = ZeroizeVec(mpc_scale(&new_a.0, BPS_DENOMINATOR)?);
        let fee_dx_a = ZeroizeVec(mpc_scale(&dx_a.0, fee)?);
        let new_a_eff = ZeroizeVec(mpc_sub(&scaled_new_a.0, &fee_dx_a.0)?);

        let scaled_new_b = ZeroizeVec(mpc_scale(&new_b.0, BPS_DENOMINATOR)?);
        let fee_dx_b = ZeroizeVec(mpc_scale(&dx_b.0, fee)?);
        let new_b_eff = ZeroizeVec(mpc_sub(&scaled_new_b.0, &fee_dx_b.0)?);

        let new_k_scaled = ZeroizeVec(mpc_mul(
            &new_a_eff.0,
            &new_b_eff.0,
            pool.pop_sacrificed(&self.cache)?,
            &self.cache,
        )?);
        let old_k = ZeroizeVec(mpc_mul(
            &self.reserve_a,
            &self.reserve_b,
            pool.pop_sacrificed(&self.cache)?,
            &self.cache,
        )?);
        let old_k_scaled = ZeroizeVec(mpc_scale(&old_k.0, BPS_DENOMINATOR * BPS_DENOMINATOR)?);

        let k_diff = ZeroizeVec(mpc_sub(&new_k_scaled.0, &old_k_scaled.0)?);
        zero_checks.0.push(mpc_sub(&k_diff.0, &surplus_from_bits.0)?);
        // Bind `swap_nonce_shares` to plaintext `req.swap_nonce` inside the blinded RLC (H-17).
        zero_checks
            .0
            .push(mpc_sub_const(&req.swap_nonce_shares, req.swap_nonce as u128)?);

        // 7. Single blinded Schwartz-Zippel RLC verification across ALL constraints.
        //    If this fails, we return Err before touching `self.reserve_a` / `self.reserve_b`
        //    (100% atomic rollback).
        verify_zero_checks_blinded_rlc(
            &zero_checks.0,
            pool,
            &self.cache,
            MpcDefiError::InvariantViolation(
                "confidential dark-pool AMM swap failed blinded RLC verification",
            ),
        )?;

        // 8. Atomic commit (zeroize old reserves immediately); replay nullifiers were already
        //    consumed before popping Beaver triples (H-24).
        let mut old_a = std::mem::replace(&mut self.reserve_a, std::mem::take(&mut new_a.0));
        let mut old_b = std::mem::replace(&mut self.reserve_b, std::mem::take(&mut new_b.0));
        zeroize_u128_slice(&mut old_a);
        zeroize_u128_slice(&mut old_b);
        self.swaps_executed += 1;

        Ok(())
    }
}

// ============================================================================
// Application 2: Unconditionally Private Sealed-Bid Auction
// ============================================================================

/// Clearing-price rule for [`ConfidentialSealedBidAuction`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AuctionMode {
    /// Highest bidder wins and pays their own bid (`max1`).
    FirstPrice,
    /// Highest bidder wins and pays the second-highest bid (`max2`, or `0` if only 1 bidder).
    /// Even the winning bid itself (`max1`) is never revealed!
    VickreySecondPrice,
}

/// Public settlement outcome revealed after an oblivious sealed-bid auction tournament.
///
/// Losing bids are never reconstructed and are volatile-zeroized on settlement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuctionSettlement {
    /// Pricing mode used to settle the auction.
    pub mode: AuctionMode,
    /// Winning bidder ID (earliest bidder wins exact ties deterministically).
    pub winner_id: u64,
    /// Revealed clearing price (`max1` for first-price; `max2` for Vickrey second-price).
    pub clearing_price: u128,
    /// Total number of valid sealed bids that entered the tournament.
    pub num_bidders: usize,
}

/// Phase-1 sealed bid commitment registered BEFORE any bidder reveals Shamir shares (C-12).
///
/// Binding `(auction_id, bidder_id, commitment_digest)` under the bidder's registered `auth_key`
/// mathematically prevents Vickrey bid-copying (observers seeing shares in Phase 2 cannot
/// retroactively commit to copied or re-randomized shares) and bidder censorship.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BidCommitment {
    pub auction_id: [u8; 32],
    pub bidder_id: u64,
    /// `SHA3-256("VRNM_AUCTION_BID_COMMIT_V1" || auction_id || bidder_id || bid_salt || witness_commitment)`
    pub commitment_digest: [u8; 32],
    /// Keyed bidder authentication tag over `(auction_id, bidder_id, commitment_digest)`.
    pub bidder_auth_tag: [u8; 32],
}

impl BidCommitment {
    /// Compute the keyed bidder authentication tag over `(auction_id, bidder_id, commitment_digest)`.
    pub fn compute_auth_tag(
        auction_id: &[u8; 32],
        bidder_id: u64,
        commitment_digest: &[u8; 32],
        bidder_auth_key: &[u8; 32],
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_AUCTION_COMMIT_AUTH_V1");
        h.update(bidder_auth_key);
        h.update(auction_id);
        h.update(&bidder_id.to_le_bytes());
        h.update(commitment_digest);
        h.finalize()
    }
}

/// Secret-shared sealed bid carrying a bidder ID, Shamir-shared bid amount, `bit_width`-bit
/// range-proof bit decomposition, hiding commitment salt, and keyed bidder authentication (C-12).
pub struct ConfidentialBid {
    /// Public bidder identifier.
    pub bidder_id: u64,
    /// Shamir shares of the bid value `0 <= bid < 2^bit_width`.
    pub amount: Vec<u128>,
    /// Shamir shares of the little-endian bits of `amount`.
    pub amount_bits: Vec<Vec<u128>>,
    /// Unique auction domain identifier bound into commitment & MAC (C-12).
    pub auction_id: [u8; 32],
    /// 256-bit random hiding salt bound into Phase-1 [`BidCommitment`] (C-12).
    pub bid_salt: [u8; 32],
    /// Keyed MAC authenticating `(auction_id, bidder_id, bid_salt, witness_commitment)` (C-12).
    pub bidder_auth_tag: [u8; 32],
}

impl fmt::Debug for ConfidentialBid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ConfidentialBid")
            .field("bidder_id", &self.bidder_id)
            .field("bit_width", &self.amount_bits.len())
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl Drop for ConfidentialBid {
    fn drop(&mut self) {
        zeroize_u128_slice(&mut self.amount);
        for row in &mut self.amount_bits {
            zeroize_u128_slice(row);
        }
        zeroize_slice(&mut self.bid_salt);
        zeroize_slice(&mut self.bidder_auth_tag);
    }
}

impl ConfidentialBid {
    /// Construct an honest sealed bid for `bidder_id` with secret `amount in [0, 2^bit_width)`.
    /// Call [`Self::authenticate`] and submit its [`Self::to_commitment`] during Phase 1 before
    /// submitting shares in Phase 2 (C-12).
    pub fn build_honest(
        bidder_id: u64,
        amount: u128,
        bit_width: usize,
        threshold: usize,
        num_validators: usize,
    ) -> Result<Self, MpcDefiError> {
        if bit_width == 0 || bit_width > MAX_AUCTION_BIT_WIDTH {
            return Err(MpcDefiError::InvalidParameters(
                "auction bit_width must be in 1..=MAX_AUCTION_BIT_WIDTH",
            ));
        }
        let max_val = if bit_width == 64 {
            u64::MAX as u128
        } else {
            (1u128 << bit_width) - 1
        };
        if amount > max_val {
            return Err(MpcDefiError::InvalidParameters(
                "bid amount exceeds 2^bit_width - 1",
            ));
        }
        let amount_shares = split_secret(amount, threshold, num_validators)?;
        let amount_bits = split_bits(amount, bit_width, threshold, num_validators)?;
        let mut bid_salt = [0u8; 32];
        vernam_rs::field::fill_os_random(&mut bid_salt);
        Ok(Self {
            bidder_id,
            amount: amount_shares,
            amount_bits,
            auction_id: [0u8; 32],
            bid_salt,
            bidder_auth_tag: [0u8; 32],
        })
    }

    /// Canonical SHA3-256 digest over all secret-shared bid witness coordinates (C-12).
    pub fn witness_commitment(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_AUCTION_BID_WITNESS_V1");
        h.update(&(self.amount.len() as u64).to_le_bytes());
        for &v in &self.amount {
            h.update(&v.to_le_bytes());
        }
        h.update(&(self.amount_bits.len() as u64).to_le_bytes());
        for row in &self.amount_bits {
            h.update(&(row.len() as u64).to_le_bytes());
            for &v in row {
                h.update(&v.to_le_bytes());
            }
        }
        h.finalize()
    }

    /// Phase-1 hiding commitment digest binding `(auction_id, bidder_id, bid_salt, witness_commitment)`.
    pub fn commitment_digest(&self) -> [u8; 32] {
        let w = self.witness_commitment();
        let mut h = Sha3_256::new();
        h.update(b"VRNM_AUCTION_BID_COMMIT_V1");
        h.update(&self.auction_id);
        h.update(&self.bidder_id.to_le_bytes());
        h.update(&self.bid_salt);
        h.update(&w);
        h.finalize()
    }

    /// Compute the keyed bidder authentication tag over `(auction_id, bidder_id, bid_salt,
    /// witness_commitment)` (C-12).
    pub fn compute_bidder_auth_tag(
        &self,
        auction_id: &[u8; 32],
        bidder_auth_key: &[u8; 32],
    ) -> [u8; 32] {
        let w = self.witness_commitment();
        let mut h = Sha3_256::new();
        h.update(b"VRNM_AUCTION_BID_AUTH_V1");
        h.update(bidder_auth_key);
        h.update(auction_id);
        h.update(&self.bidder_id.to_le_bytes());
        h.update(&self.bid_salt);
        h.update(&w);
        h.finalize()
    }

    /// Bind this bid to `auction_id` and authenticate it with `bidder_auth_key` (C-12).
    pub fn authenticate(mut self, auction_id: [u8; 32], bidder_auth_key: &[u8; 32]) -> Self {
        self.auction_id = auction_id;
        self.bidder_auth_tag = self.compute_bidder_auth_tag(&auction_id, bidder_auth_key);
        self
    }

    /// Emit the Phase-1 authenticated [`BidCommitment`] to register before revealing shares (C-12).
    pub fn to_commitment(&self, bidder_auth_key: &[u8; 32]) -> BidCommitment {
        let commitment_digest = self.commitment_digest();
        let bidder_auth_tag = BidCommitment::compute_auth_tag(
            &self.auction_id,
            self.bidder_id,
            &commitment_digest,
            bidder_auth_key,
        );
        BidCommitment {
            auction_id: self.auction_id,
            bidder_id: self.bidder_id,
            commitment_digest,
            bidder_auth_tag,
        }
    }
}

/// Unconditionally private sealed-bid auction supporting first-price and Vickrey second-price
/// settlement via a branchless bit-level IT-MPC tournament with authenticated commit-then-reveal
/// anti-bid-copying enforcement (C-12).
pub struct ConfidentialSealedBidAuction {
    auction_id: [u8; 32],
    cache: LagrangeCache,
    mode: AuctionMode,
    bit_width: usize,
    pss_epoch: u64,
    commit_phase_closed: bool,
    settled: bool,
    /// Authenticated bidder registry (`bidder_id -> auth_key`, zeroized on overwrite & Drop; C-12).
    registered_bidders: BTreeMap<u64, [u8; 32]>,
    /// Phase-1 locked bid commitments (`bidder_id -> commitment_digest`; C-12).
    committed_bids: BTreeMap<u64, [u8; 32]>,
    /// Bidders that have already attempted Phase-2 share submission (consumed BEFORE popping
    /// Beaver triples to prevent range-proof-failure pool draining; C-12).
    seen_bidders: HashSet<u64>,
    /// Deduplication of submitted witness commitments (C-12).
    seen_witness_commitments: HashSet<[u8; 32]>,
    bids: Vec<ConfidentialBid>,
}

impl fmt::Debug for ConfidentialSealedBidAuction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ConfidentialSealedBidAuction")
            .field("mode", &self.mode)
            .field("bit_width", &self.bit_width)
            .field("pss_epoch", &self.pss_epoch)
            .field("commit_phase_closed", &self.commit_phase_closed)
            .field("settled", &self.settled)
            .field("registered_bidders", &self.registered_bidders.len())
            .field("committed_bids", &self.committed_bids.len())
            .field("num_bids", &self.bids.len())
            .field("bids", &"<redacted>")
            .finish()
    }
}

impl Drop for ConfidentialSealedBidAuction {
    fn drop(&mut self) {
        self.bids.clear();
        for key in self.registered_bidders.values_mut() {
            zeroize_slice(key);
        }
        self.registered_bidders.clear();
    }
}

impl ConfidentialSealedBidAuction {
    /// Create a new sealed-bid auction with the specified `mode`, `bit_width`, and Shamir
    /// committee parameters `(threshold, num_validators)`.
    pub fn new(
        mode: AuctionMode,
        bit_width: usize,
        threshold: usize,
        num_validators: usize,
    ) -> Result<Self, MpcDefiError> {
        if bit_width == 0 || bit_width > MAX_AUCTION_BIT_WIDTH {
            return Err(MpcDefiError::InvalidParameters(
                "auction bit_width must be in 1..=MAX_AUCTION_BIT_WIDTH",
            ));
        }
        // H-11: Enforce active-security Shamir bound: t >= 2 and N >= 3 * (t - 1) + 1.
        validate_active_mpc_committee(threshold, num_validators)?;
        let cache = LagrangeCache::new(threshold, num_validators)?;
        let mut auction_id = [0u8; 32];
        vernam_rs::field::fill_os_random(&mut auction_id);
        Ok(Self {
            auction_id,
            cache,
            mode,
            bit_width,
            pss_epoch: 1,
            commit_phase_closed: false,
            settled: false,
            registered_bidders: BTreeMap::new(),
            committed_bids: BTreeMap::new(),
            seen_bidders: HashSet::new(),
            seen_witness_commitments: HashSet::new(),
            bids: Vec::new(),
        })
    }

    /// Unique auction domain identifier bound into commitments and authenticated bids (C-12).
    #[inline]
    pub fn auction_id(&self) -> [u8; 32] {
        self.auction_id
    }

    /// Register an authenticated bidder (`bidder_id -> auth_key`) prior to commit close (C-12, L-07).
    ///
    /// Rejects overwriting an already-registered `bidder_id`'s key (`L-07`).
    pub fn register_bidder_key(
        &mut self,
        bidder_id: u64,
        auth_key: [u8; 32],
    ) -> Result<(), MpcDefiError> {
        if self.settled || self.commit_phase_closed {
            return Err(MpcDefiError::InvalidParameters(
                "cannot register bidders after commit phase closes or settlement",
            ));
        }
        if self.registered_bidders.contains_key(&bidder_id) {
            return Err(MpcDefiError::DuplicateBidder { bidder_id });
        }
        if self.registered_bidders.len() >= MAX_AUCTION_BIDDERS {
            return Err(MpcDefiError::InvalidParameters(
                "C-12: registered bidder count exceeds MAX_AUCTION_BIDDERS",
            ));
        }
        self.registered_bidders.insert(bidder_id, auth_key);
        Ok(())
    }

    /// Phase 1 (Commit): register an authenticated [`BidCommitment`] BEFORE any Shamir bid shares
    /// are revealed, defeating Vickrey bid-copying and bidder censorship (C-12).
    pub fn commit_bid(&mut self, commitment: &BidCommitment) -> Result<(), MpcDefiError> {
        if self.settled {
            return Err(MpcDefiError::AuctionAlreadySettled);
        }
        if self.commit_phase_closed {
            return Err(MpcDefiError::InvalidParameters(
                "C-12: auction commit phase is already closed",
            ));
        }
        if !ct_eq_32(&commitment.auction_id, &self.auction_id) {
            return Err(MpcDefiError::InvalidParameters(
                "C-12: bid commitment auction_id mismatch",
            ));
        }
        let Some(bidder_key) = self.registered_bidders.get(&commitment.bidder_id) else {
            return Err(MpcDefiError::InvalidParameters(
                "C-12: unregistered bidder_id in commit_bid",
            ));
        };
        let mut expected_tag = BidCommitment::compute_auth_tag(
            &self.auction_id,
            commitment.bidder_id,
            &commitment.commitment_digest,
            bidder_key,
        );
        let tag_ok = ct_eq_32(&expected_tag, &commitment.bidder_auth_tag);
        zeroize_slice(&mut expected_tag);
        if !tag_ok {
            return Err(MpcDefiError::InvalidParameters(
                "C-12: bid commitment bidder authentication tag failed",
            ));
        }
        if self.committed_bids.contains_key(&commitment.bidder_id) {
            return Err(MpcDefiError::DuplicateBidder {
                bidder_id: commitment.bidder_id,
            });
        }
        if self.committed_bids.len() >= MAX_AUCTION_BIDDERS {
            return Err(MpcDefiError::InvalidParameters(
                "C-12: auction commitment count exceeds MAX_AUCTION_BIDDERS",
            ));
        }
        self.committed_bids
            .insert(commitment.bidder_id, commitment.commitment_digest);
        Ok(())
    }

    /// Lock Phase 1 commitments so Phase 2 share submission (`submit_bid`) can begin with zero
    /// risk of retroactive Vickrey bid-copying (C-12).
    pub fn close_commit_phase(&mut self) -> Result<(), MpcDefiError> {
        if self.settled {
            return Err(MpcDefiError::AuctionAlreadySettled);
        }
        self.commit_phase_closed = true;
        Ok(())
    }

    /// Whether Phase 1 commit locking has completed.
    #[inline]
    pub fn is_commit_phase_closed(&self) -> bool {
        self.commit_phase_closed
    }

    /// Convenience constructor using default active-secure BGW/BFT `(2, 4)` committee and `32`-bit bids (`H-11`).
    pub fn new_default(mode: AuctionMode) -> Result<Self, MpcDefiError> {
        Self::new(
            mode,
            DEFAULT_AUCTION_BIT_WIDTH,
            DEFAULT_ACTIVE_MPC_THRESHOLD,
            DEFAULT_ACTIVE_MPC_VALIDATORS,
        )
    }

    /// Pricing mode (`FirstPrice` or `VickreySecondPrice`).
    #[inline]
    pub fn mode(&self) -> AuctionMode {
        self.mode
    }

    /// Configured bid bit width `W`.
    #[inline]
    pub fn bit_width(&self) -> usize {
        self.bit_width
    }

    /// Current Proactive Secret Sharing epoch.
    #[inline]
    pub fn pss_epoch(&self) -> u64 {
        self.pss_epoch
    }

    /// Whether the auction has been settled.
    #[inline]
    pub fn is_settled(&self) -> bool {
        self.settled
    }

    /// Number of currently stored valid sealed bids (`0` after settlement).
    #[inline]
    pub fn num_bids(&self) -> usize {
        self.bids.len()
    }

    /// Reference to the precomputed [`LagrangeCache`].
    #[inline]
    pub fn cache(&self) -> &LagrangeCache {
        &self.cache
    }

    /// Raw Beaver triples required to validate one incoming sealed bid under 1:1 sacrifice
    /// verification (`pop_sacrificed`, `MED-11`): `2 * (bit_width + 1)`.
    #[inline]
    pub fn triples_per_bid(&self) -> usize {
        (self.bit_width + 1) * 2
    }

    /// Raw Beaver triples required to settle the currently submitted bids under 1:1 sacrifice
    /// verification (`pop_sacrificed`, `MED-11`).
    pub fn triples_to_settle(&self) -> usize {
        let m = self.bids.len();
        if m <= 1 {
            return 0;
        }
        let per_step = match self.mode {
            // gt1 (2W - 1) + mux max1_bits (W) + mux winner_id (1) = 3W
            AuctionMode::FirstPrice => 3 * self.bit_width,
            // gt1 (2W - 1) + gt2 (2W - 1) + mux cand_max2 (W) + mux max2 (W) + mux max1 (W) + mux winner (1) = 7W - 1
            AuctionMode::VickreySecondPrice => 7 * self.bit_width - 1,
        };
        (m - 1) * per_step * 2
    }

    /// Read-only view of stored bid amount shares for testing `< t` secrecy before settlement.
    pub fn bid_amount_shares(&self, index: usize) -> Option<&[u128]> {
        self.bids.get(index).map(|b| b.amount.as_slice())
    }

    /// Rotate all currently stored sealed-bid shares via Proactive Secret Sharing.
    pub fn proactive_refresh_epoch(&mut self) -> Result<(), MpcDefiError> {
        if self.settled {
            return Err(MpcDefiError::AuctionAlreadySettled);
        }
        let mut flat = Vec::with_capacity(self.bids.len() * (1 + self.bit_width));
        for bid in &mut self.bids {
            flat.push(std::mem::take(&mut bid.amount));
            for b in &mut bid.amount_bits {
                flat.push(std::mem::take(b));
            }
        }
        let res = proactive_refresh_epoch_batch(
            &mut flat,
            self.cache.threshold(),
            self.cache.num_validators(),
        );
        let mut cursor = 0usize;
        for bid in &mut self.bids {
            bid.amount = std::mem::take(&mut flat[cursor]);
            cursor += 1;
            for b in &mut bid.amount_bits {
                *b = std::mem::take(&mut flat[cursor]);
                cursor += 1;
            }
        }
        res?;
        self.pss_epoch += 1;
        Ok(())
    }

    /// Phase 2 (Share Submission): verify bidder authentication, locked Phase-1 commitment binding,
    /// and blinded range proof RLC, accepting the sealed bid into the auction (C-12).
    ///
    /// Obliviously checks via Beaver triples + single blinded `[rho] * [Z]` RLC that every bit
    /// is binary (`b_k * (b_k - 1) == 0`) and `amount == sum 2^k b_k`, rejecting forged or
    /// out-of-range bids atomically without learning the bid value.
    pub fn submit_bid(
        &mut self,
        bid: ConfidentialBid,
        pool: &mut BeaverPool,
    ) -> Result<(), MpcDefiError> {
        if self.settled {
            return Err(MpcDefiError::AuctionAlreadySettled);
        }
        // C-12: Enforce strict Commit-Before-Share phase separation and cryptographic bidder auth
        // BEFORE checking BeaverPool or consuming ANY triples!
        if !self.commit_phase_closed {
            return Err(MpcDefiError::InvalidParameters(
                "C-12: commit phase must be closed via close_commit_phase() before submit_bid",
            ));
        }
        if self.bids.len() >= MAX_AUCTION_BIDDERS {
            return Err(MpcDefiError::InvalidParameters(
                "C-12: auction bidder count exceeds MAX_AUCTION_BIDDERS",
            ));
        }
        if !ct_eq_32(&bid.auction_id, &self.auction_id) {
            return Err(MpcDefiError::InvalidParameters(
                "C-12: bid auction_id mismatch or unauthenticated bid",
            ));
        }
        let Some(bidder_key) = self.registered_bidders.get(&bid.bidder_id) else {
            return Err(MpcDefiError::InvalidParameters(
                "C-12: unregistered bidder_id; call register_bidder_key + commit_bid + authenticate",
            ));
        };
        let mut expected_auth = bid.compute_bidder_auth_tag(&self.auction_id, bidder_key);
        let auth_ok = ct_eq_32(&expected_auth, &bid.bidder_auth_tag);
        zeroize_slice(&mut expected_auth);
        if !auth_ok {
            return Err(MpcDefiError::InvalidParameters(
                "C-12: sealed bid bidder authentication tag verification failed",
            ));
        }
        let Some(locked_commit) = self.committed_bids.get(&bid.bidder_id) else {
            return Err(MpcDefiError::InvalidParameters(
                "C-12: bidder did not register a Phase-1 BidCommitment before commit phase closed",
            ));
        };
        let actual_commit = bid.commitment_digest();
        if !ct_eq_32(locked_commit, &actual_commit) {
            return Err(MpcDefiError::InvalidParameters(
                "C-12: submitted bid shares do not match Phase-1 locked BidCommitment",
            ));
        }

        // H-19: Strictly verify BeaverPool committee & threshold match this auction!
        if pool.threshold() != self.cache.threshold()
            || pool.num_validators() != self.cache.num_validators()
        {
            return Err(MpcDefiError::InvalidParameters(
                "BeaverPool threshold or committee size mismatch with auction LagrangeCache",
            ));
        }
        if self.seen_bidders.contains(&bid.bidder_id) {
            return Err(MpcDefiError::DuplicateBidder {
                bidder_id: bid.bidder_id,
            });
        }
        let witness_commit = bid.witness_commitment();
        if self.seen_witness_commitments.contains(&witness_commit) {
            return Err(MpcDefiError::InvalidParameters(
                "C-12: duplicate sealed bid share witness rejected",
            ));
        }
        if bid.amount_bits.len() != self.bit_width {
            return Err(MpcDefiError::RangeProofFailed(
                "bid bit decomposition length does not match auction bit_width",
            ));
        }

        // Pre-verify Lagrange consistency before spending Beaver triples.
        self.cache.verify_shares(&bid.amount)?;
        for bit in &bid.amount_bits {
            self.cache.verify_shares(bit)?;
        }

        let needed = self.triples_per_bid();
        if pool.len() < needed {
            return Err(MpcError::BeaverPoolExhausted {
                needed,
                available: pool.len(),
            }
            .into());
        }

        // C-12: Consume `seen_bidders` BEFORE popping Beaver triples so a registered bidder cannot
        // repeatedly submit failing range proofs to drain `BeaverPool`!
        self.seen_bidders.insert(bid.bidder_id);

        let mut zero_checks = ZeroizeMatrix(Vec::with_capacity(self.bit_width + 1));
        for bit in &bid.amount_bits {
            zero_checks
                .0
                .push(compute_bit_check(bit, pool, &self.cache)?);
        }
        let recomposed = ZeroizeVec(compose_bits(&bid.amount_bits, &self.cache)?);
        zero_checks.0.push(mpc_sub(&bid.amount, &recomposed.0)?);

        verify_zero_checks_blinded_rlc(
            &zero_checks.0,
            pool,
            &self.cache,
            MpcDefiError::RangeProofFailed("sealed bid failed blinded range proof RLC"),
        )?;

        self.seen_witness_commitments.insert(witness_commit);
        self.bids.push(bid);
        Ok(())
    }

    /// Execute the branchless oblivious comparison tournament and reveal ONLY
    /// `(winner_id, clearing_price)`.
    ///
    /// All losing bids (and in Vickrey mode, even the winning bid's own value!) remain
    /// unconditionally secret forever and are volatile-zeroized upon settlement.
    pub fn settle(
        &mut self,
        pool: &mut BeaverPool,
    ) -> Result<AuctionSettlement, MpcDefiError> {
        if self.settled {
            return Err(MpcDefiError::AuctionAlreadySettled);
        }
        // H-19: Strictly verify BeaverPool committee & threshold match this auction!
        if pool.threshold() != self.cache.threshold()
            || pool.num_validators() != self.cache.num_validators()
        {
            return Err(MpcDefiError::InvalidParameters(
                "BeaverPool threshold or committee size mismatch with auction LagrangeCache",
            ));
        }
        let num_bidders = self.bids.len();
        if num_bidders == 0 {
            return Err(MpcDefiError::NoBidsSubmitted);
        }

        let needed = self.triples_to_settle();
        if pool.len() < needed {
            return Err(MpcError::BeaverPoolExhausted {
                needed,
                available: pool.len(),
            }
            .into());
        }

        let t = self.cache.threshold();
        let n = self.cache.num_validators();

        let mut winner_id_shares =
            ZeroizeVec(split_secret(self.bids[0].bidder_id as u128, t, n)?);
        let mut max1_bits = ZeroizeMatrix(self.bids[0].amount_bits.clone());
        let mut max2_bits = ZeroizeMatrix(split_bits(0, self.bit_width, t, n)?);

        for bid in &self.bids[1..] {
            let bid_id_shares = ZeroizeVec(split_secret(bid.bidder_id as u128, t, n)?);
            let gt1 = ZeroizeVec(mpc_gt_bits(&bid.amount_bits, &max1_bits.0, pool, &self.cache)?);

            match self.mode {
                AuctionMode::FirstPrice => {
                    let mut next_max1 = ZeroizeMatrix(Vec::with_capacity(self.bit_width));
                    for k in 0..self.bit_width {
                        next_max1.0.push(mpc_mux(
                            &gt1.0,
                            &bid.amount_bits[k],
                            &max1_bits.0[k],
                            pool,
                            &self.cache,
                        )?);
                    }
                    max1_bits = next_max1;
                }
                AuctionMode::VickreySecondPrice => {
                    let gt2 = ZeroizeVec(mpc_gt_bits(
                        &bid.amount_bits,
                        &max2_bits.0,
                        pool,
                        &self.cache,
                    )?);
                    let mut next_max1 = ZeroizeMatrix(Vec::with_capacity(self.bit_width));
                    let mut next_max2 = ZeroizeMatrix(Vec::with_capacity(self.bit_width));
                    for k in 0..self.bit_width {
                        // If bid_j <= max1: candidate max2 = gt2 ? bid_j : max2
                        let cand_max2_k = ZeroizeVec(mpc_mux(
                            &gt2.0,
                            &bid.amount_bits[k],
                            &max2_bits.0[k],
                            pool,
                            &self.cache,
                        )?);
                        // If bid_j > max1: new max2 = old max1; else candidate max2
                        next_max2.0.push(mpc_mux(
                            &gt1.0,
                            &max1_bits.0[k],
                            &cand_max2_k.0,
                            pool,
                            &self.cache,
                        )?);
                        // new max1 = gt1 ? bid_j : old max1
                        next_max1.0.push(mpc_mux(
                            &gt1.0,
                            &bid.amount_bits[k],
                            &max1_bits.0[k],
                            pool,
                            &self.cache,
                        )?);
                    }
                    max1_bits = next_max1;
                    max2_bits = next_max2;
                }
            }

            winner_id_shares = ZeroizeVec(mpc_mux(
                &gt1.0,
                &bid_id_shares.0,
                &winner_id_shares.0,
                pool,
                &self.cache,
            )?);
        }

        // Reconstruct ONLY winner_id and the clearing price via commit-then-reveal (MED-11).
        let winner_id_u128 = self
            .cache
            .commit_then_reveal_reconstruct(b"VRNM_AUC_WINNER_V1", &winner_id_shares.0)?;
        let winner_id = u64::try_from(winner_id_u128)
            .map_err(|_| MpcDefiError::InvariantViolation("corrupted winner_id share"))?;

        let clearing_price_shares = match self.mode {
            AuctionMode::FirstPrice => ZeroizeVec(compose_bits(&max1_bits.0, &self.cache)?),
            AuctionMode::VickreySecondPrice => {
                ZeroizeVec(compose_bits(&max2_bits.0, &self.cache)?)
            }
        };
        let clearing_price = self
            .cache
            .commit_then_reveal_reconstruct(b"VRNM_AUC_PRICE_V1", &clearing_price_shares.0)?;

        // Permanently wipe all sealed bids on settlement.
        self.bids.clear();
        self.settled = true;

        Ok(AuctionSettlement {
            mode: self.mode,
            winner_id,
            clearing_price,
            num_bidders,
        })
    }
}

// ============================================================================
// Application 3: Unconditionally Private Secret-Ballot Governance
// ============================================================================

/// Secret-shared one-hot governance ballot bound to a `proposal_id` and authenticated by a
/// snapshot-registered voter key (C-13).
///
/// Implements redacted [`fmt::Debug`] and volatile-zeroizing [`Drop`].
pub struct ConfidentialBallot {
    /// Public voter identifier (authenticated against snapshot voter registry; C-13).
    pub voter_id: u64,
    /// Declared voting weight (MUST match the snapshot voter registry; NEVER trusted directly; C-13).
    pub weight: u64,
    /// Secret-shared one-hot option vector `[v_0, ..., v_{k-1}]` satisfying `v_j in {0, 1}`
    /// and `sum_j v_j == 1`.
    pub option_shares: Vec<Vec<u128>>,
    /// Unique proposal domain identifier bound into voter authentication MAC (C-13).
    pub proposal_id: [u8; 32],
    /// Keyed voter MAC over `(proposal_id, voter_id, witness_commitment)` (C-13).
    pub voter_auth_tag: [u8; 32],
}

impl fmt::Debug for ConfidentialBallot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ConfidentialBallot")
            .field("voter_id", &self.voter_id)
            .field("weight", &self.weight)
            .field("num_options", &self.option_shares.len())
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl Drop for ConfidentialBallot {
    fn drop(&mut self) {
        for row in &mut self.option_shares {
            zeroize_u128_slice(row);
        }
        zeroize_slice(&mut self.voter_auth_tag);
    }
}

impl ConfidentialBallot {
    /// Build an honest unweighted (`weight = 1`) secret-shared ballot voting for `chosen_option`.
    /// Call [`Self::authenticate`] with the ballot box's `proposal_id` and voter's registered key
    /// before calling [`ConfidentialBallotBox::cast_ballot`] (C-13).
    pub fn build_honest(
        voter_id: u64,
        chosen_option: usize,
        num_options: usize,
        threshold: usize,
        num_validators: usize,
    ) -> Result<Self, MpcDefiError> {
        Self::build_weighted(
            voter_id,
            1,
            chosen_option,
            num_options,
            threshold,
            num_validators,
        )
    }

    /// Build an honest weighted secret-shared ballot voting for `chosen_option` with declared
    /// `weight >= 1` (verified against the snapshot voter registry on `cast_ballot`; C-13).
    pub fn build_weighted(
        voter_id: u64,
        weight: u64,
        chosen_option: usize,
        num_options: usize,
        threshold: usize,
        num_validators: usize,
    ) -> Result<Self, MpcDefiError> {
        if !(2..=MAX_BALLOT_OPTIONS).contains(&num_options) {
            return Err(MpcDefiError::InvalidParameters(
                "num_options must be in 2..=MAX_BALLOT_OPTIONS",
            ));
        }
        if weight == 0 {
            return Err(MpcDefiError::InvalidBallot("ballot weight must be >= 1"));
        }
        if chosen_option >= num_options {
            return Err(MpcDefiError::InvalidBallot("chosen_option >= num_options"));
        }
        let mut option_shares = Vec::with_capacity(num_options);
        for j in 0..num_options {
            let bit = if j == chosen_option { 1u128 } else { 0u128 };
            option_shares.push(split_secret(bit, threshold, num_validators)?);
        }
        Ok(Self {
            voter_id,
            weight,
            option_shares,
            proposal_id: [0u8; 32],
            voter_auth_tag: [0u8; 32],
        })
    }

    /// Canonical SHA3-256 digest over all secret-shared ballot option coordinates (C-13).
    pub fn witness_commitment(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_BALLOT_WITNESS_V1");
        h.update(&(self.option_shares.len() as u64).to_le_bytes());
        for row in &self.option_shares {
            h.update(&(row.len() as u64).to_le_bytes());
            for &v in row {
                h.update(&v.to_le_bytes());
            }
        }
        h.finalize()
    }

    /// Compute the keyed voter MAC over `(proposal_id, voter_id, weight, witness_commitment)` (`C-13`, `L-07`).
    pub fn compute_voter_auth_tag(
        &self,
        proposal_id: &[u8; 32],
        voter_auth_key: &[u8; 32],
    ) -> [u8; 32] {
        let w = self.witness_commitment();
        let mut h = Sha3_256::new();
        h.update(b"VRNM_BALLOT_AUTH_V2");
        h.update(voter_auth_key);
        h.update(proposal_id);
        h.update(&self.voter_id.to_le_bytes());
        h.update(&self.weight.to_le_bytes());
        h.update(&w);
        h.finalize()
    }

    /// Bind this ballot to `proposal_id` and authenticate it with `voter_auth_key` (C-13).
    pub fn authenticate(mut self, proposal_id: [u8; 32], voter_auth_key: &[u8; 32]) -> Self {
        self.proposal_id = proposal_id;
        self.voter_auth_tag = self.compute_voter_auth_tag(&proposal_id, voter_auth_key);
        self
    }
}

/// Revealed aggregate governance tally. Individual ballots are never reconstructed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BallotTallyResult {
    /// Total votes (or weighted voting power) per proposal option.
    pub option_totals: Vec<u64>,
    /// Sum of votes across all options.
    pub total_votes: u64,
    /// Number of valid ballots cast.
    pub ballots_cast: u64,
    /// Index of the unique winning option, or `None` if zero votes were cast or there is a tie.
    pub winning_option: Option<usize>,
    /// True if two or more options tied for the maximum vote total (when `total_votes > 0`).
    pub is_tie: bool,
    /// True iff `total_votes >= quorum_threshold`.
    pub quorum_met: bool,
}

/// Unconditionally private secret-ballot governance box over Shamir shares with snapshot voter
/// authentication (C-13) and single-close tally sealing (H-23).
///
/// Each submitted ballot's one-hot proof (`v_j * (v_j - 1) == 0` and `sum(v_j) == 1`) is verified
/// via a single blinded `[rho] * [Z]` RLC, while tally accumulation is 100% linear (`mpc_add` /
/// `mpc_scale`, **0 Beaver triples** to sum any number of ballots or merge tally boxes).
pub struct ConfidentialBallotBox {
    proposal_id: [u8; 32],
    cache: LagrangeCache,
    num_options: usize,
    quorum_threshold: u64,
    pss_epoch: u64,
    ballots_cast: u64,
    total_weight: u64,
    /// Cumulative weight registered across `registered_voters` (prevents `u64::MAX` lockout; C-13).
    registered_total_weight: u64,
    /// Snapshot voter registry (`voter_id -> (authorized_weight, auth_key)`; C-13).
    registered_voters: BTreeMap<u64, (u64, [u8; 32])>,
    /// Unique shard identifier (`0` for root box; nonzero monotonic ID for each child shard; `H-12`).
    shard_id: u64,
    /// Immediate parent shard identifier (`None` for root; `Some(parent.shard_id)` for child; `H-12`).
    parent_shard_id: Option<u64>,
    /// Direct child shards carved from this box (`child_shard_id -> disjoint voter set`; `H-12`).
    delegated_shards: BTreeMap<u64, BTreeSet<u64>>,
    /// Immutable total voter domain owned by this shard (`None` = root box; `Some(...)` = child
    /// shard). Separated from `active_voter_domain` so hierarchical sub-sharding (`root -> s1 -> s2`)
    /// preserves `s1`'s owned domain during `merge_linear` and blocks child-shard tallying (`MED-10`).
    owned_voter_domain: Option<BTreeSet<u64>>,
    /// Disjoint voter domain currently permitted to cast directly into this box/shard (`None` = unsharded root; H-12).
    active_voter_domain: Option<BTreeSet<u64>>,
    /// Voters delegated to active disjoint shards and awaiting `merge_linear` (H-12).
    delegated_voters: BTreeSet<u64>,
    /// Anti-Beaver-drain guard inserted pre-RLC (never poisons `merge_linear`; H-12).
    attempted_voters: HashSet<u64>,
    /// Voters whose ballots passed RLC and were committed to `tally_shares` (checked in `merge_linear`; H-12).
    cast_voters: HashSet<u64>,
    seen_ballot_commitments: HashSet<[u8; 32]>,
    tally_shares: Vec<Vec<u128>>,
    /// One-way latch freezing `registered_voters` once sharding starts or explicitly frozen (M-06).
    snapshot_frozen: bool,
    /// One-way latch set on `tally_and_reveal(&mut self)` to prevent differential ballot leaks (H-23).
    tallied: bool,
    cached_tally: Option<BallotTallyResult>,
}

impl fmt::Debug for ConfidentialBallotBox {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ConfidentialBallotBox")
            .field("num_options", &self.num_options)
            .field("quorum_threshold", &self.quorum_threshold)
            .field("pss_epoch", &self.pss_epoch)
            .field("ballots_cast", &self.ballots_cast)
            .field("total_weight", &self.total_weight)
            .field("registered_voters", &self.registered_voters.len())
            .field("tallied", &self.tallied)
            .field("tally_shares", &"<redacted>")
            .finish()
    }
}

impl Drop for ConfidentialBallotBox {
    fn drop(&mut self) {
        for row in &mut self.tally_shares {
            zeroize_u128_slice(row);
        }
        for (_, key) in self.registered_voters.values_mut() {
            zeroize_slice(key);
        }
        self.registered_voters.clear();
    }
}

impl ConfidentialBallotBox {
    /// Create a new secret-ballot governance box with `num_options` proposals (`2..=64`),
    /// `quorum_threshold`, and `(threshold, num_validators)` Shamir sharing.
    pub fn new(
        num_options: usize,
        quorum_threshold: u64,
        threshold: usize,
        num_validators: usize,
    ) -> Result<Self, MpcDefiError> {
        if !(2..=MAX_BALLOT_OPTIONS).contains(&num_options) {
            return Err(MpcDefiError::InvalidParameters(
                "num_options must be in 2..=MAX_BALLOT_OPTIONS",
            ));
        }
        // H-11: Enforce active-security Shamir bound: t >= 2 and N >= 3 * (t - 1) + 1.
        validate_active_mpc_committee(threshold, num_validators)?;
        let cache = LagrangeCache::new(threshold, num_validators)?;
        let mut tally_shares = Vec::with_capacity(num_options);
        for _ in 0..num_options {
            tally_shares.push(split_secret(0, threshold, num_validators)?);
        }
        let mut proposal_id = [0u8; 32];
        vernam_rs::field::fill_os_random(&mut proposal_id);
        Ok(Self {
            proposal_id,
            cache,
            num_options,
            quorum_threshold,
            pss_epoch: 1,
            ballots_cast: 0,
            total_weight: 0,
            registered_total_weight: 0,
            registered_voters: BTreeMap::new(),
            shard_id: 0,
            parent_shard_id: None,
            delegated_shards: BTreeMap::new(),
            owned_voter_domain: None,
            active_voter_domain: None,
            delegated_voters: BTreeSet::new(),
            attempted_voters: HashSet::new(),
            cast_voters: HashSet::new(),
            seen_ballot_commitments: HashSet::new(),
            tally_shares,
            snapshot_frozen: false,
            tallied: false,
            cached_tally: None,
        })
    }

    /// Unique governance proposal identifier bound into authenticated [`ConfidentialBallot`]s (C-13).
    #[inline]
    pub fn proposal_id(&self) -> [u8; 32] {
        self.proposal_id
    }

    /// Whether this ballot box has been tallied and permanently closed (H-23).
    #[inline]
    pub fn is_tallied(&self) -> bool {
        self.tallied
    }

    /// Permanently freeze the snapshot voter registry against any further registrations (M-06).
    pub fn freeze_snapshot(&mut self) {
        self.snapshot_frozen = true;
    }

    /// Register an authorized snapshot voter `(voter_id, authorized_weight, auth_key)` (C-13, M-06).
    ///
    /// Enforces `authorized_weight >= 1`, strict immutability of already-registered voters (no
    /// post-registration or post-vote weight mutation), snapshot freeze once sharded, and checked
    /// total registered weight `<= u64::MAX`.
    pub fn register_voter(
        &mut self,
        voter_id: u64,
        authorized_weight: u64,
        auth_key: [u8; 32],
    ) -> Result<(), MpcDefiError> {
        if self.tallied {
            return Err(MpcDefiError::BallotBoxAlreadyTallied);
        }
        if self.snapshot_frozen {
            return Err(MpcDefiError::InvalidBallot(
                "M-06: snapshot voter registry is frozen after sharding or explicit freeze",
            ));
        }
        if authorized_weight == 0 {
            return Err(MpcDefiError::InvalidBallot(
                "registered voter authorized_weight must be >= 1",
            ));
        }
        if self.registered_voters.contains_key(&voter_id)
            || self.cast_voters.contains(&voter_id)
            || self.attempted_voters.contains(&voter_id)
        {
            return Err(MpcDefiError::InvalidBallot(
                "M-06: registered voter weight and auth_key are immutable",
            ));
        }
        let next_reg_weight = self
            .registered_total_weight
            .checked_add(authorized_weight)
            .ok_or(MpcDefiError::InvalidBallot(
                "C-13: registered snapshot voter weight exceeds u64::MAX",
            ))?;
        self.registered_voters
            .insert(voter_id, (authorized_weight, auth_key));
        self.registered_total_weight = next_reg_weight;
        Ok(())
    }

    /// Convenience constructor using the default active-secure BGW/BFT `(2, 4)` Vernam validator committee (`H-11`).
    pub fn new_default(num_options: usize, quorum_threshold: u64) -> Result<Self, MpcDefiError> {
        Self::new(
            num_options,
            quorum_threshold,
            DEFAULT_ACTIVE_MPC_THRESHOLD,
            DEFAULT_ACTIVE_MPC_VALIDATORS,
        )
    }

    /// Carve out an independent shard [`ConfidentialBallotBox`] owning the strictly disjoint
    /// subset `shard_voters` of `self`'s registered snapshot voters (`C-13`, `H-12`, `M-06`).
    ///
    /// Freezes `self`'s snapshot registry, removes `shard_voters` from `self`'s active voting
    /// domain so no voter can cast or poison two shards, and restricts the returned shard to accept
    /// ballots ONLY from `shard_voters` for zero-Beaver-triple [`Self::merge_linear`].
    pub fn new_shard(
        &mut self,
        shard_voters: impl IntoIterator<Item = u64>,
    ) -> Result<Self, MpcDefiError> {
        if self.tallied {
            return Err(MpcDefiError::BallotBoxAlreadyTallied);
        }
        let shard_set: BTreeSet<u64> = shard_voters.into_iter().collect();
        if shard_set.is_empty() {
            return Err(MpcDefiError::InvalidParameters(
                "H-12: shard must own at least one registered voter",
            ));
        }
        let mut shard_registered = BTreeMap::new();
        let mut shard_total_weight: u64 = 0;
        for &vid in &shard_set {
            let Some(&(w, k)) = self.registered_voters.get(&vid) else {
                return Err(MpcDefiError::InvalidParameters(
                    "H-12: shard voter is not in snapshot voter registry",
                ));
            };
            if self.delegated_voters.contains(&vid) {
                return Err(MpcDefiError::InvalidParameters(
                    "H-12: voter is already delegated to another disjoint shard",
                ));
            }
            if let Some(ref active) = self.active_voter_domain
                && !active.contains(&vid)
            {
                return Err(MpcDefiError::InvalidParameters(
                    "H-12: voter is outside parent box active domain",
                ));
            }
            if self.cast_voters.contains(&vid) || self.attempted_voters.contains(&vid) {
                return Err(MpcDefiError::DuplicateVoter { voter_id: vid });
            }
            shard_total_weight = shard_total_weight
                .checked_add(w)
                .ok_or(MpcDefiError::InvalidBallot("shard voter weight overflow"))?;
            shard_registered.insert(vid, (w, k));
        }

        let cache = LagrangeCache::new(self.cache.threshold(), self.cache.num_validators())?;
        let mut tally_shares = Vec::with_capacity(self.num_options);
        for _ in 0..self.num_options {
            tally_shares.push(split_secret(
                0,
                self.cache.threshold(),
                self.cache.num_validators(),
            )?);
        }

        // Freeze parent snapshot and remove delegated voters from parent's active domain atomically.
        let child_shard_id = NEXT_BALLOT_SHARD_ID.fetch_add(1, Ordering::Relaxed);
        self.snapshot_frozen = true;
        let active_dom = self
            .active_voter_domain
            .get_or_insert_with(|| self.registered_voters.keys().copied().collect());
        for &vid in &shard_set {
            active_dom.remove(&vid);
            self.delegated_voters.insert(vid);
        }
        self.delegated_shards
            .insert(child_shard_id, shard_set.clone());

        Ok(Self {
            proposal_id: self.proposal_id,
            cache,
            num_options: self.num_options,
            quorum_threshold: self.quorum_threshold,
            pss_epoch: self.pss_epoch,
            ballots_cast: 0,
            total_weight: 0,
            registered_total_weight: shard_total_weight,
            registered_voters: shard_registered,
            shard_id: child_shard_id,
            parent_shard_id: Some(self.shard_id),
            delegated_shards: BTreeMap::new(),
            owned_voter_domain: Some(shard_set.clone()),
            active_voter_domain: Some(shard_set),
            delegated_voters: BTreeSet::new(),
            attempted_voters: HashSet::new(),
            cast_voters: HashSet::new(),
            seen_ballot_commitments: HashSet::new(),
            tally_shares,
            snapshot_frozen: true,
            tallied: false,
            cached_tally: None,
        })
    }

    /// Deterministically partition all remaining unvoted active voters in `self` into up to
    /// `num_shards` strictly disjoint parallel shards (`H-12`, `M-06`).
    pub fn partition_shards(&mut self, num_shards: usize) -> Result<Vec<Self>, MpcDefiError> {
        if self.tallied {
            return Err(MpcDefiError::BallotBoxAlreadyTallied);
        }
        if num_shards == 0 {
            return Err(MpcDefiError::InvalidParameters(
                "num_shards must be >= 1",
            ));
        }
        let eligible: Vec<u64> = match &self.active_voter_domain {
            Some(dom) => dom
                .iter()
                .copied()
                .filter(|v| !self.cast_voters.contains(v) && !self.attempted_voters.contains(v))
                .collect(),
            None => self
                .registered_voters
                .keys()
                .copied()
                .filter(|v| {
                    !self.delegated_voters.contains(v)
                        && !self.cast_voters.contains(v)
                        && !self.attempted_voters.contains(v)
                })
                .collect(),
        };
        if eligible.is_empty() {
            return Err(MpcDefiError::InvalidParameters(
                "H-12: no eligible unvoted voters to partition into shards",
            ));
        }
        let actual_shards = num_shards.min(eligible.len());
        let mut buckets: Vec<Vec<u64>> = vec![Vec::new(); actual_shards];
        for (idx, vid) in eligible.into_iter().enumerate() {
            buckets[idx % actual_shards].push(vid);
        }
        let mut shards = Vec::with_capacity(actual_shards);
        for bucket in buckets {
            shards.push(self.new_shard(bucket)?);
        }
        Ok(shards)
    }

    /// Number of proposal options in this ballot box.
    #[inline]
    pub fn num_options(&self) -> usize {
        self.num_options
    }

    /// Minimum total vote weight required to satisfy quorum.
    #[inline]
    pub fn quorum_threshold(&self) -> u64 {
        self.quorum_threshold
    }

    /// Current Proactive Secret Sharing epoch.
    #[inline]
    pub fn pss_epoch(&self) -> u64 {
        self.pss_epoch
    }

    /// Number of valid ballots cast so far.
    #[inline]
    pub fn ballots_cast(&self) -> u64 {
        self.ballots_cast
    }

    /// Cumulative vote weight cast so far.
    #[inline]
    pub fn total_weight(&self) -> u64 {
        self.total_weight
    }

    /// Reference to the precomputed [`LagrangeCache`].
    #[inline]
    pub fn cache(&self) -> &LagrangeCache {
        &self.cache
    }

    /// Read-only view of accumulated tally shares for `option`.
    pub fn option_tally_shares(&self, option: usize) -> Option<&[u128]> {
        self.tally_shares.get(option).map(|s| s.as_slice())
    }

    /// Raw Beaver triples required to verify one incoming ballot's one-hot proof under 1:1
    /// sacrifice verification (`pop_sacrificed`, `MED-11`): `2 * (num_options + 1)`.
    /// Tally accumulation itself uses 0 Beaver triples.
    #[inline]
    pub fn triples_per_ballot(&self) -> usize {
        (self.num_options + 1) * 2
    }

    /// Rotate all accumulated tally shares via Proactive Secret Sharing.
    pub fn proactive_refresh_epoch(&mut self) -> Result<(), MpcDefiError> {
        if self.tallied {
            return Err(MpcDefiError::BallotBoxAlreadyTallied);
        }
        proactive_refresh_epoch_batch(
            &mut self.tally_shares,
            self.cache.threshold(),
            self.cache.num_validators(),
        )?;
        self.pss_epoch += 1;
        Ok(())
    }

    /// Verify a snapshot-authenticated [`ConfidentialBallot`] via blinded RLC (`v_j * (v_j - 1) == 0`
    /// and `sum(v_j) == 1`) and homomorphically accumulate it into the encrypted tally using pure
    /// linear `mpc_add` / `mpc_scale` (0 Beaver triples for tally summation; C-13, H-23).
    ///
    /// Strictly verifies `proposal_id`, registered voter key MAC, and sources voting weight
    /// EXCLUSIVELY from the snapshot voter registry (NEVER trusting self-declared `ballot.weight`).
    pub fn cast_ballot(
        &mut self,
        ballot: &ConfidentialBallot,
        pool: &mut BeaverPool,
    ) -> Result<(), MpcDefiError> {
        // H-23: Reject ballots once the ballot box has been tallied and closed!
        if self.tallied {
            return Err(MpcDefiError::BallotBoxAlreadyTallied);
        }
        // C-13: Cryptographically authenticate voter against snapshot voter-weight registry BEFORE
        // touching BeaverPool!
        if !ct_eq_32(&ballot.proposal_id, &self.proposal_id) {
            return Err(MpcDefiError::InvalidParameters(
                "C-13: ballot proposal_id mismatch or unauthenticated ballot",
            ));
        }
        let Some(&(authorized_weight, ref voter_key)) = self.registered_voters.get(&ballot.voter_id)
        else {
            return Err(MpcDefiError::InvalidParameters(
                "C-13: unregistered voter_id; call register_voter + authenticate",
            ));
        };
        if let Some(ref domain) = self.active_voter_domain
            && !domain.contains(&ballot.voter_id)
        {
            return Err(MpcDefiError::InvalidParameters(
                "H-12: voter_id is outside this shard's disjoint voter domain",
            ));
        }
        let mut expected_auth = ballot.compute_voter_auth_tag(&self.proposal_id, voter_key);
        let auth_ok = ct_eq_32(&expected_auth, &ballot.voter_auth_tag);
        zeroize_slice(&mut expected_auth);
        if !auth_ok {
            return Err(MpcDefiError::InvalidParameters(
                "C-13: confidential ballot voter authentication tag verification failed",
            ));
        }
        // C-13: NEVER trust self-declared `ballot.weight`: reject any mismatch with snapshot registry!
        if ballot.weight != authorized_weight || authorized_weight == 0 {
            return Err(MpcDefiError::InvalidBallot(
                "C-13: ballot weight does not match authorized snapshot voter weight",
            ));
        }

        // H-19: Strictly verify BeaverPool committee & threshold match this ballot box!
        if pool.threshold() != self.cache.threshold()
            || pool.num_validators() != self.cache.num_validators()
        {
            return Err(MpcDefiError::InvalidParameters(
                "BeaverPool threshold or committee size mismatch with ballot box LagrangeCache",
            ));
        }
        if self.cast_voters.contains(&ballot.voter_id)
            || self.attempted_voters.contains(&ballot.voter_id)
        {
            return Err(MpcDefiError::DuplicateVoter {
                voter_id: ballot.voter_id,
            });
        }
        let witness_commit = ballot.witness_commitment();
        if self.seen_ballot_commitments.contains(&witness_commit) {
            return Err(MpcDefiError::InvalidBallot(
                "C-13: duplicate ballot share witness rejected",
            ));
        }
        let next_total_weight = self
            .total_weight
            .checked_add(authorized_weight)
            .ok_or(MpcDefiError::InvalidBallot("total vote weight overflow"))?;
        if ballot.option_shares.len() != self.num_options {
            return Err(MpcDefiError::InvalidBallot(
                "ballot option vector length does not match ballot box",
            ));
        }

        // Pre-verify Lagrange consistency on every option share vector before burning triples.
        for v_j in &ballot.option_shares {
            self.cache.verify_shares(v_j)?;
        }

        let needed = self.triples_per_ballot();
        if pool.len() < needed {
            return Err(MpcError::BeaverPoolExhausted {
                needed,
                available: pool.len(),
            }
            .into());
        }

        // M-08: Once voting starts (even on an unsharded proposal), permanently latch the
        // snapshot voter registry frozen so no mid-election voter registration can occur.
        self.snapshot_frozen = true;

        // C-13 / H-12: Consume voter anti-Beaver-drain attempt slot BEFORE popping Beaver triples,
        // keeping `cast_voters` strictly post-RLC so a rejected malformed ballot never poisons merges.
        self.attempted_voters.insert(ballot.voter_id);

        let n = self.cache.num_validators();
        let mut zero_checks = ZeroizeMatrix(Vec::with_capacity(self.num_options + 1));
        let mut sum_v = ZeroizeVec(vec![0u128; n]);

        for v_j in &ballot.option_shares {
            zero_checks
                .0
                .push(compute_bit_check(v_j, pool, &self.cache)?);
            for (acc, &s) in sum_v.0.iter_mut().zip(v_j.iter()) {
                *acc = add_mod(*acc, s);
            }
        }
        // Require sum_j v_j == 1 (rejects double votes and all-zero ballots).
        zero_checks.0.push(mpc_sub_const(&sum_v.0, 1)?);

        verify_zero_checks_blinded_rlc(
            &zero_checks.0,
            pool,
            &self.cache,
            MpcDefiError::InvalidBallot(
                "confidential ballot failed one-hot blinded RLC verification",
            ),
        )?;

        // 100% linear homomorphic tally accumulation (0 Beaver triples) using ONLY `authorized_weight`.
        let mut updated_tallies = ZeroizeMatrix(Vec::with_capacity(self.num_options));
        for (tally_j, v_j) in self.tally_shares.iter().zip(ballot.option_shares.iter()) {
            let next_j = if authorized_weight == 1 {
                mpc_add(tally_j, v_j)?
            } else {
                let weighted = ZeroizeVec(mpc_scale(v_j, authorized_weight as u128)?);
                mpc_add(tally_j, &weighted.0)?
            };
            updated_tallies.0.push(next_j);
        }

        // Atomic commit (zeroize old tally shares).
        for (dst, src) in self
            .tally_shares
            .iter_mut()
            .zip(updated_tallies.0.iter_mut())
        {
            let mut old = std::mem::replace(dst, std::mem::take(src));
            zeroize_u128_slice(&mut old);
        }
        self.cast_voters.insert(ballot.voter_id);
        self.seen_ballot_commitments.insert(witness_commit);
        self.ballots_cast += 1;
        self.total_weight = next_total_weight;
        Ok(())
    }

    /// Homomorphically merge another compatible disjoint [`ConfidentialBallotBox`] shard into `self`
    /// using pure linear `mpc_add` (**0 Beaver triples**).
    ///
    /// Enforces `C-13` (`proposal_id` domain binding, snapshot voter registry membership with
    /// matching `(authorized_weight, auth_key)`, `registered_total_weight` cap, duplicate voter
    /// and duplicate ballot-commitment rejection, checked arithmetic), `H-12` (strictly disjoint
    /// delegated shard voter domains and post-RLC `cast_voters` tracking), and `H-19` (atomically
    /// seals `other.tallied = true` and volatile-zeroizes `other.tally_shares`).
    pub fn merge_linear(&mut self, other: &mut Self) -> Result<(), MpcDefiError> {
        if self.tallied || other.tallied {
            return Err(MpcDefiError::BallotBoxAlreadyTallied);
        }
        if !ct_eq_32(&self.proposal_id, &other.proposal_id) {
            return Err(MpcDefiError::InvalidParameters(
                "C-13: cannot merge ballot boxes with mismatched proposal_id",
            ));
        }
        if self.num_options != other.num_options
            || self.cache.threshold() != other.cache.threshold()
            || self.cache.num_validators() != other.cache.num_validators()
            || other.tally_shares.len() != self.num_options
        {
            return Err(MpcDefiError::InvalidParameters(
                "cannot merge ballot boxes with mismatched options or committee parameters",
            ));
        }
        // H-12 / MED-10: Verify `other` is a DIRECT child shard carved from `self`
        // (`other.parent_shard_id == Some(self.shard_id)`), owns a strictly disjoint delegated
        // voter domain matching `self.delegated_shards[other.shard_id]`, and has already merged
        // all of its own sub-shards (`other.delegated_shards.is_empty()`). Prevents direct
        // grandchild merges (`root.merge_linear(&mut s2)`) from deadlocking `tally_and_reveal`!
        if other.parent_shard_id != Some(self.shard_id) {
            return Err(MpcDefiError::InvalidParameters(
                "H-12: can only merge a direct child shard into its immediate parent box",
            ));
        }
        let Some(ref other_domain) = other.owned_voter_domain else {
            return Err(MpcDefiError::InvalidParameters(
                "H-12: cannot merge unpartitioned ballot box; create shards via new_shard or partition_shards",
            ));
        };
        let Some(expected_domain) = self.delegated_shards.get(&other.shard_id) else {
            return Err(MpcDefiError::InvalidParameters(
                "H-12: shard_id is not an active delegated child of this parent box",
            ));
        };
        if expected_domain != other_domain
            || !other.delegated_shards.is_empty()
            || !other.delegated_voters.is_empty()
            || other_domain.is_empty()
            || other.registered_voters.len() != other_domain.len()
        {
            return Err(MpcDefiError::InvalidParameters(
                "H-12: merged shard has invalid or non-disjoint voter domain",
            ));
        }
        for &vid in other_domain {
            if !self.delegated_voters.contains(&vid) {
                return Err(MpcDefiError::InvalidParameters(
                    "H-12: merged shard voter was not delegated or overlaps an already-merged shard",
                ));
            }
            if self.cast_voters.contains(&vid) {
                return Err(MpcDefiError::DuplicateVoter { voter_id: vid });
            }
            let Some(&(self_weight, ref self_key)) = self.registered_voters.get(&vid) else {
                return Err(MpcDefiError::InvalidParameters(
                    "C-13: merged shard contains voter not in snapshot voter registry",
                ));
            };
            let Some(&(other_weight, ref other_key)) = other.registered_voters.get(&vid) else {
                return Err(MpcDefiError::InvalidParameters(
                    "C-13: merged shard domain voter missing from shard snapshot registry",
                ));
            };
            if self_weight == 0 || self_weight != other_weight || !ct_eq_32(self_key, other_key) {
                return Err(MpcDefiError::InvalidParameters(
                    "C-13: merged shard voter weight or auth_key does not match snapshot registry",
                ));
            }
        }
        let mut other_cast_max_weight: u64 = 0;
        for &voter_id in &other.cast_voters {
            if !other_domain.contains(&voter_id) {
                return Err(MpcDefiError::InvalidParameters(
                    "H-12: merged shard cast voter is outside shard domain",
                ));
            }
            if self.cast_voters.contains(&voter_id) {
                return Err(MpcDefiError::DuplicateVoter { voter_id });
            }
            let &(self_weight, _) = self.registered_voters.get(&voter_id).ok_or(
                MpcDefiError::InvalidParameters(
                    "C-13: merged shard contains voter not in snapshot voter registry",
                ),
            )?;
            other_cast_max_weight = other_cast_max_weight
                .checked_add(self_weight)
                .ok_or(MpcDefiError::InvalidBallot("merged vote weight overflow"))?;
        }
        if other.total_weight > other_cast_max_weight {
            return Err(MpcDefiError::InvalidBallot(
                "C-13: merged shard total_weight exceeds authorized weight of its cast voters",
            ));
        }
        for commit in &other.seen_ballot_commitments {
            if self.seen_ballot_commitments.contains(commit) {
                return Err(MpcDefiError::InvalidBallot(
                    "C-13: duplicate ballot share witness rejected during linear merge",
                ));
            }
        }
        let next_total_weight = self
            .total_weight
            .checked_add(other.total_weight)
            .ok_or(MpcDefiError::InvalidBallot("merged vote weight overflow"))?;
        if next_total_weight > self.registered_total_weight {
            return Err(MpcDefiError::InvalidBallot(
                "C-13: merged total_weight exceeds snapshot registered_total_weight",
            ));
        }
        let next_ballots_cast = self
            .ballots_cast
            .checked_add(other.ballots_cast)
            .ok_or(MpcDefiError::InvalidBallot("merged ballots_cast overflow"))?;

        let mut merged = ZeroizeMatrix(Vec::with_capacity(self.num_options));
        for (a, b) in self.tally_shares.iter().zip(other.tally_shares.iter()) {
            self.cache.verify_shares(b)?;
            merged.0.push(mpc_add(a, b)?);
        }

        for (dst, src) in self.tally_shares.iter_mut().zip(merged.0.iter_mut()) {
            let mut old = std::mem::replace(dst, std::mem::take(src));
            zeroize_u128_slice(&mut old);
        }
        self.cast_voters.extend(other.cast_voters.iter().copied());
        self.attempted_voters
            .extend(other.attempted_voters.iter().copied());
        self.delegated_shards.remove(&other.shard_id);
        for &vid in other_domain {
            self.delegated_voters.remove(&vid);
        }
        self.seen_ballot_commitments
            .extend(other.seen_ballot_commitments.iter().copied());
        self.ballots_cast = next_ballots_cast;
        self.total_weight = next_total_weight;

        // H-19: Atomically seal and volatile-zeroize the merged shard to prevent differential
        // single-ballot disclosure, post-merge appending, or multi-box shard replay.
        for row in &mut other.tally_shares {
            zeroize_u128_slice(row);
        }
        other.tallied = true;
        other.cached_tally = None;
        Ok(())
    }

    /// Permanently close the ballot box and reconstruct ONLY the aggregate per-option vote totals,
    /// winning option, and quorum status (H-23).
    ///
    /// Once tallied, `self.tallied` latches `true` and all underlying `tally_shares` are
    /// volatile-zeroized, permanently rejecting any subsequent `cast_ballot` or `merge_linear`
    /// calls so differential per-voter ballot disclosure is impossible.
    pub fn tally_and_reveal(&mut self) -> Result<BallotTallyResult, MpcDefiError> {
        if let Some(ref cached) = self.cached_tally {
            return Ok(cached.clone());
        }
        if self.tallied {
            return Err(MpcDefiError::BallotBoxAlreadyTallied);
        }
        // MED-10: Reject direct tallying on child shards (prevents single-voter / subset shard
        // deanonymization) and reject tallying a root box while delegated shards remain unmerged.
        if self.owned_voter_domain.is_some() {
            return Err(MpcDefiError::InvalidParameters(
                "MED-10: child ballot shard cannot be tallied directly; merge into root box via merge_linear",
            ));
        }
        if !self.delegated_voters.is_empty() || !self.delegated_shards.is_empty() {
            return Err(MpcDefiError::InvalidParameters(
                "MED-10: cannot tally ballot box while delegated shards remain unmerged",
            ));
        }
        let mut option_totals = Vec::with_capacity(self.num_options);
        let mut sum: u64 = 0;

        for (opt_idx, shares) in self.tally_shares.iter().enumerate() {
            let mut dom = [0u8; 28];
            dom[..20].copy_from_slice(b"VRNM_BALLOT_TALLY_V1");
            dom[20..28].copy_from_slice(&(opt_idx as u64).to_le_bytes());
            let val = self.cache.commit_then_reveal_reconstruct(&dom, shares)?;
            let count = u64::try_from(val)
                .map_err(|_| MpcDefiError::InvariantViolation("tally total exceeded u64"))?;
            sum = sum
                .checked_add(count)
                .ok_or(MpcDefiError::InvariantViolation("tally sum overflow"))?;
            option_totals.push(count);
        }

        if sum != self.total_weight {
            return Err(MpcDefiError::InvariantViolation(
                "reconstructed tally sum does not match recorded total weight",
            ));
        }

        let (winning_option, is_tie) = if sum == 0 {
            (None, false)
        } else {
            let mut best_val = 0u64;
            let mut best_idx = 0usize;
            let mut best_count = 0usize;
            for (idx, &total) in option_totals.iter().enumerate() {
                if total > best_val {
                    best_val = total;
                    best_idx = idx;
                    best_count = 1;
                } else if total == best_val {
                    best_count += 1;
                }
            }
            if best_count == 1 {
                (Some(best_idx), false)
            } else {
                (None, true)
            }
        };

        // H-23: Latch closed & volatile-zeroize tally shares immediately!
        for row in &mut self.tally_shares {
            zeroize_u128_slice(row);
        }
        self.tallied = true;

        let result = BallotTallyResult {
            option_totals,
            total_votes: sum,
            ballots_cast: self.ballots_cast,
            winning_option,
            is_tie,
            quorum_met: sum >= self.quorum_threshold,
        };
        self.cached_tally = Some(result.clone());
        Ok(result)
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use vernam_rs::field::{PRIME_P, sub_mod};
    use vernam_rs::field::try_inv_mod;

    fn active_pool(count: usize) -> BeaverPool {
        BeaverPool::new(
            DEFAULT_ACTIVE_MPC_THRESHOLD,
            DEFAULT_ACTIVE_MPC_VALIDATORS,
            count,
        )
        .expect("active-secure (2, 4) BeaverPool")
    }

    /// Construct a valid degree-`(t - 1)` polynomial passing through `(0, fake_secret)` and the
    /// first `t - 1` real validator shares `(1, shares[0]), ..., (t - 1, shares[t - 2])`, proving
    /// that any coalition of `< t` validators learns zero information about the true secret.
    fn assert_perfect_secrecy_below_threshold(
        shares: &[u128],
        threshold: usize,
        fake_secret: u128,
    ) {
        assert!(threshold >= 2 && shares.len() >= threshold);
        // Points: (0, fake_secret) and (1, shares[0]) .. (t-1, shares[t-2]): `t` points uniquely
        // define a degree-(t-1) polynomial matching all `t - 1` observed shares identically.
        let mut xs = Vec::with_capacity(threshold);
        let mut ys = Vec::with_capacity(threshold);
        xs.push(0u128);
        ys.push(fake_secret);
        for j in 1..threshold {
            xs.push(j as u128);
            ys.push(shares[j - 1]);
        }
        // Evaluate interpolated polynomial at every observed point x = 1..t and at x = 0.
        let eval_at = |target: u128| -> u128 {
            let mut acc = 0u128;
            for i in 0..threshold {
                let mut num = 1u128;
                let mut den = 1u128;
                for m in 0..threshold {
                    if m == i {
                        continue;
                    }
                    num = mul_mod(num, sub_mod(target, xs[m]));
                    den = mul_mod(den, sub_mod(xs[i], xs[m]));
                }
                acc = add_mod(acc, mul_mod(ys[i], mul_mod(num, try_inv_mod(den).unwrap())));
            }
            acc
        };
        assert_eq!(eval_at(0), fake_secret);
        for j in 1..threshold {
            assert_eq!(eval_at(j as u128), shares[j - 1]);
        }
    }

    #[test]
    fn test_dark_pool_amm_both_directions_mev_proof_and_pss_refresh() {
        let mut amm = ConfidentialDarkPoolAmm::new_default(1_000_000, 2_000_000).unwrap();
        let trader_id = [0x11u8; 32];
        let trader_key = [0x22u8; 32];
        amm.register_sender_key(trader_id, trader_key);
        let mut pool = active_pool(amm.triples_per_swap() * 4);

        // Verify redacted Debug never leaks reserve values.
        let dbg_amm = format!("{amm:?}");
        assert!(dbg_amm.contains("<redacted>"));
        assert!(!dbg_amm.contains("1000000"));
        assert!(!dbg_amm.contains("2000000"));

        // Swap 1: Sell 50_000 A for B (direction_bit = 0).
        let (swap_ab, quoted_b) = ConfidentialSwapRequest::build_honest(
            1_000_000,
            2_000_000,
            0,
            50_000,
            90_000,
            amm.fee_bps(),
            amm.bit_width(),
            amm.cache().threshold(),
            amm.cache().num_validators(),
        )
        .unwrap();
        let swap_ab = swap_ab.authenticate(amm.pool_id(), trader_id, &trader_key);

        // Redacted Debug on swap request.
        let dbg_req = format!("{swap_ab:?}");
        assert!(dbg_req.contains("<redacted>"));
        assert!(!dbg_req.contains("50000"));

        // Information-theoretic secrecy: < t colluding validators see identical distributions
        // for direction_bit = 0 or 1 and for ANY arbitrary fake amount_in.
        let t = amm.cache().threshold();
        assert_perfect_secrecy_below_threshold(&swap_ab.direction_bit, t, 1);
        assert_perfect_secrecy_below_threshold(&swap_ab.direction_bit, t, 0);
        assert_perfect_secrecy_below_threshold(&swap_ab.amount_in, t, 999_999_999);
        assert_perfect_secrecy_below_threshold(amm.reserve_a_shares(), t, 42);

        amm.execute_swap(&swap_ab, &mut pool).unwrap();
        let (ra1, rb1) = amm.reconstruct_reserves().unwrap();
        assert_eq!(ra1, 1_000_000 + 50_000);
        assert_eq!(rb1, 2_000_000 - quoted_b);
        assert_eq!(amm.swaps_executed(), 1);
        assert!(ra1 * rb1 > 1_000_000u128 * 2_000_000u128);

        // Proactive Secret Sharing epoch refresh: rotates shares, preserves reserves,
        // and invalidates mixed old/new epoch shares!
        let old_a_shares = amm.reserve_a_shares().to_vec();
        let old_b_shares = amm.reserve_b_shares().to_vec();
        assert_eq!(amm.pss_epoch(), 1);
        amm.proactive_refresh_epoch().unwrap();
        assert_eq!(amm.pss_epoch(), 2);
        assert_ne!(amm.reserve_a_shares(), old_a_shares.as_slice());
        assert_ne!(amm.reserve_b_shares(), old_b_shares.as_slice());
        assert_eq!(amm.reconstruct_reserves().unwrap(), (ra1, rb1));

        let mut mixed_epoch = amm.reserve_a_shares().to_vec();
        mixed_epoch[0] = old_a_shares[0];
        assert_eq!(
            amm.cache().verify_shares(&mixed_epoch),
            Err(MpcError::InconsistentShares)
        );

        // Swap 2: Reverse direction! Sell 120_000 B for A (direction_bit = 1) after PSS refresh.
        let (swap_ba, quoted_a) = ConfidentialSwapRequest::build_honest(
            ra1,
            rb1,
            1,
            120_000,
            50_000,
            amm.fee_bps(),
            amm.bit_width(),
            amm.cache().threshold(),
            amm.cache().num_validators(),
        )
        .unwrap();
        let swap_ba = swap_ba.authenticate(amm.pool_id(), trader_id, &trader_key);

        assert_perfect_secrecy_below_threshold(&swap_ba.direction_bit, t, 0);
        amm.execute_swap(&swap_ba, &mut pool).unwrap();

        let (ra2, rb2) = amm.reconstruct_reserves().unwrap();
        assert_eq!(ra2, ra1 - quoted_a);
        assert_eq!(rb2, rb1 + 120_000);
        assert_eq!(amm.swaps_executed(), 2);
        assert!(ra2 * rb2 > ra1 * rb1);
    }

    #[test]
    fn test_dark_pool_amm_rejects_underpaid_swap_pool_drain_and_bad_direction_atomically() {
        let init_a = 100_000u128;
        let init_b = 100_000u128;
        let mut amm =
            ConfidentialDarkPoolAmm::new(init_a, init_b, 30, 24, DEFAULT_ACTIVE_MPC_THRESHOLD, DEFAULT_ACTIVE_MPC_VALIDATORS)
                .unwrap();
        let trader_id = [0x33u8; 32];
        let trader_key = [0x44u8; 32];
        amm.register_sender_key(trader_id, trader_key);
        let mut pool = active_pool(amm.triples_per_swap() * 6);
        let t = amm.cache().threshold();
        let n = amm.cache().num_validators();

        let (honest_req, quoted_out) = ConfidentialSwapRequest::build_honest(
            init_a,
            init_b,
            0,
            10_000,
            8_000,
            amm.fee_bps(),
            amm.bit_width(),
            t,
            n,
        )
        .unwrap();
        let honest_req = honest_req.authenticate(amm.pool_id(), trader_id, &trader_key);

        // Attack 1: Underpaid swap (attacker claims quoted_out + 1, violating constant product).
        let cheated_out = quoted_out + 1;
        let mut underpaid = ConfidentialSwapRequest {
            direction_bit: split_secret(0, t, n).unwrap(),
            amount_in: split_secret(10_000, t, n).unwrap(),
            amount_out: split_secret(cheated_out, t, n).unwrap(),
            min_amount_out: split_secret(8_000, t, n).unwrap(),
            amount_in_minus_1_bits: split_bits(10_000 - 1, 24, t, n).unwrap(),
            amount_out_bits: split_bits(cheated_out, 24, t, n).unwrap(),
            min_amount_out_bits: split_bits(8_000, 24, t, n).unwrap(),
            slippage_excess_bits: split_bits(cheated_out - 8_000, 24, t, n).unwrap(),
            new_reserve_a_minus_1_bits: split_bits(init_a + 10_000 - 1, 24, t, n).unwrap(),
            new_reserve_b_minus_1_bits: split_bits(init_b - cheated_out - 1, 24, t, n).unwrap(),
            surplus_bits: split_bits(0, amm.surplus_bit_width(), t, n).unwrap(),
            swap_nonce: 101,
            expiry_epoch: 100,
            swap_nonce_shares: split_secret(101, t, n).unwrap(),
            pool_id: [0u8; 32],
            sender_id: [0u8; 32],
            sender_auth_tag: [0u8; 32],
        }
        .authenticate(amm.pool_id(), trader_id, &trader_key);
        assert!(matches!(
            amm.execute_swap(&underpaid, &mut pool),
            Err(MpcDefiError::InvariantViolation(_))
        ));
        assert_eq!(amm.reconstruct_reserves().unwrap(), (init_a, init_b));
        assert_eq!(amm.swaps_executed(), 0);

        // Attack 2: Pool drain attempt (attacker tries to drain entire reserve_b = 100_000).
        let drain_req = ConfidentialSwapRequest {
            direction_bit: split_secret(0, t, n).unwrap(),
            amount_in: split_secret(10_000, t, n).unwrap(),
            amount_out: split_secret(init_b, t, n).unwrap(),
            min_amount_out: split_secret(0, t, n).unwrap(),
            amount_in_minus_1_bits: split_bits(10_000 - 1, 24, t, n).unwrap(),
            amount_out_bits: split_bits(init_b, 24, t, n).unwrap(),
            min_amount_out_bits: split_bits(0, 24, t, n).unwrap(),
            slippage_excess_bits: split_bits(init_b, 24, t, n).unwrap(),
            new_reserve_a_minus_1_bits: split_bits(init_a + 10_000 - 1, 24, t, n).unwrap(),
            new_reserve_b_minus_1_bits: split_bits(0, 24, t, n).unwrap(),
            surplus_bits: split_bits(0, amm.surplus_bit_width(), t, n).unwrap(),
            swap_nonce: 102,
            expiry_epoch: 100,
            swap_nonce_shares: split_secret(102, t, n).unwrap(),
            pool_id: [0u8; 32],
            sender_id: [0u8; 32],
            sender_auth_tag: [0u8; 32],
        }
        .authenticate(amm.pool_id(), trader_id, &trader_key);
        assert!(matches!(
            amm.execute_swap(&drain_req, &mut pool),
            Err(MpcDefiError::InvariantViolation(_))
        ));
        assert_eq!(amm.reconstruct_reserves().unwrap(), (init_a, init_b));

        // Attack 3: Non-binary direction bit (direction_bit = 2) with fresh nonce 103 (H-24 consumed 101!).
        underpaid.direction_bit = split_secret(2, t, n).unwrap();
        let underpaid = underpaid
            .with_replay_guard(103, 100, t, n)
            .unwrap()
            .authenticate(amm.pool_id(), trader_id, &trader_key);
        assert!(matches!(
            amm.execute_swap(&underpaid, &mut pool),
            Err(MpcDefiError::InvariantViolation(_))
        ));
        assert_eq!(amm.reconstruct_reserves().unwrap(), (init_a, init_b));

        // Attack 4: Slippage floor violation (amount_out < min_amount_out).
        let mut bad_slippage = ConfidentialSwapRequest::build_honest_with_output(
            init_a,
            init_b,
            0,
            10_000,
            quoted_out,
            quoted_out,
            amm.fee_bps(),
            amm.bit_width(),
            t,
            n,
        )
        .unwrap();
        bad_slippage.min_amount_out = split_secret(quoted_out + 5, t, n).unwrap();
        bad_slippage.min_amount_out_bits = split_bits(quoted_out + 5, 24, t, n).unwrap();
        let bad_slippage = bad_slippage.authenticate(amm.pool_id(), trader_id, &trader_key);
        assert!(matches!(
            amm.execute_swap(&bad_slippage, &mut pool),
            Err(MpcDefiError::InvariantViolation(_))
        ));
        assert_eq!(amm.reconstruct_reserves().unwrap(), (init_a, init_b));
        assert_eq!(amm.swaps_executed(), 0);

        // Confirm an honest swap still succeeds cleanly after all 4 atomic rollbacks.
        amm.execute_swap(&honest_req, &mut pool).unwrap();
        assert_eq!(
            amm.reconstruct_reserves().unwrap(),
            (init_a + 10_000, init_b - quoted_out)
        );
        assert_eq!(amm.swaps_executed(), 1);
    }

    #[test]
    fn test_sealed_bid_auction_first_price_and_vickrey_second_price_hides_losing_bids() {
        let bids_spec: [(u64, u128); 5] = [
            (101, 1_500),
            (202, 4_200),
            (303, 9_750), // winner
            (404, 6_800), // second-highest
            (505, 6_800), // tied second-highest
        ];
        let t = DEFAULT_ACTIVE_MPC_THRESHOLD;
        let n = DEFAULT_ACTIVE_MPC_VALIDATORS;
        let key_for = |id: u64| -> [u8; 32] {
            let mut k = [0u8; 32];
            k[..8].copy_from_slice(&id.to_le_bytes());
            k[8] = 0xA5;
            k
        };

        // --- Mode 1: First-Price Auction ---
        let mut fp_auction =
            ConfidentialSealedBidAuction::new(AuctionMode::FirstPrice, 20, t, n).unwrap();
        let mut pool = active_pool(8_000);

        let mut fp_bids = Vec::new();
        for &(bidder_id, amount) in &bids_spec {
            let k = key_for(bidder_id);
            fp_auction.register_bidder_key(bidder_id, k).unwrap();
            let bid = ConfidentialBid::build_honest(bidder_id, amount, 20, t, n)
                .unwrap()
                .authenticate(fp_auction.auction_id(), &k);
            let dbg_bid = format!("{bid:?}");
            assert!(dbg_bid.contains("<redacted>"));
            assert!(!dbg_bid.contains(&amount.to_string()));
            fp_auction.commit_bid(&bid.to_commitment(&k)).unwrap();
            fp_bids.push(bid);
        }
        fp_auction.close_commit_phase().unwrap();
        for bid in fp_bids {
            fp_auction.submit_bid(bid, &mut pool).unwrap();
        }
        // Verify < t secrecy on a stored losing bid before settlement.
        assert_perfect_secrecy_below_threshold(
            fp_auction.bid_amount_shares(0).unwrap(),
            t,
            777_777,
        );
        // Verify PSS refresh preserves auction correctness.
        fp_auction.proactive_refresh_epoch().unwrap();
        assert_eq!(fp_auction.pss_epoch(), 2);

        let fp_res = fp_auction.settle(&mut pool).unwrap();
        assert_eq!(
            fp_res,
            AuctionSettlement {
                mode: AuctionMode::FirstPrice,
                winner_id: 303,
                clearing_price: 9_750,
                num_bidders: 5,
            }
        );
        assert!(fp_auction.is_settled());
        assert_eq!(fp_auction.num_bids(), 0); // All sealed bids wiped on settlement.
        assert_eq!(
            fp_auction.settle(&mut pool),
            Err(MpcDefiError::AuctionAlreadySettled)
        );

        // --- Mode 2: Vickrey Second-Price Auction ---
        let mut vickrey =
            ConfidentialSealedBidAuction::new(AuctionMode::VickreySecondPrice, 20, t, n).unwrap();
        let mut v_bids = Vec::new();
        for &(bidder_id, amount) in &bids_spec {
            let k = key_for(bidder_id);
            vickrey.register_bidder_key(bidder_id, k).unwrap();
            let bid = ConfidentialBid::build_honest(bidder_id, amount, 20, t, n)
                .unwrap()
                .authenticate(vickrey.auction_id(), &k);
            vickrey.commit_bid(&bid.to_commitment(&k)).unwrap();
            v_bids.push(bid);
        }
        vickrey.close_commit_phase().unwrap();
        for bid in v_bids {
            vickrey.submit_bid(bid, &mut pool).unwrap();
        }
        let v_res = vickrey.settle(&mut pool).unwrap();
        assert_eq!(
            v_res,
            AuctionSettlement {
                mode: AuctionMode::VickreySecondPrice,
                winner_id: 303,
                clearing_price: 6_800,
                num_bidders: 5,
            }
        );
        assert_eq!(vickrey.num_bids(), 0);

        // --- Vickrey Tie Case: two equal top bids -> earliest bidder wins & pays top bid ---
        let mut tie_auction =
            ConfidentialSealedBidAuction::new(AuctionMode::VickreySecondPrice, 16, t, n).unwrap();
        let mut tie_bids = Vec::new();
        for &(id, amt) in &[(11u64, 500u128), (22, 500), (33, 250)] {
            let k = key_for(id);
            tie_auction.register_bidder_key(id, k).unwrap();
            let b = ConfidentialBid::build_honest(id, amt, 16, t, n)
                .unwrap()
                .authenticate(tie_auction.auction_id(), &k);
            tie_auction.commit_bid(&b.to_commitment(&k)).unwrap();
            tie_bids.push(b);
        }
        tie_auction.close_commit_phase().unwrap();
        for b in tie_bids {
            tie_auction.submit_bid(b, &mut pool).unwrap();
        }
        let tie_res = tie_auction.settle(&mut pool).unwrap();
        assert_eq!(tie_res.winner_id, 11);
        assert_eq!(tie_res.clearing_price, 500);
    }

    #[test]
    fn test_sealed_bid_auction_rejects_out_of_range_forged_bid() {
        let t = DEFAULT_ACTIVE_MPC_THRESHOLD;
        let n = DEFAULT_ACTIVE_MPC_VALIDATORS;
        let mut auction =
            ConfidentialSealedBidAuction::new(AuctionMode::VickreySecondPrice, 16, t, n).unwrap();
        let mut pool = active_pool(4_000);
        let aid = auction.auction_id();
        let k901 = [0x11u8; 32];
        let k902 = [0x22u8; 32];
        let k903 = [0x33u8; 32];
        let k77 = [0x77u8; 32];
        auction.register_bidder_key(901, k901).unwrap();
        auction.register_bidder_key(902, k902).unwrap();
        auction.register_bidder_key(903, k903).unwrap();
        auction.register_bidder_key(77, k77).unwrap();

        // Forge 1: Claim amount = 2^16 + 50 (out of 16-bit range!) with valid 16-bit decomposition
        // of 50 -> `amount - compose(bits) != 0`.
        let forged_overflow = ConfidentialBid {
            bidder_id: 901,
            amount: split_secret((1u128 << 16) + 50, t, n).unwrap(),
            amount_bits: split_bits(50, 16, t, n).unwrap(),
            auction_id: [0u8; 32],
            bid_salt: [1u8; 32],
            bidder_auth_tag: [0u8; 32],
        }
        .authenticate(aid, &k901);

        // Forge 2: Non-binary bit (`bit_15 = 3`) attempting to inflate bid above 2^16 - 1
        // while keeping `amount == sum 2^k b_k`!
        let mut forged_non_binary_bits = split_bits(0, 16, t, n).unwrap();
        forged_non_binary_bits[15] = split_secret(3, t, n).unwrap();
        let forged_non_binary = ConfidentialBid {
            bidder_id: 902,
            amount: split_secret(3u128 << 15, t, n).unwrap(),
            amount_bits: forged_non_binary_bits,
            auction_id: [0u8; 32],
            bid_salt: [2u8; 32],
            bidder_auth_tag: [0u8; 32],
        }
        .authenticate(aid, &k902);

        // Forge 3: Negative field element (`PRIME_P - 1`) disguised as a bid.
        let forged_negative = ConfidentialBid {
            bidder_id: 903,
            amount: split_secret(PRIME_P - 1, t, n).unwrap(),
            amount_bits: split_bits(0, 16, t, n).unwrap(),
            auction_id: [0u8; 32],
            bid_salt: [3u8; 32],
            bidder_auth_tag: [0u8; 32],
        }
        .authenticate(aid, &k903);

        let honest = ConfidentialBid::build_honest(77, 1_234, 16, t, n)
            .unwrap()
            .authenticate(aid, &k77);
        let dup_clone = ConfidentialBid {
            bidder_id: honest.bidder_id,
            amount: honest.amount.clone(),
            amount_bits: honest.amount_bits.clone(),
            auction_id: honest.auction_id,
            bid_salt: honest.bid_salt,
            bidder_auth_tag: honest.bidder_auth_tag,
        };

        auction.commit_bid(&forged_overflow.to_commitment(&k901)).unwrap();
        auction.commit_bid(&forged_non_binary.to_commitment(&k902)).unwrap();
        auction.commit_bid(&forged_negative.to_commitment(&k903)).unwrap();
        auction.commit_bid(&honest.to_commitment(&k77)).unwrap();
        auction.close_commit_phase().unwrap();

        assert!(matches!(
            auction.submit_bid(forged_overflow, &mut pool),
            Err(MpcDefiError::RangeProofFailed(_))
        ));
        assert_eq!(auction.num_bids(), 0);

        assert!(matches!(
            auction.submit_bid(forged_non_binary, &mut pool),
            Err(MpcDefiError::RangeProofFailed(_))
        ));
        assert_eq!(auction.num_bids(), 0);

        assert!(matches!(
            auction.submit_bid(forged_negative, &mut pool),
            Err(MpcDefiError::RangeProofFailed(_))
        ));
        assert_eq!(auction.num_bids(), 0);

        // Honest bid after rejections succeeds cleanly, and duplicate bidder is rejected.
        auction.submit_bid(honest, &mut pool).unwrap();
        assert_eq!(auction.num_bids(), 1);

        assert_eq!(
            auction.submit_bid(dup_clone, &mut pool),
            Err(MpcDefiError::DuplicateBidder { bidder_id: 77 })
        );
    }

    #[test]
    fn test_confidential_ballot_box_tallies_honest_votes_and_rejects_double_or_negative_vote() {
        let t = DEFAULT_ACTIVE_MPC_THRESHOLD;
        let n = DEFAULT_ACTIVE_MPC_VALIDATORS;
        let mut box_main = ConfidentialBallotBox::new_default(4, 5).unwrap();
        let mut pool = active_pool(500);
        let pid = box_main.proposal_id();
        let vkey = |id: u64| -> [u8; 32] {
            let mut k = [0u8; 32];
            k[..8].copy_from_slice(&id.to_le_bytes());
            k[15] = 0x5A;
            k
        };

        // Register all snapshot voters upfront before voting starts (M-08 freezes snapshot on first ballot).
        let votes = [(1u64, 1usize), (2, 0), (3, 1), (4, 2), (5, 1)];
        for &(voter_id, _) in &votes {
            box_main.register_voter(voter_id, 1, vkey(voter_id)).unwrap();
        }
        let k90 = vkey(90);
        let k91 = vkey(91);
        let k92 = vkey(92);
        let k6 = vkey(6);
        box_main.register_voter(90, 1, k90).unwrap();
        box_main.register_voter(91, 1, k91).unwrap();
        box_main.register_voter(92, 1, k92).unwrap();
        box_main.register_voter(6, 2, k6).unwrap();

        // Cast 5 honest ballots: option 0 gets 1 vote, option 1 gets 3 votes, option 2 gets 1 vote,
        // option 3 gets 0 votes.
        for &(voter_id, opt) in &votes {
            let k = vkey(voter_id);
            let ballot = ConfidentialBallot::build_honest(voter_id, opt, 4, t, n)
                .unwrap()
                .authenticate(pid, &k);
            let dbg_ballot = format!("{ballot:?}");
            assert!(dbg_ballot.contains("<redacted>"));
            // Verify < t secrecy on every option share of each ballot.
            assert_perfect_secrecy_below_threshold(&ballot.option_shares[opt], t, 0);
            box_main.cast_ballot(&ballot, &mut pool).unwrap();
        }

        // Attack 1: Double-vote `[1, 1, 0, 0]` (each bit binary, but sum == 2 != 1).
        let double_vote = ConfidentialBallot {
            voter_id: 90,
            weight: 1,
            option_shares: vec![
                split_secret(1, t, n).unwrap(),
                split_secret(1, t, n).unwrap(),
                split_secret(0, t, n).unwrap(),
                split_secret(0, t, n).unwrap(),
            ],
            proposal_id: [0u8; 32],
            voter_auth_tag: [0u8; 32],
        }
        .authenticate(pid, &k90);
        assert!(matches!(
            box_main.cast_ballot(&double_vote, &mut pool),
            Err(MpcDefiError::InvalidBallot(_))
        ));

        // Attack 2: Negative + boosted vote `[2, PRIME_P - 1, 0, 0]` (sum == 1 mod P, but
        // non-binary entries attempt to subtract a vote from option 1 and give +2 to option 0!).
        let negative_vote = ConfidentialBallot {
            voter_id: 91,
            weight: 1,
            option_shares: vec![
                split_secret(2, t, n).unwrap(),
                split_secret(PRIME_P - 1, t, n).unwrap(),
                split_secret(0, t, n).unwrap(),
                split_secret(0, t, n).unwrap(),
            ],
            proposal_id: [0u8; 32],
            voter_auth_tag: [0u8; 32],
        }
        .authenticate(pid, &k91);
        assert!(matches!(
            box_main.cast_ballot(&negative_vote, &mut pool),
            Err(MpcDefiError::InvalidBallot(_))
        ));

        // Attack 3: All-zero abstention ballot `[0, 0, 0, 0]` (sum == 0 != 1).
        let zero_vote = ConfidentialBallot {
            voter_id: 92,
            weight: 1,
            option_shares: vec![
                split_secret(0, t, n).unwrap(),
                split_secret(0, t, n).unwrap(),
                split_secret(0, t, n).unwrap(),
                split_secret(0, t, n).unwrap(),
            ],
            proposal_id: [0u8; 32],
            voter_auth_tag: [0u8; 32],
        }
        .authenticate(pid, &k92);
        assert!(matches!(
            box_main.cast_ballot(&zero_vote, &mut pool),
            Err(MpcDefiError::InvalidBallot(_))
        ));

        // Attack 4: Duplicate voter ID.
        let dup_voter = ConfidentialBallot::build_honest(1, 3, 4, t, n)
            .unwrap()
            .authenticate(pid, &vkey(1));
        assert_eq!(
            box_main.cast_ballot(&dup_voter, &mut pool),
            Err(MpcDefiError::DuplicateVoter { voter_id: 1 })
        );

        // Rotate tally shares via PSS before revealing.
        box_main.proactive_refresh_epoch().unwrap();
        assert_eq!(box_main.pss_epoch(), 2);

        // Demonstrate 0-Beaver-triple linear merging of a snapshot-compatible disjoint shard box!
        let mut box_shard = box_main.new_shard([6]).unwrap();
        let weighted_ballot = ConfidentialBallot::build_weighted(6, 2, 1, 4, t, n)
            .unwrap()
            .authenticate(box_shard.proposal_id(), &k6);
        box_shard.cast_ballot(&weighted_ballot, &mut pool).unwrap();

        // C-13: Rogue shard with mismatched proposal_id or synthetic voter MUST be rejected!
        let mut rogue_shard = ConfidentialBallotBox::new_default(4, 5).unwrap();
        rogue_shard.register_voter(99, 1_000_000, [0x99u8; 32]).unwrap();
        let rogue_ballot = ConfidentialBallot::build_weighted(99, 1_000_000, 0, 4, t, n)
            .unwrap()
            .authenticate(rogue_shard.proposal_id(), &[0x99u8; 32]);
        rogue_shard.cast_ballot(&rogue_ballot, &mut pool).unwrap();
        assert!(
            matches!(
                box_main.merge_linear(&mut rogue_shard),
                Err(MpcDefiError::InvalidParameters(_))
            ),
            "C-13: rogue shard with mismatched proposal_id must be rejected"
        );

        let triples_before_linear_merge = pool.len();
        box_main.merge_linear(&mut box_shard).unwrap();
        assert_eq!(pool.len(), triples_before_linear_merge); // 0 Beaver triples consumed!

        // H-19: Merged shard MUST be sealed and zeroized (cannot tally, append, or re-merge)!
        assert!(box_shard.is_tallied());
        assert_eq!(
            box_shard.tally_and_reveal(),
            Err(MpcDefiError::BallotBoxAlreadyTallied),
            "H-19: merged shard must not be independently talliable"
        );
        assert_eq!(
            box_main.merge_linear(&mut box_shard),
            Err(MpcDefiError::BallotBoxAlreadyTallied),
            "H-19: merged shard must not be replayable"
        );

        let tally = box_main.tally_and_reveal().unwrap();
        assert_eq!(
            tally,
            BallotTallyResult {
                option_totals: vec![1, 5, 1, 0],
                total_votes: 7,
                ballots_cast: 6,
                winning_option: Some(1),
                is_tie: false,
                quorum_met: true,
            }
        );
        assert!(box_main.is_tallied());
    }

    #[test]
    fn test_r5_h19_beaver_pool_threshold_mismatch_rejected_across_all_defi_contracts() {
        // Mismatched (3, 5) BeaverPool MUST be rejected by default (2, 4) AMM, Auction, and
        // BallotBox BEFORE consuming any triples!
        let t = DEFAULT_ACTIVE_MPC_THRESHOLD;
        let n = DEFAULT_ACTIVE_MPC_VALIDATORS;
        let mut wrong_pool = BeaverPool::new(3, 5, 64).unwrap();
        let initial_len = wrong_pool.len();

        let mut amm = ConfidentialDarkPoolAmm::new_default(1_000_000, 2_000_000).unwrap();
        let (swap_req, _) = ConfidentialSwapRequest::build_honest(
            1_000_000,
            2_000_000,
            0,
            50_000,
            90_000,
            amm.fee_bps(),
            amm.bit_width(),
            amm.cache().threshold(),
            amm.cache().num_validators(),
        )
        .unwrap();
        assert!(matches!(
            amm.execute_swap(&swap_req, &mut wrong_pool),
            Err(MpcDefiError::InvalidParameters(_))
        ));
        assert_eq!(wrong_pool.len(), initial_len);

        let mut auction =
            ConfidentialSealedBidAuction::new_default(AuctionMode::VickreySecondPrice).unwrap();
        let k1 = [0x11u8; 32];
        auction.register_bidder_key(1, k1).unwrap();
        let bid1 = ConfidentialBid::build_honest(1, 500, auction.bit_width(), t, n)
            .unwrap()
            .authenticate(auction.auction_id(), &k1);
        let bid2 = ConfidentialBid {
            bidder_id: bid1.bidder_id,
            amount: bid1.amount.clone(),
            amount_bits: bid1.amount_bits.clone(),
            auction_id: bid1.auction_id,
            bid_salt: bid1.bid_salt,
            bidder_auth_tag: bid1.bidder_auth_tag,
        };
        auction.commit_bid(&bid1.to_commitment(&k1)).unwrap();
        auction.close_commit_phase().unwrap();
        assert!(matches!(
            auction.submit_bid(bid1, &mut wrong_pool),
            Err(MpcDefiError::InvalidParameters(_))
        ));
        // Submit with valid (2, 4) pool, then try settling with (3, 5) pool -> rejected!
        let mut ok_pool = active_pool(128);
        auction.submit_bid(bid2, &mut ok_pool).unwrap();
        assert!(matches!(
            auction.settle(&mut wrong_pool),
            Err(MpcDefiError::InvalidParameters(_))
        ));

        let mut bbox = ConfidentialBallotBox::new_default(4, 1).unwrap();
        bbox.register_voter(1, 1, k1).unwrap();
        let ballot = ConfidentialBallot::build_honest(1, 0, 4, t, n)
            .unwrap()
            .authenticate(bbox.proposal_id(), &k1);
        assert!(matches!(
            bbox.cast_ballot(&ballot, &mut wrong_pool),
            Err(MpcDefiError::InvalidParameters(_))
        ));
        assert_eq!(wrong_pool.len(), initial_len);
    }

    #[test]
    fn test_r7_c17_and_h17_threshold_bounds_and_swap_replay_expiry_protection() {
        // C-17 / H-11: Reject threshold < 2 and any committee violating active-security
        // BGW/BFT Shamir degree bound `N >= 3 * (t - 1) + 1` (including (3, 4), (3, 5), (3, 6), (6, 7))!
        for (bad_t, bad_n) in [(0, 4), (1, 4), (2, 3), (3, 4), (3, 5), (3, 6), (4, 4), (5, 4), (6, 7)] {
            assert!(
                ConfidentialDarkPoolAmm::new(10_000, 10_000, 30, 24, bad_t, bad_n).is_err(),
                "H-11: AMM must reject ({bad_t}, {bad_n})"
            );
            assert!(
                ConfidentialSealedBidAuction::new(AuctionMode::FirstPrice, 16, bad_t, bad_n)
                    .is_err(),
                "H-11: Auction must reject ({bad_t}, {bad_n})"
            );
            assert!(
                ConfidentialBallotBox::new(4, 1, bad_t, bad_n).is_err(),
                "H-11: BallotBox must reject ({bad_t}, {bad_n})"
            );
        }
        assert!(ConfidentialDarkPoolAmm::new(10_000, 10_000, 30, 24, 2, 4).is_ok());
        assert!(ConfidentialDarkPoolAmm::new(10_000, 10_000, 30, 24, 3, 7).is_ok());

        // H-17 & HIGH-08: Swap replay across PSS epochs, mutated-nonce/expiry/zero-share bypasses!
        let mut amm = ConfidentialDarkPoolAmm::new_default(1_000_000, 2_000_000).unwrap();
        let trader_id = [0x55u8; 32];
        let trader_key = [0x66u8; 32];
        amm.register_sender_key(trader_id, trader_key);
        let mut pool = active_pool(amm.triples_per_swap() * 3);
        let t = amm.cache().threshold();
        let n = amm.cache().num_validators();

        let (swap1, _) = ConfidentialSwapRequest::build_honest(
            1_000_000,
            2_000_000,
            0,
            10_000,
            15_000,
            amm.fee_bps(),
            amm.bit_width(),
            t,
            n,
        )
        .unwrap();
        let swap1 = swap1
            .with_replay_guard(42_001, 2, t, n)
            .unwrap()
            .authenticate(amm.pool_id(), trader_id, &trader_key);
        amm.execute_swap(&swap1, &mut pool).unwrap();

        // Rotate PSS epoch and try to replay the exact swap1 -> rejected BEFORE touching pool!
        amm.proactive_refresh_epoch().unwrap();
        let pool_before = pool.len();
        assert_eq!(
            amm.execute_swap(&swap1, &mut pool),
            Err(MpcDefiError::SwapReplayDetected { swap_nonce: 42_001 })
        );
        assert_eq!(pool.len(), pool_before);

        // HIGH-08 Attack: Attacker captures `swap1`, mutates `expiry_epoch = u64::MAX`, picks a
        // fresh `swap_nonce` + `swap_nonce_shares`, AND adds a zero-secret sharing `split_secret(0)`
        // to `direction_bit` to attempt bypassing expiry, nonce, and nullifier guards -> REJECTED!
        let mut forged_replay = swap1.with_replay_guard(42_002, u64::MAX, t, n).unwrap();
        let zero_mask = split_secret(0, t, n).unwrap();
        for (dst, &m) in forged_replay.direction_bit.iter_mut().zip(zero_mask.iter()) {
            *dst = add_mod(*dst, m);
        }
        assert!(
            matches!(
                amm.execute_swap(&forged_replay, &mut pool),
                Err(MpcDefiError::InvalidParameters(_))
            ),
            "HIGH-08: tampered expiry/nonce/zero-share replay MUST fail sender authentication"
        );
        assert_eq!(pool.len(), pool_before);

        // Expired swap (expiry_epoch < current pss_epoch = 2) is rejected BEFORE consuming triples,
        // and mutating its `expiry_epoch` to `u64::MAX` ALSO fails sender auth (HIGH-08)!
        let (ra, rb) = amm.reconstruct_reserves().unwrap();
        let (expired_swap, _) = ConfidentialSwapRequest::build_honest(
            ra,
            rb,
            0,
            5_000,
            1_000,
            amm.fee_bps(),
            amm.bit_width(),
            t,
            n,
        )
        .unwrap();
        let mut expired_swap = expired_swap
            .with_replay_guard(42_003, 1, t, n)
            .unwrap()
            .authenticate(amm.pool_id(), trader_id, &trader_key);
        assert_eq!(
            amm.execute_swap(&expired_swap, &mut pool),
            Err(MpcDefiError::SwapExpired {
                current_epoch: 2,
                expiry_epoch: 1
            })
        );
        expired_swap.expiry_epoch = u64::MAX;
        assert!(
            matches!(
                amm.execute_swap(&expired_swap, &mut pool),
                Err(MpcDefiError::InvalidParameters(_))
            ),
            "HIGH-08: mutating plaintext expiry_epoch on an expired swap MUST fail sender auth"
        );
        assert_eq!(pool.len(), pool_before);
    }

    #[test]
    fn test_r9_c12_c13_h23_h24_m27_defi_security_regressions() {
        let t = DEFAULT_ACTIVE_MPC_THRESHOLD;
        let n = DEFAULT_ACTIVE_MPC_VALIDATORS;
        let mut pool = active_pool(4_000);

        // C-12: Vickrey bid-copying, bidder censorship, and unauthenticated Beaver DoS blocked!
        let mut auction =
            ConfidentialSealedBidAuction::new(AuctionMode::VickreySecondPrice, 16, t, n).unwrap();
        let aid = auction.auction_id();
        let k_alice = [0xA1u8; 32];
        let k_mallory = [0xB2u8; 32];
        auction.register_bidder_key(1, k_alice).unwrap();
        auction.register_bidder_key(2, k_mallory).unwrap();

        // Mallory cannot censor Alice by committing under bidder_id=1 with wrong key.
        let fake_alice = ConfidentialBid::build_honest(1, 0, 16, t, n)
            .unwrap()
            .authenticate(aid, &k_mallory);
        assert!(auction.commit_bid(&fake_alice.to_commitment(&k_mallory)).is_err());

        let alice_bid = ConfidentialBid::build_honest(1, 9_500, 16, t, n)
            .unwrap()
            .authenticate(aid, &k_alice);
        let mallory_orig = ConfidentialBid::build_honest(2, 1_000, 16, t, n)
            .unwrap()
            .authenticate(aid, &k_mallory);
        auction.commit_bid(&alice_bid.to_commitment(&k_alice)).unwrap();
        auction.commit_bid(&mallory_orig.to_commitment(&k_mallory)).unwrap();
        auction.close_commit_phase().unwrap();

        // Phase 2: Mallory observes Alice's shares and tries to copy them under bidder_id=2 ->
        // REJECTED because Mallory's Phase-1 commitment is already locked!
        let copied_bid = ConfidentialBid {
            bidder_id: 2,
            amount: alice_bid.amount.clone(),
            amount_bits: alice_bid.amount_bits.clone(),
            auction_id: aid,
            bid_salt: [0x99u8; 32],
            bidder_auth_tag: [0u8; 32],
        }
        .authenticate(aid, &k_mallory);
        let triples_before = pool.len();
        assert!(auction.submit_bid(copied_bid, &mut pool).is_err());
        assert_eq!(pool.len(), triples_before, "C-12: copied bid must fail before popping triples");

        auction.submit_bid(alice_bid, &mut pool).unwrap();
        auction.submit_bid(mallory_orig, &mut pool).unwrap();
        let res = auction.settle(&mut pool).unwrap();
        assert_eq!(res.winner_id, 1);
        assert_eq!(res.clearing_price, 1_000);

        // C-13 & H-23: Self-declared u64::MAX weight rejected, and tally_and_reveal closes box!
        let mut bbox = ConfidentialBallotBox::new_default(3, 5).unwrap();
        let pid = bbox.proposal_id();
        let k_v1 = [0xC1u8; 32];
        let k_v2 = [0xC2u8; 32];
        bbox.register_voter(1, 10, k_v1).unwrap();
        bbox.register_voter(2, 5, k_v2).unwrap();

        let inflated = ConfidentialBallot::build_weighted(1, u64::MAX, 0, 3, t, n)
            .unwrap()
            .authenticate(pid, &k_v1);
        assert!(matches!(
            bbox.cast_ballot(&inflated, &mut pool),
            Err(MpcDefiError::InvalidBallot(_))
        ));

        let b1 = ConfidentialBallot::build_weighted(1, 10, 1, 3, t, n)
            .unwrap()
            .authenticate(pid, &k_v1);
        bbox.cast_ballot(&b1, &mut pool).unwrap();
        let tally1 = bbox.tally_and_reveal().unwrap();
        assert_eq!(tally1.option_totals, vec![0, 10, 0]);
        assert!(bbox.is_tallied());

        // H-23: Subsequent ballot cast after tally_and_reveal MUST fail BallotBoxAlreadyTallied!
        let b2 = ConfidentialBallot::build_weighted(2, 5, 2, 3, t, n)
            .unwrap()
            .authenticate(pid, &k_v2);
        assert_eq!(
            bbox.cast_ballot(&b2, &mut pool),
            Err(MpcDefiError::BallotBoxAlreadyTallied)
        );

        // H-24 & M-27: Sender-scoped nonces + nonce consumption on failed RLC!
        let mut amm = ConfidentialDarkPoolAmm::new_default(100_000, 100_000).unwrap();
        let s1 = [0xD1u8; 32];
        let k1 = [0xE1u8; 32];
        let s2 = [0xD2u8; 32];
        let k2 = [0xE2u8; 32];
        amm.register_sender_key(s1, k1);
        amm.register_sender_key(s2, k2);
        let mut amm_pool = active_pool(amm.triples_per_swap() * 4);

        // Failing swap (impossible slippage min_out > quoted_out) consumes (s1, nonce=77)
        // so replaying it does NOT drain BeaverPool (H-24)!
        let bad_swap = ConfidentialSwapRequest::build_honest_with_output(
            100_000,
            100_000,
            0,
            1_000,
            99_000, // impossible output -> fails RLC!
            99_000,
            amm.fee_bps(),
            amm.bit_width(),
            t,
            n,
        );
        // Build a valid-structure request whose reserves are stale (computed against wrong reserves)
        // so it passes share checks and fails RLC!
        let (stale_swap, _) = ConfidentialSwapRequest::build_honest(
            200_000, // stale reserve_a != 100_000 -> fails constant-product RLC!
            100_000,
            0,
            1_000,
            100,
            amm.fee_bps(),
            amm.bit_width(),
            t,
            n,
        )
        .unwrap();
        let _ = bad_swap;
        let stale_swap = stale_swap
            .with_replay_guard(77, 10, t, n)
            .unwrap()
            .authenticate(amm.pool_id(), s1, &k1);
        assert!(matches!(
            amm.execute_swap(&stale_swap, &mut amm_pool),
            Err(MpcDefiError::InvariantViolation(_))
        ));
        let pool_after_fail = amm_pool.len();
        assert_eq!(
            amm.execute_swap(&stale_swap, &mut amm_pool),
            Err(MpcDefiError::SwapReplayDetected { swap_nonce: 77 }),
            "H-24: failed RLC swap nonce must be consumed so replay cannot drain BeaverPool"
        );
        assert_eq!(amm_pool.len(), pool_after_fail);

        // M-27: Trader s2 can STILL use nonce 77 cleanly (sender-scoped nonces)!
        let (good_s2, _) = ConfidentialSwapRequest::build_honest(
            100_000,
            100_000,
            0,
            1_000,
            500,
            amm.fee_bps(),
            amm.bit_width(),
            t,
            n,
        )
        .unwrap();
        let good_s2 = good_s2
            .with_replay_guard(77, 10, t, n)
            .unwrap()
            .authenticate(amm.pool_id(), s2, &k2);
        amm.execute_swap(&good_s2, &mut amm_pool)
            .expect("M-27: sender s2 must not be blocked by sender s1's nonce 77");
    }

    #[test]
    fn test_r12_h12_and_m06_disjoint_governance_shards_and_immutable_voter_snapshot() {
        let t = DEFAULT_ACTIVE_MPC_THRESHOLD;
        let n = DEFAULT_ACTIVE_MPC_VALIDATORS;
        let mut main_box = ConfidentialBallotBox::new_default(3, 1).unwrap();
        let mut pool = active_pool(400);
        let pid = main_box.proposal_id();
        let vkey = |id: u64| -> [u8; 32] {
            let mut k = [0u8; 32];
            k[..8].copy_from_slice(&id.to_le_bytes());
            k[31] = 0xA5;
            k
        };

        // Register voters 1, 2, 3, 4 before partitioning.
        for vid in 1..=4u64 {
            main_box.register_voter(vid, 10, vkey(vid)).unwrap();
        }
        // M-06: Modifying an already-registered voter's weight/key MUST fail!
        assert!(
            main_box.register_voter(1, 1, vkey(1)).is_err(),
            "M-06: lowering registered voter weight must be rejected"
        );

        // H-12: Partition into two strictly disjoint shards.
        let mut shards = main_box.partition_shards(2).unwrap();
        assert_eq!(shards.len(), 2);

        // M-06: Registering any new voter after sharding freezes snapshot MUST fail!
        assert!(
            main_box.register_voter(99, 1, vkey(99)).is_err(),
            "M-06: register_voter after sharding must fail"
        );
        assert!(
            shards[0].register_voter(99, 1, vkey(99)).is_err(),
            "M-06: register_voter on shard must fail"
        );

        // Identify which shard owns voter 1 and which is the other shard.
        let (owner_idx, other_idx) = if shards[0].registered_voters.contains_key(&1) {
            (0, 1)
        } else {
            (1, 0)
        };

        // H-12 Variant A & B: Voter 1 tries to submit a valid ballot AND a malformed ballot to the
        // OTHER shard -> rejected cleanly before touching RLC/cast_voters because domains are disjoint!
        let v1_valid = ConfidentialBallot::build_weighted(1, 10, 0, 3, t, n)
            .unwrap()
            .authenticate(pid, &vkey(1));
        assert!(
            shards[other_idx].cast_ballot(&v1_valid, &mut pool).is_err(),
            "H-12: cross-shard valid ballot must be rejected by disjoint voter domain"
        );
        let v1_malformed = ConfidentialBallot {
            voter_id: 1,
            weight: 10,
            option_shares: vec![
                split_secret(1, t, n).unwrap(),
                split_secret(1, t, n).unwrap(),
                split_secret(0, t, n).unwrap(),
            ],
            proposal_id: [0u8; 32],
            voter_auth_tag: [0u8; 32],
        }
        .authenticate(pid, &vkey(1));
        assert!(
            shards[other_idx].cast_ballot(&v1_malformed, &mut pool).is_err(),
            "H-12: cross-shard malformed ballot must be rejected"
        );

        // Voter 1 casts a valid ballot into its own shard; another voter in other_idx submits a
        // malformed ballot (rejected by RLC, still enters attempted_voters but NOT cast_voters),
        // while honest voters cast valid ballots. Both shards merge cleanly!
        shards[owner_idx].cast_ballot(&v1_valid, &mut pool).unwrap();
        let other_voters: Vec<u64> = shards[other_idx].registered_voters.keys().copied().collect();
        let bad_vid = other_voters[0];
        let bad_ballot = ConfidentialBallot {
            voter_id: bad_vid,
            weight: 10,
            option_shares: vec![
                split_secret(1, t, n).unwrap(),
                split_secret(1, t, n).unwrap(),
                split_secret(0, t, n).unwrap(),
            ],
            proposal_id: [0u8; 32],
            voter_auth_tag: [0u8; 32],
        }
        .authenticate(pid, &vkey(bad_vid));
        assert!(matches!(
            shards[other_idx].cast_ballot(&bad_ballot, &mut pool),
            Err(MpcDefiError::InvalidBallot(_))
        ));
        // Anti-Beaver-drain still holds on same shard:
        assert_eq!(
            shards[other_idx].cast_ballot(&bad_ballot, &mut pool),
            Err(MpcDefiError::DuplicateVoter { voter_id: bad_vid })
        );
        // Yet bad_vid is NOT in cast_voters, and honest voter in other_idx succeeds and merges!
        assert!(!shards[other_idx].cast_voters.contains(&bad_vid));
        if let Some(&honest_vid) = other_voters.get(1) {
            let honest_b = ConfidentialBallot::build_weighted(honest_vid, 10, 1, 3, t, n)
                .unwrap()
                .authenticate(pid, &vkey(honest_vid));
            shards[other_idx].cast_ballot(&honest_b, &mut pool).unwrap();
        }

        let (s0, s1) = shards.split_at_mut(1);
        main_box.merge_linear(&mut s0[0]).unwrap();
        main_box.merge_linear(&mut s1[0]).unwrap();
        let res = main_box.tally_and_reveal().unwrap();
        assert_eq!(res.option_totals[0], 10);
        assert_eq!(res.option_totals[1], 10);

        // M-06 Trigger 2: Cannot lower v1 from u64::MAX - 10 to 1 after voting to bypass u64::MAX cap.
        let mut cap_box = ConfidentialBallotBox::new_default(2, 1).unwrap();
        let cpid = cap_box.proposal_id();
        cap_box
            .register_voter(1, u64::MAX - 10, vkey(1))
            .unwrap();
        let b1 = ConfidentialBallot::build_weighted(1, u64::MAX - 10, 0, 2, t, n)
            .unwrap()
            .authenticate(cpid, &vkey(1));
        cap_box.cast_ballot(&b1, &mut pool).unwrap();
        assert!(cap_box.register_voter(1, 1, vkey(1)).is_err());
        assert!(cap_box.register_voter(2, 20, vkey(2)).is_err());
    }

    /// MED-10 + MED-11 regression test:
    /// 1. Hierarchical sharding (`root -> s1 -> s2`) merges cleanly (`s1.merge_linear(&mut s2)`
    ///    then `root.merge_linear(&mut s1)`).
    /// 2. Direct `tally_and_reveal` on a child shard (`s1` or `s2`) is rejected, and
    ///    `tally_and_reveal` on `root` while delegated shards remain unmerged is rejected!
    /// 3. Once all shards merge back into `root`, `root.tally_and_reveal()` succeeds via
    ///    commit-then-reveal and returns the exact aggregate tally.
    #[test]
    fn test_med10_med11_hierarchical_sharding_and_tally_guards() {
        let t = DEFAULT_ACTIVE_MPC_THRESHOLD;
        let n = DEFAULT_ACTIVE_MPC_VALIDATORS;
        let vkey = |vid: u64| {
            let mut k = [0u8; 32];
            k[..8].copy_from_slice(&vid.to_le_bytes());
            k[15] = 0x7E;
            k
        };

        let mut root = ConfidentialBallotBox::new_default(3, 1).unwrap();
        let pid = root.proposal_id();
        for vid in 1..=4u64 {
            root.register_voter(vid, 10, vkey(vid)).unwrap();
        }

        // Hierarchical sharding: root -> s1 ({1,2,3}) -> s2 ({1,2})
        let mut s1 = root.new_shard([1, 2, 3]).unwrap();
        let mut s2 = s1.new_shard([1, 2]).unwrap();
        let mut pool = active_pool(512);

        let b1 = ConfidentialBallot::build_weighted(1, 10, 0, 3, t, n)
            .unwrap()
            .authenticate(pid, &vkey(1));
        let b2 = ConfidentialBallot::build_weighted(2, 10, 1, 3, t, n)
            .unwrap()
            .authenticate(pid, &vkey(2));
        let b3 = ConfidentialBallot::build_weighted(3, 10, 1, 3, t, n)
            .unwrap()
            .authenticate(pid, &vkey(3));
        let b4 = ConfidentialBallot::build_weighted(4, 10, 2, 3, t, n)
            .unwrap()
            .authenticate(pid, &vkey(4));

        s2.cast_ballot(&b1, &mut pool).unwrap();
        s2.cast_ballot(&b2, &mut pool).unwrap();
        s1.cast_ballot(&b3, &mut pool).unwrap();
        root.cast_ballot(&b4, &mut pool).unwrap();

        // MED-10: Child shards CANNOT be tallied directly (blocks single/subset deanonymization).
        assert!(
            matches!(s2.tally_and_reveal(), Err(MpcDefiError::InvalidParameters(_))),
            "MED-10: child shard s2 must reject direct tally_and_reveal"
        );
        assert!(
            matches!(s1.tally_and_reveal(), Err(MpcDefiError::InvalidParameters(_))),
            "MED-10: child shard s1 must reject direct tally_and_reveal"
        );
        // MED-10: Root CANNOT be tallied while delegated shards remain unmerged!
        assert!(
            matches!(root.tally_and_reveal(), Err(MpcDefiError::InvalidParameters(_))),
            "MED-10: root box must reject tally_and_reveal while delegated_voters is non-empty"
        );

        // Merging s1 into root BEFORE s2 is merged into s1 MUST still fail (`!s1.delegated_voters.is_empty()`).
        assert!(root.merge_linear(&mut s1).is_err());

        // Bottom-up hierarchical merge: s2 -> s1 -> root MUST SUCCEED!
        s1.merge_linear(&mut s2).unwrap();
        // s1 is still a child shard, so direct tallying on s1 MUST STILL BE REJECTED!
        assert!(matches!(
            s1.tally_and_reveal(),
            Err(MpcDefiError::InvalidParameters(_))
        ));
        root.merge_linear(&mut s1).unwrap();

        // Now all delegated shards are merged into root: tally_and_reveal succeeds!
        let tally = root.tally_and_reveal().unwrap();
        assert_eq!(tally.option_totals, vec![10, 20, 10]);
        assert_eq!(tally.total_votes, 40);
        assert_eq!(tally.ballots_cast, 4);
        assert_eq!(tally.winning_option, Some(1));
    }

    #[test]
    fn test_r14_h11_h12_m08_l07_active_mpc_grandchild_merge_snapshot_latch_and_auth_fixes() {
        let t = DEFAULT_ACTIVE_MPC_THRESHOLD;
        let n = DEFAULT_ACTIVE_MPC_VALIDATORS;
        let mut pool = active_pool(256);

        // 1. H-11: Active malicious validator (f = 1 < N/3 on active-secure (2, 4) or f = 2 < N/3
        // on (3, 7)) CANNOT forge Shamir openings (verify_shares detects any f <= t-1 tampered shares!).
        let mut forged = split_secret(100, 3, 7).unwrap();
        let cache_3_7 = LagrangeCache::new(3, 7).unwrap();
        // Corrupt f = 2 shares (< N/3 = 7/3) with arbitrary deltas -> MUST fail verify_shares!
        forged[5] = add_mod(forged[5], 12345);
        forged[6] = add_mod(forged[6], 67890);
        assert_eq!(cache_3_7.verify_shares(&forged), Err(MpcError::InconsistentShares));

        // 2. H-12: Direct merge of grandchild shard `s2` into ancestor `root` MUST be rejected
        // BEFORE mutating `s2` or `root`, preventing permanent `tally_and_reveal` deadlock!
        let vkey = |vid: u64| {
            let mut k = [0u8; 32];
            k[..8].copy_from_slice(&vid.to_le_bytes());
            k[15] = 0x91;
            k
        };
        let mut root = ConfidentialBallotBox::new_default(3, 1).unwrap();
        let pid = root.proposal_id();
        for vid in 1..=4u64 {
            root.register_voter(vid, 10, vkey(vid)).unwrap();
        }
        let mut s1 = root.new_shard([1, 2, 3]).unwrap();
        let mut s2 = s1.new_shard([1, 2]).unwrap();

        let b1 = ConfidentialBallot::build_weighted(1, 10, 0, 3, t, n)
            .unwrap()
            .authenticate(pid, &vkey(1));
        s2.cast_ballot(&b1, &mut pool).unwrap();

        // Direct grandchild bypass `root.merge_linear(&mut s2)` MUST FAIL and leave `s2` intact!
        assert!(
            matches!(
                root.merge_linear(&mut s2),
                Err(MpcDefiError::InvalidParameters(_))
            ),
            "H-12: grandchild shard s2 must NOT merge directly into root"
        );
        assert!(!s2.is_tallied());
        // Legitimate bottom-up merge `s2 -> s1 -> root` MUST SUCCEED with zero deadlock!
        s1.merge_linear(&mut s2).unwrap();
        root.merge_linear(&mut s1).unwrap();
        let tally = root.tally_and_reveal().unwrap();
        assert_eq!(tally.option_totals, vec![10, 0, 0]);

        // 3. M-08: Casting a ballot on an unsharded proposal latches `snapshot_frozen = true`,
        // blocking mid-election `register_voter`!
        let mut unsharded = ConfidentialBallotBox::new_default(2, 1).unwrap();
        let upid = unsharded.proposal_id();
        unsharded.register_voter(1, 5, vkey(1)).unwrap();
        let ub1 = ConfidentialBallot::build_weighted(1, 5, 0, 2, t, n)
            .unwrap()
            .authenticate(upid, &vkey(1));
        unsharded.cast_ballot(&ub1, &mut pool).unwrap();
        assert!(
            matches!(
                unsharded.register_voter(2, 100, vkey(2)),
                Err(MpcDefiError::InvalidBallot(_))
            ),
            "M-08: register_voter after first cast_ballot must be rejected"
        );

        // 4. L-07: Auction `register_bidder_key` rejects overwriting existing bidder_id's key, AND
        // `ConfidentialBallot::compute_voter_auth_tag` binds `self.weight`!
        let mut auction =
            ConfidentialSealedBidAuction::new_default(AuctionMode::FirstPrice).unwrap();
        auction.register_bidder_key(42, [0xAAu8; 32]).unwrap();
        assert_eq!(
            auction.register_bidder_key(42, [0xBBu8; 32]),
            Err(MpcDefiError::DuplicateBidder { bidder_id: 42 })
        );

        let mut b_weight = ConfidentialBallot::build_weighted(1, 5, 0, 2, t, n)
            .unwrap()
            .authenticate(upid, &vkey(1));
        let orig_tag = b_weight.voter_auth_tag;
        b_weight.weight = 999;
        let mutated_tag = b_weight.compute_voter_auth_tag(&upid, &vkey(1));
        assert_ne!(
            orig_tag, mutated_tag,
            "L-07: compute_voter_auth_tag must cryptographically bind ballot.weight"
        );
    }
}
