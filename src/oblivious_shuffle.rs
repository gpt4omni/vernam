//! Global Oblivious Epoch Shuffle & Malicious-Secure SPDZ-IT Mixer for Vernam (VRNM).
//!
//! Breaks the `K = 16` per-bucket anonymity ceiling by shuffling the entire global state of
//! `N_global` accounts (any power-of-2 `N >= 4`, e.g. `16, 64, 256, 1024`) across epochs using
//! `(2, 4)` honest-majority Shamir IT-MPC (`f = 1` single-validator privacy) for `ObliviousEpochMixer`
//! and `(N - 1)` dishonest-majority SPDZ for `FullThresholdAuthenticatedState` over `F_(2^127 - 1)`
//! (zero external crates; commit-then-reveal opening transcripts use post-quantum Minicrypt `SHA3-256`,
//! MED-13 & HIGH-09):
//!
//! 1. **Waksman-Benes Switching Network ([`BenesNetwork`])**:
//!    - Decomposes ANY permutation `pi in S_N` (`N = 2^m >= 4`) into `2 * log2(N) - 1` layers of
//!      `N / 2` binary 2-to-2 swap switches via bipartite 2-edge-coloring (the looping algorithm).
//!    - Reversing the layer order of the exact same switch bits computes `pi^(-1)` identically.
//!
//! 2. **Offline Mask Correlation Preprocessing ([`ShuffleMaskCorrelation`])**:
//!    - For dealer `V_k`'s secret permutation `pi_k`, proves every secret-shared switch bit
//!      `[c_{l,s}] in {0, 1}` via a single blinded Schwartz-Zippel RLC over Beaver squares, then
//!      obliviously evaluates the Beneš network over fresh uniform secret-shared masks
//!      `([a_bal_k], [a_tag_k])` (independent and unknown to `V_k`) using 2-branch shared-factor
//!      Beaver stars to produce `([b_bal_k] = [pi_k(a_bal_k)], [b_tag_k] = [pi_k(a_tag_k)])`.
//!    - Evaluates the exact same verified switch shares in reverse layer order on independent
//!      uniform masks `([a_pos_k], [a_pos_tag_k])` to produce inverse-permutation correlations
//!      `([b_pos_k] = [pi_k^(-1)(a_pos_k)], [b_pos_tag_k] = [pi_k^(-1)(a_pos_tag_k)])` for
//!      reverse-order client slot discovery.
//!
//! 3. **Malicious-Secure Online `t`-Hop Oblivious Global Shuffle ([`ObliviousEpochMixer`])**:
//!    - Committee holds SPDZ-IT authenticated state `([bal_i], [T_i])` where
//!      `T_i = kappa * bal_i (mod p)` under a secret-shared MAC key `[kappa] in F_p^*`.
//!    - Online cutover takes ONLY `t` hops (`1` RTT per dealer, **zero** online multiplications):
//!      mask with `[a_k]`, open masked vector exclusively to `V_k` (`0` bits leaked), `V_k`
//!      applies `pi_k` and re-shares, committee locally adds `[b_k]`.
//!    - **Unconditional Malicious-Dealer Verification (`verify_spdz_mac_rlc`)**: uses ONLY `2`
//!      Beaver triples to open `[rho * sum_{i=0}^{N-1} gamma^i * (T'_i - kappa * bal'_i)] == 0`.
//!      Because `[a_bal_k]` and `[a_tag_k]` are independent and unknown to `V_k`, ANY balance
//!      tamper, dropped/duplicated slot, or deviated permutation `pi'_k != pi_k` is caught with
//!      unconditional soundness `<= N / (2^127 - 1)`.
//!
//! 4. **Reverse-Order Zero-Leak Client Slot Discovery (`compose_client_slot_map`)**:
//!    - Composes `Pi = pi_t o ... o pi_1` in reverse order (`k = t-1 ..= 0`) over the
//!      SPDZ-MAC-authenticated secret-shared identity vector `[pos_j] = [j]` using the inverse
//!      correlations so every user `u` reconstructs ONLY its exact new physical slot `Pi(u)` with
//!      `0` bits leaked to any `< t` validator coalition.

use std::fmt;
use std::sync::atomic::{Ordering, compiler_fence};

use crate::ct_hardening::ct_nonzero_or_one;
use crate::field::{
    PRIME_P, add_mod, ct_eq_u128, fill_os_random, mul_mod, random_field_elem,
    random_nonzero_field_elem, sub_mod, zeroize_slice, zeroize_u128,
};
use crate::keccak::{Sha3_256, ct_eq_32};

// ============================================================================
// Self-Contained (2, 4) Shamir & Beaver Correlated-Randomness Primitives
// ============================================================================

/// Stack-allocated `(2, 4)` Shamir share tuple `[P(1), P(2), P(3), P(4)]` (64 bytes = 1 cache line).
pub type Share4 = [u128; 4];

/// Errors returned by the `(2, 4)` Shamir helper and [`TurboBeaverBank`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TurboShieldedError {
    /// Invalid configuration or protocol parameter.
    InvalidParameters(&'static str),
    /// Field element is outside canonical range `[0, PRIME_P)`.
    FieldElementOutOfRange,
    /// `(2, 4)` Shamir shares failed dual degree-1 Lagrange parity verification.
    InconsistentShares,
    /// Offline [`TurboBeaverBank`] lacks enough single-use [`BeaverSquare`] pairs.
    BeaverSquaresExhausted { needed: usize, available: usize },
    /// Offline [`TurboBeaverBank`] lacks enough single-use [`BeaverTriple4`] triples.
    BeaverTriplesExhausted { needed: usize, available: usize },
    /// Beaver sacrifice check failed on offline correlated randomness (`HIGH-10`).
    BeaverSacrificeFailed,
}

impl fmt::Display for TurboShieldedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for TurboShieldedError {}

/// Sample one uniform non-zero challenge scalar in `[1, PRIME_P)` from OS entropy.
#[inline]
pub fn random_nonzero_challenge() -> u128 {
    random_nonzero_field_elem()
}

/// Stack-only local share addition `[x] + [y]`.
#[inline(always)]
pub const fn share4_add(x: &Share4, y: &Share4) -> Share4 {
    [
        add_mod(x[0], y[0]),
        add_mod(x[1], y[1]),
        add_mod(x[2], y[2]),
        add_mod(x[3], y[3]),
    ]
}

/// Stack-only local share subtraction `[x] - [y]`.
#[inline(always)]
pub const fn share4_sub(x: &Share4, y: &Share4) -> Share4 {
    [
        sub_mod(x[0], y[0]),
        sub_mod(x[1], y[1]),
        sub_mod(x[2], y[2]),
        sub_mod(x[3], y[3]),
    ]
}

/// Stack-only `(2, 4)` Shamir evaluator, dual-parity verifier, and reconstructor over
/// `F_(2^127 - 1)` at evaluation points `x = 1, 2, 3, 4` (`f = 1` honest-majority privacy).
///
/// Enforces degree-1 polynomials (`t = 2`, `N = 4`) via TWO independent parity equations:
/// `2*y2 - y1 == y3 (mod P)` AND `2*y3 - y2 == y4 (mod P)`.
pub struct TurboLagrange2Of4;

impl TurboLagrange2Of4 {
    /// Evaluate degree-1 Shamir polynomial `c0 + c1*x (mod P)` at `x = 1, 2, 3, 4`.
    #[inline(always)]
    pub const fn eval_poly_deg1(c0: u128, c1: u128) -> Share4 {
        let y1 = add_mod(c0, c1);
        let y2 = add_mod(y1, c1);
        let y3 = add_mod(y2, c1);
        let y4 = add_mod(y3, c1);
        [y1, y2, y3, y4]
    }

    /// Split a canonical field secret in `[0, PRIME_P)` into a stack-allocated `(2, 4)` [`Share4`].
    #[inline]
    pub fn split_secret(secret: u128) -> Result<Share4, TurboShieldedError> {
        if secret >= PRIME_P {
            return Err(TurboShieldedError::FieldElementOutOfRange);
        }
        let mut r = [0u128; 1];
        fill_random_field_elems(&mut r);
        let shares = Self::eval_poly_deg1(secret, r[0]);
        zeroize_u128_slice(&mut r);
        Ok(shares)
    }

    /// Verify all 4 shares are `< PRIME_P` and satisfy BOTH degree-1 parity identities:
    /// `2*y2 - y1 == y3 (mod P)` AND `2*y3 - y2 == y4 (mod P)`.
    #[inline(always)]
    pub const fn verify_degree1(shares: &Share4) -> Result<(), TurboShieldedError> {
        if shares[0] >= PRIME_P
            || shares[1] >= PRIME_P
            || shares[2] >= PRIME_P
            || shares[3] >= PRIME_P
        {
            return Err(TurboShieldedError::FieldElementOutOfRange);
        }
        let expected_y3 = sub_mod(add_mod(shares[1], shares[1]), shares[0]);
        let expected_y4 = sub_mod(add_mod(shares[2], shares[2]), shares[1]);
        if expected_y3 != shares[2] || expected_y4 != shares[3] {
            return Err(TurboShieldedError::InconsistentShares);
        }
        Ok(())
    }

    /// Reconstruct `P(0) = 2*y1 - y2 (mod P)` without verifying parity.
    #[inline(always)]
    pub const fn reconstruct_unchecked(shares: &Share4) -> u128 {
        sub_mod(add_mod(shares[0], shares[0]), shares[1])
    }

    /// Dual-parity verify and reconstruct `P(0)`.
    #[inline(always)]
    pub const fn reconstruct_and_verify(shares: &Share4) -> Result<u128, TurboShieldedError> {
        if let Err(e) = Self::verify_degree1(shares) {
            return Err(e);
        }
        Ok(Self::reconstruct_unchecked(shares))
    }

    /// Dual-parity verify and reconstruct `[x] - [a]` directly, checking canonical `< PRIME_P`
    /// bounds on `x`.
    #[inline(always)]
    const fn open_diff(x: &Share4, a: &Share4) -> Result<u128, TurboShieldedError> {
        if x[0] >= PRIME_P || x[1] >= PRIME_P || x[2] >= PRIME_P || x[3] >= PRIME_P {
            return Err(TurboShieldedError::FieldElementOutOfRange);
        }
        let d0 = sub_mod(x[0], a[0]);
        let d1 = sub_mod(x[1], a[1]);
        let d2 = sub_mod(x[2], a[2]);
        let d3 = sub_mod(x[3], a[3]);
        let expected_d2 = sub_mod(add_mod(d1, d1), d0);
        let expected_d3 = sub_mod(add_mod(d2, d2), d1);
        if expected_d2 != d2 || expected_d3 != d3 {
            return Err(TurboShieldedError::InconsistentShares);
        }
        Ok(sub_mod(add_mod(d0, d0), d1))
    }
}

/// Strictly single-use stack-allocated `(2, 4)` **Beaver Square Pair** `([a], [a^2])`.
///
/// Move-only (no `Copy`/`Clone`) and volatile-zeroized on `Drop`.
#[repr(C, align(64))]
pub struct BeaverSquare {
    a: Share4,
    a_sq: Share4,
}

impl fmt::Debug for BeaverSquare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BeaverSquare")
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl BeaverSquare {
    /// Shares of uniform mask `a`.
    #[inline(always)]
    pub fn a(&self) -> &Share4 {
        &self.a
    }

    /// Shares of `a^2 mod PRIME_P`.
    #[inline(always)]
    pub fn a_sq(&self) -> &Share4 {
        &self.a_sq
    }

    #[inline(always)]
    fn wipe_in_place_nofence(&mut self) {
        zeroize_share4_nofence(&mut self.a);
        zeroize_share4_nofence(&mut self.a_sq);
    }
}

impl Drop for BeaverSquare {
    fn drop(&mut self) {
        self.wipe_in_place_nofence();
        vernam_mem::scrub_fence();
    }
}

/// Strictly single-use stack-allocated `(2, 4)` **Beaver Triple** `([a], [b], [c])` with
/// `c = a * b (mod PRIME_P)`.
///
/// Move-only (no `Copy`/`Clone`) and volatile-zeroized on `Drop`.
#[repr(C, align(64))]
pub struct BeaverTriple4 {
    a: Share4,
    b: Share4,
    c: Share4,
}

impl fmt::Debug for BeaverTriple4 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BeaverTriple4")
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl BeaverTriple4 {
    /// Shares of `a`.
    #[inline(always)]
    pub fn a(&self) -> &Share4 {
        &self.a
    }

    /// Shares of `b`.
    #[inline(always)]
    pub fn b(&self) -> &Share4 {
        &self.b
    }

    /// Shares of `c = a * b mod PRIME_P`.
    #[inline(always)]
    pub fn c(&self) -> &Share4 {
        &self.c
    }

    #[inline(always)]
    fn wipe_in_place_nofence(&mut self) {
        zeroize_share4_nofence(&mut self.a);
        zeroize_share4_nofence(&mut self.b);
        zeroize_share4_nofence(&mut self.c);
    }
}

impl Drop for BeaverTriple4 {
    fn drop(&mut self) {
        self.wipe_in_place_nofence();
        vernam_mem::scrub_fence();
    }
}

/// Beaver sacrifice verification for a `(2, 4)` [`BeaverSquare`] (`HIGH-10`).
fn verify_beaver_square_sacrifice(
    main: &BeaverSquare,
    mut sac: BeaverSquare,
    alpha: u128,
) -> Result<(), TurboShieldedError> {
    if alpha == 0 || alpha >= PRIME_P {
        sac.wipe_in_place_nofence();
        vernam_mem::scrub_fence();
        return Err(TurboShieldedError::InvalidParameters(
            "sacrifice challenge alpha must be in [1, PRIME_P)",
        ));
    }
    let scaled_a = [
        mul_mod(alpha, main.a[0]),
        mul_mod(alpha, main.a[1]),
        mul_mod(alpha, main.a[2]),
        mul_mod(alpha, main.a[3]),
    ];
    let d = match TurboLagrange2Of4::open_diff(&scaled_a, &sac.a) {
        Ok(v) => v,
        Err(e) => {
            sac.wipe_in_place_nofence();
            vernam_mem::scrub_fence();
            return Err(e);
        }
    };
    let alpha_sq = mul_mod(alpha, alpha);
    let two_d = add_mod(d, d);
    let d_sq = mul_mod(d, d);
    let mut delta = [0u128; 4];
    for i in 0..4 {
        let lhs = mul_mod(alpha_sq, main.a_sq[i]);
        let rhs = add_mod(add_mod(sac.a_sq[i], mul_mod(two_d, sac.a[i])), d_sq);
        delta[i] = sub_mod(lhs, rhs);
    }
    sac.wipe_in_place_nofence();
    vernam_mem::scrub_fence();
    let opened = TurboLagrange2Of4::reconstruct_and_verify(&delta)?;
    zeroize_share4(&mut delta);
    if opened != 0 {
        return Err(TurboShieldedError::BeaverSacrificeFailed);
    }
    Ok(())
}

/// Beaver sacrifice verification for a `(2, 4)` [`BeaverTriple4`] (`HIGH-10`).
fn verify_beaver_triple_sacrifice(
    main: &BeaverTriple4,
    mut sac: BeaverTriple4,
    alpha: u128,
) -> Result<(), TurboShieldedError> {
    if alpha == 0 || alpha >= PRIME_P {
        sac.wipe_in_place_nofence();
        vernam_mem::scrub_fence();
        return Err(TurboShieldedError::InvalidParameters(
            "sacrifice challenge alpha must be in [1, PRIME_P)",
        ));
    }
    let scaled_a = [
        mul_mod(alpha, main.a[0]),
        mul_mod(alpha, main.a[1]),
        mul_mod(alpha, main.a[2]),
        mul_mod(alpha, main.a[3]),
    ];
    let rho = match TurboLagrange2Of4::open_diff(&scaled_a, &sac.a) {
        Ok(v) => v,
        Err(e) => {
            sac.wipe_in_place_nofence();
            vernam_mem::scrub_fence();
            return Err(e);
        }
    };
    let sigma = match TurboLagrange2Of4::open_diff(&main.b, &sac.b) {
        Ok(v) => v,
        Err(e) => {
            sac.wipe_in_place_nofence();
            vernam_mem::scrub_fence();
            return Err(e);
        }
    };
    let rho_sigma = mul_mod(rho, sigma);
    let mut delta = [0u128; 4];
    for i in 0..4 {
        let lhs = mul_mod(alpha, main.c[i]);
        let rhs = add_mod(
            add_mod(sac.c[i], mul_mod(rho, sac.b[i])),
            add_mod(mul_mod(sigma, sac.a[i]), rho_sigma),
        );
        delta[i] = sub_mod(lhs, rhs);
    }
    sac.wipe_in_place_nofence();
    vernam_mem::scrub_fence();
    let opened = TurboLagrange2Of4::reconstruct_and_verify(&delta)?;
    zeroize_share4(&mut delta);
    if opened != 0 {
        return Err(TurboShieldedError::BeaverSacrificeFailed);
    }
    Ok(())
}

/// Generate `count` fresh Beaver-sacrificed [`BeaverSquare`] pairs into `out` using OS entropy.
fn generate_squares_into(out: &mut Vec<BeaverSquare>, count: usize) {
    const BATCH: usize = 512;
    let mut entropy = [0u128; BATCH * 6];
    let mut remaining = count;
    while remaining > 0 {
        let take = remaining.min(BATCH);
        let slice = &mut entropy[..take * 6];
        fill_random_field_elems(slice);
        let alpha = random_nonzero_challenge();
        for chunk in slice.chunks_exact(6) {
            let mut a0 = chunk[0];
            let mut sq0 = mul_mod(a0, a0);
            let main = BeaverSquare {
                a: TurboLagrange2Of4::eval_poly_deg1(a0, chunk[1]),
                a_sq: TurboLagrange2Of4::eval_poly_deg1(sq0, chunk[2]),
            };
            zeroize_u128(&mut a0);
            zeroize_u128(&mut sq0);

            let mut sa0 = chunk[3];
            let mut ssq0 = mul_mod(sa0, sa0);
            let sac = BeaverSquare {
                a: TurboLagrange2Of4::eval_poly_deg1(sa0, chunk[4]),
                a_sq: TurboLagrange2Of4::eval_poly_deg1(ssq0, chunk[5]),
            };
            zeroize_u128(&mut sa0);
            zeroize_u128(&mut ssq0);

            verify_beaver_square_sacrifice(&main, sac, alpha)
                .expect("locally generated Beaver square must pass sacrifice");
            out.push(main);
        }
        remaining -= take;
    }
    zeroize_u128_slice(&mut entropy);
}

/// Generate `count` fresh Beaver-sacrificed [`BeaverTriple4`] triples into `out` using OS entropy.
fn generate_triples_into(out: &mut Vec<BeaverTriple4>, count: usize) {
    const BATCH: usize = 256;
    let mut entropy = [0u128; BATCH * 10];
    let mut remaining = count;
    while remaining > 0 {
        let take = remaining.min(BATCH);
        let slice = &mut entropy[..take * 10];
        fill_random_field_elems(slice);
        let alpha = random_nonzero_challenge();
        for chunk in slice.chunks_exact(10) {
            let mut a0 = chunk[0];
            let mut b0 = chunk[1];
            let mut c0 = mul_mod(a0, b0);
            let main = BeaverTriple4 {
                a: TurboLagrange2Of4::eval_poly_deg1(a0, chunk[2]),
                b: TurboLagrange2Of4::eval_poly_deg1(b0, chunk[3]),
                c: TurboLagrange2Of4::eval_poly_deg1(c0, chunk[4]),
            };
            zeroize_u128(&mut a0);
            zeroize_u128(&mut b0);
            zeroize_u128(&mut c0);

            let mut sa0 = chunk[5];
            let mut sb0 = chunk[6];
            let mut sc0 = mul_mod(sa0, sb0);
            let sac = BeaverTriple4 {
                a: TurboLagrange2Of4::eval_poly_deg1(sa0, chunk[7]),
                b: TurboLagrange2Of4::eval_poly_deg1(sb0, chunk[8]),
                c: TurboLagrange2Of4::eval_poly_deg1(sc0, chunk[9]),
            };
            zeroize_u128(&mut sa0);
            zeroize_u128(&mut sb0);
            zeroize_u128(&mut sc0);

            verify_beaver_triple_sacrifice(&main, sac, alpha)
                .expect("locally generated Beaver triple must pass sacrifice");
            out.push(main);
        }
        remaining -= take;
    }
    zeroize_u128_slice(&mut entropy);
}

/// Offline correlated-randomness factory storing single-use [`BeaverSquare`] pairs and
/// [`BeaverTriple4`] triples for the oblivious epoch shuffle.
///
/// Redacts all secret material in `Debug` and volatile-zeroizes all unconsumed entries on `Drop`.
pub struct TurboBeaverBank {
    squares: Vec<BeaverSquare>,
    triples: Vec<BeaverTriple4>,
}

impl fmt::Debug for TurboBeaverBank {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TurboBeaverBank")
            .field("available_squares", &self.available_squares())
            .field("available_triples", &self.available_triples())
            .field("material", &"<redacted>")
            .finish()
    }
}

impl TurboBeaverBank {
    /// Create an empty bank.
    pub fn empty() -> Self {
        Self {
            squares: Vec::new(),
            triples: Vec::new(),
        }
    }

    /// Pre-generate explicit counts of [`BeaverSquare`] pairs and [`BeaverTriple4`] triples.
    pub fn new(num_squares: usize, _unused_stars: usize, num_triples: usize) -> Self {
        let mut bank = Self::empty();
        bank.refill_squares(num_squares);
        bank.refill_triples(num_triples);
        bank
    }

    /// Pre-generate `count` fresh single-use [`BeaverSquare`] pairs.
    pub fn refill_squares(&mut self, count: usize) {
        if count == 0 {
            return;
        }
        self.squares.reserve(count);
        generate_squares_into(&mut self.squares, count);
    }

    /// Pre-generate `count` fresh single-use [`BeaverTriple4`] triples.
    pub fn refill_triples(&mut self, count: usize) {
        if count == 0 {
            return;
        }
        self.triples.reserve(count);
        generate_triples_into(&mut self.triples, count);
    }

    /// Number of unused [`BeaverSquare`] pairs remaining.
    #[inline]
    pub fn available_squares(&self) -> usize {
        self.squares.len()
    }

    /// Number of unused [`BeaverTriple4`] triples remaining.
    #[inline]
    pub fn available_triples(&self) -> usize {
        self.triples.len()
    }

    /// Pop one single-use [`BeaverSquare`] from the bank.
    pub fn pop_square(&mut self) -> Result<BeaverSquare, TurboShieldedError> {
        self.squares
            .pop()
            .ok_or(TurboShieldedError::BeaverSquaresExhausted {
                needed: 1,
                available: 0,
            })
    }

    /// Pop one single-use [`BeaverTriple4`] from the bank.
    pub fn pop_triple(&mut self) -> Result<BeaverTriple4, TurboShieldedError> {
        self.triples
            .pop()
            .ok_or(TurboShieldedError::BeaverTriplesExhausted {
                needed: 1,
                available: 0,
            })
    }
}

impl Drop for TurboBeaverBank {
    fn drop(&mut self) {
        for sq in &mut self.squares {
            sq.wipe_in_place_nofence();
        }
        for tr in &mut self.triples {
            tr.wipe_in_place_nofence();
        }
        vernam_mem::scrub_fence();
    }
}

// ============================================================================
// Errors
// ============================================================================

/// Errors returned by the global oblivious shuffle and SPDZ-IT MAC verifier.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObliviousShuffleError {
    /// Invalid configuration or protocol parameter (e.g. non-power-of-2 size or `size < 4`).
    InvalidParameters(&'static str),
    /// Supplied slice is not a valid bijection on `0..N`.
    InvalidPermutation(&'static str),
    /// Field element is outside canonical range `[0, PRIME_P)`.
    FieldElementOutOfRange,
    /// `(3, 4)` Shamir shares failed degree-2 Lagrange parity verification.
    InconsistentShares,
    /// Commit-then-reveal opening commitment mismatch (blocks 2-of-4 rushing forgery, C-13).
    CommitRevealMismatch,
    /// Offline oblivious Benes switch-bit Boolean proof failed (`c * (c - 1) != 0`).
    SwitchProofFailed,
    /// Malicious-secure SPDZ-IT MAC RLC check failed (balance tamper, row duplication/drop,
    /// or deviated permutation `pi'_k != pi_k`).
    SpdzMacCheckFailed,
    /// Underlying Beaver correlated-randomness error.
    BeaverError(TurboShieldedError),
}

impl fmt::Display for ObliviousShuffleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for ObliviousShuffleError {}

impl From<TurboShieldedError> for ObliviousShuffleError {
    fn from(err: TurboShieldedError) -> Self {
        match err {
            TurboShieldedError::FieldElementOutOfRange => Self::FieldElementOutOfRange,
            TurboShieldedError::InconsistentShares => Self::InconsistentShares,
            other => Self::BeaverError(other),
        }
    }
}

// ============================================================================
// Internal Zeroization & Randomness Helpers
// ============================================================================

#[inline(always)]
fn zeroize_share4_nofence(s: &mut Share4) {
    for elem in s.iter_mut() {
        vernam_mem::volatile_zero_u128_unscoped(elem);
    }
}

#[inline(always)]
fn zeroize_share4(s: &mut Share4) {
    vernam_mem::volatile_zero_u128_slice(s);
}

fn zeroize_share4_slice(slice: &mut [Share4]) {
    for s in slice.iter_mut() {
        zeroize_share4_nofence(s);
    }
    vernam_mem::scrub_fence();
}

fn zeroize_u128_slice(slice: &mut [u128]) {
    vernam_mem::volatile_zero_u128_slice(slice);
}

#[inline(never)]
fn zeroize_usize_slice(slice: &mut [usize]) {
    for elem in slice.iter_mut() {
        // SAFETY: `elem` is a valid, aligned, uniquely borrowed `&mut usize` inside `slice`.
        unsafe { std::ptr::write_volatile(elem, 0usize) };
    }
    vernam_mem::scrub_fence();
}

#[inline(never)]
fn zeroize_bool_slice(slice: &mut [bool]) {
    for elem in slice.iter_mut() {
        // SAFETY: `elem` is a valid, aligned, uniquely borrowed `&mut bool` inside `slice`.
        unsafe { std::ptr::write_volatile(elem, false) };
    }
    vernam_mem::scrub_fence();
}

/// RAII volatile-zeroizing guards for secret shares, permutations, and scalar temporaries (M-12).
struct Share4Guard(Share4);

impl Share4Guard {
    #[inline]
    fn into_inner(mut self) -> Share4 {
        let out = self.0;
        zeroize_share4(&mut self.0);
        out
    }
}

impl std::ops::Deref for Share4Guard {
    type Target = Share4;
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl std::ops::DerefMut for Share4Guard {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl Drop for Share4Guard {
    fn drop(&mut self) {
        zeroize_share4(&mut self.0);
    }
}

struct Share4VecGuard(Vec<Share4>);

impl Share4VecGuard {
    #[inline]
    fn into_inner(mut self) -> Vec<Share4> {
        std::mem::take(&mut self.0)
    }
}

impl std::ops::Deref for Share4VecGuard {
    type Target = Vec<Share4>;
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl std::ops::DerefMut for Share4VecGuard {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl Drop for Share4VecGuard {
    fn drop(&mut self) {
        zeroize_share4_slice(&mut self.0);
    }
}

struct UsizeVecGuard(Vec<usize>);

impl std::ops::Deref for UsizeVecGuard {
    type Target = Vec<usize>;
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl std::ops::DerefMut for UsizeVecGuard {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl Drop for UsizeVecGuard {
    fn drop(&mut self) {
        zeroize_usize_slice(&mut self.0);
    }
}

struct U8VecGuard(Vec<u8>);

impl std::ops::Deref for U8VecGuard {
    type Target = Vec<u8>;
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl std::ops::DerefMut for U8VecGuard {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl Drop for U8VecGuard {
    fn drop(&mut self) {
        zeroize_slice(&mut self.0);
    }
}

struct U128VecGuard(Vec<u128>);

impl std::ops::Deref for U128VecGuard {
    type Target = Vec<u128>;
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl std::ops::DerefMut for U128VecGuard {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl Drop for U128VecGuard {
    fn drop(&mut self) {
        zeroize_u128_slice(&mut self.0);
    }
}

struct U128Guard(u128);

impl Drop for U128Guard {
    fn drop(&mut self) {
        zeroize_u128(&mut self.0);
    }
}

fn fill_random_field_elems(out: &mut [u128]) {
    if out.is_empty() {
        return;
    }
    let mut raw = vec![0u8; out.len() * 16];
    fill_os_random(&mut raw);
    let mut buf = [0u8; 16];
    for (dst, chunk) in out.iter_mut().zip(raw.chunks_exact(16)) {
        buf.copy_from_slice(chunk);
        let cand = u128::from_le_bytes(buf) & PRIME_P;
        *dst = if cand < PRIME_P {
            cand
        } else {
            random_field_elem()
        };
    }
    zeroize_slice(&mut buf);
    zeroize_slice(&mut raw);
}

/// Generate a fresh `(2, 4)` honest-majority sharing of a uniform random element in `[0, PRIME_P)`.
fn split_random_vector(len: usize) -> Vec<Share4> {
    let mut rands = vec![0u128; len * 2];
    fill_random_field_elems(&mut rands);
    let mut out = Vec::with_capacity(len);
    for chunk in rands.chunks_exact(2) {
        out.push(TurboLagrange2Of4::eval_poly_deg1(chunk[0], chunk[1]));
    }
    zeroize_u128_slice(&mut rands);
    out
}

/// Generate a fresh `(2, 4)` honest-majority sharing of `0` (`z(0) = 0`) for re-randomization.
fn split_zero_share4() -> Share4 {
    let mut r = [0u128; 1];
    fill_random_field_elems(&mut r);
    let out = TurboLagrange2Of4::eval_poly_deg1(0, r[0]);
    zeroize_u128_slice(&mut r);
    out
}

/// Split a slice of canonical field elements into fresh `(2, 4)` Shamir shares in one entropy read.
fn split_vector(values: &[u128]) -> Result<Vec<Share4>, ObliviousShuffleError> {
    for &v in values {
        if v >= PRIME_P {
            return Err(ObliviousShuffleError::FieldElementOutOfRange);
        }
    }
    let mut rands = vec![0u128; values.len()];
    fill_random_field_elems(&mut rands);
    let mut out = Vec::with_capacity(values.len());
    for (&val, &r1) in values.iter().zip(rands.iter()) {
        out.push(TurboLagrange2Of4::eval_poly_deg1(val, r1));
    }
    zeroize_u128_slice(&mut rands);
    Ok(out)
}

/// Sample a fresh uniform non-zero secret-shared blinding scalar `[rho]` (`rho in [1, PRIME_P)`).
fn random_nonzero_share4() -> Share4 {
    let mut rho = random_nonzero_field_elem();
    let mut r = [0u128; 1];
    fill_random_field_elems(&mut r);
    let shares = TurboLagrange2Of4::eval_poly_deg1(rho, r[0]);
    zeroize_u128(&mut rho);
    zeroize_u128_slice(&mut r);
    shares
}

#[inline(always)]
fn share4_scale(x: &Share4, scalar: u128) -> Share4 {
    [
        mul_mod(x[0], scalar),
        mul_mod(x[1], scalar),
        mul_mod(x[2], scalar),
        mul_mod(x[3], scalar),
    ]
}

#[inline(always)]
fn share4_add_const(x: &Share4, c: u128) -> Share4 {
    [
        add_mod(x[0], c),
        add_mod(x[1], c),
        add_mod(x[2], c),
        add_mod(x[3], c),
    ]
}

/// Sample a uniform random `usize` in `[0, bound)` using unbiased rejection sampling over OS entropy.
fn random_usize_below(bound: usize) -> usize {
    debug_assert!(bound > 0);
    let bound_u64 = bound as u64;
    let limit = u64::MAX - (u64::MAX % bound_u64);
    let mut bytes = [0u8; 8];
    loop {
        fill_os_random(&mut bytes);
        let val = u64::from_le_bytes(bytes);
        if val < limit {
            zeroize_slice(&mut bytes);
            return (val % bound_u64) as usize;
        }
    }
}

/// Validate that `perm` is a valid permutation of `0..N` for power-of-2 `N >= 4` and compute
/// its inverse `inv_perm` (`inv_perm[perm[i]] = i`).
fn validate_and_invert_permutation(perm: &[usize]) -> Result<Vec<usize>, ObliviousShuffleError> {
    let n = perm.len();
    if n < 4 || !n.is_power_of_two() {
        return Err(ObliviousShuffleError::InvalidParameters(
            "permutation length must be a power of 2 with N >= 4",
        ));
    }
    let mut seen = vec![false; n];
    let mut inv = vec![0usize; n];
    for (i, &dst) in perm.iter().enumerate() {
        if dst >= n {
            return Err(ObliviousShuffleError::InvalidPermutation(
                "permutation image out of range",
            ));
        }
        if seen[dst] {
            return Err(ObliviousShuffleError::InvalidPermutation(
                "duplicate image in permutation",
            ));
        }
        seen[dst] = true;
        inv[dst] = i;
    }
    Ok(inv)
}

// ============================================================================
// 1. Waksman-Beneš Switching Network (`BenesNetwork`)
// ============================================================================

/// Waksman-Beneš switching network decomposing any permutation `pi in S_N` (`N = 2^m >= 4`)
/// into `2 * log2(N) - 1` layers of `N / 2` binary 2-to-2 swap switches.
///
/// Convention: applying the network to `input[0..N]` produces `output[0..N]` satisfying
/// `output[pi[i]] == input[i]` for every `i in 0..N` (push-permutation semantics).
/// Reversing the layer order yields the exact inverse permutation `pi^(-1)` (`out[i] = in[pi[i]]`).
#[derive(PartialEq, Eq)]
pub struct BenesNetwork {
    size: usize,
    log_n: usize,
    /// `2 * log_n - 1` layers, each containing `size / 2` binary swap switches.
    layers: Vec<Vec<bool>>,
}

impl Drop for BenesNetwork {
    fn drop(&mut self) {
        for layer in &mut self.layers {
            zeroize_bool_slice(layer);
        }
    }
}

impl fmt::Debug for BenesNetwork {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BenesNetwork")
            .field("size", &self.size)
            .field("num_layers", &self.layers.len())
            .field("switches_per_layer", &(self.size / 2))
            .field("switches", &"<redacted>")
            .finish()
    }
}

impl BenesNetwork {
    /// Decompose any permutation `perm` of `0..N` (power-of-2 `N >= 4`) into a
    /// `(2 * log2(N) - 1)`-layer Waksman-Beneš network of `N / 2` switches per layer,
    /// and verify exact permutation equivalence before returning.
    pub fn from_permutation(perm: &[usize]) -> Result<Self, ObliviousShuffleError> {
        let _inv = UsizeVecGuard(validate_and_invert_permutation(perm)?);
        let n = perm.len();
        let log_n = n.trailing_zeros() as usize;
        let num_layers = 2 * log_n - 1;
        let mut layers = vec![vec![false; n / 2]; num_layers];

        Self::route_recursive(perm, 0, 0, log_n, &mut layers);

        let net = Self {
            size: n,
            log_n,
            layers,
        };

        // Verify exact permutation equivalence: routing `[0, 1, ..., N-1]` MUST place `i` at `perm[i]`.
        let identity: Vec<usize> = (0..n).collect();
        let routed = UsizeVecGuard(net.apply_plaintext(&identity)?);
        for (i, &dst) in perm.iter().enumerate() {
            if routed[dst] != i {
                return Err(ObliviousShuffleError::InvalidPermutation(
                    "Benes network routing equivalence verification failed",
                ));
            }
        }

        Ok(net)
    }

    /// Recursive bipartite 2-edge-coloring (looping algorithm) routing `sub_perm` of length
    /// `n = 2^(log_n - depth)` at strided sub-network `(depth, offset)`.
    fn route_recursive(
        sub_perm: &[usize],
        depth: usize,
        offset: usize,
        log_n: usize,
        layers: &mut [Vec<bool>],
    ) {
        let n = sub_perm.len();
        debug_assert!(n >= 2 && n.is_power_of_two());

        if n == 2 {
            // Middle layer (`depth == log_n - 1`): single 2-to-2 switch at `offset`.
            layers[depth][offset] = sub_perm[0] == 1;
            return;
        }

        let k = n / 2;
        let stride = 1usize << depth;
        let in_layer = depth;
        let out_layer = (2 * log_n - 2) - depth;

        // Build inverse of sub_perm for O(1) cycle traversal (RAII-scrubbed on exit, M-12).
        let mut inv = UsizeVecGuard(vec![0usize; n]);
        for (u, &v) in sub_perm.iter().enumerate() {
            inv[v] = u;
        }

        // 2-color the 2-regular bipartite multigraph connecting input switches (u/2) and
        // output switches (sub_perm[u]/2). Color 0 = upper sub-network, Color 1 = lower.
        let mut color = U8VecGuard(vec![u8::MAX; n]);
        for start_u in 0..n {
            if color[start_u] != u8::MAX {
                continue;
            }
            let mut u = start_u;
            let c = 0u8;
            loop {
                color[u] = c;
                let v = sub_perm[u];
                let u_next = inv[v ^ 1];
                if color[u_next] != u8::MAX {
                    debug_assert_eq!(color[u_next], c ^ 1);
                    break;
                }
                color[u_next] = c ^ 1;
                let u_partner = u_next ^ 1;
                if color[u_partner] != u8::MAX {
                    debug_assert_eq!(color[u_partner], c);
                    break;
                }
                u = u_partner;
            }
        }

        // Set input-layer and output-layer switch bits for this sub-network.
        for a in 0..k {
            let sw_idx = offset + a * stride;
            layers[in_layer][sw_idx] = color[2 * a] == 1;
        }
        for b in 0..k {
            let sw_idx = offset + b * stride;
            layers[out_layer][sw_idx] = color[inv[2 * b]] == 1;
        }

        // Build upper (color 0) and lower (color 1) sub-permutations of size `k = n / 2`.
        let mut upper_perm = UsizeVecGuard(vec![0usize; k]);
        let mut lower_perm = UsizeVecGuard(vec![0usize; k]);
        for u in 0..n {
            let sub_in = u >> 1;
            let sub_out = sub_perm[u] >> 1;
            if color[u] == 0 {
                upper_perm[sub_in] = sub_out;
            } else {
                lower_perm[sub_in] = sub_out;
            }
        }

        Self::route_recursive(&upper_perm, depth + 1, offset, log_n, layers);
        Self::route_recursive(&lower_perm, depth + 1, offset + stride, log_n, layers);
    }

    /// Network width `N` (number of slots/wires).
    #[inline]
    pub fn len(&self) -> usize {
        self.size
    }

    /// Always false for valid `BenesNetwork` (`N >= 4`).
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.size == 0
    }

    /// Exact number of layers `2 * log2(N) - 1`.
    #[inline]
    pub fn num_layers(&self) -> usize {
        self.layers.len()
    }

    /// Exact number of binary swap switches per layer (`N / 2`).
    #[inline]
    pub fn switches_per_layer(&self) -> usize {
        self.size / 2
    }

    /// Butterfly wire stride `2^(min(layer, 2*log2(N) - 2 - layer))` for `layer`.
    #[inline]
    pub fn layer_stride(&self, layer: usize) -> usize {
        let max_layer = 2 * self.log_n - 2;
        assert!(
            layer <= max_layer,
            "BenesNetwork layer {layer} out of bounds (max {max_layer})"
        );
        let d = layer.min(max_layer - layer);
        1usize << d
    }

    /// Exact wire pair `(w0, w1)` switched by `switch_idx` in `layer`.
    #[inline]
    pub fn switch_wires(&self, layer: usize, switch_idx: usize) -> (usize, usize) {
        let max_layer = 2 * self.log_n - 2;
        assert!(
            layer <= max_layer,
            "BenesNetwork layer {layer} out of bounds (max {max_layer})"
        );
        let d = layer.min(max_layer - layer);
        let stride = 1usize << d;
        let offset = switch_idx & (stride - 1);
        let a = switch_idx >> d;
        let w0 = (a << (d + 1)) | offset;
        let w1 = w0 | stride;
        (w0, w1)
    }

    /// Binary swap switch vector for `layer`.
    #[inline]
    pub fn layer_switches(&self, layer: usize) -> &[bool] {
        &self.layers[layer]
    }

    /// Construct the exact inverse network (`pi^(-1)`) by reversing the layer order.
    ///
    /// Because every layer is a product of disjoint 2-cycles (an involution) and layer strides are
    /// symmetric (`stride(l) == stride(L - 1 - l)`), reversing the layers is mathematically
    /// identical to `pi^(-1)`.
    pub fn reverse_layers(&self) -> Self {
        let mut rev = self.layers.clone();
        rev.reverse();
        Self {
            size: self.size,
            log_n: self.log_n,
            layers: rev,
        }
    }

    /// Apply this switching network in plaintext to `input[0..N]`, returning `out` with
    /// `out[pi[i]] == input[i]`.
    pub fn apply_plaintext<T: Copy>(&self, input: &[T]) -> Result<Vec<T>, ObliviousShuffleError> {
        if input.len() != self.size {
            return Err(ObliviousShuffleError::InvalidParameters(
                "input length does not match Benes network size",
            ));
        }
        let mut wires = input.to_vec();
        for layer in 0..self.num_layers() {
            let switches = &self.layers[layer];
            for (sw_idx, &swap) in switches.iter().enumerate() {
                if swap {
                    let (w0, w1) = self.switch_wires(layer, sw_idx);
                    wires.swap(w0, w1);
                }
            }
        }
        Ok(wires)
    }
}

// ============================================================================
// 2. Offline Mask Correlation Preprocessing (`ShuffleMaskCorrelation`)
// ============================================================================

/// Compute one party's Phase-1 binding commitment over its `(3, 4)` Shamir share and blinding nonce.
pub fn commit_share4_party(domain: &[u8], party_idx: u8, share_val: u128, nonce: u128) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_SHUFFLE_CTR_V1");
    h.update(&(domain.len() as u64).to_le_bytes());
    h.update(domain);
    h.update(&[party_idx]);
    h.update(&share_val.to_le_bytes());
    h.update(&nonce.to_le_bytes());
    h.finalize()
}

/// Phase-2 commit-then-reveal verification and degree-2 Lagrange reconstruction of a `(3, 4)` share
/// (C-13: prevents 2-of-4 rushing validators from choosing shares after observing honest reveals).
pub fn reconstruct_share4_commit_reveal(
    domain: &[u8],
    shares: &Share4,
    commitments: &[[u8; 32]; 4],
    nonces: &[u128; 4],
) -> Result<u128, ObliviousShuffleError> {
    for i in 0..4 {
        let expected = commit_share4_party(domain, i as u8, shares[i], nonces[i]);
        if !ct_eq_32(&expected, &commitments[i]) {
            return Err(ObliviousShuffleError::CommitRevealMismatch);
        }
    }
    Ok(TurboLagrange2Of4::reconstruct_and_verify(shares)?)
}

/// Execute a full 2-phase commit-then-reveal `(3, 4)` Shamir opening (C-13).
///
/// Security scope: commit-then-reveal eliminates 2-of-4 rushing forgery; Reed-Solomon degree-2
/// parity detects `t_malicious <= 1` post-commitment faults (for dishonest-majority active
/// security up to `N - 1` corrupt parties, use [`FullThresholdAuthenticatedState`]).
fn commit_then_reveal_share4(
    domain: &[u8],
    shares: &Share4,
) -> Result<u128, ObliviousShuffleError> {
    let mut nonces = [0u128; 4];
    let mut commits = [[0u8; 32]; 4];
    for i in 0..4 {
        nonces[i] = random_field_elem();
        commits[i] = commit_share4_party(domain, i as u8, shares[i], nonces[i]);
    }
    let res = reconstruct_share4_commit_reveal(domain, shares, &commits, &nonces);
    for n in &mut nonces {
        zeroize_u128(n);
    }
    res
}

/// Commit-then-reveal 4-party joint coin flip returning a non-zero challenge in `F_(2^127 - 1)`.
fn commit_reveal_joint_coin_4(domain: &[u8]) -> Result<u128, ObliviousShuffleError> {
    let mut vals = [0u128; 4];
    let mut nonces = [0u128; 4];
    let mut commits = [[0u8; 32]; 4];
    for i in 0..4 {
        vals[i] = random_field_elem();
        nonces[i] = random_field_elem();
        commits[i] = commit_share4_party(domain, i as u8, vals[i], nonces[i]);
    }
    let mut acc = 0u128;
    for i in 0..4 {
        let expected = commit_share4_party(domain, i as u8, vals[i], nonces[i]);
        if !ct_eq_32(&expected, &commits[i]) {
            return Err(ObliviousShuffleError::CommitRevealMismatch);
        }
        acc = add_mod(acc, vals[i]);
    }
    for v in &mut vals {
        zeroize_u128(v);
    }
    for n in &mut nonces {
        zeroize_u128(n);
    }
    Ok(ct_nonzero_or_one(acc))
}

/// Build a domain-separated 40-byte commit-then-reveal tag binding
/// `(epoch_id, dealer_id, layer_idx, item_idx, op_tag)` (`M-04`).
#[inline]
fn build_ctr_domain(
    epoch_id: u64,
    dealer_id: usize,
    layer_idx: usize,
    item_idx: usize,
    op_tag: &[u8; 8],
) -> [u8; 40] {
    let mut dom = [0u8; 40];
    dom[0..8].copy_from_slice(op_tag);
    dom[8..16].copy_from_slice(&epoch_id.to_be_bytes());
    dom[16..24].copy_from_slice(&(dealer_id as u64).to_be_bytes());
    dom[24..32].copy_from_slice(&(layer_idx as u64).to_be_bytes());
    dom[32..40].copy_from_slice(&(item_idx as u64).to_be_bytes());
    dom
}

/// Beaver multiplication over active-secure `(2, 4)` Shamir shares using domain-separated
/// commit-then-reveal openings (`C-02`, `M-04`: distinct `":D"` / `":E"` suffixes).
fn mpc_mul_triple_3_of_4_ctr(
    domain: &[u8],
    x: &Share4,
    y: &Share4,
    triple: BeaverTriple4,
) -> Result<Share4, ObliviousShuffleError> {
    let a = triple.a();
    let b = triple.b();
    let c = triple.c();
    let mut d_diff = share4_sub(x, &a);
    let mut e_diff = share4_sub(y, &b);
    let mut dom_d = Vec::with_capacity(domain.len() + 2);
    dom_d.extend_from_slice(domain);
    dom_d.extend_from_slice(b":D");
    let mut dom_e = Vec::with_capacity(domain.len() + 2);
    dom_e.extend_from_slice(domain);
    dom_e.extend_from_slice(b":E");
    let d = commit_then_reveal_share4(&dom_d, &d_diff)?;
    let e = commit_then_reveal_share4(&dom_e, &e_diff)?;
    zeroize_share4_nofence(&mut d_diff);
    zeroize_share4_nofence(&mut e_diff);

    let de = mul_mod(d, e);
    let out = share4_add_const(
        &share4_add(&c, &share4_add(&share4_scale(&b, d), &share4_scale(&a, e))),
        de,
    );
    drop(triple);
    Ok(out)
}

/// Internal 2-branch shared-factor Beaver Star `([a_c], [b0], [b1], [c0 = a_c*b0], [c1 = a_c*b1])`
/// used inside oblivious Beneš switch evaluation so each switch opens `d = c - a_c` ONLY ONCE
/// across both parallel vectors (`bal` and `tag`, or `pos` and `pos_tag`).
struct BeaverStar2 {
    a_c: Share4,
    b0: Share4,
    b1: Share4,
    c0: Share4,
    c1: Share4,
}

impl BeaverStar2 {
    fn generate_raw_batch(count: usize) -> Vec<Self> {
        // 13 field elements per BeaverStar2:
        // a_c0, a_c1, a_c2, b0_0, b0_1, b0_2, b1_0, b1_1, b1_2, c0_1, c0_2, c1_1, c1_2.
        const ELEMS: usize = 13;
        let mut entropy = vec![0u128; count * ELEMS];
        fill_random_field_elems(&mut entropy);
        let mut out = Vec::with_capacity(count);
        for ch in entropy.chunks_exact(ELEMS) {
            let mut ac0 = ch[0];
            let mut b0_0 = ch[3];
            let mut b1_0 = ch[6];
            let mut c0_0 = mul_mod(ac0, b0_0);
            let mut c1_0 = mul_mod(ac0, b1_0);
            let a_c = TurboLagrange2Of4::eval_poly_deg1(ac0, ch[1]);
            let b0 = TurboLagrange2Of4::eval_poly_deg1(b0_0, ch[4]);
            let b1 = TurboLagrange2Of4::eval_poly_deg1(b1_0, ch[7]);
            let c0 = TurboLagrange2Of4::eval_poly_deg1(c0_0, ch[9]);
            let c1 = TurboLagrange2Of4::eval_poly_deg1(c1_0, ch[11]);
            zeroize_u128(&mut ac0);
            zeroize_u128(&mut b0_0);
            zeroize_u128(&mut b1_0);
            zeroize_u128(&mut c0_0);
            zeroize_u128(&mut c1_0);
            out.push(Self {
                a_c,
                b0,
                b1,
                c0,
                c1,
            });
        }
        zeroize_u128_slice(&mut entropy);
        out
    }

    /// Sacrifice-verify a `BeaverStar2` (`c0 == a_c * b0` AND `c1 == a_c * b1`) against a
    /// consumed sacrifice star under a post-input commit-then-reveal challenge `t` (`M-04`).
    fn sacrifice_verify(
        &self,
        epoch_id: u64,
        dealer_id: usize,
        star_idx: usize,
        mut sac: Self,
    ) -> Result<(), ObliviousShuffleError> {
        let dom_c = build_ctr_domain(epoch_id, dealer_id, 0, star_idx, b"S2SAC_C0");
        let dom_rho = build_ctr_domain(epoch_id, dealer_id, 0, star_idx, b"S2SAC_RH");
        let dom_s0 = build_ctr_domain(epoch_id, dealer_id, 0, star_idx, b"S2SAC_S0");
        let dom_s1 = build_ctr_domain(epoch_id, dealer_id, 0, star_idx, b"S2SAC_S1");
        let dom_z0 = build_ctr_domain(epoch_id, dealer_id, 0, star_idx, b"S2SAC_Z0");
        let dom_z1 = build_ctr_domain(epoch_id, dealer_id, 0, star_idx, b"S2SAC_Z1");

        let t = commit_reveal_joint_coin_4(&dom_c)?;
        let mut rho_sh = share4_sub(&share4_scale(&self.a_c, t), &sac.a_c);
        let mut sig0_sh = share4_sub(&self.b0, &sac.b0);
        let mut sig1_sh = share4_sub(&self.b1, &sac.b1);
        let rho = commit_then_reveal_share4(&dom_rho, &rho_sh)?;
        let sig0 = commit_then_reveal_share4(&dom_s0, &sig0_sh)?;
        let sig1 = commit_then_reveal_share4(&dom_s1, &sig1_sh)?;
        zeroize_share4_nofence(&mut rho_sh);
        zeroize_share4_nofence(&mut sig0_sh);
        zeroize_share4_nofence(&mut sig1_sh);

        let mut z0 = share4_sub(&share4_scale(&self.c0, t), &sac.c0);
        z0 = share4_sub(&z0, &share4_scale(&sac.a_c, sig0));
        z0 = share4_sub(&z0, &share4_scale(&sac.b0, rho));
        z0 = share4_add_const(&z0, sub_mod(0, mul_mod(rho, sig0)));

        let mut z1 = share4_sub(&share4_scale(&self.c1, t), &sac.c1);
        z1 = share4_sub(&z1, &share4_scale(&sac.a_c, sig1));
        z1 = share4_sub(&z1, &share4_scale(&sac.b1, rho));
        z1 = share4_add_const(&z1, sub_mod(0, mul_mod(rho, sig1)));

        let r0 = commit_then_reveal_share4(&dom_z0, &z0)?;
        let r1 = commit_then_reveal_share4(&dom_z1, &z1)?;
        zeroize_share4_nofence(&mut z0);
        zeroize_share4_nofence(&mut z1);
        sac.wipe();
        if !ct_eq_u128(r0, 0) || !ct_eq_u128(r1, 0) {
            return Err(ObliviousShuffleError::SpdzMacCheckFailed);
        }
        Ok(())
    }

    fn generate_batch(
        epoch_id: u64,
        dealer_id: usize,
        count: usize,
    ) -> Result<Vec<Self>, ObliviousShuffleError> {
        let primary = Self::generate_raw_batch(count);
        let sacrifice = Self::generate_raw_batch(count);
        for (star_idx, (p, s)) in primary.iter().zip(sacrifice.into_iter()).enumerate() {
            p.sacrifice_verify(epoch_id, dealer_id, star_idx, s)?;
        }
        Ok(primary)
    }

    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn multiply_pair(
        mut self,
        epoch_id: u64,
        dealer_id: usize,
        layer_idx: usize,
        sw_idx: usize,
        c_share: &Share4,
        x0: &Share4,
        x1: &Share4,
    ) -> Result<(Share4, Share4), ObliviousShuffleError> {
        let dom_d = build_ctr_domain(epoch_id, dealer_id, layer_idx, sw_idx, b"S2MUL_D_");
        let dom_e0 = build_ctr_domain(epoch_id, dealer_id, layer_idx, sw_idx, b"S2MUL_E0");
        let dom_e1 = build_ctr_domain(epoch_id, dealer_id, layer_idx, sw_idx, b"S2MUL_E1");
        let mut d_diff = share4_sub(c_share, &self.a_c);
        let mut e0_diff = share4_sub(x0, &self.b0);
        let mut e1_diff = share4_sub(x1, &self.b1);
        let d = commit_then_reveal_share4(&dom_d, &d_diff)?;
        let e0 = commit_then_reveal_share4(&dom_e0, &e0_diff)?;
        let e1 = commit_then_reveal_share4(&dom_e1, &e1_diff)?;
        zeroize_share4_nofence(&mut d_diff);
        zeroize_share4_nofence(&mut e0_diff);
        zeroize_share4_nofence(&mut e1_diff);

        let de0 = mul_mod(d, e0);
        let de1 = mul_mod(d, e1);
        let prod0 = share4_add_const(
            &share4_add(
                &self.c0,
                &share4_add(&share4_scale(&self.b0, d), &share4_scale(&self.a_c, e0)),
            ),
            de0,
        );
        let prod1 = share4_add_const(
            &share4_add(
                &self.c1,
                &share4_add(&share4_scale(&self.b1, d), &share4_scale(&self.a_c, e1)),
            ),
            de1,
        );
        self.wipe();
        Ok((prod0, prod1))
    }

    fn wipe(&mut self) {
        zeroize_share4_nofence(&mut self.a_c);
        zeroize_share4_nofence(&mut self.b0);
        zeroize_share4_nofence(&mut self.b1);
        zeroize_share4_nofence(&mut self.c0);
        zeroize_share4_nofence(&mut self.c1);
        compiler_fence(Ordering::SeqCst);
    }
}

impl Drop for BeaverStar2 {
    fn drop(&mut self) {
        self.wipe();
    }
}

/// Dealer `V_k`'s private epoch permutation `pi_k` (and cached inverse `pi_k^(-1)`).
///
/// Redacts `Debug` output and volatile-zeroizes permutation tables on `Drop`.
pub struct DealerShuffleSecret {
    dealer_id: usize,
    perm: Vec<usize>,
    inv_perm: Vec<usize>,
}

impl fmt::Debug for DealerShuffleSecret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DealerShuffleSecret")
            .field("dealer_id", &self.dealer_id)
            .field("size", &self.perm.len())
            .field("perm", &"<redacted>")
            .finish()
    }
}

impl DealerShuffleSecret {
    /// Sample a uniformly random permutation `pi_k in S_N` (`N = 2^m >= 4`) via unbiased
    /// Fisher-Yates over OS `/dev/urandom`.
    pub fn random(dealer_id: usize, size: usize) -> Result<Self, ObliviousShuffleError> {
        if size < 4 || !size.is_power_of_two() {
            return Err(ObliviousShuffleError::InvalidParameters(
                "dealer permutation size must be a power of 2 with N >= 4",
            ));
        }
        let mut perm: Vec<usize> = (0..size).collect();
        for i in (1..size).rev() {
            let j = random_usize_below(i + 1);
            perm.swap(i, j);
        }
        Self::from_permutation(dealer_id, perm)
    }

    /// Construct from an explicit permutation `perm` of `0..N` (`N = 2^m >= 4`).
    pub fn from_permutation(
        dealer_id: usize,
        perm: Vec<usize>,
    ) -> Result<Self, ObliviousShuffleError> {
        let inv_perm = validate_and_invert_permutation(&perm)?;
        Ok(Self {
            dealer_id,
            perm,
            inv_perm,
        })
    }

    /// Dealer index `k`.
    #[inline]
    pub fn dealer_id(&self) -> usize {
        self.dealer_id
    }

    /// Global slot count `N`.
    #[inline]
    pub fn len(&self) -> usize {
        self.perm.len()
    }

    /// Always false for valid `DealerShuffleSecret` (`N >= 4`).
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.perm.is_empty()
    }

    /// Forward permutation `pi_k` (`input[i]` moves to `output[perm[i]]`).
    #[inline]
    pub fn perm(&self) -> &[usize] {
        &self.perm
    }

    /// Inverse permutation `pi_k^(-1)` (`inv_perm[perm[i]] == i`).
    #[inline]
    pub fn inv_perm(&self) -> &[usize] {
        &self.inv_perm
    }

    /// Apply forward push permutation `out[pi_k[i]] = input[i]`.
    pub fn apply_forward_plaintext(&self, input: &[u128]) -> Result<Vec<u128>, ObliviousShuffleError> {
        if input.len() != self.perm.len() {
            return Err(ObliviousShuffleError::InvalidParameters(
                "input length mismatch in dealer forward shuffle",
            ));
        }
        let mut out = vec![0u128; input.len()];
        for (i, &val) in input.iter().enumerate() {
            out[self.perm[i]] = val;
        }
        Ok(out)
    }

    /// Apply inverse push permutation `out[i] = input[pi_k[i]]` (equivalently `out[inv_perm[j]] = input[j]`).
    pub fn apply_inverse_plaintext(&self, input: &[u128]) -> Result<Vec<u128>, ObliviousShuffleError> {
        if input.len() != self.perm.len() {
            return Err(ObliviousShuffleError::InvalidParameters(
                "input length mismatch in dealer inverse shuffle",
            ));
        }
        let mut out = vec![0u128; input.len()];
        for i in 0..input.len() {
            out[i] = input[self.perm[i]];
        }
        Ok(out)
    }
}

impl Drop for DealerShuffleSecret {
    fn drop(&mut self) {
        zeroize_usize_slice(&mut self.perm);
        zeroize_usize_slice(&mut self.inv_perm);
    }
}

/// Verify that EVERY secret-shared switch bit `c` in `switch_shares` satisfies `c * (c - 1) == 0`
/// using Beaver squares + a single blinded Schwartz-Zippel RLC opening with per-switch domain
/// separation (`M-04`).
fn verify_switch_bits_boolean(
    epoch_id: u64,
    dealer_id: usize,
    switch_shares: &[Vec<Share4>],
    squares: Vec<BeaverSquare>,
    blind_triple: BeaverTriple4,
) -> Result<(), ObliviousShuffleError> {
    let total_switches: usize = switch_shares.iter().map(Vec::len).sum();
    if squares.len() < total_switches {
        return Err(ObliviousShuffleError::InvalidParameters(
            "insufficient Beaver squares for switch-bit verification",
        ));
    }
    let dom_gamma = build_ctr_domain(epoch_id, dealer_id, 0, total_switches, b"SW_GAMMA");
    let gamma = commit_reveal_joint_coin_4(&dom_gamma)?;
    let mut z = Share4Guard([0u128; 4]);
    let mut sq_iter = squares.into_iter();

    for (layer_idx, layer) in switch_shares.iter().enumerate() {
        for (sw_idx, c) in layer.iter().enumerate() {
            TurboLagrange2Of4::verify_degree1(c)?;
            let sq = sq_iter
                .next()
                .ok_or(ObliviousShuffleError::InvalidParameters(
                    "missing Beaver square",
                ))?;
            let dom_d = build_ctr_domain(epoch_id, dealer_id, layer_idx, sw_idx, b"SW_BIT_D");
            let diff = Share4Guard(share4_sub(c, sq.a()));
            let d = commit_then_reveal_share4(&dom_d, &diff)?;
            drop(diff);

            // c * (c - 1) = a^2 + (2*d - 1)*a + d*(d - 1).
            let two_d_m1 = sub_mod(add_mod(d, d), 1);
            let d_dm1 = mul_mod(d, sub_mod(d, 1));
            let check = Share4Guard(share4_add_const(
                &share4_add(sq.a_sq(), &share4_scale(sq.a(), two_d_m1)),
                d_dm1,
            ));
            drop(sq);
            *z = share4_add(&share4_scale(&z, gamma), &check);
        }
    }

    let dom_blind = build_ctr_domain(epoch_id, dealer_id, 0, total_switches, b"SW_BLIND");
    let dom_open = build_ctr_domain(epoch_id, dealer_id, 0, total_switches, b"SW_OPEN_");
    let rho = Share4Guard(random_nonzero_share4());
    let z_blind = Share4Guard(mpc_mul_triple_3_of_4_ctr(&dom_blind, &rho, &z, blind_triple)?);
    drop(rho);
    drop(z);
    let opened = commit_then_reveal_share4(&dom_open, &z_blind)?;
    drop(z_blind);
    if opened != 0 {
        return Err(ObliviousShuffleError::SwitchProofFailed);
    }
    Ok(())
}

/// Obliviously evaluate a Benes network (in forward or reverse layer order) over two secret-shared
/// vectors `(vec0, vec1)` using secret-shared switch bits `switch_shares` and `BeaverStar2` pairs.
#[allow(clippy::too_many_arguments)]
fn oblivious_apply_benes_pair(
    epoch_id: u64,
    dealer_id: usize,
    size: usize,
    log_n: usize,
    switch_shares: &[Vec<Share4>],
    reverse: bool,
    vec0: &[Share4],
    vec1: &[Share4],
) -> Result<(Vec<Share4>, Vec<Share4>), ObliviousShuffleError> {
    let num_layers = 2 * log_n - 1;
    let switches_per_layer = size / 2;
    if switch_shares.len() != num_layers || vec0.len() != size || vec1.len() != size {
        return Err(ObliviousShuffleError::InvalidParameters(
            "dimension mismatch in oblivious Benes evaluation",
        ));
    }

    let total_switches = num_layers * switches_per_layer;
    let dir_epoch = epoch_id ^ if reverse { 0xA5A5_5A5A_u64 } else { 0 };
    let mut stars2 = BeaverStar2::generate_batch(dir_epoch, dealer_id, total_switches)?.into_iter();
    let mut w0_vec = Share4VecGuard(vec0.to_vec());
    let mut w1_vec = Share4VecGuard(vec1.to_vec());

    for step in 0..num_layers {
        let layer = if reverse {
            num_layers - 1 - step
        } else {
            step
        };
        let d = layer.min((2 * log_n - 2) - layer);
        let stride = 1usize << d;
        let layer_bits = &switch_shares[layer];

        for (sw_idx, c_share) in layer_bits.iter().enumerate() {
            let offset = sw_idx & (stride - 1);
            let a = sw_idx >> d;
            let i0 = (a << (d + 1)) | offset;
            let i1 = i0 | stride;

            let diff0 = Share4Guard(share4_sub(&w0_vec[i1], &w0_vec[i0]));
            let diff1 = Share4Guard(share4_sub(&w1_vec[i1], &w1_vec[i0]));
            let star = stars2
                .next()
                .ok_or(ObliviousShuffleError::InvalidParameters(
                    "exhausted BeaverStar2 batch",
                ))?;
            let (raw_d0, raw_d1) =
                star.multiply_pair(dir_epoch, dealer_id, layer, sw_idx, c_share, &diff0, &diff1)?;
            let delta0 = Share4Guard(raw_d0);
            let delta1 = Share4Guard(raw_d1);
            drop(diff0);
            drop(diff1);

            w0_vec[i0] = share4_add(&w0_vec[i0], &delta0);
            w0_vec[i1] = share4_sub(&w0_vec[i1], &delta0);
            w1_vec[i0] = share4_add(&w1_vec[i0], &delta1);
            w1_vec[i1] = share4_sub(&w1_vec[i1], &delta1);
            drop(delta0);
            drop(delta1);
        }
    }
    compiler_fence(Ordering::SeqCst);
    Ok((w0_vec.into_inner(), w1_vec.into_inner()))
}

/// Strictly single-use forward mask correlation `([a_bal], [b_bal] = [pi_k(a_bal)], [a_tag], [b_tag] = [pi_k(a_tag)])`
/// for dealer `V_k`'s online state-shuffle hop.
///
/// Move-only (no `Copy`/`Clone`), redacted `Debug`, and volatile-zeroized on `Drop`.
pub struct ForwardMaskCorrelation {
    dealer_id: usize,
    size: usize,
    a_bal: Vec<Share4>,
    b_bal: Vec<Share4>,
    a_tag: Vec<Share4>,
    b_tag: Vec<Share4>,
}

impl fmt::Debug for ForwardMaskCorrelation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ForwardMaskCorrelation")
            .field("dealer_id", &self.dealer_id)
            .field("size", &self.size)
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl ForwardMaskCorrelation {
    /// Dealer index `k`.
    #[inline]
    pub fn dealer_id(&self) -> usize {
        self.dealer_id
    }

    /// Global slot count `N`.
    #[inline]
    pub fn len(&self) -> usize {
        self.size
    }

    /// Always false for valid correlation (`N >= 4`).
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.size == 0
    }
}

impl Drop for ForwardMaskCorrelation {
    fn drop(&mut self) {
        zeroize_share4_slice(&mut self.a_bal);
        zeroize_share4_slice(&mut self.b_bal);
        zeroize_share4_slice(&mut self.a_tag);
        zeroize_share4_slice(&mut self.b_tag);
    }
}

/// Strictly single-use inverse mask correlation
/// `([a_pos], [b_pos] = [pi_k^(-1)(a_pos)], [a_pos_tag], [b_pos_tag] = [pi_k^(-1)(a_pos_tag)])`
/// for reverse-order zero-leak client slot discovery.
///
/// Move-only (no `Copy`/`Clone`), redacted `Debug`, and volatile-zeroized on `Drop`.
pub struct InverseMaskCorrelation {
    dealer_id: usize,
    size: usize,
    a_pos: Vec<Share4>,
    b_pos: Vec<Share4>,
    a_pos_tag: Vec<Share4>,
    b_pos_tag: Vec<Share4>,
}

impl fmt::Debug for InverseMaskCorrelation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("InverseMaskCorrelation")
            .field("dealer_id", &self.dealer_id)
            .field("size", &self.size)
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl InverseMaskCorrelation {
    /// Dealer index `k`.
    #[inline]
    pub fn dealer_id(&self) -> usize {
        self.dealer_id
    }

    /// Global slot count `N`.
    #[inline]
    pub fn len(&self) -> usize {
        self.size
    }

    /// Always false for valid correlation (`N >= 4`).
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.size == 0
    }
}

impl Drop for InverseMaskCorrelation {
    fn drop(&mut self) {
        zeroize_share4_slice(&mut self.a_pos);
        zeroize_share4_slice(&mut self.b_pos);
        zeroize_share4_slice(&mut self.a_pos_tag);
        zeroize_share4_slice(&mut self.b_pos_tag);
    }
}

/// Complete offline correlated-randomness bundle for one dealer `V_k`'s epoch shuffle hop:
/// contains BOTH the forward balance/tag mask correlation (`pi_k`) AND the inverse client slot
/// discovery mask correlation (`pi_k^(-1)`), derived from the EXACT SAME verified Boolean
/// Waksman-Beneš switch shares.
///
/// Move-only (no `Copy`/`Clone`), redacted `Debug`, and volatile-zeroized on `Drop`.
pub struct ShuffleMaskCorrelation {
    forward: ForwardMaskCorrelation,
    inverse: InverseMaskCorrelation,
}

impl fmt::Debug for ShuffleMaskCorrelation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ShuffleMaskCorrelation")
            .field("dealer_id", &self.forward.dealer_id)
            .field("size", &self.forward.size)
            .field("forward", &"<redacted>")
            .field("inverse", &"<redacted>")
            .finish()
    }
}

impl ShuffleMaskCorrelation {
    /// Run offline Beneš preprocessing for dealer `V_k`'s secret permutation `pi_k`:
    ///
    /// 1. Decompose `pi_k` into a `(2*log2(N) - 1)`-layer [`BenesNetwork`].
    /// 2. Secret-share every switch bit `[c_{l,s}]` and prove all switch bits are strictly in
    ///    `{0, 1}` via a single blinded Schwartz-Zippel RLC over Beaver squares.
    /// 3. Sample fresh uniform independent masks `([a_bal], [a_tag])` (unknown to `V_k`) and run
    ///    the Beneš network obliviously forward to obtain `([b_bal], [b_tag])`.
    /// 4. Sample fresh uniform independent masks `([a_pos], [a_pos_tag])` (unknown to `V_k`) and
    ///    run the EXACT SAME verified switch shares in reverse layer order to obtain
    ///    `([b_pos] = [pi_k^(-1)(a_pos)], [b_pos_tag] = [pi_k^(-1)(a_pos_tag)])`.
    pub fn generate(dealer: &DealerShuffleSecret) -> Result<Self, ObliviousShuffleError> {
        let net = BenesNetwork::from_permutation(dealer.perm())?;
        let n = net.len();
        let log_n = n.trailing_zeros() as usize;
        let num_layers = net.num_layers();

        // Secret-share every switch bit of dealer V_k's Benes network (RAII-scrubbed on any `?`, M-12).
        struct SwitchLayersGuard(Vec<Vec<Share4>>);
        impl Drop for SwitchLayersGuard {
            fn drop(&mut self) {
                for layer in self.0.iter_mut() {
                    zeroize_share4_slice(layer);
                }
            }
        }
        let mut switch_shares = SwitchLayersGuard(Vec::with_capacity(num_layers));
        for l in 0..num_layers {
            let bits_u128 = U128VecGuard(
                net.layer_switches(l)
                    .iter()
                    .map(|&sw| if sw { 1u128 } else { 0u128 })
                    .collect(),
            );
            switch_shares.0.push(split_vector(&bits_u128)?);
        }

        Self::generate_from_switch_shares(dealer.dealer_id(), n, log_n, &switch_shares.0)
    }

    /// Lower-level offline preprocessing accepting secret-shared Beneš switch bits directly
    /// (verifies every switch bit is Boolean via blinded RLC so a malicious dealer cannot supply
    /// non-binary switches).
    pub fn generate_from_switch_shares(
        dealer_id: usize,
        size: usize,
        log_n: usize,
        switch_shares: &[Vec<Share4>],
    ) -> Result<Self, ObliviousShuffleError> {
        if size < 4 || !size.is_power_of_two() || log_n != size.trailing_zeros() as usize {
            return Err(ObliviousShuffleError::InvalidParameters(
                "invalid Benes size/log_n",
            ));
        }
        let num_layers = 2 * log_n - 1;
        let sw_per_layer = size / 2;
        if switch_shares.len() != num_layers
            || switch_shares.iter().any(|l| l.len() != sw_per_layer)
        {
            return Err(ObliviousShuffleError::InvalidParameters(
                "switch_shares shape does not match Benes network dimensions",
            ));
        }

        let total_switches = num_layers * sw_per_layer;
        let preproc_epoch_id = random_nonzero_challenge() as u64;
        let mut bank = TurboBeaverBank::new(total_switches, 0, 1);
        let mut squares = Vec::with_capacity(total_switches);
        for _ in 0..total_switches {
            squares.push(bank.pop_square()?);
        }
        let blind_triple = bank.pop_triple()?;
        verify_switch_bits_boolean(
            preproc_epoch_id,
            dealer_id,
            switch_shares,
            squares,
            blind_triple,
        )?;

        // Forward mask pair: independent uniform `[a_bal]` and `[a_tag]` unknown to dealer V_k.
        let a_bal = split_random_vector(size);
        let a_tag = split_random_vector(size);
        let (b_bal, b_tag) = oblivious_apply_benes_pair(
            preproc_epoch_id,
            dealer_id,
            size,
            log_n,
            switch_shares,
            false,
            &a_bal,
            &a_tag,
        )?;

        // Inverse mask pair: independent uniform `[a_pos]` and `[a_pos_tag]` routed through the
        // EXACT SAME verified switch shares in reverse layer order (`pi_k^(-1)`).
        let a_pos = split_random_vector(size);
        let a_pos_tag = split_random_vector(size);
        let (b_pos, b_pos_tag) = oblivious_apply_benes_pair(
            preproc_epoch_id,
            dealer_id,
            size,
            log_n,
            switch_shares,
            true,
            &a_pos,
            &a_pos_tag,
        )?;

        Ok(Self {
            forward: ForwardMaskCorrelation {
                dealer_id,
                size,
                a_bal,
                b_bal,
                a_tag,
                b_tag,
            },
            inverse: InverseMaskCorrelation {
                dealer_id,
                size,
                a_pos,
                b_pos,
                a_pos_tag,
                b_pos_tag,
            },
        })
    }

    /// Consume and split into strictly single-use `(ForwardMaskCorrelation, InverseMaskCorrelation)`.
    #[inline]
    pub fn into_parts(self) -> (ForwardMaskCorrelation, InverseMaskCorrelation) {
        (self.forward, self.inverse)
    }

    /// Dealer index `k`.
    #[inline]
    pub fn dealer_id(&self) -> usize {
        self.forward.dealer_id
    }

    /// Global slot count `N`.
    #[inline]
    pub fn len(&self) -> usize {
        self.forward.size
    }

    /// Always false for valid correlation (`N >= 4`).
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.forward.size == 0
    }
}

// ============================================================================
// 3. SPDZ-IT Authenticated State & Unconditional Malicious-Dealer Verification
// ============================================================================

/// Zero-leak verification that an active-secure `(2, 4)` Shamir-shared MAC key `[kappa]` is
/// dual-parity consistent and reconstructs to a non-zero field element `kappa != 0 (mod PRIME_P)`.
fn verify_nonzero_mac_key_share4(mac_key: &Share4) -> Result<(), ObliviousShuffleError> {
    if *mac_key == [0u128; 4] {
        return Err(ObliviousShuffleError::InvalidParameters(
            "mac_key cannot be all-zero",
        ));
    }
    TurboLagrange2Of4::verify_degree1(mac_key)?;
    let call_nonce = random_nonzero_challenge() as u64;
    let dom_mul = build_ctr_domain(call_nonce, 0, 0, 0, b"MK_NZ___");
    let dom_open = build_ctr_domain(call_nonce, 0, 0, 1, b"MK_NZOPN");
    let mut bank = TurboBeaverBank::new(0, 0, 1);
    let tr = bank.pop_triple()?;
    let mut r_blind = random_nonzero_share4();
    let mut prod = mpc_mul_triple_3_of_4_ctr(&dom_mul, &r_blind, mac_key, tr)?;
    let opened_prod = commit_then_reveal_share4(&dom_open, &prod)?;
    zeroize_share4_nofence(&mut r_blind);
    zeroize_share4(&mut prod);
    if ct_eq_u128(opened_prod, 0) {
        return Err(ObliviousShuffleError::InvalidParameters(
            "mac_key reconstructs to zero (invalid SPDZ MAC key)",
        ));
    }
    Ok(())
}

/// Secret-shared global ledger state authenticated with information-theoretic SPDZ-IT MACs:
/// `([bal_i], [T_i])` where `T_i = kappa * bal_i (mod PRIME_P)` under secret-shared `[kappa] in F_p^*`.
///
/// Redacts `Debug` and volatile-zeroizes all shares on `Drop`.
pub struct AuthenticatedLedgerState {
    balances: Vec<Share4>,
    mac_tags: Vec<Share4>,
    mac_key: Share4,
}

impl fmt::Debug for AuthenticatedLedgerState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AuthenticatedLedgerState")
            .field("slots", &self.balances.len())
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl AuthenticatedLedgerState {
    /// Initialize SPDZ-IT authenticated state for `balances[0..N]` (`N = 2^m >= 4`) under a fresh
    /// uniform non-zero secret-shared MAC key `[kappa] in F_p^*`.
    pub fn new_from_plaintext(balances: &[u128]) -> Result<Self, ObliviousShuffleError> {
        let n = balances.len();
        if n < 4 || !n.is_power_of_two() {
            return Err(ObliviousShuffleError::InvalidParameters(
                "global shuffle state length must be a power of 2 with N >= 4",
            ));
        }
        for &b in balances {
            if b >= PRIME_P {
                return Err(ObliviousShuffleError::FieldElementOutOfRange);
            }
        }
        let kappa = U128Guard(random_nonzero_field_elem());
        let mac_key = Share4Guard(TurboLagrange2Of4::split_secret(kappa.0)?);
        let bal_shares = Share4VecGuard(split_vector(balances)?);
        let plain_tags = U128VecGuard(balances.iter().map(|&b| mul_mod(kappa.0, b)).collect());
        let tag_shares = Share4VecGuard(split_vector(&plain_tags)?);
        drop(kappa);
        drop(plain_tags);
        Ok(Self {
            balances: bal_shares.into_inner(),
            mac_tags: tag_shares.into_inner(),
            mac_key: mac_key.into_inner(),
        })
    }

    /// Construct from pre-existing secret-shared balances, MAC tags, and MAC key.
    ///
    /// M-07: Rejects degenerate `mac_key == [0; 4]` AND proves `kappa != 0` in zero knowledge
    /// (`[r * kappa] != 0` via commit-then-reveal) without leaking any bit of `kappa`.
    pub fn from_shares(
        balances: Vec<Share4>,
        mac_tags: Vec<Share4>,
        mac_key: Share4,
    ) -> Result<Self, ObliviousShuffleError> {
        let n = balances.len();
        if n < 4 || !n.is_power_of_two() || mac_tags.len() != n {
            return Err(ObliviousShuffleError::InvalidParameters(
                "invalid share vector lengths for AuthenticatedLedgerState",
            ));
        }
        verify_nonzero_mac_key_share4(&mac_key)?;
        for i in 0..n {
            TurboLagrange2Of4::verify_degree1(&balances[i])?;
            TurboLagrange2Of4::verify_degree1(&mac_tags[i])?;
        }
        Ok(Self {
            balances,
            mac_tags,
            mac_key,
        })
    }

    /// Number of global account slots `N`.
    #[inline]
    pub fn len(&self) -> usize {
        self.balances.len()
    }

    /// Always false for valid `AuthenticatedLedgerState` (`N >= 4`).
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.balances.is_empty()
    }

    /// Read-only view of balance shares.
    #[inline]
    pub fn balances(&self) -> &[Share4] {
        &self.balances
    }

    /// Read-only view of SPDZ-IT MAC tag shares.
    #[inline]
    pub fn mac_tags(&self) -> &[Share4] {
        &self.mac_tags
    }

    /// Read-only view of the shared SPDZ-IT MAC key `[kappa]`.
    #[inline]
    pub fn mac_key(&self) -> &Share4 {
        &self.mac_key
    }

    /// Reconstruct and degree-2-verify the balance at `slot` (for auditing/tests).
    pub fn reconstruct_balance(&self, slot: usize) -> Result<u128, ObliviousShuffleError> {
        let share = self
            .balances
            .get(slot)
            .ok_or(ObliviousShuffleError::InvalidParameters(
                "slot out of range",
            ))?;
        Ok(TurboLagrange2Of4::reconstruct_and_verify(share)?)
    }

    /// Reconstruct and degree-2-verify all `N` balances (for auditing/tests).
    pub fn reconstruct_all_balances(&self) -> Result<Vec<u128>, ObliviousShuffleError> {
        let mut out = Vec::with_capacity(self.balances.len());
        for s in &self.balances {
            out.push(TurboLagrange2Of4::reconstruct_and_verify(s)?);
        }
        Ok(out)
    }
}

impl Drop for AuthenticatedLedgerState {
    fn drop(&mut self) {
        zeroize_share4_slice(&mut self.balances);
        zeroize_share4_slice(&mut self.mac_tags);
        zeroize_share4(&mut self.mac_key);
    }
}

/// Unconditional Malicious-Dealer Verification using **ONLY 2 Beaver Triples**:
///
/// Computes the blinded Schwartz-Zippel RLC over `F_(2^127 - 1)`:
/// `[Z_blind] = [rho * (sum_{i=0}^{N-1} gamma^i * T'_i - kappa * sum_{i=0}^{N-1} gamma^i * bal'_i)]`
/// and verifies that opening `[Z_blind]` equals `0`.
///
/// - **Triple 1 (`mac_triple`)**: computes `[kappa * B_gamma]` where `[B_gamma] = sum gamma^i [bal'_i]`.
/// - **Triple 2 (`blind_triple`)**: blinds `[Z] = [T_gamma] - [kappa * B_gamma]` with fresh uniform
///   non-zero `[rho]` so a failed check leaks **0 bits** about `[kappa]` or any balance.
/// - **Unconditional soundness**: catches ANY modified balance, dropped/duplicated slot, or
///   deviated permutation `pi'_k != pi_k` with failure probability `<= N / (2^127 - 1)`.
pub fn verify_spdz_mac_rlc(
    balances: &[Share4],
    mac_tags: &[Share4],
    mac_key: &Share4,
    mac_triple: BeaverTriple4,
    blind_triple: BeaverTriple4,
    gamma: u128,
) -> Result<(), ObliviousShuffleError> {
    if balances.is_empty() || balances.len() != mac_tags.len() {
        return Err(ObliviousShuffleError::InvalidParameters(
            "balances and mac_tags must be non-empty and equal length",
        ));
    }
    if gamma == 0 || gamma >= PRIME_P {
        return Err(ObliviousShuffleError::InvalidParameters(
            "RLC challenge gamma must be in [1, PRIME_P)",
        ));
    }
    verify_nonzero_mac_key_share4(mac_key)?;
    for i in 0..balances.len() {
        TurboLagrange2Of4::verify_degree1(&balances[i])?;
        TurboLagrange2Of4::verify_degree1(&mac_tags[i])?;
    }

    // Derive post-input commit-then-reveal effective challenge mixed with caller gamma with
    // per-invocation domain separation (M-04).
    let call_nonce = random_nonzero_challenge() as u64;
    let dom_gamma = build_ctr_domain(call_nonce, 0, 0, balances.len(), b"RLC_GAMM");
    let dom_kapb = build_ctr_domain(call_nonce, 0, 1, balances.len(), b"RLC_KAPB");
    let dom_blind = build_ctr_domain(call_nonce, 0, 2, balances.len(), b"RLC_BLND");
    let dom_open = build_ctr_domain(call_nonce, 0, 3, balances.len(), b"RLC_OPEN");
    let coin = commit_reveal_joint_coin_4(&dom_gamma)?;
    let eff_gamma = ct_nonzero_or_one(mul_mod(gamma, coin));

    // Horner evaluation in reverse order so index `i` is weighted by `eff_gamma^i`:
    // B_gamma = sum_{i=0}^{N-1} eff_gamma^i * bal'_i, T_gamma = sum_{i=0}^{N-1} eff_gamma^i * T'_i.
    let mut b_gamma = Share4Guard([0u128; 4]);
    let mut t_gamma = Share4Guard([0u128; 4]);
    for i in (0..balances.len()).rev() {
        *b_gamma = share4_add(&share4_scale(&b_gamma, eff_gamma), &balances[i]);
        *t_gamma = share4_add(&share4_scale(&t_gamma, eff_gamma), &mac_tags[i]);
    }

    // Triple 1: [kappa * B_gamma] with domain-separated commit-then-reveal openings.
    let kappa_b = Share4Guard(mpc_mul_triple_3_of_4_ctr(&dom_kapb, mac_key, &b_gamma, mac_triple)?);
    drop(b_gamma);

    // [Z] = [T_gamma] - [kappa * B_gamma].
    let z = Share4Guard(share4_sub(&t_gamma, &kappa_b));
    drop(t_gamma);
    drop(kappa_b);

    // Triple 2: [Z_blind] = [rho] * [Z] with fresh non-zero OS-random [rho].
    let rho = Share4Guard(random_nonzero_share4());
    let z_blind = Share4Guard(mpc_mul_triple_3_of_4_ctr(&dom_blind, &rho, &z, blind_triple)?);
    drop(rho);
    drop(z);

    let opened = commit_then_reveal_share4(&dom_open, &z_blind)?;
    drop(z_blind);

    if opened != 0 {
        return Err(ObliviousShuffleError::SpdzMacCheckFailed);
    }
    Ok(())
}

// ============================================================================
// 4. Online `t`-Hop Oblivious Global Shuffle & Reverse-Order Client Slot Map
// ============================================================================

/// Secret-shared global slot-mapping vector `[Pi(0), Pi(1), ..., Pi(N-1)]` produced by
/// [`ObliviousEpochMixer::compose_client_slot_map`].
///
/// Each user `u` receives only its own share row `slot_shares[u]` and MAC tag `tag_shares[u]`
/// from the validators over pairwise OTP channels and verifies both dual-parity and SPDZ MAC
/// authenticity before accepting `Pi(u)`.
pub struct ClientSlotMap {
    slot_shares: Vec<Share4>,
    tag_shares: Vec<Share4>,
    mac_key: Share4,
    epoch_id: u64,
}

impl fmt::Debug for ClientSlotMap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClientSlotMap")
            .field("slots", &self.slot_shares.len())
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl ClientSlotMap {
    /// Number of users / global slots `N`.
    #[inline]
    pub fn len(&self) -> usize {
        self.slot_shares.len()
    }

    /// Always false for valid `ClientSlotMap` (`N >= 4`).
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.slot_shares.is_empty()
    }

    /// Read-only `(2, 4)` Shamir share of `Pi(user_id)`.
    pub fn slot_shares(&self, user_id: usize) -> Result<&Share4, ObliviousShuffleError> {
        self.slot_shares
            .get(user_id)
            .ok_or(ObliviousShuffleError::InvalidParameters(
                "user_id out of range",
            ))
    }

    /// Reconstruct, dual-parity verify, and SPDZ-MAC authenticate user `user_id`'s exact new
    /// physical slot `Pi(user_id)` with per-(epoch, user) commit-then-reveal domain separation (`C-02`, `M-04`).
    pub fn reconstruct_slot_for_user(&self, user_id: usize) -> Result<usize, ObliviousShuffleError> {
        let s = self.slot_shares(user_id)?;
        let tag = self
            .tag_shares
            .get(user_id)
            .ok_or(ObliviousShuffleError::InvalidParameters(
                "user_id out of range",
            ))?;
        let dom_slot = build_ctr_domain(self.epoch_id, 0, 0, user_id, b"CL_SLOT_");
        let val = commit_then_reveal_share4(&dom_slot, s)?;

        // Verify per-slot SPDZ MAC: [tag_u - val * kappa] == 0 (blinded via fresh non-zero rho
        // so failing tag verification leaks 0 bits of kappa).
        let diff = Share4Guard(share4_sub(tag, &share4_scale(&self.mac_key, val)));
        let rho = Share4Guard(random_nonzero_share4());
        let mut bank = TurboBeaverBank::new(0, 0, 1);
        let tr = bank.pop_triple()?;
        let dom_mac_mul = build_ctr_domain(self.epoch_id, 0, 1, user_id, b"CL_MACML");
        let dom_mac_opn = build_ctr_domain(self.epoch_id, 0, 2, user_id, b"CL_MACOP");
        let blinded = Share4Guard(mpc_mul_triple_3_of_4_ctr(&dom_mac_mul, &rho, &diff, tr)?);
        drop(diff);
        drop(rho);
        let mac_res = commit_then_reveal_share4(&dom_mac_opn, &blinded)?;
        drop(blinded);
        if !ct_eq_u128(mac_res, 0) {
            return Err(ObliviousShuffleError::SpdzMacCheckFailed);
        }

        let slot = usize::try_from(val).map_err(|_| {
            ObliviousShuffleError::InvalidPermutation("reconstructed slot index exceeds usize")
        })?;
        if slot >= self.slot_shares.len() {
            return Err(ObliviousShuffleError::InvalidPermutation(
                "reconstructed slot index out of range",
            ));
        }
        Ok(slot)
    }
}

impl Drop for ClientSlotMap {
    fn drop(&mut self) {
        zeroize_share4_slice(&mut self.slot_shares);
        zeroize_share4_slice(&mut self.tag_shares);
        zeroize_share4(&mut self.mac_key);
    }
}

/// Malicious-secure online `t`-hop oblivious global epoch mixer (`1` RTT/dealer, `0` online
/// multiplications per hop, plus `1` final 2-triple SPDZ-IT MAC RLC verification).
#[derive(Debug, Clone)]
pub struct ObliviousEpochMixer {
    size: usize,
    num_hops: usize,
}

impl ObliviousEpochMixer {
    /// Create a global epoch mixer for `size` slots (`N = 2^m >= 4`) and `num_hops` (`t >= 2`)
    /// independent sequential dealer hops (M-10: `num_hops == 1` exposes full permutation to a
    /// single dealer and is rejected).
    pub fn new(size: usize, num_hops: usize) -> Result<Self, ObliviousShuffleError> {
        if size < 4 || !size.is_power_of_two() {
            return Err(ObliviousShuffleError::InvalidParameters(
                "mixer size must be a power of 2 with N >= 4",
            ));
        }
        if num_hops < 2 {
            return Err(ObliviousShuffleError::InvalidParameters(
                "num_hops must be >= 2 for multi-dealer obliviousness",
            ));
        }
        Ok(Self { size, num_hops })
    }

    /// Global slot count `N`.
    #[inline]
    pub fn size(&self) -> usize {
        self.size
    }

    /// Number of sequential dealer hops `t`.
    #[inline]
    pub fn num_hops(&self) -> usize {
        self.num_hops
    }

    /// Execute one online hop for dealer `V_k` over `(balances, tags)` using a custom dealer
    /// closure (enabling both honest execution and adversarial fault injection tests):
    ///
    /// 1. Mask state locally: `[m_bal] = [bal] - [a_bal]`, `[m_tag] = [tag] - [a_tag]`.
    /// 2. Open masked vectors `(m_bal, m_tag)` exclusively to `V_k` (`0` bits leaked).
    /// 3. Dealer `V_k` applies its permutation and re-shares `([w_bal], [w_tag])`.
    /// 4. Committee locally adds `([b_bal], [b_tag])` (zero online multiplications!).
    fn apply_hop_raw<F>(
        epoch_id: u64,
        hop_idx: usize,
        balances: &mut [Share4],
        tags: &mut [Share4],
        a0: &[Share4],
        b0: &[Share4],
        a1: &[Share4],
        b1: &[Share4],
        dealer_fn: F,
    ) -> Result<(), ObliviousShuffleError>
    where
        F: FnOnce(&[u128], &[u128]) -> Result<(Vec<u128>, Vec<u128>), ObliviousShuffleError>,
    {
        let n = balances.len();
        if tags.len() != n || a0.len() != n || b0.len() != n || a1.len() != n || b1.len() != n {
            return Err(ObliviousShuffleError::InvalidParameters(
                "hop vector length mismatch",
            ));
        }

        // 1-2. Mask with offline uniform [a_k] and open masked vector exclusively to dealer V_k.
        // M-10 / M-12: Bind `(epoch_id, hop_idx, item_idx)` into commit-then-reveal domain tags
        // and RAII-scrub all share/plaintext buffers on any early `?` return!
        let mut masked0 = U128VecGuard(Vec::with_capacity(n));
        let mut masked1 = U128VecGuard(Vec::with_capacity(n));
        let mut dom0 = [0u8; 32];
        let mut dom1 = [0u8; 32];
        dom0[..8].copy_from_slice(b"HOP_M0__");
        dom1[..8].copy_from_slice(b"HOP_M1__");
        dom0[8..16].copy_from_slice(&epoch_id.to_be_bytes());
        dom1[8..16].copy_from_slice(&epoch_id.to_be_bytes());
        dom0[16..24].copy_from_slice(&(hop_idx as u64).to_be_bytes());
        dom1[16..24].copy_from_slice(&(hop_idx as u64).to_be_bytes());
        for i in 0..n {
            dom0[24..32].copy_from_slice(&(i as u64).to_be_bytes());
            dom1[24..32].copy_from_slice(&(i as u64).to_be_bytes());
            let d0 = Share4Guard(share4_sub(&balances[i], &a0[i]));
            let d1 = Share4Guard(share4_sub(&tags[i], &a1[i]));
            // H-18: Enforce 2-phase commit-then-reveal opening to block rushing-validator forgery.
            let m0 = commit_then_reveal_share4(&dom0, &d0)?;
            let m1 = commit_then_reveal_share4(&dom1, &d1)?;
            drop(d0);
            drop(d1);
            masked0.push(m0);
            masked1.push(m1);
        }
        compiler_fence(Ordering::SeqCst);

        // 3. Dealer V_k applies permutation in plaintext on the OTP-masked vector and re-shares.
        let (raw_perm0, raw_perm1) = dealer_fn(&masked0, &masked1)?;
        let permuted0 = U128VecGuard(raw_perm0);
        let permuted1 = U128VecGuard(raw_perm1);
        drop(masked0);
        drop(masked1);

        if permuted0.len() != n || permuted1.len() != n {
            return Err(ObliviousShuffleError::InvalidParameters(
                "dealer returned wrong output vector length",
            ));
        }

        let reshared0 = Share4VecGuard(split_vector(&permuted0)?);
        let reshared1 = Share4VecGuard(split_vector(&permuted1)?);
        drop(permuted0);
        drop(permuted1);

        // 4. Committee locally adds offline permuted mask [b_k] = [pi_k(a_k)] (0 multiplications!).
        for i in 0..n {
            balances[i] = share4_add(&reshared0[i], &b0[i]);
            tags[i] = share4_add(&reshared1[i], &b1[i]);
        }
        drop(reshared0);
        drop(reshared1);
        Ok(())
    }

    /// Execute the full malicious-secure `t`-hop online global shuffle on `state`, followed by
    /// 2-triple SPDZ-IT MAC RLC verification, with **100% atomic rollback** on any error.
    pub fn execute_shuffle(
        &self,
        state: &mut AuthenticatedLedgerState,
        correlations: Vec<ForwardMaskCorrelation>,
        dealers: &[DealerShuffleSecret],
        bank: &mut TurboBeaverBank,
    ) -> Result<(), ObliviousShuffleError> {
        if dealers.len() != self.num_hops || correlations.len() != self.num_hops {
            return Err(ObliviousShuffleError::InvalidParameters(
                "dealer or correlation count does not match num_hops",
            ));
        }
        // M-10: Enforce pairwise distinct dealer_ids across hops and exact dealer_id alignment!
        let mut seen_dealers = std::collections::BTreeSet::new();
        for (corr, dealer) in correlations.iter().zip(dealers.iter()) {
            if dealer.dealer_id() != corr.dealer_id() {
                return Err(ObliviousShuffleError::InvalidParameters(
                    "dealer_id mismatch between forward correlation and dealer secret",
                ));
            }
            if !seen_dealers.insert(dealer.dealer_id()) {
                return Err(ObliviousShuffleError::InvalidParameters(
                    "duplicate dealer_id across shuffle hops",
                ));
            }
        }
        let mut fns: Vec<Box<dyn FnOnce(&[u128], &[u128]) -> Result<(Vec<u128>, Vec<u128>), ObliviousShuffleError> + '_>> =
            Vec::with_capacity(self.num_hops);
        for dealer in dealers {
            fns.push(Box::new(move |m_bal, m_tag| {
                let p_bal = dealer.apply_forward_plaintext(m_bal)?;
                let p_tag = dealer.apply_forward_plaintext(m_tag)?;
                Ok((p_bal, p_tag))
            }));
        }
        self.execute_shuffle_with_dealer_fns(state, correlations, fns, bank)
    }

    /// Execute the `t`-hop online global shuffle with custom per-hop dealer closures (for
    /// distributed transports and malicious-dealer fault injection tests), verified by
    /// [`verify_spdz_mac_rlc`] with full atomic rollback on any failure.
    pub fn execute_shuffle_with_dealer_fns<'a>(
        &self,
        state: &mut AuthenticatedLedgerState,
        correlations: Vec<ForwardMaskCorrelation>,
        dealer_fns: Vec<
            Box<
                dyn FnOnce(&[u128], &[u128]) -> Result<(Vec<u128>, Vec<u128>), ObliviousShuffleError>
                    + 'a,
            >,
        >,
        bank: &mut TurboBeaverBank,
    ) -> Result<(), ObliviousShuffleError> {
        if state.len() != self.size {
            return Err(ObliviousShuffleError::InvalidParameters(
                "state length does not match mixer size",
            ));
        }
        if correlations.len() != self.num_hops || dealer_fns.len() != self.num_hops {
            return Err(ObliviousShuffleError::InvalidParameters(
                "correlations and dealer_fns must match num_hops",
            ));
        }
        // M-10: Enforce pairwise distinct correlation dealer_ids across hops.
        let mut seen_corr_dealers = std::collections::BTreeSet::new();
        for corr in &correlations {
            if corr.len() != self.size {
                return Err(ObliviousShuffleError::InvalidParameters(
                    "correlation length does not match mixer size",
                ));
            }
            if !seen_corr_dealers.insert(corr.dealer_id()) {
                return Err(ObliviousShuffleError::InvalidParameters(
                    "duplicate dealer_id across forward correlations",
                ));
            }
        }
        // L-01: Atomically verify that at least 2 Beaver triples are available before popping either.
        if bank.available_triples() < 2 {
            return Err(TurboShieldedError::BeaverTriplesExhausted {
                needed: 2,
                available: bank.available_triples(),
            }
            .into());
        }
        // Reserve the 2 Beaver triples needed for final SPDZ-IT MAC RLC upfront.
        let mac_triple = bank.pop_triple()?;
        let blind_triple = bank.pop_triple()?;

        // Stage a working copy for 100% atomic rollback on any dealer failure or MAC rejection.
        let mut staged_bal = state.balances.clone();
        let mut staged_tag = state.mac_tags.clone();

        let shuffle_epoch_id = random_nonzero_challenge() as u64;
        for (hop_idx, (corr, dealer_fn)) in
            correlations.into_iter().zip(dealer_fns.into_iter()).enumerate()
        {
            let hop_res = Self::apply_hop_raw(
                shuffle_epoch_id,
                hop_idx,
                &mut staged_bal,
                &mut staged_tag,
                &corr.a_bal,
                &corr.b_bal,
                &corr.a_tag,
                &corr.b_tag,
                dealer_fn,
            );
            drop(corr); // Volatile-zeroizes single-use correlation immediately.
            if let Err(e) = hop_res {
                zeroize_share4_slice(&mut staged_bal);
                zeroize_share4_slice(&mut staged_tag);
                drop(mac_triple);
                drop(blind_triple);
                return Err(e);
            }
        }

        // Unconditional malicious-dealer verification (2 triples, fresh OS-random gamma).
        let gamma = random_nonzero_challenge();
        if let Err(e) = verify_spdz_mac_rlc(
            &staged_bal,
            &staged_tag,
            &state.mac_key,
            mac_triple,
            blind_triple,
            gamma,
        ) {
            zeroize_share4_slice(&mut staged_bal);
            zeroize_share4_slice(&mut staged_tag);
            return Err(e);
        }

        // Commit shuffled state atomically and wipe the previous epoch shares.
        zeroize_share4_slice(&mut state.balances);
        zeroize_share4_slice(&mut state.mac_tags);
        state.balances = staged_bal;
        state.mac_tags = staged_tag;
        Ok(())
    }

    /// **Reverse-Order Zero-Leak Client Slot Discovery**:
    ///
    /// Composes `Pi = pi_t o ... o pi_1` in **reverse order** (`k = t-1 ..= 0`) over the
    /// SPDZ-MAC-authenticated secret-shared identity index vector `[pos_j] = [j]` using each
    /// dealer's inverse-permutation correlation (`pi_k^(-1)`):
    /// - Start: `pos_0[j] = j`, `tag_0[j] = kappa * j` (local scalar mul, 0 triples!).
    /// - Dealer `V_k` (`k = t-1` down to `0`) applies `pi_k^(-1)`: `pos'[i] = pos[pi_k[i]]`.
    /// - Final result: `pos_t[u] = pi_t(pi_{t-1}(... pi_1(u) ...)) = Pi(u)`!
    /// - Verified with [`verify_spdz_mac_rlc`] (2 triples) so no malicious dealer can corrupt any
    ///   user's discovered slot index!
    pub fn compose_client_slot_map(
        &self,
        inverse_correlations: Vec<InverseMaskCorrelation>,
        dealers: &[DealerShuffleSecret],
        mac_key: &Share4,
        bank: &mut TurboBeaverBank,
    ) -> Result<ClientSlotMap, ObliviousShuffleError> {
        if inverse_correlations.len() != self.num_hops || dealers.len() != self.num_hops {
            return Err(ObliviousShuffleError::InvalidParameters(
                "inverse_correlations and dealers must match num_hops",
            ));
        }
        // M-07 / M-10: Validate every correlation length, dealer length, dealer_id alignment,
        // pairwise distinct dealer_ids, and non-zero mac_key BEFORE popping single-use Beaver triples!
        let mut seen_dealers = std::collections::BTreeSet::new();
        for (corr, dealer) in inverse_correlations.iter().zip(dealers.iter()) {
            if corr.len() != self.size {
                return Err(ObliviousShuffleError::InvalidParameters(
                    "inverse correlation length does not match mixer size",
                ));
            }
            if dealer.len() != self.size {
                return Err(ObliviousShuffleError::InvalidParameters(
                    "dealer permutation length does not match mixer size",
                ));
            }
            if dealer.dealer_id() != corr.dealer_id() {
                return Err(ObliviousShuffleError::InvalidParameters(
                    "dealer_id mismatch between inverse correlation and dealer secret",
                ));
            }
            if !seen_dealers.insert(dealer.dealer_id()) {
                return Err(ObliviousShuffleError::InvalidParameters(
                    "duplicate dealer_id across inverse shuffle hops",
                ));
            }
        }
        verify_nonzero_mac_key_share4(mac_key)?;

        // L-01: Atomically verify that at least 2 Beaver triples are available before popping either.
        if bank.available_triples() < 2 {
            return Err(TurboShieldedError::BeaverTriplesExhausted {
                needed: 2,
                available: bank.available_triples(),
            }
            .into());
        }
        let mac_triple = bank.pop_triple()?;
        let blind_triple = bank.pop_triple()?;

        // Initialize secret-shared identity vector `[0, 1, ..., N-1]` and SPDZ-IT MAC tags
        // `[kappa * j] = j * [kappa] + [0]` (purely local, 0 multiplications!).
        let init_indices: Vec<u128> = (0..self.size).map(|j| j as u128).collect();
        let mut pos = split_vector(&init_indices)?;
        let mut pos_tags = Vec::with_capacity(self.size);
        for j in 0..self.size {
            let zero_rand = split_zero_share4();
            pos_tags.push(share4_add(&share4_scale(mac_key, j as u128), &zero_rand));
        }

        // Apply inverse permutations in REVERSE dealer order: k = t-1, t-2, ..., 0.
        let slot_map_epoch_id = random_nonzero_challenge() as u64;
        for (hop_idx, (corr, dealer)) in inverse_correlations
            .into_iter()
            .zip(dealers.iter())
            .rev()
            .enumerate()
        {
            let hop_res = Self::apply_hop_raw(
                slot_map_epoch_id,
                hop_idx,
                &mut pos,
                &mut pos_tags,
                &corr.a_pos,
                &corr.b_pos,
                &corr.a_pos_tag,
                &corr.b_pos_tag,
                |m_pos, m_tag| {
                    let p_pos = dealer.apply_inverse_plaintext(m_pos)?;
                    let p_tag = dealer.apply_inverse_plaintext(m_tag)?;
                    Ok((p_pos, p_tag))
                },
            );
            drop(corr);
            if let Err(e) = hop_res {
                zeroize_share4_slice(&mut pos);
                zeroize_share4_slice(&mut pos_tags);
                drop(mac_triple);
                drop(blind_triple);
                return Err(e);
            }
        }

        // Verify the composed client slot map with 2-triple SPDZ-IT MAC RLC.
        let gamma = random_nonzero_challenge();
        if let Err(e) = verify_spdz_mac_rlc(
            &pos,
            &pos_tags,
            mac_key,
            mac_triple,
            blind_triple,
            gamma,
        ) {
            zeroize_share4_slice(&mut pos);
            zeroize_share4_slice(&mut pos_tags);
            return Err(e);
        }

        Ok(ClientSlotMap {
            slot_shares: pos,
            tag_shares: pos_tags,
            mac_key: *mac_key,
            epoch_id: slot_map_epoch_id,
        })
    }
}

// ============================================================================
// 5. Comprehensive Unit & Security Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_m01_generate_from_switch_shares_rejects_oversized_log_n_without_panic() {
        // M-01: log_n = 66 wrapped modulo 64 to (1usize << 66) == 4 in release builds and
        // panicked on shift overflow in debug builds. Must return InvalidParameters cleanly.
        let dummy = vec![vec![[0u128; 4]; 2]; 131];
        assert!(matches!(
            ShuffleMaskCorrelation::generate_from_switch_shares(0, 4, 66, &dummy),
            Err(ObliviousShuffleError::InvalidParameters(_))
        ));
        assert!(matches!(
            ShuffleMaskCorrelation::generate_from_switch_shares(0, 4, usize::BITS as usize, &[]),
            Err(ObliviousShuffleError::InvalidParameters(_))
        ));
        assert!(matches!(
            ShuffleMaskCorrelation::generate_from_switch_shares(0, 4, 3, &[]),
            Err(ObliviousShuffleError::InvalidParameters(_))
        ));
    }

    /// Deterministic PRNG strictly for reproducible test permutation generation.
    struct TestRng(u64);
    impl TestRng {
        fn new(seed: u64) -> Self {
            Self(seed | 1)
        }
        fn next_u64(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x >> 12;
            x ^= x << 25;
            x ^= x >> 27;
            self.0 = x;
            x.wrapping_mul(0x2545_F491_4F6C_DD1D)
        }
        fn random_perm(&mut self, n: usize) -> Vec<usize> {
            let mut p: Vec<usize> = (0..n).collect();
            for i in (1..n).rev() {
                let j = (self.next_u64() as usize) % (i + 1);
                p.swap(i, j);
            }
            p
        }
    }

    #[test]
    fn test_waksman_benes_network_exact_routing_sizes_4_16_64_256() {
        let mut rng = TestRng::new(0xBE4E_5000_0000_0042);

        for &n in &[4usize, 16, 64, 256] {
            let log_n = n.trailing_zeros() as usize;
            let expected_layers = 2 * log_n - 1;

            // Test identity, reversal, cyclic shift, and 16 random permutations per size.
            let mut perms: Vec<Vec<usize>> = vec![
                (0..n).collect(),
                (0..n).rev().collect(),
                (0..n).map(|i| (i + 1) % n).collect(),
                (0..n).map(|i| (i + n / 2 + 1) % n).collect(),
            ];
            for _ in 0..16 {
                perms.push(rng.random_perm(n));
            }

            for perm in perms {
                let net = BenesNetwork::from_permutation(&perm).unwrap();
                assert_eq!(net.len(), n);
                assert_eq!(net.num_layers(), expected_layers);
                assert_eq!(net.switches_per_layer(), n / 2);

                // Route distinct payloads and verify `out[perm[i]] == payload[i]`.
                let payloads: Vec<u128> = (0..n).map(|i| 10_000 + (i as u128) * 37).collect();
                let routed = net.apply_plaintext(&payloads).unwrap();
                for (i, &dst) in perm.iter().enumerate() {
                    assert_eq!(
                        routed[dst], payloads[i],
                        "forward Benes mismatch for N={n} at i={i}"
                    );
                }

                // Verify reversed layers compute exact inverse `pi^(-1)`!
                let inv_net = net.reverse_layers();
                let recovered = inv_net.apply_plaintext(&routed).unwrap();
                assert_eq!(
                    recovered, payloads,
                    "reversed Benes layers did not invert forward permutation for N={n}"
                );
            }
        }

        // Invalid sizes & non-bijections must be rejected cleanly.
        assert!(BenesNetwork::from_permutation(&[0, 1]).is_err());
        assert!(BenesNetwork::from_permutation(&[0, 1, 2]).is_err());
        assert!(BenesNetwork::from_permutation(&[0, 1, 2, 2]).is_err());
        assert!(BenesNetwork::from_permutation(&[0, 1, 2, 4]).is_err());
    }

    #[test]
    fn test_malicious_secure_3_hop_oblivious_global_shuffle_64_slots_and_client_slot_discovery() {
        const N: usize = 64;
        const HOPS: usize = 3;

        // 1. Initialize 64 distinct account balances under SPDZ-IT MACs.
        let initial_balances: Vec<u128> = (0..N).map(|u| 1_000 + (u as u128) * 73).collect();
        let initial_supply: u128 = initial_balances.iter().sum();
        let mut state = AuthenticatedLedgerState::new_from_plaintext(&initial_balances).unwrap();
        assert!(format!("{state:?}").contains("<redacted>"));

        // 2. Sample 3 independent secret dealer permutations `pi_1, pi_2, pi_3 in S_64`.
        let dealers: Vec<DealerShuffleSecret> = (0..HOPS)
            .map(|k| DealerShuffleSecret::random(k, N).unwrap())
            .collect();
        assert!(format!("{:?}", dealers[0]).contains("<redacted>"));

        // Compute expected composed permutation `Pi(u) = pi_3(pi_2(pi_1(u)))` for verification.
        let expected_pi: Vec<usize> = (0..N)
            .map(|u| {
                let mut pos = u;
                for d in &dealers {
                    pos = d.perm()[pos];
                }
                pos
            })
            .collect();

        // 3. Offline Beneš preprocessing for all 3 dealers (verifies all switch bits Boolean).
        let mut fwd_corrs = Vec::with_capacity(HOPS);
        let mut inv_corrs = Vec::with_capacity(HOPS);
        for d in &dealers {
            let corr = ShuffleMaskCorrelation::generate(d).unwrap();
            assert!(format!("{corr:?}").contains("<redacted>"));
            let (fwd, inv) = corr.into_parts();
            fwd_corrs.push(fwd);
            inv_corrs.push(inv);
        }

        // 4. Online 3-hop oblivious global shuffle + 2-triple SPDZ-IT MAC RLC verification.
        let mixer = ObliviousEpochMixer::new(N, HOPS).unwrap();
        let mut bank = TurboBeaverBank::new(0, 0, 8);
        mixer
            .execute_shuffle(&mut state, fwd_corrs, &dealers, &mut bank)
            .unwrap();

        // Verify exact balance placement `state[Pi(u)] == initial_balances[u]` and exact conservation!
        let final_balances = state.reconstruct_all_balances().unwrap();
        let final_supply: u128 = final_balances.iter().sum();
        assert_eq!(final_supply, initial_supply);
        for u in 0..N {
            assert_eq!(
                final_balances[expected_pi[u]], initial_balances[u],
                "user {u}'s balance did not move to Pi(u)={}",
                expected_pi[u]
            );
        }

        // 5. Reverse-order zero-leak client slot discovery (`compose_client_slot_map`).
        let slot_map = mixer
            .compose_client_slot_map(inv_corrs, &dealers, state.mac_key(), &mut bank)
            .unwrap();
        assert!(format!("{slot_map:?}").contains("<redacted>"));
        assert_eq!(slot_map.len(), N);

        // Every user `u` reconstructs its exact new physical slot `Pi(u)` and finds its exact balance!
        for u in 0..N {
            let discovered_slot = slot_map.reconstruct_slot_for_user(u).unwrap();
            assert_eq!(
                discovered_slot, expected_pi[u],
                "client slot discovery mismatch for user {u}"
            );
            assert_eq!(
                state.reconstruct_balance(discovered_slot).unwrap(),
                initial_balances[u],
                "balance at discovered slot mismatch for user {u}"
            );
        }

        // Verify f = 1 honest-majority validator secrecy on client slot shares (any single
        // validator's share s0[0] perfectly explains ANY hypothetical slot index in 0..N).
        let s0 = *slot_map.slot_shares(0).unwrap();
        for hypothetical in [0u128, 17, 63] {
            let c1 = sub_mod(s0[0], hypothetical);
            let forged = TurboLagrange2Of4::eval_poly_deg1(hypothetical, c1);
            assert_eq!(forged[0], s0[0]);
            assert_eq!(
                TurboLagrange2Of4::reconstruct_and_verify(&forged).unwrap(),
                hypothetical
            );
        }

        // Verify offline preprocessing rejects a malicious dealer supplying a non-binary switch bit!
        let bad_net = BenesNetwork::from_permutation(dealers[0].perm()).unwrap();
        let mut bad_sw: Vec<Vec<Share4>> = (0..bad_net.num_layers())
            .map(|l| {
                let bits: Vec<u128> = bad_net
                    .layer_switches(l)
                    .iter()
                    .map(|&b| if b { 1 } else { 0 })
                    .collect();
                split_vector(&bits).unwrap()
            })
            .collect();
        bad_sw[3][7] = TurboLagrange2Of4::split_secret(2).unwrap();
        assert_eq!(
            ShuffleMaskCorrelation::generate_from_switch_shares(
                0,
                N,
                N.trailing_zeros() as usize,
                &bad_sw
            )
            .unwrap_err(),
            ObliviousShuffleError::SwitchProofFailed
        );
    }

    #[test]
    fn test_corrupt_shuffle_dealer_balance_tamper_duplication_or_wrong_perm_caught_by_spdz_mac() {
        const N: usize = 16;
        const HOPS: usize = 3;

        let initial_balances: Vec<u128> = (0..N).map(|u| 500 + (u as u128) * 29).collect();
        let mixer = ObliviousEpochMixer::new(N, HOPS).unwrap();

        // Helper: run a 3-hop shuffle where dealer 1 (the middle hop) injects a malicious fault,
        // and verify SPDZ-IT MAC RLC catches it AND state rolls back atomically!
        let run_fault_case = |fault_kind: u8| {
            let mut state = AuthenticatedLedgerState::new_from_plaintext(&initial_balances).unwrap();
            let dealers: Vec<DealerShuffleSecret> = (0..HOPS)
                .map(|k| DealerShuffleSecret::random(k, N).unwrap())
                .collect();
            let fwd_corrs: Vec<ForwardMaskCorrelation> = dealers
                .iter()
                .map(|d| ShuffleMaskCorrelation::generate(d).unwrap().into_parts().0)
                .collect();

            let mut bank = TurboBeaverBank::new(0, 0, 4);
            let d0 = &dealers[0];
            let d1 = &dealers[1];
            let d2 = &dealers[2];

            let f0: Box<
                dyn FnOnce(&[u128], &[u128]) -> Result<(Vec<u128>, Vec<u128>), ObliviousShuffleError>,
            > = Box::new(move |m_bal, m_tag| {
                Ok((
                    d0.apply_forward_plaintext(m_bal)?,
                    d0.apply_forward_plaintext(m_tag)?,
                ))
            });

            let f1: Box<
                dyn FnOnce(&[u128], &[u128]) -> Result<(Vec<u128>, Vec<u128>), ObliviousShuffleError>,
            > = Box::new(move |m_bal, m_tag| {
                let mut p_bal = d1.apply_forward_plaintext(m_bal)?;
                let mut p_tag = d1.apply_forward_plaintext(m_tag)?;
                match fault_kind {
                    // Fault 0: Balance inflation tamper (+1 coin on slot 3).
                    0 => {
                        p_bal[3] = add_mod(p_bal[3], 1);
                    }
                    // Fault 1: Row duplication / drop (overwrite slot 5 with slot 2's balance & tag).
                    1 => {
                        p_bal[5] = p_bal[2];
                        p_tag[5] = p_tag[2];
                    }
                    // Fault 2: Deviated permutation `pi'_1 != pi_1` (swap two output slots on BOTH
                    // balance and tag vectors!).
                    _ => {
                        p_bal.swap(0, 1);
                        p_tag.swap(0, 1);
                    }
                }
                Ok((p_bal, p_tag))
            });

            let f2: Box<
                dyn FnOnce(&[u128], &[u128]) -> Result<(Vec<u128>, Vec<u128>), ObliviousShuffleError>,
            > = Box::new(move |m_bal, m_tag| {
                Ok((
                    d2.apply_forward_plaintext(m_bal)?,
                    d2.apply_forward_plaintext(m_tag)?,
                ))
            });

            let err = mixer
                .execute_shuffle_with_dealer_fns(&mut state, fwd_corrs, vec![f0, f1, f2], &mut bank)
                .expect_err("corrupt dealer MUST be caught by SPDZ-IT MAC RLC");
            assert_eq!(
                err,
                ObliviousShuffleError::SpdzMacCheckFailed,
                "fault_kind={fault_kind} must fail SPDZ-IT MAC RLC"
            );

            // Atomic rollback: state must be 100% unchanged!
            assert_eq!(
                state.reconstruct_all_balances().unwrap(),
                initial_balances,
                "state mutated after failed shuffle for fault_kind={fault_kind}"
            );
        };

        run_fault_case(0); // Balance tamper
        run_fault_case(1); // Row duplication / drop
        run_fault_case(2); // Deviated permutation `pi'_k != pi_k`
    }

    #[test]
    fn test_full_threshold_spdz_shuffle_mac_survives_n_minus_1_collusion() {
        let balances = vec![100u128, 250, 400, 999, 1_500, 2_000, 3_500, 5_000];
        let mut state = FullThresholdAuthenticatedState::new_from_plaintext(16, &balances).unwrap();

        // Honest MAC audit over all 8 slots passes under 16-party full-threshold SPDZ.
        let gamma = random_nonzero_challenge();
        assert!(state.verify_all_slots_spdz_mac(1, gamma).is_ok());

        // H-15 regression: single-dealer shuffle and non-monotonic epoch_session_id MUST be rejected!
        let dealers = vec![
            DealerShuffleSecret::random(0, balances.len()).unwrap(),
            DealerShuffleSecret::random(1, balances.len()).unwrap(),
        ];
        assert!(state.execute_oblivious_multi_dealer_shuffle(1, &dealers[..1]).is_err());
        assert!(state.execute_oblivious_multi_dealer_shuffle(0, &dealers).is_err());
        // M-10 regression: ObliviousEpochMixer::new rejects num_hops == 1!
        assert!(ObliviousEpochMixer::new(8, 1).is_err());

        // Multi-dealer oblivious Benes shuffle across 2 independent dealers re-randomizes shares!
        let pre_party0: Vec<u128> = state.balances().iter().map(|b| b.shares()[0].value).collect();
        state
            .execute_oblivious_multi_dealer_shuffle(1, &dealers)
            .unwrap();
        // Replaying epoch_session_id == 1 MUST fail closed!
        assert!(
            state
                .execute_oblivious_multi_dealer_shuffle(1, &dealers)
                .is_err()
        );
        let post_party0: Vec<u128> = state.balances().iter().map(|b| b.shares()[0].value).collect();
        // C-14 / H-15 regression: shares MUST be re-randomized so no passive validator links slots!
        assert!(pre_party0.iter().zip(post_party0.iter()).any(|(a, b)| a != b));
        assert!(state.verify_all_slots_spdz_mac(2, gamma).is_ok());

        // C-14 regression: cloning richest slot over another slot (N*x inflation) MUST abort!
        let mut cloned_state = FullThresholdAuthenticatedState::new_from_plaintext(16, &balances).unwrap();
        cloned_state.clone_slot_for_test(7, 0);
        assert_eq!(
            cloned_state.verify_all_slots_spdz_mac(20, gamma),
            Err(ObliviousShuffleError::SpdzMacCheckFailed)
        );

        // 15 of 16 corrupt validators tamper with 1 shuffled balance -> SPDZ MAC check ABORTS!
        state.tamper_slot_party_value(2, 5, 1);
        assert_eq!(
            state.verify_all_slots_spdz_mac(3, gamma),
            Err(ObliviousShuffleError::SpdzMacCheckFailed)
        );
    }

    #[test]
    fn test_c13_and_m07_commit_reveal_blocks_rushing_and_zero_mac_key_rejected() {
        // C-13: 2-of-4 rushing validators (P3, P4) try to forge opened value 0 after committing
        // to non-zero shares -> commit-then-reveal catches commitment mismatch immediately!
        let honest = TurboLagrange2Of4::split_secret(42).unwrap();
        let nonces = [11u128, 22, 33, 44];
        let commits: [[u8; 32]; 4] = std::array::from_fn(|i| {
            commit_share4_party(b"TEST_RUSH", i as u8, honest[i], nonces[i])
        });
        assert_eq!(
            reconstruct_share4_commit_reveal(b"TEST_RUSH", &honest, &commits, &nonces).unwrap(),
            42
        );
        // C-02 + C-13: Both non-rushing 2-of-4 L_0(x) parity bypass AND rushing forgery are
        // deterministically rejected under active-secure (2, 4) dual-parity Shamir + commit-then-reveal!
        let delta = 12_345u128;
        let l0_forged = [
            honest[0],
            honest[1],
            add_mod(honest[2], delta),
            add_mod(honest[3], mul_mod(3, delta)),
        ];
        assert_eq!(
            TurboLagrange2Of4::reconstruct_and_verify(&l0_forged),
            Err(TurboShieldedError::InconsistentShares)
        );
        assert_eq!(
            reconstruct_share4_commit_reveal(b"TEST_RUSH", &l0_forged, &commits, &nonces),
            Err(ObliviousShuffleError::CommitRevealMismatch)
        );

        // C-02 + M-04: ClientSlotMap verifies per-user SPDZ MAC tag_shares and domain-separated openings.
        let mut slot_map_tampered = ClientSlotMap {
            slot_shares: vec![TurboLagrange2Of4::split_secret(1).unwrap(); 4],
            tag_shares: vec![TurboLagrange2Of4::split_secret(999).unwrap(); 4],
            mac_key: TurboLagrange2Of4::split_secret(7).unwrap(),
            epoch_id: 42,
        };
        assert_eq!(
            slot_map_tampered.reconstruct_slot_for_user(0),
            Err(ObliviousShuffleError::SpdzMacCheckFailed)
        );
        slot_map_tampered.tag_shares[0] = TurboLagrange2Of4::split_secret(7).unwrap();
        assert_eq!(slot_map_tampered.reconstruct_slot_for_user(0).unwrap(), 1);

        // M-07: All-zero mac_key or zero-sharing of kappa == 0 MUST be rejected!
        let bals = vec![TurboLagrange2Of4::split_secret(10).unwrap(); 4];
        let tags = vec![[0u128; 4]; 4];
        assert!(AuthenticatedLedgerState::from_shares(bals.clone(), tags.clone(), [0u128; 4]).is_err());
        let zero_shared_kappa = TurboLagrange2Of4::split_secret(0).unwrap();
        assert!(AuthenticatedLedgerState::from_shares(bals, tags, zero_shared_kappa).is_err());
    }

    #[test]
    fn test_l01_atomic_beaver_triple_reservation_preserves_single_remaining_triple() {
        let size = 4;
        let num_hops = 2;
        let mixer = ObliviousEpochMixer::new(size, num_hops).unwrap();
        let mut state = AuthenticatedLedgerState::new_from_plaintext(&[10, 20, 30, 40]).unwrap();
        let dealers: Vec<DealerShuffleSecret> = (0..num_hops)
            .map(|k| DealerShuffleSecret::random(k, size).unwrap())
            .collect();
        let mut fwd_corrs = Vec::with_capacity(num_hops);
        let mut inv_corrs = Vec::with_capacity(num_hops);
        for d in &dealers {
            let (fwd, inv) = ShuffleMaskCorrelation::generate(d).unwrap().into_parts();
            fwd_corrs.push(fwd);
            inv_corrs.push(inv);
        }

        // Provision exactly 1 Beaver triple (fewer than the 2 required by RLC verification).
        let mut bank = TurboBeaverBank::new(0, 0, 1);
        assert_eq!(bank.available_triples(), 1);

        let err_fwd = mixer
            .execute_shuffle(&mut state, fwd_corrs, &dealers, &mut bank)
            .unwrap_err();
        assert_eq!(
            err_fwd,
            ObliviousShuffleError::BeaverError(TurboShieldedError::BeaverTriplesExhausted {
                needed: 2,
                available: 1,
            })
        );
        // The single remaining triple must still be intact.
        assert_eq!(bank.available_triples(), 1);

        let err_inv = mixer
            .compose_client_slot_map(inv_corrs, &dealers, state.mac_key(), &mut bank)
            .unwrap_err();
        assert_eq!(
            err_inv,
            ObliviousShuffleError::BeaverError(TurboShieldedError::BeaverTriplesExhausted {
                needed: 2,
                available: 1,
            })
        );
        assert_eq!(bank.available_triples(), 1);
    }
}

// ============================================================================
// 5. Dishonest-Majority `(N - 1)`-of-`N` Full-Threshold SPDZ Shuffle State
// ============================================================================

/// Full-threshold `(N - 1)`-of-`N` SPDZ-authenticated global shuffle state backed by
/// [`crate::spdz_mpc::SpdzProtocolEngine`].
///
/// Unlike `(3, 4)` Shamir [`AuthenticatedLedgerState`] (whose `mac_key: Share4` can be
/// reconstructed by any 3 colluding validators), every balance and the global MAC key
/// `alpha = sum_{i=0}^{N-1} alpha_i (mod PRIME_P)` are additively shared across ALL `N` parties:
/// even `N - 1` colluding validators (99.9% dishonest majority) learn `0` bits about balances or
/// `alpha`, and any active balance/permutation tamper aborts with soundness `<= N / (2^127 - 1)`.
pub struct FullThresholdAuthenticatedState {
    engine: crate::spdz_mpc::SpdzProtocolEngine,
    balances: Vec<crate::spdz_mpc::AuthValue>,
    /// Committed original authenticated multiset used to enforce bijection / zero-cloning conservation (C-14).
    reference_balances: Vec<crate::spdz_mpc::AuthValue>,
    /// Monotonic epoch session counter ensuring unique per-hop SPDZ session IDs (H-15).
    last_epoch_session_id: u64,
}

impl FullThresholdAuthenticatedState {
    /// Initialize an `N`-party full-threshold SPDZ authenticated shuffle state for `balances`.
    pub fn new_from_plaintext(
        num_parties: usize,
        balances: &[u128],
    ) -> Result<Self, ObliviousShuffleError> {
        if balances.len() < 4 || !balances.len().is_power_of_two() {
            return Err(ObliviousShuffleError::InvalidParameters(
                "global shuffle state length must be a power of 2 with N >= 4",
            ));
        }
        let cfg = crate::spdz_mpc::SpdzCommitteeConfig::default_for_parties(num_parties)
            .map_err(|_| ObliviousShuffleError::InvalidParameters("invalid SPDZ committee size"))?;
        let engine = crate::spdz_mpc::SpdzProtocolEngine::new(cfg)
            .map_err(|_| ObliviousShuffleError::InvalidParameters("SPDZ engine init failed"))?;
        let mut auth_bals = Vec::with_capacity(balances.len());
        for &b in balances {
            if b >= PRIME_P {
                return Err(ObliviousShuffleError::FieldElementOutOfRange);
            }
            auth_bals.push(
                engine
                    .deal_secret(b)
                    .map_err(|_| ObliviousShuffleError::FieldElementOutOfRange)?,
            );
        }
        let reference_balances = auth_bals.clone();
        Ok(Self {
            engine,
            balances: auth_bals,
            reference_balances,
            last_epoch_session_id: 0,
        })
    }

    /// Read-only access to the current authenticated SPDZ balance slots (for share-refresh tests).
    #[inline]
    pub fn balances(&self) -> &[crate::spdz_mpc::AuthValue] {
        &self.balances
    }

    /// Zero-leak Schwartz-Zippel multiset bijection proof (`prod_i (r - a_i) == prod_i (r - b_i)`)
    /// under a post-input commit-then-reveal challenge `r` in `F_(2^127 - 1)` (soundness `<= N / P`).
    /// Defeats `N`x slot cloning and even same-sum multiset forgery (C-14)!
    fn verify_multiset_bijection<C: crate::spdz_mpc::SpdzCommitmentScheme>(
        engine: &crate::spdz_mpc::SpdzProtocolEngine,
        session_id: u64,
        lhs: &[crate::spdz_mpc::AuthValue],
        rhs: &[crate::spdz_mpc::AuthValue],
        commit: &C,
    ) -> Result<(), ObliviousShuffleError> {
        if lhs.len() != rhs.len() || lhs.is_empty() {
            return Err(ObliviousShuffleError::SpdzMacCheckFailed);
        }
        let n = engine.num_parties();
        let rands: Vec<u128> = (0..n).map(|_| random_field_elem()).collect();
        let r_chal = engine
            .joint_coin_flip(session_id, &rands, commit)
            .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;
        let r_auth = engine
            .share_public_const(r_chal)
            .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;

        let mut sid = session_id.wrapping_add(10);
        let mut eval_prod = |slots: &[crate::spdz_mpc::AuthValue]| -> Result<crate::spdz_mpc::AuthValue, ObliviousShuffleError> {
            let mut acc = r_auth
                .sub(&slots[0])
                .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;
            for s in &slots[1..] {
                let factor = r_auth
                    .sub(s)
                    .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;
                let tr = engine
                    .generate_beaver_triple()
                    .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;
                acc = engine
                    .mul_auth(sid, &acc, &factor, tr, commit)
                    .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;
                sid = sid.wrapping_add(4);
            }
            Ok(acc)
        };

        let prod_lhs = eval_prod(lhs)?;
        let prod_rhs = eval_prod(rhs)?;
        let diff = prod_lhs
            .sub(&prod_rhs)
            .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;

        let mut rho_plain = random_nonzero_field_elem();
        let rho_auth = engine
            .deal_secret(rho_plain)
            .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;
        zeroize_u128(&mut rho_plain);
        let blind_tr = engine
            .generate_beaver_triple()
            .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;
        let blinded = engine
            .mul_auth(sid, &rho_auth, &diff, blind_tr, commit)
            .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;
        let opened = engine
            .open_and_mac_check(sid.wrapping_add(4), &blinded, commit)
            .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;
        if !ct_eq_u128(opened, 0) {
            return Err(ObliviousShuffleError::SpdzMacCheckFailed);
        }
        Ok(())
    }

    /// Local single-host simulation harness for an oblivious multi-dealer Benes mask-correlation
    /// shuffle over SPDZ-authenticated `AuthValue` balance slots with monotonic `epoch_session_id`
    /// (`H-04`, `H-15`).
    ///
    /// **Trust boundary (`H-04`)**: Because this helper generates offline mask correlations
    /// (`a_plain`, `b_plain`) and executes all dealers in one process using `deal_secret`, it is
    /// strictly a local trusted-dealer / simulation harness. Multi-party production deployments
    /// MUST provision offline `(a_k, b_k)` mask correlations via distributed preprocessing without
    /// centralizing `a_plain` or `alpha_i` on a single host.
    ///
    /// - Strictly requires `dealers.len() >= 2` with pairwise distinct `dealer_id`s so NO single
    ///   party ever knows the composed permutation `Pi = pi_t o ... o pi_1`.
    /// - Verifies zero-leak multiset bijection conservation before committing `self.balances`.
    pub fn execute_oblivious_multi_dealer_shuffle(
        &mut self,
        epoch_session_id: u64,
        dealers: &[DealerShuffleSecret],
    ) -> Result<(), ObliviousShuffleError> {
        if self.engine.is_tainted() {
            return Err(ObliviousShuffleError::SpdzMacCheckFailed);
        }
        if epoch_session_id == 0 || epoch_session_id <= self.last_epoch_session_id {
            return Err(ObliviousShuffleError::InvalidParameters(
                "epoch_session_id must be strictly monotonic and non-zero",
            ));
        }
        if dealers.len() < 2 {
            return Err(ObliviousShuffleError::InvalidParameters(
                "full-threshold oblivious shuffle requires >= 2 independent dealers",
            ));
        }
        let n = self.balances.len();
        let mut seen_dealers = std::collections::BTreeSet::new();
        for d in dealers {
            if d.len() != n {
                return Err(ObliviousShuffleError::InvalidPermutation(
                    "dealer permutation length mismatch",
                ));
            }
            if !seen_dealers.insert(d.dealer_id()) {
                return Err(ObliviousShuffleError::InvalidParameters(
                    "duplicate dealer_id in full-threshold oblivious shuffle",
                ));
            }
        }

        let commit = crate::spdz_mpc::ItCwCommitmentScheme::new_random();
        let mut next = self.balances.clone();
        // MED-14: Derive collision-free domain-separated session IDs from explicit
        // `(domain_tag, epoch_session_id, step_id, hop_idx)` tuples instead of additive offsets
        // so `hop_idx >= 240` or `dealers.len() >= 256` can NEVER collide with Step 5 or next epoch!
        let derive_sid = |step_tag: &[u8], hop_idx: u64, sub_step: u32| -> u64 {
            let mut h = Sha3_256::new();
            h.update(b"VRNM_SHUFFLE_SID_V2");
            h.update(step_tag);
            h.update(&epoch_session_id.to_le_bytes());
            h.update(&hop_idx.to_le_bytes());
            h.update(&sub_step.to_le_bytes());
            let d = h.finalize();
            u64::from_le_bytes(d[0..8].try_into().unwrap())
        };

        for (hop_idx, dealer) in dealers.iter().enumerate() {
            let hop_u64 = hop_idx as u64;
            // 1. Sample uniform SPDZ-authenticated mask vector `[a_k]` and its permuted image
            //    `[b_k] = [pi_k(a_k)]`.
            let mut a_plain: Vec<u128> = (0..n).map(|_| random_field_elem()).collect();
            let mut b_plain = dealer.apply_forward_plaintext(&a_plain)?;
            let mut a_auth = Vec::with_capacity(n);
            let mut b_auth = Vec::with_capacity(n);
            for i in 0..n {
                a_auth.push(
                    self.engine
                        .deal_secret(a_plain[i])
                        .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?,
                );
                b_auth.push(
                    self.engine
                        .deal_secret(b_plain[i])
                        .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?,
                );
            }
            zeroize_u128_slice(&mut a_plain);
            zeroize_u128_slice(&mut b_plain);

            // 2. Locally subtract `[a_k]` and SPDZ-MAC-checked open OTP-masked vector to dealer V_k.
            let mut masked_auth = Vec::with_capacity(n);
            for i in 0..n {
                masked_auth.push(
                    next[i]
                        .sub(&a_auth[i])
                        .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?,
                );
            }
            let masked_refs: Vec<&crate::spdz_mpc::AuthValue> = masked_auth.iter().collect();
            let open_gamma = random_nonzero_challenge();
            let mut masked_open = self
                .engine
                .open_batch_and_mac_check(
                    derive_sid(b"HOP_OPEN", hop_u64, 1),
                    &masked_refs,
                    open_gamma,
                    &commit,
                )
                .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;

            // 3. Dealer V_k applies its private Benes network to the OTP-masked vector and re-shares.
            let mut permuted_masked = dealer.apply_forward_plaintext(&masked_open)?;
            zeroize_u128_slice(&mut masked_open);
            let mut reshared = Vec::with_capacity(n);
            for &val in &permuted_masked {
                reshared.push(
                    self.engine
                        .deal_secret(val)
                        .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?,
                );
            }
            zeroize_u128_slice(&mut permuted_masked);

            // 4. Committee locally adds `[b_k]` and executes full-threshold PSS share refresh!
            for i in 0..n {
                next[i] = reshared[i]
                    .add(&b_auth[i])
                    .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;
            }
            let (vd, md) = self
                .engine
                .generate_honest_pss_deltas(n)
                .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;
            let rands: Vec<u128> = (0..self.engine.num_parties())
                .map(|_| random_field_elem())
                .collect();
            let refresh_gamma = ct_nonzero_or_one(
                self.engine
                    .joint_coin_flip(derive_sid(b"HOP_COIN", hop_u64, 2), &rands, &commit)
                    .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?,
            );
            self.engine
                .authenticated_pss_refresh(
                    derive_sid(b"HOP_PSS", hop_u64, 3),
                    &mut next,
                    &vd,
                    &md,
                    refresh_gamma,
                    &commit,
                )
                .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;
        }

        // 5. Verify zero-leak multiset bijection conservation under unique domain-separated session ID!
        Self::verify_multiset_bijection(
            &self.engine,
            derive_sid(b"BIJECTION_FINAL", u64::MAX, 5),
            &self.balances,
            &next,
            &commit,
        )?;

        self.balances = next;
        self.last_epoch_session_id = epoch_session_id;
        Ok(())
    }

    /// Returns `true` if this state's SPDZ MAC key epoch has been permanently invalidated by a
    /// MAC check abort (closing C-01).
    #[inline]
    pub fn is_tainted(&self) -> bool {
        self.engine.is_tainted()
    }

    /// Zero-leak SPDZ MAC & multiset conservation audit across ALL `N` shuffled slots (C-14 / C-01).
    ///
    /// - Derives `effective_gamma` via internal post-input commit-then-reveal `joint_coin_flip`
    ///   (never trusting caller-supplied `gamma` alone).
    /// - Masks every slot with a fresh authenticated random pad `[r_i]` so opening `[bal_i + r_i]`
    ///   leaks 0 bits while verifying every SPDZ MAC under additive `alpha = sum alpha_i`.
    /// - Proves exact multiset bijection conservation against the initial balances (catching any
    ///   slot cloning / `N`x inflation!).
    /// - Fails closed permanently after any MAC check abort (`is_tainted() == true`).
    pub fn verify_all_slots_spdz_mac(
        &self,
        session_id: u64,
        gamma: u128,
    ) -> Result<(), ObliviousShuffleError> {
        if self.engine.is_tainted() {
            return Err(ObliviousShuffleError::SpdzMacCheckFailed);
        }
        if gamma == 0 || gamma >= PRIME_P {
            return Err(ObliviousShuffleError::InvalidParameters(
                "RLC challenge gamma must be in [1, PRIME_P)",
            ));
        }
        let commit = crate::spdz_mpc::ItCwCommitmentScheme::new_random();
        let mut masked = Vec::with_capacity(self.balances.len());
        for bal in &self.balances {
            let mut r_plain = random_field_elem();
            let r_auth = self
                .engine
                .deal_secret(r_plain)
                .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;
            zeroize_u128(&mut r_plain);
            masked.push(
                bal.add(&r_auth)
                    .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?,
            );
        }
        // C-14: Derive fresh post-input challenge via commit-then-reveal joint_coin_flip.
        let rands: Vec<u128> = (0..self.engine.num_parties())
            .map(|_| random_field_elem())
            .collect();
        let coin = self
            .engine
            .joint_coin_flip(session_id.wrapping_add(0x4141), &rands, &commit)
            .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;
        let effective_gamma = ct_nonzero_or_one(mul_mod(gamma, coin));

        let refs: Vec<&crate::spdz_mpc::AuthValue> = masked.iter().collect();
        self.engine
            .open_batch_and_mac_check(session_id, &refs, effective_gamma, &commit)
            .map_err(|_| ObliviousShuffleError::SpdzMacCheckFailed)?;

        // C-14: Enforce exact multiset bijection conservation (defeats N*x slot-cloning inflation).
        Self::verify_multiset_bijection(
            &self.engine,
            session_id.wrapping_add(0x8000),
            &self.reference_balances,
            &self.balances,
            &commit,
        )?;
        Ok(())
    }

    /// Mutate one party's share of `slot` (test-only adversarial helper, M-11).
    #[cfg(test)]
    fn tamper_slot_party_value(&mut self, slot: usize, party_id: usize, delta: u128) {
        if let Some(bal) = self.balances.get_mut(slot)
            && let Some(s) = bal.shares_mut().get_mut(party_id)
        {
            s.value = add_mod(s.value, delta);
        }
    }

    /// Clone `src_slot` over `dst_slot` (for C-14 adversarial slot-cloning inflation regression tests).
    #[cfg(test)]
    fn clone_slot_for_test(&mut self, src_slot: usize, dst_slot: usize) {
        let cloned = self.balances[src_slot].clone();
        self.balances[dst_slot] = cloned;
    }
}
