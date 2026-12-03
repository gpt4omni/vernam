#![forbid(unsafe_code)]
//! Trustless Distributed N-Party Beaver Triple Preprocessing over `F_(2^127 - 1)` (ZERO Trusted Dealer).
//!
//! Eliminates the in-process trusted Beaver dealer (`L-12`) by implementing a pure-Rust,
//! zero-dependency BGW + SPDZ distributed offline preprocessing protocol with:
//!
//! 1. **Step 1 (Zero-Dealer Additive Random Sharing):** Every party `i in 1..=N` independently
//!    samples local uniform field elements `(a_i, b_i)` via `fill_os_random` and distributes
//!    degree-`(t - 1)` Shamir shares accompanied by pairwise `SHA3-256` commitments and a
//!    privacy-preserving blinded degree-`(t - 1)` consistency check (Berlekamp-Welch). No single
//!    party (nor any coalition of `t - 1` parties) learns `a = sum a_i` or `b = sum b_i`.
//! 2. **Step 2 (BGW Degree-Reduction Multiplication for `c = a * b`):** Each party computes its
//!    local product share `d_i = a_share_i * b_share_i` (lying on a polynomial of degree
//!    `2(t - 1) < N`), re-shares `d_i` via a fresh random degree-`(t - 1)` Shamir polynomial, and
//!    combines received re-shares with the exact public Vandermonde/Lagrange recombination weights
//!    (`recombination_coeffs`) to obtain degree-`(t - 1)` shares of `c = a * b`.
//! 3. **Step 3 (Distributed SPDZ MAC Authentication):** Using the trustlessly generated distributed
//!    MAC key shares `alpha_share_i` (`alpha = sum alpha_i`), executes the same BGW degree-reduced
//!    multiplication protocol to produce authenticated MAC shares `(mac_a_i, mac_b_i, mac_c_i)`
//!    satisfying `sum lambda_i * mac_x_i = alpha * x (mod PRIME_P)`.
//! 4. **Step 4 (2-Challenge Commit-then-Reveal Triple Sacrifice Verification):** Pairs generated
//!    triples `(T_1, T_2)`, derives two independent post-input commit-then-reveal joint coin-flip
//!    challenges `(t, s) in (F_p^*)^2`, opens `rho = t*a1 - a2`, `sigma = s*b1 - b2`, and
//!    `z = (t*s)*c1 - c2 - sigma*a2 - rho*b2 - rho*sigma == 0`, verifies SPDZ MAC residuals on
//!    `(rho, sigma, z)` (`eps <= 2^-126`), and runs Berlekamp-Welch cheater localization on any
//!    Byzantine tampering in Step 1, Step 2, Step 3, or Step 4 (never revealing `alpha`).
//! 5. **Step 5 (`SpdzProtocolEngine`-Ready Conversion):** Converts verified `DistributedBeaverTriple`
//!    batches directly into `AuthBeaverTriple` and `SpdzPartyKey` instances ready for
//!    `SpdzProtocolEngine::sacrifice_verify_triple` and `SpdzProtocolEngine::mul_auth`.
//!
//! All secret intermediate shares, polynomial coefficients, and RREF matrices are volatile-zeroized
//! on drop via `crate::field::zeroize_u128` and `crate::ct_hardening::ZeroizeU128Vec`.

use std::error::Error;
use std::fmt;

use crate::ct_hardening::{ZeroizeU128Vec, ct_nonzero_or_one};
use crate::field::{
    PRIME_P, add_mod, ct_eq_u128, fill_os_random, mul_mod, sub_mod, try_inv_mod, zeroize_slice,
    zeroize_u128,
};
use crate::keccak::{Sha3_256, ct_eq_32};
use crate::spdz_mpc::{
    AuthBeaverTriple, AuthValue, SpdzCommitmentScheme, SpdzError, SpdzPartyKey, SpdzProtocolEngine,
    SpdzShare,
};

/// Upper bound on committee size to bound `O(N^3)` Berlekamp-Welch decoding latency.
pub const MAX_DISTRIBUTED_PARTIES: usize = 256;

/// Preprocessing protocol stage reported in error and blame diagnostics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PreprocessingStage {
    Step1RandomSharing,
    Step2BgwMultiplication,
    Step3MacAuthentication,
    Step4SacrificeVerification,
}

/// Which wire MAC (`a`, `b`, or `c`) is targeted by Step 3 authentication or fault injection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MacTarget {
    WireA,
    WireB,
    WireC,
}

/// Errors and localized Byzantine blame certificates emitted during trustless Beaver preprocessing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DistributedBeaverError {
    /// Invalid committee parameters (e.g. `threshold_t < 2` or `num_parties < 3*(t - 1) + 1`).
    InvalidConfig(&'static str),
    /// Field element outside canonical `[0, PRIME_P)`.
    FieldElementOutOfRange,
    /// Supplied party vector length does not match `config.num_parties`.
    PartyCountMismatch { expected: usize, got: usize },
    /// Pairwise commitment opening failed between `culprit_party` and `receiver_party`.
    CommitmentMismatch {
        culprit_party: u16,
        receiver_party: u16,
        stage: PreprocessingStage,
    },
    /// Active Byzantine share tampering detected and localized to `culprit_party`.
    ByzantineShareDetected {
        culprit_party: u16,
        stage: PreprocessingStage,
        detail: String,
    },
    /// Triple sacrifice check failed (`z != 0`), with optional localized culprit.
    SacrificeFailed {
        culprit_party: Option<u16>,
        stage: PreprocessingStage,
        detail: String,
    },
    /// SPDZ MAC residual verification failed, with optional localized culprit.
    MacCheckFailed {
        culprit_party: Option<u16>,
        stage: PreprocessingStage,
        detail: String,
    },
    /// Underlying `SpdzProtocolEngine` error during conversion or sealing.
    Spdz(SpdzError),
}

impl fmt::Display for DistributedBeaverError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidConfig(msg) => write!(f, "invalid distributed Beaver config: {msg}"),
            Self::FieldElementOutOfRange => write!(f, "field element >= PRIME_P"),
            Self::PartyCountMismatch { expected, got } => {
                write!(f, "party count mismatch: expected {expected}, got {got}")
            }
            Self::CommitmentMismatch {
                culprit_party,
                receiver_party,
                stage,
            } => write!(
                f,
                "commitment mismatch in {stage:?}: culprit party {culprit_party}, receiver {receiver_party}"
            ),
            Self::ByzantineShareDetected {
                culprit_party,
                stage,
                detail,
            } => write!(
                f,
                "Byzantine share detected in {stage:?} from party {culprit_party}: {detail}"
            ),
            Self::SacrificeFailed {
                culprit_party,
                stage,
                detail,
            } => write!(
                f,
                "Beaver sacrifice failed in {stage:?} (culprit={culprit_party:?}): {detail}"
            ),
            Self::MacCheckFailed {
                culprit_party,
                stage,
                detail,
            } => write!(
                f,
                "SPDZ MAC check failed in {stage:?} (culprit={culprit_party:?}): {detail}"
            ),
            Self::Spdz(err) => write!(f, "SPDZ engine error: {err}"),
        }
    }
}

impl Error for DistributedBeaverError {}

impl From<SpdzError> for DistributedBeaverError {
    fn from(err: SpdzError) -> Self {
        Self::Spdz(err)
    }
}

impl DistributedBeaverError {
    /// Extract the localized Byzantine culprit party ID (0-indexed `0..N`), if identified.
    pub fn culprit_party(&self) -> Option<u16> {
        match self {
            Self::CommitmentMismatch { culprit_party, .. } => Some(*culprit_party),
            Self::ByzantineShareDetected { culprit_party, .. } => Some(*culprit_party),
            Self::SacrificeFailed { culprit_party, .. } => *culprit_party,
            Self::MacCheckFailed { culprit_party, .. } => *culprit_party,
            _ => None,
        }
    }
}

/// Configuration for a trustless N-party distributed Beaver preprocessing committee.
///
/// Requires `threshold_t >= 2` and `num_parties >= 3 * (threshold_t - 1) + 1` (BGW active
/// security threshold, e.g., `(N=4, t=2)` or `(N=7, t=3)`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DistributedBeaverConfig {
    pub num_parties: usize,
    pub threshold_t: usize,
    pub epoch_id: u64,
    pub chain_id: u64,
}

impl DistributedBeaverConfig {
    /// Construct and validate a distributed Beaver preprocessing configuration.
    pub fn new(
        num_parties: usize,
        threshold_t: usize,
        epoch_id: u64,
        chain_id: u64,
    ) -> Result<Self, DistributedBeaverError> {
        if threshold_t < 2 {
            return Err(DistributedBeaverError::InvalidConfig(
                "threshold_t must be >= 2",
            ));
        }
        if num_parties > MAX_DISTRIBUTED_PARTIES {
            return Err(DistributedBeaverError::InvalidConfig(
                "num_parties exceeds MAX_DISTRIBUTED_PARTIES (256)",
            ));
        }
        let degree = threshold_t - 1;
        let min_parties = degree
            .checked_mul(3)
            .and_then(|v| v.checked_add(1))
            .ok_or(DistributedBeaverError::InvalidConfig(
                "threshold_t arithmetic overflow",
            ))?;
        if num_parties < min_parties {
            return Err(DistributedBeaverError::InvalidConfig(
                "num_parties must satisfy num_parties >= 3 * (threshold_t - 1) + 1",
            ));
        }
        Ok(Self {
            num_parties,
            threshold_t,
            epoch_id,
            chain_id,
        })
    }

    /// Polynomial degree `d = threshold_t - 1`.
    #[inline]
    pub const fn degree(&self) -> usize {
        self.threshold_t - 1
    }

    /// Maximum tolerable active Byzantine parties `e = threshold_t - 1` (`N >= 3e + 1`).
    #[inline]
    pub const fn max_byzantine(&self) -> usize {
        self.threshold_t - 1
    }

    /// Validate an already-constructed struct (guards against direct struct literal instantiation).
    pub fn validate(&self) -> Result<(), DistributedBeaverError> {
        let _ = Self::new(
            self.num_parties,
            self.threshold_t,
            self.epoch_id,
            self.chain_id,
        )?;
        Ok(())
    }
}

/// Optional fault-injection hook for verifying 100% detection and cheater localization across
/// Step 1, Step 2, Step 3, and Step 4.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum PreprocessingFault {
    #[default]
    None,
    /// Party `culprit_party` alters its dealt Step 1 share for `target_receiver` by `+delta`
    /// while recomputing its pairwise commitment (degree-`(t - 1)` polynomial violation).
    Step1CorruptDealtShare {
        culprit_party: u16,
        target_receiver: u16,
        wire_is_b: bool,
        delta: u128,
    },
    /// Party `culprit_party` sends an opening in Step 1 that contradicts its Phase 1 commitment.
    Step1CommitmentMismatch {
        culprit_party: u16,
        target_receiver: u16,
        wire_is_b: bool,
        delta: u128,
    },
    /// Party `culprit_party` adds `+delta` to its local product `d_i = a_share_i * b_share_i`
    /// before Step 2 degree-reduction re-sharing.
    Step2CorruptLocalProduct {
        culprit_party: u16,
        delta: u128,
    },
    /// Party `culprit_party` alters one re-shared point `h_i(x_j)` by `+delta` in Step 2.
    Step2CorruptReshare {
        culprit_party: u16,
        target_receiver: u16,
        delta: u128,
    },
    /// Party `culprit_party` adds `+delta` to its local MAC product `alpha_i * x_i` in Step 3.
    Step3CorruptMacProduct {
        culprit_party: u16,
        target: MacTarget,
        delta: u128,
    },
    /// Party `culprit_party` alters one re-shared MAC point in Step 3.
    Step3CorruptMacReshare {
        culprit_party: u16,
        target: MacTarget,
        target_receiver: u16,
        delta: u128,
    },
    /// Party `culprit_party` alters its final accumulated share right before Step 4 sacrifice.
    Step4CorruptShare {
        culprit_party: u16,
        corrupt_mac: bool,
        delta: u128,
    },
}

// ============================================================================
// Pure-Rust Field Sampling, Polynomial, Lagrange & Berlekamp-Welch Helpers
// ============================================================================

/// Sample a uniform canonical element in `[0, PRIME_P)` via OS randomness (`fill_os_random`)
/// using rejection sampling (strictly zero modulo bias) and volatile byte-buffer scrubbing.
fn sample_uniform_field() -> u128 {
    let mut buf = [0u8; 16];
    loop {
        fill_os_random(&mut buf);
        let candidate = u128::from_le_bytes(buf) & PRIME_P;
        if candidate < PRIME_P {
            zeroize_slice(&mut buf);
            return candidate;
        }
    }
}

/// Sample a fresh 32-byte commitment salt via `fill_os_random`.
fn sample_salt_32() -> [u8; 32] {
    let mut salt = [0u8; 32];
    fill_os_random(&mut salt);
    salt
}

/// Evaluate polynomial `coeffs[0] + coeffs[1]*x + ... + coeffs[d]*x^d (mod PRIME_P)` via Horner's rule.
pub fn eval_poly_horner(coeffs: &[u128], x: u128) -> u128 {
    let mut acc = 0u128;
    for &c in coeffs.iter().rev() {
        acc = add_mod(mul_mod(acc, x), c);
    }
    acc
}

/// Compute the exact Vandermonde/Lagrange recombination weights `lambda_0, ..., lambda_{N-1}`
/// over the 1-based evaluation points `x_i = i + 1` (`i in 0..N`) such that for ANY polynomial
/// `P(X)` of degree `< N`:
///
/// `P(0) = sum_{i=0}^{N-1} lambda_i * P(x_i) (mod PRIME_P)`.
pub fn recombination_coeffs(num_parties: usize) -> Result<Vec<u128>, DistributedBeaverError> {
    if num_parties < 2 || num_parties > MAX_DISTRIBUTED_PARTIES {
        return Err(DistributedBeaverError::InvalidConfig(
            "num_parties must be in 2..=256",
        ));
    }
    let mut lambdas = Vec::with_capacity(num_parties);
    for i in 0..num_parties {
        let xi = (i as u128) + 1;
        let mut num = 1u128;
        let mut den = 1u128;
        for j in 0..num_parties {
            if i == j {
                continue;
            }
            let xj = (j as u128) + 1;
            // (0 - x_j) / (x_i - x_j)
            num = mul_mod(num, sub_mod(0, xj));
            den = mul_mod(den, sub_mod(xi, xj));
        }
        let inv_den = try_inv_mod(den).ok_or(DistributedBeaverError::InvalidConfig(
            "non-invertible Vandermonde denominator",
        ))?;
        lambdas.push(mul_mod(num, inv_den));
    }
    Ok(lambdas)
}

/// Interpolate a polynomial at `X = 0` from distinct `(x_i, y_i)` evaluation points.
pub fn lagrange_interpolate_at_zero(
    points: &[(u128, u128)],
) -> Result<u128, DistributedBeaverError> {
    if points.is_empty() {
        return Err(DistributedBeaverError::InvalidConfig(
            "cannot interpolate empty point set",
        ));
    }
    let mut acc = 0u128;
    for (i, &(xi, yi)) in points.iter().enumerate() {
        if xi >= PRIME_P || yi >= PRIME_P {
            return Err(DistributedBeaverError::FieldElementOutOfRange);
        }
        let mut num = 1u128;
        let mut den = 1u128;
        for (j, &(xj, _)) in points.iter().enumerate() {
            if i == j {
                continue;
            }
            if xi == xj {
                return Err(DistributedBeaverError::InvalidConfig(
                    "duplicate x coordinate in Lagrange interpolation",
                ));
            }
            num = mul_mod(num, sub_mod(0, xj));
            den = mul_mod(den, sub_mod(xi, xj));
        }
        let inv_den = try_inv_mod(den).ok_or(DistributedBeaverError::InvalidConfig(
            "duplicate x coordinate in Lagrange interpolation",
        ))?;
        acc = add_mod(acc, mul_mod(yi, mul_mod(num, inv_den)));
    }
    Ok(acc)
}

/// Exact polynomial division `num(X) / den(X)` over `F_(2^127 - 1)` returning `(quotient, remainder)`.
fn poly_div_exact(num: &[u128], den: &[u128]) -> Option<(ZeroizeU128Vec, ZeroizeU128Vec)> {
    let mut den_deg = den.len();
    while den_deg > 0 && den[den_deg - 1] == 0 {
        den_deg -= 1;
    }
    if den_deg == 0 {
        return None;
    }
    let den_top = den_deg - 1;
    let inv_lead = try_inv_mod(den[den_top])?;

    let mut rem = ZeroizeU128Vec::new(num.to_vec());
    if rem.len() < den_deg {
        return Some((ZeroizeU128Vec::zeroed(1), rem));
    }
    let mut quot = ZeroizeU128Vec::zeroed(rem.len() - den_top);
    for i in (den_top..rem.len()).rev() {
        let coeff = rem[i];
        if coeff == 0 {
            continue;
        }
        let q = mul_mod(coeff, inv_lead);
        quot[i - den_top] = q;
        for j in 0..=den_top {
            let sub_term = mul_mod(q, den[j]);
            rem[i - den_top + j] = sub_mod(rem[i - den_top + j], sub_term);
        }
    }
    Some((quot, rem))
}

/// Zeroized polynomial-time `O(N^3)` Berlekamp-Welch decoder over `F_(2^127 - 1)`.
///
/// Given `m` points `(x_i, y_i)` (`x_i = i + 1` for `i in 0..m`), finds the unique polynomial
/// `P(X)` of degree `<= k - 1` agreeing with at least `m - e` points where `m >= k + 2*e`,
/// and returns `(P_coeffs, outlier_party_indices)` (0-indexed party IDs whose points disagree).
///
/// All intermediate RREF rows, error-locator polynomials, and quotients are held inside
/// `ZeroizeU128Vec` so secrets are volatile-zeroized on every exit path.
pub fn berlekamp_welch_decode_and_locate(
    points: &[(u64, u128)],
    k: usize,
    e: usize,
) -> Option<(ZeroizeU128Vec, Vec<u16>)> {
    if k == 0 || points.len() < k + 2 * e {
        return None;
    }
    let m = points.len();
    if e == 0 {
        // Degree check with 0 errors: interpolate from first k points and verify all m points.
        let base: Vec<(u128, u128)> = points[..k].iter().map(|&(x, y)| (x as u128, y)).collect();
        let coeffs = interpolate_coeffs(&base)?;
        let mut outliers = Vec::new();
        for (idx, &(x, y)) in points.iter().enumerate() {
            if eval_poly_horner(coeffs.as_slice(), x as u128) != y {
                outliers.push(idx as u16);
            }
        }
        return if outliers.is_empty() {
            Some((coeffs, outliers))
        } else {
            None
        };
    }

    let q_cols = k + e;
    let e_cols = e;
    let num_vars = q_cols + e_cols;

    let mut mat: Vec<ZeroizeU128Vec> = (0..m)
        .map(|_| ZeroizeU128Vec::zeroed(num_vars + 1))
        .collect();
    for (row_idx, &(xi_u64, yi)) in points.iter().enumerate() {
        let xi = xi_u64 as u128;
        let mut x_pow = 1u128;
        for j in 0..q_cols {
            mat[row_idx][j] = x_pow;
            x_pow = mul_mod(x_pow, xi);
        }
        let mut xe_pow = 1u128;
        for j in 0..e_cols {
            mat[row_idx][q_cols + j] = sub_mod(0, mul_mod(yi, xe_pow));
            xe_pow = mul_mod(xe_pow, xi);
        }
        mat[row_idx][num_vars] = mul_mod(yi, xe_pow);
    }

    // Gauss-Jordan RREF over F_(2^127 - 1).
    let mut pivot_cols: Vec<Option<usize>> = vec![None; m];
    let mut row = 0usize;
    for col in 0..num_vars {
        if row >= m {
            break;
        }
        let mut pivot_row = None;
        for (r, mat_row) in mat.iter().enumerate().skip(row) {
            if mat_row[col] != 0 {
                pivot_row = Some(r);
                break;
            }
        }
        let Some(pr) = pivot_row else {
            continue;
        };
        mat.swap(row, pr);
        let inv_p = try_inv_mod(mat[row][col])?;
        for c in col..=num_vars {
            mat[row][c] = mul_mod(mat[row][c], inv_p);
        }
        for r in 0..m {
            if r == row || mat[r][col] == 0 {
                continue;
            }
            let factor = mat[r][col];
            for c in col..=num_vars {
                let prod = mul_mod(factor, mat[row][c]);
                mat[r][c] = sub_mod(mat[r][c], prod);
            }
        }
        pivot_cols[row] = Some(col);
        row += 1;
    }

    for mat_row in mat.iter().skip(row) {
        if mat_row[num_vars] != 0 {
            return None;
        }
    }

    let mut sol = ZeroizeU128Vec::zeroed(num_vars);
    for r in 0..row {
        if let Some(col) = pivot_cols[r] {
            sol[col] = mat[r][num_vars];
        }
    }

    let q_poly = ZeroizeU128Vec::new(sol[..q_cols].to_vec());
    let mut e_poly = ZeroizeU128Vec::with_capacity(e + 1);
    for &v in &sol[q_cols..num_vars] {
        e_poly.push(v);
    }
    e_poly.push(1u128);

    let (quot, rem) = poly_div_exact(q_poly.as_slice(), e_poly.as_slice())?;
    if rem.iter().any(|&c| c != 0) {
        return None;
    }

    // Truncate quotient to degree < k, verifying no higher non-zero terms exist.
    if quot.len() > k && quot[k..].iter().any(|&c| c != 0) {
        return None;
    }
    let mut p_poly = ZeroizeU128Vec::zeroed(k);
    let copy_len = k.min(quot.len());
    p_poly[..copy_len].copy_from_slice(&quot[..copy_len]);

    let mut outliers = Vec::new();
    for (idx, &(x, y)) in points.iter().enumerate() {
        if eval_poly_horner(p_poly.as_slice(), x as u128) != y {
            outliers.push(idx as u16);
        }
    }
    if outliers.len() > e {
        return None;
    }
    Some((p_poly, outliers))
}

/// Interpolate exact polynomial coefficients of degree `< points.len()` in monomial basis.
fn interpolate_coeffs(points: &[(u128, u128)]) -> Option<ZeroizeU128Vec> {
    let k = points.len();
    let mut coeffs = ZeroizeU128Vec::zeroed(k);
    for (i, &(xi, yi)) in points.iter().enumerate() {
        let mut basis = ZeroizeU128Vec::zeroed(k);
        basis[0] = 1;
        let mut den = 1u128;
        let mut deg = 0usize;
        for (j, &(xj, _)) in points.iter().enumerate() {
            if i == j {
                continue;
            }
            let neg_xj = sub_mod(0, xj);
            for d in (0..=deg).rev() {
                let prev = basis[d];
                basis[d + 1] = add_mod(basis[d + 1], prev);
                basis[d] = mul_mod(prev, neg_xj);
            }
            deg += 1;
            den = mul_mod(den, sub_mod(xi, xj));
        }
        let scale = mul_mod(yi, try_inv_mod(den)?);
        for d in 0..k {
            coeffs[d] = add_mod(coeffs[d], mul_mod(basis[d], scale));
        }
    }
    Some(coeffs)
}

// ============================================================================
// Pairwise SHA3-256 Commitments & Post-Input Joint Coin Flip
// ============================================================================

/// Domain-separated `SHA3-256` commitment to a field element with 256-bit OS salt.
fn commit_field_elem(
    domain: &[u8],
    config: &DistributedBeaverConfig,
    round_id: u64,
    sender: u16,
    receiver: u16,
    value: u128,
    salt: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(domain);
    h.update(&config.chain_id.to_le_bytes());
    h.update(&config.epoch_id.to_le_bytes());
    h.update(&round_id.to_le_bytes());
    h.update(&sender.to_le_bytes());
    h.update(&receiver.to_le_bytes());
    h.update(&value.to_le_bytes());
    h.update(salt);
    h.finalize()
}

/// Pairwise opening record for a Shamir share sent from `dealer` to `receiver`.
struct ShareOpening {
    value: u128,
    salt: [u8; 32],
    commitment: [u8; 32],
}

impl Drop for ShareOpening {
    fn drop(&mut self) {
        zeroize_u128(&mut self.value);
        zeroize_slice(&mut self.salt);
    }
}

/// 2-phase commit-then-reveal joint coin flip across all `N` parties producing a uniform
/// post-input challenge in `F_p^*` (`[1, PRIME_P)`).
fn distributed_joint_coin_flip(
    config: &DistributedBeaverConfig,
    domain: &[u8],
    round_id: u64,
    transcript_binding: &[u8; 32],
) -> Result<(u128, [u8; 32]), DistributedBeaverError> {
    let n = config.num_parties;
    let mut rands = ZeroizeU128Vec::zeroed(n);
    let mut salts = vec![[0u8; 32]; n];
    let mut commits = vec![[0u8; 32]; n];

    // Phase 1: Every party independently samples and commits before seeing any other party's coin.
    for i in 0..n {
        rands[i] = sample_uniform_field();
        salts[i] = sample_salt_32();
        let mut h = Sha3_256::new();
        h.update(domain);
        h.update(transcript_binding);
        h.update(&config.chain_id.to_le_bytes());
        h.update(&config.epoch_id.to_le_bytes());
        h.update(&round_id.to_le_bytes());
        h.update(&(i as u16).to_le_bytes());
        h.update(&rands[i].to_le_bytes());
        h.update(&salts[i]);
        commits[i] = h.finalize();
    }

    // Phase 2: Open all commitments and sum into the joint coin.
    let mut acc = 0u128;
    let mut transcript = Sha3_256::new();
    transcript.update(domain);
    transcript.update(transcript_binding);
    for i in 0..n {
        let mut h = Sha3_256::new();
        h.update(domain);
        h.update(transcript_binding);
        h.update(&config.chain_id.to_le_bytes());
        h.update(&config.epoch_id.to_le_bytes());
        h.update(&round_id.to_le_bytes());
        h.update(&(i as u16).to_le_bytes());
        h.update(&rands[i].to_le_bytes());
        h.update(&salts[i]);
        let recomputed = h.finalize();
        if !ct_eq_32(&commits[i], &recomputed) {
            for s in &mut salts {
                zeroize_slice(s);
            }
            return Err(DistributedBeaverError::CommitmentMismatch {
                culprit_party: i as u16,
                receiver_party: i as u16,
                stage: PreprocessingStage::Step4SacrificeVerification,
            });
        }
        transcript.update(&commits[i]);
        acc = add_mod(acc, rands[i]);
    }
    for s in &mut salts {
        zeroize_slice(s);
    }
    Ok((ct_nonzero_or_one(acc), transcript.finalize()))
}

// ============================================================================
// Internal Zero-Dealer Shamir Dealing & Blinding Degree Verification
// ============================================================================

/// Result of one party dealing a degree-`(t - 1)` Shamir polynomial across all `N` parties.
struct DealtPolynomial {
    dealer: u16,
    openings: Vec<ShareOpening>,
    root_commitment: [u8; 32],
}

/// Deal a secret `secret` via a fresh random degree-`(t - 1)` Shamir polynomial.
fn deal_shamir_polynomial(
    config: &DistributedBeaverConfig,
    domain: &[u8],
    round_id: u64,
    dealer: u16,
    secret: u128,
) -> DealtPolynomial {
    let n = config.num_parties;
    let mut coeffs = ZeroizeU128Vec::zeroed(config.threshold_t);
    coeffs[0] = secret;
    for k in 1..config.threshold_t {
        coeffs[k] = sample_uniform_field();
    }

    let mut openings = Vec::with_capacity(n);
    let mut root_hasher = Sha3_256::new();
    root_hasher.update(domain);
    root_hasher.update(&round_id.to_le_bytes());
    root_hasher.update(&dealer.to_le_bytes());

    for j in 0..n {
        let xj = (j as u128) + 1;
        let share = eval_poly_horner(coeffs.as_slice(), xj);
        let salt = sample_salt_32();
        let commitment = commit_field_elem(domain, config, round_id, dealer, j as u16, share, &salt);
        root_hasher.update(&commitment);
        openings.push(ShareOpening {
            value: share,
            salt,
            commitment,
        });
    }

    DealtPolynomial {
        dealer,
        openings,
        root_commitment: root_hasher.finalize(),
    }
}

/// Generate a fresh jointly random degree-`(t - 1)` blinding polynomial across all `N` parties
/// (used to verify degree-`(t - 1)` consistency and localize Step 3 cheaters with ZERO leakage).
fn generate_joint_random_degree_d_shares(
    config: &DistributedBeaverConfig,
    domain: &[u8],
    round_id: u64,
) -> ZeroizeU128Vec {
    let n = config.num_parties;
    let mut acc = ZeroizeU128Vec::zeroed(n);
    for i in 0..n {
        let mut s_i = sample_uniform_field();
        let dealt = deal_shamir_polynomial(config, domain, round_id, i as u16, s_i);
        zeroize_u128(&mut s_i);
        for j in 0..n {
            acc[j] = add_mod(acc[j], dealt.openings[j].value);
        }
    }
    acc
}

/// Verify pairwise commitment openings AND privacy-preserving degree-`(t - 1)` consistency of a
/// single dealer's dealt Shamir polynomial.
///
/// Uses an independent jointly generated degree-`(t - 1)` blinding polynomial `U(X)` and a
/// post-commitment joint challenge `gamma in F_p^*` to open `W_j = s_{dealer->j} + gamma * U(x_j)`.
/// Because `U(0)` is uniform and independent of any `t - 1` parties' view, `W(X)` leaks strictly
/// 0 bits about `s(0)`, while Berlekamp-Welch localizes any inconsistent share to `dealer`!
fn verify_dealt_polynomial(
    config: &DistributedBeaverConfig,
    domain: &[u8],
    round_id: u64,
    dealt: &DealtPolynomial,
    stage: PreprocessingStage,
) -> Result<(), DistributedBeaverError> {
    let n = config.num_parties;
    // 1. Verify every pairwise SHA3-256 commitment opening.
    for j in 0..n {
        let op = &dealt.openings[j];
        if op.value >= PRIME_P {
            return Err(DistributedBeaverError::ByzantineShareDetected {
                culprit_party: dealt.dealer,
                stage,
                detail: format!("non-canonical share sent to receiver {j}"),
            });
        }
        let recomputed = commit_field_elem(
            domain,
            config,
            round_id,
            dealt.dealer,
            j as u16,
            op.value,
            &op.salt,
        );
        if !ct_eq_32(&op.commitment, &recomputed) {
            return Err(DistributedBeaverError::CommitmentMismatch {
                culprit_party: dealt.dealer,
                receiver_party: j as u16,
                stage,
            });
        }
    }

    // 2. Privacy-preserving blinded degree-(t - 1) check via Berlekamp-Welch.
    let mask_shares = generate_joint_random_degree_d_shares(
        config,
        b"VRNM-DBEAVER-BLIND-DEG-MASK-V1",
        round_id ^ ((dealt.dealer as u64) << 48),
    );
    let (gamma, _) = distributed_joint_coin_flip(
        config,
        b"VRNM-DBEAVER-DEG-CHAL-V1",
        round_id ^ ((dealt.dealer as u64) << 48),
        &dealt.root_commitment,
    )?;

    let mut blinded_points: Vec<(u64, u128)> = Vec::with_capacity(n);
    for j in 0..n {
        let wj = add_mod(dealt.openings[j].value, mul_mod(gamma, mask_shares[j]));
        blinded_points.push(((j as u64) + 1, wj));
    }

    match berlekamp_welch_decode_and_locate(
        &blinded_points,
        config.threshold_t,
        config.max_byzantine(),
    ) {
        Some((_poly, outliers)) if outliers.is_empty() => Ok(()),
        Some((_poly, outliers)) => Err(DistributedBeaverError::ByzantineShareDetected {
            culprit_party: dealt.dealer,
            stage,
            detail: format!(
                "dealt shares violate degree-(t-1) polynomial at receiver(s) {outliers:?}"
            ),
        }),
        None => Err(DistributedBeaverError::ByzantineShareDetected {
            culprit_party: dealt.dealer,
            stage,
            detail: "dealt shares failed Berlekamp-Welch degree-(t-1) verification".into(),
        }),
    }
}

/// Execute Step 1: zero-dealer additive random sharing producing degree-`(t - 1)` Shamir shares
/// of a uniform secret `x = sum_{i=0}^{N-1} x_i (mod PRIME_P)` with pairwise commitment roots.
fn run_step1_zero_dealer_random_sharing(
    config: &DistributedBeaverConfig,
    domain: &[u8],
    round_id: u64,
    fault: PreprocessingFault,
    wire_is_b: bool,
) -> Result<(ZeroizeU128Vec, [u8; 32]), DistributedBeaverError> {
    let n = config.num_parties;
    let mut acc_shares = ZeroizeU128Vec::zeroed(n);
    let mut root_hasher = Sha3_256::new();
    root_hasher.update(domain);
    root_hasher.update(&round_id.to_le_bytes());

    for dealer in 0..n {
        let mut local_secret = sample_uniform_field();
        let mut dealt = deal_shamir_polynomial(config, domain, round_id, dealer as u16, local_secret);
        zeroize_u128(&mut local_secret);

        // Apply optional Step 1 adversarial fault injection for regression verification.
        match fault {
            PreprocessingFault::Step1CorruptDealtShare {
                culprit_party,
                target_receiver,
                wire_is_b: fb,
                delta,
            } if culprit_party as usize == dealer
                && fb == wire_is_b
                && (target_receiver as usize) < n =>
            {
                let rx = target_receiver as usize;
                dealt.openings[rx].value = add_mod(dealt.openings[rx].value, delta);
                // Recompute commitment as a malicious dealer committing to an inconsistent share.
                dealt.openings[rx].commitment = commit_field_elem(
                    domain,
                    config,
                    round_id,
                    culprit_party,
                    target_receiver,
                    dealt.openings[rx].value,
                    &dealt.openings[rx].salt,
                );
            }
            PreprocessingFault::Step1CommitmentMismatch {
                culprit_party,
                target_receiver,
                wire_is_b: fb,
                delta,
            } if culprit_party as usize == dealer
                && fb == wire_is_b
                && (target_receiver as usize) < n =>
            {
                let rx = target_receiver as usize;
                dealt.openings[rx].value = add_mod(dealt.openings[rx].value, delta);
            }
            _ => {}
        }

        verify_dealt_polynomial(
            config,
            domain,
            round_id,
            &dealt,
            PreprocessingStage::Step1RandomSharing,
        )?;

        root_hasher.update(&dealt.root_commitment);
        for j in 0..n {
            acc_shares[j] = add_mod(acc_shares[j], dealt.openings[j].value);
        }
    }

    Ok((acc_shares, root_hasher.finalize()))
}

/// Output of a BGW degree-reduced multiplication keeping dealt re-share transcripts for
/// zero-leakage dispute/blame resolution if Step 4 sacrifice aborts.
struct BgwMulResult {
    product_shares: ZeroizeU128Vec,
    reshare_transcripts: Vec<DealtPolynomial>,
    transcript_root: [u8; 32],
}

/// Execute BGW degree-reduction multiplication (`Step 2` or `Step 3`) on degree-`(t - 1)` shares
/// `lhs_shares` and `rhs_shares`, returning degree-`(t - 1)` shares of `lhs * rhs (mod PRIME_P)`.
#[allow(clippy::too_many_arguments)]
fn run_bgw_degree_reduction_mul(
    config: &DistributedBeaverConfig,
    domain: &[u8],
    round_id: u64,
    lhs_shares: &ZeroizeU128Vec,
    rhs_shares: &ZeroizeU128Vec,
    lambdas: &[u128],
    stage: PreprocessingStage,
    product_fault: Option<(u16, u128)>,
    reshare_fault: Option<(u16, u16, u128)>,
) -> Result<BgwMulResult, DistributedBeaverError> {
    let n = config.num_parties;
    let mut product_shares = ZeroizeU128Vec::zeroed(n);
    let mut reshare_transcripts = Vec::with_capacity(n);
    let mut root_hasher = Sha3_256::new();
    root_hasher.update(domain);
    root_hasher.update(&round_id.to_le_bytes());

    for i in 0..n {
        let mut d_i = mul_mod(lhs_shares[i], rhs_shares[i]);
        if let Some((culprit, delta)) = product_fault
            && culprit as usize == i
        {
            d_i = add_mod(d_i, delta);
        }

        let mut dealt = deal_shamir_polynomial(config, domain, round_id, i as u16, d_i);
        zeroize_u128(&mut d_i);

        if let Some((culprit, target_rx, delta)) = reshare_fault
            && culprit as usize == i
            && (target_rx as usize) < n
        {
            let rx = target_rx as usize;
            dealt.openings[rx].value = add_mod(dealt.openings[rx].value, delta);
            dealt.openings[rx].commitment = commit_field_elem(
                domain,
                config,
                round_id,
                culprit,
                target_rx,
                dealt.openings[rx].value,
                &dealt.openings[rx].salt,
            );
        }

        verify_dealt_polynomial(config, domain, round_id, &dealt, stage)?;

        root_hasher.update(&dealt.root_commitment);
        let lam_i = lambdas[i];
        for j in 0..n {
            product_shares[j] = add_mod(product_shares[j], mul_mod(lam_i, dealt.openings[j].value));
        }
        reshare_transcripts.push(dealt);
    }

    Ok(BgwMulResult {
        product_shares,
        reshare_transcripts,
        transcript_root: root_hasher.finalize(),
    })
}

// ============================================================================
// Trustless Distributed MAC Key
// ============================================================================

/// Trustlessly generated distributed SPDZ MAC key `alpha = sum alpha_i (mod PRIME_P)`.
///
/// Generated via Step 1 zero-dealer random sharing so NO single party (nor any `t - 1` coalition)
/// ever learns `alpha`. Volatile-zeroized on `Drop` via `ZeroizeU128Vec`.
pub struct DistributedMacKey {
    config: DistributedBeaverConfig,
    alpha_shamir_shares: ZeroizeU128Vec,
    commitment_root: [u8; 32],
}

impl fmt::Debug for DistributedMacKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DistributedMacKey")
            .field("config", &self.config)
            .field("alpha_shamir_shares", &"<redacted>")
            .finish()
    }
}

impl DistributedMacKey {
    /// Generate a fresh non-zero distributed SPDZ MAC key `alpha` with ZERO trusted dealer.
    pub fn generate_trustless(
        config: DistributedBeaverConfig,
    ) -> Result<Self, DistributedBeaverError> {
        config.validate()?;
        let lambdas = recombination_coeffs(config.num_parties)?;
        let mut attempt = 0u64;
        loop {
            let round_id = config
                .epoch_id
                .wrapping_mul(0x9E37_79B9_7F4A_7C15)
                .wrapping_add(attempt);
            let (shares, root) = run_step1_zero_dealer_random_sharing(
                &config,
                b"VRNM-DBEAVER-MAC-KEY-DKG-V1",
                round_id,
                PreprocessingFault::None,
                false,
            )?;

            // Verify alpha != 0 without leaking alpha by multiplying alpha with a fresh random mask
            // r != 0 (checking alpha * r != 0). In practice Pr[alpha == 0] = 2^-127.
            let (mask_r, _) = run_step1_zero_dealer_random_sharing(
                &config,
                b"VRNM-DBEAVER-MAC-NZCHK-V1",
                round_id ^ 0xA5A5_5A5A_F0F0_0F0F,
                PreprocessingFault::None,
                false,
            )?;
            let prod = run_bgw_degree_reduction_mul(
                &config,
                b"VRNM-DBEAVER-MAC-NZMUL-V1",
                round_id,
                &shares,
                &mask_r,
                &lambdas,
                PreprocessingStage::Step1RandomSharing,
                None,
                None,
            )?;
            let mut opened = 0u128;
            for i in 0..config.num_parties {
                opened = add_mod(opened, mul_mod(lambdas[i], prod.product_shares[i]));
            }
            let is_nonzero = !ct_eq_u128(opened, 0);
            zeroize_u128(&mut opened);
            if is_nonzero {
                return Ok(Self {
                    config,
                    alpha_shamir_shares: shares,
                    commitment_root: root,
                });
            }
            attempt = attempt.wrapping_add(1);
        }
    }

    /// Borrow the committee configuration.
    #[inline]
    pub const fn config(&self) -> DistributedBeaverConfig {
        self.config
    }

    /// Commitment root binding the distributed MAC key DKG transcript.
    #[inline]
    pub const fn commitment_root(&self) -> &[u8; 32] {
        &self.commitment_root
    }

    /// Read one party's degree-`(t - 1)` Shamir share of `alpha`.
    #[inline]
    pub fn shamir_share(&self, party_id: usize) -> Option<u128> {
        self.alpha_shamir_shares.get(party_id).copied()
    }

    /// Convert the distributed Shamir MAC key shares into `SpdzProtocolEngine`-compatible
    /// additive `SpdzPartyKey`s (`alpha_hat_i = lambda_i * alpha_shamir_i mod PRIME_P`)
    /// WITHOUT ever reconstructing global `alpha` in RAM.
    pub fn to_spdz_party_keys(&self) -> Result<Vec<SpdzPartyKey>, DistributedBeaverError> {
        let lambdas = recombination_coeffs(self.config.num_parties)?;
        let mut keys = Vec::with_capacity(self.config.num_parties);
        for i in 0..self.config.num_parties {
            let mut alpha_hat = mul_mod(lambdas[i], self.alpha_shamir_shares[i]);
            let key = SpdzPartyKey::new(i as u16, alpha_hat)?;
            zeroize_u128(&mut alpha_hat);
            keys.push(key);
        }
        Ok(keys)
    }
}

// ============================================================================
// Public Output Types (`PartyBeaverShare`, `DistributedBeaverTriple`, Batch)
// ============================================================================

/// One party's private authenticated degree-`(t - 1)` Shamir share of a Beaver triple.
///
/// Redacts `Debug` and volatile-zeroizes every secret field element on `Drop` via `zeroize_u128`.
#[derive(Clone, PartialEq, Eq)]
pub struct PartyBeaverShare {
    pub party_id: u16,
    pub eval_x: u128,
    pub a: u128,
    pub b: u128,
    pub c: u128,
    pub mac_a: u128,
    pub mac_b: u128,
    pub mac_c: u128,
}

impl fmt::Debug for PartyBeaverShare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PartyBeaverShare")
            .field("party_id", &self.party_id)
            .field("eval_x", &self.eval_x)
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl Drop for PartyBeaverShare {
    fn drop(&mut self) {
        zeroize_u128(&mut self.a);
        zeroize_u128(&mut self.b);
        zeroize_u128(&mut self.c);
        zeroize_u128(&mut self.mac_a);
        zeroize_u128(&mut self.mac_b);
        zeroize_u128(&mut self.mac_c);
    }
}

/// Verified, trustlessly generated N-party distributed Beaver multiplication triple.
///
/// Holds degree-`(t - 1)` Shamir shares and SPDZ MAC shares for `(a, b, c = a * b)` verified by
/// 2-challenge commit-then-reveal sacrifice, ready to convert into `SpdzProtocolEngine`-native
/// `AuthBeaverTriple` instances.
pub struct DistributedBeaverTriple {
    pub config: DistributedBeaverConfig,
    pub triple_id: u64,
    pub party_shares: Vec<PartyBeaverShare>,
    pub sacrifice_verified: bool,
    pub sacrifice_transcript_hash: [u8; 32],
}

impl fmt::Debug for DistributedBeaverTriple {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DistributedBeaverTriple")
            .field("config", &self.config)
            .field("triple_id", &self.triple_id)
            .field("sacrifice_verified", &self.sacrifice_verified)
            .field("party_shares", &"<redacted>")
            .finish()
    }
}

impl DistributedBeaverTriple {
    /// Convert this distributed Shamir triple into `N`-party additive SPDZ `AuthValue`s
    /// `([a], [b], [c])` using public Lagrange recombination weights (`hat_x_i = lambda_i * x_i`).
    pub fn to_spdz_additive_values(
        &self,
    ) -> Result<(AuthValue, AuthValue, AuthValue), DistributedBeaverError> {
        let n = self.config.num_parties;
        if self.party_shares.len() != n {
            return Err(DistributedBeaverError::PartyCountMismatch {
                expected: n,
                got: self.party_shares.len(),
            });
        }
        let lambdas = recombination_coeffs(n)?;
        let mut shares_a = Vec::with_capacity(n);
        let mut shares_b = Vec::with_capacity(n);
        let mut shares_c = Vec::with_capacity(n);

        for (i, ps) in self.party_shares.iter().enumerate() {
            let lam = lambdas[i];
            shares_a.push(SpdzShare::new(
                ps.party_id,
                mul_mod(lam, ps.a),
                mul_mod(lam, ps.mac_a),
            )?);
            shares_b.push(SpdzShare::new(
                ps.party_id,
                mul_mod(lam, ps.b),
                mul_mod(lam, ps.mac_b),
            )?);
            shares_c.push(SpdzShare::new(
                ps.party_id,
                mul_mod(lam, ps.c),
                mul_mod(lam, ps.mac_c),
            )?);
        }

        Ok((
            AuthValue::from_shares(shares_a)?,
            AuthValue::from_shares(shares_b)?,
            AuthValue::from_shares(shares_c)?,
        ))
    }

    /// Convert into an `AuthBeaverTriple` for ingestion into `SpdzProtocolEngine`.
    ///
    /// Note: `SpdzProtocolEngine` requires its own engine-bound `sacrifice_seal` via
    /// `SpdzProtocolEngine::sacrifice_verify_triple` (see [`Self::seal_pair_for_spdz_engine`]).
    pub fn to_spdz_unverified_triple(&self) -> Result<AuthBeaverTriple, DistributedBeaverError> {
        let (a, b, c) = self.to_spdz_additive_values()?;
        Ok(AuthBeaverTriple::from_unverified(a, b, c)?)
    }

    /// Convert a pair of distributed triples `(primary, sacrifice)` and stamp an engine-bound
    /// `sacrifice_seal` via `engine.sacrifice_verify_triple(...)` so the resulting
    /// `AuthBeaverTriple` can be consumed directly by `SpdzProtocolEngine::mul_auth`.
    pub fn seal_pair_for_spdz_engine<C: SpdzCommitmentScheme>(
        primary: Self,
        sacrifice: Self,
        engine: &SpdzProtocolEngine,
        session_id: u64,
        commit_scheme: &C,
    ) -> Result<AuthBeaverTriple, DistributedBeaverError> {
        let p_triple = primary.to_spdz_unverified_triple()?;
        let s_triple = sacrifice.to_spdz_unverified_triple()?;
        let t_chal = ct_nonzero_or_one(sample_uniform_field());
        Ok(engine.sacrifice_verify_triple(session_id, p_triple, s_triple, t_chal, commit_scheme)?)
    }
}

/// Output batch from [`run_trustless_beaver_preprocessing_batch`].
pub struct DistributedBeaverBatch {
    pub config: DistributedBeaverConfig,
    pub triples: Vec<DistributedBeaverTriple>,
    pub sacrificed_count: usize,
    pub batch_transcript_hash: [u8; 32],
}

impl fmt::Debug for DistributedBeaverBatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DistributedBeaverBatch")
            .field("config", &self.config)
            .field("triples_len", &self.triples.len())
            .field("sacrificed_count", &self.sacrificed_count)
            .finish()
    }
}

// ============================================================================
// Internal Raw Triple & Dispute/Blame Localization (Steps 1-4)
// ============================================================================

struct RawDistributedTriple {
    triple_id: u64,
    a_shares: ZeroizeU128Vec,
    b_shares: ZeroizeU128Vec,
    c_shares: ZeroizeU128Vec,
    mac_a_shares: ZeroizeU128Vec,
    mac_b_shares: ZeroizeU128Vec,
    mac_c_shares: ZeroizeU128Vec,
    c_reshare_transcripts: Vec<DealtPolynomial>,
    mac_a_reshare_transcripts: Vec<DealtPolynomial>,
    mac_b_reshare_transcripts: Vec<DealtPolynomial>,
    mac_c_reshare_transcripts: Vec<DealtPolynomial>,
    commitment_root: [u8; 32],
}

fn generate_raw_distributed_triple(
    config: &DistributedBeaverConfig,
    mac_key: &DistributedMacKey,
    triple_id: u64,
    lambdas: &[u128],
    fault: PreprocessingFault,
) -> Result<RawDistributedTriple, DistributedBeaverError> {
    let base_round = config
        .epoch_id
        .wrapping_mul(0x517C_C1B7_2722_0A95)
        .wrapping_add(triple_id.wrapping_mul(16));

    // Step 1: Zero-dealer additive random sharing for `a` and `b`.
    let (a_shares, root_a) = run_step1_zero_dealer_random_sharing(
        config,
        b"VRNM-DBEAVER-STEP1-A-V1",
        base_round,
        fault,
        false,
    )?;
    let (b_shares, root_b) = run_step1_zero_dealer_random_sharing(
        config,
        b"VRNM-DBEAVER-STEP1-B-V1",
        base_round.wrapping_add(1),
        fault,
        true,
    )?;

    // Step 2: BGW degree-reduction multiplication for `c = a * b`.
    let step2_prod_fault = match fault {
        PreprocessingFault::Step2CorruptLocalProduct {
            culprit_party,
            delta,
        } => Some((culprit_party, delta)),
        _ => None,
    };
    let step2_reshare_fault = match fault {
        PreprocessingFault::Step2CorruptReshare {
            culprit_party,
            target_receiver,
            delta,
        } => Some((culprit_party, target_receiver, delta)),
        _ => None,
    };
    let c_mul = run_bgw_degree_reduction_mul(
        config,
        b"VRNM-DBEAVER-STEP2-C-V1",
        base_round.wrapping_add(2),
        &a_shares,
        &b_shares,
        lambdas,
        PreprocessingStage::Step2BgwMultiplication,
        step2_prod_fault,
        step2_reshare_fault,
    )?;

    // Step 3: Distributed SPDZ MAC authentication (`mac_x = alpha * x`).
    let step3_fault_for = |target: MacTarget| {
        let pf = match fault {
            PreprocessingFault::Step3CorruptMacProduct {
                culprit_party,
                target: t,
                delta,
            } if t == target => Some((culprit_party, delta)),
            _ => None,
        };
        let rf = match fault {
            PreprocessingFault::Step3CorruptMacReshare {
                culprit_party,
                target: t,
                target_receiver,
                delta,
            } if t == target => Some((culprit_party, target_receiver, delta)),
            _ => None,
        };
        (pf, rf)
    };

    let (pf_a, rf_a) = step3_fault_for(MacTarget::WireA);
    let mac_a_mul = run_bgw_degree_reduction_mul(
        config,
        b"VRNM-DBEAVER-STEP3-MACA-V1",
        base_round.wrapping_add(3),
        &mac_key.alpha_shamir_shares,
        &a_shares,
        lambdas,
        PreprocessingStage::Step3MacAuthentication,
        pf_a,
        rf_a,
    )?;

    let (pf_b, rf_b) = step3_fault_for(MacTarget::WireB);
    let mac_b_mul = run_bgw_degree_reduction_mul(
        config,
        b"VRNM-DBEAVER-STEP3-MACB-V1",
        base_round.wrapping_add(4),
        &mac_key.alpha_shamir_shares,
        &b_shares,
        lambdas,
        PreprocessingStage::Step3MacAuthentication,
        pf_b,
        rf_b,
    )?;

    let (pf_c, rf_c) = step3_fault_for(MacTarget::WireC);
    let mac_c_mul = run_bgw_degree_reduction_mul(
        config,
        b"VRNM-DBEAVER-STEP3-MACC-V1",
        base_round.wrapping_add(5),
        &mac_key.alpha_shamir_shares,
        &c_mul.product_shares,
        lambdas,
        PreprocessingStage::Step3MacAuthentication,
        pf_c,
        rf_c,
    )?;

    let mut root = Sha3_256::new();
    root.update(b"VRNM-DBEAVER-TRIPLE-COMMIT-V1");
    root.update(&triple_id.to_le_bytes());
    root.update(&root_a);
    root.update(&root_b);
    root.update(&c_mul.transcript_root);
    root.update(&mac_a_mul.transcript_root);
    root.update(&mac_b_mul.transcript_root);
    root.update(&mac_c_mul.transcript_root);

    let mut raw = RawDistributedTriple {
        triple_id,
        a_shares,
        b_shares,
        c_shares: c_mul.product_shares,
        mac_a_shares: mac_a_mul.product_shares,
        mac_b_shares: mac_b_mul.product_shares,
        mac_c_shares: mac_c_mul.product_shares,
        c_reshare_transcripts: c_mul.reshare_transcripts,
        mac_a_reshare_transcripts: mac_a_mul.reshare_transcripts,
        mac_b_reshare_transcripts: mac_b_mul.reshare_transcripts,
        mac_c_reshare_transcripts: mac_c_mul.reshare_transcripts,
        commitment_root: root.finalize(),
    };

    if let PreprocessingFault::Step4CorruptShare {
        culprit_party,
        corrupt_mac,
        delta,
    } = fault
        && (culprit_party as usize) < config.num_parties
    {
        let p = culprit_party as usize;
        if corrupt_mac {
            raw.mac_c_shares[p] = add_mod(raw.mac_c_shares[p], delta);
        } else {
            raw.c_shares[p] = add_mod(raw.c_shares[p], delta);
        }
    }

    Ok(raw)
}

/// Open a degree-`(t - 1)` Shamir-shared value with 2-phase commit-then-reveal, verify its
/// degree-`(t - 1)` consistency via Berlekamp-Welch, AND verify its SPDZ MAC residuals via
/// 2-phase commit-then-reveal + Berlekamp-Welch.
#[allow(clippy::too_many_arguments)]
fn open_and_verify_shamir_spdz(
    config: &DistributedBeaverConfig,
    mac_key: &DistributedMacKey,
    lambdas: &[u128],
    domain: &[u8],
    round_id: u64,
    val_shares: &[u128],
    mac_shares: &[u128],
) -> Result<u128, DistributedBeaverError> {
    let n = config.num_parties;

    // Phase 1: Commit value shares.
    let mut val_salts = vec![[0u8; 32]; n];
    let mut val_commits = vec![[0u8; 32]; n];
    for i in 0..n {
        if val_shares[i] >= PRIME_P || mac_shares[i] >= PRIME_P {
            for s in &mut val_salts {
                zeroize_slice(s);
            }
            return Err(DistributedBeaverError::ByzantineShareDetected {
                culprit_party: i as u16,
                stage: PreprocessingStage::Step4SacrificeVerification,
                detail: "non-canonical share during Step 4 opening".into(),
            });
        }
        val_salts[i] = sample_salt_32();
        val_commits[i] = commit_field_elem(
            domain,
            config,
            round_id,
            i as u16,
            0,
            val_shares[i],
            &val_salts[i],
        );
    }

    // Phase 2: Reveal and verify value commitments + Berlekamp-Welch degree-(t-1) check.
    let mut val_points: Vec<(u64, u128)> = Vec::with_capacity(n);
    for i in 0..n {
        let recomputed = commit_field_elem(
            domain,
            config,
            round_id,
            i as u16,
            0,
            val_shares[i],
            &val_salts[i],
        );
        if !ct_eq_32(&val_commits[i], &recomputed) {
            for s in &mut val_salts {
                zeroize_slice(s);
            }
            return Err(DistributedBeaverError::CommitmentMismatch {
                culprit_party: i as u16,
                receiver_party: i as u16,
                stage: PreprocessingStage::Step4SacrificeVerification,
            });
        }
        val_points.push(((i as u64) + 1, val_shares[i]));
    }
    for s in &mut val_salts {
        zeroize_slice(s);
    }

    let (val_poly, val_outliers) = berlekamp_welch_decode_and_locate(
        &val_points,
        config.threshold_t,
        config.max_byzantine(),
    )
    .ok_or_else(|| DistributedBeaverError::SacrificeFailed {
        culprit_party: None,
        stage: PreprocessingStage::Step4SacrificeVerification,
        detail: "opened value shares failed Berlekamp-Welch decoding".into(),
    })?;
    if let Some(&culprit) = val_outliers.first() {
        return Err(DistributedBeaverError::ByzantineShareDetected {
            culprit_party: culprit,
            stage: PreprocessingStage::Step4SacrificeVerification,
            detail: format!("corrupted opened value share localized to party {culprit}"),
        });
    }

    // Reconstruct opened value via Vandermonde/Lagrange weights (matches val_poly[0]).
    let mut opened = 0u128;
    for i in 0..n {
        opened = add_mod(opened, mul_mod(lambdas[i], val_shares[i]));
    }
    debug_assert_eq!(opened, val_poly[0]);

    // Phase 3 & 4: Commit-then-reveal SPDZ MAC residuals `delta_i = mac_i - alpha_i * opened`.
    let mut deltas = ZeroizeU128Vec::zeroed(n);
    let mut mac_salts = vec![[0u8; 32]; n];
    let mut mac_commits = vec![[0u8; 32]; n];
    for i in 0..n {
        deltas[i] = sub_mod(
            mac_shares[i],
            mul_mod(mac_key.alpha_shamir_shares[i], opened),
        );
        mac_salts[i] = sample_salt_32();
        mac_commits[i] = commit_field_elem(
            b"VRNM-DBEAVER-MAC-RESIDUAL-V1",
            config,
            round_id,
            i as u16,
            1,
            deltas[i],
            &mac_salts[i],
        );
    }

    let mut delta_points: Vec<(u64, u128)> = Vec::with_capacity(n);
    let mut residual_sum = 0u128;
    for i in 0..n {
        let recomputed = commit_field_elem(
            b"VRNM-DBEAVER-MAC-RESIDUAL-V1",
            config,
            round_id,
            i as u16,
            1,
            deltas[i],
            &mac_salts[i],
        );
        if !ct_eq_32(&mac_commits[i], &recomputed) {
            for s in &mut mac_salts {
                zeroize_slice(s);
            }
            zeroize_u128(&mut residual_sum);
            return Err(DistributedBeaverError::CommitmentMismatch {
                culprit_party: i as u16,
                receiver_party: i as u16,
                stage: PreprocessingStage::Step4SacrificeVerification,
            });
        }
        delta_points.push(((i as u64) + 1, deltas[i]));
        residual_sum = add_mod(residual_sum, mul_mod(lambdas[i], deltas[i]));
    }
    for s in &mut mac_salts {
        zeroize_slice(s);
    }

    // Berlekamp-Welch check on degree-(t-1) MAC residual shares catches single-party MAC tampering!
    if let Some((_delta_poly, delta_outliers)) = berlekamp_welch_decode_and_locate(
        &delta_points,
        config.threshold_t,
        config.max_byzantine(),
    ) && let Some(&culprit) = delta_outliers.first()
    {
        zeroize_u128(&mut residual_sum);
        return Err(DistributedBeaverError::ByzantineShareDetected {
            culprit_party: culprit,
            stage: PreprocessingStage::Step4SacrificeVerification,
            detail: format!("corrupted SPDZ MAC share localized to party {culprit}"),
        });
    }

    let mac_ok = ct_eq_u128(residual_sum, 0);
    zeroize_u128(&mut residual_sum);
    if !mac_ok {
        return Err(DistributedBeaverError::MacCheckFailed {
            culprit_party: None,
            stage: PreprocessingStage::Step4SacrificeVerification,
            detail: "SPDZ MAC residual sum != 0".into(),
        });
    }

    Ok(opened)
}

/// Localize a Byzantine cheater in Step 2 (`d_i != a_i * b_i`) on an ABORTED random triple.
///
/// Only invoked AFTER sacrifice/MAC verification fails and the triple is permanently discarded,
/// so opening the aborted random `(A(X), B(X))` reveals zero information about any live triple or
/// `alpha`.
fn localize_step2_culprit(
    config: &DistributedBeaverConfig,
    triple: &RawDistributedTriple,
) -> Option<u16> {
    let n = config.num_parties;
    let a_pts: Vec<(u64, u128)> = (0..n).map(|i| ((i as u64) + 1, triple.a_shares[i])).collect();
    let b_pts: Vec<(u64, u128)> = (0..n).map(|i| ((i as u64) + 1, triple.b_shares[i])).collect();

    let (a_poly, a_out) =
        berlekamp_welch_decode_and_locate(&a_pts, config.threshold_t, config.max_byzantine())?;
    if let Some(&c) = a_out.first() {
        return Some(c);
    }
    let (b_poly, b_out) =
        berlekamp_welch_decode_and_locate(&b_pts, config.threshold_t, config.max_byzantine())?;
    if let Some(&c) = b_out.first() {
        return Some(c);
    }

    for i in 0..n {
        let xi = (i as u128) + 1;
        let expected_d_i = mul_mod(
            eval_poly_horner(a_poly.as_slice(), xi),
            eval_poly_horner(b_poly.as_slice(), xi),
        );
        let h_pts: Vec<(u64, u128)> = (0..n)
            .map(|j| ((j as u64) + 1, triple.c_reshare_transcripts[i].openings[j].value))
            .collect();
        let (h_poly, h_out) =
            berlekamp_welch_decode_and_locate(&h_pts, config.threshold_t, config.max_byzantine())?;
        if !h_out.is_empty() || !ct_eq_u128(h_poly[0], expected_d_i) {
            return Some(i as u16);
        }
    }
    None
}

/// Zero-leakage localization of a Byzantine cheater in Step 3 (`d_i != alpha_i * x_i`) on an
/// ABORTED random triple WITHOUT EVER REVEALING `alpha` OR ANY HONEST `alpha_i`!
///
/// Opens the aborted random polynomial `X_poly` (`a`, `b`, or `c`), generates a fresh jointly
/// random degree-`(t - 1)` blinding polynomial `U(X)` whose evaluations `U(x_i)` are Shamir-shared,
/// and opens the masked quotient `w_i = h_i(0) * X_poly(x_i)^(-1) + U(x_i)`.
///
/// For every honest party `i`, `w_i = (alpha_poly + U)(x_i)` lies on a uniform random degree-`(t-1)`
/// polynomial (leaking strictly 0 bits of `alpha`). For any cheating party `i*` who injected
/// `delta != 0`, `w_{i*} != (alpha_poly + U)(x_{i*})` and Berlekamp-Welch (`N >= 3(t-1)+1`)
/// uniquely localizes `i*`!
fn localize_step3_culprit_zero_leakage(
    config: &DistributedBeaverConfig,
    x_shares: &[u128],
    mac_reshare_transcripts: &[DealtPolynomial],
    round_salt: u64,
) -> Option<u16> {
    let n = config.num_parties;
    let x_pts: Vec<(u64, u128)> = (0..n).map(|i| ((i as u64) + 1, x_shares[i])).collect();
    let (x_poly, x_out) =
        berlekamp_welch_decode_and_locate(&x_pts, config.threshold_t, config.max_byzantine())?;
    if let Some(&c) = x_out.first() {
        return Some(c);
    }

    // Generate a fresh jointly random degree-(t - 1) blinding polynomial U(X) evaluated at x_1..x_N.
    let u_evals = generate_joint_random_degree_d_shares(
        config,
        b"VRNM-DBEAVER-STEP3-DISPUTE-MASK-V1",
        round_salt,
    );

    let mut masked_quotients: Vec<(u64, u128)> = Vec::with_capacity(n);
    for i in 0..n {
        let xi = (i as u128) + 1;
        let x_val = eval_poly_horner(x_poly.as_slice(), xi);

        // Shamir-share U(x_i) across the committee so committee members combine shares locally
        // without reconstructing h_i(0) in the clear.
        let u_i_dealt = deal_shamir_polynomial(
            config,
            b"VRNM-DBEAVER-STEP3-DISPUTE-USHARE-V1",
            round_salt.wrapping_add(i as u64),
            i as u16,
            u_evals[i],
        );

        if x_val == 0 {
            // If x_val == 0, honest d_i == alpha_i * 0 == 0 (reveals 0 bits of alpha_i).
            let h_pts: Vec<(u64, u128)> = (0..n)
                .map(|j| ((j as u64) + 1, mac_reshare_transcripts[i].openings[j].value))
                .collect();
            let (h_poly, _) = berlekamp_welch_decode_and_locate(
                &h_pts,
                config.threshold_t,
                config.max_byzantine(),
            )?;
            if !ct_eq_u128(h_poly[0], 0) {
                return Some(i as u16);
            }
            // Cannot divide by 0; skip point (with N >= 3d + 1, Pr[x_val == 0] = 2^-127).
            continue;
        }

        let inv_x = try_inv_mod(x_val)?;
        let mut combined_pts: Vec<(u64, u128)> = Vec::with_capacity(n);
        for j in 0..n {
            let h_ij = mac_reshare_transcripts[i].openings[j].value;
            let u_ij = u_i_dealt.openings[j].value;
            let w_ij = add_mod(mul_mod(h_ij, inv_x), u_ij);
            combined_pts.push(((j as u64) + 1, w_ij));
        }
        let (w_poly, _) = berlekamp_welch_decode_and_locate(
            &combined_pts,
            config.threshold_t,
            config.max_byzantine(),
        )?;
        masked_quotients.push(((i as u64) + 1, w_poly[0]));
    }

    let (_alpha_plus_u, outliers) = berlekamp_welch_decode_and_locate(
        &masked_quotients,
        config.threshold_t,
        config.max_byzantine(),
    )?;
    outliers.first().copied()
}

/// Inspect an aborted triple pair `(t1, t2)` to localize whether the fault occurred in Step 2
/// or Step 3 (without ever leaking `alpha`).
fn localize_aborted_pair_culprit(
    config: &DistributedBeaverConfig,
    t1: &RawDistributedTriple,
    t2: &RawDistributedTriple,
) -> Option<(u16, PreprocessingStage, &'static str)> {
    // Check Step 2 product consistency first on both aborted triples.
    if let Some(c) = localize_step2_culprit(config, t1) {
        return Some((
            c,
            PreprocessingStage::Step2BgwMultiplication,
            "localized Step 2 corrupted product share d_i != a_i * b_i on primary triple",
        ));
    }
    if let Some(c) = localize_step2_culprit(config, t2) {
        return Some((
            c,
            PreprocessingStage::Step2BgwMultiplication,
            "localized Step 2 corrupted product share d_i != a_i * b_i on sacrifice triple",
        ));
    }

    // Check Step 3 MAC product consistency via zero-leakage masked-quotient Berlekamp-Welch.
    for (idx, tr) in [(0u64, t1), (1u64, t2)] {
        let base = tr
            .triple_id
            .wrapping_mul(31)
            .wrapping_add(idx.wrapping_mul(7));
        if let Some(c) = localize_step3_culprit_zero_leakage(
            config,
            tr.a_shares.as_slice(),
            &tr.mac_a_reshare_transcripts,
            base.wrapping_add(1),
        ) {
            return Some((
                c,
                PreprocessingStage::Step3MacAuthentication,
                "localized Step 3 corrupted MAC share for wire a (zero-leakage BW)",
            ));
        }
        if let Some(c) = localize_step3_culprit_zero_leakage(
            config,
            tr.b_shares.as_slice(),
            &tr.mac_b_reshare_transcripts,
            base.wrapping_add(2),
        ) {
            return Some((
                c,
                PreprocessingStage::Step3MacAuthentication,
                "localized Step 3 corrupted MAC share for wire b (zero-leakage BW)",
            ));
        }
        if let Some(c) = localize_step3_culprit_zero_leakage(
            config,
            tr.c_shares.as_slice(),
            &tr.mac_c_reshare_transcripts,
            base.wrapping_add(3),
        ) {
            return Some((
                c,
                PreprocessingStage::Step3MacAuthentication,
                "localized Step 3 corrupted MAC share for wire c (zero-leakage BW)",
            ));
        }
    }
    None
}

/// Step 4: Execute 2-challenge commit-then-reveal triple sacrifice verification on `(t1, t2)`.
///
/// Derives two independent post-input joint coin-flip challenges `(t, s) in (F_p^*)^2`, opens
/// `rho = t*a1 - a2`, `sigma = s*b1 - b2`, and `z = (t*s)*c1 - c2 - sigma*a2 - rho*b2 - rho*sigma`,
/// checks `z == 0` AND SPDZ MAC residuals on `(rho, sigma, z)`, and localizes any Byzantine party
/// via Berlekamp-Welch upon failure.
fn sacrifice_verify_raw_pair(
    config: &DistributedBeaverConfig,
    mac_key: &DistributedMacKey,
    lambdas: &[u128],
    t1: RawDistributedTriple,
    t2: RawDistributedTriple,
) -> Result<DistributedBeaverTriple, DistributedBeaverError> {
    let n = config.num_parties;

    let mut pair_commit = Sha3_256::new();
    pair_commit.update(b"VRNM-DBEAVER-SAC-PAIR-V1");
    pair_commit.update(&t1.commitment_root);
    pair_commit.update(&t2.commitment_root);
    let pair_root = pair_commit.finalize();

    // Two independent post-input commit-then-reveal joint coin-flip challenges (t, s) in (F_p^*)^2.
    let (t_chal, t_transcript) = distributed_joint_coin_flip(
        config,
        b"VRNM-DBEAVER-SAC-COIN-T-V1",
        t1.triple_id,
        &pair_root,
    )?;
    let (s_chal, s_transcript) = distributed_joint_coin_flip(
        config,
        b"VRNM-DBEAVER-SAC-COIN-S-V1",
        t2.triple_id,
        &t_transcript,
    )?;
    let ts_chal = mul_mod(t_chal, s_chal);

    // Compute shares of rho = t*a1 - a2 and sigma = s*b1 - b2 (values and MACs).
    let mut rho_shares = ZeroizeU128Vec::zeroed(n);
    let mut rho_macs = ZeroizeU128Vec::zeroed(n);
    let mut sigma_shares = ZeroizeU128Vec::zeroed(n);
    let mut sigma_macs = ZeroizeU128Vec::zeroed(n);

    for i in 0..n {
        rho_shares[i] = sub_mod(mul_mod(t_chal, t1.a_shares[i]), t2.a_shares[i]);
        rho_macs[i] = sub_mod(mul_mod(t_chal, t1.mac_a_shares[i]), t2.mac_a_shares[i]);
        sigma_shares[i] = sub_mod(mul_mod(s_chal, t1.b_shares[i]), t2.b_shares[i]);
        sigma_macs[i] = sub_mod(mul_mod(s_chal, t1.mac_b_shares[i]), t2.mac_b_shares[i]);
    }

    let rho = match open_and_verify_shamir_spdz(
        config,
        mac_key,
        lambdas,
        b"VRNM-DBEAVER-SAC-OPEN-RHO-V1",
        t1.triple_id.wrapping_mul(4).wrapping_add(1),
        rho_shares.as_slice(),
        rho_macs.as_slice(),
    ) {
        Ok(v) => v,
        Err(DistributedBeaverError::MacCheckFailed { .. }) => {
            if let Some((culprit, stage, detail)) = localize_aborted_pair_culprit(config, &t1, &t2)
            {
                return Err(DistributedBeaverError::ByzantineShareDetected {
                    culprit_party: culprit,
                    stage,
                    detail: detail.to_string(),
                });
            }
            return Err(DistributedBeaverError::MacCheckFailed {
                culprit_party: None,
                stage: PreprocessingStage::Step4SacrificeVerification,
                detail: "MAC check failed on rho".into(),
            });
        }
        Err(e) => return Err(e),
    };

    let sigma = match open_and_verify_shamir_spdz(
        config,
        mac_key,
        lambdas,
        b"VRNM-DBEAVER-SAC-OPEN-SIGMA-V1",
        t1.triple_id.wrapping_mul(4).wrapping_add(2),
        sigma_shares.as_slice(),
        sigma_macs.as_slice(),
    ) {
        Ok(v) => v,
        Err(DistributedBeaverError::MacCheckFailed { .. }) => {
            if let Some((culprit, stage, detail)) = localize_aborted_pair_culprit(config, &t1, &t2)
            {
                return Err(DistributedBeaverError::ByzantineShareDetected {
                    culprit_party: culprit,
                    stage,
                    detail: detail.to_string(),
                });
            }
            return Err(DistributedBeaverError::MacCheckFailed {
                culprit_party: None,
                stage: PreprocessingStage::Step4SacrificeVerification,
                detail: "MAC check failed on sigma".into(),
            });
        }
        Err(e) => return Err(e),
    };

    // Compute shares of z = (t*s)*c1 - c2 - sigma*a2 - rho*b2 - rho*sigma (values and MACs).
    let rho_sigma = mul_mod(rho, sigma);
    let mut z_shares = ZeroizeU128Vec::zeroed(n);
    let mut z_macs = ZeroizeU128Vec::zeroed(n);
    for i in 0..n {
        let term_c = sub_mod(mul_mod(ts_chal, t1.c_shares[i]), t2.c_shares[i]);
        let term_a2 = mul_mod(sigma, t2.a_shares[i]);
        let term_b2 = mul_mod(rho, t2.b_shares[i]);
        z_shares[i] = sub_mod(sub_mod(sub_mod(term_c, term_a2), term_b2), rho_sigma);

        let mac_c = sub_mod(mul_mod(ts_chal, t1.mac_c_shares[i]), t2.mac_c_shares[i]);
        let mac_a2 = mul_mod(sigma, t2.mac_a_shares[i]);
        let mac_b2 = mul_mod(rho, t2.mac_b_shares[i]);
        let mac_const = mul_mod(rho_sigma, mac_key.alpha_shamir_shares[i]);
        z_macs[i] = sub_mod(sub_mod(sub_mod(mac_c, mac_a2), mac_b2), mac_const);
    }

    let z_open = match open_and_verify_shamir_spdz(
        config,
        mac_key,
        lambdas,
        b"VRNM-DBEAVER-SAC-OPEN-Z-V1",
        t1.triple_id.wrapping_mul(4).wrapping_add(3),
        z_shares.as_slice(),
        z_macs.as_slice(),
    ) {
        Ok(v) => v,
        Err(DistributedBeaverError::MacCheckFailed { .. }) => {
            if let Some((culprit, stage, detail)) = localize_aborted_pair_culprit(config, &t1, &t2)
            {
                return Err(DistributedBeaverError::ByzantineShareDetected {
                    culprit_party: culprit,
                    stage,
                    detail: detail.to_string(),
                });
            }
            return Err(DistributedBeaverError::MacCheckFailed {
                culprit_party: None,
                stage: PreprocessingStage::Step4SacrificeVerification,
                detail: "MAC check failed on z".into(),
            });
        }
        Err(e) => return Err(e),
    };

    if !ct_eq_u128(z_open, 0) {
        if let Some((culprit, stage, detail)) = localize_aborted_pair_culprit(config, &t1, &t2) {
            return Err(DistributedBeaverError::ByzantineShareDetected {
                culprit_party: culprit,
                stage,
                detail: detail.to_string(),
            });
        }
        return Err(DistributedBeaverError::SacrificeFailed {
            culprit_party: None,
            stage: PreprocessingStage::Step4SacrificeVerification,
            detail: format!("sacrifice residual z != 0 (got {z_open})"),
        });
    }

    let mut transcript = Sha3_256::new();
    transcript.update(b"VRNM-DBEAVER-VERIFIED-TRIPLE-V1");
    transcript.update(&config.chain_id.to_le_bytes());
    transcript.update(&config.epoch_id.to_le_bytes());
    transcript.update(&t1.triple_id.to_le_bytes());
    transcript.update(&pair_root);
    transcript.update(&s_transcript);
    transcript.update(&rho.to_le_bytes());
    transcript.update(&sigma.to_le_bytes());

    let mut party_shares = Vec::with_capacity(n);
    for i in 0..n {
        party_shares.push(PartyBeaverShare {
            party_id: i as u16,
            eval_x: (i as u128) + 1,
            a: t1.a_shares[i],
            b: t1.b_shares[i],
            c: t1.c_shares[i],
            mac_a: t1.mac_a_shares[i],
            mac_b: t1.mac_b_shares[i],
            mac_c: t1.mac_c_shares[i],
        });
    }

    Ok(DistributedBeaverTriple {
        config: *config,
        triple_id: t1.triple_id,
        party_shares,
        sacrifice_verified: true,
        sacrifice_transcript_hash: transcript.finalize(),
    })
}

// ============================================================================
// Public Batch & Single-Triple Preprocessing Entrypoints
// ============================================================================

/// Generate a single trustless, 2-challenge sacrifice-verified `DistributedBeaverTriple`
/// with optional fault injection on the primary triple for adversarial auditing.
pub fn run_trustless_beaver_preprocessing_with_fault(
    config: DistributedBeaverConfig,
    mac_key: &DistributedMacKey,
    triple_id: u64,
    primary_fault: PreprocessingFault,
) -> Result<DistributedBeaverTriple, DistributedBeaverError> {
    config.validate()?;
    if mac_key.config != config {
        return Err(DistributedBeaverError::InvalidConfig(
            "mac_key config does not match preprocessing config",
        ));
    }
    let lambdas = recombination_coeffs(config.num_parties)?;
    let t1 = generate_raw_distributed_triple(
        &config,
        mac_key,
        triple_id.wrapping_mul(2),
        &lambdas,
        primary_fault,
    )?;
    let t2 = generate_raw_distributed_triple(
        &config,
        mac_key,
        triple_id.wrapping_mul(2).wrapping_add(1),
        &lambdas,
        PreprocessingFault::None,
    )?;
    sacrifice_verify_raw_pair(&config, mac_key, &lambdas, t1, t2)
}

/// Generate a batch of `count` trustless, 2-challenge sacrifice-verified Beaver triples
/// (consuming `2 * count` raw triples with ZERO trusted dealer).
pub fn run_trustless_beaver_preprocessing_batch(
    config: DistributedBeaverConfig,
    mac_key: &DistributedMacKey,
    count: usize,
) -> Result<DistributedBeaverBatch, DistributedBeaverError> {
    config.validate()?;
    if count == 0 {
        return Err(DistributedBeaverError::InvalidConfig(
            "batch count must be >= 1",
        ));
    }
    if mac_key.config != config {
        return Err(DistributedBeaverError::InvalidConfig(
            "mac_key config does not match preprocessing config",
        ));
    }

    let lambdas = recombination_coeffs(config.num_parties)?;
    let mut triples = Vec::with_capacity(count);
    let mut batch_hasher = Sha3_256::new();
    batch_hasher.update(b"VRNM-DBEAVER-BATCH-V1");
    batch_hasher.update(&config.chain_id.to_le_bytes());
    batch_hasher.update(&config.epoch_id.to_le_bytes());
    batch_hasher.update(&(count as u64).to_le_bytes());

    for idx in 0..count {
        let base_id = (idx as u64).wrapping_mul(2);
        let t1 = generate_raw_distributed_triple(
            &config,
            mac_key,
            base_id,
            &lambdas,
            PreprocessingFault::None,
        )?;
        let t2 = generate_raw_distributed_triple(
            &config,
            mac_key,
            base_id.wrapping_add(1),
            &lambdas,
            PreprocessingFault::None,
        )?;
        let verified = sacrifice_verify_raw_pair(&config, mac_key, &lambdas, t1, t2)?;
        batch_hasher.update(&verified.sacrifice_transcript_hash);
        triples.push(verified);
    }

    Ok(DistributedBeaverBatch {
        config,
        triples,
        sacrificed_count: count,
        batch_transcript_hash: batch_hasher.finalize(),
    })
}

// ============================================================================
// Unit & Security Regression Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spdz_mpc::{ItCwCommitmentScheme, SpdzCommitteeConfig};

    fn reconstruct_from_shamir(shares: &[u128], lambdas: &[u128]) -> u128 {
        let mut acc = 0u128;
        for (&s, &l) in shares.iter().zip(lambdas.iter()) {
            acc = add_mod(acc, mul_mod(s, l));
        }
        acc
    }

    #[test]
    fn test_config_validation_bounds() {
        assert!(DistributedBeaverConfig::new(4, 2, 1, 1).is_ok());
        assert!(DistributedBeaverConfig::new(7, 3, 1, 1).is_ok());
        assert!(DistributedBeaverConfig::new(10, 4, 1, 1).is_ok());

        // threshold_t < 2 rejected
        assert!(DistributedBeaverConfig::new(4, 1, 1, 1).is_err());
        assert!(DistributedBeaverConfig::new(4, 0, 1, 1).is_err());
        // num_parties < 3*(t - 1) + 1 rejected
        assert!(DistributedBeaverConfig::new(3, 2, 1, 1).is_err());
        assert!(DistributedBeaverConfig::new(6, 3, 1, 1).is_err());
        assert!(DistributedBeaverConfig::new(9, 4, 1, 1).is_err());
    }

    #[test]
    fn test_trustless_beaver_algebraic_and_mac_exactness_n4_t2_and_n7_t3() {
        for (n, t) in [(4usize, 2usize), (7usize, 3usize)] {
            let cfg = DistributedBeaverConfig::new(n, t, 42, 1).expect("valid config");
            let mac_key = DistributedMacKey::generate_trustless(cfg).expect("trustless mac key");
            let batch =
                run_trustless_beaver_preprocessing_batch(cfg, &mac_key, 6).expect("batch ok");
            assert_eq!(batch.triples.len(), 6);
            assert_eq!(batch.sacrificed_count, 6);

            let lambdas = recombination_coeffs(n).unwrap();
            let alpha_shares: Vec<u128> = (0..n).map(|i| mac_key.shamir_share(i).unwrap()).collect();
            let alpha = reconstruct_from_shamir(&alpha_shares, &lambdas);
            assert_ne!(alpha, 0);

            for tr in &batch.triples {
                assert!(tr.sacrifice_verified);
                let a_sh: Vec<u128> = tr.party_shares.iter().map(|p| p.a).collect();
                let b_sh: Vec<u128> = tr.party_shares.iter().map(|p| p.b).collect();
                let c_sh: Vec<u128> = tr.party_shares.iter().map(|p| p.c).collect();
                let ma_sh: Vec<u128> = tr.party_shares.iter().map(|p| p.mac_a).collect();
                let mb_sh: Vec<u128> = tr.party_shares.iter().map(|p| p.mac_b).collect();
                let mc_sh: Vec<u128> = tr.party_shares.iter().map(|p| p.mac_c).collect();

                let a = reconstruct_from_shamir(&a_sh, &lambdas);
                let b = reconstruct_from_shamir(&b_sh, &lambdas);
                let c = reconstruct_from_shamir(&c_sh, &lambdas);
                let mac_a = reconstruct_from_shamir(&ma_sh, &lambdas);
                let mac_b = reconstruct_from_shamir(&mb_sh, &lambdas);
                let mac_c = reconstruct_from_shamir(&mc_sh, &lambdas);

                // Exact multiplicative relation and SPDZ MAC authentication over F_(2^127 - 1).
                assert_eq!(mul_mod(a, b), c, "a * b != c for N={n}, t={t}");
                assert_eq!(mul_mod(alpha, a), mac_a, "mac_a != alpha * a");
                assert_eq!(mul_mod(alpha, b), mac_b, "mac_b != alpha * b");
                assert_eq!(mul_mod(alpha, c), mac_c, "mac_c != alpha * c");

                // Also verify any subset of size `t` reconstructs the exact same `(a, b, c)`
                // (proving degree <= t - 1 after BGW degree reduction!).
                let sub_a: Vec<(u128, u128)> = tr.party_shares[..t]
                    .iter()
                    .map(|p| (p.eval_x, p.a))
                    .collect();
                let sub_c: Vec<(u128, u128)> = tr.party_shares[n - t..]
                    .iter()
                    .map(|p| (p.eval_x, p.c))
                    .collect();
                assert_eq!(lagrange_interpolate_at_zero(&sub_a).unwrap(), a);
                assert_eq!(lagrange_interpolate_at_zero(&sub_c).unwrap(), c);
            }
        }
    }

    #[test]
    fn test_spdz_protocol_engine_end_to_end_multiplication_with_trustless_triples() {
        let cfg = DistributedBeaverConfig::new(4, 2, 7, 1).unwrap();
        let mac_key = DistributedMacKey::generate_trustless(cfg).unwrap();
        let batch = run_trustless_beaver_preprocessing_batch(cfg, &mac_key, 2).unwrap();

        let spdz_cfg = SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let spdz_keys = mac_key.to_spdz_party_keys().unwrap();
        let engine = SpdzProtocolEngine::from_party_keys(spdz_cfg, spdz_keys).unwrap();
        let commit = ItCwCommitmentScheme::new_random();

        let mut iter = batch.triples.into_iter();
        let primary = iter.next().unwrap();
        let sacrifice = iter.next().unwrap();
        let sealed = DistributedBeaverTriple::seal_pair_for_spdz_engine(
            primary, sacrifice, &engine, 9001, &commit,
        )
        .expect("trustless triple must pass SpdzProtocolEngine sacrifice seal");
        assert!(engine.verify_triple_sacrificed(&sealed));

        // Multiply two secret values `x = 123_456_789` and `y = 987_654_321` inside SpdzProtocolEngine!
        let x_val = 123_456_789u128;
        let y_val = 987_654_321u128;
        let x_auth = engine.deal_secret(x_val).unwrap();
        let y_auth = engine.deal_secret(y_val).unwrap();
        let prod_auth = engine
            .mul_auth(9002, &x_auth, &y_auth, sealed, &commit)
            .expect("mul_auth with trustless triple must succeed");
        let opened = engine
            .open_and_mac_check(9003, &prod_auth, &commit)
            .expect("SPDZ MAC check on product must pass");
        assert_eq!(opened, mul_mod(x_val, y_val));
    }

    #[test]
    fn test_information_theoretic_privacy_of_t_minus_1_coalition_view() {
        // Prove both constructively (exact bijection onto all candidate secrets) and
        // empirically that any `t - 1` parties' shares carry strictly 0 bits of mutual
        // information about `(a, b, c)` for both (N=4, t=2) and (N=7, t=3).
        for (n, t) in [(4usize, 2usize), (7usize, 3usize)] {
            let cfg = DistributedBeaverConfig::new(n, t, 99, 1).unwrap();
            let mac_key = DistributedMacKey::generate_trustless(cfg).unwrap();
            let batch = run_trustless_beaver_preprocessing_batch(cfg, &mac_key, 1).unwrap();
            let tr = &batch.triples[0];
            let coalition_size = t - 1;

            // Constructive simulator proof: for ANY arbitrary candidate `(a_star, b_star, c_star)`,
            // there exists a UNIQUE degree-(t - 1) polynomial matching the coalition's exact
            // shares `0..(t - 1)` AND evaluating to `(a_star, b_star, c_star)` at `X = 0`!
            for &(a_star, b_star) in &[
                (0u128, 0u128),
                (1u128, 1u128),
                (42u128, 1337u128),
                (PRIME_P - 1, PRIME_P - 2),
                (0x1234_5678_9ABC_DEF0u128, 0x0FED_CBA9_8765_4321u128),
            ] {
                let c_star = mul_mod(a_star, b_star);
                let mut pts_a = vec![(0u128, a_star)];
                let mut pts_b = vec![(0u128, b_star)];
                let mut pts_c = vec![(0u128, c_star)];
                for p in &tr.party_shares[..coalition_size] {
                    pts_a.push((p.eval_x, p.a));
                    pts_b.push((p.eval_x, p.b));
                    pts_c.push((p.eval_x, p.c));
                }
                let poly_a = interpolate_coeffs(&pts_a).expect("unique completion for a_star");
                let poly_b = interpolate_coeffs(&pts_b).expect("unique completion for b_star");
                let poly_c = interpolate_coeffs(&pts_c).expect("unique completion for c_star");

                assert_eq!(poly_a.len(), t);
                assert_eq!(eval_poly_horner(poly_a.as_slice(), 0), a_star);
                assert_eq!(eval_poly_horner(poly_b.as_slice(), 0), b_star);
                assert_eq!(eval_poly_horner(poly_c.as_slice(), 0), c_star);
                for p in &tr.party_shares[..coalition_size] {
                    assert_eq!(eval_poly_horner(poly_a.as_slice(), p.eval_x), p.a);
                    assert_eq!(eval_poly_horner(poly_b.as_slice(), p.eval_x), p.b);
                    assert_eq!(eval_poly_horner(poly_c.as_slice(), p.eval_x), p.c);
                }
            }
        }
    }

    #[test]
    fn test_100_percent_detection_and_cheater_localization_step1_step2_step3_step4() {
        for (n, t) in [(4usize, 2usize), (7usize, 3usize)] {
            let cfg = DistributedBeaverConfig::new(n, t, 500, 1).unwrap();
            let mac_key = DistributedMacKey::generate_trustless(cfg).unwrap();

            // Test every party as a 1-vern Byzantine tamperer across Step 1, Step 2, Step 3, Step 4!
            for culprit in 0..(n as u16) {
                let target_rx = (culprit + 1) % (n as u16);

                // Step 1a: 1-vern inconsistent dealt share (with recomputed commitment).
                let err_s1 = run_trustless_beaver_preprocessing_with_fault(
                    cfg,
                    &mac_key,
                    10 + culprit as u64,
                    PreprocessingFault::Step1CorruptDealtShare {
                        culprit_party: culprit,
                        target_receiver: target_rx,
                        wire_is_b: culprit % 2 == 1,
                        delta: 1,
                    },
                )
                .expect_err("Step 1 1-vern share tamper must be caught");
                assert_eq!(
                    err_s1.culprit_party(),
                    Some(culprit),
                    "Step 1 dealt tamper must localize party {culprit} (N={n}, t={t}): {err_s1}"
                );

                // Step 1b: 1-vern commitment mismatch.
                let err_s1c = run_trustless_beaver_preprocessing_with_fault(
                    cfg,
                    &mac_key,
                    20 + culprit as u64,
                    PreprocessingFault::Step1CommitmentMismatch {
                        culprit_party: culprit,
                        target_receiver: target_rx,
                        wire_is_b: false,
                        delta: 1,
                    },
                )
                .expect_err("Step 1 commitment mismatch must be caught");
                assert_eq!(err_s1c.culprit_party(), Some(culprit));

                // Step 2a: 1-vern tampering with local product `d_i = a_i * b_i + 1`.
                let err_s2p = run_trustless_beaver_preprocessing_with_fault(
                    cfg,
                    &mac_key,
                    30 + culprit as u64,
                    PreprocessingFault::Step2CorruptLocalProduct {
                        culprit_party: culprit,
                        delta: 1,
                    },
                )
                .expect_err("Step 2 1-vern product tamper must be caught");
                assert_eq!(
                    err_s2p.culprit_party(),
                    Some(culprit),
                    "Step 2 product tamper must localize party {culprit} (N={n}, t={t}): {err_s2p}"
                );

                // Step 2b: 1-vern tampering with Step 2 degree-reduction re-share.
                let err_s2r = run_trustless_beaver_preprocessing_with_fault(
                    cfg,
                    &mac_key,
                    40 + culprit as u64,
                    PreprocessingFault::Step2CorruptReshare {
                        culprit_party: culprit,
                        target_receiver: target_rx,
                        delta: 1,
                    },
                )
                .expect_err("Step 2 re-share tamper must be caught");
                assert_eq!(err_s2r.culprit_party(), Some(culprit));

                // Step 3a: 1-vern tampering with MAC product `alpha_i * x_i + 1` on wires a, b, c!
                for (w_idx, target) in [MacTarget::WireA, MacTarget::WireB, MacTarget::WireC]
                    .into_iter()
                    .enumerate()
                {
                    let err_s3p = run_trustless_beaver_preprocessing_with_fault(
                        cfg,
                        &mac_key,
                        100 + (culprit as u64) * 10 + (w_idx as u64),
                        PreprocessingFault::Step3CorruptMacProduct {
                            culprit_party: culprit,
                            target,
                            delta: 1,
                        },
                    )
                    .expect_err("Step 3 1-vern MAC product tamper must be caught");
                    assert_eq!(
                        err_s3p.culprit_party(),
                        Some(culprit),
                        "Step 3 {target:?} MAC tamper must localize party {culprit} (N={n}, t={t}): {err_s3p}"
                    );
                }

                // Step 3b: 1-vern tampering with Step 3 MAC re-share.
                let err_s3r = run_trustless_beaver_preprocessing_with_fault(
                    cfg,
                    &mac_key,
                    200 + culprit as u64,
                    PreprocessingFault::Step3CorruptMacReshare {
                        culprit_party: culprit,
                        target: MacTarget::WireC,
                        target_receiver: target_rx,
                        delta: 1,
                    },
                )
                .expect_err("Step 3 MAC re-share tamper must be caught");
                assert_eq!(err_s3r.culprit_party(), Some(culprit));

                // Step 4: 1-vern tampering with final value share or MAC share right before sacrifice.
                for corrupt_mac in [false, true] {
                    let err_s4 = run_trustless_beaver_preprocessing_with_fault(
                        cfg,
                        &mac_key,
                        300 + (culprit as u64) * 2 + u64::from(corrupt_mac),
                        PreprocessingFault::Step4CorruptShare {
                            culprit_party: culprit,
                            corrupt_mac,
                            delta: 1,
                        },
                    )
                    .expect_err("Step 4 share tamper must be caught");
                    assert_eq!(
                        err_s4.culprit_party(),
                        Some(culprit),
                        "Step 4 tamper (mac={corrupt_mac}) must localize party {culprit}: {err_s4}"
                    );
                }
            }
        }
    }

    #[test]
    fn test_berlekamp_welch_multi_error_localization_n7_t3() {
        // Degree 2 polynomial (k = 3) over 7 points tolerates up to e = 2 simultaneous errors!
        let coeffs = [12345u128, 67890u128, 54321u128];
        let mut pts: Vec<(u64, u128)> = (1..=7u64)
            .map(|x| (x, eval_poly_horner(&coeffs, x as u128)))
            .collect();

        // Inject 2 simultaneous Byzantine corruptions at party indices 1 and 5.
        pts[1].1 = add_mod(pts[1].1, 1);
        pts[5].1 = add_mod(pts[5].1, 999);

        let (decoded, outliers) =
            berlekamp_welch_decode_and_locate(&pts, 3, 2).expect("BW must decode 2 errors");
        assert_eq!(decoded.as_slice(), &coeffs);
        assert_eq!(outliers, vec![1u16, 5u16]);
    }
}
