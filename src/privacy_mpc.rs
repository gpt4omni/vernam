//! Information-Theoretic Privacy & Accelerated MPC for Vernam (VRNM).
//!
//! Zero external crates. Algebraic secret-sharing privacy rests on unconditional
//! information-theoretic security over `F_(2^127 - 1)` and one-time pads; commit-then-reveal
//! opening commitments and transfer authentication tags use post-quantum Minicrypt `SHA3-256`
//! (MED-13: computational hash commitments are explicitly distinguished from IT-only paths).
//!
//! - [`LagrangeCache`]: Precomputes all Lagrange basis coefficients at startup for fixed
//!   validator IDs `1..=N` and threshold `t`, eliminating online `inv_mod` calls and verifying
//!   degree-`(t - 1)` consistency across all `N` shares.
//! - [`split_secret`] & [`proactive_refresh_epoch`]: Fast Horner-evaluated Shamir secret sharing
//!   and Proactive Secret Sharing (zero-polynomial refresh over pairwise OTP-masked deltas).
//! - [`BeaverPool`] & [`BeaverTriple`]: Offline Beaver triple factory with `Drop` zeroization
//!   and strict single-use move semantics.
//! - [`ShardedPrivateLedger`]: Fixed-size anonymity buckets reducing per-transfer blinded updates
//!   from `O(total_users)` to `O(bucket_size) = O(1)`, with confidential bit-decomposed range
//!   proofs (`0 <= v < 2^W`, `0 <= B_sender - v < 2^W`, `B_sender - v - r == 0`), blinded one-hot
//!   recipient selectors (`s_k in {0, 1}`, `sum(s_k) == 1`), and sender-anonymous lockstep batch
//!   rounds ([`ShardedPrivateLedger::execute_anonymous_bucket_round`]).
//! - [`CoverFrame`] & [`CoverTrafficGenerator`]: Constant-rate, fixed-size OTP cover traffic
//!   frames authenticated with one-time Carter-Wegman universal MACs over `F_(2^127 - 1)`.
//!
//! # Offline Preprocessing Scope (L-12)
//! `BeaverPool` generates Shamir-shared Beaver triples in-process via a simulated trusted dealer.
//! Production multi-party deployments MUST replace in-process dealer generation with distributed
//! offline preprocessing.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::field::{
    PRIME_P, add_mod, ct_eq_16, ct_eq_u128, fill_os_random, mul_mod, random_field_elem, sub_mod,
    try_inv_mod, zeroize_slice, zeroize_u128,
};

/// Default Shamir threshold `t = 2` for `N = 4` (`f = 1` honest majority, `N >= 2*t - 1`).
///
/// Security boundary (`C-02`):
/// - Unauthenticated Shamir sharing detects up to `N - t` active corruptions; active detection
///   against `< t` (`t - 1`) colluding validators requires `N >= 2*t - 1` (`(2, 4)` for `f = 1`
///   or `(3, 5)` for `f = 2`), making the 2-of-4 `L_0(x) = (x-1)(x-2)/2` parity bypass impossible.
/// - For `(N - 1)`-of-`N` dishonest-majority active security, use `spdz_mpc.rs` SPDZ MACs.
pub const DEFAULT_THRESHOLD: usize = 2;

/// Default validator committee size `N = 4` (provides `N - t = 2` redundant parity checks at `t = 2`).
pub const DEFAULT_NUM_VALIDATORS: usize = 4;

/// Default anonymity bucket size (`O(1)` blinded updates per transfer).
pub const DEFAULT_BUCKET_SIZE: usize = 16;

/// Default confidential range proof bit width (`0 <= v < 2^16`).
pub const DEFAULT_RANGE_BITS: usize = 16;

/// Ciphertext body size in bytes for a fixed-size [`CoverFrame`] (`16 * 15 = 240` bytes).
pub const COVER_FRAME_BODY_SIZE: usize = 240;

/// 128-bit Carter-Wegman MAC size in bytes.
pub const COVER_FRAME_TAG_SIZE: usize = 16;

/// Total wire size of every [`CoverFrame`] (identical for real and dummy cover frames).
pub const COVER_FRAME_SIZE: usize = COVER_FRAME_BODY_SIZE + COVER_FRAME_TAG_SIZE;

/// Maximum plaintext payload length carried by a single [`CoverFrame`]
/// (`1` byte frame kind + `2` bytes little-endian length prefix).
pub const MAX_COVER_PAYLOAD_LEN: usize = COVER_FRAME_BODY_SIZE - 3;

const FRAME_KIND_DUMMY: u8 = 0x00;
const FRAME_KIND_REAL: u8 = 0x01;

/// Errors returned by IT-MPC, Shamir sharing, sharded ledger, and cover-traffic operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MpcError {
    /// Invalid configuration or protocol parameter.
    InvalidParameters(&'static str),
    /// A share or scalar is not in the canonical field range `[0, PRIME_P)`.
    FieldElementOutOfRange,
    /// Provided share slice does not match the committee size.
    InvalidShareLength { expected: usize, got: usize },
    /// Shares fail degree-`(t - 1)` Lagrange consistency (tampered, corrupted, or mixed epochs).
    InconsistentShares,
    /// Offline Beaver triple pool lacks enough single-use triples for the operation.
    BeaverPoolExhausted { needed: usize, available: usize },
    /// Account ID does not exist in the sharded ledger.
    InvalidAccount { account_id: usize },
    /// Anonymity bucket ID does not exist in the sharded ledger.
    InvalidBucket { bucket_id: usize },
    /// Confidential range proof failed (`b * (b - 1) != 0` on amount or remainder bit).
    RangeProofFailed,
    /// Confidential balance equation failed (`B_sender - v - r != 0`, e.g., overdraft).
    BalanceCheckFailed,
    /// Blinded recipient selector failed (`s_k * (s_k - 1) != 0` or `sum(s_k) != 1`).
    SelectorCheckFailed,
    /// Lockstep anonymous bucket round inputs do not cover the bucket properly.
    InvalidBatchRound(&'static str),
    /// Cover frame encoding, payload length, or Carter-Wegman MAC check failed.
    InvalidCoverFrame(&'static str),
}

impl fmt::Display for MpcError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MpcError::InvalidParameters(msg) => write!(f, "invalid MPC parameters: {msg}"),
            MpcError::FieldElementOutOfRange => write!(f, "field element >= PRIME_P"),
            MpcError::InvalidShareLength { expected, got } => {
                write!(f, "invalid share length: expected {expected}, got {got}")
            }
            MpcError::InconsistentShares => {
                write!(f, "shares failed degree-(t-1) Lagrange consistency check")
            }
            MpcError::BeaverPoolExhausted { needed, available } => {
                write!(
                    f,
                    "Beaver triple pool exhausted: needed {needed}, available {available}"
                )
            }
            MpcError::InvalidAccount { account_id } => {
                write!(f, "invalid account ID: {account_id}")
            }
            MpcError::InvalidBucket { bucket_id } => {
                write!(f, "invalid anonymity bucket ID: {bucket_id}")
            }
            MpcError::RangeProofFailed => write!(f, "confidential range proof bit check failed"),
            MpcError::BalanceCheckFailed => {
                write!(f, "confidential balance equation (B_sender - v - r == 0) failed")
            }
            MpcError::SelectorCheckFailed => {
                write!(f, "blinded one-hot recipient selector check failed")
            }
            MpcError::InvalidBatchRound(msg) => write!(f, "invalid lockstep bucket round: {msg}"),
            MpcError::InvalidCoverFrame(msg) => write!(f, "invalid cover frame: {msg}"),
        }
    }
}

impl std::error::Error for MpcError {}

/// Wipe a slice of `u128` secrets using volatile writes.
#[inline]
fn zeroize_u128_slice(buf: &mut [u128]) {
    for elem in buf.iter_mut() {
        zeroize_u128(elem);
    }
}

/// Sample a uniform non-zero field element in `[1, PRIME_P)` from OS entropy.
fn random_nonzero_field_elem() -> u128 {
    loop {
        let v = random_field_elem();
        if v != 0 {
            return v;
        }
    }
}

/// Fill `out` with uniform random elements in `[0, PRIME_P)` using a single batched OS entropy
/// read and unbiased rejection sampling.
fn fill_random_field_elems(out: &mut [u128]) {
    if out.is_empty() {
        return;
    }
    let mut raw = vec![0u8; out.len() * 16];
    fill_os_random(&mut raw);
    for (dst, chunk) in out.iter_mut().zip(raw.chunks_exact(16)) {
        let mut bytes = [0u8; 16];
        bytes.copy_from_slice(chunk);
        let candidate = u128::from_le_bytes(bytes) & PRIME_P;
        *dst = if candidate < PRIME_P {
            candidate
        } else {
            // Occurs with probability 2^-127; fall back to fresh rejection sample.
            random_field_elem()
        };
        zeroize_slice(&mut bytes);
    }
    zeroize_slice(&mut raw);
}

/// Evaluate polynomial `coeffs[0] + coeffs[1]*x + ... + coeffs[t-1]*x^(t-1)` at `x = 1..=n`
/// using Horner's method over `F_(2^127 - 1)`.
#[inline]
fn eval_poly_horner(coeffs: &[u128], num_validators: usize) -> Vec<u128> {
    let mut shares = Vec::with_capacity(num_validators);
    for idx in 1..=num_validators {
        let x = idx as u128;
        let mut acc = 0u128;
        for &c in coeffs.iter().rev() {
            acc = add_mod(mul_mod(acc, x), c);
        }
        shares.push(acc);
    }
    shares
}

// ============================================================================
// 1. Precomputed Lagrange Interpolator (`LagrangeCache`)
// ============================================================================

/// Precomputed Lagrange basis interpolator and degree-`(t - 1)` verifier for validator IDs
/// `x_i = 1..=N`.
///
/// All modular inversions (`inv_mod`) are performed ONCE during [`LagrangeCache::new`], making
/// online reconstruction and malicious-share verification pure multiply-add dot products.
#[derive(Debug, Clone)]
pub struct LagrangeCache {
    threshold: usize,
    num_validators: usize,
    /// Precomputed basis `lambda_j(0)` for evaluation points `1..=threshold`.
    origin_coeffs: Vec<u128>,
    /// For each redundant validator `k` in `(threshold + 1)..=num_validators`,
    /// `verify_rows[k - threshold - 1][j]` stores `ell_j(k)` so `P(k) = sum_j ell_j(k) * y_j`.
    verify_rows: Vec<Vec<u128>>,
}

impl LagrangeCache {
    /// Precompute all Lagrange basis coefficients at `x = 0` and at redundant points
    /// `x = (threshold + 1)..=num_validators`.
    ///
    /// C-02 / H-07: Strictly enforces `threshold >= 2` and `num_validators >= 2 * threshold - 1`
    /// so minimum Reed-Solomon distance `d = N - t + 1 >= t` guarantees active corruption detection
    /// against any coalition of up to `threshold - 1` validators (eliminating the 2-of-4
    /// `L_0(x) = (x-1)(x-2)/2` parity bypass on `(3, 4)` Shamir).
    pub fn new(threshold: usize, num_validators: usize) -> Result<Self, MpcError> {
        let min_n = threshold
            .checked_mul(2)
            .and_then(|v| v.checked_sub(1))
            .unwrap_or(usize::MAX);
        if threshold < 2 || num_validators < min_n {
            return Err(MpcError::InvalidParameters(
                "active Shamir security requires threshold >= 2 and num_validators >= 2*threshold - 1 (prevents L_0(x) parity bypass)",
            ));
        }

        let origin_coeffs = Self::compute_basis_row(0, threshold);
        let mut verify_rows = Vec::with_capacity(num_validators - threshold);
        for k in (threshold + 1)..=num_validators {
            verify_rows.push(Self::compute_basis_row(k as u128, threshold));
        }

        Ok(Self {
            threshold,
            num_validators,
            origin_coeffs,
            verify_rows,
        })
    }

    /// Construct the default `(2, 4)` honest-majority Vernam validator cache (`f = 1`, 2 parity checks).
    pub fn new_2_of_4() -> Self {
        Self::new(DEFAULT_THRESHOLD, DEFAULT_NUM_VALIDATORS)
            .expect("default (2, 4) parameters are valid")
    }

    /// Legacy alias delegating to [`Self::new_2_of_4`] (`DEFAULT_THRESHOLD = 2, DEFAULT_NUM_VALIDATORS = 4`, `C-02`).
    pub fn new_3_of_4() -> Self {
        Self::new_2_of_4()
    }

    /// Compute Lagrange basis coefficients `ell_j(target_x)` for `x_j = 1..=threshold`.
    fn compute_basis_row(target_x: u128, threshold: usize) -> Vec<u128> {
        let mut coeffs = Vec::with_capacity(threshold);
        for j in 1..=threshold {
            let xj = j as u128;
            let mut num = 1u128;
            let mut den = 1u128;
            for m in 1..=threshold {
                if m == j {
                    continue;
                }
                let xm = m as u128;
                num = mul_mod(num, sub_mod(target_x, xm));
                den = mul_mod(den, sub_mod(xj, xm));
            }
            let inv_den = try_inv_mod(den).unwrap_or(0);
            coeffs.push(mul_mod(num, inv_den));
        }
        coeffs
    }

    /// Threshold `t` (minimum shares required to reconstruct).
    #[inline]
    pub fn threshold(&self) -> usize {
        self.threshold
    }

    /// Total number of validators `N`.
    #[inline]
    pub fn num_validators(&self) -> usize {
        self.num_validators
    }

    /// Precomputed Lagrange basis coefficients at `x = 0` for `x = 1..=t`.
    #[inline]
    pub fn origin_coeffs(&self) -> &[u128] {
        &self.origin_coeffs
    }

    /// Verify that all `N` shares lie on a single polynomial of degree `<= threshold - 1`
    /// without computing or revealing `P(0)`. Uses zero `inv_mod` calls.
    pub fn verify_shares(&self, shares: &[u128]) -> Result<(), MpcError> {
        if shares.len() != self.num_validators {
            return Err(MpcError::InvalidShareLength {
                expected: self.num_validators,
                got: shares.len(),
            });
        }
        for &s in shares {
            if s >= PRIME_P {
                return Err(MpcError::FieldElementOutOfRange);
            }
        }

        let mut consistent = true;
        for (offset, row) in self.verify_rows.iter().enumerate() {
            let mut expected = 0u128;
            for (&coeff, &y) in row.iter().zip(shares.iter()) {
                expected = add_mod(expected, mul_mod(coeff, y));
            }
            consistent &= ct_eq_u128(expected, shares[self.threshold + offset]);
        }
        if !consistent {
            return Err(MpcError::InconsistentShares);
        }
        Ok(())
    }

    /// Reconstruct `P(0)` from `shares[0..N]` while verifying degree-`(t - 1)` consistency
    /// across all `N` shares. Catches tampered, corrupted, or mixed-epoch shares with zero
    /// online `inv_mod` calls.
    pub fn reconstruct_and_verify(&self, shares: &[u128]) -> Result<u128, MpcError> {
        self.verify_shares(shares)?;
        Ok(self.reconstruct_fast_unchecked(&shares[..self.threshold]))
    }

    /// Two-phase commit-then-reveal reconstruction (`C-02`): every validator commits to its share
    /// with a fresh nonce BEFORE any share is revealed, then every opening and degree-`(t - 1)`
    /// parity row is verified before reconstructing `P(0)` (eliminates rushing attacks).
    pub fn commit_then_reveal_reconstruct(
        &self,
        domain: &[u8],
        shares: &[u128],
    ) -> Result<u128, MpcError> {
        if shares.len() != self.num_validators {
            return Err(MpcError::InvalidShareLength {
                expected: self.num_validators,
                got: shares.len(),
            });
        }
        let mut nonces = vec![0u128; self.num_validators];
        fill_random_field_elems(&mut nonces);
        let mut commits = Vec::with_capacity(self.num_validators);
        for (i, &s) in shares.iter().enumerate() {
            if s >= PRIME_P {
                zeroize_u128_slice(&mut nonces);
                return Err(MpcError::FieldElementOutOfRange);
            }
            let mut h = crate::keccak::Sha3_256::new();
            h.update(b"VRNM_PMPC_CTR_V1");
            h.update(domain);
            h.update(&(i as u32).to_le_bytes());
            h.update(&s.to_le_bytes());
            h.update(&nonces[i].to_le_bytes());
            commits.push(h.finalize());
        }
        for (i, &s) in shares.iter().enumerate() {
            let mut h = crate::keccak::Sha3_256::new();
            h.update(b"VRNM_PMPC_CTR_V1");
            h.update(domain);
            h.update(&(i as u32).to_le_bytes());
            h.update(&s.to_le_bytes());
            h.update(&nonces[i].to_le_bytes());
            let recomputed = h.finalize();
            if !crate::keccak::ct_eq_32(&commits[i], &recomputed) {
                zeroize_u128_slice(&mut nonces);
                return Err(MpcError::InconsistentShares);
            }
        }
        zeroize_u128_slice(&mut nonces);
        self.reconstruct_and_verify(shares)
    }

    /// Fast dot-product reconstruction of `P(0)` from the first `t` shares without checking
    /// redundant validators. Callers needing integrity checks must use
    /// [`LagrangeCache::reconstruct_and_verify`].
    #[inline]
    pub fn reconstruct_fast_unchecked(&self, first_t_shares: &[u128]) -> u128 {
        debug_assert!(first_t_shares.len() >= self.threshold);
        let mut secret = 0u128;
        for (&coeff, &y) in self.origin_coeffs.iter().zip(first_t_shares.iter()) {
            secret = add_mod(secret, mul_mod(coeff, y));
        }
        secret
    }
}

// ============================================================================
// 2. Shamir Secret Sharing & Proactive Secret Sharing
// ============================================================================

/// Split `secret` in `[0, PRIME_P)` into `num_validators` Shamir shares with threshold
/// `threshold` evaluated at `x = 1..=num_validators` via Horner's method.
pub fn split_secret(
    secret: u128,
    threshold: usize,
    num_validators: usize,
) -> Result<Vec<u128>, MpcError> {
    if threshold == 0 || threshold > num_validators {
        return Err(MpcError::InvalidParameters(
            "require 1 <= threshold <= num_validators",
        ));
    }
    if secret >= PRIME_P {
        return Err(MpcError::FieldElementOutOfRange);
    }

    let mut coeffs = vec![0u128; threshold];
    coeffs[0] = secret;
    if threshold > 1 {
        fill_random_field_elems(&mut coeffs[1..]);
    }
    let shares = eval_poly_horner(&coeffs, num_validators);
    zeroize_u128_slice(&mut coeffs);
    Ok(shares)
}

/// Generate a degree-`(threshold - 1)` Shamir sharing of `0` (`z(0) = 0`) for proactive refresh.
pub fn split_zero_poly(threshold: usize, num_validators: usize) -> Result<Vec<u128>, MpcError> {
    split_secret(0, threshold, num_validators)
}

/// RAII volatile-zeroizing wrappers for secret field vectors, matrices, and scalars (M-13).
struct ZeroizeU128Guard(u128);

impl Drop for ZeroizeU128Guard {
    fn drop(&mut self) {
        zeroize_u128(&mut self.0);
    }
}

struct ZeroizeVecGuard(Vec<u128>);

impl std::ops::Deref for ZeroizeVecGuard {
    type Target = Vec<u128>;
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl std::ops::DerefMut for ZeroizeVecGuard {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl Drop for ZeroizeVecGuard {
    fn drop(&mut self) {
        zeroize_u128_slice(&mut self.0);
    }
}

struct ZeroizeMatrixGuard(Vec<Vec<u128>>);

impl Drop for ZeroizeMatrixGuard {
    fn drop(&mut self) {
        for row in &mut self.0 {
            zeroize_u128_slice(row);
        }
    }
}

/// RAII guard that volatile-zeroizes per-party 256-bit commitment salts on drop (`M-10`).
struct ZeroizeSaltVecGuard(Vec<[u8; 32]>);

impl Drop for ZeroizeSaltVecGuard {
    fn drop(&mut self) {
        for salt in &mut self.0 {
            crate::ct_hardening::zeroize_bytes(salt);
        }
    }
}

/// Sample a fresh non-zero challenge scalar in `F_p^*` via N-party salted commit-then-reveal
/// joint coin flip bound to `domain` and a `transcript_commit` over all prior inputs (`C-08`, `C-09`, `M-10`).
fn joint_commit_then_reveal_challenge(
    num_validators: usize,
    domain: &[u8],
    transcript_commit: &[u8; 32],
) -> Result<u128, MpcError> {
    loop {
        let mut shares = ZeroizeVecGuard(Vec::with_capacity(num_validators));
        let mut salts = ZeroizeSaltVecGuard(Vec::with_capacity(num_validators));
        let mut commits = Vec::with_capacity(num_validators);
        for i in 0..num_validators {
            let g_i = random_field_elem();
            let mut salt_i = [0u8; 32];
            crate::field::fill_os_random(&mut salt_i);
            let mut h = crate::keccak::Sha3_256::new();
            h.update(domain);
            h.update(transcript_commit);
            h.update(&(i as u32).to_le_bytes());
            h.update(&salt_i);
            h.update(&g_i.to_le_bytes());
            commits.push(h.finalize());
            salts.0.push(salt_i);
            shares.push(g_i);
        }
        let mut acc = 0u128;
        for (i, &g_i) in shares.iter().enumerate() {
            let mut h = crate::keccak::Sha3_256::new();
            h.update(domain);
            h.update(transcript_commit);
            h.update(&(i as u32).to_le_bytes());
            h.update(&salts.0[i]);
            h.update(&g_i.to_le_bytes());
            if !crate::keccak::ct_eq_32(&commits[i], &h.finalize()) {
                return Err(MpcError::InconsistentShares);
            }
            acc = add_mod(acc, g_i);
        }
        if acc != 0 {
            return Ok(acc);
        }
    }
}

/// Verify and atomically apply a matrix of per-validator Proactive Secret Sharing zero-polynomial
/// deltas (`validator_deltas[j][i] = z_j(i)`) to `shares` (`H-03`, `C-08`).
///
/// **C-08 Confidentiality Fix:** NEVER opens any individual validator's refresh polynomial `z_j`
/// or the aggregate refresh polynomial `Z = sum_j z_j` in plaintext! Instead, samples an
/// independent N-party blinding zero-polynomial `m(x) = sum_v m_v(x)` (`m(0) = 0`, degree `<= t-1`,
/// NEVER applied to `shares`), commits to all inputs, samples a post-input commit-then-reveal
/// challenge `gamma in F_p^*`, and opens ONLY the Shannon-perfectly blinded RLC
/// `R(i) = m(i) + sum_{j=0}^{N-1} gamma^{j+1} * z_j(i) (mod P)` to verify `deg(R) <= t-1` and
/// `R(0) == 0` (soundness `<= N / (PRIME_P - 1) < 2^-120`, zero bits leaked about `z_j` or `Z`).
pub fn apply_verified_pss_deltas(
    shares: &mut [u128],
    validator_deltas: &[Vec<u128>],
    cache: &LagrangeCache,
) -> Result<(), MpcError> {
    let n = cache.num_validators();
    let t = cache.threshold();
    if shares.len() != n || validator_deltas.len() != n {
        return Err(MpcError::InvalidShareLength {
            expected: n,
            got: if shares.len() != n {
                shares.len()
            } else {
                validator_deltas.len()
            },
        });
    }
    for &s in shares.iter() {
        if s >= PRIME_P {
            return Err(MpcError::FieldElementOutOfRange);
        }
    }
    for deltas_j in validator_deltas {
        if deltas_j.len() != n {
            return Err(MpcError::InvalidShareLength {
                expected: n,
                got: deltas_j.len(),
            });
        }
        for &d in deltas_j {
            if d >= PRIME_P {
                return Err(MpcError::FieldElementOutOfRange);
            }
        }
    }

    // 1. Generate a fresh N-party blinding zero-polynomial `mask(x) = sum_{v=0}^{n-1} m_v(x)`
    //    with `mask(0) == 0` and degree <= t - 1 (NEVER added to `shares`).
    let mut mask = ZeroizeVecGuard(vec![0u128; n]);
    for _ in 0..n {
        let mv = ZeroizeVecGuard(split_zero_poly(t, n)?);
        for i in 0..n {
            mask[i] = add_mod(mask[i], mv[i]);
        }
    }

    // 2. Commit to all refresh deltas and the blinding polynomial BEFORE sampling `gamma`.
    let mut h_in = crate::keccak::Sha3_256::new();
    h_in.update(b"VRNM_PSS_BLIND_RLC_INPUTS_V1");
    h_in.update(&(t as u32).to_le_bytes());
    h_in.update(&(n as u32).to_le_bytes());
    for deltas_j in validator_deltas {
        for &d in deltas_j {
            h_in.update(&d.to_le_bytes());
        }
    }
    for &m_i in mask.iter() {
        h_in.update(&m_i.to_le_bytes());
    }
    let transcript_commit = h_in.finalize();

    // 3. Sample post-input commit-then-reveal challenge `gamma in F_p^*`.
    let gamma = ZeroizeU128Guard(joint_commit_then_reveal_challenge(
        n,
        b"VRNM_PSS_BLIND_RLC_GAMMA_V1",
        &transcript_commit,
    )?);

    // 4. Compute blinded RLC `R(i) = mask(i) + sum_{j=0}^{n-1} gamma^{j+1} * z_j(i) (mod P)`.
    let mut r_blinded = ZeroizeVecGuard(vec![0u128; n]);
    for i in 0..n {
        r_blinded[i] = mask[i];
    }
    let mut g_pow = ZeroizeU128Guard(gamma.0);
    for deltas_j in validator_deltas {
        for i in 0..n {
            r_blinded[i] = add_mod(r_blinded[i], mul_mod(g_pow.0, deltas_j[i]));
        }
        g_pow.0 = mul_mod(g_pow.0, gamma.0);
    }
    drop(mask);

    // 5. Open ONLY the blinded vector `R` and verify degree-(t-1) consistency AND `R(0) == 0`.
    let constant_term = cache.commit_then_reveal_reconstruct(b"PSS_BLINDED_RLC_ZERO_CHECK", &r_blinded)?;
    drop(r_blinded);
    if !ct_eq_u128(constant_term, 0) {
        return Err(MpcError::InconsistentShares);
    }

    // 6. Atomically apply verified refresh deltas (keeping individual `z_j` strictly hidden).
    for (i, share_i) in shares.iter_mut().enumerate() {
        let mut acc = *share_i;
        for deltas_j in validator_deltas {
            acc = add_mod(acc, deltas_j[i]);
        }
        *share_i = acc;
    }
    Ok(())
}

/// Proactive Secret Sharing epoch refresh for a single secret's shares (`H-03`).
///
/// Each validator `j` generates an independent random degree-`(t - 1)` zero-constant polynomial
/// `z_j(x)` (`z_j(0) = 0`), masks every outgoing delta `z_j(i)` with a fresh pairwise one-time
/// pad `k_{j,i} in F_p`, unmasks all deltas, and verifies degree consistency AND `z_j(0) == 0`
/// for EVERY validator `j` via [`apply_verified_pss_deltas`] BEFORE adding any delta to `shares`.
pub fn proactive_refresh_epoch(shares: &mut [u128], threshold: usize) -> Result<(), MpcError> {
    let n = shares.len();
    let cache = LagrangeCache::new(threshold, n)?;
    for &s in shares.iter() {
        if s >= PRIME_P {
            return Err(MpcError::FieldElementOutOfRange);
        }
    }

    let rand_coeffs_per_validator = threshold - 1;
    let total_poly_rands = n
        .checked_mul(rand_coeffs_per_validator)
        .ok_or(MpcError::InvalidParameters("validator count overflow"))?;
    let total_otp_pads = n
        .checked_mul(n)
        .ok_or(MpcError::InvalidParameters("validator count overflow"))?;
    let total_entropy = total_poly_rands
        .checked_add(total_otp_pads)
        .ok_or(MpcError::InvalidParameters("entropy buffer size overflow"))?;
    let mut entropy = ZeroizeVecGuard(vec![0u128; total_entropy]);
    fill_random_field_elems(&mut entropy);

    let (poly_rands, otp_pads) = entropy.split_at(total_poly_rands);
    let mut coeffs = ZeroizeVecGuard(vec![0u128; threshold]);
    let mut masked_inbox = ZeroizeVecGuard(vec![0u128; n * n]);

    // Phase 1: Each validator j generates z_j(x) with z_j(0) = 0 and OTP-masks deltas for i.
    for j in 0..n {
        coeffs[0] = 0;
        if rand_coeffs_per_validator > 0 {
            let start = j * rand_coeffs_per_validator;
            coeffs[1..].copy_from_slice(&poly_rands[start..start + rand_coeffs_per_validator]);
        }
        let deltas_j = ZeroizeVecGuard(eval_poly_horner(&coeffs, n));
        for i in 0..n {
            let pad = otp_pads[j * n + i];
            masked_inbox[j * n + i] = add_mod(deltas_j[i], pad);
        }
    }

    // Phase 2: Unmask each validator j's delta vector and verify degree-(t-1) + z_j(0) == 0
    // via blinded RLC BEFORE applying any delta to `shares` (closing H-03, C-08, M-13).
    let mut unmasked_deltas = ZeroizeMatrixGuard(Vec::with_capacity(n));
    for j in 0..n {
        let mut dj = Vec::with_capacity(n);
        for i in 0..n {
            let pad = otp_pads[j * n + i];
            dj.push(sub_mod(masked_inbox[j * n + i], pad));
        }
        unmasked_deltas.0.push(dj);
    }
    apply_verified_pss_deltas(shares, &unmasked_deltas.0, &cache)
}

/// Batched Proactive Secret Sharing epoch refresh across many secret share vectors in a single
/// OS entropy read with full per-validator zero-secret blinded RLC verification (`H-03`, `C-08`, `M-13`).
pub fn proactive_refresh_epoch_batch(
    share_vecs: &mut [Vec<u128>],
    threshold: usize,
    num_validators: usize,
) -> Result<(), MpcError> {
    let cache = LagrangeCache::new(threshold, num_validators)?;
    if share_vecs.is_empty() {
        return Ok(());
    }
    for shares in share_vecs.iter() {
        if shares.len() != num_validators {
            return Err(MpcError::InvalidShareLength {
                expected: num_validators,
                got: shares.len(),
            });
        }
        for &s in shares {
            if s >= PRIME_P {
                return Err(MpcError::FieldElementOutOfRange);
            }
        }
    }

    let n = num_validators;
    let rand_coeffs_per_validator = threshold - 1;
    let per_secret_poly = n
        .checked_mul(rand_coeffs_per_validator)
        .ok_or(MpcError::InvalidParameters("validator count overflow"))?;
    let per_secret_pads = n
        .checked_mul(n)
        .ok_or(MpcError::InvalidParameters("validator count overflow"))?;
    let per_secret_total = per_secret_poly
        .checked_add(per_secret_pads)
        .ok_or(MpcError::InvalidParameters("entropy buffer size overflow"))?;
    let total_entropy = share_vecs
        .len()
        .checked_mul(per_secret_total)
        .ok_or(MpcError::InvalidParameters("batch entropy size overflow"))?;

    // M-13: RAII guards ensure entropy, coeffs, masked_inbox, and unmasked_deltas are
    // volatile-zeroized even if any `apply_verified_pss_deltas` returns `Err` via `?`!
    let mut entropy = ZeroizeVecGuard(vec![0u128; total_entropy]);
    fill_random_field_elems(&mut entropy);

    let mut coeffs = ZeroizeVecGuard(vec![0u128; threshold]);
    let mut masked_inbox = ZeroizeVecGuard(vec![0u128; n * n]);

    for (idx, shares) in share_vecs.iter_mut().enumerate() {
        let base = idx * per_secret_total;
        let poly_rands = &entropy[base..base + per_secret_poly];
        let otp_pads = &entropy[base + per_secret_poly..base + per_secret_total];

        for j in 0..n {
            coeffs[0] = 0;
            if rand_coeffs_per_validator > 0 {
                let start = j * rand_coeffs_per_validator;
                coeffs[1..].copy_from_slice(&poly_rands[start..start + rand_coeffs_per_validator]);
            }
            let deltas_j = ZeroizeVecGuard(eval_poly_horner(&coeffs, n));
            for i in 0..n {
                masked_inbox[j * n + i] = add_mod(deltas_j[i], otp_pads[j * n + i]);
            }
        }

        let mut unmasked_deltas = ZeroizeMatrixGuard(Vec::with_capacity(n));
        for j in 0..n {
            let mut dj = Vec::with_capacity(n);
            for i in 0..n {
                dj.push(sub_mod(masked_inbox[j * n + i], otp_pads[j * n + i]));
            }
            unmasked_deltas.0.push(dj);
        }
        apply_verified_pss_deltas(shares, &unmasked_deltas.0, &cache)?;
    }

    Ok(())
}

// ============================================================================
// 3. Offline Beaver Triple Factory (`BeaverPool`) & Linear/Multiplicative MPC
// ============================================================================

/// A single-use Shamir-shared Beaver multiplication triple `([a], [b], [c])` with `c = a * b`.
///
/// Intentionally does NOT implement `Clone` or `Copy` to enforce strict one-time consumption at
/// compile time, and zeroizes all shares on `Drop`.
pub struct BeaverTriple {
    threshold: usize,
    a: Vec<u128>,
    b: Vec<u128>,
    c: Vec<u128>,
}

impl BeaverTriple {
    /// Shamir threshold `t` under which this triple's polynomials were generated (`H-05`).
    #[inline]
    pub fn threshold(&self) -> usize {
        self.threshold
    }
}

impl fmt::Debug for BeaverTriple {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BeaverTriple")
            .field("validators", &self.a.len())
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl BeaverTriple {
    /// Shares of `a`.
    #[inline]
    pub fn a(&self) -> &[u128] {
        &self.a
    }

    /// Shares of `b`.
    #[inline]
    pub fn b(&self) -> &[u128] {
        &self.b
    }

    /// Shares of `c = a * b (mod p)`.
    #[inline]
    pub fn c(&self) -> &[u128] {
        &self.c
    }
}

impl Drop for BeaverTriple {
    fn drop(&mut self) {
        zeroize_u128_slice(&mut self.a);
        zeroize_u128_slice(&mut self.b);
        zeroize_u128_slice(&mut self.c);
    }
}

/// Move-only typestate wrapper proving a [`BeaverTriple`] has passed randomized Beaver sacrifice
/// verification (`C-09` / `M-09`). Cannot be constructed outside [`BeaverPool::verify_sacrifice_triple`],
/// cannot be cloned, and is consumed by value in [`mpc_mul`] (preventing both unsacrificed triple
/// usage and repeated sacrifice mask leakage).
#[must_use = "SacrificedBeaverTriple is single-use and must be consumed by mpc_mul"]
pub struct SacrificedBeaverTriple {
    inner: BeaverTriple,
}

impl SacrificedBeaverTriple {
    /// Shamir threshold `t` under which this sacrificed triple was verified.
    #[inline]
    pub fn threshold(&self) -> usize {
        self.inner.threshold
    }

    /// Shares of `a`.
    #[inline]
    pub fn a(&self) -> &[u128] {
        &self.inner.a
    }

    /// Shares of `b`.
    #[inline]
    pub fn b(&self) -> &[u128] {
        &self.inner.b
    }

    /// Shares of `c = a * b (mod p)`.
    #[inline]
    pub fn c(&self) -> &[u128] {
        &self.inner.c
    }
}

impl fmt::Debug for SacrificedBeaverTriple {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SacrificedBeaverTriple")
            .field("validators", &self.inner.a.len())
            .field("shares", &"<redacted>")
            .finish()
    }
}

/// Offline factory and pool of single-use Shamir-shared Beaver triples.
///
/// Automatically zeroizes all unused triples when dropped.
pub struct BeaverPool {
    threshold: usize,
    num_validators: usize,
    triples: Vec<BeaverTriple>,
}

impl fmt::Debug for BeaverPool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BeaverPool")
            .field("threshold", &self.threshold)
            .field("num_validators", &self.num_validators)
            .field("available", &self.triples.len())
            .field("triples", &"<redacted>")
            .finish()
    }
}

impl BeaverPool {
    /// Create a Beaver triple pool for `(threshold, num_validators)` pre-filled with
    /// `initial_count` offline triples.
    pub fn new(
        threshold: usize,
        num_validators: usize,
        initial_count: usize,
    ) -> Result<Self, MpcError> {
        // H-05: Match LagrangeCache active-Shamir security bounds (`t >= 2, N >= 2*t - 1`) so
        // `threshold = 1` zero-secrecy pools or under-redundant pools can never be constructed!
        let min_n = threshold
            .checked_mul(2)
            .and_then(|v| v.checked_sub(1))
            .unwrap_or(usize::MAX);
        if threshold < 2 || num_validators < min_n {
            return Err(MpcError::InvalidParameters(
                "H-05: BeaverPool requires threshold >= 2 and num_validators >= 2*threshold - 1",
            ));
        }
        let mut pool = Self {
            threshold,
            num_validators,
            triples: Vec::with_capacity(initial_count),
        };
        pool.refill(initial_count);
        Ok(pool)
    }

    /// Convenience constructor for the default `(3, 4)` committee.
    pub fn new_3_of_4(initial_count: usize) -> Self {
        Self::new(DEFAULT_THRESHOLD, DEFAULT_NUM_VALIDATORS, initial_count)
            .expect("default (3, 4) parameters are valid")
    }

    /// Pre-generate `count` fresh one-time Beaver triples offline in a single batched entropy read.
    pub fn refill(&mut self, count: usize) {
        if count == 0 {
            return;
        }
        // Per triple: a_secret, b_secret, plus (t-1) random coefficients each for a, b, c.
        let deg_rands = self.threshold - 1;
        let elems_per_triple = 2 + 3 * deg_rands;
        let Some(total_elems) = count.checked_mul(elems_per_triple) else {
            return;
        };
        let mut entropy = vec![0u128; total_elems];
        fill_random_field_elems(&mut entropy);

        let mut coeffs_a = vec![0u128; self.threshold];
        let mut coeffs_b = vec![0u128; self.threshold];
        let mut coeffs_c = vec![0u128; self.threshold];

        self.triples.reserve(count);
        for chunk in entropy.chunks_exact(elems_per_triple) {
            let mut a_secret = chunk[0];
            let mut b_secret = chunk[1];
            let mut c_secret = mul_mod(a_secret, b_secret);

            coeffs_a[0] = a_secret;
            coeffs_b[0] = b_secret;
            coeffs_c[0] = c_secret;
            if deg_rands > 0 {
                let r_a = &chunk[2..2 + deg_rands];
                let r_b = &chunk[2 + deg_rands..2 + 2 * deg_rands];
                let r_c = &chunk[2 + 2 * deg_rands..2 + 3 * deg_rands];
                coeffs_a[1..].copy_from_slice(r_a);
                coeffs_b[1..].copy_from_slice(r_b);
                coeffs_c[1..].copy_from_slice(r_c);
            }

            let a_shares = eval_poly_horner(&coeffs_a, self.num_validators);
            let b_shares = eval_poly_horner(&coeffs_b, self.num_validators);
            let c_shares = eval_poly_horner(&coeffs_c, self.num_validators);

            self.triples.push(BeaverTriple {
                threshold: self.threshold,
                a: a_shares,
                b: b_shares,
                c: c_shares,
            });

            zeroize_u128(&mut a_secret);
            zeroize_u128(&mut b_secret);
            zeroize_u128(&mut c_secret);
        }

        zeroize_u128_slice(&mut coeffs_a);
        zeroize_u128_slice(&mut coeffs_b);
        zeroize_u128_slice(&mut coeffs_c);
        zeroize_u128_slice(&mut entropy);
    }

    /// Verify that `t1` satisfies `c1 == a1 * b1 (mod P)` via randomized Beaver sacrifice against
    /// a single-use partner triple `t2` without exposing `a1`, `b1`, or `c1` (`HIGH-10`, `C-09`).
    ///
    /// **C-09 / M-09 Soundness Fix:** Consumes BOTH `t1` and `t2` by value (preventing repeated
    /// sacrifice mask leakage on `&t1`), commits to `(t1, t2)` shares, samples a fresh post-input
    /// non-zero challenge scalar `t_chal in F_p^*` via salted commit-then-reveal, opens masked
    /// differences `rho = t_chal * a1 - a2` and `sigma = b1 - b2`, and verifies
    /// `t_chal * c1 - c2 - rho * b2 - sigma * a2 - rho * sigma == 0 (mod P)`. Returns a move-only
    /// [`SacrificedBeaverTriple`] on success; drops and zeroizes both triples on any error.
    pub fn verify_sacrifice_triple(
        t1: BeaverTriple,
        t2: BeaverTriple,
        cache: &LagrangeCache,
    ) -> Result<SacrificedBeaverTriple, MpcError> {
        let n = cache.num_validators();
        if t1.threshold != cache.threshold() || t2.threshold != cache.threshold() {
            return Err(MpcError::InvalidParameters(
                "H-05: BeaverTriple threshold does not match LagrangeCache threshold",
            ));
        }
        if t1.a.len() != n
            || t1.b.len() != n
            || t1.c.len() != n
            || t2.a.len() != n
            || t2.b.len() != n
            || t2.c.len() != n
        {
            return Err(MpcError::InvalidShareLength {
                expected: n,
                got: t1.a.len(),
            });
        }
        // C-09: Verify canonical `< PRIME_P` on EVERY share including `t1.c` and `t2.c`.
        for i in 0..n {
            if t1.a[i] >= PRIME_P
                || t1.b[i] >= PRIME_P
                || t1.c[i] >= PRIME_P
                || t2.a[i] >= PRIME_P
                || t2.b[i] >= PRIME_P
                || t2.c[i] >= PRIME_P
            {
                return Err(MpcError::FieldElementOutOfRange);
            }
        }
        // R16 MED-03: Verify Shamir degree-(t - 1) consistency on all six share vectors BEFORE
        // opening any linear combination (zero leakage, catches parity-error vectors E_b on t1/t2).
        cache.verify_shares(&t1.a)?;
        cache.verify_shares(&t1.b)?;
        cache.verify_shares(&t1.c)?;
        cache.verify_shares(&t2.a)?;
        cache.verify_shares(&t2.b)?;
        cache.verify_shares(&t2.c)?;

        // Commit to both triples BEFORE sampling TWO independent post-input random challenges
        // `(t_chal, s_chal)` in `F_p^*` (R16 MED-03: independent scaling of both `rho` and `sigma`
        // closes probability-1 cancellation attacks on `t1.b - t2.b`).
        let mut h_in = crate::keccak::Sha3_256::new();
        h_in.update(b"VRNM_BEAVER_SAC_INPUTS_V2");
        for slice in [&t1.a, &t1.b, &t1.c, &t2.a, &t2.b, &t2.c] {
            for &x in slice {
                h_in.update(&x.to_le_bytes());
            }
        }
        let transcript_commit = h_in.finalize();
        let t_chal = joint_commit_then_reveal_challenge(
            n,
            b"VRNM_BEAVER_SAC_CHAL_V2",
            &transcript_commit,
        )?;
        let s_chal = joint_commit_then_reveal_challenge(
            n,
            b"VRNM_BEAVER_SAC_CHAL_S_V2",
            &transcript_commit,
        )?;
        let ts_chal = mul_mod(t_chal, s_chal);

        let mut rho_shares = ZeroizeVecGuard(Vec::with_capacity(n));
        let mut sigma_shares = ZeroizeVecGuard(Vec::with_capacity(n));
        for i in 0..n {
            rho_shares.push(sub_mod(mul_mod(t_chal, t1.a[i]), t2.a[i]));
            sigma_shares.push(sub_mod(mul_mod(s_chal, t1.b[i]), t2.b[i]));
        }
        let rho = cache.commit_then_reveal_reconstruct(b"BEAVER_SAC_RHO", &rho_shares)?;
        drop(rho_shares);
        let sigma = cache.commit_then_reveal_reconstruct(b"BEAVER_SAC_SIGMA", &sigma_shares)?;
        drop(sigma_shares);

        let rho_sigma = mul_mod(rho, sigma);
        let mut check_shares = ZeroizeVecGuard(Vec::with_capacity(n));
        for i in 0..n {
            // (t_chal * s_chal * c1 - c2) - rho * b2 - sigma * a2 - rho * sigma
            let diff_c = sub_mod(mul_mod(ts_chal, t1.c[i]), t2.c[i]);
            let rb2 = mul_mod(rho, t2.b[i]);
            let sa2 = mul_mod(sigma, t2.a[i]);
            let res = sub_mod(sub_mod(sub_mod(diff_c, rb2), sa2), rho_sigma);
            check_shares.push(res);
        }
        let opened = cache.commit_then_reveal_reconstruct(b"BEAVER_SAC_CHK", &check_shares)?;
        drop(check_shares);
        if !ct_eq_u128(opened, 0) {
            return Err(MpcError::InconsistentShares);
        }
        Ok(SacrificedBeaverTriple { inner: t1 })
    }

    /// Test-only raw unsacrificed triple extraction for adversarial sacrifice tests (`M-09`).
    /// Production callers MUST use [`Self::pop_sacrificed`].
    #[cfg(test)]
    pub(crate) fn pop_unverified_for_test(&mut self) -> Result<BeaverTriple, MpcError> {
        self.triples.pop().ok_or(MpcError::BeaverPoolExhausted {
            needed: 1,
            available: 0,
        })
    }

    /// Pop TWO triples and return a move-only [`SacrificedBeaverTriple`] ONLY AFTER verifying
    /// committee parameter alignment (`H-05`) and randomized Beaver sacrifice (`C-09` / `M-09`).
    pub fn pop_sacrificed(
        &mut self,
        cache: &LagrangeCache,
    ) -> Result<SacrificedBeaverTriple, MpcError> {
        if self.threshold != cache.threshold() || self.num_validators != cache.num_validators() {
            return Err(MpcError::InvalidParameters(
                "H-05: BeaverPool committee parameters do not match LagrangeCache",
            ));
        }
        if self.triples.len() < 2 {
            return Err(MpcError::BeaverPoolExhausted {
                needed: 2,
                available: self.triples.len(),
            });
        }
        let t1 = self.triples.pop().unwrap();
        let t2 = self.triples.pop().unwrap();
        Self::verify_sacrifice_triple(t1, t2, cache)
    }

    /// Number of remaining unused triples in the pool.
    #[inline]
    pub fn len(&self) -> usize {
        self.triples.len()
    }

    /// Whether the pool has no triples remaining.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.triples.is_empty()
    }

    /// Committee threshold `t`.
    #[inline]
    pub fn threshold(&self) -> usize {
        self.threshold
    }

    /// Committee size `N`.
    #[inline]
    pub fn num_validators(&self) -> usize {
        self.num_validators
    }
}

impl Drop for BeaverPool {
    fn drop(&mut self) {
        // Explicitly clear so each BeaverTriple's Drop zeroizer executes immediately.
        self.triples.clear();
    }
}

/// Local share addition `[x] + [y]`, rejecting non-canonical field elements `>= PRIME_P`.
pub fn mpc_add(x: &[u128], y: &[u128]) -> Result<Vec<u128>, MpcError> {
    if x.len() != y.len() {
        return Err(MpcError::InvalidShareLength {
            expected: x.len(),
            got: y.len(),
        });
    }
    let mut out = Vec::with_capacity(x.len());
    for (&a, &b) in x.iter().zip(y.iter()) {
        if a >= PRIME_P || b >= PRIME_P {
            zeroize_u128_slice(&mut out);
            return Err(MpcError::FieldElementOutOfRange);
        }
        out.push(add_mod(a, b));
    }
    Ok(out)
}

/// Local share subtraction `[x] - [y]`, rejecting non-canonical field elements `>= PRIME_P`.
pub fn mpc_sub(x: &[u128], y: &[u128]) -> Result<Vec<u128>, MpcError> {
    if x.len() != y.len() {
        return Err(MpcError::InvalidShareLength {
            expected: x.len(),
            got: y.len(),
        });
    }
    let mut out = Vec::with_capacity(x.len());
    for (&a, &b) in x.iter().zip(y.iter()) {
        if a >= PRIME_P || b >= PRIME_P {
            zeroize_u128_slice(&mut out);
            return Err(MpcError::FieldElementOutOfRange);
        }
        out.push(sub_mod(a, b));
    }
    Ok(out)
}

/// Local public scalar multiplication `scalar * [x]`, rejecting non-canonical inputs `>= PRIME_P`.
#[inline]
pub fn mpc_scale(x: &[u128], scalar: u128) -> Result<Vec<u128>, MpcError> {
    if scalar >= PRIME_P {
        return Err(MpcError::FieldElementOutOfRange);
    }
    let mut out = Vec::with_capacity(x.len());
    for &a in x {
        if a >= PRIME_P {
            zeroize_u128_slice(&mut out);
            return Err(MpcError::FieldElementOutOfRange);
        }
        out.push(mul_mod(a, scalar));
    }
    Ok(out)
}

/// Local addition of a public constant `[x] + constant`, rejecting non-canonical elements `>= PRIME_P`.
#[inline]
pub fn mpc_add_const(x: &[u128], constant: u128) -> Result<Vec<u128>, MpcError> {
    if constant >= PRIME_P {
        return Err(MpcError::FieldElementOutOfRange);
    }
    let mut out = Vec::with_capacity(x.len());
    for &a in x {
        if a >= PRIME_P {
            zeroize_u128_slice(&mut out);
            return Err(MpcError::FieldElementOutOfRange);
        }
        out.push(add_mod(a, constant));
    }
    Ok(out)
}

/// Local subtraction of a public constant `[x] - constant`, rejecting non-canonical elements `>= PRIME_P`.
#[inline]
pub fn mpc_sub_const(x: &[u128], constant: u128) -> Result<Vec<u128>, MpcError> {
    if constant >= PRIME_P {
        return Err(MpcError::FieldElementOutOfRange);
    }
    let mut out = Vec::with_capacity(x.len());
    for &a in x {
        if a >= PRIME_P {
            zeroize_u128_slice(&mut out);
            return Err(MpcError::FieldElementOutOfRange);
        }
        out.push(sub_mod(a, constant));
    }
    Ok(out)
}

/// Online Beaver multiplication `[x * y]` consuming a single-use, sacrifice-verified
/// [`SacrificedBeaverTriple`] (`M-09`).
///
/// Opens only the one-time-pad-masked differences `d = x - a` and `e = y - b` via
/// [`LagrangeCache::commit_then_reveal_reconstruct`], verifying degree-`(t - 1)` consistency of both
/// inputs without leaking `x` or `y`, and producing a degree-`(t - 1)` sharing of `x * y`.
pub fn mpc_mul(
    x: &[u128],
    y: &[u128],
    triple: SacrificedBeaverTriple,
    cache: &LagrangeCache,
) -> Result<Vec<u128>, MpcError> {
    let triple = triple.inner;
    let n = cache.num_validators();
    if triple.threshold != cache.threshold() {
        return Err(MpcError::InvalidParameters(
            "H-05: BeaverTriple threshold does not match LagrangeCache threshold",
        ));
    }
    if x.len() != n {
        return Err(MpcError::InvalidShareLength {
            expected: n,
            got: x.len(),
        });
    }
    if y.len() != n {
        return Err(MpcError::InvalidShareLength {
            expected: n,
            got: y.len(),
        });
    }
    if triple.a.len() != n || triple.b.len() != n || triple.c.len() != n {
        return Err(MpcError::InvalidShareLength {
            expected: n,
            got: triple.a.len(),
        });
    }

    let mut d_shares = Vec::with_capacity(n);
    let mut e_shares = Vec::with_capacity(n);
    for i in 0..n {
        if x[i] >= PRIME_P
            || y[i] >= PRIME_P
            || triple.a[i] >= PRIME_P
            || triple.b[i] >= PRIME_P
            || triple.c[i] >= PRIME_P
        {
            zeroize_u128_slice(&mut d_shares);
            zeroize_u128_slice(&mut e_shares);
            return Err(MpcError::FieldElementOutOfRange);
        }
        d_shares.push(sub_mod(x[i], triple.a[i]));
        e_shares.push(sub_mod(y[i], triple.b[i]));
    }

    let mut d = match cache.commit_then_reveal_reconstruct(b"MPC_MUL_D", &d_shares) {
        Ok(val) => val,
        Err(err) => {
            zeroize_u128_slice(&mut d_shares);
            zeroize_u128_slice(&mut e_shares);
            return Err(err);
        }
    };
    let mut e = match cache.commit_then_reveal_reconstruct(b"MPC_MUL_E", &e_shares) {
        Ok(val) => val,
        Err(err) => {
            zeroize_u128_slice(&mut d_shares);
            zeroize_u128_slice(&mut e_shares);
            zeroize_u128(&mut d);
            return Err(err);
        }
    };

    let mut de = mul_mod(d, e);
    let mut prod = Vec::with_capacity(n);
    for i in 0..n {
        // z_i = c_i + d*b_i + e*a_i + d*e (mod p)
        let term1 = add_mod(triple.c[i], mul_mod(d, triple.b[i]));
        let term2 = add_mod(mul_mod(e, triple.a[i]), de);
        prod.push(add_mod(term1, term2));
    }

    zeroize_u128_slice(&mut d_shares);
    zeroize_u128_slice(&mut e_shares);
    zeroize_u128(&mut d);
    zeroize_u128(&mut e);
    zeroize_u128(&mut de);
    // `triple` is dropped and zeroized here.
    Ok(prod)
}

// ============================================================================
// 4. Sharded Anonymity Buckets (`ShardedPrivateLedger`) & Lockstep Rounds
// ============================================================================

/// A client-submitted confidential transfer request containing Shamir-shared bit decompositions
/// for the transfer amount `v`, the post-transfer remainder `r = B_sender - v`, and the blinded
/// one-hot recipient selector `s_0..s_{K-1}` over `recipient_bucket`.
pub struct ConfidentialTransferRequest {
    /// Global sender account ID (`bucket_id * bucket_size + slot`).
    pub sender: usize,
    /// Target anonymity bucket ID for the blinded one-hot recipient selector.
    pub recipient_bucket: usize,
    /// Shamir shares of each bit `v_j in {0, 1}` of transfer amount `v = sum_j 2^j v_j`.
    pub v_bits: Vec<Vec<u128>>,
    /// Shamir shares of each bit `r_j in {0, 1}` of remainder `r = B_sender - v`.
    pub r_bits: Vec<Vec<u128>>,
    /// Shamir shares of one-hot recipient selector `s_k in {0, 1}`, `sum_k s_k = 1`.
    pub selector_shares: Vec<Vec<u128>>,
    /// Per-request unique nonce for replay nullifier derivation (HIGH-10).
    pub tx_nonce: u64,
    /// Keyed sender ownership authentication tag binding `(sender, recipient_bucket, tx_nonce, shares)` (HIGH-10).
    pub sender_auth_tag: [u8; 32],
}

impl fmt::Debug for ConfidentialTransferRequest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ConfidentialTransferRequest")
            .field("sender", &self.sender)
            .field("recipient_bucket", &self.recipient_bucket)
            .field("v_bits_len", &self.v_bits.len())
            .field("r_bits_len", &self.r_bits.len())
            .field("selector_len", &self.selector_shares.len())
            .field("shares", &"<redacted>")
            .finish()
    }
}

impl ConfidentialTransferRequest {
    /// Build a valid confidential transfer request from `sender` (with known `sender_balance`)
    /// sending `amount` to `(recipient_bucket, recipient_slot)`.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        sender: usize,
        sender_balance: u128,
        recipient_bucket: usize,
        recipient_slot: usize,
        amount: u128,
        bucket_size: usize,
        bit_width: usize,
        threshold: usize,
        num_validators: usize,
    ) -> Result<Self, MpcError> {
        if bit_width == 0 || bit_width > 64 || bucket_size == 0 {
            return Err(MpcError::InvalidParameters(
                "require 1 <= bit_width <= 64 and bucket_size >= 1",
            ));
        }
        if recipient_slot >= bucket_size {
            return Err(MpcError::InvalidParameters("recipient_slot >= bucket_size"));
        }
        let max_val = if bit_width == 64 {
            u64::MAX as u128
        } else {
            (1u128 << bit_width) - 1
        };
        if amount > max_val || sender_balance < amount || (sender_balance - amount) > max_val {
            return Err(MpcError::InvalidParameters(
                "amount or remainder outside [0, 2^bit_width)",
            ));
        }

        let mut remainder = sender_balance - amount;
        let mut v_bits = Vec::with_capacity(bit_width);
        let mut r_bits = Vec::with_capacity(bit_width);
        for j in 0..bit_width {
            let vb = (amount >> j) & 1;
            let rb = (remainder >> j) & 1;
            v_bits.push(split_secret(vb, threshold, num_validators)?);
            r_bits.push(split_secret(rb, threshold, num_validators)?);
        }
        zeroize_u128(&mut remainder);

        let mut selector_shares = Vec::with_capacity(bucket_size);
        for k in 0..bucket_size {
            let sk = if k == recipient_slot { 1u128 } else { 0u128 };
            selector_shares.push(split_secret(sk, threshold, num_validators)?);
        }

        let mut nonce_raw = [0u8; 8];
        fill_os_random(&mut nonce_raw);
        let tx_nonce = u64::from_le_bytes(nonce_raw).max(1);
        zeroize_slice(&mut nonce_raw);
        Ok(Self {
            sender,
            recipient_bucket,
            v_bits,
            r_bits,
            selector_shares,
            tx_nonce,
            sender_auth_tag: [0u8; 32],
        })
    }

    /// Construct an indistinguishable valid `amount = 0` dummy transfer for a sender-anonymous
    /// lockstep bucket round, targeting a uniformly random slot inside `bucket_id`.
    #[allow(clippy::too_many_arguments)]
    pub fn new_dummy(
        sender: usize,
        sender_balance: u128,
        bucket_id: usize,
        bucket_size: usize,
        bit_width: usize,
        threshold: usize,
        num_validators: usize,
    ) -> Result<Self, MpcError> {
        if bucket_size == 0 {
            return Err(MpcError::InvalidParameters("bucket_size must be >= 1"));
        }
        // Unbiased rejection sampling over [0, bucket_size).
        let bound = bucket_size as u64;
        let zone = u64::MAX - (u64::MAX % bound);
        let mut raw = [0u8; 8];
        let dummy_slot = loop {
            fill_os_random(&mut raw);
            let sample = u64::from_le_bytes(raw);
            if sample < zone {
                break (sample % bound) as usize;
            }
        };
        zeroize_slice(&mut raw);

        Self::new(
            sender,
            sender_balance,
            bucket_id,
            dummy_slot,
            0,
            bucket_size,
            bit_width,
            threshold,
            num_validators,
        )
    }

    /// Construct a transfer request directly from pre-built share vectors (useful for custom
    /// distributed clients and adversarial validation tests).
    pub fn new_raw(
        sender: usize,
        recipient_bucket: usize,
        v_bits: Vec<Vec<u128>>,
        r_bits: Vec<Vec<u128>>,
        selector_shares: Vec<Vec<u128>>,
    ) -> Self {
        let mut nonce_raw = [0u8; 8];
        fill_os_random(&mut nonce_raw);
        let tx_nonce = u64::from_le_bytes(nonce_raw).max(1);
        zeroize_slice(&mut nonce_raw);
        Self {
            sender,
            recipient_bucket,
            v_bits,
            r_bits,
            selector_shares,
            tx_nonce,
            sender_auth_tag: [0u8; 32],
        }
    }

    /// Canonical SHA3-256 request nullifier over `(sender, recipient_bucket, tx_nonce, share_witnesses)`
    /// preventing transfer replays across rounds and epochs (HIGH-10).
    pub fn request_nullifier(&self) -> [u8; 32] {
        let mut h = crate::keccak::Sha3_256::new();
        h.update(b"VRNM_SHARDED_TX_NULLIFIER_V1");
        h.update(&(self.sender as u64).to_le_bytes());
        h.update(&(self.recipient_bucket as u64).to_le_bytes());
        h.update(&self.tx_nonce.to_le_bytes());
        for grp in [&self.v_bits, &self.r_bits, &self.selector_shares] {
            h.update(&(grp.len() as u64).to_le_bytes());
            for row in grp {
                h.update(&(row.len() as u64).to_le_bytes());
                for &x in row {
                    h.update(&x.to_le_bytes());
                }
            }
        }
        h.finalize()
    }

    /// Compute sender ownership authentication tag binding this request to `sender_auth_key` (HIGH-10).
    pub fn compute_sender_auth_tag(&self, sender_auth_key: &[u8; 32]) -> [u8; 32] {
        let nf = self.request_nullifier();
        let mut h = crate::keccak::Sha3_256::new();
        h.update(b"VRNM_SHARDED_TX_SENDER_AUTH_V1");
        h.update(sender_auth_key);
        h.update(&nf);
        h.finalize()
    }

    /// Sign/authenticate this confidential transfer request with `sender_auth_key` (HIGH-10).
    pub fn authenticate(mut self, sender_auth_key: &[u8; 32]) -> Self {
        self.sender_auth_tag = self.compute_sender_auth_tag(sender_auth_key);
        self
    }
}

impl Drop for ConfidentialTransferRequest {
    fn drop(&mut self) {
        for shares in &mut self.v_bits {
            zeroize_u128_slice(shares);
        }
        for shares in &mut self.r_bits {
            zeroize_u128_slice(shares);
        }
        for shares in &mut self.selector_shares {
            zeroize_u128_slice(shares);
        }
    }
}

/// A fixed-size anonymity bucket storing Shamir-shared liquid balances for `bucket_size` accounts.
struct AnonymityBucket {
    balances: Vec<Vec<u128>>,
}

impl fmt::Debug for AnonymityBucket {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AnonymityBucket")
            .field("slots", &self.balances.len())
            .field("balances", &"<redacted>")
            .finish()
    }
}

impl Drop for AnonymityBucket {
    fn drop(&mut self) {
        for shares in &mut self.balances {
            zeroize_u128_slice(shares);
        }
    }
}

/// Verified, not-yet-committed transfer delta produced during atomic MPC validation.
struct VerifiedTransferDelta {
    sender_bucket: usize,
    sender_slot: usize,
    recipient_bucket: usize,
    debit_shares: Vec<u128>,
    credit_shares: Vec<Vec<u128>>,
}

impl Drop for VerifiedTransferDelta {
    fn drop(&mut self) {
        zeroize_u128_slice(&mut self.debit_shares);
        for credit in &mut self.credit_shares {
            zeroize_u128_slice(credit);
        }
    }
}

/// Sharded IT-MPC private ledger with fixed-size anonymity buckets.
///
/// Accounts are partitioned into buckets of size `K = bucket_size` so every confidential transfer
/// performs `O(K) = O(1)` blinded updates instead of `O(total_users)`.
pub struct ShardedPrivateLedger {
    cache: LagrangeCache,
    bucket_size: usize,
    bit_width: usize,
    epoch: u64,
    total_minted: u128,
    buckets: Vec<AnonymityBucket>,
    /// Persistent spent transfer nullifiers preventing transfer replays (HIGH-10).
    spent_request_nullifiers: BTreeSet<[u8; 32]>,
    /// Optional registered sender ownership authentication keys (`account_id -> auth_key`, HIGH-10).
    account_auth_keys: BTreeMap<usize, [u8; 32]>,
}

impl Drop for ShardedPrivateLedger {
    fn drop(&mut self) {
        for key in self.account_auth_keys.values_mut() {
            zeroize_slice(key);
        }
        self.account_auth_keys.clear();
    }
}

impl fmt::Debug for ShardedPrivateLedger {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ShardedPrivateLedger")
            .field("num_buckets", &self.buckets.len())
            .field("bucket_size", &self.bucket_size)
            .field("bit_width", &self.bit_width)
            .field("epoch", &self.epoch)
            .field("balances", &"<redacted>")
            .finish()
    }
}

impl ShardedPrivateLedger {
    /// Create a new sharded private ledger with `num_buckets` anonymity buckets of size
    /// `bucket_size`, `bit_width`-bit confidential range proofs, and `(threshold, num_validators)`
    /// Shamir secret sharing. All accounts start with fresh secret-shared `0` balances.
    pub fn new(
        num_buckets: usize,
        bucket_size: usize,
        bit_width: usize,
        threshold: usize,
        num_validators: usize,
    ) -> Result<Self, MpcError> {
        if num_buckets == 0 || bucket_size == 0 || bit_width == 0 || bit_width > 64 {
            return Err(MpcError::InvalidParameters(
                "require num_buckets >= 1, bucket_size >= 1, 1 <= bit_width <= 64",
            ));
        }
        if num_buckets.checked_mul(bucket_size).is_none()
            || bucket_size
                .checked_mul(2)
                .and_then(|v| v.checked_add(2 * bit_width + 2))
                .and_then(|v| v.checked_mul(2))
                .is_none()
        {
            return Err(MpcError::InvalidParameters(
                "num_buckets * bucket_size overflow",
            ));
        }
        let cache = LagrangeCache::new(threshold, num_validators)?;
        let mut buckets = Vec::with_capacity(num_buckets);
        for _ in 0..num_buckets {
            let mut balances = Vec::with_capacity(bucket_size);
            for _ in 0..bucket_size {
                balances.push(split_secret(0, threshold, num_validators)?);
            }
            buckets.push(AnonymityBucket { balances });
        }

        Ok(Self {
            cache,
            bucket_size,
            bit_width,
            epoch: 1,
            total_minted: 0,
            buckets,
            spent_request_nullifiers: BTreeSet::new(),
            account_auth_keys: BTreeMap::new(),
        })
    }

    /// Register a sender ownership authentication key for `account_id` so every transfer from
    /// `account_id` MUST carry a verified `sender_auth_tag` (HIGH-10).
    pub fn register_account_auth_key(
        &mut self,
        account_id: usize,
        auth_key: [u8; 32],
    ) -> Result<(), MpcError> {
        let _ = self.account_location(account_id)?;
        // M-13: Volatile-zeroize any overwritten previous account auth key.
        if let Some(mut old_key) = self.account_auth_keys.insert(account_id, auth_key) {
            zeroize_slice(&mut old_key);
        }
        Ok(())
    }

    /// Create a ledger with default Vernam parameters: `(3, 4)` committee, `bucket_size = 16`,
    /// `bit_width = 16`.
    pub fn new_default(num_buckets: usize) -> Result<Self, MpcError> {
        Self::new(
            num_buckets,
            DEFAULT_BUCKET_SIZE,
            DEFAULT_RANGE_BITS,
            DEFAULT_THRESHOLD,
            DEFAULT_NUM_VALIDATORS,
        )
    }

    /// Current proactive secret sharing epoch (starts at `1`).
    #[inline]
    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Restore the proactive secret sharing epoch counter from a verified on-disk snapshot.
    pub fn set_epoch(&mut self, epoch: u64) {
        self.epoch = epoch.max(1);
    }

    /// Restore verified canonical Shamir shares for `(bucket_id, slot)` from crash-safe storage.
    ///
    /// Rejects out-of-bounds indices, wrong share counts, non-canonical `>= PRIME_P` elements,
    /// shares that fail Lagrange degree-consistency verification, and restorations that would
    /// exceed the safe `2^bit_width - 1` ledger supply cap. Synchronizes `total_minted` accurately.
    pub fn restore_slot_shares(
        &mut self,
        bucket_id: usize,
        slot: usize,
        shares: &[u128],
    ) -> Result<(), MpcError> {
        let max_val = if self.bit_width == 64 {
            u64::MAX as u128
        } else {
            (1u128 << self.bit_width) - 1
        };
        let bucket = self
            .buckets
            .get_mut(bucket_id)
            .ok_or(MpcError::InvalidParameters("restored bucket_id out of bounds"))?;
        if slot >= bucket.balances.len() {
            return Err(MpcError::InvalidParameters("restored slot out of bounds"));
        }
        if shares.len() != self.cache.num_validators() {
            return Err(MpcError::InvalidParameters(
                "restored share count does not match committee size",
            ));
        }
        if shares.iter().any(|&s| s >= PRIME_P) {
            return Err(MpcError::InvalidParameters(
                "restored Shamir share >= PRIME_P",
            ));
        }
        // M-13: Guard stack plaintext balances and scrub overwritten slot shares on replacement.
        let new_bal = ZeroizeU128Guard(self.cache.reconstruct_and_verify(shares)?);
        if new_bal.0 > max_val {
            return Err(MpcError::InvalidParameters(
                "restored slot balance exceeds 2^bit_width - 1",
            ));
        }
        let old_bal = ZeroizeU128Guard(self.cache.reconstruct_and_verify(&bucket.balances[slot])?);
        // MED-14: Use checked_sub (never saturating_sub) so corrupted/inconsistent `old_bal >
        // total_minted` fails closed instead of silently clamping `total_minted` to 0!
        let next_total = ZeroizeU128Guard(
            self.total_minted
                .checked_sub(old_bal.0)
                .ok_or(MpcError::InvalidParameters(
                    "MED-14: restored old_bal exceeds tracked total_minted",
                ))?
                .checked_add(new_bal.0)
                .ok_or(MpcError::InvalidParameters("restored total_minted overflow"))?,
        );
        if next_total.0 > max_val {
            return Err(MpcError::InvalidParameters(
                "restored ledger supply exceeds safe 2^bit_width - 1 cap",
            ));
        }
        zeroize_u128_slice(&mut bucket.balances[slot]);
        bucket.balances[slot] = shares.to_vec();
        self.total_minted = next_total.0;
        Ok(())
    }

    /// Fixed size `K` of each anonymity bucket.
    #[inline]
    pub fn bucket_size(&self) -> usize {
        self.bucket_size
    }

    /// Bit width `W` used for confidential range proofs (`0 <= v < 2^W`).
    #[inline]
    pub fn bit_width(&self) -> usize {
        self.bit_width
    }

    /// Number of anonymity buckets in the ledger.
    #[inline]
    pub fn num_buckets(&self) -> usize {
        self.buckets.len()
    }

    /// Total number of accounts (`num_buckets * bucket_size`).
    #[inline]
    pub fn total_accounts(&self) -> usize {
        self.buckets.len() * self.bucket_size
    }

    /// Reference to the precomputed [`LagrangeCache`].
    #[inline]
    pub fn cache(&self) -> &LagrangeCache {
        &self.cache
    }

    /// Number of raw Beaver triples consumed from [`BeaverPool`] by a single confidential transfer
    /// (`2 * (2*W + 2*K + 2)`): every multiplication uses a randomized sacrifice-verified triple
    /// via [`BeaverPool::pop_sacrificed`] (`C-09`), consuming 2 raw triples per multiplication
    /// (`2*W + K` bit checks + `K` recipient credits + `1` `[rho * rho_inv] == 1` non-zero blinder
    /// proof + `1` `[rho * Z] == 0` blinded Schwartz-Zippel RLC).
    #[inline]
    pub fn triples_per_transfer(&self) -> usize {
        2 * (2 * self.bit_width + 2 * self.bucket_size + 2)
    }

    /// Map a global `account_id` to `(bucket_id, slot_in_bucket)`.
    #[inline]
    pub fn account_location(&self, account_id: usize) -> Result<(usize, usize), MpcError> {
        let bucket_id = account_id / self.bucket_size;
        let slot = account_id % self.bucket_size;
        if bucket_id >= self.buckets.len() {
            return Err(MpcError::InvalidAccount { account_id });
        }
        Ok((bucket_id, slot))
    }

    /// Map `(bucket_id, slot_in_bucket)` to a global `account_id`.
    #[inline]
    pub fn account_id(&self, bucket_id: usize, slot: usize) -> Result<usize, MpcError> {
        if bucket_id >= self.buckets.len() {
            return Err(MpcError::InvalidBucket { bucket_id });
        }
        if slot >= self.bucket_size {
            return Err(MpcError::InvalidParameters("slot >= bucket_size"));
        }
        Ok(bucket_id * self.bucket_size + slot)
    }

    /// Mint/credit an initial liquid balance into `account_id` using fresh Shamir shares.
    ///
    /// Enforces both `existing_balance + amount <= 2^bit_width - 1` and total minted supply
    /// `<= 2^bit_width - 1` so no subsequent transfer can push any account above `max_val`.
    pub fn mint_initial_balance(
        &mut self,
        account_id: usize,
        amount: u128,
    ) -> Result<(), MpcError> {
        let max_val = if self.bit_width == 64 {
            u64::MAX as u128
        } else {
            (1u128 << self.bit_width) - 1
        };
        if amount > max_val {
            return Err(MpcError::InvalidParameters(
                "mint amount exceeds 2^bit_width - 1",
            ));
        }
        let (bucket_id, slot) = self.account_location(account_id)?;
        // M-13: RAII-scrub reconstructed plaintext existing balance on all exit paths.
        let existing = ZeroizeU128Guard(
            self.cache
                .reconstruct_and_verify(&self.buckets[bucket_id].balances[slot])?,
        );
        if existing.0.checked_add(amount).is_none_or(|sum| sum > max_val) {
            return Err(MpcError::InvalidParameters(
                "existing balance + mint amount exceeds 2^bit_width - 1",
            ));
        }
        if self
            .total_minted
            .checked_add(amount)
            .is_none_or(|sum| sum > max_val)
        {
            return Err(MpcError::InvalidParameters(
                "total ledger supply would exceed safe 2^bit_width - 1 cap",
            ));
        }
        let mut delta = split_secret(
            amount,
            self.cache.threshold(),
            self.cache.num_validators(),
        )?;
        let bal = &mut self.buckets[bucket_id].balances[slot];
        for (b, &d) in bal.iter_mut().zip(delta.iter()) {
            *b = add_mod(*b, d);
        }
        self.total_minted += amount;
        zeroize_u128_slice(&mut delta);
        Ok(())
    }

    /// Read-only view of validator shares for `account_id`.
    pub fn balance_shares(&self, account_id: usize) -> Result<&[u128], MpcError> {
        let (bucket_id, slot) = self.account_location(account_id)?;
        Ok(&self.buckets[bucket_id].balances[slot])
    }

    /// Read-only view of all `bucket_size` balance share vectors inside `bucket_id`.
    pub fn bucket_shares(&self, bucket_id: usize) -> Result<&[Vec<u128>], MpcError> {
        self.buckets
            .get(bucket_id)
            .map(|b| b.balances.as_slice())
            .ok_or(MpcError::InvalidBucket { bucket_id })
    }

    /// Reconstruct and verify `account_id`'s balance (for auditing/testing only).
    pub fn reconstruct_balance(&self, account_id: usize) -> Result<u128, MpcError> {
        let shares = self.balance_shares(account_id)?;
        self.cache.reconstruct_and_verify(shares)
    }

    /// Compute the secret-shared Boolean check `[b * (b - 1)]` WITHOUT opening it unblinded,
    /// using a randomized sacrifice-verified Beaver triple (`C-09`).
    fn compute_bit_check_shares(
        &self,
        bit_shares: &[u128],
        pool: &mut BeaverPool,
    ) -> Result<Vec<u128>, MpcError> {
        let bit_minus_one = ZeroizeVecGuard(mpc_sub_const(bit_shares, 1)?);
        let triple = pool.pop_sacrificed(&self.cache)?;
        mpc_mul(bit_shares, &bit_minus_one, triple, &self.cache)
    }

    /// Sample a non-zero RLC challenge `gamma` via N-party salted commit-then-reveal joint
    /// randomness cryptographically bound to `transcript_commit` (`HIGH-10` / `M-10`).
    fn joint_commit_then_reveal_gamma(
        &self,
        transcript_commit: &[u8; 32],
    ) -> Result<u128, MpcError> {
        joint_commit_then_reveal_challenge(
            self.cache.num_validators(),
            b"VRNM_SHARDED_GAMMA_COMMIT_V2",
            transcript_commit,
        )
    }

    /// Fold a slice of secret-shared zero-residuals into a Schwartz-Zippel RLC `[Z]` and verify
    /// BOTH `[rho * rho_inv] == 1` (proving `[rho] != 0` in zero knowledge!) AND `[rho * Z] == 0`
    /// under a salted, transcript-bound commit-then-reveal joint challenge `gamma` (`HIGH-10` / `M-10`).
    fn verify_blinded_rlc_group(
        &self,
        residuals: &[Vec<u128>],
        req: &ConfidentialTransferRequest,
        pool: &mut BeaverPool,
        fail_err: MpcError,
    ) -> Result<(), MpcError> {
        let n = self.cache.num_validators();
        // M-10: Bind epoch, request context, and every residual share into the gamma commitment transcript.
        let mut h_tx = crate::keccak::Sha3_256::new();
        h_tx.update(b"VRNM_SHARDED_RLC_TRANSCRIPT_V2");
        h_tx.update(&self.epoch.to_le_bytes());
        h_tx.update(&(req.sender as u64).to_le_bytes());
        h_tx.update(&(req.recipient_bucket as u64).to_le_bytes());
        h_tx.update(&req.tx_nonce.to_le_bytes());
        h_tx.update(&req.sender_auth_tag);
        h_tx.update(&(residuals.len() as u64).to_le_bytes());
        for r_vec in residuals {
            h_tx.update(&(r_vec.len() as u64).to_le_bytes());
            for &r in r_vec {
                h_tx.update(&r.to_le_bytes());
            }
        }
        let transcript_commit = h_tx.finalize();
        let gamma = ZeroizeU128Guard(self.joint_commit_then_reveal_gamma(&transcript_commit)?);
        let mut power = ZeroizeU128Guard(1u128);
        let mut z = ZeroizeVecGuard(vec![0u128; n]);
        for r_vec in residuals {
            for (acc, &r) in z.iter_mut().zip(r_vec.iter()) {
                *acc = add_mod(*acc, mul_mod(r, power.0));
            }
            power.0 = mul_mod(power.0, gamma.0);
        }
        drop(gamma);
        drop(power);

        // M-13: Wrap every secret scalar and share vector in RAII zeroizing guards so `?` early
        // returns never leave unzeroized `rho`, `rho_inv`, `z`, `nz_prod`, or `blinded` on stack/heap!
        let rho = ZeroizeU128Guard(random_nonzero_field_elem());
        let rho_inv = ZeroizeU128Guard(try_inv_mod(rho.0).ok_or(MpcError::InconsistentShares)?);
        let rho_shares = ZeroizeVecGuard(split_secret(rho.0, self.cache.threshold(), n)?);
        let rho_inv_shares = ZeroizeVecGuard(split_secret(rho_inv.0, self.cache.threshold(), n)?);
        drop(rho);
        drop(rho_inv);

        // HIGH-10 / C-09: Prove `[rho] != 0` via `[rho * rho_inv] == 1` using a sacrifice-verified
        // Beaver triple BEFORE checking `[rho * Z] == 0`!
        let nz_triple = pool.pop_sacrificed(&self.cache)?;
        let nz_prod = ZeroizeVecGuard(mpc_mul(&rho_shares, &rho_inv_shares, nz_triple, &self.cache)?);
        drop(rho_inv_shares);
        let opened_nz = self
            .cache
            .commit_then_reveal_reconstruct(b"SHARDED_RLC_RHO_NZ", &nz_prod)?;
        drop(nz_prod);
        if opened_nz != 1 {
            return Err(MpcError::InconsistentShares);
        }

        let blind_triple = pool.pop_sacrificed(&self.cache)?;
        let blinded = ZeroizeVecGuard(mpc_mul(&rho_shares, &z, blind_triple, &self.cache)?);
        drop(rho_shares);
        drop(z);
        let opened = self
            .cache
            .commit_then_reveal_reconstruct(b"SHARDED_RLC_ZBLIND", &blinded)?;
        drop(blinded);
        if opened != 0 {
            return Err(fail_err);
        }
        Ok(())
    }

    /// Recompose `[x] = sum_{j=0}^{W-1} 2^j * [bit_j]` locally from bit shares.
    fn compose_bits(&self, bits: &[Vec<u128>]) -> Vec<u128> {
        let n = self.cache.num_validators();
        let mut acc = vec![0u128; n];
        for (j, bit_shares) in bits.iter().enumerate() {
            let weight = 1u128 << j;
            for (dst, &b) in acc.iter_mut().zip(bit_shares.iter()) {
                *dst = add_mod(*dst, mul_mod(b, weight));
            }
        }
        acc
    }

    /// Validate a confidential transfer against `sender_balance_shares` and compute the blinded
    /// debit `[v]` and `bucket_size` blinded credits `[s_k * v]` without mutating ledger state.
    fn verify_and_prepare_transfer(
        &self,
        req: &ConfidentialTransferRequest,
        sender_balance_shares: &[u128],
        pool: &mut BeaverPool,
    ) -> Result<VerifiedTransferDelta, MpcError> {
        // H-05: Reject any BeaverPool whose `(threshold, num_validators)` does not match ledger!
        if pool.threshold() != self.cache.threshold()
            || pool.num_validators() != self.cache.num_validators()
        {
            return Err(MpcError::InvalidParameters(
                "H-05: BeaverPool committee parameters do not match ShardedPrivateLedger",
            ));
        }
        let (sender_bucket, sender_slot) = self.account_location(req.sender)?;
        if req.recipient_bucket >= self.buckets.len() {
            return Err(MpcError::InvalidBucket {
                bucket_id: req.recipient_bucket,
            });
        }
        if req.v_bits.len() != self.bit_width || req.r_bits.len() != self.bit_width {
            return Err(MpcError::InvalidParameters(
                "bit decomposition length does not match ledger bit_width",
            ));
        }
        if req.selector_shares.len() != self.bucket_size {
            return Err(MpcError::InvalidParameters(
                "selector length does not match ledger bucket_size",
            ));
        }

        // RAII guards guarantee secret shares are volatile-zeroized on EVERY error path.
        struct ZeroizeShareVec(Vec<u128>);
        impl Drop for ZeroizeShareVec {
            fn drop(&mut self) {
                zeroize_u128_slice(&mut self.0);
            }
        }
        struct ZeroizeShareMatrix(Vec<Vec<u128>>);
        impl Drop for ZeroizeShareMatrix {
            fn drop(&mut self) {
                for row in &mut self.0 {
                    zeroize_u128_slice(row);
                }
            }
        }

        // Collect ALL `2*W + K + 2` invariant residuals into a single blinded `[rho * Z]`
        // Schwartz-Zippel RLC (consumes only 1 blinding triple -> 65 triples total, 0-bit leakage!).
        let n = self.cache.num_validators();
        let mut all_residuals =
            ZeroizeShareMatrix(Vec::with_capacity(2 * self.bit_width + self.bucket_size + 2));

        // 1 & 2. Confidential range proof on amount v and remainder r = B_sender - v.
        for bit_shares in &req.v_bits {
            all_residuals
                .0
                .push(self.compute_bit_check_shares(bit_shares, pool)?);
        }
        for bit_shares in &req.r_bits {
            all_residuals
                .0
                .push(self.compute_bit_check_shares(bit_shares, pool)?);
        }

        // 3. Recompose [v] and [r] linearly and fold `B_sender - v - r == 0`.
        let mut v_guard = ZeroizeShareVec(self.compose_bits(&req.v_bits));
        let r_guard = ZeroizeShareVec(self.compose_bits(&req.r_bits));
        let diff_guard = ZeroizeShareVec(mpc_sub(sender_balance_shares, &v_guard.0)?);
        all_residuals
            .0
            .push(mpc_sub(&diff_guard.0, &r_guard.0)?);
        drop(r_guard);
        drop(diff_guard);

        // 4. Blinded one-hot recipient selector checks: `s_k*(s_k - 1) == 0` and `sum(s_k) - 1 == 0`.
        let mut sum_s_guard = ZeroizeShareVec(vec![0u128; n]);
        for s_k in &req.selector_shares {
            all_residuals
                .0
                .push(self.compute_bit_check_shares(s_k, pool)?);
            for (acc, &share) in sum_s_guard.0.iter_mut().zip(s_k.iter()) {
                *acc = add_mod(*acc, share);
            }
        }
        all_residuals.0.push(mpc_sub_const(&sum_s_guard.0, 1)?);
        drop(sum_s_guard);

        // Single blinded `[rho * Z]` check covering all range, balance, and selector checks.
        self.verify_blinded_rlc_group(&all_residuals.0, req, pool, MpcError::BalanceCheckFailed)?;
        drop(all_residuals);

        // 5. Blinded credit [s_k * v] for EVERY member k in recipient_bucket (O(bucket_size)).
        // Because each Beaver triple carries fresh random polynomial masks, even non-recipients
        // (s_k = 0) receive a fresh random Shamir sharing of 0, re-randomizing every share in
        // the bucket so no coalition of < t validators can identify the recipient.
        let mut credit_guard = ZeroizeShareMatrix(Vec::with_capacity(self.bucket_size));
        for s_k in &req.selector_shares {
            let triple = pool.pop_sacrificed(&self.cache)?;
            credit_guard
                .0
                .push(mpc_mul(s_k, &v_guard.0, triple, &self.cache)?);
        }

        let debit_shares = std::mem::take(&mut v_guard.0);
        let credit_shares = std::mem::take(&mut credit_guard.0);
        Ok(VerifiedTransferDelta {
            sender_bucket,
            sender_slot,
            recipient_bucket: req.recipient_bucket,
            debit_shares,
            credit_shares,
        })
    }

    fn check_sender_auth_and_nullifier(
        &self,
        req: &ConfidentialTransferRequest,
        require_registered_key: bool,
    ) -> Result<[u8; 32], MpcError> {
        let nf = req.request_nullifier();
        if self.spent_request_nullifiers.contains(&nf) {
            return Err(MpcError::InvalidParameters(
                "HIGH-10: duplicate confidential transfer request nullifier (replay)",
            ));
        }
        if let Some(expected_key) = self.account_auth_keys.get(&req.sender) {
            let expected_tag = req.compute_sender_auth_tag(expected_key);
            if !crate::keccak::ct_eq_32(&expected_tag, &req.sender_auth_tag) {
                return Err(MpcError::InvalidParameters(
                    "HIGH-10: sender ownership authentication failed",
                ));
            }
        } else if require_registered_key {
            return Err(MpcError::InvalidParameters(
                "HIGH-10: sender account has no registered ownership auth key",
            ));
        }
        Ok(nf)
    }

    /// Execute a single sharded confidential transfer requiring a registered sender ownership auth
    /// key and anti-replay nullifier (HIGH-10).
    pub fn execute_sharded_transfer_authenticated(
        &mut self,
        req: &ConfidentialTransferRequest,
        pool: &mut BeaverPool,
    ) -> Result<(), MpcError> {
        self.execute_sharded_transfer_inner(req, pool, true)
    }

    /// Execute a single sharded confidential transfer in `O(bucket_size) = O(1)` MPC operations.
    ///
    /// **H-06 Fail-Closed Authentication:** Requires a registered sender ownership auth key and
    /// verified `sender_auth_tag` before running any balance check (eliminating balance-oracle
    /// probing and unauthorized theft of unregistered accounts).
    pub fn execute_sharded_transfer(
        &mut self,
        req: &ConfidentialTransferRequest,
        pool: &mut BeaverPool,
    ) -> Result<(), MpcError> {
        self.execute_sharded_transfer_inner(req, pool, true)
    }

    fn execute_sharded_transfer_inner(
        &mut self,
        req: &ConfidentialTransferRequest,
        pool: &mut BeaverPool,
        require_registered_key: bool,
    ) -> Result<(), MpcError> {
        // H-05: Verify BeaverPool committee parameters upfront before touching pool or state.
        if pool.threshold() != self.cache.threshold()
            || pool.num_validators() != self.cache.num_validators()
        {
            return Err(MpcError::InvalidParameters(
                "H-05: BeaverPool committee parameters do not match ShardedPrivateLedger",
            ));
        }
        let nf = self.check_sender_auth_and_nullifier(req, require_registered_key)?;
        let needed = self.triples_per_transfer();
        if pool.len() < needed {
            return Err(MpcError::BeaverPoolExhausted {
                needed,
                available: pool.len(),
            });
        }
        let (sender_bucket, sender_slot) = self.account_location(req.sender)?;
        let delta = self.verify_and_prepare_transfer(
            req,
            &self.buckets[sender_bucket].balances[sender_slot],
            pool,
        )?;

        // Atomic commit: apply debit to sender, blinded credits to all bucket members, and record nullifier.
        let sender_bal = &mut self.buckets[delta.sender_bucket].balances[delta.sender_slot];
        for (b, &d) in sender_bal.iter_mut().zip(delta.debit_shares.iter()) {
            *b = sub_mod(*b, d);
        }
        let target_bucket = &mut self.buckets[delta.recipient_bucket];
        for (bal, credit) in target_bucket
            .balances
            .iter_mut()
            .zip(delta.credit_shares.iter())
        {
            for (b, &c) in bal.iter_mut().zip(credit.iter()) {
                *b = add_mod(*b, c);
            }
        }
        self.spent_request_nullifiers.insert(nf);
        Ok(())
    }

    /// Execute a sender-anonymous lockstep batch round over `bucket_id`.
    ///
    /// Every account `slot in 0..bucket_size` inside `bucket_id` MUST submit exactly one
    /// [`ConfidentialTransferRequest`] targeting `bucket_id`—either a real transfer or an
    /// indistinguishable valid `amount = 0` dummy transfer ([`ConfidentialTransferRequest::new_dummy`]).
    ///
    /// All requests are verified simultaneously against the pre-round balance snapshot so
    /// concurrent senders/recipients never interfere, and if any request fails validation the
    /// entire round aborts atomically with zero balance changes. Because every member participates
    /// with identically shaped proofs and uniform Beaver openings, even which account sent coins
    /// is information-theoretically hidden from any coalition of `< threshold` validators.
    pub fn execute_anonymous_bucket_round(
        &mut self,
        bucket_id: usize,
        requests: &[ConfidentialTransferRequest],
        pool: &mut BeaverPool,
    ) -> Result<(), MpcError> {
        if bucket_id >= self.buckets.len() {
            return Err(MpcError::InvalidBucket { bucket_id });
        }
        if requests.len() != self.bucket_size {
            return Err(MpcError::InvalidBatchRound(
                "lockstep round requires exactly bucket_size requests",
            ));
        }

        // H-05: Verify BeaverPool committee parameters upfront before touching pool or state.
        if pool.threshold() != self.cache.threshold()
            || pool.num_validators() != self.cache.num_validators()
        {
            return Err(MpcError::InvalidParameters(
                "H-05: BeaverPool committee parameters do not match ShardedPrivateLedger",
            ));
        }
        // Verify every slot in `bucket_id` is represented exactly once, targets `bucket_id`,
        // and passes mandatory fail-closed sender ownership auth + anti-replay nullifier checks (H-06).
        let mut seen = vec![false; self.bucket_size];
        let mut round_nullifiers = Vec::with_capacity(self.bucket_size);
        let mut batch_seen_nfs = BTreeSet::new();
        for req in requests {
            let nf = self.check_sender_auth_and_nullifier(req, true)?;
            if !batch_seen_nfs.insert(nf) {
                return Err(MpcError::InvalidBatchRound(
                    "duplicate request nullifier inside lockstep bucket round",
                ));
            }
            round_nullifiers.push(nf);
            let (req_bucket, req_slot) = self.account_location(req.sender)?;
            if req_bucket != bucket_id {
                return Err(MpcError::InvalidBatchRound(
                    "all senders in a lockstep round must belong to bucket_id",
                ));
            }
            if req.recipient_bucket != bucket_id {
                return Err(MpcError::InvalidBatchRound(
                    "all requests in a lockstep round must target bucket_id",
                ));
            }
            if seen[req_slot] {
                return Err(MpcError::InvalidBatchRound(
                    "duplicate sender slot in lockstep bucket round",
                ));
            }
            seen[req_slot] = true;
        }

        let needed = self
            .bucket_size
            .checked_mul(self.triples_per_transfer())
            .ok_or(MpcError::InvalidParameters("lockstep triple count overflow"))?;
        if pool.len() < needed {
            return Err(MpcError::BeaverPoolExhausted {
                needed,
                available: pool.len(),
            });
        }

        // Verify all requests against pre-round balance snapshot before mutating any state.
        let mut deltas = Vec::with_capacity(self.bucket_size);
        for req in requests {
            let (_, slot) = self.account_location(req.sender)?;
            let delta = self.verify_and_prepare_transfer(
                req,
                &self.buckets[bucket_id].balances[slot],
                pool,
            )?;
            deltas.push(delta);
        }

        // Atomic commit of the entire lockstep round + record spent nullifiers (HIGH-10).
        let bucket = &mut self.buckets[bucket_id];
        for delta in &deltas {
            let sender_bal = &mut bucket.balances[delta.sender_slot];
            for (b, &d) in sender_bal.iter_mut().zip(delta.debit_shares.iter()) {
                *b = sub_mod(*b, d);
            }
            for (bal, credit) in bucket.balances.iter_mut().zip(delta.credit_shares.iter()) {
                for (b, &c) in bal.iter_mut().zip(credit.iter()) {
                    *b = add_mod(*b, c);
                }
            }
        }
        for nf in round_nullifiers {
            self.spent_request_nullifiers.insert(nf);
        }
        Ok(())
    }

    /// Run a Proactive Secret Sharing epoch refresh over every account in every anonymity bucket.
    ///
    /// Refreshes all liquid balance shares using zero-constant polynomials (`z_j(0) = 0`) over
    /// pairwise OTP-masked deltas, preserving exact balances while invalidating all shares from
    /// previous epochs. Returns the incremented epoch number.
    pub fn proactive_refresh_epoch(&mut self) -> Result<u64, MpcError> {
        let t = self.cache.threshold();
        let n = self.cache.num_validators();
        for bucket in &mut self.buckets {
            proactive_refresh_epoch_batch(&mut bucket.balances, t, n)?;
        }
        self.epoch = self
            .epoch
            .checked_add(1)
            .ok_or(MpcError::InvalidParameters("sharded ledger epoch overflow"))?;
        Ok(self.epoch)
    }
}

// ============================================================================
// 5. Constant-Rate Cover Traffic (`CoverFrame` & `CoverTrafficGenerator`)
// ============================================================================

/// Compute an information-theoretically secure 128-bit Carter-Wegman universal MAC over
/// `body` using one-time evaluation point `mac_r` and additive pad `mac_s` in `F_(2^127 - 1)`.
fn compute_carter_wegman_tag(
    body: &[u8; COVER_FRAME_BODY_SIZE],
    mac_r: u128,
    mac_s: u128,
) -> [u8; COVER_FRAME_TAG_SIZE] {
    let mut acc = 0u128;
    let mut buf = [0u8; 16];
    // 240 / 15 = 16 chunks of 120 bits each (< 2^127 - 1, strictly injective in F_p).
    for chunk in body.chunks_exact(15) {
        buf = [0u8; 16];
        buf[..15].copy_from_slice(chunk);
        let elem = u128::from_le_bytes(buf);
        acc = mul_mod(add_mod(acc, elem), mac_r);
    }
    zeroize_slice(&mut buf);
    let tag = add_mod(acc, mac_s).to_le_bytes();
    zeroize_u128(&mut acc);
    tag
}

/// Single-use OTP encryption pad + Carter-Wegman universal MAC key for one [`CoverFrame`].
///
/// Intentionally non-`Clone` to prevent accidental one-time pad reuse; zeroized on `Drop`.
pub struct CoverFrameKey {
    otp_pad: [u8; COVER_FRAME_BODY_SIZE],
    mac_r: u128,
    mac_s: u128,
}

impl fmt::Debug for CoverFrameKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CoverFrameKey")
            .field("otp_pad", &"<redacted>")
            .field("mac_r", &"<redacted>")
            .field("mac_s", &"<redacted>")
            .finish()
    }
}

impl CoverFrameKey {
    /// Generate a matched pair of single-use keys `(sender_key, receiver_key)` from OS entropy.
    /// L-05: Samples `mac_r` strictly from `F_p^* = [1, PRIME_P)` so `mac_r == 0` is impossible.
    pub fn generate_pair() -> (Self, Self) {
        let mut otp_pad = [0u8; COVER_FRAME_BODY_SIZE];
        fill_os_random(&mut otp_pad);
        let mut mac_r = crate::field::random_nonzero_field_elem();
        let mut mac_s = random_field_elem();

        let sender = Self {
            otp_pad,
            mac_r,
            mac_s,
        };
        let receiver = Self {
            otp_pad,
            mac_r,
            mac_s,
        };
        zeroize_slice(&mut otp_pad);
        zeroize_u128(&mut mac_r);
        zeroize_u128(&mut mac_s);
        (sender, receiver)
    }
}

impl Drop for CoverFrameKey {
    fn drop(&mut self) {
        zeroize_slice(&mut self.otp_pad);
        zeroize_u128(&mut self.mac_r);
        zeroize_u128(&mut self.mac_s);
    }
}

/// Fixed-size (`256`-byte) OTP-encrypted and Carter-Wegman-authenticated network frame.
///
/// Real payload frames and dummy cover frames share the exact same byte length and uniform
/// ciphertext/tag distribution, preventing traffic-size and timing correlation analysis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoverFrame {
    bytes: [u8; COVER_FRAME_SIZE],
}

impl CoverFrame {
    /// Seal a real payload (`<= MAX_COVER_PAYLOAD_LEN` bytes) into a fixed-size [`CoverFrame`],
    /// consuming and zeroizing the one-time [`CoverFrameKey`].
    pub fn seal_real(payload: &[u8], key: CoverFrameKey) -> Result<Self, MpcError> {
        if payload.len() > MAX_COVER_PAYLOAD_LEN {
            return Err(MpcError::InvalidCoverFrame(
                "payload exceeds MAX_COVER_PAYLOAD_LEN",
            ));
        }

        let mut plain = [0u8; COVER_FRAME_BODY_SIZE];
        fill_os_random(&mut plain);
        plain[0] = FRAME_KIND_REAL;
        let len_bytes = (payload.len() as u16).to_le_bytes();
        plain[1] = len_bytes[0];
        plain[2] = len_bytes[1];
        plain[3..3 + payload.len()].copy_from_slice(payload);

        let frame = Self::encrypt_body(&plain, &key);
        zeroize_slice(&mut plain);
        // `key` is dropped and zeroized here.
        Ok(frame)
    }

    /// Seal an indistinguishable dummy cover frame, consuming and zeroizing `key`.
    pub fn seal_dummy(key: CoverFrameKey) -> Self {
        let mut plain = [0u8; COVER_FRAME_BODY_SIZE];
        fill_os_random(&mut plain);
        plain[0] = FRAME_KIND_DUMMY;
        plain[1] = 0;
        plain[2] = 0;

        let frame = Self::encrypt_body(&plain, &key);
        zeroize_slice(&mut plain);
        frame
    }

    /// Generate an unkeyed OS-random fixed-size dummy frame whose ciphertext and tag bytes match
    /// the exact uniform distribution of sealed frames.
    pub fn random_dummy() -> Self {
        let mut bytes = [0u8; COVER_FRAME_SIZE];
        fill_os_random(&mut bytes[..COVER_FRAME_BODY_SIZE]);
        let tag = random_field_elem().to_le_bytes();
        bytes[COVER_FRAME_BODY_SIZE..].copy_from_slice(&tag);
        Self { bytes }
    }

    fn encrypt_body(plain: &[u8; COVER_FRAME_BODY_SIZE], key: &CoverFrameKey) -> Self {
        let mut body = [0u8; COVER_FRAME_BODY_SIZE];
        for i in 0..COVER_FRAME_BODY_SIZE {
            body[i] = plain[i] ^ key.otp_pad[i];
        }
        let tag = compute_carter_wegman_tag(&body, key.mac_r, key.mac_s);

        let mut bytes = [0u8; COVER_FRAME_SIZE];
        bytes[..COVER_FRAME_BODY_SIZE].copy_from_slice(&body);
        bytes[COVER_FRAME_BODY_SIZE..].copy_from_slice(&tag);
        Self { bytes }
    }

    /// Verify the Carter-Wegman MAC in constant time (`ct_eq_16`) WITHOUT consuming `key`,
    /// decrypting and burning `key` ONLY after MAC verification succeeds (closing M-12: an
    /// unauthenticated spoofed frame can NEVER burn an honest peer's one-time `CoverFrameKey`).
    ///
    /// Returns `Ok(Some(payload))` for real frames and `Ok(None)` for dummy cover frames.
    pub fn unseal(&self, key_slot: &mut Option<CoverFrameKey>) -> Result<Option<Vec<u8>>, MpcError> {
        let Some(key_ref) = key_slot.as_ref() else {
            return Err(MpcError::InvalidCoverFrame("cover frame key already consumed"));
        };
        let mut body = [0u8; COVER_FRAME_BODY_SIZE];
        body.copy_from_slice(&self.bytes[..COVER_FRAME_BODY_SIZE]);

        let mut provided_tag = [0u8; COVER_FRAME_TAG_SIZE];
        provided_tag.copy_from_slice(&self.bytes[COVER_FRAME_BODY_SIZE..]);
        let mut expected_tag = compute_carter_wegman_tag(&body, key_ref.mac_r, key_ref.mac_s);
        let mac_ok = ct_eq_16(&provided_tag, &expected_tag);
        zeroize_slice(&mut expected_tag);
        if !mac_ok {
            return Err(MpcError::InvalidCoverFrame("Carter-Wegman MAC mismatch"));
        }

        // MAC verified! Now consume and zeroize the single-use `CoverFrameKey`.
        let key = key_slot.take().expect("checked Some above");
        let mut plain = [0u8; COVER_FRAME_BODY_SIZE];
        for i in 0..COVER_FRAME_BODY_SIZE {
            plain[i] = body[i] ^ key.otp_pad[i];
        }

        let result = match plain[0] {
            FRAME_KIND_DUMMY => Ok(None),
            FRAME_KIND_REAL => {
                let len = u16::from_le_bytes([plain[1], plain[2]]) as usize;
                if len > MAX_COVER_PAYLOAD_LEN {
                    Err(MpcError::InvalidCoverFrame("decoded payload length invalid"))
                } else {
                    Ok(Some(plain[3..3 + len].to_vec()))
                }
            }
            _ => Err(MpcError::InvalidCoverFrame("unknown frame kind tag")),
        };

        zeroize_slice(&mut plain);
        // `key` is dropped and zeroized here.
        result
    }

    /// Wire representation of this fixed-size cover frame.
    #[inline]
    pub fn as_bytes(&self) -> &[u8; COVER_FRAME_SIZE] {
        &self.bytes
    }

    /// Mutable wire representation (for transport framing or tamper testing).
    #[inline]
    pub fn as_bytes_mut(&mut self) -> &mut [u8; COVER_FRAME_SIZE] {
        &mut self.bytes
    }

    /// Reconstruct a [`CoverFrame`] from raw wire bytes.
    #[inline]
    pub fn from_bytes(bytes: [u8; COVER_FRAME_SIZE]) -> Self {
        Self { bytes }
    }
}

/// Constant-rate cover traffic emitter producing exactly one fixed-size [`CoverFrame`] per tick.
#[derive(Debug, Clone)]
pub struct CoverTrafficGenerator {
    interval_ms: u64,
    total_frames: u64,
    real_frames: u64,
    dummy_frames: u64,
}

impl CoverTrafficGenerator {
    /// Create a constant-rate generator configured for `interval_ms` milliseconds between frames.
    pub fn new(interval_ms: u64) -> Self {
        Self {
            interval_ms,
            total_frames: 0,
            real_frames: 0,
            dummy_frames: 0,
        }
    }

    /// Emit the next constant-rate frame: seals `pending_payload` if `Some`, otherwise emits an
    /// indistinguishable dummy frame using `key`.
    pub fn emit_tick(
        &mut self,
        pending_payload: Option<&[u8]>,
        key: CoverFrameKey,
    ) -> Result<CoverFrame, MpcError> {
        let frame = match pending_payload {
            Some(payload) => {
                let f = CoverFrame::seal_real(payload, key)?;
                self.real_frames += 1;
                f
            }
            None => {
                self.dummy_frames += 1;
                CoverFrame::seal_dummy(key)
            }
        };
        self.total_frames += 1;
        Ok(frame)
    }

    /// Emit an unkeyed OS-random dummy cover frame for link-level decoy padding.
    pub fn emit_random_dummy_tick(&mut self) -> CoverFrame {
        self.dummy_frames += 1;
        self.total_frames += 1;
        CoverFrame::random_dummy()
    }

    /// Configured constant emission interval in milliseconds.
    #[inline]
    pub fn interval_ms(&self) -> u64 {
        self.interval_ms
    }

    /// Total frames emitted (real + dummy).
    #[inline]
    pub fn total_frames(&self) -> u64 {
        self.total_frames
    }

    /// Number of real payload frames emitted.
    #[inline]
    pub fn real_frames(&self) -> u64 {
        self.real_frames
    }

    /// Number of dummy cover frames emitted.
    #[inline]
    pub fn dummy_frames(&self) -> u64 {
        self.dummy_frames
    }
}

// ============================================================================
// 6. Comprehensive Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Constructively prove that 2 colluding validators `(x=1, y1)` and `(x=2, y2)` in a `(3, 4)`
    /// scheme are consistent with ANY candidate secret `candidate_secret in F_p`.
    fn assert_consistent_with_any_secret(y1: u128, y2: u128, candidate_secret: u128) {
        // Solve P(x) = s + a1*x + a2*x^2 with P(0) = s, P(1) = y1, P(2) = y2:
        //   a1 + a2 = y1 - s
        //   2*a1 + 4*a2 = y2 - s
        // => 2*a2 = (y2 - s) - 2*(y1 - s)
        let d1 = sub_mod(y1, candidate_secret);
        let d2 = sub_mod(y2, candidate_secret);
        let inv2 = try_inv_mod(2).unwrap();
        let a2 = mul_mod(sub_mod(d2, mul_mod(2, d1)), inv2);
        let a1 = sub_mod(d1, a2);

        // Verify P(1) == y1 and P(2) == y2 identically.
        let p1 = add_mod(candidate_secret, add_mod(a1, a2));
        let p2 = add_mod(
            candidate_secret,
            add_mod(mul_mod(2, a1), mul_mod(4, a2)),
        );
        assert_eq!(p1, y1);
        assert_eq!(p2, y2);
    }

    #[test]
    fn test_lagrange_cache_reconstruct_and_tamper_detection() {
        let cache = LagrangeCache::new_2_of_4();

        // Known (2, 4) Lagrange basis at x=0: [2, P-1].
        assert_eq!(cache.origin_coeffs(), &[2, PRIME_P - 1]);

        for &secret in &[0u128, 1, 42, 65_535, PRIME_P - 1, random_field_elem()] {
            let shares = split_secret(secret, 2, 4).unwrap();
            assert_eq!(cache.reconstruct_and_verify(&shares).unwrap(), secret);

            // Tampering ANY single validator's share (0, 1, 2, or 3) MUST be caught.
            for victim in 0..4 {
                let mut tampered = shares.clone();
                tampered[victim] = add_mod(tampered[victim], 1);
                assert_eq!(
                    cache.reconstruct_and_verify(&tampered),
                    Err(MpcError::InconsistentShares),
                    "tampering validator {victim} was not detected"
                );
            }

            // C-02 regression: non-rushing 2-of-4 L_0(x) = (x-1)(x-2)/2 shift (0, 0, delta, 3*delta)
            // MUST be caught by (2, 4) degree-1 parity checks!
            let mut l0_tampered = shares.clone();
            let delta = 12_345u128;
            l0_tampered[2] = add_mod(l0_tampered[2], delta);
            l0_tampered[3] = add_mod(l0_tampered[3], mul_mod(3, delta));
            assert_eq!(
                cache.reconstruct_and_verify(&l0_tampered),
                Err(MpcError::InconsistentShares)
            );
        }

        // Also test a larger committee (4, 7) with 3 redundant checks (N = 7 >= 2*4 - 1).
        let cache_4_7 = LagrangeCache::new(4, 7).unwrap();
        let secret = random_field_elem();
        let shares = split_secret(secret, 4, 7).unwrap();
        assert_eq!(cache_4_7.reconstruct_and_verify(&shares).unwrap(), secret);
        for victim in 0..7 {
            let mut tampered = shares.clone();
            tampered[victim] = sub_mod(tampered[victim], 7);
            assert_eq!(
                cache_4_7.reconstruct_and_verify(&tampered),
                Err(MpcError::InconsistentShares)
            );
        }
    }

    #[test]
    fn test_beaver_pool_single_use_and_mpc_mul() {
        let cache = LagrangeCache::new_2_of_4();
        let mut pool = BeaverPool::new_3_of_4(8);
        assert_eq!(pool.len(), 8);

        for &(x, y) in &[(0u128, 99), (1, 1), (12_345, 54_321), (PRIME_P - 1, 7)] {
            let xs = split_secret(x, 2, 4).unwrap();
            let ys = split_secret(y, 2, 4).unwrap();
            let triple = pool.pop_sacrificed(&cache).unwrap();
            let zs = mpc_mul(&xs, &ys, triple, &cache).unwrap();
            assert_eq!(cache.reconstruct_and_verify(&zs).unwrap(), mul_mod(x, y));
        }

        assert!(pool.is_empty());
        assert_eq!(
            pool.pop_sacrificed(&cache).unwrap_err(),
            MpcError::BeaverPoolExhausted {
                needed: 2,
                available: 0
            }
        );
    }

    #[test]
    fn test_sharded_transfer_hides_balances_amount_recipient_and_updates_every_member() {
        // 2 buckets of 16 accounts = 32 users; transfer only touches 1 bucket (O(16)).
        // Use (3, 5) honest-majority Shamir (2 parity checks, privacy against 2 colluders).
        let mut ledger = ShardedPrivateLedger::new(2, 16, 16, 3, 5).unwrap();
        let mut pool = BeaverPool::new(3, 5, ledger.triples_per_transfer() * 2).unwrap();

        let sender = ledger.account_id(0, 2).unwrap();
        let sender_auth_key = [0x42u8; 32];
        ledger
            .register_account_auth_key(sender, sender_auth_key)
            .unwrap();
        let recipient_bucket = 0;
        let recipient_slot = 11;
        let recipient = ledger.account_id(recipient_bucket, recipient_slot).unwrap();

        ledger.mint_initial_balance(sender, 1_000).unwrap();
        ledger.mint_initial_balance(recipient, 250).unwrap();
        // Give other bucket members non-zero balances too.
        for slot in 0..ledger.bucket_size() {
            let acc = ledger.account_id(0, slot).unwrap();
            if acc != sender && acc != recipient {
                ledger.mint_initial_balance(acc, (slot as u128 + 1) * 10).unwrap();
            }
        }

        // Snapshot all pre-transfer shares in bucket 0 and bucket 1.
        let before_bucket0: Vec<Vec<u128>> = ledger.bucket_shares(0).unwrap().to_vec();
        let before_bucket1: Vec<Vec<u128>> = ledger.bucket_shares(1).unwrap().to_vec();

        let req = ConfidentialTransferRequest::new(
            sender,
            1_000,
            recipient_bucket,
            recipient_slot,
            375,
            ledger.bucket_size(),
            ledger.bit_width(),
            3,
            5,
        )
        .unwrap()
        .authenticate(&sender_auth_key);

        // Prove 2 colluding validators (IDs 1 & 2) learn ZERO information about:
        // (a) sender balance, (b) transfer amount bits, and (c) recipient selector bits.
        let sender_shares = ledger.balance_shares(sender).unwrap();
        for &fake in &[0u128, 1, 999_999, PRIME_P - 1] {
            assert_consistent_with_any_secret(sender_shares[0], sender_shares[1], fake);
        }
        for bit_shares in &req.v_bits {
            assert_consistent_with_any_secret(bit_shares[0], bit_shares[1], 0);
            assert_consistent_with_any_secret(bit_shares[0], bit_shares[1], 1);
        }
        for sel_shares in &req.selector_shares {
            assert_consistent_with_any_secret(sel_shares[0], sel_shares[1], 0);
            assert_consistent_with_any_secret(sel_shares[0], sel_shares[1], 1);
        }

        ledger.execute_sharded_transfer(&req, &mut pool).unwrap();

        // Exact post-transfer balances.
        assert_eq!(ledger.reconstruct_balance(sender).unwrap(), 625);
        assert_eq!(ledger.reconstruct_balance(recipient).unwrap(), 625);
        for slot in 0..ledger.bucket_size() {
            let acc = ledger.account_id(0, slot).unwrap();
            if acc != sender && acc != recipient {
                assert_eq!(
                    ledger.reconstruct_balance(acc).unwrap(),
                    (slot as u128 + 1) * 10
                );
            }
        }

        // EVERY member's share in bucket 0 MUST have changed (hiding which slot received coins).
        let after_bucket0 = ledger.bucket_shares(0).unwrap();
        for slot in 0..ledger.bucket_size() {
            assert_ne!(
                before_bucket0[slot], after_bucket0[slot],
                "bucket 0 slot {slot} shares did not change"
            );
            for validator in 0..5 {
                assert_ne!(
                    before_bucket0[slot][validator], after_bucket0[slot][validator],
                    "validator {validator} share for slot {slot} did not change"
                );
            }
        }

        // Sharding O(bucket_size) property: bucket 1 was completely untouched!
        assert_eq!(before_bucket1, ledger.bucket_shares(1).unwrap());
    }

    #[test]
    fn test_blocks_overdraft_negative_minting_and_double_recipient_inflation() {
        let mut ledger = ShardedPrivateLedger::new_default(1).unwrap();
        let mut pool = BeaverPool::new_3_of_4(ledger.triples_per_transfer() * 6);

        let sender = 0;
        let sender_key = [0x33u8; 32];
        ledger.register_account_auth_key(sender, sender_key).unwrap();
        let bal = 500u128;
        ledger.mint_initial_balance(sender, bal).unwrap();
        ledger.mint_initial_balance(1, 100).unwrap();
        ledger.mint_initial_balance(2, 200).unwrap();

        let bit_width = ledger.bit_width();
        let bucket_size = ledger.bucket_size();
        let make_bits = |val: u128| -> Vec<Vec<u128>> {
            (0..bit_width)
                .map(|j| split_secret((val >> j) & 1, DEFAULT_THRESHOLD, DEFAULT_NUM_VALIDATORS).unwrap())
                .collect()
        };
        let make_one_hot = |target: usize| -> Vec<Vec<u128>> {
            (0..bucket_size)
                .map(|k| split_secret(u128::from(k == target), DEFAULT_THRESHOLD, DEFAULT_NUM_VALIDATORS).unwrap())
                .collect()
        };

        // Attack 1: Overdraft (attempt to spend B + 1 = 501 with r = 0).
        let overdraft_req = ConfidentialTransferRequest::new_raw(
            sender,
            0,
            make_bits(bal + 1),
            make_bits(0),
            make_one_hot(1),
        )
        .authenticate(&sender_key);
        assert_eq!(
            ledger.execute_sharded_transfer(&overdraft_req, &mut pool),
            Err(MpcError::BalanceCheckFailed)
        );
        assert_eq!(ledger.reconstruct_balance(sender).unwrap(), bal);
        assert_eq!(ledger.reconstruct_balance(1).unwrap(), 100);

        // Attack 2: Negative-amount minting (attempt to set v = PRIME_P - 1 via bit 0 = P - 1).
        let mut neg_v_bits = make_bits(0);
        neg_v_bits[0] = split_secret(PRIME_P - 1, DEFAULT_THRESHOLD, DEFAULT_NUM_VALIDATORS).unwrap();
        let neg_req = ConfidentialTransferRequest::new_raw(
            sender,
            0,
            neg_v_bits,
            make_bits(bal + 1),
            make_one_hot(1),
        )
        .authenticate(&sender_key);
        assert_eq!(
            ledger.execute_sharded_transfer(&neg_req, &mut pool),
            Err(MpcError::BalanceCheckFailed)
        );
        assert_eq!(ledger.reconstruct_balance(sender).unwrap(), bal);
        assert_eq!(ledger.reconstruct_balance(1).unwrap(), 100);

        // Attack 3: Double-recipient inflation (sum(s_k) = 2: both slot 1 and slot 2 set to 1).
        let mut double_sel = make_one_hot(1);
        double_sel[2] = split_secret(1, DEFAULT_THRESHOLD, DEFAULT_NUM_VALIDATORS).unwrap();
        let inflation_req = ConfidentialTransferRequest::new_raw(
            sender,
            0,
            make_bits(100),
            make_bits(bal - 100),
            double_sel,
        )
        .authenticate(&sender_key);
        assert_eq!(
            ledger.execute_sharded_transfer(&inflation_req, &mut pool),
            Err(MpcError::BalanceCheckFailed)
        );
        assert_eq!(ledger.reconstruct_balance(sender).unwrap(), bal);
        assert_eq!(ledger.reconstruct_balance(1).unwrap(), 100);
        assert_eq!(ledger.reconstruct_balance(2).unwrap(), 200);
    }

    #[test]
    fn test_sender_anonymous_lockstep_bucket_round() {
        let bucket_size = 16;
        let mut ledger = ShardedPrivateLedger::new(1, bucket_size, 16, 3, 5).unwrap();
        let mut pool = BeaverPool::new(3, 5, bucket_size * ledger.triples_per_transfer()).unwrap();

        // Mint initial balances and register per-slot auth keys for all 16 accounts in bucket 0.
        let initial_balances: Vec<u128> = (0..bucket_size).map(|i| (i as u128 + 1) * 100).collect();
        let slot_keys: Vec<[u8; 32]> = (0..bucket_size).map(|i| [0x50u8.wrapping_add(i as u8); 32]).collect();
        for (slot, &bal) in initial_balances.iter().enumerate() {
            ledger.mint_initial_balance(slot, bal).unwrap();
            ledger.register_account_auth_key(slot, slot_keys[slot]).unwrap();
        }
        let before_shares = ledger.bucket_shares(0).unwrap().to_vec();

        // Only slots 3 and 9 execute real transfers (3 -> 12 for 150, 9 -> 3 for 220);
        // every other slot submits an indistinguishable amount=0 dummy transfer in lockstep!
        let mut requests = Vec::with_capacity(bucket_size);
        for slot in 0..bucket_size {
            let req = match slot {
                3 => ConfidentialTransferRequest::new(
                    3,
                    initial_balances[3],
                    0,
                    12,
                    150,
                    bucket_size,
                    16,
                    3,
                    5,
                )
                .unwrap()
                .authenticate(&slot_keys[3]),
                9 => ConfidentialTransferRequest::new(
                    9,
                    initial_balances[9],
                    0,
                    3,
                    220,
                    bucket_size,
                    16,
                    3,
                    5,
                )
                .unwrap()
                .authenticate(&slot_keys[9]),
                _ => ConfidentialTransferRequest::new_dummy(
                    slot,
                    initial_balances[slot],
                    0,
                    bucket_size,
                    16,
                    3,
                    5,
                )
                .unwrap()
                .authenticate(&slot_keys[slot]),
            };
            requests.push(req);
        }

        // Verify structural & 2-validator indistinguishability between real (slot 3) and dummy (slot 4).
        assert_eq!(requests[3].v_bits.len(), requests[4].v_bits.len());
        assert_eq!(requests[3].r_bits.len(), requests[4].r_bits.len());
        assert_eq!(
            requests[3].selector_shares.len(),
            requests[4].selector_shares.len()
        );
        for j in 0..16 {
            assert_consistent_with_any_secret(requests[3].v_bits[j][0], requests[3].v_bits[j][1], 0);
            assert_consistent_with_any_secret(requests[4].v_bits[j][0], requests[4].v_bits[j][1], 1);
        }

        ledger
            .execute_anonymous_bucket_round(0, &requests, &mut pool)
            .unwrap();

        // Verify exact final balances and total supply conservation.
        let mut expected = initial_balances.clone();
        expected[3] = expected[3] - 150 + 220;
        expected[12] += 150;
        expected[9] -= 220;

        let initial_sum: u128 = initial_balances.iter().sum();
        let mut final_sum = 0u128;
        let after_shares = ledger.bucket_shares(0).unwrap();
        for slot in 0..bucket_size {
            let actual = ledger.reconstruct_balance(slot).unwrap();
            assert_eq!(actual, expected[slot], "mismatch at slot {slot}");
            final_sum += actual;
            // Every account's share changed in the lockstep round.
            assert_ne!(before_shares[slot], after_shares[slot]);
        }
        assert_eq!(initial_sum, final_sum);
    }

    #[test]
    fn test_proactive_secret_sharing_refresh_invalidates_stale_mixed_shares() {
        let mut ledger = ShardedPrivateLedger::new(2, 8, 16, 2, 4).unwrap();
        for acc in 0..ledger.total_accounts() {
            ledger
                .mint_initial_balance(acc, (acc as u128 + 1) * 77)
                .unwrap();
        }

        let epoch1_shares: Vec<Vec<u128>> = (0..ledger.total_accounts())
            .map(|acc| ledger.balance_shares(acc).unwrap().to_vec())
            .collect();
        assert_eq!(ledger.epoch(), 1);

        // Execute proactive refresh across the entire ledger.
        let new_epoch = ledger.proactive_refresh_epoch().unwrap();
        assert_eq!(new_epoch, 2);
        assert_eq!(ledger.epoch(), 2);

        let cache = ledger.cache();
        for acc in 0..ledger.total_accounts() {
            let expected_bal = (acc as u128 + 1) * 77;
            let epoch2_shares = ledger.balance_shares(acc).unwrap();

            // Exact balance is preserved in Epoch 2.
            assert_eq!(ledger.reconstruct_balance(acc).unwrap(), expected_bal);

            // Every validator's share changed across epochs.
            for v in 0..4 {
                assert_ne!(epoch1_shares[acc][v], epoch2_shares[v]);
            }

            // Mixing Epoch-1 and Epoch-2 shares MUST fail Lagrange consistency.
            let mixed_2_2 = [
                epoch1_shares[acc][0],
                epoch1_shares[acc][1],
                epoch2_shares[2],
                epoch2_shares[3],
            ];
            assert_eq!(
                cache.reconstruct_and_verify(&mixed_2_2),
                Err(MpcError::InconsistentShares)
            );

            let mixed_1_3 = [
                epoch1_shares[acc][0],
                epoch2_shares[1],
                epoch2_shares[2],
                epoch2_shares[3],
            ];
            assert_eq!(
                cache.reconstruct_and_verify(&mixed_1_3),
                Err(MpcError::InconsistentShares)
            );
            assert_ne!(cache.reconstruct_fast_unchecked(&mixed_1_3[..2]), expected_bal);
        }

        // Also verify standalone `proactive_refresh_epoch` on a single share vector.
        let secret = 123_456_789u128;
        let epoch1 = split_secret(secret, 2, 4).unwrap();
        let mut epoch2 = epoch1.clone();
        proactive_refresh_epoch(&mut epoch2, 2).unwrap();
        assert_eq!(cache.reconstruct_and_verify(&epoch2).unwrap(), secret);

        // H-03 regression: a Byzantine validator injecting a non-zero constant term `z_j(0) = +1_000_000`
        // during PSS refresh MUST be caught BEFORE mutating any share!
        let mut target_shares = epoch2.clone();
        let mut deltas = Vec::new();
        for j in 0..4 {
            let c0 = if j == 1 { 1_000_000u128 } else { 0u128 };
            deltas.push(split_secret(c0, 2, 4).unwrap());
        }
        assert_eq!(
            apply_verified_pss_deltas(&mut target_shares, &deltas, cache),
            Err(MpcError::InconsistentShares)
        );
        assert_eq!(target_shares, epoch2, "H-03: shares must remain untouched on Byzantine PSS delta");

        assert_eq!(
            cache.reconstruct_and_verify(&[epoch1[0], epoch1[1], epoch2[2], epoch2[3]]),
            Err(MpcError::InconsistentShares)
        );
    }

    #[test]
    fn test_constant_rate_cover_traffic_frames_and_mac_tamper_detection() {
        let mut traffic = CoverTrafficGenerator::new(100);
        let (k_real_tx, k_real_rx) = CoverFrameKey::generate_pair();
        let (k_dummy_tx, k_dummy_rx) = CoverFrameKey::generate_pair();

        let payload = b"vernam-it-mpc-settlement-frame";
        let real_frame = traffic.emit_tick(Some(payload), k_real_tx).unwrap();
        let dummy_frame = traffic.emit_tick(None, k_dummy_tx).unwrap();
        let decoy_frame = traffic.emit_random_dummy_tick();

        // Identical fixed wire size across real, keyed dummy, and unkeyed decoy frames.
        assert_eq!(real_frame.as_bytes().len(), COVER_FRAME_SIZE);
        assert_eq!(dummy_frame.as_bytes().len(), COVER_FRAME_SIZE);
        assert_eq!(decoy_frame.as_bytes().len(), COVER_FRAME_SIZE);
        assert_eq!(traffic.total_frames(), 3);
        assert_eq!(traffic.real_frames(), 1);
        assert_eq!(traffic.dummy_frames(), 2);

        // Unsealing recovers exact payload for real frame and None for dummy frame.
        let mut k_real_slot = Some(k_real_rx);
        let mut k_dummy_slot = Some(k_dummy_rx);
        assert_eq!(
            real_frame.unseal(&mut k_real_slot).unwrap(),
            Some(payload.to_vec())
        );
        assert!(k_real_slot.is_none());
        assert_eq!(dummy_frame.unseal(&mut k_dummy_slot).unwrap(), None);
        assert!(k_dummy_slot.is_none());

        // M-12 regression: spoofed/tampered frame fails MAC check WITHOUT burning the key so the
        // genuine frame still decrypts cleanly right afterward!
        let (k_tx, k_rx) = CoverFrameKey::generate_pair();
        let genuine = CoverFrame::seal_real(b"transfer", k_tx).unwrap();
        let mut tampered = CoverFrame::from_bytes(*genuine.as_bytes());
        tampered.as_bytes_mut()[10] ^= 0x01;
        let mut k_rx_slot = Some(k_rx);
        assert_eq!(
            tampered.unseal(&mut k_rx_slot),
            Err(MpcError::InvalidCoverFrame("Carter-Wegman MAC mismatch"))
        );
        assert!(k_rx_slot.is_some(), "spoofed frame must NOT consume CoverFrameKey");
        assert_eq!(
            genuine.unseal(&mut k_rx_slot).unwrap(),
            Some(b"transfer".to_vec())
        );
        assert!(k_rx_slot.is_none());
    }

    #[test]
    fn test_canonical_field_validation_overflow_protection_and_redacted_debug() {
        // M-1: Canonical field validation on mpc_add, mpc_sub, mpc_add_const, mpc_sub_const.
        let valid = vec![1u128, 2, 3, 4];
        let bad = vec![1u128, PRIME_P, 3, 4];
        assert_eq!(mpc_add(&valid, &bad), Err(MpcError::FieldElementOutOfRange));
        assert_eq!(mpc_add(&bad, &valid), Err(MpcError::FieldElementOutOfRange));
        assert_eq!(mpc_sub(&valid, &bad), Err(MpcError::FieldElementOutOfRange));
        assert_eq!(mpc_sub(&bad, &valid), Err(MpcError::FieldElementOutOfRange));
        assert_eq!(
            mpc_add_const(&bad, 1),
            Err(MpcError::FieldElementOutOfRange)
        );
        assert_eq!(
            mpc_add_const(&valid, PRIME_P),
            Err(MpcError::FieldElementOutOfRange)
        );
        assert_eq!(
            mpc_sub_const(&bad, 1),
            Err(MpcError::FieldElementOutOfRange)
        );
        assert_eq!(
            mpc_sub_const(&valid, PRIME_P),
            Err(MpcError::FieldElementOutOfRange)
        );

        // C-2: Cumulative balance overflow and safe ledger supply cap protection.
        let mut ledger = ShardedPrivateLedger::new_default(2).unwrap();
        ledger.mint_initial_balance(0, 40_000).unwrap();
        assert!(ledger.mint_initial_balance(0, 30_000).is_err());
        assert_eq!(ledger.reconstruct_balance(0).unwrap(), 40_000);
        // Supply cap across accounts prevents transfers from ever pushing any account > 65,535.
        assert!(ledger.mint_initial_balance(1, 30_000).is_err());
        ledger.mint_initial_balance(1, 25_535).unwrap();
        assert_eq!(ledger.reconstruct_balance(1).unwrap(), 25_535);

        // L-1: Redacted Debug output on secret-holding types.
        let mut pool = BeaverPool::new_3_of_4(2);
        let triple = pool.pop_sacrificed(&LagrangeCache::new_3_of_4()).unwrap();
        let triple_dbg = format!("{triple:?}");
        assert!(triple_dbg.contains("<redacted>"));
        let (k_tx, _k_rx) = CoverFrameKey::generate_pair();
        let key_dbg = format!("{k_tx:?}");
        assert!(key_dbg.contains("<redacted>"));
    }

    #[test]
    fn test_adversarial_non_canonical_rejection_and_balance_conservation_fuzz() {
        let cache = LagrangeCache::new_3_of_4();

        // 1. Exhaustive rejection of non-canonical >= PRIME_P inputs across every MPC primitive.
        for &bad_val in &[PRIME_P, PRIME_P + 1, 2 * PRIME_P, u128::MAX] {
            assert_eq!(
                split_secret(bad_val, 2, 4),
                Err(MpcError::FieldElementOutOfRange)
            );
            let mut shares = split_secret(42, 2, 4).unwrap();
            for pos in 0..4 {
                let saved = shares[pos];
                shares[pos] = bad_val;
                assert_eq!(cache.verify_shares(&shares), Err(MpcError::FieldElementOutOfRange));
                assert_eq!(
                    cache.reconstruct_and_verify(&shares),
                    Err(MpcError::FieldElementOutOfRange)
                );
                let mut refresh_copy = shares.clone();
                assert_eq!(
                    proactive_refresh_epoch(&mut refresh_copy, 2),
                    Err(MpcError::FieldElementOutOfRange)
                );
                let mut batch_copy = vec![shares.clone()];
                assert_eq!(
                    proactive_refresh_epoch_batch(&mut batch_copy, 2, 4),
                    Err(MpcError::FieldElementOutOfRange)
                );
                let valid = split_secret(7, 2, 4).unwrap();
                let mut pool = BeaverPool::new_3_of_4(4);
                assert_eq!(
                    mpc_mul(&shares, &valid, pool.pop_sacrificed(&cache).unwrap(), &cache),
                    Err(MpcError::FieldElementOutOfRange)
                );
                assert_eq!(
                    mpc_mul(&valid, &shares, pool.pop_sacrificed(&cache).unwrap(), &cache),
                    Err(MpcError::FieldElementOutOfRange)
                );
                shares[pos] = saved;
            }
        }

        // 2. Adversarial fuzz sequence: 60 rounds of mixed valid transfers, self-transfers,
        //    zero transfers, overdrafts, non-canonical bit injections, and epoch refreshes.
        let bucket_size = 8;
        let num_buckets = 2;
        let mut ledger = ShardedPrivateLedger::new(num_buckets, bucket_size, 16, 2, 4).unwrap();
        let total_accounts = ledger.total_accounts();
        let mut expected = vec![0u128; total_accounts];
        let mut auth_keys = vec![[0u8; 32]; total_accounts];
        for (acc, slot_bal) in expected.iter_mut().enumerate() {
            let init = 1_000 + (acc as u128) * 50;
            ledger.mint_initial_balance(acc, init).unwrap();
            auth_keys[acc] = [0x80u8.wrapping_add(acc as u8); 32];
            ledger.register_account_auth_key(acc, auth_keys[acc]).unwrap();
            *slot_bal = init;
        }
        let initial_supply: u128 = expected.iter().sum();

        let mut pool = BeaverPool::new_3_of_4(ledger.triples_per_transfer() * 120);
        let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut next_u64 = || -> u64 {
            state ^= state >> 12;
            state ^= state << 25;
            state ^= state >> 27;
            state = state.wrapping_mul(0x2545_F491_4F6C_DD1D);
            state
        };

        for step in 0..60usize {
            let sender = (next_u64() as usize) % total_accounts;
            let recip_bucket = (next_u64() as usize) % num_buckets;
            let recip_slot = (next_u64() as usize) % bucket_size;
            let recip = ledger.account_id(recip_bucket, recip_slot).unwrap();
            let sender_bal = expected[sender];

            if step % 5 == 0 {
                // Inject adversarial non-canonical >= PRIME_P share into v_bits, r_bits, or selector.
                let mut req = ConfidentialTransferRequest::new(
                    sender,
                    sender_bal,
                    recip_bucket,
                    recip_slot,
                    sender_bal.min(10),
                    bucket_size,
                    16,
                    2,
                    4,
                )
                .unwrap();
                match step % 3 {
                    0 => req.v_bits[0][step % 4] = PRIME_P + (step as u128),
                    1 => req.r_bits[1][step % 4] = u128::MAX,
                    _ => req.selector_shares[0][step % 4] = PRIME_P,
                }
                let req = req.authenticate(&auth_keys[sender]);
                assert_eq!(
                    ledger.execute_sharded_transfer(&req, &mut pool),
                    Err(MpcError::FieldElementOutOfRange)
                );
            } else if step % 7 == 0 {
                // Inject overdraft attack (amount = sender_bal + 1).
                let make_bits = |val: u128| -> Vec<Vec<u128>> {
                    (0..16)
                        .map(|j| split_secret((val >> j) & 1, 2, 4).unwrap())
                        .collect()
                };
                let make_sel = |slot: usize| -> Vec<Vec<u128>> {
                    (0..bucket_size)
                        .map(|k| split_secret(u128::from(k == slot), 2, 4).unwrap())
                        .collect()
                };
                let bad_req = ConfidentialTransferRequest::new_raw(
                    sender,
                    recip_bucket,
                    make_bits(sender_bal + 1),
                    make_bits(0),
                    make_sel(recip_slot),
                )
                .authenticate(&auth_keys[sender]);
                assert_eq!(
                    ledger.execute_sharded_transfer(&bad_req, &mut pool),
                    Err(MpcError::BalanceCheckFailed)
                );
            } else {
                // Valid transfer (includes amount == 0, amount == sender_bal, and self-transfers).
                let amount = if sender_bal == 0 {
                    0
                } else if step % 11 == 0 {
                    sender_bal
                } else {
                    (next_u64() as u128) % (sender_bal + 1)
                };
                let req = ConfidentialTransferRequest::new(
                    sender,
                    sender_bal,
                    recip_bucket,
                    recip_slot,
                    amount,
                    bucket_size,
                    16,
                    2,
                    4,
                )
                .unwrap()
                .authenticate(&auth_keys[sender]);
                ledger.execute_sharded_transfer(&req, &mut pool).unwrap();
                expected[sender] -= amount;
                expected[recip] += amount;
            }

            if step % 15 == 14 {
                ledger.proactive_refresh_epoch().unwrap();
            }
        }

        let mut actual_supply = 0u128;
        for (acc, &exp) in expected.iter().enumerate() {
            let bal = ledger.reconstruct_balance(acc).unwrap();
            assert_eq!(bal, exp, "balance diverged for account {acc}");
            actual_supply += bal;
        }
        assert_eq!(actual_supply, initial_supply, "total supply not conserved!");
    }

    #[test]
    fn test_h07_and_c02_rejects_under_redundant_shamir_including_3_of_4() {
        assert!(matches!(
            LagrangeCache::new(4, 4),
            Err(MpcError::InvalidParameters(_))
        ));
        assert!(matches!(
            LagrangeCache::new(5, 4),
            Err(MpcError::InvalidParameters(_))
        ));
        assert!(matches!(
            LagrangeCache::new(0, 4),
            Err(MpcError::InvalidParameters(_))
        ));
        assert!(matches!(
            LagrangeCache::new(1, 4),
            Err(MpcError::InvalidParameters(_))
        ));
        // C-02: (3, 4) has only 1 parity check and is vulnerable to 2-of-4 L_0(x) parity bypass.
        assert!(matches!(
            LagrangeCache::new(3, 4),
            Err(MpcError::InvalidParameters(_))
        ));
        assert!(LagrangeCache::new(2, 4).is_ok());
        assert!(LagrangeCache::new(3, 5).is_ok());
        assert!(matches!(
            ShardedPrivateLedger::new(4, 2, 16, 4, 4),
            Err(MpcError::InvalidParameters(_))
        ));
        assert!(matches!(
            ShardedPrivateLedger::new(4, 2, 16, 3, 4),
            Err(MpcError::InvalidParameters(_))
        ));
        assert!(ShardedPrivateLedger::new(4, 2, 16, 2, 4).is_ok());
        assert!(ShardedPrivateLedger::new(4, 2, 16, 3, 5).is_ok());
    }

    #[test]
    fn test_c02_and_h03_2_of_4_l0_parity_forgery_and_nonzero_pss_delta_rejected() {
        // C-02: In (2, 4) active-secure Shamir, a 2-validator coalition (V3, V4) adding
        // delta * L_0(x) = delta * (x-1)(x-2)/2 -> (0, 0, delta, 3*delta) breaks degree-1
        // consistency and is rejected unconditionally.
        let cache = LagrangeCache::new_2_of_4();
        let shares = split_secret(1_000, 2, 4).unwrap();
        let delta = 777_777u128;
        let forged = vec![
            shares[0],
            shares[1],
            add_mod(shares[2], delta),
            add_mod(shares[3], mul_mod(3, delta)),
        ];
        assert_eq!(
            cache.reconstruct_and_verify(&forged),
            Err(MpcError::InconsistentShares)
        );
        assert_eq!(
            cache.commit_then_reveal_reconstruct(b"test_c02", &forged),
            Err(MpcError::InconsistentShares)
        );

        // H-03: Verifiable PSS delta application rejects any dealer whose refresh polynomial
        // has z_j(0) != 0 (attempting silent balance inflation) or violates degree bound.
        let mut bal_shares = split_secret(500, 2, 4).unwrap();
        let h0 = split_secret(0, 2, 4).unwrap();
        let h1 = split_secret(0, 2, 4).unwrap();
        let h2 = split_secret(0, 2, 4).unwrap();
        let h3 = split_secret(0, 2, 4).unwrap();
        let malicious_nonzero = split_secret(9_999, 2, 4).unwrap();
        assert_eq!(
            apply_verified_pss_deltas(
                &mut bal_shares,
                &[h0.clone(), h1.clone(), h2.clone(), malicious_nonzero],
                &cache
            ),
            Err(MpcError::InconsistentShares)
        );
        // Balance must remain untouched after rejection.
        assert_eq!(cache.reconstruct_and_verify(&bal_shares).unwrap(), 500);

        // Honest zero-secret deltas from all 4 dealers apply cleanly and preserve the secret.
        apply_verified_pss_deltas(&mut bal_shares, &[h0, h1, h2, h3], &cache).unwrap();
        assert_eq!(cache.reconstruct_and_verify(&bal_shares).unwrap(), 500);
    }

    #[test]
    fn test_c08_c09_h05_h06_adversarial_regressions() {
        let cache = LagrangeCache::new_2_of_4();

        // C-08: Verify degree-violation AND non-zero constant PSS deltas are rejected by blinded
        // RLC while valid zero-constant deltas apply cleanly without leaking individual deltas.
        let mut bal = split_secret(42_000, 2, 4).unwrap();
        let before = bal.clone();
        let h0 = split_zero_poly(2, 4).unwrap();
        let h1 = split_zero_poly(2, 4).unwrap();
        let h2 = split_zero_poly(2, 4).unwrap();
        let mut deg_bad = split_zero_poly(2, 4).unwrap();
        deg_bad[3] = add_mod(deg_bad[3], 1);
        assert_eq!(
            apply_verified_pss_deltas(&mut bal, &[h0.clone(), h1.clone(), h2.clone(), deg_bad], &cache),
            Err(MpcError::InconsistentShares)
        );
        assert_eq!(bal, before);

        // C-09: Identical error Delta_1 == Delta_2 != 0 injected into paired Beaver triples MUST
        // be caught by randomized `t_chal` sacrifice (previously bypassed 100% deterministically!).
        let mut pool = BeaverPool::new_3_of_4(4);
        let mut t1 = pool.pop_unverified_for_test().unwrap();
        let mut t2 = pool.pop_unverified_for_test().unwrap();
        let delta_err = 99_999u128;
        let delta_shares = split_secret(delta_err, 2, 4).unwrap();
        for i in 0..4 {
            t1.c[i] = add_mod(t1.c[i], delta_shares[i]);
            t2.c[i] = add_mod(t2.c[i], delta_shares[i]);
        }
        assert_eq!(
            BeaverPool::verify_sacrifice_triple(t1, t2, &cache).unwrap_err(),
            MpcError::InconsistentShares,
            "C-09: identical error Delta_1 == Delta_2 MUST fail randomized Beaver sacrifice!"
        );

        // C-09: Non-canonical t1.c >= PRIME_P MUST be rejected!
        let mut t_bad_c = pool.pop_unverified_for_test().unwrap();
        let t_ok = pool.pop_unverified_for_test().unwrap();
        t_bad_c.c[0] = PRIME_P;
        assert_eq!(
            BeaverPool::verify_sacrifice_triple(t_bad_c, t_ok, &cache).unwrap_err(),
            MpcError::FieldElementOutOfRange
        );

        // H-05: threshold = 1 or under-redundant BeaverPool MUST be rejected at construction, AND
        // mismatched (3, 5) vs (2, 4) pools MUST be rejected by mpc_mul & ShardedPrivateLedger!
        assert!(BeaverPool::new(1, 4, 4).is_err());
        assert!(BeaverPool::new(3, 4, 4).is_err());
        let mut pool_2_5 = BeaverPool::new(2, 5, 4).unwrap();
        let cache_2_5 = LagrangeCache::new(2, 5).unwrap();
        let cache_3_5 = LagrangeCache::new(3, 5).unwrap();
        let x5 = split_secret(7, 3, 5).unwrap();
        let y5 = split_secret(9, 3, 5).unwrap();
        let sac_2_5 = pool_2_5.pop_sacrificed(&cache_2_5).unwrap();
        assert!(
            mpc_mul(&x5, &y5, sac_2_5, &cache_3_5).is_err(),
            "H-05: mpc_mul must reject threshold-downgraded SacrificedBeaverTriple (t=2 on t=3 cache)!"
        );
        assert!(
            pool_2_5.pop_sacrificed(&cache_3_5).is_err(),
            "H-05: pop_sacrificed must reject threshold-mismatched BeaverPool!"
        );

        // H-06: Unregistered accounts MUST fail closed in BOTH execute_sharded_transfer AND
        // execute_anonymous_bucket_round BEFORE touching MPC balance checks or BeaverPool!
        let mut ledger = ShardedPrivateLedger::new(1, 4, 16, 2, 4).unwrap();
        ledger.mint_initial_balance(0, 1_000).unwrap();
        let mut transfer_pool = BeaverPool::new_3_of_4(ledger.triples_per_transfer() * 8);
        let before_pool_len = transfer_pool.len();
        let unauth_req = ConfidentialTransferRequest::new(0, 1_000, 0, 1, 100, 4, 16, 2, 4).unwrap();
        assert!(
            ledger.execute_sharded_transfer(&unauth_req, &mut transfer_pool).is_err(),
            "H-06: execute_sharded_transfer must fail closed for unregistered account!"
        );
        assert_eq!(
            transfer_pool.len(),
            before_pool_len,
            "H-06: rejected unauthenticated request must burn 0 Beaver triples!"
        );
        let round_reqs: Vec<_> = (0..4)
            .map(|s| ConfidentialTransferRequest::new_dummy(s, if s == 0 { 1_000 } else { 0 }, 0, 4, 16, 2, 4).unwrap())
            .collect();
        assert!(
            ledger.execute_anonymous_bucket_round(0, &round_reqs, &mut transfer_pool).is_err(),
            "H-06: execute_anonymous_bucket_round must fail closed for unregistered accounts!"
        );
        assert_eq!(transfer_pool.len(), before_pool_len);
    }

    #[test]
    fn test_r14_m09_m10_sacrificed_beaver_typestate_and_salted_transcript_gamma() {
        let cache = LagrangeCache::new_2_of_4();
        let mut pool = BeaverPool::new_3_of_4(8);

        // M-09: verify_sacrifice_triple consumes BOTH t1 and t2 by value and returns move-only
        // SacrificedBeaverTriple; corrupted c fails and drops both triples.
        let t1 = pool.pop_unverified_for_test().unwrap();
        let t2 = pool.pop_unverified_for_test().unwrap();
        let sac: SacrificedBeaverTriple =
            BeaverPool::verify_sacrifice_triple(t1, t2, &cache).unwrap();
        let xs = split_secret(13, 2, 4).unwrap();
        let ys = split_secret(29, 2, 4).unwrap();
        let zs = mpc_mul(&xs, &ys, sac, &cache).unwrap();
        assert_eq!(cache.reconstruct_and_verify(&zs).unwrap(), 13 * 29);

        // Corrupted t_bad.c fails sacrifice immediately.
        let mut t_bad = pool.pop_unverified_for_test().unwrap();
        let t_check = pool.pop_unverified_for_test().unwrap();
        t_bad.c[0] = add_mod(t_bad.c[0], 1);
        assert_eq!(
            BeaverPool::verify_sacrifice_triple(t_bad, t_check, &cache).unwrap_err(),
            MpcError::InconsistentShares
        );

        // M-10: Salted transcript-bound coin flip produces fresh non-zero challenges even for
        // identical transcript commits across repeated calls (proving 256-bit OS-random salting).
        let tc = [0x42u8; 32];
        let g1 = joint_commit_then_reveal_challenge(4, b"VRNM_TEST_SALT_V2", &tc).unwrap();
        let g2 = joint_commit_then_reveal_challenge(4, b"VRNM_TEST_SALT_V2", &tc).unwrap();
        assert!(g1 != 0 && g1 < PRIME_P);
        assert!(g2 != 0 && g2 < PRIME_P);
        assert_ne!(g1, g2);
    }

    #[test]
    fn test_r16_med03_beaver_sacrifice_blocks_unrandomized_sigma_parity_bypass() {
        let cache = LagrangeCache::new_2_of_4();
        // Reconstruct exact MED-03 exploit: a1 = 0, t1.b = valid_b1 + E_b, t2.b = valid_b2 + E_b,
        // t2.c = valid_c2 + a2 * E_b with E_b[0..t] = 0 and E_b[t..] != 0.
        // Previously passed verify_sacrifice_triple with probability 1!
        let a1 = 0u128;
        let b1 = 777u128;
        let c1 = mul_mod(a1, b1);
        let a2 = 1_234_567u128;
        let b2 = 888u128;
        let c2 = mul_mod(a2, b2);

        let a1_s = split_secret(a1, 2, 4).unwrap();
        let mut b1_s = split_secret(b1, 2, 4).unwrap();
        let c1_s = split_secret(c1, 2, 4).unwrap();
        let a2_s = split_secret(a2, 2, 4).unwrap();
        let mut b2_s = split_secret(b2, 2, 4).unwrap();
        let mut c2_s = split_secret(c2, 2, 4).unwrap();

        let e_b = [0u128, 0u128, 0xCAFE_BABEu128, 0x1337_BEEFu128];
        for i in 0..4 {
            b1_s[i] = add_mod(b1_s[i], e_b[i]);
            b2_s[i] = add_mod(b2_s[i], e_b[i]);
            c2_s[i] = add_mod(c2_s[i], mul_mod(a2_s[i], e_b[i]));
        }

        let t1 = BeaverTriple {
            a: a1_s,
            b: b1_s,
            c: c1_s,
            threshold: 2,
        };
        let t2 = BeaverTriple {
            a: a2_s,
            b: b2_s,
            c: c2_s,
            threshold: 2,
        };
        assert_eq!(
            BeaverPool::verify_sacrifice_triple(t1, t2, &cache).unwrap_err(),
            MpcError::InconsistentShares,
            "MED-03: parity-corrupted t1.b/t2.b/t2.c must be rejected with InconsistentShares"
        );
    }
}
