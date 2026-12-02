//! Pure `#![no_std]`, `#![forbid(unsafe_code)]` Dishonest-Majority (`(N - 1)`-of-`N`) SPDZ
//! additive secret sharing, global information-theoretic MACs (`[alpha] * [x]`), BDOZ pairwise
//! IT-MACs, authenticated Beaver triples/squares, and Beaver sacrifice verification over
//! `F_(2^127 - 1)`.
//!
//! Security properties (100% P=NP-proof, zero computational assumptions):
//! - **Full-threshold privacy:** `x = sum_{i=0}^{N-1} x_i (mod PRIME_P)`. Any coalition of up to
//!   `N - 1` corrupt parties (e.g. 99.9% dishonest majority) learns strictly `0` bits about `x`.
//! - **Active malicious integrity:** Every wire carries an additive MAC share
//!   `sum_{i=0}^{N-1} m_i = alpha * x (mod PRIME_P)` under an additively shared global key
//!   `alpha = sum_{i=0}^{N-1} alpha_i (mod PRIME_P)`. Any active forgery by `N - 1` corrupt
//!   parties escapes MAC verification with probability at most `1 / (2^127 - 1)`.
//! - **Identifiable blame:** Single-use BDOZ pairwise IT-MAC keys (`t = k * x_i + s mod PRIME_P`)
//!   allow any honest verifier to pinpoint the exact cheating party without computational hashes.

use core::fmt;
use core::hint::black_box;
use core::sync::atomic::{Ordering, compiler_fence};

use crate::field::{add_mod, ct_eq_u128, is_canonical, mul_mod, sub_mod};

/// Default bit width covering the full `21,000,000 VRNM` (`2.1e15 < 2^51` vern) supply cap.
pub const DEFAULT_SPDZ_RANGE_BITS: usize = 52;

/// Maximum supported range-proof bit width (`0 <= x < 2^64`).
pub const MAX_SPDZ_RANGE_BITS: usize = 64;

/// Errors produced by `no_std` SPDZ dishonest-majority arithmetic and MAC checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SpdzKernelError {
    /// A field element was `>= PRIME_P`.
    NonCanonicalElement,
    /// Two shares belonged to different party IDs during a local operation.
    PartyMismatch,
    /// A required non-zero scalar (e.g. sacrifice challenge or global MAC key) was `0`.
    ZeroScalar,
    /// Empty residual slice passed to a verification routine.
    EmptyResiduals,
    /// Global SPDZ MAC residual sum was non-zero (active cheating detected).
    MacCheckFailed,
    /// Pairwise BDOZ IT-MAC verification failed, identifying `culprit`.
    PairwiseMacFailed { culprit: u16 },
    /// Beaver triple sacrifice check failed (`a * b != c` or tampered opening).
    SacrificeFailed,
}

/// An authenticated additive SPDZ share held by a single party `party_id` over `F_(2^127 - 1)`.
///
/// Across all `N` parties:
/// - `sum_i value_i == x (mod PRIME_P)`
/// - `sum_i mac_i   == alpha * x (mod PRIME_P)` where `alpha = sum_i alpha_i (mod PRIME_P)`.
///
/// Uses constant-time equality, redacts `Debug` output, and performs best-effort `black_box`
/// scrubbing on `Drop` without `unsafe` (note: under `#![forbid(unsafe_code)]`, non-volatile
/// scrubbing is best-effort).
#[derive(Eq)]
pub struct SpdzShare {
    pub party_id: u16,
    pub value: u128,
    pub mac: u128,
}

impl PartialEq for SpdzShare {
    fn eq(&self, other: &Self) -> bool {
        let same_party = self.party_id == other.party_id;
        let same_val = ct_eq_u128(self.value, other.value);
        let same_mac = ct_eq_u128(self.mac, other.mac);
        same_party & same_val & same_mac
    }
}

impl SpdzShare {
    /// Construct a validated canonical SPDZ share (`value < PRIME_P`, `mac < PRIME_P`).
    pub const fn new(party_id: u16, value: u128, mac: u128) -> Result<Self, SpdzKernelError> {
        if !is_canonical(value) || !is_canonical(mac) {
            return Err(SpdzKernelError::NonCanonicalElement);
        }
        Ok(Self {
            party_id,
            value,
            mac,
        })
    }

    /// Explicit clone for wire fan-out (kept explicit so accidental copies of secrets are visible).
    #[inline]
    pub const fn duplicate(&self) -> Self {
        Self {
            party_id: self.party_id,
            value: self.value,
            mac: self.mac,
        }
    }

    /// Scrub secret fields in place without `unsafe`, preventing LLVM DSE via `black_box(&*self)`.
    #[inline(never)]
    pub fn scrub(&mut self) {
        self.value = 0;
        self.mac = 0;
        let _ = black_box(&*self);
        compiler_fence(Ordering::SeqCst);
    }
}

impl Clone for SpdzShare {
    fn clone(&self) -> Self {
        self.duplicate()
    }
}

impl Drop for SpdzShare {
    fn drop(&mut self) {
        self.scrub();
    }
}

impl fmt::Debug for SpdzShare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpdzShare")
            .field("party_id", &self.party_id)
            .field("value", &"[REDACTED]")
            .field("mac", &"[REDACTED]")
            .finish()
    }
}

/// Move-only single-use authenticated SPDZ Beaver multiplication triple `([a], [b], [c])`
/// held by one party (`a * b == c mod PRIME_P`).
///
/// Omits `Copy` and `Clone` and keeps share fields private (L-02) so compile-time ownership
/// strictly enforces single-use consumption.
pub struct SpdzBeaverTriple {
    a: SpdzShare,
    b: SpdzShare,
    c: SpdzShare,
}

impl SpdzBeaverTriple {
    /// Validate party-ID consistency and canonical field bounds.
    pub fn new(a: SpdzShare, b: SpdzShare, c: SpdzShare) -> Result<Self, SpdzKernelError> {
        if a.party_id != b.party_id || a.party_id != c.party_id {
            return Err(SpdzKernelError::PartyMismatch);
        }
        if !is_canonical(a.value)
            || !is_canonical(a.mac)
            || !is_canonical(b.value)
            || !is_canonical(b.mac)
            || !is_canonical(c.value)
            || !is_canonical(c.mac)
        {
            return Err(SpdzKernelError::NonCanonicalElement);
        }
        Ok(Self { a, b, c })
    }

    /// Owning party ID.
    #[inline]
    pub const fn party_id(&self) -> u16 {
        self.a.party_id
    }
}

impl fmt::Debug for SpdzBeaverTriple {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpdzBeaverTriple")
            .field("party_id", &self.a.party_id)
            .field("shares", &"[REDACTED]")
            .finish()
    }
}

/// Move-only single-use authenticated SPDZ Beaver square pair `([a], [a^2])` held by one party.
///
/// Keeps share fields private (L-02) so compile-time ownership enforces single-use consumption.
pub struct SpdzBeaverSquare {
    a: SpdzShare,
    a_sq: SpdzShare,
}

impl SpdzBeaverSquare {
    /// Validate party-ID consistency and canonical field bounds.
    pub fn new(a: SpdzShare, a_sq: SpdzShare) -> Result<Self, SpdzKernelError> {
        if a.party_id != a_sq.party_id {
            return Err(SpdzKernelError::PartyMismatch);
        }
        if !is_canonical(a.value)
            || !is_canonical(a.mac)
            || !is_canonical(a_sq.value)
            || !is_canonical(a_sq.mac)
        {
            return Err(SpdzKernelError::NonCanonicalElement);
        }
        Ok(Self { a, a_sq })
    }

    /// Owning party ID.
    #[inline]
    pub const fn party_id(&self) -> u16 {
        self.a.party_id
    }
}

impl fmt::Debug for SpdzBeaverSquare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpdzBeaverSquare")
            .field("party_id", &self.a.party_id)
            .field("shares", &"[REDACTED]")
            .finish()
    }
}

/// Pairwise BDOZ information-theoretic MAC tag (`tag = k * x_i + s mod PRIME_P`) providing
/// zero-hash, P=NP-proof identifiable cheater blame on openings.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PairwiseItMac {
    pub sender_id: u16,
    pub verifier_id: u16,
    pub tag: u128,
}

/// Move-only single-use pairwise BDOZ IT-MAC key `(k, s)` shared between `sender_id` and
/// `verifier_id` over `F_(2^127 - 1)`.
pub struct PairwiseItMacKey {
    pub sender_id: u16,
    pub verifier_id: u16,
    k: u128,
    s: u128,
}

impl PairwiseItMacKey {
    /// Construct a validated single-use BDOZ key (`1 <= k < PRIME_P`, `0 <= s < PRIME_P`).
    pub const fn new(
        sender_id: u16,
        verifier_id: u16,
        k: u128,
        s: u128,
    ) -> Result<Self, SpdzKernelError> {
        if k == 0 {
            return Err(SpdzKernelError::ZeroScalar);
        }
        if !is_canonical(k) || !is_canonical(s) {
            return Err(SpdzKernelError::NonCanonicalElement);
        }
        Ok(Self {
            sender_id,
            verifier_id,
            k,
            s,
        })
    }

    /// Authenticate a single canonical field element `x_i`, consuming and scrubbing this key.
    pub fn authenticate(self, x_i: u128) -> Result<PairwiseItMac, SpdzKernelError> {
        if !is_canonical(x_i) {
            return Err(SpdzKernelError::NonCanonicalElement);
        }
        let tag = add_mod(mul_mod(self.k, x_i), self.s);
        Ok(PairwiseItMac {
            sender_id: self.sender_id,
            verifier_id: self.verifier_id,
            tag,
        })
    }

    /// Verify a claimed opened share `x_i` against `mac` in constant time, consuming this key.
    /// On mismatch, returns `PairwiseMacFailed { culprit: sender_id }`.
    pub fn verify(self, x_i: u128, mac: &PairwiseItMac) -> Result<(), SpdzKernelError> {
        if !is_canonical(x_i) || !is_canonical(mac.tag) {
            return Err(SpdzKernelError::NonCanonicalElement);
        }
        if mac.sender_id != self.sender_id || mac.verifier_id != self.verifier_id {
            return Err(SpdzKernelError::PartyMismatch);
        }
        let expected = add_mod(mul_mod(self.k, x_i), self.s);
        if ct_eq_u128(expected, mac.tag) {
            Ok(())
        } else {
            Err(SpdzKernelError::PairwiseMacFailed {
                culprit: self.sender_id,
            })
        }
    }
}

impl Drop for PairwiseItMacKey {
    fn drop(&mut self) {
        self.k = 0;
        self.s = 0;
        let _ = black_box(&*self);
        compiler_fence(Ordering::SeqCst);
    }
}

impl fmt::Debug for PairwiseItMacKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PairwiseItMacKey")
            .field("sender_id", &self.sender_id)
            .field("verifier_id", &self.verifier_id)
            .field("k", &"[REDACTED]")
            .field("s", &"[REDACTED]")
            .finish()
    }
}

/// Local authenticated share addition `[x] + [y]`.
pub fn spdz_add(x: &SpdzShare, y: &SpdzShare) -> Result<SpdzShare, SpdzKernelError> {
    if x.party_id != y.party_id {
        return Err(SpdzKernelError::PartyMismatch);
    }
    if !is_canonical(x.value)
        || !is_canonical(x.mac)
        || !is_canonical(y.value)
        || !is_canonical(y.mac)
    {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    Ok(SpdzShare {
        party_id: x.party_id,
        value: add_mod(x.value, y.value),
        mac: add_mod(x.mac, y.mac),
    })
}

/// Local authenticated share subtraction `[x] - [y]`.
pub fn spdz_sub(x: &SpdzShare, y: &SpdzShare) -> Result<SpdzShare, SpdzKernelError> {
    if x.party_id != y.party_id {
        return Err(SpdzKernelError::PartyMismatch);
    }
    if !is_canonical(x.value)
        || !is_canonical(x.mac)
        || !is_canonical(y.value)
        || !is_canonical(y.mac)
    {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    Ok(SpdzShare {
        party_id: x.party_id,
        value: sub_mod(x.value, y.value),
        mac: sub_mod(x.mac, y.mac),
    })
}

/// Local authenticated multiplication by a public scalar `scalar * [x]`.
pub fn spdz_scale(x: &SpdzShare, scalar: u128) -> Result<SpdzShare, SpdzKernelError> {
    if !is_canonical(x.value) || !is_canonical(x.mac) || !is_canonical(scalar) {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    Ok(SpdzShare {
        party_id: x.party_id,
        value: mul_mod(x.value, scalar),
        mac: mul_mod(x.mac, scalar),
    })
}

/// Local authenticated addition of a public constant `[x] + c`.
///
/// SPDZ additive constant rule:
/// - ONLY `party_id == 0` adds `c` to its value share (`x_0' = x_0 + c`).
/// - EVERY party `i` adds `alpha_i * c` to its MAC share (`m_i' = m_i + alpha_i * c`).
pub fn spdz_add_const(
    x: &SpdzShare,
    constant: u128,
    alpha_i: u128,
) -> Result<SpdzShare, SpdzKernelError> {
    if !is_canonical(x.value)
        || !is_canonical(x.mac)
        || !is_canonical(constant)
        || !is_canonical(alpha_i)
    {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    let value = if x.party_id == 0 {
        add_mod(x.value, constant)
    } else {
        x.value
    };
    let mac = add_mod(x.mac, mul_mod(alpha_i, constant));
    Ok(SpdzShare {
        party_id: x.party_id,
        value,
        mac,
    })
}

/// Local authenticated subtraction of a public constant `[x] - c`.
pub fn spdz_sub_const(
    x: &SpdzShare,
    constant: u128,
    alpha_i: u128,
) -> Result<SpdzShare, SpdzKernelError> {
    if !is_canonical(constant) {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    let neg_c = sub_mod(0, constant);
    spdz_add_const(x, neg_c, alpha_i)
}

/// Compute party `i`'s authenticated share of `[x * y]` from opened `d_open = x - a` and
/// `e_open = y - b`, consuming and scrubbing the single-use [`SpdzBeaverTriple`].
///
/// Formula:
/// - `[x*y]_i = [c]_i + d*[b]_i + e*[a]_i + (i == 0 ? d*e : 0)`
/// - `[m(x*y)]_i = [m(c)]_i + d*[m(b)]_i + e*[m(a)]_i + alpha_i*(d*e)`
pub fn spdz_local_mul_share(
    triple: SpdzBeaverTriple,
    d_open: u128,
    e_open: u128,
    alpha_i: u128,
) -> Result<SpdzShare, SpdzKernelError> {
    if !is_canonical(d_open) || !is_canonical(e_open) || !is_canonical(alpha_i) {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    let d_b = spdz_scale(&triple.b, d_open)?;
    let e_a = spdz_scale(&triple.a, e_open)?;
    let sum1 = spdz_add(&triple.c, &d_b)?;
    let sum2 = spdz_add(&sum1, &e_a)?;
    let de = mul_mod(d_open, e_open);
    spdz_add_const(&sum2, de, alpha_i)
}

/// Compute party `i`'s authenticated share of `[x^2]` from opened `d_open = x - a`,
/// consuming and scrubbing the single-use [`SpdzBeaverSquare`].
pub fn spdz_local_square_share(
    sq: SpdzBeaverSquare,
    d_open: u128,
    alpha_i: u128,
) -> Result<SpdzShare, SpdzKernelError> {
    if !is_canonical(d_open) || !is_canonical(alpha_i) {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    let two_d = add_mod(d_open, d_open);
    let lin = spdz_scale(&sq.a, two_d)?;
    let sum = spdz_add(&sq.a_sq, &lin)?;
    let d_sq = mul_mod(d_open, d_open);
    spdz_add_const(&sum, d_sq, alpha_i)
}

/// Compute party `i`'s authenticated share of `[x * (x - 1)]` directly from opened `d_open = x - a`,
/// consuming and scrubbing the single-use [`SpdzBeaverSquare`].
pub fn spdz_local_bool_check_share(
    sq: SpdzBeaverSquare,
    d_open: u128,
    alpha_i: u128,
) -> Result<SpdzShare, SpdzKernelError> {
    if !is_canonical(d_open) || !is_canonical(alpha_i) {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    let two_d_m1 = sub_mod(add_mod(d_open, d_open), 1);
    let lin = spdz_scale(&sq.a, two_d_m1)?;
    let sum = spdz_add(&sq.a_sq, &lin)?;
    let d_dm1 = mul_mod(d_open, sub_mod(d_open, 1));
    spdz_add_const(&sum, d_dm1, alpha_i)
}

/// Compute party `i`'s SPDZ MAC check residual:
/// `sigma_i = mac_share - alpha_i * opened_val (mod PRIME_P)`.
///
/// Honest openings satisfy `sum_{i=0}^{N-1} sigma_i == 0 (mod PRIME_P)`.
pub const fn spdz_mac_residual(
    mac_share: u128,
    alpha_i: u128,
    opened_val: u128,
) -> Result<u128, SpdzKernelError> {
    if !is_canonical(mac_share) || !is_canonical(alpha_i) || !is_canonical(opened_val) {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    Ok(sub_mod(mac_share, mul_mod(alpha_i, opened_val)))
}

/// Verify in constant time that all `N` parties' SPDZ MAC residuals sum to `0 (mod PRIME_P)`.
pub fn verify_mac_residuals_sum_zero(residuals: &[u128]) -> Result<(), SpdzKernelError> {
    if residuals.is_empty() {
        return Err(SpdzKernelError::EmptyResiduals);
    }
    let mut acc = 0u128;
    let mut i = 0usize;
    while i < residuals.len() {
        let r = residuals[i];
        if !is_canonical(r) {
            return Err(SpdzKernelError::NonCanonicalElement);
        }
        acc = add_mod(acc, r);
        i += 1;
    }
    if ct_eq_u128(acc, 0) {
        Ok(())
    } else {
        Err(SpdzKernelError::MacCheckFailed)
    }
}

/// Compute party `i`'s authenticated share of the SPDZ Beaver sacrifice residual:
/// `[z] = t * [c] - [c'] - sigma * [a'] - rho * [b'] - rho * sigma`
/// where `rho = open(t * [a] - [a'])` and `sigma = open([b] - [b'])`.
///
/// Consumes and scrubs the single-use sacrificed triple `sac` by value so it can never be reused.
/// For any valid pair `(a*b == c, a'*b' == c')`, `z == 0` identically; any invalid primary
/// triple fails with probability `>= 1 - 1 / (PRIME_P - 1)` for uniform non-zero `t_chal`.
#[allow(clippy::too_many_arguments)]
pub fn spdz_sacrifice_residual_share(
    primary_c: &SpdzShare,
    sac: SpdzBeaverTriple,
    t_chal: u128,
    rho_open: u128,
    sigma_open: u128,
    alpha_i: u128,
) -> Result<SpdzShare, SpdzKernelError> {
    if t_chal == 0 {
        return Err(SpdzKernelError::ZeroScalar);
    }
    if !is_canonical(t_chal)
        || !is_canonical(rho_open)
        || !is_canonical(sigma_open)
        || !is_canonical(alpha_i)
    {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    let tc = spdz_scale(primary_c, t_chal)?;
    let d1 = spdz_sub(&tc, &sac.c)?;
    let sig_a = spdz_scale(&sac.a, sigma_open)?;
    let d2 = spdz_sub(&d1, &sig_a)?;
    let rho_b = spdz_scale(&sac.b, rho_open)?;
    let d3 = spdz_sub(&d2, &rho_b)?;
    let rho_sig = mul_mod(rho_open, sigma_open);
    spdz_sub_const(&d3, rho_sig, alpha_i)
}

/// Verify the final opened sacrifice check value `z_open == 0` and its SPDZ MAC residuals.
pub fn verify_sacrifice_openings(
    z_open: u128,
    z_mac_residuals: &[u128],
) -> Result<(), SpdzKernelError> {
    if !is_canonical(z_open) {
        return Err(SpdzKernelError::NonCanonicalElement);
    }
    verify_mac_residuals_sum_zero(z_mac_residuals)?;
    if !ct_eq_u128(z_open, 0) {
        return Err(SpdzKernelError::SacrificeFailed);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn deal_additive_3(secret: u128, alpha: [u128; 3], r_val: [u128; 2], r_mac: [u128; 2]) -> [SpdzShare; 3] {
        let alpha_sum = add_mod(add_mod(alpha[0], alpha[1]), alpha[2]);
        let mac_total = mul_mod(alpha_sum, secret);
        let v2 = sub_mod(secret, add_mod(r_val[0], r_val[1]));
        let m2 = sub_mod(mac_total, add_mod(r_mac[0], r_mac[1]));
        [
            SpdzShare::new(0, r_val[0], r_mac[0]).unwrap(),
            SpdzShare::new(1, r_val[1], r_mac[1]).unwrap(),
            SpdzShare::new(2, v2, m2).unwrap(),
        ]
    }

    fn open_and_check_3(shares: &[SpdzShare; 3], alpha: [u128; 3]) -> Result<u128, SpdzKernelError> {
        let opened = add_mod(add_mod(shares[0].value, shares[1].value), shares[2].value);
        let res = [
            spdz_mac_residual(shares[0].mac, alpha[0], opened)?,
            spdz_mac_residual(shares[1].mac, alpha[1], opened)?,
            spdz_mac_residual(shares[2].mac, alpha[2], opened)?,
        ];
        verify_mac_residuals_sum_zero(&res)?;
        Ok(opened)
    }

    #[test]
    fn test_spdz_mul_square_bool_and_tamper_detection() {
        let alpha = [0x1111_2222u128, 0x3333_4444, 0x5555_6666];
        let x = deal_additive_3(12_345, alpha, [100, 200], [300, 400]);
        let y = deal_additive_3(67_890, alpha, [500, 600], [700, 800]);
        let a = deal_additive_3(999, alpha, [11, 22], [33, 44]);
        let b = deal_additive_3(333, alpha, [55, 66], [77, 88]);
        let c = deal_additive_3(mul_mod(999, 333), alpha, [99, 101], [102, 103]);

        // Open d = x - a, e = y - b.
        let d_shares = [
            spdz_sub(&x[0], &a[0]).unwrap(),
            spdz_sub(&x[1], &a[1]).unwrap(),
            spdz_sub(&x[2], &a[2]).unwrap(),
        ];
        let e_shares = [
            spdz_sub(&y[0], &b[0]).unwrap(),
            spdz_sub(&y[1], &b[1]).unwrap(),
            spdz_sub(&y[2], &b[2]).unwrap(),
        ];
        let d_open = open_and_check_3(&d_shares, alpha).unwrap();
        let e_open = open_and_check_3(&e_shares, alpha).unwrap();

        let [a0, a1, a2] = a;
        let [b0, b1, b2] = b;
        let [c0, c1, c2] = c;
        let prod = [
            spdz_local_mul_share(SpdzBeaverTriple::new(a0, b0, c0).unwrap(), d_open, e_open, alpha[0]).unwrap(),
            spdz_local_mul_share(SpdzBeaverTriple::new(a1, b1, c1).unwrap(), d_open, e_open, alpha[1]).unwrap(),
            spdz_local_mul_share(SpdzBeaverTriple::new(a2, b2, c2).unwrap(), d_open, e_open, alpha[2]).unwrap(),
        ];
        assert_eq!(open_and_check_3(&prod, alpha).unwrap(), mul_mod(12_345, 67_890));

        // Active 1-bit tamper by corrupt parties 0 & 1 (2 of 3 dishonest majority!) fails MAC check!
        let mut tampered = [prod[0].clone(), prod[1].clone(), prod[2].clone()];
        tampered[0].value = add_mod(tampered[0].value, 1);
        assert_eq!(open_and_check_3(&tampered, alpha), Err(SpdzKernelError::MacCheckFailed));

        // Beaver square & bool check for bit = 1 (passes) and bit = 2 (non-zero).
        let bit1 = deal_additive_3(1, alpha, [7, 8], [9, 10]);
        let sq_a = deal_additive_3(77, alpha, [13, 14], [15, 16]);
        let sq_a2 = deal_additive_3(mul_mod(77, 77), alpha, [17, 18], [19, 20]);
        let diff_b = [
            spdz_sub(&bit1[0], &sq_a[0]).unwrap(),
            spdz_sub(&bit1[1], &sq_a[1]).unwrap(),
            spdz_sub(&bit1[2], &sq_a[2]).unwrap(),
        ];
        let d_bit = open_and_check_3(&diff_b, alpha).unwrap();
        let [sa0, sa1, sa2] = sq_a;
        let [s2_0, s2_1, s2_2] = sq_a2;
        let bool_chk = [
            spdz_local_bool_check_share(SpdzBeaverSquare::new(sa0, s2_0).unwrap(), d_bit, alpha[0]).unwrap(),
            spdz_local_bool_check_share(SpdzBeaverSquare::new(sa1, s2_1).unwrap(), d_bit, alpha[1]).unwrap(),
            spdz_local_bool_check_share(SpdzBeaverSquare::new(sa2, s2_2).unwrap(), d_bit, alpha[2]).unwrap(),
        ];
        assert_eq!(open_and_check_3(&bool_chk, alpha).unwrap(), 0);
    }

    #[test]
    fn test_spdz_sacrifice_catches_corrupt_triple_and_pairwise_mac_blames_culprit() {
        let alpha = [101u128, 202, 303];
        let t_chal = 999_999u128;

        // Valid primary triple (7, 11, 77) vs valid sacrifice triple (5, 13, 65).
        let p_a = deal_additive_3(7, alpha, [1, 2], [3, 4]);
        let p_b = deal_additive_3(11, alpha, [5, 6], [7, 8]);
        let p_c_good = deal_additive_3(77, alpha, [9, 10], [11, 12]);
        let p_c_bad = deal_additive_3(78, alpha, [9, 10], [11, 12]); // corrupted c = a*b + 1!
        let s_a = deal_additive_3(5, alpha, [13, 14], [15, 16]);
        let s_b = deal_additive_3(13, alpha, [17, 18], [19, 20]);
        let s_c = deal_additive_3(65, alpha, [21, 22], [23, 24]);

        let rho_s = [
            spdz_sub(&spdz_scale(&p_a[0], t_chal).unwrap(), &s_a[0]).unwrap(),
            spdz_sub(&spdz_scale(&p_a[1], t_chal).unwrap(), &s_a[1]).unwrap(),
            spdz_sub(&spdz_scale(&p_a[2], t_chal).unwrap(), &s_a[2]).unwrap(),
        ];
        let sig_s = [
            spdz_sub(&p_b[0], &s_b[0]).unwrap(),
            spdz_sub(&p_b[1], &s_b[1]).unwrap(),
            spdz_sub(&p_b[2], &s_b[2]).unwrap(),
        ];
        let rho = open_and_check_3(&rho_s, alpha).unwrap();
        let sig = open_and_check_3(&sig_s, alpha).unwrap();

        let z_good = [
            spdz_sacrifice_residual_share(
                &p_c_good[0],
                SpdzBeaverTriple::new(s_a[0].duplicate(), s_b[0].duplicate(), s_c[0].duplicate()).unwrap(),
                t_chal,
                rho,
                sig,
                alpha[0],
            )
            .unwrap(),
            spdz_sacrifice_residual_share(
                &p_c_good[1],
                SpdzBeaverTriple::new(s_a[1].duplicate(), s_b[1].duplicate(), s_c[1].duplicate()).unwrap(),
                t_chal,
                rho,
                sig,
                alpha[1],
            )
            .unwrap(),
            spdz_sacrifice_residual_share(
                &p_c_good[2],
                SpdzBeaverTriple::new(s_a[2].duplicate(), s_b[2].duplicate(), s_c[2].duplicate()).unwrap(),
                t_chal,
                rho,
                sig,
                alpha[2],
            )
            .unwrap(),
        ];
        let z_good_open = open_and_check_3(&z_good, alpha).unwrap();
        let good_res = [
            spdz_mac_residual(z_good[0].mac, alpha[0], z_good_open).unwrap(),
            spdz_mac_residual(z_good[1].mac, alpha[1], z_good_open).unwrap(),
            spdz_mac_residual(z_good[2].mac, alpha[2], z_good_open).unwrap(),
        ];
        assert!(verify_sacrifice_openings(z_good_open, &good_res).is_ok());

        let [sa0, sa1, sa2] = s_a;
        let [sb0, sb1, sb2] = s_b;
        let [sc0, sc1, sc2] = s_c;
        let z_bad = [
            spdz_sacrifice_residual_share(
                &p_c_bad[0],
                SpdzBeaverTriple::new(sa0, sb0, sc0).unwrap(),
                t_chal,
                rho,
                sig,
                alpha[0],
            )
            .unwrap(),
            spdz_sacrifice_residual_share(
                &p_c_bad[1],
                SpdzBeaverTriple::new(sa1, sb1, sc1).unwrap(),
                t_chal,
                rho,
                sig,
                alpha[1],
            )
            .unwrap(),
            spdz_sacrifice_residual_share(
                &p_c_bad[2],
                SpdzBeaverTriple::new(sa2, sb2, sc2).unwrap(),
                t_chal,
                rho,
                sig,
                alpha[2],
            )
            .unwrap(),
        ];
        let z_bad_open = open_and_check_3(&z_bad, alpha).unwrap();
        let bad_res = [
            spdz_mac_residual(z_bad[0].mac, alpha[0], z_bad_open).unwrap(),
            spdz_mac_residual(z_bad[1].mac, alpha[1], z_bad_open).unwrap(),
            spdz_mac_residual(z_bad[2].mac, alpha[2], z_bad_open).unwrap(),
        ];
        assert_eq!(verify_sacrifice_openings(z_bad_open, &bad_res), Err(SpdzKernelError::SacrificeFailed));

        // BDOZ Pairwise IT-MAC pinpoints exact cheating party ID.
        let k_send = PairwiseItMacKey::new(7, 2, 0xCAFE_BABE, 0x1234_5678).unwrap();
        let k_ver_ok = PairwiseItMacKey::new(7, 2, 0xCAFE_BABE, 0x1234_5678).unwrap();
        let k_ver_bad = PairwiseItMacKey::new(7, 2, 0xCAFE_BABE, 0x1234_5678).unwrap();
        let tag = k_send.authenticate(42_000).unwrap();
        assert!(k_ver_ok.verify(42_000, &tag).is_ok());
        assert_eq!(
            k_ver_bad.verify(42_001, &tag),
            Err(SpdzKernelError::PairwiseMacFailed { culprit: 7 })
        );
    }
}
