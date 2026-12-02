//! Fixed-stack, zero-heap Shamir secret sharing, Lagrange interpolation, degree consistency
//! checks, and zero-polynomial Proactive Secret Sharing (PSS) refresh over `F_(2^127 - 1)`.

use core::fmt;

use crate::field::{add_mod, inv_mod, is_canonical, mul_mod, sub_mod};

/// Maximum fixed-stack committee size supported by the `no_std` kernel.
pub const MAX_COMMITTEE: usize = 32;

/// A validated Shamir share `(x, y)` in `F_(2^127 - 1)`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Share {
    pub x: u64,
    pub y: u128,
}

impl fmt::Debug for Share {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Share")
            .field("x", &self.x)
            .field("y", &"[REDACTED]")
            .finish()
    }
}

impl Share {
    pub const fn new(x: u64, y: u128) -> Result<Self, ShamirError> {
        if x == 0 {
            return Err(ShamirError::InvalidCoordinate);
        }
        if !is_canonical(y) {
            return Err(ShamirError::NonCanonicalElement);
        }
        Ok(Self { x, y })
    }
}

/// Errors produced by Shamir polynomial and Lagrange operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ShamirError {
    InvalidThreshold,
    InvalidCoordinate,
    DuplicateCoordinate,
    NonCanonicalElement,
    InsufficientShares,
    TooManyShares,
    ZeroDenominator,
    LengthMismatch,
    InconsistentShares,
    DegreeExceedsThreshold,
    UnderDegreeRefreshPolynomial,
    ZeroRefreshPolynomial,
}

pub fn eval_poly(coeffs: &[u128], x: u128) -> Result<u128, ShamirError> {
    if coeffs.is_empty() {
        return Err(ShamirError::InvalidThreshold);
    }
    if !is_canonical(x) {
        return Err(ShamirError::NonCanonicalElement);
    }
    let mut acc = 0u128;
    let mut i = coeffs.len();
    while i > 0 {
        i -= 1;
        let c = coeffs[i];
        if !is_canonical(c) {
            return Err(ShamirError::NonCanonicalElement);
        }
        acc = add_mod(mul_mod(acc, x), c);
    }
    Ok(acc)
}

pub fn validate_shares(shares: &[Share]) -> Result<(), ShamirError> {
    if shares.is_empty() {
        return Err(ShamirError::InsufficientShares);
    }
    if shares.len() > MAX_COMMITTEE {
        return Err(ShamirError::TooManyShares);
    }
    let mut i = 0usize;
    while i < shares.len() {
        if shares[i].x == 0 {
            return Err(ShamirError::InvalidCoordinate);
        }
        if !is_canonical(shares[i].y) {
            return Err(ShamirError::NonCanonicalElement);
        }
        let mut j = i + 1;
        while j < shares.len() {
            if shares[i].x == shares[j].x {
                return Err(ShamirError::DuplicateCoordinate);
            }
            j += 1;
        }
        i += 1;
    }
    Ok(())
}

pub fn lagrange_eval_at(shares: &[Share], target_x: u128) -> Result<u128, ShamirError> {
    validate_shares(shares)?;
    if !is_canonical(target_x) {
        return Err(ShamirError::NonCanonicalElement);
    }

    let mut acc = 0u128;
    let mut i = 0usize;
    while i < shares.len() {
        let xi = shares[i].x as u128;
        let mut num = 1u128;
        let mut den = 1u128;
        let mut k = 0usize;
        while k < shares.len() {
            if k != i {
                let xk = shares[k].x as u128;
                num = mul_mod(num, sub_mod(target_x, xk));
                den = mul_mod(den, sub_mod(xi, xk));
            }
            k += 1;
        }
        let inv_den = inv_mod(den).ok_or(ShamirError::ZeroDenominator)?;
        let li = mul_mod(num, inv_den);
        acc = add_mod(acc, mul_mod(li, shares[i].y));
        i += 1;
    }
    Ok(acc)
}

pub fn reconstruct_at_zero(shares: &[Share], threshold: usize) -> Result<u128, ShamirError> {
    if threshold == 0 {
        return Err(ShamirError::InvalidThreshold);
    }
    if shares.len() < threshold {
        return Err(ShamirError::InsufficientShares);
    }
    validate_shares(shares)?;
    if shares.len() > threshold && !verify_degree_consistency(shares, threshold)? {
        return Err(ShamirError::InconsistentShares);
    }
    lagrange_eval_at(&shares[..threshold], 0)
}

pub fn verify_degree_consistency(shares: &[Share], threshold: usize) -> Result<bool, ShamirError> {
    validate_shares(shares)?;
    if threshold == 0 || threshold > shares.len() {
        return Err(ShamirError::InvalidThreshold);
    }
    let base = &shares[..threshold];
    let mut idx = threshold;
    while idx < shares.len() {
        let predicted = lagrange_eval_at(base, shares[idx].x as u128)?;
        if predicted != shares[idx].y {
            return Ok(false);
        }
        idx += 1;
    }
    Ok(true)
}

pub fn pss_refresh_zero_poly_with_threshold(
    shares: &[Share],
    zero_poly_higher_coeffs: &[u128],
    threshold: usize,
    out: &mut [Share],
) -> Result<(), ShamirError> {
    validate_shares(shares)?;
    if threshold == 0 || threshold > shares.len() {
        return Err(ShamirError::InvalidThreshold);
    }
    if !verify_degree_consistency(shares, threshold)? {
        return Err(ShamirError::InconsistentShares);
    }
    if zero_poly_higher_coeffs.len() >= threshold {
        return Err(ShamirError::DegreeExceedsThreshold);
    }
    if threshold >= 2 && zero_poly_higher_coeffs.is_empty() {
        return Err(ShamirError::ZeroRefreshPolynomial);
    }
    if zero_poly_higher_coeffs.len() != threshold - 1 {
        return Err(ShamirError::UnderDegreeRefreshPolynomial);
    }
    if out.len() != shares.len() {
        return Err(ShamirError::LengthMismatch);
    }
    let mut k = 0usize;
    let mut any_nonzero = false;
    while k < zero_poly_higher_coeffs.len() {
        if !is_canonical(zero_poly_higher_coeffs[k]) {
            return Err(ShamirError::NonCanonicalElement);
        }
        if zero_poly_higher_coeffs[k] != 0 {
            any_nonzero = true;
        }
        k += 1;
    }
    if threshold >= 2 && !any_nonzero {
        return Err(ShamirError::ZeroRefreshPolynomial);
    }
    if threshold >= 2 && zero_poly_higher_coeffs[threshold - 2] == 0 {
        return Err(ShamirError::UnderDegreeRefreshPolynomial);
    }

    let mut i = 0usize;
    while i < shares.len() {
        let x = shares[i].x as u128;
        let mut delta = 0u128;
        if !zero_poly_higher_coeffs.is_empty() {
            let inner = eval_poly(zero_poly_higher_coeffs, x)?;
            delta = mul_mod(inner, x);
        }
        out[i] = Share {
            x: shares[i].x,
            y: add_mod(shares[i].y, delta),
        };
        i += 1;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::PRIME_P;

    #[test]
    fn test_shamir_roundtrip_and_pss() {
        let coeffs = [42_000u128, 777, 9_999];
        let mut shares = [Share { x: 1, y: 0 }; 5];
        for i in 0..5 {
            let x = (i + 1) as u64;
            shares[i] = Share::new(x, eval_poly(&coeffs, x as u128).unwrap()).unwrap();
        }
        assert_eq!(reconstruct_at_zero(&shares, 3).unwrap(), 42_000);
        let mut refreshed = [Share { x: 1, y: 0 }; 5];
        pss_refresh_zero_poly_with_threshold(&shares, &[123, 456], 3, &mut refreshed).unwrap();
        assert_eq!(reconstruct_at_zero(&refreshed, 3).unwrap(), 42_000);
        assert_eq!(Share::new(1, PRIME_P), Err(ShamirError::NonCanonicalElement));
    }
}
