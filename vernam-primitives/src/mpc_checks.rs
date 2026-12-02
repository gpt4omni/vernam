//! Pure information-theoretic MPC verification primitives over `F_(2^127 - 1)` with
//! volatile zeroization on `Drop` via `vernam-mem`.

use core::fmt;

use vernam_mem::volatile_zero_u128;

use crate::field::{add_mod, ct_eq_u128, is_canonical, mul_mod};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MpcCheckError {
    NonCanonicalElement,
    EmptyChecks,
    ZeroBlinder,
    ZeroChallenge,
    AlgebraicMismatch,
}

#[derive(PartialEq, Eq)]
pub struct BeaverSquare {
    pub a: u128,
    pub a_sq: u128,
}

impl fmt::Debug for BeaverSquare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BeaverSquare")
            .field("a", &"[REDACTED]")
            .field("a_sq", &"[REDACTED]")
            .finish()
    }
}

impl Drop for BeaverSquare {
    fn drop(&mut self) {
        volatile_zero_u128(&mut self.a);
        volatile_zero_u128(&mut self.a_sq);
    }
}

impl BeaverSquare {
    pub const fn verify_algebraic(&self) -> Result<(), MpcCheckError> {
        if !is_canonical(self.a) || !is_canonical(self.a_sq) {
            return Err(MpcCheckError::NonCanonicalElement);
        }
        if mul_mod(self.a, self.a) != self.a_sq {
            return Err(MpcCheckError::AlgebraicMismatch);
        }
        Ok(())
    }

    pub fn local_square_share(self, d_open: u128) -> Result<u128, MpcCheckError> {
        if !is_canonical(self.a) || !is_canonical(self.a_sq) || !is_canonical(d_open) {
            return Err(MpcCheckError::NonCanonicalElement);
        }
        let two_d = add_mod(d_open, d_open);
        let lin = mul_mod(two_d, self.a);
        let d_sq = mul_mod(d_open, d_open);
        Ok(add_mod(add_mod(self.a_sq, lin), d_sq))
    }
}

#[derive(PartialEq, Eq)]
pub struct BeaverTriple {
    pub a: u128,
    pub b: u128,
    pub c: u128,
}

impl fmt::Debug for BeaverTriple {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BeaverTriple")
            .field("a", &"[REDACTED]")
            .field("b", &"[REDACTED]")
            .field("c", &"[REDACTED]")
            .finish()
    }
}

impl Drop for BeaverTriple {
    fn drop(&mut self) {
        volatile_zero_u128(&mut self.a);
        volatile_zero_u128(&mut self.b);
        volatile_zero_u128(&mut self.c);
    }
}

impl BeaverTriple {
    pub const fn verify_algebraic(&self) -> Result<(), MpcCheckError> {
        if !is_canonical(self.a) || !is_canonical(self.b) || !is_canonical(self.c) {
            return Err(MpcCheckError::NonCanonicalElement);
        }
        if mul_mod(self.a, self.b) != self.c {
            return Err(MpcCheckError::AlgebraicMismatch);
        }
        Ok(())
    }

    pub fn local_mul_share(
        self,
        alpha_open: u128,
        beta_open: u128,
    ) -> Result<u128, MpcCheckError> {
        if !is_canonical(self.a)
            || !is_canonical(self.b)
            || !is_canonical(self.c)
            || !is_canonical(alpha_open)
            || !is_canonical(beta_open)
        {
            return Err(MpcCheckError::NonCanonicalElement);
        }
        let t1 = mul_mod(alpha_open, self.b);
        let t2 = mul_mod(beta_open, self.a);
        let t3 = mul_mod(alpha_open, beta_open);
        Ok(add_mod(add_mod(self.c, t1), add_mod(t2, t3)))
    }
}

pub fn schwartz_zippel_rlc(residuals: &[u128], gamma: u128) -> Result<u128, MpcCheckError> {
    if residuals.is_empty() {
        return Err(MpcCheckError::EmptyChecks);
    }
    if !is_canonical(gamma) {
        return Err(MpcCheckError::NonCanonicalElement);
    }
    if gamma == 0 {
        return Err(MpcCheckError::ZeroChallenge);
    }
    let mut acc = 0u128;
    let mut power = 1u128;
    let mut i = 0usize;
    while i < residuals.len() {
        let r = residuals[i];
        if !is_canonical(r) {
            return Err(MpcCheckError::NonCanonicalElement);
        }
        acc = add_mod(acc, mul_mod(r, power));
        power = mul_mod(power, gamma);
        i += 1;
    }
    Ok(acc)
}

pub fn blinded_zero_check(rho: u128, z: u128) -> Result<bool, MpcCheckError> {
    if !is_canonical(rho) || !is_canonical(z) {
        return Err(MpcCheckError::NonCanonicalElement);
    }
    if rho == 0 {
        return Err(MpcCheckError::ZeroBlinder);
    }
    let z_blind = mul_mod(rho, z);
    Ok(ct_eq_u128(z_blind, 0))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::sub_mod;

    #[test]
    fn test_mpc_checks() {
        let z = schwartz_zippel_rlc(&[0, 0, 0], 77).unwrap();
        assert!(blinded_zero_check(99, z).unwrap());
        let sq = BeaverSquare { a: 11, a_sq: 121 };
        assert_eq!(sq.local_square_share(sub_mod(25, 11)).unwrap(), 625);
    }
}
