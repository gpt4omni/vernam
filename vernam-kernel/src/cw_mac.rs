//! Injective 15-byte-limb domain-separated Carter-Wegman MAC and affine move-only `OneTimeCwKey`.

use core::fmt;
use core::hint::black_box;
use core::sync::atomic::{Ordering, compiler_fence};

use crate::field::{PRIME_P, add_mod, ct_eq_16, is_canonical, mul_mod, reduce};

/// Errors produced by one-time Carter-Wegman MAC operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CwMacError {
    /// Key element `r` or `s` was outside canonical `[0, PRIME_P)` (or `r == 0`).
    NonCanonicalKey,
    /// Provided tag decoded to a value `>= PRIME_P`.
    NonCanonicalTag,
    /// A message domain or field element was outside canonical `[0, PRIME_P)`.
    NonCanonicalInput,
    /// Constant-time tag verification failed.
    InvalidTag,
}

/// Evaluate the canonical Vernam wire-compatible Carter-Wegman universal polynomial hash over
/// arbitrary bytes (15-byte little-endian chunks with trailing `0x01` length sentinel per chunk).
///
/// Bit-for-bit identical to `src/otp.rs` and `src/simd_field.rs` (`H-01`).
pub(crate) fn poly_hash_wire_bytes(r: u128, msg: &[u8]) -> u128 {
    let r = reduce(r);
    let mut acc: u128 = 0;
    let mut offset = 0usize;
    while offset < msg.len() {
        let mut limb = [0u8; 16];
        let mut j = 0usize;
        while j < 15 && offset + j < msg.len() {
            limb[j] = msg[offset + j];
            j += 1;
        }
        limb[j] = 0x01;
        let block = u128::from_le_bytes(limb);
        acc = mul_mod(add_mod(acc, block), r);
        offset += 15;
    }
    acc
}

/// Checked variant of [`poly_hash_wire_bytes`] rejecting degenerate `r == 0` and non-canonical `r`.
pub fn poly_hash_wire_bytes_checked(r: u128, msg: &[u8]) -> Result<u128, CwMacError> {
    if r == 0 || !is_canonical(r) {
        return Err(CwMacError::NonCanonicalKey);
    }
    Ok(poly_hash_wire_bytes(r, msg))
}

/// Evaluate an injective, domain-separated universal polynomial hash over arbitrary bytes.
///
/// Uses a leading monic sentinel `1` before absorbing `domain`, `msg.len()`, and lossless
/// 15-byte little-endian limbs (`< 2^120 < PRIME_P`) so `domain == 0` can never collapse or
/// shift degrees into another domain/length.
pub(crate) fn poly_hash_bytes(r: u128, domain: u128, msg: &[u8]) -> u128 {
    let r = reduce(r);
    // Monic sentinel `1` prevents `domain == 0` from vanishing and shifting `len` into the
    // leading term (fixes H-01 probability-1 cross-domain / length-shift collision).
    let mut acc = 1u128;
    acc = add_mod(mul_mod(acc, r), reduce(domain));
    acc = add_mod(mul_mod(acc, r), reduce(msg.len() as u128));

    let mut offset = 0usize;
    while offset < msg.len() {
        let mut limb = [0u8; 16];
        let mut j = 0usize;
        while j < 15 && offset + j < msg.len() {
            limb[j] = msg[offset + j];
            j += 1;
        }
        acc = add_mod(mul_mod(acc, r), u128::from_le_bytes(limb));
        offset += 15;
    }
    mul_mod(acc, r)
}

/// Checked variant of [`poly_hash_bytes`] rejecting degenerate `r == 0` and non-canonical inputs.
pub fn poly_hash_bytes_checked(r: u128, domain: u128, msg: &[u8]) -> Result<u128, CwMacError> {
    if r == 0 || !is_canonical(r) {
        return Err(CwMacError::NonCanonicalKey);
    }
    if !is_canonical(domain) {
        return Err(CwMacError::NonCanonicalInput);
    }
    Ok(poly_hash_bytes(r, domain, msg))
}

/// Evaluate a domain-separated universal polynomial hash over a slice of field elements.
///
/// Uses a leading monic sentinel `2` (distinct from [`poly_hash_bytes`]'s sentinel `1`) before
/// absorbing `domain`, `elems.len()`, and each element so `domain == 0` can never collide with
/// non-zero domains and byte-hash inputs can never collide with field-element inputs (closing M-01).
pub(crate) fn poly_hash_elems(r: u128, domain: u128, elems: &[u128]) -> u128 {
    let r = reduce(r);
    let mut acc = 2u128;
    acc = add_mod(mul_mod(acc, r), reduce(domain));
    acc = add_mod(mul_mod(acc, r), reduce(elems.len() as u128));
    let mut i = 0usize;
    while i < elems.len() {
        acc = add_mod(mul_mod(acc, r), reduce(elems[i]));
        i += 1;
    }
    mul_mod(acc, r)
}

/// Checked variant of [`poly_hash_elems`] rejecting degenerate `r == 0` and non-canonical inputs.
pub fn poly_hash_elems_checked(r: u128, domain: u128, elems: &[u128]) -> Result<u128, CwMacError> {
    if r == 0 || !is_canonical(r) {
        return Err(CwMacError::NonCanonicalKey);
    }
    if !is_canonical(domain) {
        return Err(CwMacError::NonCanonicalInput);
    }
    let mut i = 0usize;
    while i < elems.len() {
        if !is_canonical(elems[i]) {
            return Err(CwMacError::NonCanonicalInput);
        }
        i += 1;
    }
    Ok(poly_hash_elems(r, domain, elems))
}

/// Affine move-only one-time Carter-Wegman MAC key `(r, s)` in `F_(2^127 - 1)`.
///
/// Implements neither `Copy` nor `Clone`; every `mac_*` / `verify_*` method takes `self` by value
/// so the Rust type system statically enforces single-use discipline. Redacts `Debug` and performs
/// best-effort `black_box` scrubbing on `Drop` (non-volatile within `#![forbid(unsafe_code)]`).
pub struct OneTimeCwKey {
    r: u128,
    s: u128,
}

impl OneTimeCwKey {
    /// Construct a validated one-time key with `1 <= r < PRIME_P` and `0 <= s < PRIME_P`.
    pub const fn new(r: u128, s: u128) -> Result<Self, CwMacError> {
        if r == 0 || !is_canonical(r) || !is_canonical(s) {
            return Err(CwMacError::NonCanonicalKey);
        }
        Ok(Self { r, s })
    }

    /// Authenticate `msg` using canonical Vernam wire framing (15-byte chunks with per-chunk `0x01`
    /// sentinel and canonical big-endian 16-byte tag), consuming and scrubbing this key (`H-01`).
    pub fn mac_wire_bytes(self, msg: &[u8]) -> Result<[u8; 16], CwMacError> {
        let h = poly_hash_wire_bytes_checked(self.r, msg)?;
        let tag = add_mod(h, self.s);
        Ok(tag.to_be_bytes())
    }

    /// Verify a canonical big-endian 16-byte wire MAC tag over `msg` in constant time, consuming
    /// and scrubbing this key (`H-01`).
    pub fn verify_wire_bytes(self, msg: &[u8], tag: &[u8; 16]) -> Result<(), CwMacError> {
        let h = poly_hash_wire_bytes_checked(self.r, msg)?;
        let raw_tag = u128::from_be_bytes(*tag);
        if raw_tag >= PRIME_P {
            return Err(CwMacError::NonCanonicalTag);
        }
        let expected = add_mod(h, self.s).to_be_bytes();
        if ct_eq_16(&expected, tag) {
            Ok(())
        } else {
            Err(CwMacError::InvalidTag)
        }
    }

    /// Authenticate `msg` under canonical `domain`, consuming and scrubbing this one-time key.
    /// Rejects non-canonical `domain >= PRIME_P` to match `verify_bytes` and emits canonical
    /// big-endian 16-byte tags unified with `src/otp.rs` (`H-01`).
    pub fn mac_bytes(self, domain: u128, msg: &[u8]) -> Result<[u8; 16], CwMacError> {
        let h = poly_hash_bytes_checked(self.r, domain, msg)?;
        let tag = add_mod(h, self.s);
        Ok(tag.to_be_bytes())
    }

    /// Verify a canonical big-endian 16-byte MAC tag over `msg` in constant time, consuming and
    /// scrubbing this key (`H-01`).
    pub fn verify_bytes(
        self,
        domain: u128,
        msg: &[u8],
        tag: &[u8; 16],
    ) -> Result<(), CwMacError> {
        let h = poly_hash_bytes_checked(self.r, domain, msg)?;
        let raw_tag = u128::from_be_bytes(*tag);
        if raw_tag >= PRIME_P {
            return Err(CwMacError::NonCanonicalTag);
        }
        let expected = add_mod(h, self.s).to_be_bytes();
        if ct_eq_16(&expected, tag) {
            Ok(())
        } else {
            Err(CwMacError::InvalidTag)
        }
    }

    /// Authenticate canonical field elements under canonical `domain`, consuming and scrubbing this key.
    /// Rejects any non-canonical `domain` or element `>= PRIME_P` to match `verify_elems` (closing M-01).
    pub fn mac_elems(self, domain: u128, elems: &[u128]) -> Result<u128, CwMacError> {
        let h = poly_hash_elems_checked(self.r, domain, elems)?;
        Ok(add_mod(h, self.s))
    }

    /// Verify a field-element MAC tag in constant time, consuming and scrubbing this key.
    pub fn verify_elems(
        self,
        domain: u128,
        elems: &[u128],
        tag: u128,
    ) -> Result<(), CwMacError> {
        let h = poly_hash_elems_checked(self.r, domain, elems)?;
        if tag >= PRIME_P {
            return Err(CwMacError::NonCanonicalTag);
        }
        let expected = add_mod(h, self.s);
        if ct_eq_16(&expected.to_le_bytes(), &tag.to_le_bytes()) {
            Ok(())
        } else {
            Err(CwMacError::InvalidTag)
        }
    }
}

impl Drop for OneTimeCwKey {
    fn drop(&mut self) {
        self.r = 0;
        self.s = 0;
        let _ = black_box(&*self);
        compiler_fence(Ordering::SeqCst);
    }
}

impl fmt::Debug for OneTimeCwKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OneTimeCwKey")
            .field("r", &"[REDACTED]")
            .field("s", &"[REDACTED]")
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_cw_mac_injective_domain_separation_and_canonical_rejection() {
        assert_eq!(OneTimeCwKey::new(0, 1).unwrap_err(), CwMacError::NonCanonicalKey);
        assert_eq!(OneTimeCwKey::new(PRIME_P, 1).unwrap_err(), CwMacError::NonCanonicalKey);

        let r = 0x1122_3344_5566_7788_99AA_BBCC_DDEE_0011u128 & PRIME_P;
        let s = 0x0F0E_0D0C_0B0A_0908_0706_0504_0302_0100u128 & PRIME_P;

        let k_sign = OneTimeCwKey::new(r, s).unwrap();
        let k_ver = OneTimeCwKey::new(r, s).unwrap();
        let msg = b"vernam-kernel-15-byte-limb-injection-test";
        let tag = k_sign.mac_bytes(1, msg).unwrap();
        assert!(k_ver.verify_bytes(1, msg, &tag).is_ok());

        // Trailing zero byte produces a distinct tag (length binding).
        let k_zero_a = OneTimeCwKey::new(r, s).unwrap();
        let k_zero_b = OneTimeCwKey::new(r, s).unwrap();
        assert_ne!(
            k_zero_a.mac_bytes(1, b"abc").unwrap(),
            k_zero_b.mac_bytes(1, b"abc\0").unwrap()
        );

        // Domain separation produces a distinct tag.
        let k_dom_a = OneTimeCwKey::new(r, s).unwrap();
        let k_dom_b = OneTimeCwKey::new(r, s).unwrap();
        assert_ne!(
            k_dom_a.mac_bytes(1, msg).unwrap(),
            k_dom_b.mac_bytes(2, msg).unwrap()
        );

        // Malleable tag + PRIME_P rejected as non-canonical (big-endian unified with src/otp.rs).
        let k_mal = OneTimeCwKey::new(r, s).unwrap();
        let bad_tag = (u128::from_be_bytes(tag) + PRIME_P).to_be_bytes();
        assert_eq!(k_mal.verify_bytes(1, msg, &bad_tag), Err(CwMacError::NonCanonicalTag));

        // Wire-compatible framing roundtrip & tamper rejection (H-01).
        let kw_s = OneTimeCwKey::new(r, s).unwrap();
        let kw_v = OneTimeCwKey::new(r, s).unwrap();
        let kw_bad = OneTimeCwKey::new(r, s).unwrap();
        let wtag = kw_s.mac_wire_bytes(msg).unwrap();
        assert!(u128::from_be_bytes(wtag) < PRIME_P);
        assert!(kw_v.verify_wire_bytes(msg, &wtag).is_ok());
        assert_eq!(kw_bad.verify_wire_bytes(b"tampered", &wtag), Err(CwMacError::InvalidTag));

        // Element MAC roundtrip & tamper rejection.
        let ke_s = OneTimeCwKey::new(r, s).unwrap();
        let ke_v = OneTimeCwKey::new(r, s).unwrap();
        let etag = ke_s.mac_elems(7, &[10, 20, 30]).unwrap();
        assert!(ke_v.verify_elems(7, &[10, 20, 30], etag).is_ok());
        let ke_bad = OneTimeCwKey::new(r, s).unwrap();
        assert_eq!(ke_bad.verify_elems(7, &[10, 21, 30], etag), Err(CwMacError::InvalidTag));

        // M-01 regressions: non-canonical inputs rejected by mac_* and cross-API separation holds.
        let k_nc_b = OneTimeCwKey::new(r, s).unwrap();
        assert_eq!(k_nc_b.mac_bytes(PRIME_P, b"abc"), Err(CwMacError::NonCanonicalInput));
        let k_nc_e = OneTimeCwKey::new(r, s).unwrap();
        assert_eq!(k_nc_e.mac_elems(1, &[PRIME_P]), Err(CwMacError::NonCanonicalInput));
        assert_ne!(
            poly_hash_bytes(r, 1, &[]),
            poly_hash_elems(r, 1, &[]),
            "M-01 regression: empty byte hash must never collide with empty elems hash"
        );
        assert_ne!(
            poly_hash_bytes(r, 1, &[42]),
            poly_hash_elems(r, 1, &[42]),
            "M-01 regression: 1-byte hash must never collide with 1-elem hash"
        );

        // Regression test (H-01): domain == 0 must never collide with non-zero domain/length shift.
        assert_ne!(
            poly_hash_bytes(r, 0, &[0x00]),
            poly_hash_bytes(r, 1, &[]),
            "H-01 regression: domain==0 collided with domain==1 empty msg"
        );
        assert_ne!(
            poly_hash_elems(r, 0, &[2, 99, 100]),
            poly_hash_elems(r, 3, &[99, 100]),
            "H-01 regression: domain==0 elem hash collided with length-shifted domain==3"
        );
        assert_eq!(
            poly_hash_bytes_checked(0, 1, b"abc"),
            Err(CwMacError::NonCanonicalKey)
        );
        assert_eq!(
            poly_hash_elems_checked(r, 1, &[PRIME_P]),
            Err(CwMacError::NonCanonicalInput)
        );
        let ke_nc = OneTimeCwKey::new(r, s).unwrap();
        assert_eq!(
            ke_nc.verify_elems(1, &[PRIME_P], 0),
            Err(CwMacError::NonCanonicalInput)
        );
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    fn prove_cw_mac_roundtrip_and_non_canonical_rejection() {
        let r: u128 = kani::any();
        let s: u128 = kani::any();
        kani::assume(r > 0 && r < PRIME_P);
        kani::assume(s < PRIME_P);
        let msg: [u8; 4] = kani::any();
        let domain: u128 = kani::any();
        kani::assume(domain < PRIME_P);

        let k1 = OneTimeCwKey::new(r, s).unwrap();
        let k2 = OneTimeCwKey::new(r, s).unwrap();
        let tag = k1.mac_bytes(domain, &msg).unwrap();
        assert!(u128::from_be_bytes(tag) < PRIME_P);
        assert!(k2.verify_bytes(domain, &msg, &tag).is_ok());
    }
}
