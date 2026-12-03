//! Injective 15-byte-limb domain-separated Carter-Wegman MAC and linear move-only
//! `OneTimeCwKey` (`#![no_std]`, `#![forbid(unsafe_code)]`).

use core::fmt;

use vernam_mem::ZeroizeSlot;

use crate::domains::ReplayContext;
use crate::field::{
    NonZeroSecretField, PRIME_P, SecretField, add_mod, ct_eq_16, is_canonical, mul_mod, reduce,
};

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

/// Evaluate an injective, domain-separated universal polynomial hash over arbitrary bytes
/// using leading monic sentinel `1`.
pub(crate) fn poly_hash_bytes(r: u128, domain: u128, msg: &[u8]) -> u128 {
    let r = reduce(r);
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

/// Evaluate an injective universal polynomial hash over two concatenated byte slices
/// (e.g. canonical `ReplayContext` / structured fixed-width header prefix + payload)
/// without heap allocation.
pub(crate) fn poly_hash_two_slices(
    r: u128,
    domain: u128,
    prefix: &[u8],
    msg: &[u8],
) -> u128 {
    let r = reduce(r);
    let prefix_len = prefix.len();
    let total_len = (prefix_len as u128) + (msg.len() as u128);
    let mut acc = 1u128;
    acc = add_mod(mul_mod(acc, r), reduce(domain));
    acc = add_mod(mul_mod(acc, r), reduce(total_len));

    let total = prefix_len + msg.len();
    let mut offset = 0usize;
    while offset < total {
        let mut limb = [0u8; 16];
        let mut j = 0usize;
        while j < 15 && offset + j < total {
            let idx = offset + j;
            limb[j] = if idx < prefix_len {
                prefix[idx]
            } else {
                msg[idx - prefix_len]
            };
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

/// Evaluate a domain-separated universal polynomial hash over a slice of field elements
/// using leading monic sentinel `2` (disjoint from [`poly_hash_bytes`]'s sentinel `1`).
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

/// Linear move-only one-time Carter-Wegman MAC key `(r, s)` in `F_(2^127 - 1)`.
///
/// Implements neither `Copy` nor `Clone`; every `mac_*` / `verify_*` method consumes `self`
/// by value, and `Drop` volatile-zeroizes both `r` and `s` via `vernam-mem`.
#[must_use = "OneTimeCwKey must be consumed by a single mac or verify call"]
pub struct OneTimeCwKey {
    r: NonZeroSecretField,
    s: SecretField,
}

impl OneTimeCwKey {
    /// Construct a validated one-time key with `1 <= r < PRIME_P` and `0 <= s < PRIME_P`.
    pub fn new(r: u128, s: u128) -> Result<Self, CwMacError> {
        let r_sec = NonZeroSecretField::new(r).map_err(|_| CwMacError::NonCanonicalKey)?;
        let s_sec = SecretField::new(s).map_err(|_| CwMacError::NonCanonicalKey)?;
        Ok(Self { r: r_sec, s: s_sec })
    }

    /// Construct directly from validated secret field elements.
    #[inline(always)]
    pub const fn from_secrets(r: NonZeroSecretField, s: SecretField) -> Self {
        Self { r, s }
    }

    /// Authenticate `msg` using canonical Vernam wire framing (15-byte chunks with per-chunk
    /// `0x01` sentinel and canonical big-endian 16-byte tag), consuming and scrubbing `self`.
    pub fn mac_wire_bytes(self, msg: &[u8]) -> Result<[u8; 16], CwMacError> {
        let h = poly_hash_wire_bytes_checked(self.r.raw_internal(), msg)?;
        let tag = add_mod(h, self.s.raw_internal());
        Ok(tag.to_be_bytes())
    }

    /// Verify a canonical big-endian 16-byte wire MAC tag over `msg` in constant time,
    /// consuming and scrubbing `self`.
    pub fn verify_wire_bytes(self, msg: &[u8], tag: &[u8; 16]) -> Result<(), CwMacError> {
        let h = poly_hash_wire_bytes_checked(self.r.raw_internal(), msg)?;
        let raw_tag = u128::from_be_bytes(*tag);
        if raw_tag >= PRIME_P {
            return Err(CwMacError::NonCanonicalTag);
        }
        let expected = add_mod(h, self.s.raw_internal()).to_be_bytes();
        if ct_eq_16(&expected, tag) {
            Ok(())
        } else {
            Err(CwMacError::InvalidTag)
        }
    }

    /// Authenticate `msg` under canonical `domain` (leading monic sentinel `1`), consuming `self`.
    pub fn mac_bytes(self, domain: u128, msg: &[u8]) -> Result<[u8; 16], CwMacError> {
        let h = poly_hash_bytes_checked(self.r.raw_internal(), domain, msg)?;
        let tag = add_mod(h, self.s.raw_internal());
        Ok(tag.to_be_bytes())
    }

    /// Verify a canonical big-endian 16-byte MAC tag over `msg` in constant time, consuming `self`.
    pub fn verify_bytes(
        self,
        domain: u128,
        msg: &[u8],
        tag: &[u8; 16],
    ) -> Result<(), CwMacError> {
        let h = poly_hash_bytes_checked(self.r.raw_internal(), domain, msg)?;
        let raw_tag = u128::from_be_bytes(*tag);
        if raw_tag >= PRIME_P {
            return Err(CwMacError::NonCanonicalTag);
        }
        let expected = add_mod(h, self.s.raw_internal()).to_be_bytes();
        if ct_eq_16(&expected, tag) {
            Ok(())
        } else {
            Err(CwMacError::InvalidTag)
        }
    }

    /// Authenticate `msg` bound to a full [`ReplayContext`] (injective 34-byte prefix + domain).
    pub fn mac_context_bytes(
        self,
        ctx: &ReplayContext,
        msg: &[u8],
    ) -> Result<[u8; 16], CwMacError> {
        let prefix = ctx.to_canonical_bytes();
        let h = poly_hash_two_slices(self.r.raw_internal(), ctx.domain_u128(), &prefix, msg);
        let tag = add_mod(h, self.s.raw_internal());
        Ok(tag.to_be_bytes())
    }

    /// Verify a [`ReplayContext`]-bound big-endian 16-byte MAC tag in constant time, consuming `self`.
    pub fn verify_context_bytes(
        self,
        ctx: &ReplayContext,
        msg: &[u8],
        tag: &[u8; 16],
    ) -> Result<(), CwMacError> {
        let raw_tag = u128::from_be_bytes(*tag);
        if raw_tag >= PRIME_P {
            return Err(CwMacError::NonCanonicalTag);
        }
        let prefix = ctx.to_canonical_bytes();
        let h = poly_hash_two_slices(self.r.raw_internal(), ctx.domain_u128(), &prefix, msg);
        let expected = add_mod(h, self.s.raw_internal()).to_be_bytes();
        if ct_eq_16(&expected, tag) {
            Ok(())
        } else {
            Err(CwMacError::InvalidTag)
        }
    }

    /// Authenticate `msg` bound to a fixed-width structured `prefix` and canonical `domain`,
    /// consuming `self` (`F-08` injective channel/sequence binding without XOR folding).
    pub(crate) fn mac_prefixed_bytes(
        self,
        domain: u128,
        prefix: &[u8],
        msg: &[u8],
    ) -> Result<[u8; 16], CwMacError> {
        if !is_canonical(domain) {
            return Err(CwMacError::NonCanonicalInput);
        }
        let h = poly_hash_two_slices(self.r.raw_internal(), domain, prefix, msg);
        let tag = add_mod(h, self.s.raw_internal());
        Ok(tag.to_be_bytes())
    }

    /// Verify a big-endian 16-byte MAC tag over `(domain, prefix, msg)` in constant time,
    /// consuming `self` (`F-08`).
    pub(crate) fn verify_prefixed_bytes(
        self,
        domain: u128,
        prefix: &[u8],
        msg: &[u8],
        tag: &[u8; 16],
    ) -> Result<(), CwMacError> {
        if !is_canonical(domain) {
            return Err(CwMacError::NonCanonicalInput);
        }
        let raw_tag = u128::from_be_bytes(*tag);
        if raw_tag >= PRIME_P {
            return Err(CwMacError::NonCanonicalTag);
        }
        let h = poly_hash_two_slices(self.r.raw_internal(), domain, prefix, msg);
        let expected = add_mod(h, self.s.raw_internal()).to_be_bytes();
        if ct_eq_16(&expected, tag) {
            Ok(())
        } else {
            Err(CwMacError::InvalidTag)
        }
    }

    /// Authenticate canonical field elements under canonical `domain` (leading monic sentinel `2`).
    pub fn mac_elems(self, domain: u128, elems: &[u128]) -> Result<u128, CwMacError> {
        let h = poly_hash_elems_checked(self.r.raw_internal(), domain, elems)?;
        Ok(add_mod(h, self.s.raw_internal()))
    }

    /// Verify a field-element MAC tag in constant time, consuming `self`.
    pub fn verify_elems(
        self,
        domain: u128,
        elems: &[u128],
        tag: u128,
    ) -> Result<(), CwMacError> {
        let h = poly_hash_elems_checked(self.r.raw_internal(), domain, elems)?;
        if tag >= PRIME_P {
            return Err(CwMacError::NonCanonicalTag);
        }
        let expected = add_mod(h, self.s.raw_internal());
        if ct_eq_16(&expected.to_le_bytes(), &tag.to_le_bytes()) {
            Ok(())
        } else {
            Err(CwMacError::InvalidTag)
        }
    }
}

impl ZeroizeSlot for OneTimeCwKey {
    fn zeroize_in_place(&mut self) {
        self.r.zeroize_in_place();
        self.s.zeroize_in_place();
    }
}

impl Drop for OneTimeCwKey {
    fn drop(&mut self) {
        self.zeroize_in_place();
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
    use crate::domains::DomainTag;

    #[test]
    fn test_cw_mac_context_and_monic_sentinel() {
        let ctx1 = ReplayContext::new(1, 0, 10, 0, DomainTag::ManifestStorageMac);
        let ctx2 = ReplayContext::new(2, 0, 10, 0, DomainTag::ManifestStorageMac);

        let tag = OneTimeCwKey::new(777, 888)
            .unwrap()
            .mac_context_bytes(&ctx1, b"manifest-body")
            .unwrap();
        assert!(
            OneTimeCwKey::new(777, 888)
                .unwrap()
                .verify_context_bytes(&ctx1, b"manifest-body", &tag)
                .is_ok()
        );
        assert_eq!(
            OneTimeCwKey::new(777, 888)
                .unwrap()
                .verify_context_bytes(&ctx2, b"manifest-body", &tag),
            Err(CwMacError::InvalidTag)
        );
        assert_eq!(OneTimeCwKey::new(0, 1).unwrap_err(), CwMacError::NonCanonicalKey);
        assert_eq!(
            OneTimeCwKey::new(PRIME_P, 1).unwrap_err(),
            CwMacError::NonCanonicalKey
        );

        let t0 = OneTimeCwKey::new(19, 23)
            .unwrap()
            .mac_bytes(0, b"abc")
            .unwrap();
        let t1 = OneTimeCwKey::new(19, 23)
            .unwrap()
            .mac_bytes(1, b"abc")
            .unwrap();
        assert_ne!(t0, t1);
    }
}
