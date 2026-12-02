//! Deterministic Offline Addresses (`vrnm1...` / `tvrnm1...`) and Pure-Rust BIP-350 Bech32m
//! Codec for Vernam (`VRNM`).
//!
//! Zero external crates, zero `unsafe` code.
//!
//! # Offline Receiving & Zero-Registration Security
//! - A [`VernamAddress`] is a 32-byte deterministic commitment derived strictly offline:
//!   * For `AuthTier::OtsHash` / `AuthTier::HybridDual` (Minicrypt hash-based):
//!     `SHA3_256(b"VRNM_ADDR_V1" || ots_pubkey_bytes)`.
//!   * For pure-IT `AuthTier::ItUss` accounts (zero-hash option):
//!     `VernamAddress::from_raw([u8; 32])` or deterministic field-tag commitment.
//! - Funds can be sent to a `vrnm1...` address **before the recipient has ever touched the
//!   internet**, completely eliminating sequential `u32` account squatting and server-side
//!   account registration.

use std::error::Error;
use std::fmt;
use std::str::FromStr;

use crate::keccak::sha3_256;

/// BIP-350 Bech32m checksum final constant (`0x2bc830a3`, distinct from legacy Bech32 `1`).
const BECH32M_CONST: u32 = 0x2BC8_30A3;

/// Bech32/Bech32m 32-character alphabet (excludes `1`, `b`, `i`, `o` to prevent visual ambiguity).
const CHARSET: &[u8; 32] = b"qpzry9x8gf2tvdw0s3jn54khce6mua7l";

/// Address format version tag encoded as the leading 5-bit version digit in Bech32m strings.
pub const VERNAM_ADDRESS_VERSION: u8 = 1;

/// Domain prefix for `SHA3-256` address derivation from an `OtsPublicKey`.
const ADDR_DOMAIN_V1: &[u8] = b"VRNM_ADDR_V1";

/// Vernam network identifier governing Bech32m HRP (`vrnm` / `tvrnm`) and canonical `chain_id`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Network {
    Mainnet,
    Testnet,
}

impl Network {
    /// Bech32m human-readable part (HRP).
    #[inline]
    pub const fn hrp(&self) -> &'static str {
        match self {
            Self::Mainnet => "vrnm",
            Self::Testnet => "tvrnm",
        }
    }

    /// Canonical replay-protection `chain_id` bound into every transaction signature.
    #[inline]
    pub const fn chain_id(&self) -> u64 {
        match self {
            Self::Mainnet => 1,
            Self::Testnet => 1_001,
        }
    }

    /// Compact 1-byte wire tag.
    #[inline]
    pub const fn to_u8(&self) -> u8 {
        match self {
            Self::Mainnet => 1,
            Self::Testnet => 2,
        }
    }

    /// Decode from 1-byte wire tag.
    #[inline]
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::Mainnet),
            2 => Some(Self::Testnet),
            _ => None,
        }
    }

    /// Match a lowercase HRP back to a [`Network`].
    pub fn from_hrp(hrp: &str) -> Option<Self> {
        match hrp {
            "vrnm" => Some(Self::Mainnet),
            "tvrnm" => Some(Self::Testnet),
            _ => None,
        }
    }
}

impl fmt::Display for Network {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Mainnet => f.write_str("mainnet"),
            Self::Testnet => f.write_str("testnet"),
        }
    }
}

/// Errors returned by Bech32m and [`VernamAddress`] encoding/decoding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AddressError {
    /// Input string is empty, too long, or contains out-of-range ASCII characters.
    InvalidLengthOrChars(String),
    /// Bech32m forbids mixing uppercase and lowercase characters in a single string.
    MixedCase,
    /// Missing `'1'` separator or invalid HRP/data section lengths.
    InvalidSeparator,
    /// Invalid character in Bech32m data part.
    InvalidBech32Char(char),
    /// BIP-350 Bech32m checksum verification failed (typo, corruption, or legacy Bech32 v0).
    InvalidChecksum,
    /// Invalid 5-bit <-> 8-bit bit-group padding.
    InvalidPadding,
    /// Unrecognized human-readable part (expected `"vrnm"` or `"tvrnm"`).
    UnknownHrp(String),
    /// Unsupported address version byte.
    UnsupportedVersion(u8),
    /// Decoded address payload length != 32 bytes.
    InvalidPayloadLen { expected: usize, actual: usize },
    /// Malformed hexadecimal address string.
    InvalidHex(String),
}

impl fmt::Display for AddressError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidLengthOrChars(msg) => write!(f, "invalid Bech32m string: {msg}"),
            Self::MixedCase => write!(f, "Bech32m string mixes uppercase and lowercase characters"),
            Self::InvalidSeparator => write!(f, "invalid Bech32m '1' separator or section length"),
            Self::InvalidBech32Char(c) => write!(f, "invalid Bech32m character '{c}'"),
            Self::InvalidChecksum => write!(f, "invalid BIP-350 Bech32m checksum"),
            Self::InvalidPadding => write!(f, "invalid Bech32m 5-to-8 bit padding"),
            Self::UnknownHrp(h) => write!(f, "unknown Vernam HRP '{h}' (expected 'vrnm' or 'tvrnm')"),
            Self::UnsupportedVersion(v) => write!(f, "unsupported Vernam address version {v}"),
            Self::InvalidPayloadLen { expected, actual } => {
                write!(f, "invalid address payload len {actual} (expected {expected})")
            }
            Self::InvalidHex(msg) => write!(f, "invalid hex address: {msg}"),
        }
    }
}

impl Error for AddressError {}

/// 32-byte deterministic Vernam account address derived offline from a public key or commitment.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VernamAddress(pub [u8; 32]);

impl VernamAddress {
    /// Zero/burn address (`[0u8; 32]`).
    pub const ZERO: Self = Self([0u8; 32]);

    /// Construct directly from 32 raw bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Derive a deterministic 32-byte `VernamAddress` from canonical `OtsPublicKey` bytes
    /// (`SHA3_256(b"VRNM_ADDR_V1" || pubkey_bytes)`).
    pub fn from_pubkey_bytes(pubkey_bytes: &[u8]) -> Self {
        let mut buf = Vec::with_capacity(ADDR_DOMAIN_V1.len() + pubkey_bytes.len());
        buf.extend_from_slice(ADDR_DOMAIN_V1);
        buf.extend_from_slice(pubkey_bytes);
        Self(sha3_256(&buf))
    }

    /// Borrow the raw 32-byte address digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Encode this address as a checksummed BIP-350 Bech32m string (`vrnm1...` or `tvrnm1...`).
    pub fn to_bech32m(&self, network: Network) -> String {
        let mut data5 = Vec::with_capacity(1 + 52);
        data5.push(VERNAM_ADDRESS_VERSION);
        let converted = convert_bits(&self.0, 8, 5, true).expect("8->5 bit conversion is infallible");
        data5.extend_from_slice(&converted);
        encode_bech32m(network.hrp(), &data5).expect("valid Vernam Bech32m encoding")
    }

    /// Decode and strictly verify a BIP-350 Bech32m Vernam address (`vrnm1...` or `tvrnm1...`).
    pub fn from_bech32m(s: &str) -> Result<(Network, Self), AddressError> {
        let (hrp, data5) = decode_bech32m(s)?;
        let Some(network) = Network::from_hrp(&hrp) else {
            return Err(AddressError::UnknownHrp(hrp));
        };
        if data5.is_empty() {
            return Err(AddressError::InvalidPayloadLen {
                expected: 32,
                actual: 0,
            });
        }
        let version = data5[0];
        if version != VERNAM_ADDRESS_VERSION {
            return Err(AddressError::UnsupportedVersion(version));
        }
        let payload = convert_bits(&data5[1..], 5, 8, false)?;
        if payload.len() != 32 {
            return Err(AddressError::InvalidPayloadLen {
                expected: 32,
                actual: payload.len(),
            });
        }
        let mut arr = [0u8; 32];
        arr.copy_from_slice(&payload);
        Ok((network, Self(arr)))
    }

    /// Encode as a 64-character lowercase hex string.
    pub fn to_hex(&self) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(64);
        for &b in &self.0 {
            out.push(HEX[(b >> 4) as usize] as char);
            out.push(HEX[(b & 0x0f) as usize] as char);
        }
        out
    }

    /// Decode a Bech32m address and enforce that its network HRP matches `expected` (closes L-04).
    pub fn from_bech32m_for_network(s: &str, expected: Network) -> Result<Self, AddressError> {
        let (net, addr) = Self::from_bech32m(s)?;
        if net != expected {
            return Err(AddressError::UnknownHrp(format!(
                "expected network {expected} ({}), got {net} ({})",
                expected.hrp(),
                net.hrp()
            )));
        }
        Ok(addr)
    }

    /// Parse either raw 64-char hex (optional `0x` prefix) or Bech32m (strictly enforcing
    /// `expected` network HRP) (closing L-05: raw hex containing `'1'` is detected first).
    pub fn parse_for_network(s: &str, expected: Network) -> Result<Self, AddressError> {
        let trimmed = s.trim();
        let hex_candidate = trimmed
            .strip_prefix("0x")
            .or_else(|| trimmed.strip_prefix("0X"))
            .unwrap_or(trimmed);
        if hex_candidate.len() == 64 && hex_candidate.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Self::from_hex(trimmed);
        }
        if trimmed.starts_with("0x") || trimmed.starts_with("0X") {
            return Self::from_hex(trimmed);
        }
        Self::from_bech32m_for_network(trimmed, expected)
    }

    /// Decode from a 64-character hex string (accepting optional `"0x"` prefix).
    pub fn from_hex(s: &str) -> Result<Self, AddressError> {
        let trimmed = s.trim();
        let hex = trimmed
            .strip_prefix("0x")
            .or_else(|| trimmed.strip_prefix("0X"))
            .unwrap_or(trimmed);
        let bytes = hex.as_bytes();
        if bytes.len() != 64 {
            return Err(AddressError::InvalidHex(format!(
                "expected 64 hex chars, got {}",
                bytes.len()
            )));
        }
        let mut out = [0u8; 32];
        for i in 0..32 {
            let hi = hex_nibble(bytes[i * 2])
                .ok_or_else(|| AddressError::InvalidHex("invalid hex character".into()))?;
            let lo = hex_nibble(bytes[i * 2 + 1])
                .ok_or_else(|| AddressError::InvalidHex("invalid hex character".into()))?;
            out[i] = (hi << 4) | lo;
        }
        Ok(Self(out))
    }

    /// Deterministic transitional mapping into legacy `0..max_accounts` Express/Shielded slots.
    #[inline]
    pub fn legacy_slot_hint(&self, max_accounts: usize) -> u32 {
        if max_accounts == 0 {
            return 0;
        }
        let raw = u64::from_le_bytes(self.0[0..8].try_into().unwrap());
        (raw % (max_accounts as u64)) as u32
    }

    /// Deterministic `(bucket_id, slot_in_bucket)` mapping for Sharded IT-MPC anonymity buckets.
    #[inline]
    pub fn shielded_bucket_slot(&self, num_buckets: usize, bucket_size: usize) -> (usize, usize) {
        if num_buckets == 0 || bucket_size == 0 {
            return (0, 0);
        }
        let b = (u32::from_le_bytes(self.0[0..4].try_into().unwrap()) as usize) % num_buckets;
        let s = (u32::from_le_bytes(self.0[4..8].try_into().unwrap()) as usize) % bucket_size;
        (b, s)
    }
}

impl fmt::Debug for VernamAddress {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "VernamAddress({})", self.to_bech32m(Network::Mainnet))
    }
}

impl fmt::Display for VernamAddress {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_bech32m(Network::Mainnet))
    }
}

impl FromStr for VernamAddress {
    type Err = AddressError;

    /// Parse a Mainnet Bech32m (`vrnm1...`) or 64-character hex address (closing M-18).
    /// Rejects Testnet (`tvrnm1...`) addresses rather than silently discarding the network HRP,
    /// and preserves exact Bech32m validation errors instead of masking them as `InvalidHex`.
    /// For Testnet or explicit network selection, use [`VernamAddress::parse_for_network`].
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse_for_network(s, Network::Mainnet)
    }
}

/// Transitional unified account identifier supporting both offline cryptographic [`VernamAddress`]
/// accounts and legacy `u32` testnet accounts.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AccountKey {
    /// Cryptographic 32-byte offline-generated Vernam address (`vrnm1...`).
    Address(VernamAddress),
    /// Legacy sequential integer account ID (deprecated; retained for backward-compatible tests).
    Legacy(u32),
}

impl AccountKey {
    /// Canonical 33-byte domain-separated representation (closing M-18: 1-byte variant tag
    /// `0x01` for `Address` and `0x02` for `Legacy` prevents any cross-variant collision).
    pub fn to_canonical_bytes(&self) -> [u8; 33] {
        let mut out = [0u8; 33];
        match self {
            Self::Address(a) => {
                out[0] = 0x01;
                out[1..33].copy_from_slice(&a.0);
            }
            Self::Legacy(id) => {
                out[0] = 0x02;
                out[1..17].copy_from_slice(b"VRNM_LEGACY_U32\0");
                out[29..33].copy_from_slice(&id.to_be_bytes());
            }
        }
        out
    }
}

// ============================================================================
// Pure-Rust BIP-350 Bech32m Implementation
// ============================================================================

fn polymod(values: &[u8]) -> u32 {
    const GEN: [u32; 5] = [
        0x3B6A_57B2,
        0x2650_8E6D,
        0x1EA1_19FA,
        0x3D42_33DD,
        0x2A14_62B3,
    ];
    let mut chk: u32 = 1;
    for &v in values {
        let top = chk >> 25;
        chk = ((chk & 0x01FF_FFFF) << 5) ^ (v as u32);
        for (i, &g) in GEN.iter().enumerate() {
            if ((top >> i) & 1) != 0 {
                chk ^= g;
            }
        }
    }
    chk
}

fn hrp_expand(hrp: &str) -> Vec<u8> {
    let bytes = hrp.as_bytes();
    let mut ret = Vec::with_capacity(bytes.len() * 2 + 1);
    for &b in bytes {
        ret.push(b >> 5);
    }
    ret.push(0);
    for &b in bytes {
        ret.push(b & 31);
    }
    ret
}

fn create_bech32m_checksum(hrp: &str, data: &[u8]) -> [u8; 6] {
    let mut values = hrp_expand(hrp);
    values.extend_from_slice(data);
    values.extend_from_slice(&[0u8; 6]);
    let pm = polymod(&values) ^ BECH32M_CONST;
    let mut chk = [0u8; 6];
    for (i, dst) in chk.iter_mut().enumerate() {
        *dst = ((pm >> (5 * (5 - i))) & 31) as u8;
    }
    chk
}

fn verify_bech32m_checksum(hrp: &str, data_with_checksum: &[u8]) -> bool {
    let mut values = hrp_expand(hrp);
    values.extend_from_slice(data_with_checksum);
    polymod(&values) == BECH32M_CONST
}

fn charset_rev(b: u8) -> Option<u8> {
    CHARSET.iter().position(|&c| c == b).map(|p| p as u8)
}

/// Encode `(hrp, data_5bit)` into a lowercase BIP-350 Bech32m string.
pub fn encode_bech32m(hrp: &str, data_5bit: &[u8]) -> Result<String, AddressError> {
    if hrp.is_empty() || hrp.len() > 83 {
        return Err(AddressError::InvalidLengthOrChars("HRP length out of range 1..=83".into()));
    }
    if hrp.bytes().any(|b| !(33..=126).contains(&b)) {
        return Err(AddressError::InvalidLengthOrChars("HRP contains invalid ASCII".into()));
    }
    let hrp_lower = hrp.to_ascii_lowercase();
    let total_len = hrp_lower.len() + 1 + data_5bit.len() + 6;
    if total_len > 90 {
        return Err(AddressError::InvalidLengthOrChars(format!(
            "Bech32m total length {total_len} exceeds 90"
        )));
    }
    if data_5bit.iter().any(|&v| v >= 32) {
        return Err(AddressError::InvalidPadding);
    }

    let chk = create_bech32m_checksum(&hrp_lower, data_5bit);
    let mut out = String::with_capacity(total_len);
    out.push_str(&hrp_lower);
    out.push('1');
    for &d in data_5bit {
        out.push(CHARSET[d as usize] as char);
    }
    for &c in &chk {
        out.push(CHARSET[c as usize] as char);
    }
    Ok(out)
}

/// Decode and strictly verify a BIP-350 Bech32m string, returning `(lowercase_hrp, data_5bit)`.
pub fn decode_bech32m(input: &str) -> Result<(String, Vec<u8>), AddressError> {
    if input.len() < 8 || input.len() > 90 {
        return Err(AddressError::InvalidLengthOrChars(format!(
            "Bech32m length {} outside 8..=90",
            input.len()
        )));
    }
    let mut has_lower = false;
    let mut has_upper = false;
    for b in input.bytes() {
        if !(33..=126).contains(&b) {
            return Err(AddressError::InvalidLengthOrChars("non-printable ASCII byte".into()));
        }
        if b.is_ascii_lowercase() {
            has_lower = true;
        } else if b.is_ascii_uppercase() {
            has_upper = true;
        }
    }
    if has_lower && has_upper {
        return Err(AddressError::MixedCase);
    }

    let lower = input.to_ascii_lowercase();
    let Some(pos) = lower.rfind('1') else {
        return Err(AddressError::InvalidSeparator);
    };
    if pos == 0 || pos + 7 > lower.len() {
        return Err(AddressError::InvalidSeparator);
    }

    let hrp = &lower[..pos];
    let data_part = &lower[pos + 1..];
    let mut data = Vec::with_capacity(data_part.len());
    for ch in data_part.chars() {
        let Some(val) = charset_rev(ch as u8) else {
            return Err(AddressError::InvalidBech32Char(ch));
        };
        data.push(val);
    }

    if !verify_bech32m_checksum(hrp, &data) {
        return Err(AddressError::InvalidChecksum);
    }
    let payload_len = data.len() - 6;
    data.truncate(payload_len);
    Ok((hrp.to_string(), data))
}

/// General base-`2^from_bits` to base-`2^to_bits` bit-group converter (BIP-173 / BIP-350).
pub fn convert_bits(
    data: &[u8],
    from_bits: u32,
    to_bits: u32,
    pad: bool,
) -> Result<Vec<u8>, AddressError> {
    // L-02: Validate bit-width parameters strictly before shifting or dividing.
    if !(1..=8).contains(&from_bits) || !(1..=8).contains(&to_bits) {
        return Err(AddressError::InvalidPadding);
    }
    let mut acc: u32 = 0;
    let mut bits: u32 = 0;
    let maxv: u32 = (1u32 << to_bits) - 1;
    let max_acc: u32 = (1u32 << (from_bits + to_bits - 1)) - 1;
    let total_bits = data
        .len()
        .checked_mul(from_bits as usize)
        .ok_or(AddressError::InvalidPadding)?;
    let mut ret = Vec::with_capacity(total_bits.div_ceil(to_bits as usize));

    for &value in data {
        let v = value as u32;
        if (v >> from_bits) != 0 {
            return Err(AddressError::InvalidPadding);
        }
        acc = ((acc << from_bits) | v) & max_acc;
        bits += from_bits;
        while bits >= to_bits {
            bits -= to_bits;
            ret.push(((acc >> bits) & maxv) as u8);
        }
    }

    if pad {
        if bits > 0 {
            ret.push(((acc << (to_bits - bits)) & maxv) as u8);
        }
    } else if bits >= from_bits || ((acc << (to_bits - bits)) & maxv) != 0 {
        return Err(AddressError::InvalidPadding);
    }
    Ok(ret)
}

#[inline]
fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bip350_bech32m_official_valid_vectors() {
        let valid = [
            "A1LQFN3A",
            "a1lqfn3a",
            "an83characterlonghumanreadablepartthatcontainsthetheexcludedcharactersbioandnumber11sg7hg6",
            "abcdef1l7aum6echk45nj3s0wdvt2fg8x9yrzpqzd3ryx",
            "11llllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllludsr8",
            "split1checkupstagehandshakeupstreamerranterredcaperredlc445v",
            "?1v759aa",
        ];
        for s in valid {
            let (hrp, data) = decode_bech32m(s).unwrap_or_else(|e| panic!("failed {s}: {e}"));
            let reencoded = encode_bech32m(&hrp, &data).expect("reencode");
            assert_eq!(reencoded, s.to_ascii_lowercase());
        }
    }

    #[test]
    fn test_bip350_bech32m_official_invalid_vectors() {
        let invalid = [
            "\u{20}1xj0phk",                     // HRP char out of range (space = 0x20)
            "\u{7f}1g6xzxy",                     // HRP char 0x7f
            "an84characterslonghumanreadablepartthatcontainsthetheexcludedcharactersbioandnumber11d6pts4", // >90 chars
            "qyrz8wqd2c9m",                      // no separator
            "1qyrz8wqd2c9m",                     // empty HRP
            "y1b0jsk6g",                         // invalid data char 'b'
            "lt1igcx5c0",                        // invalid data char 'i'
            "in1muywd",                          // checksum too short
            "mm1crxm3i",                         // invalid char 'i' in checksum
            "au1s5cgom",                         // invalid char 'o' in checksum
            "M1VUXWEZ",                          // checksum computed over uppercase
            "16plkw9",                           // empty HRP
            "1p2gdwpf",                          // empty HRP
            "A1lqfn3a",                          // mixed case
            "A12UEL5L",                          // legacy Bech32 constant (1), NOT Bech32m!
        ];
        for s in invalid {
            assert!(
                decode_bech32m(s).is_err(),
                "BIP-350 invalid vector unexpectedly accepted: {s:?}"
            );
        }
    }

    #[test]
    fn test_vernam_address_offline_derivation_and_typo_rejection() {
        let pk_bytes = [0x42u8; 66];
        let addr = VernamAddress::from_pubkey_bytes(&pk_bytes);

        let main_s = addr.to_bech32m(Network::Mainnet);
        let test_s = addr.to_bech32m(Network::Testnet);
        assert!(main_s.starts_with("vrnm1p"));
        assert!(test_s.starts_with("tvrnm1p"));

        let (net_m, dec_m) = VernamAddress::from_bech32m(&main_s).expect("decode mainnet");
        assert_eq!(net_m, Network::Mainnet);
        assert_eq!(dec_m, addr);

        let (net_t, dec_t) = VernamAddress::from_bech32m(&test_s).expect("decode testnet");
        assert_eq!(net_t, Network::Testnet);
        assert_eq!(dec_t, addr);

        // Uppercase roundtrip (QR alphanumeric mode) succeeds; mixed case fails!
        let upper = main_s.to_ascii_uppercase();
        assert_eq!(VernamAddress::from_bech32m(&upper).unwrap().1, addr);
        let mut mixed = main_s.clone().into_bytes();
        mixed[0] = b'V';
        assert_eq!(
            VernamAddress::from_bech32m(&String::from_utf8(mixed).unwrap()),
            Err(AddressError::MixedCase)
        );

        // Flip ANY single character in the data/checksum portion -> BCH checksum MUST catch it!
        let bytes = main_s.as_bytes();
        for i in 5..bytes.len() {
            let mut mutated = bytes.to_vec();
            mutated[i] = if mutated[i] == b'q' { b'p' } else { b'q' };
            let bad = String::from_utf8(mutated).unwrap();
            assert!(
                VernamAddress::from_bech32m(&bad).is_err(),
                "failed to detect single-char typo at pos {i}"
            );
        }

        // Hex roundtrip & FromStr support.
        let hex_s = addr.to_hex();
        assert_eq!(hex_s.len(), 64);
        assert_eq!(VernamAddress::from_hex(&hex_s).unwrap(), addr);
        assert_eq!(main_s.parse::<VernamAddress>().unwrap(), addr);
    }

    #[test]
    fn test_l02_convert_bits_rejects_out_of_range_bit_widths() {
        assert_eq!(convert_bits(&[0x12], 0, 5, true), Err(AddressError::InvalidPadding));
        assert_eq!(convert_bits(&[0x12], 8, 0, true), Err(AddressError::InvalidPadding));
        assert_eq!(convert_bits(&[0x12], 9, 5, true), Err(AddressError::InvalidPadding));
        assert_eq!(convert_bits(&[0x12], 5, 9, false), Err(AddressError::InvalidPadding));
        assert_eq!(convert_bits(&[0xAB, 0xCD], 8, 5, true).is_ok(), true);
    }

    #[test]
    fn test_m18_account_key_domain_separation_and_from_str_network_check() {
        // Craft a raw address with the legacy prefix bytes; domain tag MUST prevent collision.
        let mut colliding_raw = [0u8; 32];
        colliding_raw[0..16].copy_from_slice(b"VRNM_LEGACY_U32\0");
        colliding_raw[28..32].copy_from_slice(&42u32.to_be_bytes());
        let addr_key = AccountKey::Address(VernamAddress::from_bytes(colliding_raw));
        let legacy_key = AccountKey::Legacy(42);
        assert_ne!(addr_key.to_canonical_bytes(), legacy_key.to_canonical_bytes());
        assert_eq!(addr_key.to_canonical_bytes()[0], 0x01);
        assert_eq!(legacy_key.to_canonical_bytes()[0], 0x02);

        // FromStr rejects testnet addresses instead of discarding the network HRP, and preserves
        // Bech32m checksum/format errors rather than masking them as InvalidHex.
        let addr = VernamAddress::from_bytes([0x55u8; 32]);
        let test_s = addr.to_bech32m(Network::Testnet);
        assert!(matches!(test_s.parse::<VernamAddress>(), Err(AddressError::UnknownHrp(_))));

        let main_s = addr.to_bech32m(Network::Mainnet);
        let mut bad_chk = main_s.clone().into_bytes();
        let last = bad_chk.len() - 1;
        bad_chk[last] = if bad_chk[last] == b'q' { b'p' } else { b'q' };
        let bad_s = String::from_utf8(bad_chk).unwrap();
        assert_eq!(bad_s.parse::<VernamAddress>(), Err(AddressError::InvalidChecksum));
    }
}
