//! Crypto-agile versioned suite registry and strictly domain-separated digest framing
//! (`#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation).
//!
//! Guarantees that distinct `(CryptoSuiteId, DomainTag)` pairs always produce disjoint
//! canonical preimages with explicit version and payload-length framing, preventing
//! cross-suite replay, suffix collisions, and suite downgrade attacks.

use crate::domains::{DomainError, DomainTag, ReplayContext};
use crate::keccak256::{SHA3_256_BYTES, Sha3_256};

/// Current canonical framing protocol version for crypto-suite domain separation.
pub const CRYPTO_SUITE_PROTOCOL_VERSION: u16 = 1;

/// Fixed 16-byte ASCII framing magic prefix (`VRNM-SUITE-V6-01`).
pub const CRYPTO_SUITE_FRAMING_MAGIC: [u8; 16] = *b"VRNM-SUITE-V6-01";

/// Fixed canonical header size in bytes:
/// `magic(16) + version(2) + suite_id(2) + domain_tag(8) + payload_len(8) = 36`.
pub const CRYPTO_SUITE_HEADER_BYTES: usize = 36;

/// Fixed canonical context-bound header size in bytes:
/// `magic(16) + version(2) + suite_id(2) + replay_ctx(34) + payload_len(8) = 62`.
pub const CRYPTO_SUITE_CONTEXT_HEADER_BYTES: usize = 62;

/// Errors returned by crypto-suite parsing, downgrade validation, or header decoding.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CryptoSuiteError {
    /// Suite discriminant `0` is permanently reserved and forbidden.
    ZeroSuiteId,
    /// Unknown or unregistered crypto-suite identifier.
    UnknownSuiteId(u16),
    /// Framing version is zero or outside the active policy's allowed version range.
    UnsupportedVersion(u16),
    /// Presented suite has lower security rank than the minimum active suite.
    SuiteDowngrade {
        active: CryptoSuiteId,
        requested: CryptoSuiteId,
    },
    /// Presented suite is not permitted by the policy bitmask.
    SuiteNotAllowed {
        allowed_mask: u32,
        requested: CryptoSuiteId,
    },
    /// Header magic bytes did not match [`CRYPTO_SUITE_FRAMING_MAGIC`].
    InvalidHeaderMagic,
    /// Embedded domain tag was invalid or unknown.
    InvalidDomainTag(DomainError),
    /// Policy configuration was invalid (e.g., `min_version == 0` or `min_version > max_version`).
    InvalidPolicy,
}

/// Versioned cryptographic suite identifiers for Vernam v6.0 crypto-agility.
///
/// Discriminants are strictly non-zero and permanently assigned so future PQ suites
/// can be added without renumbering or colliding with legacy suites.
#[repr(u16)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CryptoSuiteId {
    /// Pure hash-based WOTS+ / Merkle PQ baseline over NIST FIPS 202 `SHA3-256`.
    WotsSha3_256 = 1,
    /// Hybrid WOTS+ `SHA3-256` paired with Universal Signature Scheme (USS) dual-PQ binding.
    HybridWotsUss = 2,
}

impl CryptoSuiteId {
    /// Decode a raw `u16` wire discriminant into a validated [`CryptoSuiteId`].
    #[inline]
    pub const fn from_u16(raw: u16) -> Result<Self, CryptoSuiteError> {
        match raw {
            0 => Err(CryptoSuiteError::ZeroSuiteId),
            1 => Ok(Self::WotsSha3_256),
            2 => Ok(Self::HybridWotsUss),
            other => Err(CryptoSuiteError::UnknownSuiteId(other)),
        }
    }

    /// Return the stable canonical `u16` wire discriminant.
    #[inline(always)]
    pub const fn as_u16(self) -> u16 {
        self as u16
    }

    /// Return the monotonic security rank used to enforce anti-downgrade rules.
    #[inline(always)]
    pub const fn security_rank(self) -> u16 {
        match self {
            Self::WotsSha3_256 => 1,
            Self::HybridWotsUss => 2,
        }
    }

    /// Return the single-bit mask representing this suite inside a policy bitmask.
    #[inline(always)]
    pub const fn policy_bit(self) -> u32 {
        1u32 << (self as u16)
    }

    /// Verify that `presented` does not downgrade below `min_required`.
    #[inline]
    pub const fn validate_no_downgrade(
        min_required: Self,
        presented: Self,
    ) -> Result<Self, CryptoSuiteError> {
        if presented.security_rank() < min_required.security_rank() {
            return Err(CryptoSuiteError::SuiteDowngrade {
                active: min_required,
                requested: presented,
            });
        }
        Ok(presented)
    }
}

/// Versioned crypto-suite acceptance policy enforcing allowed suite masks and anti-downgrade.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CryptoSuitePolicy {
    min_version: u16,
    max_version: u16,
    min_suite: CryptoSuiteId,
    allowed_suites_mask: u32,
}

impl CryptoSuitePolicy {
    /// Construct a validated [`CryptoSuitePolicy`].
    pub const fn new(
        min_version: u16,
        max_version: u16,
        min_suite: CryptoSuiteId,
        allowed_suites_mask: u32,
    ) -> Result<Self, CryptoSuiteError> {
        if min_version == 0 || min_version > max_version {
            return Err(CryptoSuiteError::InvalidPolicy);
        }
        if (allowed_suites_mask & min_suite.policy_bit()) == 0 {
            return Err(CryptoSuiteError::InvalidPolicy);
        }
        Ok(Self {
            min_version,
            max_version,
            min_suite,
            allowed_suites_mask,
        })
    }

    /// Default v6.0 policy accepting both `WotsSha3_256` and `HybridWotsUss` at protocol v1.
    #[inline]
    pub const fn default_v6() -> Self {
        Self {
            min_version: CRYPTO_SUITE_PROTOCOL_VERSION,
            max_version: CRYPTO_SUITE_PROTOCOL_VERSION,
            min_suite: CryptoSuiteId::WotsSha3_256,
            allowed_suites_mask: CryptoSuiteId::WotsSha3_256.policy_bit()
                | CryptoSuiteId::HybridWotsUss.policy_bit(),
        }
    }

    /// Strict hybrid policy rejecting downgrade to single-suite `WotsSha3_256`.
    #[inline]
    pub const fn strict_hybrid_v6() -> Self {
        Self {
            min_version: CRYPTO_SUITE_PROTOCOL_VERSION,
            max_version: CRYPTO_SUITE_PROTOCOL_VERSION,
            min_suite: CryptoSuiteId::HybridWotsUss,
            allowed_suites_mask: CryptoSuiteId::HybridWotsUss.policy_bit(),
        }
    }

    #[inline(always)]
    pub const fn min_version(&self) -> u16 {
        self.min_version
    }

    #[inline(always)]
    pub const fn max_version(&self) -> u16 {
        self.max_version
    }

    #[inline(always)]
    pub const fn min_suite(&self) -> CryptoSuiteId {
        self.min_suite
    }

    #[inline(always)]
    pub const fn allowed_suites_mask(&self) -> u32 {
        self.allowed_suites_mask
    }

    /// Validate a wire `(version, raw_suite)` pair against this policy.
    pub const fn validate(&self, version: u16, raw_suite: u16) -> Result<CryptoSuiteId, CryptoSuiteError> {
        if version < self.min_version || version > self.max_version {
            return Err(CryptoSuiteError::UnsupportedVersion(version));
        }
        let suite = match CryptoSuiteId::from_u16(raw_suite) {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        if (self.allowed_suites_mask & suite.policy_bit()) == 0 {
            return Err(CryptoSuiteError::SuiteNotAllowed {
                allowed_mask: self.allowed_suites_mask,
                requested: suite,
            });
        }
        CryptoSuiteId::validate_no_downgrade(self.min_suite, suite)
    }
}

/// Decoded canonical suite-domain framing header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SuiteDomainHeader {
    pub version: u16,
    pub suite: CryptoSuiteId,
    pub domain_tag: DomainTag,
    pub payload_len: u64,
}

/// Encode the injective 36-byte fixed-width suite-domain framing header:
/// `magic(16) || version_le(2) || suite_id_le(2) || domain_tag_le(8) || payload_len_le(8)`.
pub const fn encode_suite_domain_header(
    version: u16,
    suite: CryptoSuiteId,
    domain_tag: DomainTag,
    payload_len: u64,
) -> [u8; CRYPTO_SUITE_HEADER_BYTES] {
    let mut out = [0u8; CRYPTO_SUITE_HEADER_BYTES];
    let ver = version.to_le_bytes();
    let sid = suite.as_u16().to_le_bytes();
    let dom = domain_tag.as_u64().to_le_bytes();
    let plen = payload_len.to_le_bytes();

    let mut i = 0usize;
    while i < 16 {
        out[i] = CRYPTO_SUITE_FRAMING_MAGIC[i];
        i += 1;
    }
    out[16] = ver[0];
    out[17] = ver[1];
    out[18] = sid[0];
    out[19] = sid[1];

    let mut j = 0usize;
    while j < 8 {
        out[20 + j] = dom[j];
        out[28 + j] = plen[j];
        j += 1;
    }
    out
}

/// Decode and validate a 36-byte canonical suite-domain framing header.
///
/// Demonstrates left-invertibility (injectivity) of [`encode_suite_domain_header`].
pub const fn decode_suite_domain_header(
    bytes: &[u8; CRYPTO_SUITE_HEADER_BYTES],
) -> Result<SuiteDomainHeader, CryptoSuiteError> {
    let mut i = 0usize;
    while i < 16 {
        if bytes[i] != CRYPTO_SUITE_FRAMING_MAGIC[i] {
            return Err(CryptoSuiteError::InvalidHeaderMagic);
        }
        i += 1;
    }
    let version = u16::from_le_bytes([bytes[16], bytes[17]]);
    if version == 0 {
        return Err(CryptoSuiteError::UnsupportedVersion(0));
    }
    let raw_suite = u16::from_le_bytes([bytes[18], bytes[19]]);
    let suite = match CryptoSuiteId::from_u16(raw_suite) {
        Ok(s) => s,
        Err(e) => return Err(e),
    };
    let raw_domain = u64::from_le_bytes([
        bytes[20], bytes[21], bytes[22], bytes[23], bytes[24], bytes[25], bytes[26], bytes[27],
    ]);
    let domain_tag = match DomainTag::from_u64(raw_domain) {
        Ok(d) => d,
        Err(e) => return Err(CryptoSuiteError::InvalidDomainTag(e)),
    };
    let payload_len = u64::from_le_bytes([
        bytes[28], bytes[29], bytes[30], bytes[31], bytes[32], bytes[33], bytes[34], bytes[35],
    ]);
    Ok(SuiteDomainHeader {
        version,
        suite,
        domain_tag,
        payload_len,
    })
}

/// Compute the strictly domain-separated `SHA3-256` digest for `(suite, domain_tag, payload)`
/// at [`CRYPTO_SUITE_PROTOCOL_VERSION`].
///
/// Preimage framing:
/// `VRNM-SUITE-V6-01 || version(2B) || suite_id(2B) || domain_tag(8B) || payload_len(8B) || payload`.
#[inline]
pub fn suite_domain_digest(
    suite: CryptoSuiteId,
    domain_tag: DomainTag,
    payload: &[u8],
) -> [u8; SHA3_256_BYTES] {
    let header = encode_suite_domain_header(
        CRYPTO_SUITE_PROTOCOL_VERSION,
        suite,
        domain_tag,
        payload.len() as u64,
    );
    let mut hasher = Sha3_256::new();
    hasher.update(&header);
    hasher.update(payload);
    hasher.finalize()
}

/// Compute a versioned, policy-checked domain-separated `SHA3-256` digest.
pub fn suite_domain_digest_checked(
    policy: &CryptoSuitePolicy,
    version: u16,
    raw_suite: u16,
    domain_tag: DomainTag,
    payload: &[u8],
) -> Result<[u8; SHA3_256_BYTES], CryptoSuiteError> {
    let suite = policy.validate(version, raw_suite)?;
    let header = encode_suite_domain_header(version, suite, domain_tag, payload.len() as u64);
    let mut hasher = Sha3_256::new();
    hasher.update(&header);
    hasher.update(payload);
    Ok(hasher.finalize())
}

/// Compute the full [`ReplayContext`]-bound suite-separated `SHA3-256` digest.
///
/// Binds `chain_id`, `shard_id`, `epoch`, `pool_id`, `domain`, `suite`, protocol version,
/// and exact `payload.len()` into a single unambiguous canonical sponge preimage.
pub fn suite_domain_digest_with_context(
    suite: CryptoSuiteId,
    ctx: &ReplayContext,
    payload: &[u8],
) -> [u8; SHA3_256_BYTES] {
    let ctx_bytes = ctx.to_canonical_bytes();
    let ver = CRYPTO_SUITE_PROTOCOL_VERSION.to_le_bytes();
    let sid = suite.as_u16().to_le_bytes();
    let plen = (payload.len() as u64).to_le_bytes();

    let mut header = [0u8; CRYPTO_SUITE_CONTEXT_HEADER_BYTES];
    let mut i = 0usize;
    while i < 16 {
        header[i] = CRYPTO_SUITE_FRAMING_MAGIC[i];
        i += 1;
    }
    header[16] = ver[0];
    header[17] = ver[1];
    header[18] = sid[0];
    header[19] = sid[1];
    let mut j = 0usize;
    while j < ctx_bytes.len() {
        header[20 + j] = ctx_bytes[j];
        j += 1;
    }
    let mut k = 0usize;
    while k < 8 {
        header[54 + k] = plen[k];
        k += 1;
    }

    let mut hasher = Sha3_256::new();
    hasher.update(&header);
    hasher.update(payload);
    hasher.finalize()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_suite_id_parsing_and_anti_downgrade() {
        assert_eq!(CryptoSuiteId::from_u16(0), Err(CryptoSuiteError::ZeroSuiteId));
        assert_eq!(CryptoSuiteId::from_u16(1), Ok(CryptoSuiteId::WotsSha3_256));
        assert_eq!(CryptoSuiteId::from_u16(2), Ok(CryptoSuiteId::HybridWotsUss));
        assert_eq!(
            CryptoSuiteId::from_u16(3),
            Err(CryptoSuiteError::UnknownSuiteId(3))
        );

        assert_eq!(
            CryptoSuiteId::validate_no_downgrade(
                CryptoSuiteId::WotsSha3_256,
                CryptoSuiteId::HybridWotsUss,
            ),
            Ok(CryptoSuiteId::HybridWotsUss)
        );
        assert_eq!(
            CryptoSuiteId::validate_no_downgrade(
                CryptoSuiteId::HybridWotsUss,
                CryptoSuiteId::WotsSha3_256,
            ),
            Err(CryptoSuiteError::SuiteDowngrade {
                active: CryptoSuiteId::HybridWotsUss,
                requested: CryptoSuiteId::WotsSha3_256,
            })
        );
    }

    #[test]
    fn test_policy_validation_and_downgrade_rejection() {
        let default_pol = CryptoSuitePolicy::default_v6();
        assert_eq!(default_pol.validate(1, 1), Ok(CryptoSuiteId::WotsSha3_256));
        assert_eq!(default_pol.validate(1, 2), Ok(CryptoSuiteId::HybridWotsUss));
        assert_eq!(
            default_pol.validate(0, 1),
            Err(CryptoSuiteError::UnsupportedVersion(0))
        );
        assert_eq!(
            default_pol.validate(2, 1),
            Err(CryptoSuiteError::UnsupportedVersion(2))
        );

        let strict_pol = CryptoSuitePolicy::strict_hybrid_v6();
        assert_eq!(strict_pol.validate(1, 2), Ok(CryptoSuiteId::HybridWotsUss));
        assert!(matches!(
            strict_pol.validate(1, 1),
            Err(CryptoSuiteError::SuiteNotAllowed { .. })
        ));

        // Policy allowing both bits but setting min_suite = HybridWotsUss catches downgrade directly
        let both_mask =
            CryptoSuiteId::WotsSha3_256.policy_bit() | CryptoSuiteId::HybridWotsUss.policy_bit();
        let upgrade_pol =
            CryptoSuitePolicy::new(1, 2, CryptoSuiteId::HybridWotsUss, both_mask).unwrap();
        assert_eq!(
            upgrade_pol.validate(1, 1),
            Err(CryptoSuiteError::SuiteDowngrade {
                active: CryptoSuiteId::HybridWotsUss,
                requested: CryptoSuiteId::WotsSha3_256,
            })
        );
        assert_eq!(upgrade_pol.validate(2, 2), Ok(CryptoSuiteId::HybridWotsUss));
    }

    #[test]
    fn test_header_injective_roundtrip() {
        let hdr = encode_suite_domain_header(
            CRYPTO_SUITE_PROTOCOL_VERSION,
            CryptoSuiteId::HybridWotsUss,
            DomainTag::BftHeaderFinality,
            42,
        );
        let decoded = decode_suite_domain_header(&hdr).unwrap();
        assert_eq!(decoded.version, CRYPTO_SUITE_PROTOCOL_VERSION);
        assert_eq!(decoded.suite, CryptoSuiteId::HybridWotsUss);
        assert_eq!(decoded.domain_tag, DomainTag::BftHeaderFinality);
        assert_eq!(decoded.payload_len, 42);

        let mut bad_magic = hdr;
        bad_magic[0] ^= 0xFF;
        assert_eq!(
            decode_suite_domain_header(&bad_magic),
            Err(CryptoSuiteError::InvalidHeaderMagic)
        );
    }

    #[test]
    fn test_suite_domain_digest_separation() {
        let payload = b"vernam-v6-modular-tx-payload";
        let d_wots = suite_domain_digest(
            CryptoSuiteId::WotsSha3_256,
            DomainTag::ExpressTxAuth,
            payload,
        );
        let d_hybrid = suite_domain_digest(
            CryptoSuiteId::HybridWotsUss,
            DomainTag::ExpressTxAuth,
            payload,
        );
        let d_other_domain = suite_domain_digest(
            CryptoSuiteId::WotsSha3_256,
            DomainTag::ShieldWithdrawAuth,
            payload,
        );
        let d_other_payload = suite_domain_digest(
            CryptoSuiteId::WotsSha3_256,
            DomainTag::ExpressTxAuth,
            b"vernam-v6-modular-tx-payload!",
        );

        assert_ne!(d_wots, d_hybrid);
        assert_ne!(d_wots, d_other_domain);
        assert_ne!(d_hybrid, d_other_domain);
        assert_ne!(d_wots, d_other_payload);

        // Checked digest matches unchecked digest for protocol v1
        let pol = CryptoSuitePolicy::default_v6();
        let d_checked = suite_domain_digest_checked(
            &pol,
            CRYPTO_SUITE_PROTOCOL_VERSION,
            CryptoSuiteId::HybridWotsUss.as_u16(),
            DomainTag::ExpressTxAuth,
            payload,
        )
        .unwrap();
        assert_eq!(d_checked, d_hybrid);
    }

    #[test]
    fn test_suite_domain_digest_with_replay_context_separation() {
        let ctx1 = ReplayContext::new(1, 0, 10, 0, DomainTag::ExpressTxAuth);
        let ctx2 = ReplayContext::new(1, 1, 10, 0, DomainTag::ExpressTxAuth);
        let p = b"same-payload";
        let h1 = suite_domain_digest_with_context(CryptoSuiteId::WotsSha3_256, &ctx1, p);
        let h2 = suite_domain_digest_with_context(CryptoSuiteId::HybridWotsUss, &ctx1, p);
        let h3 = suite_domain_digest_with_context(CryptoSuiteId::WotsSha3_256, &ctx2, p);
        assert_ne!(h1, h2);
        assert_ne!(h1, h3);
        assert_ne!(h2, h3);
    }
}
