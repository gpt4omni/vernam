//! Centralized domain-separation tag registry and mandatory `ReplayContext`
//! with injective fixed-size canonical encoding (`#![no_std]`, `#![forbid(unsafe_code)]`).

use crate::field::PublicField;

/// Canonical fixed byte length of an encoded [`ReplayContext`]:
/// `chain_id(8) + shard_id(2) + epoch(8) + pool_id(8) + domain(8) = 34` bytes.
pub const REPLAY_CONTEXT_BYTES: usize = 34;

/// Errors returned when decoding a [`DomainTag`] or [`ReplayContext`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DomainError {
    /// Unknown or reserved domain tag discriminant.
    UnknownDomainTag(u64),
    /// Context mismatch against expected domain, chain, shard, epoch, or pool.
    ContextMismatch,
}

/// Exhaustive protocol-wide domain separator registry.
///
/// Every transaction, BFT vote, quorum certificate, boot ack, CW-MAC, WAL record,
/// QKD control message, and fraud certificate MUST bind to a unique [`DomainTag`].
#[repr(u64)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DomainTag {
    ExpressTxAuth = 1,
    CreateAndFundAccountAuth = 2,
    ShieldDepositAuth = 3,
    ShieldWithdrawAuth = 4,
    MintSubsidyAuth = 5,
    BftVotePrepare = 6,
    BftVoteCommit = 7,
    BftHeaderFinality = 8,
    BootStatusAck = 9,
    CwStateDigestLo = 10,
    CwStateDigestHi = 11,
    ManifestStorageMac = 12,
    OtsWalRecordMac = 13,
    QkdControlPlaneMac = 14,
    FraudCertState = 15,
    FraudCertSpdzBlame = 16,
    FraudCertTurnstile = 17,
    AgiIntentAuth = 18,
    PopSubmissionAuth = 19,
    StreamChannelTick = 20,
    OtpChannelFrame = 21,
    BondStakeAuth = 22,
    UnbondStakeAuth = 23,
}

impl DomainTag {
    /// Convert a raw `u64` discriminant into a validated [`DomainTag`].
    pub const fn from_u64(raw: u64) -> Result<Self, DomainError> {
        match raw {
            1 => Ok(Self::ExpressTxAuth),
            2 => Ok(Self::CreateAndFundAccountAuth),
            3 => Ok(Self::ShieldDepositAuth),
            4 => Ok(Self::ShieldWithdrawAuth),
            5 => Ok(Self::MintSubsidyAuth),
            6 => Ok(Self::BftVotePrepare),
            7 => Ok(Self::BftVoteCommit),
            8 => Ok(Self::BftHeaderFinality),
            9 => Ok(Self::BootStatusAck),
            10 => Ok(Self::CwStateDigestLo),
            11 => Ok(Self::CwStateDigestHi),
            12 => Ok(Self::ManifestStorageMac),
            13 => Ok(Self::OtsWalRecordMac),
            14 => Ok(Self::QkdControlPlaneMac),
            15 => Ok(Self::FraudCertState),
            16 => Ok(Self::FraudCertSpdzBlame),
            17 => Ok(Self::FraudCertTurnstile),
            18 => Ok(Self::AgiIntentAuth),
            19 => Ok(Self::PopSubmissionAuth),
            20 => Ok(Self::StreamChannelTick),
            21 => Ok(Self::OtpChannelFrame),
            22 => Ok(Self::BondStakeAuth),
            23 => Ok(Self::UnbondStakeAuth),
            other => Err(DomainError::UnknownDomainTag(other)),
        }
    }

    #[inline(always)]
    pub const fn as_u64(self) -> u64 {
        self as u64
    }

    #[inline(always)]
    pub const fn as_field(self) -> PublicField {
        PublicField::from_u64(self as u64)
    }
}

/// Mandatory replay-protection tuple bound into every authenticated payload.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ReplayContext {
    pub chain_id: u64,
    pub shard_id: u16,
    pub epoch: u64,
    pub pool_id: u64,
    pub domain: DomainTag,
}

impl ReplayContext {
    /// Construct a new [`ReplayContext`].
    #[inline(always)]
    pub const fn new(
        chain_id: u64,
        shard_id: u16,
        epoch: u64,
        pool_id: u64,
        domain: DomainTag,
    ) -> Self {
        Self {
            chain_id,
            shard_id,
            epoch,
            pool_id,
            domain,
        }
    }

    /// Fixed-width injective canonical little-endian byte encoding (34 bytes).
    ///
    /// Layout: `chain_id(8) || shard_id(2) || epoch(8) || pool_id(8) || domain(8)`.
    pub const fn to_canonical_bytes(&self) -> [u8; REPLAY_CONTEXT_BYTES] {
        let mut out = [0u8; REPLAY_CONTEXT_BYTES];
        let c = self.chain_id.to_le_bytes();
        let s = self.shard_id.to_le_bytes();
        let e = self.epoch.to_le_bytes();
        let p = self.pool_id.to_le_bytes();
        let d = (self.domain as u64).to_le_bytes();

        let mut i = 0usize;
        while i < 8 {
            out[i] = c[i];
            i += 1;
        }
        out[8] = s[0];
        out[9] = s[1];
        let mut i = 0usize;
        while i < 8 {
            out[10 + i] = e[i];
            out[18 + i] = p[i];
            out[26 + i] = d[i];
            i += 1;
        }
        out
    }

    /// Decode and validate a 34-byte canonical [`ReplayContext`].
    pub const fn from_canonical_bytes(
        bytes: &[u8; REPLAY_CONTEXT_BYTES],
    ) -> Result<Self, DomainError> {
        let chain_id = u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]);
        let shard_id = u16::from_le_bytes([bytes[8], bytes[9]]);
        let epoch = u64::from_le_bytes([
            bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15], bytes[16], bytes[17],
        ]);
        let pool_id = u64::from_le_bytes([
            bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23], bytes[24], bytes[25],
        ]);
        let raw_domain = u64::from_le_bytes([
            bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31], bytes[32], bytes[33],
        ]);
        let domain = match DomainTag::from_u64(raw_domain) {
            Ok(tag) => tag,
            Err(err) => return Err(err),
        };
        Ok(Self {
            chain_id,
            shard_id,
            epoch,
            pool_id,
            domain,
        })
    }

    /// Return the domain discriminant as a canonical `u128` (`< PRIME_P`).
    #[inline(always)]
    pub const fn domain_u128(&self) -> u128 {
        self.domain as u128
    }

    /// Verify that this context matches expected `(chain_id, domain)`.
    #[inline(always)]
    pub const fn check_chain_and_domain(
        &self,
        expected_chain_id: u64,
        expected_domain: DomainTag,
    ) -> Result<(), DomainError> {
        if self.chain_id != expected_chain_id || (self.domain as u64) != (expected_domain as u64) {
            return Err(DomainError::ContextMismatch);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_replay_context_injective_roundtrip() {
        let ctx1 = ReplayContext::new(1, 2, 3, 4, DomainTag::ExpressTxAuth);
        let ctx2 = ReplayContext::new(1, 2, 3, 4, DomainTag::ShieldWithdrawAuth);
        let b1 = ctx1.to_canonical_bytes();
        let b2 = ctx2.to_canonical_bytes();
        assert_ne!(b1, b2);
        assert_eq!(ReplayContext::from_canonical_bytes(&b1), Ok(ctx1));
        assert_eq!(ReplayContext::from_canonical_bytes(&b2), Ok(ctx2));

        let mut bad = b1;
        bad[26..34].copy_from_slice(&999u64.to_le_bytes());
        assert_eq!(
            ReplayContext::from_canonical_bytes(&bad),
            Err(DomainError::UnknownDomainTag(999))
        );
    }
}
