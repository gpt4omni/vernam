//! Universal Adaptable Subnet / App-Shard Kit (`VernamSubnetManifest`, `std`-only, zero
//! external crates, zero `unsafe`).
//!
//! Enables any human or AI agent to deploy a custom post-quantum sovereign subnet or app-shard
//! anchored to Vernam L1 with:
//! - A declarative 6-axis plug-and-play [`VernamSubnetManifest`] with canonical bounded binary
//!   serialization (zero trailing bytes), deterministic JSON export/import, strict crypto-agility
//!   domain separation ([`CryptoSuiteId`]), and deterministic [`SubnetId`] derivation via
//!   `SHA3-256("VRNM-SUBNET-V1" || ...)`.
//! - 5 ready-to-roll presets ([`SubnetPreset`]: `AiAgentSwarm`, `PrivateStablecoin`,
//!   `ComputeMarket`, `InstitutionalBft`, `MinimalCash`) plus arbitrary per-axis customization.
//! - Hard blast-radius containment via [`SubnetTurnstileVault`]: per-`(SubnetId, AssetId)`
//!   gross `Delta_out` escrow turnstile with `T_maturity` pending exit queue and nullifier replay
//!   protection so a compromised or buggy subnet can NEVER withdraw more `VRNM` or `VernamAsset`
//!   from L1 than was explicitly deposited into its turnstile.
//! - Universal [`CustomStateMachine`] trait + sandboxed [`SubprocessStfAdapter`] (line-delimited
//!   JSON over stdin/stdout with strict byte caps and wall-clock timeout) + L1 state-root
//!   anchoring and 1-of-N [`OptimisticStfFraudProof`] verification & sequencer slashing.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;
#[cfg(not(feature = "mainnet"))]
use std::io::{Read, Write};
#[cfg(not(feature = "mainnet"))]
use std::path::{Path, PathBuf};
#[cfg(not(feature = "mainnet"))]
use std::process::{Command, Stdio};
#[cfg(not(feature = "mainnet"))]
use std::sync::mpsc;
#[cfg(not(feature = "mainnet"))]
use std::thread;
#[cfg(not(feature = "mainnet"))]
use std::time::{Duration, Instant};

use vernam_rs::address::VernamAddress;
use vernam_rs::ct_hardening::ct_eq_bytes;
use vernam_rs::keccak::{Sha3_256, ct_eq_32};
use vernam_rs::ots_sig::{
    OtsError, OtsMerkleTree, OtsPublicKey, OtsSecretSeed, OtsSignature, SpentLeafRegistry,
    TxDomain, verify_ots_signature,
};
#[cfg(not(feature = "mainnet"))]
use crate::sovereign_assets::{decode_hex, encode_hex};
use crate::sovereign_assets::{
    AssetId, ByteReader, MAX_BURN_BPS, SovereignAssetError, decode_hex_32, encode_hex_32,
    is_safe_ascii_name, tiny_json, write_len_prefixed_str,
};

/// Canonical version byte for [`VernamSubnetManifest`].
pub const SUBNET_MANIFEST_VERSION: u8 = 1;

/// Strict upper bound on canonical binary [`VernamSubnetManifest`] byte length.
pub const MAX_SUBNET_MANIFEST_BYTES: usize = 4_096;

/// Strict upper bound on JSON-encoded [`VernamSubnetManifest`] byte length.
pub const MAX_SUBNET_JSON_BYTES: usize = 8_192;

/// Maximum subnet name length in bytes.
pub const MAX_SUBNET_NAME_LEN: usize = 64;

/// Maximum adapter identifier length in bytes.
pub const MAX_ADAPTER_ID_LEN: usize = 64;

/// Maximum wall-clock step timeout allowed for a custom STF adapter (`60_000 ms`).
pub const MAX_STF_STEP_MS: u32 = 60_000;

/// Maximum input payload or state byte size allowed for a custom STF adapter (`1 MiB`).
pub const MAX_STF_PAYLOAD_BYTES: u32 = 1_048_576;

/// Minimum challenge window for optimistic L2 rollups (seconds).
pub const MIN_CHALLENGE_WINDOW_SECS: u64 = 60;

/// Maximum exit maturity or challenge window (30 days in seconds).
pub const MAX_WINDOW_SECS: u64 = 30 * 86_400;

/// Domain tag for deterministic [`SubnetId`] derivation.
const SUBNET_ID_DOMAIN_V1: &[u8] = b"VRNM-SUBNET-V1";

/// Domain tag for canonical [`VernamSubnetManifest`] hashing.
const SUBNET_MANIFEST_HASH_DOMAIN_V1: &[u8] = b"VRNM-SUBNET-MANIFEST-V1";

/// Domain tag for deterministic [`SubnetTurnstileVault`] exit IDs.
const TURNSTILE_EXIT_ID_DOMAIN_V1: &[u8] = b"VRNM-TURNSTILE-EXIT-V1";

/// Domain tag for WOTS+-signed L2 turnstile withdrawal proofs (`MED-04`).
const TURNSTILE_EXIT_PROOF_DOMAIN_V1: &[u8] = b"VRNM-TURNSTILE-EXIT-PROOF-V1";

/// Domain tag for STF state-root commitments.
const STF_STATE_ROOT_DOMAIN_V1: &[u8] = b"VRNM-STF-STATE-V1";

/// Domain tag for STF payload commitments.
const STF_PAYLOAD_HASH_DOMAIN_V1: &[u8] = b"VRNM-STF-PAYLOAD-V1";

/// Domain tag for L1 optimistic state-root anchor signing.
const STF_ANCHOR_SIGN_DOMAIN_V1: &[u8] = b"VRNM-STF-ANCHOR-V1";

/// Magic header for canonical binary [`VernamSubnetManifest`] encoding.
const SUBNET_MANIFEST_MAGIC: &[u8; 4] = b"VSBN";

// ============================================================================
// Errors
// ============================================================================

/// Errors returned by subnet manifest validation, turnstile containment, STF execution, and
/// optimistic fraud proof verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SovereignSubnetError {
    InvalidManifest(String),
    InvalidEncoding(String),
    TrailingBytes { remaining: usize },
    SizeLimitExceeded { actual: usize, max: usize },
    InvalidJson(String),
    InvalidHex(String),
    ArithmeticOverflow(&'static str),
    SubnetAlreadyRegistered(SubnetId),
    SubnetNotRegistered(SubnetId),
    InvalidAmount(&'static str),
    TurnstileOverWithdrawal {
        subnet_id: SubnetId,
        asset_id: AssetId,
        requested: u64,
        available: u64,
    },
    NullifierAlreadySpent {
        subnet_id: SubnetId,
        nullifier: [u8; 32],
    },
    ExitNotFound([u8; 32]),
    ExitNotMature {
        now_secs: u64,
        mature_at_secs: u64,
    },
    ExitAlreadyFinalized([u8; 32]),
    ExitFrozenByFraud([u8; 32]),
    ContainmentViolation(String),
    StfPayloadTooLarge { actual: usize, max: usize },
    StfOutputTooLarge { max: usize },
    StfTimeout { max_step_ms: u32 },
    StfExecutionFailed(String),
    InvalidSignature(String),
    ReplayDetected(String),
    InvalidAnchor(String),
    ChallengeWindowExpired {
        now_secs: u64,
        deadline_secs: u64,
    },
    FraudProofPreimageMismatch(&'static str),
    FraudProofStateIsHonest,
    AlreadySlashed(u64),
}

impl fmt::Display for SovereignSubnetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidManifest(msg) => write!(f, "invalid subnet manifest: {msg}"),
            Self::InvalidEncoding(msg) => write!(f, "invalid subnet canonical encoding: {msg}"),
            Self::TrailingBytes { remaining } => {
                write!(f, "unexpected {remaining} trailing byte(s) in subnet payload")
            }
            Self::SizeLimitExceeded { actual, max } => {
                write!(f, "subnet payload size {actual} exceeds strict limit {max}")
            }
            Self::InvalidJson(msg) => write!(f, "invalid subnet JSON: {msg}"),
            Self::InvalidHex(msg) => write!(f, "invalid hex: {msg}"),
            Self::ArithmeticOverflow(ctx) => write!(f, "checked arithmetic overflow in {ctx}"),
            Self::SubnetAlreadyRegistered(id) => write!(f, "subnet already registered: {id}"),
            Self::SubnetNotRegistered(id) => write!(f, "subnet not registered: {id}"),
            Self::InvalidAmount(ctx) => write!(f, "invalid amount: {ctx}"),
            Self::TurnstileOverWithdrawal {
                subnet_id,
                asset_id,
                requested,
                available,
            } => write!(
                f,
                "turnstile blast-radius block on subnet {subnet_id} asset {asset_id}: requested {requested} > available {available}"
            ),
            Self::NullifierAlreadySpent { subnet_id, .. } => {
                write!(f, "turnstile nullifier already spent on subnet {subnet_id}")
            }
            Self::ExitNotFound(id) => {
                write!(f, "turnstile pending exit not found: {}", encode_hex_32(id))
            }
            Self::ExitNotMature {
                now_secs,
                mature_at_secs,
            } => write!(
                f,
                "turnstile exit not yet mature: now={now_secs} < mature_at={mature_at_secs}"
            ),
            Self::ExitAlreadyFinalized(id) => write!(
                f,
                "turnstile exit already claimed or finalized: {}",
                encode_hex_32(id)
            ),
            Self::ExitFrozenByFraud(id) => write!(
                f,
                "turnstile exit frozen due to verified subnet fraud: {}",
                encode_hex_32(id)
            ),
            Self::ContainmentViolation(msg) => write!(f, "turnstile containment violation: {msg}"),
            Self::StfPayloadTooLarge { actual, max } => {
                write!(f, "STF input size {actual} exceeds cap {max}")
            }
            Self::StfOutputTooLarge { max } => {
                write!(f, "STF subprocess stdout exceeded strict cap {max} bytes")
            }
            Self::StfTimeout { max_step_ms } => {
                write!(f, "STF subprocess exceeded wall-clock timeout {max_step_ms} ms")
            }
            Self::StfExecutionFailed(msg) => write!(f, "STF execution failed: {msg}"),
            Self::InvalidSignature(msg) => write!(f, "invalid OTS signature: {msg}"),
            Self::ReplayDetected(msg) => write!(f, "replay detected: {msg}"),
            Self::InvalidAnchor(msg) => write!(f, "invalid L1 subnet anchor: {msg}"),
            Self::ChallengeWindowExpired {
                now_secs,
                deadline_secs,
            } => write!(
                f,
                "optimistic challenge window expired: now={now_secs} > deadline={deadline_secs}"
            ),
            Self::FraudProofPreimageMismatch(field) => {
                write!(f, "fraud proof preimage commitment mismatch for {field}")
            }
            Self::FraudProofStateIsHonest => {
                write!(f, "fraud proof rejected: re-executed state root matches L1 anchor")
            }
            Self::AlreadySlashed(height) => {
                write!(f, "anchor at block height {height} was already slashed")
            }
        }
    }
}

impl Error for SovereignSubnetError {}

impl From<SovereignAssetError> for SovereignSubnetError {
    fn from(e: SovereignAssetError) -> Self {
        match e {
            SovereignAssetError::TrailingBytes { remaining } => Self::TrailingBytes { remaining },
            SovereignAssetError::SizeLimitExceeded { actual, max } => {
                Self::SizeLimitExceeded { actual, max }
            }
            SovereignAssetError::InvalidHex(m) => Self::InvalidHex(m),
            SovereignAssetError::InvalidEncoding(m) => Self::InvalidEncoding(m),
            SovereignAssetError::InvalidJson(m) => Self::InvalidJson(m),
            SovereignAssetError::ArithmeticOverflow(c) => Self::ArithmeticOverflow(c),
            other => Self::InvalidEncoding(other.to_string()),
        }
    }
}

impl From<OtsError> for SovereignSubnetError {
    fn from(e: OtsError) -> Self {
        Self::InvalidSignature(e.to_string())
    }
}

// ============================================================================
// SubnetId & 6-Axis Declarative Manifest
// ============================================================================

/// Deterministic 32-byte sovereign subnet identifier:
/// `SHA3-256("VRNM-SUBNET-V1" || creator_addr || creator_nonce_le || manifest_hash)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SubnetId(pub [u8; 32]);

impl SubnetId {
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    #[inline]
    pub fn ct_eq(&self, other: &Self) -> bool {
        ct_eq_32(&self.0, &other.0)
    }

    /// Derive deterministically via `SHA3-256("VRNM-SUBNET-V1" || ...)`.
    pub fn derive(
        creator_addr: VernamAddress,
        creator_nonce: u64,
        manifest_hash: [u8; 32],
    ) -> Self {
        let mut h = Sha3_256::new();
        h.update(SUBNET_ID_DOMAIN_V1);
        h.update(creator_addr.as_bytes());
        h.update(&creator_nonce.to_le_bytes());
        h.update(&manifest_hash);
        Self(h.finalize())
    }

    pub fn to_hex(&self) -> String {
        encode_hex_32(&self.0)
    }

    pub fn from_hex(s: &str) -> Result<Self, SovereignSubnetError> {
        decode_hex_32(s).map(Self).map_err(Into::into)
    }
}

impl fmt::Debug for SubnetId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "SubnetId({})", self.to_hex())
    }
}

impl fmt::Display for SubnetId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Axis 1: Consensus & finality topology for a sovereign subnet.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConsensusProfile {
    SoloOperator,
    FederatedBft {
        committee_size: u16,
        quorum: u16,
    },
    PermissionlessBft {
        min_bond_vern: u64,
        pop_required: bool,
    },
    L2OptimisticRollup {
        challenge_window_secs: u64,
        sequencer: VernamAddress,
    },
}

impl ConsensusProfile {
    pub fn validate(&self) -> Result<(), SovereignSubnetError> {
        match *self {
            Self::SoloOperator => Ok(()),
            Self::FederatedBft {
                committee_size,
                quorum,
            } => {
                if committee_size < 4 {
                    return Err(SovereignSubnetError::InvalidManifest(
                        "FederatedBft requires committee_size >= 4".into(),
                    ));
                }
                let q3 = u32::from(quorum) * 3;
                let n2 = u32::from(committee_size) * 2;
                if quorum > committee_size || q3 <= n2 {
                    return Err(SovereignSubnetError::InvalidManifest(
                        "FederatedBft requires 2/3 < quorum <= committee_size".into(),
                    ));
                }
                Ok(())
            }
            Self::PermissionlessBft { min_bond_vern, .. } => {
                if min_bond_vern == 0 {
                    return Err(SovereignSubnetError::InvalidManifest(
                        "PermissionlessBft requires min_bond_vern > 0".into(),
                    ));
                }
                Ok(())
            }
            Self::L2OptimisticRollup {
                challenge_window_secs,
                sequencer,
            } => {
                if !(MIN_CHALLENGE_WINDOW_SECS..=MAX_WINDOW_SECS).contains(&challenge_window_secs) {
                    return Err(SovereignSubnetError::InvalidManifest(format!(
                        "L2OptimisticRollup challenge_window_secs must be in {MIN_CHALLENGE_WINDOW_SECS}..={MAX_WINDOW_SECS}"
                    )));
                }
                if sequencer == VernamAddress::ZERO {
                    return Err(SovereignSubnetError::InvalidManifest(
                        "L2OptimisticRollup sequencer cannot be zero address".into(),
                    ));
                }
                Ok(())
            }
        }
    }

    fn write_canonical(&self, out: &mut Vec<u8>) {
        match *self {
            Self::SoloOperator => out.push(1),
            Self::FederatedBft {
                committee_size,
                quorum,
            } => {
                out.push(2);
                out.extend_from_slice(&committee_size.to_le_bytes());
                out.extend_from_slice(&quorum.to_le_bytes());
            }
            Self::PermissionlessBft {
                min_bond_vern,
                pop_required,
            } => {
                out.push(3);
                out.extend_from_slice(&min_bond_vern.to_le_bytes());
                out.push(u8::from(pop_required));
            }
            Self::L2OptimisticRollup {
                challenge_window_secs,
                sequencer,
            } => {
                out.push(4);
                out.extend_from_slice(&challenge_window_secs.to_le_bytes());
                out.extend_from_slice(sequencer.as_bytes());
            }
        }
    }

    fn read_canonical(r: &mut ByteReader<'_>) -> Result<Self, SovereignSubnetError> {
        match r.read_u8()? {
            1 => Ok(Self::SoloOperator),
            2 => Ok(Self::FederatedBft {
                committee_size: r.read_u16()?,
                quorum: r.read_u16()?,
            }),
            3 => Ok(Self::PermissionlessBft {
                min_bond_vern: r.read_u64()?,
                pop_required: r.read_bool()?,
            }),
            4 => Ok(Self::L2OptimisticRollup {
                challenge_window_secs: r.read_u64()?,
                sequencer: VernamAddress::from_bytes(r.read_bytes32()?),
            }),
            tag => Err(SovereignSubnetError::InvalidEncoding(format!(
                "unknown ConsensusProfile tag {tag}"
            ))),
        }
    }

    fn to_json(&self) -> String {
        match *self {
            Self::SoloOperator => "{\"kind\":\"SoloOperator\"}".to_owned(),
            Self::FederatedBft {
                committee_size,
                quorum,
            } => format!(
                "{{\"kind\":\"FederatedBft\",\"committee_size\":{committee_size},\"quorum\":{quorum}}}"
            ),
            Self::PermissionlessBft {
                min_bond_vern,
                pop_required,
            } => format!(
                "{{\"kind\":\"PermissionlessBft\",\"min_bond_vern\":{min_bond_vern},\"pop_required\":{pop_required}}}"
            ),
            Self::L2OptimisticRollup {
                challenge_window_secs,
                sequencer,
            } => format!(
                "{{\"kind\":\"L2OptimisticRollup\",\"challenge_window_secs\":{challenge_window_secs},\"sequencer\":\"{}\"}}",
                sequencer.to_hex()
            ),
        }
    }

    fn from_json(val: &tiny_json::JsonValue) -> Result<Self, SovereignSubnetError> {
        let obj = val.as_object().map_err(SovereignSubnetError::InvalidJson)?;
        let kind = obj
            .get("kind")
            .ok_or_else(|| SovereignSubnetError::InvalidJson("missing consensus.kind".into()))?
            .as_str()
            .map_err(SovereignSubnetError::InvalidJson)?;
        match kind {
            "SoloOperator" => {
                tiny_json::require_exact_keys(obj, &["kind"])
                    .map_err(SovereignSubnetError::InvalidJson)?;
                Ok(Self::SoloOperator)
            }
            "FederatedBft" => {
                tiny_json::require_exact_keys(obj, &["kind", "committee_size", "quorum"])
                    .map_err(SovereignSubnetError::InvalidJson)?;
                let committee_size = u16::try_from(
                    obj["committee_size"]
                        .as_u64()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                )
                .map_err(|_| {
                    SovereignSubnetError::InvalidJson("committee_size out of u16 range".into())
                })?;
                let quorum = u16::try_from(
                    obj["quorum"]
                        .as_u64()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                )
                .map_err(|_| {
                    SovereignSubnetError::InvalidJson("quorum out of u16 range".into())
                })?;
                Ok(Self::FederatedBft {
                    committee_size,
                    quorum,
                })
            }
            "PermissionlessBft" => {
                tiny_json::require_exact_keys(obj, &["kind", "min_bond_vern", "pop_required"])
                    .map_err(SovereignSubnetError::InvalidJson)?;
                Ok(Self::PermissionlessBft {
                    min_bond_vern: obj["min_bond_vern"]
                        .as_u64()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                    pop_required: obj["pop_required"]
                        .as_bool()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                })
            }
            "L2OptimisticRollup" => {
                tiny_json::require_exact_keys(obj, &["kind", "challenge_window_secs", "sequencer"])
                    .map_err(SovereignSubnetError::InvalidJson)?;
                let seq_hex = obj["sequencer"]
                    .as_str()
                    .map_err(SovereignSubnetError::InvalidJson)?;
                Ok(Self::L2OptimisticRollup {
                    challenge_window_secs: obj["challenge_window_secs"]
                        .as_u64()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                    sequencer: VernamAddress::from_bytes(decode_hex_32(seq_hex)?),
                })
            }
            other => Err(SovereignSubnetError::InvalidJson(format!(
                "unknown consensus.kind '{other}'"
            ))),
        }
    }
}

/// Axis 2: Explicit crypto-agility versioning with strict per-suite domain separation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CryptoSuiteId {
    WotsSha3_256,
    HybridWotsUss,
    ReservedFutureHash(u16),
}

impl CryptoSuiteId {
    /// Numeric wire code (`WotsSha3_256 = 1`, `HybridWotsUss = 2`, `ReservedFutureHash(id >= 3)`).
    #[inline]
    pub const fn code(&self) -> u16 {
        match *self {
            Self::WotsSha3_256 => 1,
            Self::HybridWotsUss => 2,
            Self::ReservedFutureHash(id) => id,
        }
    }

    pub fn from_code(code: u16) -> Result<Self, SovereignSubnetError> {
        match code {
            0 => Err(SovereignSubnetError::InvalidManifest(
                "CryptoSuiteId code 0 is invalid".into(),
            )),
            1 => Ok(Self::WotsSha3_256),
            2 => Ok(Self::HybridWotsUss),
            id => Ok(Self::ReservedFutureHash(id)),
        }
    }

    pub fn validate(&self) -> Result<(), SovereignSubnetError> {
        if let Self::ReservedFutureHash(id) = *self
            && id < 3
        {
            return Err(SovereignSubnetError::InvalidManifest(format!(
                "ReservedFutureHash({id}) must use suite code >= 3"
            )));
        }
        Ok(())
    }

    /// Strictly disjoint domain-separation tag bound into subnet manifests, anchors, and proofs.
    pub fn domain_separator(&self) -> Vec<u8> {
        match *self {
            Self::WotsSha3_256 => b"VRNM-CS-0001-WOTS-SHA3-256".to_vec(),
            Self::HybridWotsUss => b"VRNM-CS-0002-HYBRID-WOTS-USS".to_vec(),
            Self::ReservedFutureHash(id) => {
                format!("VRNM-CS-{id:04X}-RESERVED-FUTURE-HASH").into_bytes()
            }
        }
    }

    fn write_canonical(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.code().to_le_bytes());
    }

    fn read_canonical(r: &mut ByteReader<'_>) -> Result<Self, SovereignSubnetError> {
        Self::from_code(r.read_u16()?)
    }

    fn to_json(&self) -> String {
        match *self {
            Self::WotsSha3_256 => "{\"kind\":\"WotsSha3_256\",\"code\":1}".to_owned(),
            Self::HybridWotsUss => "{\"kind\":\"HybridWotsUss\",\"code\":2}".to_owned(),
            Self::ReservedFutureHash(id) => {
                format!("{{\"kind\":\"ReservedFutureHash\",\"code\":{id}}}")
            }
        }
    }

    fn from_json(val: &tiny_json::JsonValue) -> Result<Self, SovereignSubnetError> {
        let obj = val.as_object().map_err(SovereignSubnetError::InvalidJson)?;
        tiny_json::require_exact_keys(obj, &["kind", "code"])
            .map_err(SovereignSubnetError::InvalidJson)?;
        let kind = obj["kind"]
            .as_str()
            .map_err(SovereignSubnetError::InvalidJson)?;
        let code = u16::try_from(
            obj["code"]
                .as_u64()
                .map_err(SovereignSubnetError::InvalidJson)?,
        )
        .map_err(|_| SovereignSubnetError::InvalidJson("crypto_suite.code out of u16 range".into()))?;
        match (kind, code) {
            ("WotsSha3_256", 1) => Ok(Self::WotsSha3_256),
            ("HybridWotsUss", 2) => Ok(Self::HybridWotsUss),
            ("ReservedFutureHash", id) if id >= 3 => Ok(Self::ReservedFutureHash(id)),
            _ => Err(SovereignSubnetError::InvalidJson(format!(
                "invalid crypto_suite kind='{kind}' code={code}"
            ))),
        }
    }
}

/// Axis 3: Confidentiality architecture for a sovereign subnet.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrivacyProfile {
    Express,
    ClientBlindedVault,
    SpdzMpc { threshold: u16, num_parties: u16 },
}

impl PrivacyProfile {
    pub fn validate(&self) -> Result<(), SovereignSubnetError> {
        if let Self::SpdzMpc {
            threshold,
            num_parties,
        } = *self
        {
            if num_parties < 2 || threshold == 0 || threshold > num_parties {
                return Err(SovereignSubnetError::InvalidManifest(
                    "SpdzMpc requires num_parties >= 2 and 1 <= threshold <= num_parties".into(),
                ));
            }
        }
        Ok(())
    }

    fn write_canonical(&self, out: &mut Vec<u8>) {
        match *self {
            Self::Express => out.push(1),
            Self::ClientBlindedVault => out.push(2),
            Self::SpdzMpc {
                threshold,
                num_parties,
            } => {
                out.push(3);
                out.extend_from_slice(&threshold.to_le_bytes());
                out.extend_from_slice(&num_parties.to_le_bytes());
            }
        }
    }

    fn read_canonical(r: &mut ByteReader<'_>) -> Result<Self, SovereignSubnetError> {
        match r.read_u8()? {
            1 => Ok(Self::Express),
            2 => Ok(Self::ClientBlindedVault),
            3 => Ok(Self::SpdzMpc {
                threshold: r.read_u16()?,
                num_parties: r.read_u16()?,
            }),
            tag => Err(SovereignSubnetError::InvalidEncoding(format!(
                "unknown PrivacyProfile tag {tag}"
            ))),
        }
    }

    fn to_json(&self) -> String {
        match *self {
            Self::Express => "{\"kind\":\"Express\"}".to_owned(),
            Self::ClientBlindedVault => "{\"kind\":\"ClientBlindedVault\"}".to_owned(),
            Self::SpdzMpc {
                threshold,
                num_parties,
            } => format!(
                "{{\"kind\":\"SpdzMpc\",\"threshold\":{threshold},\"num_parties\":{num_parties}}}"
            ),
        }
    }

    fn from_json(val: &tiny_json::JsonValue) -> Result<Self, SovereignSubnetError> {
        let obj = val.as_object().map_err(SovereignSubnetError::InvalidJson)?;
        let kind = obj
            .get("kind")
            .ok_or_else(|| SovereignSubnetError::InvalidJson("missing privacy.kind".into()))?
            .as_str()
            .map_err(SovereignSubnetError::InvalidJson)?;
        match kind {
            "Express" => {
                tiny_json::require_exact_keys(obj, &["kind"])
                    .map_err(SovereignSubnetError::InvalidJson)?;
                Ok(Self::Express)
            }
            "ClientBlindedVault" => {
                tiny_json::require_exact_keys(obj, &["kind"])
                    .map_err(SovereignSubnetError::InvalidJson)?;
                Ok(Self::ClientBlindedVault)
            }
            "SpdzMpc" => {
                tiny_json::require_exact_keys(obj, &["kind", "threshold", "num_parties"])
                    .map_err(SovereignSubnetError::InvalidJson)?;
                let threshold = u16::try_from(
                    obj["threshold"]
                        .as_u64()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                )
                .map_err(|_| {
                    SovereignSubnetError::InvalidJson("threshold out of u16 range".into())
                })?;
                let num_parties = u16::try_from(
                    obj["num_parties"]
                        .as_u64()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                )
                .map_err(|_| {
                    SovereignSubnetError::InvalidJson("num_parties out of u16 range".into())
                })?;
                Ok(Self::SpdzMpc {
                    threshold,
                    num_parties,
                })
            }
            other => Err(SovereignSubnetError::InvalidJson(format!(
                "unknown privacy.kind '{other}'"
            ))),
        }
    }
}

/// Axis 4: Fee denomination and burn/micro-fee market structure.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FeeModel {
    NativeVrnm { base_fee: u64, burn_bps: u16 },
    CustomAssetFee {
        asset_id: AssetId,
        base_fee: u64,
        burn_bps: u16,
    },
    ZeroFeeInternal,
    DynamicMicroFee { min_fee: u64, max_fee: u64 },
}

impl FeeModel {
    pub fn validate(&self) -> Result<(), SovereignSubnetError> {
        match *self {
            Self::NativeVrnm { burn_bps, .. } => {
                if burn_bps > MAX_BURN_BPS {
                    return Err(SovereignSubnetError::InvalidManifest(
                        "NativeVrnm burn_bps exceeds 10_000".into(),
                    ));
                }
            }
            Self::CustomAssetFee {
                asset_id,
                burn_bps,
                ..
            } => {
                if asset_id.is_vrnm() {
                    return Err(SovereignSubnetError::InvalidManifest(
                        "CustomAssetFee requires a non-VRNM AssetId (use NativeVrnm for VRNM)"
                            .into(),
                    ));
                }
                if burn_bps > MAX_BURN_BPS {
                    return Err(SovereignSubnetError::InvalidManifest(
                        "CustomAssetFee burn_bps exceeds 10_000".into(),
                    ));
                }
            }
            Self::ZeroFeeInternal => {}
            Self::DynamicMicroFee { min_fee, max_fee } => {
                if max_fee == 0 || min_fee > max_fee {
                    return Err(SovereignSubnetError::InvalidManifest(
                        "DynamicMicroFee requires max_fee > 0 and min_fee <= max_fee".into(),
                    ));
                }
            }
        }
        Ok(())
    }

    fn write_canonical(&self, out: &mut Vec<u8>) {
        match *self {
            Self::NativeVrnm { base_fee, burn_bps } => {
                out.push(1);
                out.extend_from_slice(&base_fee.to_le_bytes());
                out.extend_from_slice(&burn_bps.to_le_bytes());
            }
            Self::CustomAssetFee {
                asset_id,
                base_fee,
                burn_bps,
            } => {
                out.push(2);
                out.extend_from_slice(asset_id.as_bytes());
                out.extend_from_slice(&base_fee.to_le_bytes());
                out.extend_from_slice(&burn_bps.to_le_bytes());
            }
            Self::ZeroFeeInternal => out.push(3),
            Self::DynamicMicroFee { min_fee, max_fee } => {
                out.push(4);
                out.extend_from_slice(&min_fee.to_le_bytes());
                out.extend_from_slice(&max_fee.to_le_bytes());
            }
        }
    }

    fn read_canonical(r: &mut ByteReader<'_>) -> Result<Self, SovereignSubnetError> {
        match r.read_u8()? {
            1 => Ok(Self::NativeVrnm {
                base_fee: r.read_u64()?,
                burn_bps: r.read_u16()?,
            }),
            2 => Ok(Self::CustomAssetFee {
                asset_id: AssetId::from_bytes(r.read_bytes32()?),
                base_fee: r.read_u64()?,
                burn_bps: r.read_u16()?,
            }),
            3 => Ok(Self::ZeroFeeInternal),
            4 => Ok(Self::DynamicMicroFee {
                min_fee: r.read_u64()?,
                max_fee: r.read_u64()?,
            }),
            tag => Err(SovereignSubnetError::InvalidEncoding(format!(
                "unknown FeeModel tag {tag}"
            ))),
        }
    }

    fn to_json(&self) -> String {
        match *self {
            Self::NativeVrnm { base_fee, burn_bps } => format!(
                "{{\"kind\":\"NativeVrnm\",\"base_fee\":{base_fee},\"burn_bps\":{burn_bps}}}"
            ),
            Self::CustomAssetFee {
                asset_id,
                base_fee,
                burn_bps,
            } => format!(
                "{{\"kind\":\"CustomAssetFee\",\"asset_id\":\"{}\",\"base_fee\":{base_fee},\"burn_bps\":{burn_bps}}}",
                asset_id.to_hex()
            ),
            Self::ZeroFeeInternal => "{\"kind\":\"ZeroFeeInternal\"}".to_owned(),
            Self::DynamicMicroFee { min_fee, max_fee } => format!(
                "{{\"kind\":\"DynamicMicroFee\",\"min_fee\":{min_fee},\"max_fee\":{max_fee}}}"
            ),
        }
    }

    fn from_json(val: &tiny_json::JsonValue) -> Result<Self, SovereignSubnetError> {
        let obj = val.as_object().map_err(SovereignSubnetError::InvalidJson)?;
        let kind = obj
            .get("kind")
            .ok_or_else(|| SovereignSubnetError::InvalidJson("missing fee_model.kind".into()))?
            .as_str()
            .map_err(SovereignSubnetError::InvalidJson)?;
        match kind {
            "NativeVrnm" => {
                tiny_json::require_exact_keys(obj, &["kind", "base_fee", "burn_bps"])
                    .map_err(SovereignSubnetError::InvalidJson)?;
                let burn_bps = u16::try_from(
                    obj["burn_bps"]
                        .as_u64()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                )
                .map_err(|_| {
                    SovereignSubnetError::InvalidJson("burn_bps out of u16 range".into())
                })?;
                Ok(Self::NativeVrnm {
                    base_fee: obj["base_fee"]
                        .as_u64()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                    burn_bps,
                })
            }
            "CustomAssetFee" => {
                tiny_json::require_exact_keys(obj, &["kind", "asset_id", "base_fee", "burn_bps"])
                    .map_err(SovereignSubnetError::InvalidJson)?;
                let asset_id = AssetId::from_hex(
                    obj["asset_id"]
                        .as_str()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                )?;
                let burn_bps = u16::try_from(
                    obj["burn_bps"]
                        .as_u64()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                )
                .map_err(|_| {
                    SovereignSubnetError::InvalidJson("burn_bps out of u16 range".into())
                })?;
                Ok(Self::CustomAssetFee {
                    asset_id,
                    base_fee: obj["base_fee"]
                        .as_u64()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                    burn_bps,
                })
            }
            "ZeroFeeInternal" => {
                tiny_json::require_exact_keys(obj, &["kind"])
                    .map_err(SovereignSubnetError::InvalidJson)?;
                Ok(Self::ZeroFeeInternal)
            }
            "DynamicMicroFee" => {
                tiny_json::require_exact_keys(obj, &["kind", "min_fee", "max_fee"])
                    .map_err(SovereignSubnetError::InvalidJson)?;
                Ok(Self::DynamicMicroFee {
                    min_fee: obj["min_fee"]
                        .as_u64()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                    max_fee: obj["max_fee"]
                        .as_u64()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                })
            }
            other => Err(SovereignSubnetError::InvalidJson(format!(
                "unknown fee_model.kind '{other}'"
            ))),
        }
    }
}

/// Axis 5: Execution VM or pluggable deterministic state transition engine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExecutionEngine {
    NativeAssetLedger,
    CircuitsVcaV2,
    BlindComputeEscrow,
    AntiMevDarkPool,
    CustomStfAdapter {
        adapter_id: String,
        max_step_ms: u32,
        max_payload_bytes: u32,
        deterministic_hash: [u8; 32],
    },
}

impl ExecutionEngine {
    pub fn validate(&self) -> Result<(), SovereignSubnetError> {
        if let Self::CustomStfAdapter {
            adapter_id,
            max_step_ms,
            max_payload_bytes,
            deterministic_hash,
        } = self
        {
            if !is_safe_ascii_name(adapter_id, 1, MAX_ADAPTER_ID_LEN) {
                return Err(SovereignSubnetError::InvalidManifest(
                    "CustomStfAdapter adapter_id must be 1..=64 printable ASCII chars".into(),
                ));
            }
            if *max_step_ms == 0 || *max_step_ms > MAX_STF_STEP_MS {
                return Err(SovereignSubnetError::InvalidManifest(format!(
                    "CustomStfAdapter max_step_ms must be in 1..={MAX_STF_STEP_MS}"
                )));
            }
            if *max_payload_bytes == 0 || *max_payload_bytes > MAX_STF_PAYLOAD_BYTES {
                return Err(SovereignSubnetError::InvalidManifest(format!(
                    "CustomStfAdapter max_payload_bytes must be in 1..={MAX_STF_PAYLOAD_BYTES}"
                )));
            }
            if ct_eq_32(deterministic_hash, &[0u8; 32]) {
                return Err(SovereignSubnetError::InvalidManifest(
                    "CustomStfAdapter deterministic_hash cannot be all-zero".into(),
                ));
            }
        }
        Ok(())
    }

    fn write_canonical(&self, out: &mut Vec<u8>) -> Result<(), SovereignSubnetError> {
        match self {
            Self::NativeAssetLedger => out.push(1),
            Self::CircuitsVcaV2 => out.push(2),
            Self::BlindComputeEscrow => out.push(3),
            Self::AntiMevDarkPool => out.push(4),
            Self::CustomStfAdapter {
                adapter_id,
                max_step_ms,
                max_payload_bytes,
                deterministic_hash,
            } => {
                out.push(5);
                write_len_prefixed_str(out, adapter_id, MAX_ADAPTER_ID_LEN)?;
                out.extend_from_slice(&max_step_ms.to_le_bytes());
                out.extend_from_slice(&max_payload_bytes.to_le_bytes());
                out.extend_from_slice(deterministic_hash);
            }
        }
        Ok(())
    }

    fn read_canonical(r: &mut ByteReader<'_>) -> Result<Self, SovereignSubnetError> {
        match r.read_u8()? {
            1 => Ok(Self::NativeAssetLedger),
            2 => Ok(Self::CircuitsVcaV2),
            3 => Ok(Self::BlindComputeEscrow),
            4 => Ok(Self::AntiMevDarkPool),
            5 => Ok(Self::CustomStfAdapter {
                adapter_id: r.read_string(MAX_ADAPTER_ID_LEN)?,
                max_step_ms: r.read_u32()?,
                max_payload_bytes: r.read_u32()?,
                deterministic_hash: r.read_bytes32()?,
            }),
            tag => Err(SovereignSubnetError::InvalidEncoding(format!(
                "unknown ExecutionEngine tag {tag}"
            ))),
        }
    }

    fn to_json(&self) -> String {
        match self {
            Self::NativeAssetLedger => "{\"kind\":\"NativeAssetLedger\"}".to_owned(),
            Self::CircuitsVcaV2 => "{\"kind\":\"CircuitsVcaV2\"}".to_owned(),
            Self::BlindComputeEscrow => "{\"kind\":\"BlindComputeEscrow\"}".to_owned(),
            Self::AntiMevDarkPool => "{\"kind\":\"AntiMevDarkPool\"}".to_owned(),
            Self::CustomStfAdapter {
                adapter_id,
                max_step_ms,
                max_payload_bytes,
                deterministic_hash,
            } => format!(
                "{{\"kind\":\"CustomStfAdapter\",\"adapter_id\":{},\"max_step_ms\":{max_step_ms},\"max_payload_bytes\":{max_payload_bytes},\"deterministic_hash\":\"{}\"}}",
                tiny_json::escape_json_string(adapter_id),
                encode_hex_32(deterministic_hash),
            ),
        }
    }

    fn from_json(val: &tiny_json::JsonValue) -> Result<Self, SovereignSubnetError> {
        let obj = val.as_object().map_err(SovereignSubnetError::InvalidJson)?;
        let kind = obj
            .get("kind")
            .ok_or_else(|| SovereignSubnetError::InvalidJson("missing execution.kind".into()))?
            .as_str()
            .map_err(SovereignSubnetError::InvalidJson)?;
        match kind {
            "NativeAssetLedger" => {
                tiny_json::require_exact_keys(obj, &["kind"])
                    .map_err(SovereignSubnetError::InvalidJson)?;
                Ok(Self::NativeAssetLedger)
            }
            "CircuitsVcaV2" => {
                tiny_json::require_exact_keys(obj, &["kind"])
                    .map_err(SovereignSubnetError::InvalidJson)?;
                Ok(Self::CircuitsVcaV2)
            }
            "BlindComputeEscrow" => {
                tiny_json::require_exact_keys(obj, &["kind"])
                    .map_err(SovereignSubnetError::InvalidJson)?;
                Ok(Self::BlindComputeEscrow)
            }
            "AntiMevDarkPool" => {
                tiny_json::require_exact_keys(obj, &["kind"])
                    .map_err(SovereignSubnetError::InvalidJson)?;
                Ok(Self::AntiMevDarkPool)
            }
            "CustomStfAdapter" => {
                tiny_json::require_exact_keys(
                    obj,
                    &[
                        "kind",
                        "adapter_id",
                        "max_step_ms",
                        "max_payload_bytes",
                        "deterministic_hash",
                    ],
                )
                .map_err(SovereignSubnetError::InvalidJson)?;
                let adapter_id = obj["adapter_id"]
                    .as_str()
                    .map_err(SovereignSubnetError::InvalidJson)?
                    .to_owned();
                let max_step_ms = u32::try_from(
                    obj["max_step_ms"]
                        .as_u64()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                )
                .map_err(|_| {
                    SovereignSubnetError::InvalidJson("max_step_ms out of u32 range".into())
                })?;
                let max_payload_bytes = u32::try_from(
                    obj["max_payload_bytes"]
                        .as_u64()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                )
                .map_err(|_| {
                    SovereignSubnetError::InvalidJson("max_payload_bytes out of u32 range".into())
                })?;
                let deterministic_hash = decode_hex_32(
                    obj["deterministic_hash"]
                        .as_str()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                )?;
                Ok(Self::CustomStfAdapter {
                    adapter_id,
                    max_step_ms,
                    max_payload_bytes,
                    deterministic_hash,
                })
            }
            other => Err(SovereignSubnetError::InvalidJson(format!(
                "unknown execution.kind '{other}'"
            ))),
        }
    }
}

/// Axis 6: Machine-speed AI agent protocol connectors and throughput target.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AgentConnectors {
    pub x402_enabled: bool,
    pub mcp_tool_server: bool,
    pub it_stream_hub: bool,
    pub a2a_discovery: bool,
    pub max_tps_target: u32,
}

impl AgentConnectors {
    pub fn validate(&self) -> Result<(), SovereignSubnetError> {
        if self.max_tps_target == 0 {
            return Err(SovereignSubnetError::InvalidManifest(
                "AgentConnectors max_tps_target must be >= 1".into(),
            ));
        }
        Ok(())
    }

    fn write_canonical(&self, out: &mut Vec<u8>) {
        out.push(u8::from(self.x402_enabled));
        out.push(u8::from(self.mcp_tool_server));
        out.push(u8::from(self.it_stream_hub));
        out.push(u8::from(self.a2a_discovery));
        out.extend_from_slice(&self.max_tps_target.to_le_bytes());
    }

    fn read_canonical(r: &mut ByteReader<'_>) -> Result<Self, SovereignSubnetError> {
        Ok(Self {
            x402_enabled: r.read_bool()?,
            mcp_tool_server: r.read_bool()?,
            it_stream_hub: r.read_bool()?,
            a2a_discovery: r.read_bool()?,
            max_tps_target: r.read_u32()?,
        })
    }

    fn to_json(&self) -> String {
        format!(
            "{{\"x402_enabled\":{},\"mcp_tool_server\":{},\"it_stream_hub\":{},\"a2a_discovery\":{},\"max_tps_target\":{}}}",
            self.x402_enabled,
            self.mcp_tool_server,
            self.it_stream_hub,
            self.a2a_discovery,
            self.max_tps_target,
        )
    }

    fn from_json(val: &tiny_json::JsonValue) -> Result<Self, SovereignSubnetError> {
        let obj = val.as_object().map_err(SovereignSubnetError::InvalidJson)?;
        tiny_json::require_exact_keys(
            obj,
            &[
                "x402_enabled",
                "mcp_tool_server",
                "it_stream_hub",
                "a2a_discovery",
                "max_tps_target",
            ],
        )
        .map_err(SovereignSubnetError::InvalidJson)?;
        let max_tps_target = u32::try_from(
            obj["max_tps_target"]
                .as_u64()
                .map_err(SovereignSubnetError::InvalidJson)?,
        )
        .map_err(|_| SovereignSubnetError::InvalidJson("max_tps_target out of u32 range".into()))?;
        Ok(Self {
            x402_enabled: obj["x402_enabled"]
                .as_bool()
                .map_err(SovereignSubnetError::InvalidJson)?,
            mcp_tool_server: obj["mcp_tool_server"]
                .as_bool()
                .map_err(SovereignSubnetError::InvalidJson)?,
            it_stream_hub: obj["it_stream_hub"]
                .as_bool()
                .map_err(SovereignSubnetError::InvalidJson)?,
            a2a_discovery: obj["a2a_discovery"]
                .as_bool()
                .map_err(SovereignSubnetError::InvalidJson)?,
            max_tps_target,
        })
    }
}

/// Complete 6-axis plug-and-play declarative specification for a sovereign Vernam subnet.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VernamSubnetManifest {
    pub version: u8,
    pub name: String,
    pub chain_id: u64,
    pub creator: VernamAddress,
    pub creator_nonce: u64,
    pub consensus: ConsensusProfile,
    pub crypto_suite: CryptoSuiteId,
    pub privacy: PrivacyProfile,
    pub fee_model: FeeModel,
    pub execution: ExecutionEngine,
    pub agent_connectors: AgentConnectors,
    pub exit_maturity_secs: u64,
}

impl VernamSubnetManifest {
    /// Validate all 6 axes, structural bounds, and safety invariants.
    pub fn validate(&self) -> Result<(), SovereignSubnetError> {
        if self.version != SUBNET_MANIFEST_VERSION {
            return Err(SovereignSubnetError::InvalidManifest(format!(
                "unsupported subnet manifest version {} (expected {})",
                self.version, SUBNET_MANIFEST_VERSION
            )));
        }
        if !is_safe_ascii_name(&self.name, 1, MAX_SUBNET_NAME_LEN) {
            return Err(SovereignSubnetError::InvalidManifest(
                "subnet name must be 1..=64 printable ASCII chars".into(),
            ));
        }
        if self.chain_id == 0 {
            return Err(SovereignSubnetError::InvalidManifest(
                "subnet chain_id must be > 0".into(),
            ));
        }
        if self.exit_maturity_secs > MAX_WINDOW_SECS {
            return Err(SovereignSubnetError::InvalidManifest(format!(
                "exit_maturity_secs exceeds maximum {MAX_WINDOW_SECS}"
            )));
        }
        self.consensus.validate()?;
        self.crypto_suite.validate()?;
        self.privacy.validate()?;
        self.fee_model.validate()?;
        self.execution.validate()?;
        self.agent_connectors.validate()?;
        if let ConsensusProfile::L2OptimisticRollup {
            challenge_window_secs,
            ..
        } = self.consensus
            && self.exit_maturity_secs < challenge_window_secs
        {
            return Err(SovereignSubnetError::InvalidManifest(
                "L2OptimisticRollup requires exit_maturity_secs >= challenge_window_secs".into(),
            ));
        }
        Ok(())
    }

    /// Fluent customization helpers for overriding any axis on top of a preset.
    pub fn with_consensus(mut self, consensus: ConsensusProfile) -> Self {
        self.consensus = consensus;
        self
    }

    pub fn with_crypto_suite(mut self, crypto_suite: CryptoSuiteId) -> Self {
        self.crypto_suite = crypto_suite;
        self
    }

    pub fn with_privacy(mut self, privacy: PrivacyProfile) -> Self {
        self.privacy = privacy;
        self
    }

    pub fn with_fee_model(mut self, fee_model: FeeModel) -> Self {
        self.fee_model = fee_model;
        self
    }

    pub fn with_execution(mut self, execution: ExecutionEngine) -> Self {
        self.execution = execution;
        self
    }

    pub fn with_agent_connectors(mut self, agent_connectors: AgentConnectors) -> Self {
        self.agent_connectors = agent_connectors;
        self
    }

    pub fn with_exit_maturity_secs(mut self, exit_maturity_secs: u64) -> Self {
        self.exit_maturity_secs = exit_maturity_secs;
        self
    }

    /// Canonical bounded binary serialization (`<= MAX_SUBNET_MANIFEST_BYTES`, zero trailing bytes).
    pub fn to_canonical_bytes(&self) -> Result<Vec<u8>, SovereignSubnetError> {
        self.validate()?;
        let mut out = Vec::with_capacity(256);
        out.extend_from_slice(SUBNET_MANIFEST_MAGIC);
        out.push(self.version);
        write_len_prefixed_str(&mut out, &self.name, MAX_SUBNET_NAME_LEN)?;
        out.extend_from_slice(&self.chain_id.to_le_bytes());
        out.extend_from_slice(self.creator.as_bytes());
        out.extend_from_slice(&self.creator_nonce.to_le_bytes());
        self.consensus.write_canonical(&mut out);
        self.crypto_suite.write_canonical(&mut out);
        self.privacy.write_canonical(&mut out);
        self.fee_model.write_canonical(&mut out);
        self.execution.write_canonical(&mut out)?;
        self.agent_connectors.write_canonical(&mut out);
        out.extend_from_slice(&self.exit_maturity_secs.to_le_bytes());
        if out.len() > MAX_SUBNET_MANIFEST_BYTES {
            return Err(SovereignSubnetError::SizeLimitExceeded {
                actual: out.len(),
                max: MAX_SUBNET_MANIFEST_BYTES,
            });
        }
        Ok(out)
    }

    /// Strictly decode and validate a canonical binary [`VernamSubnetManifest`].
    pub fn from_canonical_bytes(bytes: &[u8]) -> Result<Self, SovereignSubnetError> {
        if bytes.len() > MAX_SUBNET_MANIFEST_BYTES {
            return Err(SovereignSubnetError::SizeLimitExceeded {
                actual: bytes.len(),
                max: MAX_SUBNET_MANIFEST_BYTES,
            });
        }
        let mut r = ByteReader::new(bytes);
        let magic = r.read_exact(4)?;
        if !ct_eq_bytes(magic, SUBNET_MANIFEST_MAGIC) {
            return Err(SovereignSubnetError::InvalidEncoding(
                "invalid VernamSubnetManifest magic header".into(),
            ));
        }
        let version = r.read_u8()?;
        let name = r.read_string(MAX_SUBNET_NAME_LEN)?;
        let chain_id = r.read_u64()?;
        let creator = VernamAddress::from_bytes(r.read_bytes32()?);
        let creator_nonce = r.read_u64()?;
        let consensus = ConsensusProfile::read_canonical(&mut r)?;
        let crypto_suite = CryptoSuiteId::read_canonical(&mut r)?;
        let privacy = PrivacyProfile::read_canonical(&mut r)?;
        let fee_model = FeeModel::read_canonical(&mut r)?;
        let execution = ExecutionEngine::read_canonical(&mut r)?;
        let agent_connectors = AgentConnectors::read_canonical(&mut r)?;
        let exit_maturity_secs = r.read_u64()?;
        r.finish()?;
        let manifest = Self {
            version,
            name,
            chain_id,
            creator,
            creator_nonce,
            consensus,
            crypto_suite,
            privacy,
            fee_model,
            execution,
            agent_connectors,
            exit_maturity_secs,
        };
        manifest.validate()?;
        Ok(manifest)
    }

    /// Deterministic domain-separated SHA3-256 manifest hash binding the explicit crypto suite tag.
    pub fn manifest_hash(&self) -> Result<[u8; 32], SovereignSubnetError> {
        let canonical = self.to_canonical_bytes()?;
        let mut h = Sha3_256::new();
        h.update(SUBNET_MANIFEST_HASH_DOMAIN_V1);
        h.update(&self.crypto_suite.domain_separator());
        h.update(&canonical);
        Ok(h.finalize())
    }

    /// Derive the deterministic [`SubnetId`] via `SHA3-256("VRNM-SUBNET-V1" || ...)`.
    pub fn derive_subnet_id(&self) -> Result<SubnetId, SovereignSubnetError> {
        let mhash = self.manifest_hash()?;
        Ok(SubnetId::derive(self.creator, self.creator_nonce, mhash))
    }

    /// Export as deterministic canonical JSON (`<= MAX_SUBNET_JSON_BYTES`).
    pub fn to_json(&self) -> Result<String, SovereignSubnetError> {
        self.validate()?;
        let json = format!(
            "{{\"version\":{},\"name\":{},\"chain_id\":{},\"creator\":\"{}\",\"creator_nonce\":{},\"consensus\":{},\"crypto_suite\":{},\"privacy\":{},\"fee_model\":{},\"execution\":{},\"agent_connectors\":{},\"exit_maturity_secs\":{}}}",
            self.version,
            tiny_json::escape_json_string(&self.name),
            self.chain_id,
            self.creator.to_hex(),
            self.creator_nonce,
            self.consensus.to_json(),
            self.crypto_suite.to_json(),
            self.privacy.to_json(),
            self.fee_model.to_json(),
            self.execution.to_json(),
            self.agent_connectors.to_json(),
            self.exit_maturity_secs,
        );
        if json.len() > MAX_SUBNET_JSON_BYTES {
            return Err(SovereignSubnetError::SizeLimitExceeded {
                actual: json.len(),
                max: MAX_SUBNET_JSON_BYTES,
            });
        }
        Ok(json)
    }

    /// Strictly parse and validate a [`VernamSubnetManifest`] from canonical JSON.
    pub fn from_json(json: &str) -> Result<Self, SovereignSubnetError> {
        if json.len() > MAX_SUBNET_JSON_BYTES {
            return Err(SovereignSubnetError::SizeLimitExceeded {
                actual: json.len(),
                max: MAX_SUBNET_JSON_BYTES,
            });
        }
        let val = tiny_json::parse_strict_json(json, MAX_SUBNET_JSON_BYTES)
            .map_err(SovereignSubnetError::InvalidJson)?;
        let obj = val.as_object().map_err(SovereignSubnetError::InvalidJson)?;
        tiny_json::require_exact_keys(
            obj,
            &[
                "version",
                "name",
                "chain_id",
                "creator",
                "creator_nonce",
                "consensus",
                "crypto_suite",
                "privacy",
                "fee_model",
                "execution",
                "agent_connectors",
                "exit_maturity_secs",
            ],
        )
        .map_err(SovereignSubnetError::InvalidJson)?;
        let version = u8::try_from(
            obj["version"]
                .as_u64()
                .map_err(SovereignSubnetError::InvalidJson)?,
        )
        .map_err(|_| SovereignSubnetError::InvalidJson("version out of u8 range".into()))?;
        let name = obj["name"]
            .as_str()
            .map_err(SovereignSubnetError::InvalidJson)?
            .to_owned();
        let chain_id = obj["chain_id"]
            .as_u64()
            .map_err(SovereignSubnetError::InvalidJson)?;
        let creator = VernamAddress::from_bytes(decode_hex_32(
            obj["creator"]
                .as_str()
                .map_err(SovereignSubnetError::InvalidJson)?,
        )?);
        let creator_nonce = obj["creator_nonce"]
            .as_u64()
            .map_err(SovereignSubnetError::InvalidJson)?;
        let consensus = ConsensusProfile::from_json(&obj["consensus"])?;
        let crypto_suite = CryptoSuiteId::from_json(&obj["crypto_suite"])?;
        let privacy = PrivacyProfile::from_json(&obj["privacy"])?;
        let fee_model = FeeModel::from_json(&obj["fee_model"])?;
        let execution = ExecutionEngine::from_json(&obj["execution"])?;
        let agent_connectors = AgentConnectors::from_json(&obj["agent_connectors"])?;
        let exit_maturity_secs = obj["exit_maturity_secs"]
            .as_u64()
            .map_err(SovereignSubnetError::InvalidJson)?;
        let manifest = Self {
            version,
            name,
            chain_id,
            creator,
            creator_nonce,
            consensus,
            crypto_suite,
            privacy,
            fee_model,
            execution,
            agent_connectors,
            exit_maturity_secs,
        };
        manifest.validate()?;
        Ok(manifest)
    }
}

// ============================================================================
// 5 Ready-to-Roll Presets
// ============================================================================

/// Five ready-to-roll sovereign subnet templates covering common AI, privacy, compute,
/// institutional, and cash topologies.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SubnetPreset {
    AiAgentSwarm,
    PrivateStablecoin,
    ComputeMarket,
    InstitutionalBft,
    MinimalCash,
}

impl SubnetPreset {
    /// Return all 5 canonical presets.
    pub const fn all() -> [Self; 5] {
        [
            Self::AiAgentSwarm,
            Self::PrivateStablecoin,
            Self::ComputeMarket,
            Self::InstitutionalBft,
            Self::MinimalCash,
        ]
    }

    /// Build a validated [`VernamSubnetManifest`] pre-configured for this preset.
    pub fn build_manifest(
        self,
        name: &str,
        chain_id: u64,
        creator: VernamAddress,
        creator_nonce: u64,
    ) -> VernamSubnetManifest {
        let fallback_sequencer = if creator == VernamAddress::ZERO {
            VernamAddress::from_bytes([1u8; 32])
        } else {
            creator
        };
        match self {
            Self::AiAgentSwarm => VernamSubnetManifest {
                version: SUBNET_MANIFEST_VERSION,
                name: name.to_owned(),
                chain_id,
                creator,
                creator_nonce,
                consensus: ConsensusProfile::L2OptimisticRollup {
                    challenge_window_secs: 3_600,
                    sequencer: fallback_sequencer,
                },
                crypto_suite: CryptoSuiteId::WotsSha3_256,
                privacy: PrivacyProfile::Express,
                fee_model: FeeModel::DynamicMicroFee {
                    min_fee: 1,
                    max_fee: 1_000,
                },
                execution: ExecutionEngine::NativeAssetLedger,
                agent_connectors: AgentConnectors {
                    x402_enabled: true,
                    mcp_tool_server: true,
                    it_stream_hub: true,
                    a2a_discovery: true,
                    max_tps_target: 100_000,
                },
                exit_maturity_secs: 3_600,
            },
            Self::PrivateStablecoin => VernamSubnetManifest {
                version: SUBNET_MANIFEST_VERSION,
                name: name.to_owned(),
                chain_id,
                creator,
                creator_nonce,
                consensus: ConsensusProfile::FederatedBft {
                    committee_size: 7,
                    quorum: 5,
                },
                crypto_suite: CryptoSuiteId::HybridWotsUss,
                privacy: PrivacyProfile::SpdzMpc {
                    threshold: 5,
                    num_parties: 7,
                },
                fee_model: FeeModel::NativeVrnm {
                    base_fee: 10,
                    burn_bps: 250,
                },
                execution: ExecutionEngine::NativeAssetLedger,
                agent_connectors: AgentConnectors {
                    x402_enabled: true,
                    mcp_tool_server: false,
                    it_stream_hub: true,
                    a2a_discovery: false,
                    max_tps_target: 25_000,
                },
                exit_maturity_secs: 7_200,
            },
            Self::ComputeMarket => VernamSubnetManifest {
                version: SUBNET_MANIFEST_VERSION,
                name: name.to_owned(),
                chain_id,
                creator,
                creator_nonce,
                consensus: ConsensusProfile::PermissionlessBft {
                    min_bond_vern: 100_000,
                    pop_required: true,
                },
                crypto_suite: CryptoSuiteId::WotsSha3_256,
                privacy: PrivacyProfile::ClientBlindedVault,
                fee_model: FeeModel::DynamicMicroFee {
                    min_fee: 5,
                    max_fee: 50_000,
                },
                execution: ExecutionEngine::BlindComputeEscrow,
                agent_connectors: AgentConnectors {
                    x402_enabled: true,
                    mcp_tool_server: true,
                    it_stream_hub: true,
                    a2a_discovery: true,
                    max_tps_target: 50_000,
                },
                exit_maturity_secs: 1_800,
            },
            Self::InstitutionalBft => VernamSubnetManifest {
                version: SUBNET_MANIFEST_VERSION,
                name: name.to_owned(),
                chain_id,
                creator,
                creator_nonce,
                consensus: ConsensusProfile::FederatedBft {
                    committee_size: 13,
                    quorum: 9,
                },
                crypto_suite: CryptoSuiteId::HybridWotsUss,
                privacy: PrivacyProfile::ClientBlindedVault,
                fee_model: FeeModel::ZeroFeeInternal,
                execution: ExecutionEngine::AntiMevDarkPool,
                agent_connectors: AgentConnectors {
                    x402_enabled: false,
                    mcp_tool_server: false,
                    it_stream_hub: false,
                    a2a_discovery: false,
                    max_tps_target: 10_000,
                },
                exit_maturity_secs: 14_400,
            },
            Self::MinimalCash => VernamSubnetManifest {
                version: SUBNET_MANIFEST_VERSION,
                name: name.to_owned(),
                chain_id,
                creator,
                creator_nonce,
                consensus: ConsensusProfile::SoloOperator,
                crypto_suite: CryptoSuiteId::WotsSha3_256,
                privacy: PrivacyProfile::Express,
                fee_model: FeeModel::NativeVrnm {
                    base_fee: 1,
                    burn_bps: 0,
                },
                execution: ExecutionEngine::NativeAssetLedger,
                agent_connectors: AgentConnectors {
                    x402_enabled: true,
                    mcp_tool_server: false,
                    it_stream_hub: true,
                    a2a_discovery: false,
                    max_tps_target: 5_000,
                },
                exit_maturity_secs: 300,
            },
        }
    }
}

// ============================================================================
// SubnetTurnstileVault: Hard Blast-Radius Containment
// ============================================================================

/// Per-`(SubnetId, AssetId)` gross `Delta_out` turnstile accounting bucket.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct TurnstileBucket {
    pub total_deposited: u64,
    pub total_withdrawn: u64,
    pub pending_exits_total: u64,
}

impl TurnstileBucket {
    /// Maximum remaining L1 balance that this subnet is permitted to queue for withdrawal.
    pub fn available_for_exit(&self) -> Result<u64, SovereignSubnetError> {
        let committed = self
            .total_withdrawn
            .checked_add(self.pending_exits_total)
            .ok_or(SovereignSubnetError::ArithmeticOverflow("turnstile_committed"))?;
        self.total_deposited
            .checked_sub(committed)
            .ok_or_else(|| {
                SovereignSubnetError::ContainmentViolation(format!(
                    "committed {committed} exceeds total_deposited {}",
                    self.total_deposited
                ))
            })
    }
}

/// Queued turnstile withdrawal subject to `T_maturity` challenge delay and nullifier uniqueness.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PendingTurnstileExit {
    pub exit_id: [u8; 32],
    pub subnet_id: SubnetId,
    pub asset_id: AssetId,
    pub recipient: VernamAddress,
    pub amount: u64,
    pub nullifier: [u8; 32],
    pub requested_at_secs: u64,
    pub mature_at_secs: u64,
    pub claimed: bool,
    pub frozen_by_fraud: bool,
}

/// Receipt emitted when a mature turnstile exit is claimed on L1.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TurnstileClaimReceipt {
    pub exit_id: [u8; 32],
    pub subnet_id: SubnetId,
    pub asset_id: AssetId,
    pub recipient: VernamAddress,
    pub amount: u64,
}

/// WOTS+-authenticated L2 withdrawal proof required to queue a turnstile exit (`MED-04`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedTurnstileExitProof {
    pub chain_id: u64,
    pub subnet_id: SubnetId,
    pub asset_id: AssetId,
    pub recipient: VernamAddress,
    pub amount: u64,
    pub nullifier: [u8; 32],
    pub l2_state_root: [u8; 32],
    pub authorizer_pubkey: OtsPublicKey,
    pub authorizer_sig: OtsSignature,
}

impl SignedTurnstileExitProof {
    /// Canonical domain-separated SHA3-256 signing digest binding all withdrawal proof fields.
    #[allow(clippy::too_many_arguments)]
    pub fn canonical_digest(
        chain_id: u64,
        subnet_id: SubnetId,
        asset_id: AssetId,
        recipient: VernamAddress,
        amount: u64,
        nullifier: &[u8; 32],
        l2_state_root: &[u8; 32],
        authorizer_pubkey: &OtsPublicKey,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(TURNSTILE_EXIT_PROOF_DOMAIN_V1);
        h.update(&chain_id.to_le_bytes());
        h.update(subnet_id.as_bytes());
        h.update(asset_id.as_bytes());
        h.update(recipient.as_bytes());
        h.update(&amount.to_le_bytes());
        h.update(nullifier);
        h.update(l2_state_root);
        h.update(&authorizer_pubkey.to_bytes());
        h.finalize()
    }

    /// Production constructor consuming a durably WAL-burned [`vernam_rs::vernam_persist::OneTimeOtsLeaf`].
    #[allow(clippy::too_many_arguments)]
    pub fn sign_with_verified_leaf(
        authorizer_tree: &OtsMerkleTree,
        authorizer_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        subnet_id: SubnetId,
        asset_id: AssetId,
        recipient: VernamAddress,
        amount: u64,
        nullifier: [u8; 32],
        l2_state_root: [u8; 32],
    ) -> Result<Self, SovereignSubnetError> {
        let authorizer_pubkey = authorizer_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            subnet_id,
            asset_id,
            recipient,
            amount,
            &nullifier,
            &l2_state_root,
            &authorizer_pubkey,
        );
        let authorizer_sig = authorizer_tree.sign_with_verified_leaf(
            authorizer_seed,
            leaf,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            subnet_id,
            asset_id,
            recipient,
            amount,
            nullifier,
            l2_state_root,
            authorizer_pubkey,
            authorizer_sig,
        })
    }

    /// Test/bench-sim raw leaf signing constructor (gated off on mainnet builds, `MED-03`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        authorizer_tree: &OtsMerkleTree,
        authorizer_seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        subnet_id: SubnetId,
        asset_id: AssetId,
        recipient: VernamAddress,
        amount: u64,
        nullifier: [u8; 32],
        l2_state_root: [u8; 32],
    ) -> Result<Self, SovereignSubnetError> {
        let authorizer_pubkey = authorizer_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            subnet_id,
            asset_id,
            recipient,
            amount,
            &nullifier,
            &l2_state_root,
            &authorizer_pubkey,
        );
        let authorizer_sig = authorizer_tree.sign_leaf_raw(
            authorizer_seed,
            leaf_index,
            TxDomain::Express,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            subnet_id,
            asset_id,
            recipient,
            amount,
            nullifier,
            l2_state_root,
            authorizer_pubkey,
            authorizer_sig,
        })
    }

    /// Verify chain_id, authorized signer address, and WOTS+ signature, returning the digest.
    pub fn verify(
        &self,
        expected_chain_id: u64,
        expected_authorizer: VernamAddress,
    ) -> Result<[u8; 32], SovereignSubnetError> {
        if self.chain_id != expected_chain_id {
            return Err(SovereignSubnetError::InvalidSignature(format!(
                "exit proof chain_id mismatch: expected {expected_chain_id}, got {}",
                self.chain_id
            )));
        }
        let signer_addr = self.authorizer_pubkey.address();
        if !ct_eq_32(signer_addr.as_bytes(), expected_authorizer.as_bytes()) {
            return Err(SovereignSubnetError::InvalidSignature(
                "exit proof signer does not match registered subnet exit authorizer".into(),
            ));
        }
        let digest = Self::canonical_digest(
            self.chain_id,
            self.subnet_id,
            self.asset_id,
            self.recipient,
            self.amount,
            &self.nullifier,
            &self.l2_state_root,
            &self.authorizer_pubkey,
        );
        verify_ots_signature(
            &self.authorizer_pubkey,
            TxDomain::Express,
            expected_chain_id,
            &digest,
            &self.authorizer_sig,
        )?;
        Ok(digest)
    }
}

/// Registered per-subnet configuration pinned inside [`SubnetTurnstileVault`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SubnetTurnstileConfig {
    chain_id: u64,
    exit_authorizer: VernamAddress,
    maturity_secs: u64,
}

/// L1 turnstile escrow vault guaranteeing hard blast-radius containment for every subnet:
///
/// For EVERY `(SubnetId, AssetId)`, the vault strictly maintains:
/// `total_withdrawn + pending_exits_total <= total_deposited`.
/// A completely compromised or buggy custom subnet can NEVER extract a single extra unit of
/// `VRNM` or any `VernamAsset` beyond what users explicitly deposited into that subnet's turnstile.
#[derive(Debug, Clone, Default)]
pub struct SubnetTurnstileVault {
    subnet_configs: BTreeMap<SubnetId, SubnetTurnstileConfig>,
    buckets: BTreeMap<(SubnetId, AssetId), TurnstileBucket>,
    pending_exits: BTreeMap<[u8; 32], PendingTurnstileExit>,
    spent_nullifiers: BTreeSet<(SubnetId, [u8; 32])>,
    spent_leaves: SpentLeafRegistry,
    frozen_subnets: BTreeSet<SubnetId>,
    last_l1_time_secs: u64,
}

impl SubnetTurnstileVault {
    pub fn new() -> Self {
        Self::default()
    }

    /// Register a subnet and pin its `chain_id`, `exit_authorizer`, and `T_maturity` exit delay.
    pub fn register_subnet(
        &mut self,
        subnet_id: SubnetId,
        chain_id: u64,
        exit_authorizer: VernamAddress,
        maturity_secs: u64,
    ) -> Result<(), SovereignSubnetError> {
        if chain_id == 0 {
            return Err(SovereignSubnetError::InvalidManifest(
                "turnstile chain_id must be > 0".into(),
            ));
        }
        if exit_authorizer == VernamAddress::ZERO {
            return Err(SovereignSubnetError::InvalidManifest(
                "turnstile exit_authorizer cannot be zero address".into(),
            ));
        }
        if maturity_secs > MAX_WINDOW_SECS {
            return Err(SovereignSubnetError::InvalidManifest(format!(
                "turnstile maturity_secs {maturity_secs} exceeds max {MAX_WINDOW_SECS}"
            )));
        }
        if self.subnet_configs.contains_key(&subnet_id) {
            return Err(SovereignSubnetError::SubnetAlreadyRegistered(subnet_id));
        }
        self.subnet_configs.insert(
            subnet_id,
            SubnetTurnstileConfig {
                chain_id,
                exit_authorizer,
                maturity_secs,
            },
        );
        Ok(())
    }

    /// Register a subnet directly from its validated [`VernamSubnetManifest`].
    pub fn register_manifest(
        &mut self,
        manifest: &VernamSubnetManifest,
    ) -> Result<SubnetId, SovereignSubnetError> {
        let id = manifest.derive_subnet_id()?;
        let exit_authorizer = match manifest.consensus {
            ConsensusProfile::L2OptimisticRollup { sequencer, .. } => sequencer,
            _ => manifest.creator,
        };
        self.register_subnet(id, manifest.chain_id, exit_authorizer, manifest.exit_maturity_secs)?;
        Ok(id)
    }

    /// Deposit `amount` of `asset_id` into `subnet_id`'s L1 turnstile bucket.
    /// Rejects deposits into fraud-frozen subnets so user funds cannot be trapped (`MED-04`).
    pub fn deposit(
        &mut self,
        subnet_id: SubnetId,
        asset_id: AssetId,
        amount: u64,
    ) -> Result<TurnstileBucket, SovereignSubnetError> {
        if !self.subnet_configs.contains_key(&subnet_id) {
            return Err(SovereignSubnetError::SubnetNotRegistered(subnet_id));
        }
        if self.frozen_subnets.contains(&subnet_id) {
            return Err(SovereignSubnetError::ExitFrozenByFraud([0u8; 32]));
        }
        if amount == 0 {
            return Err(SovereignSubnetError::InvalidAmount(
                "turnstile deposit amount must be > 0",
            ));
        }
        let bucket = self.buckets.entry((subnet_id, asset_id)).or_default();
        bucket.total_deposited = bucket
            .total_deposited
            .checked_add(amount)
            .ok_or(SovereignSubnetError::ArithmeticOverflow("total_deposited"))?;
        Ok(*bucket)
    }

    /// Queue a withdrawal from `subnet_id` backed by a verified [`SignedTurnstileExitProof`]
    /// subject to:
    /// 1. WOTS+ L2 withdrawal proof authentication + anti-replay spent-leaf tracking (`MED-04`).
    /// 2. Monotonic L1 timestamp progression (`now_secs >= last_l1_time_secs`, `MED-04`).
    /// 3. Hard gross `Delta_out` blast-radius containment (`withdrawn + pending + amount <= deposited`).
    /// 4. Nullifier replay protection (`(subnet_id, nullifier)` permanently unique).
    /// 5. `T_maturity` challenge delay (`mature_at_secs = now_secs + maturity_secs`).
    pub fn request_exit(
        &mut self,
        proof: &SignedTurnstileExitProof,
        now_secs: u64,
    ) -> Result<PendingTurnstileExit, SovereignSubnetError> {
        let subnet_id = proof.subnet_id;
        let asset_id = proof.asset_id;
        let recipient = proof.recipient;
        let amount = proof.amount;
        let nullifier = proof.nullifier;

        let cfg = *self
            .subnet_configs
            .get(&subnet_id)
            .ok_or(SovereignSubnetError::SubnetNotRegistered(subnet_id))?;
        if self.frozen_subnets.contains(&subnet_id) {
            return Err(SovereignSubnetError::ExitFrozenByFraud([0u8; 32]));
        }
        if now_secs < self.last_l1_time_secs {
            return Err(SovereignSubnetError::ContainmentViolation(format!(
                "L1 clock regression: now_secs {now_secs} < last_l1_time_secs {}",
                self.last_l1_time_secs
            )));
        }
        if amount == 0 {
            return Err(SovereignSubnetError::InvalidAmount(
                "turnstile exit amount must be > 0",
            ));
        }
        let proof_digest = proof.verify(cfg.chain_id, cfg.exit_authorizer)?;
        self.spent_leaves
            .check_unspent(
                cfg.exit_authorizer,
                proof.authorizer_sig.leaf_index,
                proof_digest,
            )
            .map_err(|e| SovereignSubnetError::ReplayDetected(e.to_string()))?;

        if self.spent_nullifiers.contains(&(subnet_id, nullifier)) {
            return Err(SovereignSubnetError::NullifierAlreadySpent {
                subnet_id,
                nullifier,
            });
        }
        let bucket = self
            .buckets
            .get(&(subnet_id, asset_id))
            .copied()
            .unwrap_or_default();
        let available = bucket.available_for_exit()?;
        if amount > available {
            return Err(SovereignSubnetError::TurnstileOverWithdrawal {
                subnet_id,
                asset_id,
                requested: amount,
                available,
            });
        }
        let next_pending = bucket
            .pending_exits_total
            .checked_add(amount)
            .ok_or(SovereignSubnetError::ArithmeticOverflow(
                "pending_exits_total",
            ))?;
        let mature_at_secs = now_secs
            .checked_add(cfg.maturity_secs)
            .ok_or(SovereignSubnetError::ArithmeticOverflow("mature_at_secs"))?;

        let mut h = Sha3_256::new();
        h.update(TURNSTILE_EXIT_ID_DOMAIN_V1);
        h.update(subnet_id.as_bytes());
        h.update(asset_id.as_bytes());
        h.update(recipient.as_bytes());
        h.update(&amount.to_le_bytes());
        h.update(&nullifier);
        h.update(&now_secs.to_le_bytes());
        let exit_id = h.finalize();

        let exit = PendingTurnstileExit {
            exit_id,
            subnet_id,
            asset_id,
            recipient,
            amount,
            nullifier,
            requested_at_secs: now_secs,
            mature_at_secs,
            claimed: false,
            frozen_by_fraud: false,
        };
        self.spent_leaves
            .mark_spent(
                cfg.exit_authorizer,
                proof.authorizer_sig.leaf_index,
                proof_digest,
            )
            .map_err(|e| SovereignSubnetError::ReplayDetected(e.to_string()))?;
        self.spent_nullifiers.insert((subnet_id, nullifier));
        self.buckets
            .entry((subnet_id, asset_id))
            .or_default()
            .pending_exits_total = next_pending;
        self.pending_exits.insert(exit_id, exit);
        self.last_l1_time_secs = now_secs;
        Ok(exit)
    }

    /// Finalize and claim a queued exit once `now_secs >= mature_at_secs` and not frozen by fraud.
    pub fn claim_mature_exit(
        &mut self,
        exit_id: [u8; 32],
        now_secs: u64,
    ) -> Result<TurnstileClaimReceipt, SovereignSubnetError> {
        if now_secs < self.last_l1_time_secs {
            return Err(SovereignSubnetError::ContainmentViolation(format!(
                "L1 clock regression: now_secs {now_secs} < last_l1_time_secs {}",
                self.last_l1_time_secs
            )));
        }
        let exit = self
            .pending_exits
            .get(&exit_id)
            .copied()
            .ok_or(SovereignSubnetError::ExitNotFound(exit_id))?;
        if exit.claimed {
            return Err(SovereignSubnetError::ExitAlreadyFinalized(exit_id));
        }
        if exit.frozen_by_fraud || self.frozen_subnets.contains(&exit.subnet_id) {
            return Err(SovereignSubnetError::ExitFrozenByFraud(exit_id));
        }
        if now_secs < exit.mature_at_secs {
            return Err(SovereignSubnetError::ExitNotMature {
                now_secs,
                mature_at_secs: exit.mature_at_secs,
            });
        }
        let bucket = self
            .buckets
            .get_mut(&(exit.subnet_id, exit.asset_id))
            .ok_or_else(|| {
                SovereignSubnetError::ContainmentViolation("missing turnstile bucket".into())
            })?;
        let next_pending = bucket
            .pending_exits_total
            .checked_sub(exit.amount)
            .ok_or(SovereignSubnetError::ArithmeticOverflow("claim_pending_sub"))?;
        let next_withdrawn = bucket
            .total_withdrawn
            .checked_add(exit.amount)
            .ok_or(SovereignSubnetError::ArithmeticOverflow(
                "claim_withdrawn_add",
            ))?;
        let committed = next_withdrawn
            .checked_add(next_pending)
            .ok_or(SovereignSubnetError::ArithmeticOverflow("claim_committed"))?;
        if committed > bucket.total_deposited {
            return Err(SovereignSubnetError::ContainmentViolation(
                "claim would violate turnstile blast-radius containment".into(),
            ));
        }
        bucket.pending_exits_total = next_pending;
        bucket.total_withdrawn = next_withdrawn;
        if let Some(e) = self.pending_exits.get_mut(&exit_id) {
            e.claimed = true;
        }
        self.last_l1_time_secs = now_secs;
        Ok(TurnstileClaimReceipt {
            exit_id,
            subnet_id: exit.subnet_id,
            asset_id: exit.asset_id,
            recipient: exit.recipient,
            amount: exit.amount,
        })
    }

    /// Freeze all pending unmatured exits for `subnet_id` upon verified optimistic fraud proof.
    pub fn freeze_subnet_exits(&mut self, subnet_id: SubnetId) -> usize {
        self.frozen_subnets.insert(subnet_id);
        let mut frozen_count = 0usize;
        for exit in self.pending_exits.values_mut() {
            if exit.subnet_id.ct_eq(&subnet_id) && !exit.claimed && !exit.frozen_by_fraud {
                exit.frozen_by_fraud = true;
                if let Some(b) = self.buckets.get_mut(&(exit.subnet_id, exit.asset_id)) {
                    b.pending_exits_total = b.pending_exits_total.saturating_sub(exit.amount);
                }
                frozen_count += 1;
            }
        }
        frozen_count
    }

    /// Query a per-`(SubnetId, AssetId)` turnstile bucket.
    pub fn bucket(&self, subnet_id: SubnetId, asset_id: AssetId) -> TurnstileBucket {
        self.buckets
            .get(&(subnet_id, asset_id))
            .copied()
            .unwrap_or_default()
    }

    /// Audit every `(SubnetId, AssetId)` bucket to verify hard containment holds globally.
    pub fn verify_containment_invariant(&self) -> Result<(), SovereignSubnetError> {
        for (&(subnet_id, asset_id), bucket) in &self.buckets {
            let committed = bucket
                .total_withdrawn
                .checked_add(bucket.pending_exits_total)
                .ok_or(SovereignSubnetError::ArithmeticOverflow(
                    "verify_containment_committed",
                ))?;
            if committed > bucket.total_deposited {
                return Err(SovereignSubnetError::ContainmentViolation(format!(
                    "subnet {subnet_id} asset {asset_id}: committed {committed} > deposited {}",
                    bucket.total_deposited
                )));
            }
        }
        Ok(())
    }
}

// ============================================================================
// Universal CustomStateMachine Trait + Sandboxed SubprocessStfAdapter
// ============================================================================

/// Canonical domain-separated state root commitment for any custom STF step.
pub fn compute_stf_state_root(
    subnet_id: SubnetId,
    block_height: u64,
    state_bytes: &[u8],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(STF_STATE_ROOT_DOMAIN_V1);
    h.update(subnet_id.as_bytes());
    h.update(&block_height.to_le_bytes());
    h.update(&(state_bytes.len() as u64).to_le_bytes());
    h.update(state_bytes);
    h.finalize()
}

/// Canonical domain-separated commitment to a block's deterministic payload bytes.
pub fn compute_stf_payload_hash(subnet_id: SubnetId, payload: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(STF_PAYLOAD_HASH_DOMAIN_V1);
    h.update(subnet_id.as_bytes());
    h.update(&(payload.len() as u64).to_le_bytes());
    h.update(payload);
    h.finalize()
}

/// Deterministic input handed to any [`CustomStateMachine`] implementation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StfInput {
    pub subnet_id: SubnetId,
    pub block_height: u64,
    pub prev_state_root: [u8; 32],
    pub prev_state: Vec<u8>,
    pub payload: Vec<u8>,
}

/// Deterministic output produced by any [`CustomStateMachine`] implementation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StfOutput {
    pub new_state: Vec<u8>,
    pub new_state_root: [u8; 32],
    pub receipts_root: [u8; 32],
}

/// Universal deterministic state transition function trait for custom Vernam sovereign subnets.
pub trait CustomStateMachine {
    fn adapter_id(&self) -> &str;
    fn deterministic_hash(&self) -> [u8; 32];
    fn execute_step(&self, input: &StfInput) -> Result<StfOutput, SovereignSubnetError>;
}

/// Pure-Rust closure adapter implementing [`CustomStateMachine`] with strict payload cap checks.
pub struct ClosureStfAdapter<F>
where
    F: Fn(&StfInput) -> Result<(Vec<u8>, [u8; 32]), SovereignSubnetError>,
{
    adapter_id: String,
    deterministic_hash: [u8; 32],
    max_payload_bytes: usize,
    step_fn: F,
}

impl<F> ClosureStfAdapter<F>
where
    F: Fn(&StfInput) -> Result<(Vec<u8>, [u8; 32]), SovereignSubnetError>,
{
    pub fn new(
        adapter_id: impl Into<String>,
        deterministic_hash: [u8; 32],
        max_payload_bytes: usize,
        step_fn: F,
    ) -> Result<Self, SovereignSubnetError> {
        let adapter_id = adapter_id.into();
        if !is_safe_ascii_name(&adapter_id, 1, MAX_ADAPTER_ID_LEN) {
            return Err(SovereignSubnetError::InvalidManifest(
                "ClosureStfAdapter adapter_id invalid".into(),
            ));
        }
        if max_payload_bytes == 0 || max_payload_bytes > MAX_STF_PAYLOAD_BYTES as usize {
            return Err(SovereignSubnetError::InvalidManifest(
                "ClosureStfAdapter max_payload_bytes out of bounds".into(),
            ));
        }
        if ct_eq_32(&deterministic_hash, &[0u8; 32]) {
            return Err(SovereignSubnetError::InvalidManifest(
                "ClosureStfAdapter deterministic_hash cannot be zero".into(),
            ));
        }
        Ok(Self {
            adapter_id,
            deterministic_hash,
            max_payload_bytes,
            step_fn,
        })
    }
}

impl<F> CustomStateMachine for ClosureStfAdapter<F>
where
    F: Fn(&StfInput) -> Result<(Vec<u8>, [u8; 32]), SovereignSubnetError>,
{
    fn adapter_id(&self) -> &str {
        &self.adapter_id
    }

    fn deterministic_hash(&self) -> [u8; 32] {
        self.deterministic_hash
    }

    fn execute_step(&self, input: &StfInput) -> Result<StfOutput, SovereignSubnetError> {
        if input.payload.len() > self.max_payload_bytes {
            return Err(SovereignSubnetError::StfPayloadTooLarge {
                actual: input.payload.len(),
                max: self.max_payload_bytes,
            });
        }
        if input.prev_state.len() > self.max_payload_bytes {
            return Err(SovereignSubnetError::StfPayloadTooLarge {
                actual: input.prev_state.len(),
                max: self.max_payload_bytes,
            });
        }
        let (new_state, receipts_root) = (self.step_fn)(input)?;
        if new_state.len() > self.max_payload_bytes {
            return Err(SovereignSubnetError::StfOutputTooLarge {
                max: self.max_payload_bytes,
            });
        }
        let new_state_root =
            compute_stf_state_root(input.subnet_id, input.block_height, &new_state);
        Ok(StfOutput {
            new_state,
            new_state_root,
            receipts_root,
        })
    }
}

/// Compute the SHA3-256 digest of a regular executable file on disk (`CRIT-12`).
///
/// Rejects relative paths, `".."` traversal segments, and non-regular files.
#[cfg(not(feature = "mainnet"))]
pub fn compute_binary_sha3_256(path: &Path) -> Result<([u8; 32], PathBuf), SovereignSubnetError> {
    if !path.is_absolute() {
        return Err(SovereignSubnetError::InvalidManifest(
            "SubprocessStfAdapter program path must be absolute".into(),
        ));
    }
    for comp in path.components() {
        if matches!(comp, std::path::Component::ParentDir) {
            return Err(SovereignSubnetError::InvalidManifest(
                "SubprocessStfAdapter program path cannot contain '..' traversal".into(),
            ));
        }
    }
    let canonical = std::fs::canonicalize(path).map_err(|e| {
        SovereignSubnetError::StfExecutionFailed(format!("failed to canonicalize STF binary: {e}"))
    })?;
    let meta = std::fs::metadata(&canonical).map_err(|e| {
        SovereignSubnetError::StfExecutionFailed(format!("failed to stat STF binary: {e}"))
    })?;
    if !meta.is_file() {
        return Err(SovereignSubnetError::StfExecutionFailed(
            "SubprocessStfAdapter target must be a regular file".into(),
        ));
    }
    let mut file = std::fs::File::open(&canonical).map_err(|e| {
        SovereignSubnetError::StfExecutionFailed(format!("failed to open STF binary: {e}"))
    })?;
    let mut hasher = Sha3_256::new();
    let mut buf = [0u8; 16_384];
    loop {
        let n = file.read(&mut buf).map_err(|e| {
            SovereignSubnetError::StfExecutionFailed(format!("failed to hash STF binary: {e}"))
        })?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok((hasher.finalize(), canonical))
}

/// Best-effort safe-Rust descendant process-tree termination on Linux (`CRIT-12`).
///
/// Walks `/proc/<pid>/status` to find all descendant PIDs of `root_pid` (leaves first) and
/// terminates them alongside `child.kill()` so spawned grandchildren cannot linger or hold
/// stdout pipe descriptors open after a timeout.
#[cfg(not(feature = "mainnet"))]
fn kill_descendant_tree_best_effort(root_pid: u32) {
    #[cfg(target_os = "linux")]
    {
        let mut parent_to_children: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
        if let Ok(entries) = std::fs::read_dir("/proc") {
            for entry in entries.flatten() {
                let name = entry.file_name();
                let Some(s) = name.to_str() else {
                    continue;
                };
                let Ok(pid) = s.parse::<u32>() else {
                    continue;
                };
                let status_path = entry.path().join("status");
                let Ok(status_txt) = std::fs::read_to_string(status_path) else {
                    continue;
                };
                for line in status_txt.lines() {
                    if let Some(rest) = line.strip_prefix("PPid:") {
                        if let Ok(ppid) = rest.trim().parse::<u32>() {
                            parent_to_children.entry(ppid).or_default().push(pid);
                        }
                        break;
                    }
                }
            }
        }
        let mut stack = vec![root_pid];
        let mut descendants = Vec::new();
        while let Some(cur) = stack.pop() {
            if let Some(children) = parent_to_children.get(&cur) {
                for &ch in children {
                    descendants.push(ch);
                    stack.push(ch);
                }
            }
        }
        // Kill deepest grandchildren first so parents cannot respawn or orphan them.
        descendants.reverse();
        if !descendants.is_empty() {
            let kill_bin = if Path::new("/bin/kill").is_file() {
                Some("/bin/kill")
            } else if Path::new("/usr/bin/kill").is_file() {
                Some("/usr/bin/kill")
            } else {
                None
            };
            if let Some(kb) = kill_bin {
                let mut cmd = Command::new(kb);
                cmd.arg("-9")
                    .env_clear()
                    .stdin(Stdio::null())
                    .stdout(Stdio::null())
                    .stderr(Stdio::null());
                for pid in descendants {
                    cmd.arg(pid.to_string());
                }
                let _ = cmd.status();
            }
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = root_pid;
    }
}

/// Dev/test external subprocess STF adapter speaking line-delimited JSON over `stdin`/`stdout`
/// with verified `stf_binary_sha3_256` binary digest check, cleared environment, threaded
/// non-blocking `stdin` write + bounded `stdout` read under a single wall-clock deadline, and
/// descendant process-tree kill on timeout (`CRIT-12`).
///
/// # Mainnet Security Policy (`CRIT-12`)
/// This adapter is compiled out under `--features mainnet` (`#[cfg(not(feature = "mainnet"))]`).
/// Host subprocesses run under the validator OS user without kernel namespaces, seccomp-bpf, or
/// Landlock confinement; production mainnet validators MUST execute deterministic STF logic
/// inside the zero-reentrancy in-process `VernamCustomVm` / `VmSubnetEngine` or an externally
/// provisioned OS-sandboxed container/microVM jail.
///
/// Wire protocol:
/// - Host writes one JSON line to child `stdin`:
///   `{"subnet_id":"<hex64>","block_height":<u64>,"prev_state_root":"<hex64>","prev_state_hex":"<hex>","payload_hex":"<hex>"}\n`
/// - Child writes one JSON line to `stdout`:
///   `{"new_state_hex":"<hex>","receipts_root":"<hex64>"}\n`
#[cfg(not(feature = "mainnet"))]
#[derive(Debug, Clone)]
pub struct SubprocessStfAdapter {
    adapter_id: String,
    program: PathBuf,
    args: Vec<String>,
    stf_binary_sha3_256: [u8; 32],
    deterministic_hash: [u8; 32],
    max_step_ms: u32,
    max_payload_bytes: u32,
    max_output_bytes: usize,
}

#[cfg(not(feature = "mainnet"))]
impl SubprocessStfAdapter {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        adapter_id: impl Into<String>,
        program: impl Into<String>,
        args: Vec<String>,
        stf_binary_sha3_256: [u8; 32],
        deterministic_hash: [u8; 32],
        max_step_ms: u32,
        max_payload_bytes: u32,
        max_output_bytes: usize,
    ) -> Result<Self, SovereignSubnetError> {
        let adapter_id = adapter_id.into();
        let program_str = program.into();
        if !is_safe_ascii_name(&adapter_id, 1, MAX_ADAPTER_ID_LEN) {
            return Err(SovereignSubnetError::InvalidManifest(
                "SubprocessStfAdapter adapter_id invalid".into(),
            ));
        }
        if program_str.is_empty() {
            return Err(SovereignSubnetError::InvalidManifest(
                "SubprocessStfAdapter program path cannot be empty".into(),
            ));
        }
        if ct_eq_32(&stf_binary_sha3_256, &[0u8; 32]) {
            return Err(SovereignSubnetError::InvalidManifest(
                "SubprocessStfAdapter stf_binary_sha3_256 cannot be zero".into(),
            ));
        }
        if max_step_ms == 0 || max_step_ms > MAX_STF_STEP_MS {
            return Err(SovereignSubnetError::InvalidManifest(format!(
                "SubprocessStfAdapter max_step_ms must be in 1..={MAX_STF_STEP_MS}"
            )));
        }
        if max_payload_bytes == 0 || max_payload_bytes > MAX_STF_PAYLOAD_BYTES {
            return Err(SovereignSubnetError::InvalidManifest(format!(
                "SubprocessStfAdapter max_payload_bytes must be in 1..={MAX_STF_PAYLOAD_BYTES}"
            )));
        }
        if max_output_bytes == 0 || max_output_bytes > (MAX_STF_PAYLOAD_BYTES as usize) * 3 {
            return Err(SovereignSubnetError::InvalidManifest(
                "SubprocessStfAdapter max_output_bytes out of bounds".into(),
            ));
        }
        if ct_eq_32(&deterministic_hash, &[0u8; 32]) {
            return Err(SovereignSubnetError::InvalidManifest(
                "SubprocessStfAdapter deterministic_hash cannot be zero".into(),
            ));
        }
        let (actual_digest, canonical_program) =
            compute_binary_sha3_256(Path::new(&program_str))?;
        if !ct_eq_32(&actual_digest, &stf_binary_sha3_256) {
            return Err(SovereignSubnetError::StfExecutionFailed(
                "STF binary SHA3-256 digest mismatch".into(),
            ));
        }
        Ok(Self {
            adapter_id,
            program: canonical_program,
            args,
            stf_binary_sha3_256,
            deterministic_hash,
            max_step_ms,
            max_payload_bytes,
            max_output_bytes,
        })
    }

    /// Build the corresponding [`ExecutionEngine::CustomStfAdapter`] manifest entry.
    pub fn to_execution_engine(&self) -> ExecutionEngine {
        ExecutionEngine::CustomStfAdapter {
            adapter_id: self.adapter_id.clone(),
            max_step_ms: self.max_step_ms,
            max_payload_bytes: self.max_payload_bytes,
            deterministic_hash: self.deterministic_hash,
        }
    }
}

#[cfg(not(feature = "mainnet"))]
impl CustomStateMachine for SubprocessStfAdapter {
    fn adapter_id(&self) -> &str {
        &self.adapter_id
    }

    fn deterministic_hash(&self) -> [u8; 32] {
        self.deterministic_hash
    }

    fn execute_step(&self, input: &StfInput) -> Result<StfOutput, SovereignSubnetError> {
        let max_in = self.max_payload_bytes as usize;
        if input.payload.len() > max_in {
            return Err(SovereignSubnetError::StfPayloadTooLarge {
                actual: input.payload.len(),
                max: max_in,
            });
        }
        if input.prev_state.len() > max_in {
            return Err(SovereignSubnetError::StfPayloadTooLarge {
                actual: input.prev_state.len(),
                max: max_in,
            });
        }

        // CRIT-12: Re-verify the executable's SHA3-256 digest immediately before spawning.
        let (actual_digest, canonical_program) = compute_binary_sha3_256(&self.program)?;
        if !ct_eq_32(&actual_digest, &self.stf_binary_sha3_256) {
            return Err(SovereignSubnetError::StfExecutionFailed(
                "STF binary SHA3-256 digest mismatch before execution".into(),
            ));
        }

        let req_bytes = format!(
            "{{\"subnet_id\":\"{}\",\"block_height\":{},\"prev_state_root\":\"{}\",\"prev_state_hex\":\"{}\",\"payload_hex\":\"{}\"}}\n",
            input.subnet_id.to_hex(),
            input.block_height,
            encode_hex_32(&input.prev_state_root),
            encode_hex(&input.prev_state),
            encode_hex(&input.payload),
        )
        .into_bytes();

        // Start wall-clock deadline BEFORE spawning or writing stdin so large (>64 KiB)
        // payloads can NEVER deadlock if the child ignores stdin.
        let deadline = Instant::now() + Duration::from_millis(u64::from(self.max_step_ms));

        let mut cmd = Command::new(&canonical_program);
        cmd.args(&self.args)
            .env_clear()
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());

        let mut child = cmd
            .spawn()
            .map_err(|e| SovereignSubnetError::StfExecutionFailed(format!("spawn failed: {e}")))?;
        let child_pid = child.id();

        let Some(mut stdin) = child.stdin.take() else {
            kill_descendant_tree_best_effort(child_pid);
            let _ = child.kill();
            let _ = child.wait();
            return Err(SovereignSubnetError::StfExecutionFailed(
                "failed to acquire child stdin".into(),
            ));
        };
        let Some(stdout) = child.stdout.take() else {
            drop(stdin);
            kill_descendant_tree_best_effort(child_pid);
            let _ = child.kill();
            let _ = child.wait();
            return Err(SovereignSubnetError::StfExecutionFailed(
                "failed to acquire child stdout".into(),
            ));
        };

        // Read bounded stdout on a dedicated thread reporting over a channel so a lingering
        // grandchild holding stdout open can NEVER deadlock the validator thread on timeout.
        let cap_plus_one = self
            .max_output_bytes
            .checked_add(1)
            .ok_or(SovereignSubnetError::ArithmeticOverflow("max_output_bytes"))?;
        let (out_tx, out_rx) = mpsc::channel::<std::io::Result<Vec<u8>>>();
        let _reader_handle = thread::spawn(move || {
            let mut buf = Vec::new();
            let mut limited = stdout.take(cap_plus_one as u64);
            let res = limited.read_to_end(&mut buf).map(|_| buf);
            let _ = out_tx.send(res);
        });

        // Write stdin asynchronously on a dedicated thread so a non-reading child cannot
        // deadlock pipe writes exceeding the 64 KiB OS pipe buffer.
        let _writer_handle = thread::spawn(move || {
            let _ = stdin.write_all(&req_bytes);
            drop(stdin);
        });

        let status = loop {
            match child.try_wait() {
                Ok(Some(st)) => break st,
                Ok(None) => {
                    if Instant::now() >= deadline {
                        kill_descendant_tree_best_effort(child_pid);
                        let _ = child.kill();
                        let _ = child.wait();
                        return Err(SovereignSubnetError::StfTimeout {
                            max_step_ms: self.max_step_ms,
                        });
                    }
                    thread::sleep(Duration::from_millis(2));
                }
                Err(e) => {
                    kill_descendant_tree_best_effort(child_pid);
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(SovereignSubnetError::StfExecutionFailed(format!(
                        "try_wait failed: {e}"
                    )));
                }
            }
        };

        // Bounded wait for stdout EOF (guards against an exited parent leaving a grandchild
        // holding stdout open).
        let remaining = deadline.saturating_duration_since(Instant::now());
        let raw_stdout = match out_rx.recv_timeout(remaining) {
            Ok(Ok(bytes)) => bytes,
            Ok(Err(e)) => {
                return Err(SovereignSubnetError::StfExecutionFailed(format!(
                    "stdout read: {e}"
                )));
            }
            Err(mpsc::RecvTimeoutError::Timeout) => {
                kill_descendant_tree_best_effort(child_pid);
                return Err(SovereignSubnetError::StfTimeout {
                    max_step_ms: self.max_step_ms,
                });
            }
            Err(mpsc::RecvTimeoutError::Disconnected) => {
                return Err(SovereignSubnetError::StfExecutionFailed(
                    "stdout reader terminated unexpectedly".into(),
                ));
            }
        };

        if raw_stdout.len() > self.max_output_bytes {
            return Err(SovereignSubnetError::StfOutputTooLarge {
                max: self.max_output_bytes,
            });
        }
        if !status.success() {
            return Err(SovereignSubnetError::StfExecutionFailed(format!(
                "subprocess exited with non-zero status {status}"
            )));
        }

        let text = core::str::from_utf8(&raw_stdout)
            .map_err(|_| SovereignSubnetError::StfExecutionFailed("non-UTF8 stdout".into()))?;
        let trimmed = text.trim();
        if trimmed.contains('\n') {
            return Err(SovereignSubnetError::StfExecutionFailed(
                "subprocess emitted multiple lines; expected single JSON line".into(),
            ));
        }

        let val = tiny_json::parse_strict_json(trimmed, self.max_output_bytes)
            .map_err(SovereignSubnetError::InvalidJson)?;
        let obj = val.as_object().map_err(SovereignSubnetError::InvalidJson)?;
        tiny_json::require_exact_keys(obj, &["new_state_hex", "receipts_root"])
            .map_err(SovereignSubnetError::InvalidJson)?;

        let new_state = decode_hex(
            obj["new_state_hex"]
                .as_str()
                .map_err(SovereignSubnetError::InvalidJson)?,
            max_in,
        )?;
        let receipts_root = decode_hex_32(
            obj["receipts_root"]
                .as_str()
                .map_err(SovereignSubnetError::InvalidJson)?,
        )?;
        let new_state_root =
            compute_stf_state_root(input.subnet_id, input.block_height, &new_state);

        Ok(StfOutput {
            new_state,
            new_state_root,
            receipts_root,
        })
    }
}

// ============================================================================
// L1 State-Root Anchoring & 1-of-N Optimistic Fraud Proof Slashing
// ============================================================================

/// WOTS+-signed L1 state-root and receipts-root anchor posted by an optimistic subnet sequencer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubnetStateAnchor {
    pub chain_id: u64,
    pub subnet_id: SubnetId,
    pub crypto_suite: CryptoSuiteId,
    pub block_height: u64,
    pub prev_state_root: [u8; 32],
    pub claimed_new_state_root: [u8; 32],
    pub claimed_receipts_root: [u8; 32],
    pub payload_hash: [u8; 32],
    pub submitted_at_secs: u64,
    pub challenge_deadline_secs: u64,
    pub sequencer_pubkey: OtsPublicKey,
    pub sequencer_sig: OtsSignature,
}

impl SubnetStateAnchor {
    /// Canonical domain-separated SHA3-256 digest signed by the sequencer.
    #[allow(clippy::too_many_arguments)]
    pub fn canonical_signing_digest(
        chain_id: u64,
        subnet_id: SubnetId,
        crypto_suite: CryptoSuiteId,
        block_height: u64,
        prev_state_root: &[u8; 32],
        claimed_new_state_root: &[u8; 32],
        claimed_receipts_root: &[u8; 32],
        payload_hash: &[u8; 32],
        submitted_at_secs: u64,
        challenge_deadline_secs: u64,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(STF_ANCHOR_SIGN_DOMAIN_V1);
        h.update(&crypto_suite.domain_separator());
        h.update(&chain_id.to_le_bytes());
        h.update(subnet_id.as_bytes());
        h.update(&block_height.to_le_bytes());
        h.update(prev_state_root);
        h.update(claimed_new_state_root);
        h.update(claimed_receipts_root);
        h.update(payload_hash);
        h.update(&submitted_at_secs.to_le_bytes());
        h.update(&challenge_deadline_secs.to_le_bytes());
        h.finalize()
    }

    /// Production constructor signing a state-root anchor using a WAL-burned
    /// [`vernam_rs::vernam_persist::OneTimeOtsLeaf`] (`MED-03`).
    #[allow(clippy::too_many_arguments)]
    pub fn sign_with_verified_leaf(
        sequencer_tree: &OtsMerkleTree,
        sequencer_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        subnet_id: SubnetId,
        crypto_suite: CryptoSuiteId,
        block_height: u64,
        prev_state_root: [u8; 32],
        claimed_new_state_root: [u8; 32],
        claimed_receipts_root: [u8; 32],
        payload_hash: [u8; 32],
        submitted_at_secs: u64,
        challenge_window_secs: u64,
    ) -> Result<Self, SovereignSubnetError> {
        let challenge_deadline_secs = submitted_at_secs
            .checked_add(challenge_window_secs)
            .ok_or(SovereignSubnetError::ArithmeticOverflow(
                "challenge_deadline_secs",
            ))?;
        let digest = Self::canonical_signing_digest(
            chain_id,
            subnet_id,
            crypto_suite,
            block_height,
            &prev_state_root,
            &claimed_new_state_root,
            &claimed_receipts_root,
            &payload_hash,
            submitted_at_secs,
            challenge_deadline_secs,
        );
        let sequencer_sig = sequencer_tree.sign_with_verified_leaf(
            sequencer_seed,
            leaf,
            TxDomain::ValidatorConsensus,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            subnet_id,
            crypto_suite,
            block_height,
            prev_state_root,
            claimed_new_state_root,
            claimed_receipts_root,
            payload_hash,
            submitted_at_secs,
            challenge_deadline_secs,
            sequencer_pubkey: sequencer_tree.public_key(),
            sequencer_sig,
        })
    }

    /// Sign a state-root anchor using a raw WOTS+ Merkle tree leaf index
    /// (gated off on mainnet builds, `MED-03`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        sequencer_tree: &OtsMerkleTree,
        sequencer_seed: &OtsSecretSeed,
        leaf_index: u32,
        chain_id: u64,
        subnet_id: SubnetId,
        crypto_suite: CryptoSuiteId,
        block_height: u64,
        prev_state_root: [u8; 32],
        claimed_new_state_root: [u8; 32],
        claimed_receipts_root: [u8; 32],
        payload_hash: [u8; 32],
        submitted_at_secs: u64,
        challenge_window_secs: u64,
    ) -> Result<Self, SovereignSubnetError> {
        let challenge_deadline_secs = submitted_at_secs
            .checked_add(challenge_window_secs)
            .ok_or(SovereignSubnetError::ArithmeticOverflow(
                "challenge_deadline_secs",
            ))?;
        let digest = Self::canonical_signing_digest(
            chain_id,
            subnet_id,
            crypto_suite,
            block_height,
            &prev_state_root,
            &claimed_new_state_root,
            &claimed_receipts_root,
            &payload_hash,
            submitted_at_secs,
            challenge_deadline_secs,
        );
        let sequencer_sig = sequencer_tree.sign_leaf_raw(
            sequencer_seed,
            leaf_index,
            TxDomain::ValidatorConsensus,
            chain_id,
            &digest,
        )?;
        Ok(Self {
            chain_id,
            subnet_id,
            crypto_suite,
            block_height,
            prev_state_root,
            claimed_new_state_root,
            claimed_receipts_root,
            payload_hash,
            submitted_at_secs,
            challenge_deadline_secs,
            sequencer_pubkey: sequencer_tree.public_key(),
            sequencer_sig,
        })
    }

    /// Verify the sequencer's WOTS+ signature on this anchor.
    pub fn verify_signature(&self, expected_chain_id: u64) -> Result<[u8; 32], SovereignSubnetError> {
        if self.chain_id != expected_chain_id {
            return Err(SovereignSubnetError::InvalidAnchor(format!(
                "anchor chain_id mismatch: expected {expected_chain_id}, got {}",
                self.chain_id
            )));
        }
        let digest = Self::canonical_signing_digest(
            self.chain_id,
            self.subnet_id,
            self.crypto_suite,
            self.block_height,
            &self.prev_state_root,
            &self.claimed_new_state_root,
            &self.claimed_receipts_root,
            &self.payload_hash,
            self.submitted_at_secs,
            self.challenge_deadline_secs,
        );
        verify_ots_signature(
            &self.sequencer_pubkey,
            TxDomain::ValidatorConsensus,
            expected_chain_id,
            &digest,
            &self.sequencer_sig,
        )?;
        Ok(digest)
    }
}

/// 1-of-N optimistic re-execution fraud proof challenging an invalid [`SubnetStateAnchor`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OptimisticStfFraudProof {
    pub anchor: SubnetStateAnchor,
    pub prev_state: Vec<u8>,
    pub payload: Vec<u8>,
    pub challenger: VernamAddress,
}

/// Outcome of a verified fraud proof and sequencer bond slash.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FraudSlashReceipt {
    pub subnet_id: SubnetId,
    pub block_height: u64,
    pub slashed_sequencer: VernamAddress,
    pub challenger: VernamAddress,
    pub claimed_root: [u8; 32],
    pub honest_root: [u8; 32],
    pub claimed_receipts_root: [u8; 32],
    pub honest_receipts_root: [u8; 32],
    pub total_slashed: u64,
    pub challenger_reward: u64,
    pub burned_bond: u64,
    pub frozen_exits: usize,
}

/// L1 optimistic anchoring & fraud-proof slashing controller for a sovereign subnet.
#[derive(Debug, Clone)]
pub struct OptimisticSubnetRollup {
    chain_id: u64,
    subnet_id: SubnetId,
    crypto_suite: CryptoSuiteId,
    sequencer: VernamAddress,
    challenge_window_secs: u64,
    expected_adapter_id: String,
    expected_deterministic_hash: [u8; 32],
    sequencer_bond: u64,
    halted: bool,
    last_l1_time_secs: u64,
    latest_height: u64,
    latest_state_root: [u8; 32],
    anchors: BTreeMap<u64, SubnetStateAnchor>,
    slashed_heights: BTreeSet<u64>,
    slashed_anchors: BTreeSet<[u8; 32]>,
    spent_leaves: SpentLeafRegistry,
}

impl OptimisticSubnetRollup {
    /// Initialize an L1 optimistic anchor controller from a validated [`VernamSubnetManifest`].
    ///
    /// Pins the manifest's `ExecutionEngine::CustomStfAdapter` (`adapter_id` and
    /// `deterministic_hash`) so fraud proofs can only execute against the exact authorized STF
    /// (`HIGH-04`).
    pub fn from_manifest(
        manifest: &VernamSubnetManifest,
        genesis_state: &[u8],
        initial_sequencer_bond: u64,
    ) -> Result<Self, SovereignSubnetError> {
        manifest.validate()?;
        let (challenge_window_secs, sequencer) = match manifest.consensus {
            ConsensusProfile::L2OptimisticRollup {
                challenge_window_secs,
                sequencer,
            } => (challenge_window_secs, sequencer),
            _ => {
                return Err(SovereignSubnetError::InvalidManifest(
                    "OptimisticSubnetRollup requires ConsensusProfile::L2OptimisticRollup".into(),
                ));
            }
        };
        let (expected_adapter_id, expected_deterministic_hash) = match &manifest.execution {
            ExecutionEngine::CustomStfAdapter {
                adapter_id,
                deterministic_hash,
                ..
            } => (adapter_id.clone(), *deterministic_hash),
            _ => {
                return Err(SovereignSubnetError::InvalidManifest(
                    "OptimisticSubnetRollup requires ExecutionEngine::CustomStfAdapter".into(),
                ));
            }
        };
        if initial_sequencer_bond == 0 {
            return Err(SovereignSubnetError::InvalidAmount(
                "initial_sequencer_bond must be > 0",
            ));
        }
        let subnet_id = manifest.derive_subnet_id()?;
        let genesis_root = compute_stf_state_root(subnet_id, 0, genesis_state);
        Ok(Self {
            chain_id: manifest.chain_id,
            subnet_id,
            crypto_suite: manifest.crypto_suite,
            sequencer,
            challenge_window_secs,
            expected_adapter_id,
            expected_deterministic_hash,
            sequencer_bond: initial_sequencer_bond,
            halted: false,
            last_l1_time_secs: 0,
            latest_height: 0,
            latest_state_root: genesis_root,
            anchors: BTreeMap::new(),
            slashed_heights: BTreeSet::new(),
            slashed_anchors: BTreeSet::new(),
            spent_leaves: SpentLeafRegistry::default(),
        })
    }

    #[inline]
    pub const fn subnet_id(&self) -> SubnetId {
        self.subnet_id
    }

    #[inline]
    pub const fn sequencer_bond(&self) -> u64 {
        self.sequencer_bond
    }

    #[inline]
    pub const fn is_halted(&self) -> bool {
        self.halted
    }

    #[inline]
    pub const fn latest_height(&self) -> u64 {
        self.latest_height
    }

    #[inline]
    pub const fn latest_state_root(&self) -> [u8; 32] {
        self.latest_state_root
    }

    /// Submit and authenticate a new sequential L1 state-root anchor against L1 consensus time
    /// `now_secs` (`CRIT-10`, `CRIT-11`).
    pub fn submit_anchor(
        &mut self,
        anchor: SubnetStateAnchor,
        now_secs: u64,
    ) -> Result<(), SovereignSubnetError> {
        // CRIT-10: Forbid zero-bond continuation or re-anchoring after slashing halt.
        if self.halted || self.sequencer_bond == 0 {
            return Err(SovereignSubnetError::InvalidAnchor(
                "rollup is halted with zero sequencer bond; anchor submission forbidden".into(),
            ));
        }
        if self.slashed_heights.contains(&anchor.block_height) {
            return Err(SovereignSubnetError::AlreadySlashed(anchor.block_height));
        }
        if !anchor.subnet_id.ct_eq(&self.subnet_id) {
            return Err(SovereignSubnetError::InvalidAnchor(
                "anchor subnet_id mismatch".into(),
            ));
        }
        if anchor.crypto_suite != self.crypto_suite {
            return Err(SovereignSubnetError::InvalidAnchor(
                "anchor crypto_suite mismatch".into(),
            ));
        }
        // CRIT-11: Enforce monotonic L1 time and exact match with L1 verifier-observed `now_secs`.
        if now_secs < self.last_l1_time_secs {
            return Err(SovereignSubnetError::InvalidAnchor(format!(
                "L1 clock regression: now_secs {now_secs} < last_l1_time_secs {}",
                self.last_l1_time_secs
            )));
        }
        if anchor.submitted_at_secs != now_secs {
            return Err(SovereignSubnetError::InvalidAnchor(format!(
                "anchor submitted_at_secs {} does not match L1 now_secs {now_secs}",
                anchor.submitted_at_secs
            )));
        }
        let expected_height = self
            .latest_height
            .checked_add(1)
            .ok_or(SovereignSubnetError::ArithmeticOverflow("anchor_height"))?;
        if anchor.block_height != expected_height {
            return Err(SovereignSubnetError::InvalidAnchor(format!(
                "expected sequential block_height {expected_height}, got {}",
                anchor.block_height
            )));
        }
        if !ct_eq_32(&anchor.prev_state_root, &self.latest_state_root) {
            return Err(SovereignSubnetError::InvalidAnchor(
                "anchor prev_state_root does not chain to latest_state_root".into(),
            ));
        }
        let expected_deadline = now_secs
            .checked_add(self.challenge_window_secs)
            .ok_or(SovereignSubnetError::ArithmeticOverflow("anchor_deadline"))?;
        if anchor.challenge_deadline_secs != expected_deadline {
            return Err(SovereignSubnetError::InvalidAnchor(
                "anchor challenge_deadline_secs mismatch".into(),
            ));
        }
        let signer_addr = anchor.sequencer_pubkey.address();
        if !ct_eq_32(signer_addr.as_bytes(), self.sequencer.as_bytes()) {
            return Err(SovereignSubnetError::InvalidAnchor(
                "anchor signer does not match authorized sequencer".into(),
            ));
        }
        let digest = anchor.verify_signature(self.chain_id)?;
        if self.slashed_anchors.contains(&digest) {
            return Err(SovereignSubnetError::AlreadySlashed(anchor.block_height));
        }
        self.spent_leaves
            .check_unspent(signer_addr, anchor.sequencer_sig.leaf_index, digest)
            .map_err(|e| SovereignSubnetError::ReplayDetected(e.to_string()))?;
        self.spent_leaves
            .mark_spent(signer_addr, anchor.sequencer_sig.leaf_index, digest)
            .map_err(|e| SovereignSubnetError::ReplayDetected(e.to_string()))?;

        self.latest_height = anchor.block_height;
        self.latest_state_root = anchor.claimed_new_state_root;
        self.last_l1_time_secs = now_secs;
        self.anchors.insert(anchor.block_height, anchor);
        Ok(())
    }

    /// Verify a 1-of-N [`OptimisticStfFraudProof`] by deterministically re-executing `stf`.
    ///
    /// Enforces:
    /// - Exact STF identity match against the manifest-pinned `(adapter_id, deterministic_hash)`
    ///   (`HIGH-04`).
    /// - Both `claimed_new_state_root` and `claimed_receipts_root` verification (`HIGH-04`).
    /// - Full suffix pruning (`anchors.split_off(&height)`) + rollup halt on slash so child
    ///   anchors can NEVER un-revert a slashed height and zero-bond continuation is impossible
    ///   (`CRIT-10`).
    pub fn verify_and_slash_fraud_proof(
        &mut self,
        proof: &OptimisticStfFraudProof,
        stf: &dyn CustomStateMachine,
        now_secs: u64,
        turnstile: Option<&mut SubnetTurnstileVault>,
    ) -> Result<FraudSlashReceipt, SovereignSubnetError> {
        // HIGH-04: Pin STF identity to the manifest's execution engine.
        if stf.adapter_id() != self.expected_adapter_id
            || !ct_eq_32(&stf.deterministic_hash(), &self.expected_deterministic_hash)
        {
            return Err(SovereignSubnetError::InvalidAnchor(
                "STF adapter_id or deterministic_hash does not match manifest execution engine"
                    .into(),
            ));
        }
        if now_secs < self.last_l1_time_secs {
            return Err(SovereignSubnetError::InvalidAnchor(format!(
                "L1 clock regression: now_secs {now_secs} < last_l1_time_secs {}",
                self.last_l1_time_secs
            )));
        }

        let height = proof.anchor.block_height;
        let proof_digest = proof.anchor.verify_signature(self.chain_id)?;
        if self.slashed_anchors.contains(&proof_digest) || self.slashed_heights.contains(&height) {
            return Err(SovereignSubnetError::AlreadySlashed(height));
        }
        let recorded = self
            .anchors
            .get(&height)
            .ok_or_else(|| {
                SovereignSubnetError::InvalidAnchor(format!("no anchor at height {height}"))
            })?
            .clone();

        // Constant-time verification that proof anchor matches the recorded L1 anchor.
        let recorded_digest = recorded.verify_signature(self.chain_id)?;
        if !ct_eq_32(&recorded_digest, &proof_digest) {
            return Err(SovereignSubnetError::InvalidAnchor(
                "fraud proof anchor does not match recorded L1 anchor".into(),
            ));
        }

        if now_secs < recorded.submitted_at_secs {
            return Err(SovereignSubnetError::InvalidAnchor(
                "challenge timestamp precedes anchor submission timestamp".into(),
            ));
        }
        if now_secs > recorded.challenge_deadline_secs {
            return Err(SovereignSubnetError::ChallengeWindowExpired {
                now_secs,
                deadline_secs: recorded.challenge_deadline_secs,
            });
        }

        // Verify pre-state and payload commitments against the anchor in constant time.
        let prev_height = height
            .checked_sub(1)
            .ok_or(SovereignSubnetError::InvalidAnchor(
                "cannot challenge genesis height 0".into(),
            ))?;
        let computed_prev_root =
            compute_stf_state_root(self.subnet_id, prev_height, &proof.prev_state);
        if !ct_eq_32(&computed_prev_root, &recorded.prev_state_root) {
            return Err(SovereignSubnetError::FraudProofPreimageMismatch(
                "prev_state_root",
            ));
        }
        let computed_payload_hash = compute_stf_payload_hash(self.subnet_id, &proof.payload);
        if !ct_eq_32(&computed_payload_hash, &recorded.payload_hash) {
            return Err(SovereignSubnetError::FraudProofPreimageMismatch(
                "payload_hash",
            ));
        }

        // Re-execute the deterministic STF honestly.
        let honest_out = stf.execute_step(&StfInput {
            subnet_id: self.subnet_id,
            block_height: height,
            prev_state_root: recorded.prev_state_root,
            prev_state: proof.prev_state.clone(),
            payload: proof.payload.clone(),
        })?;

        let state_matches = ct_eq_32(&honest_out.new_state_root, &recorded.claimed_new_state_root);
        let receipts_matches = ct_eq_32(&honest_out.receipts_root, &recorded.claimed_receipts_root);
        if state_matches && receipts_matches {
            return Err(SovereignSubnetError::FraudProofStateIsHonest);
        }

        // Fraud proven! Prune the entire fraudulent suffix (>= height), slash sequencer bond,
        // halt further anchor submission, revert state root, and freeze turnstile exits.
        let total_slashed = self.sequencer_bond;
        let challenger_reward = total_slashed / 2;
        let burned_bond = total_slashed
            .checked_sub(challenger_reward)
            .ok_or(SovereignSubnetError::ArithmeticOverflow("burned_bond"))?;
        let _pruned_suffix = self.anchors.split_off(&height);
        self.sequencer_bond = 0;
        self.halted = true;
        self.slashed_heights.insert(height);
        self.slashed_anchors.insert(recorded_digest);
        self.latest_height = prev_height;
        self.latest_state_root = recorded.prev_state_root;
        self.last_l1_time_secs = now_secs;

        let frozen_exits = match turnstile {
            Some(vault) => vault.freeze_subnet_exits(self.subnet_id),
            None => 0,
        };

        Ok(FraudSlashReceipt {
            subnet_id: self.subnet_id,
            block_height: height,
            slashed_sequencer: self.sequencer,
            challenger: proof.challenger,
            claimed_root: recorded.claimed_new_state_root,
            honest_root: honest_out.new_state_root,
            claimed_receipts_root: recorded.claimed_receipts_root,
            honest_receipts_root: honest_out.receipts_root,
            total_slashed,
            challenger_reward,
            burned_bond,
            frozen_exits,
        })
    }
}

// ============================================================================
// Unit & Adversarial Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use vernam_rs::ots_sig::MIN_TREE_HEIGHT;

    fn make_keypair(seed_byte: u8) -> (OtsSecretSeed, OtsMerkleTree, VernamAddress) {
        let seed = OtsSecretSeed::from_master_seed(&[seed_byte; 32]);
        let tree =
            OtsMerkleTree::from_seed(&seed, seed.derive_pub_seed(), MIN_TREE_HEIGHT).expect("ots tree");
        let addr = tree.address();
        (seed, tree, addr)
    }

    #[test]
    fn test_all_five_subnet_presets_validate_and_roundtrip_binary_and_json() {
        let (_seed, _tree, creator) = make_keypair(20);
        let mut seen_ids = BTreeSet::new();

        for (idx, preset) in SubnetPreset::all().into_iter().enumerate() {
            let name = format!("PresetSubnet-{idx}");
            let manifest = preset.build_manifest(&name, 500 + idx as u64, creator, idx as u64);
            manifest.validate().expect("preset must validate");

            // Canonical binary roundtrip + zero-trailing-bytes check
            let bin = manifest.to_canonical_bytes().expect("to_canonical_bytes");
            let dec = VernamSubnetManifest::from_canonical_bytes(&bin).expect("from_canonical");
            assert_eq!(manifest, dec);

            let mut trailing = bin.clone();
            trailing.push(0xFF);
            assert!(matches!(
                VernamSubnetManifest::from_canonical_bytes(&trailing),
                Err(SovereignSubnetError::TrailingBytes { remaining: 1 })
            ));

            // Deterministic JSON roundtrip + strict trailing check
            let json = manifest.to_json().expect("to_json");
            let from_j = VernamSubnetManifest::from_json(&json).expect("from_json");
            assert_eq!(manifest, from_j);
            assert!(VernamSubnetManifest::from_json(&format!("{json} garbage")).is_err());

            // Deterministic SubnetId is unique across presets
            let sid = manifest.derive_subnet_id().expect("derive_subnet_id");
            assert!(seen_ids.insert(sid));
        }
        assert_eq!(seen_ids.len(), 5);
    }

    #[test]
    fn test_crypto_agility_domain_separation_and_custom_manifest_validation() {
        let (_seed, _tree, creator) = make_keypair(21);
        let base = SubnetPreset::MinimalCash.build_manifest("CryptoAgility", 9001, creator, 0);

        let m_wots = base.clone().with_crypto_suite(CryptoSuiteId::WotsSha3_256);
        let m_hybrid = base.clone().with_crypto_suite(CryptoSuiteId::HybridWotsUss);
        let m_future = base
            .clone()
            .with_crypto_suite(CryptoSuiteId::ReservedFutureHash(7));

        assert_ne!(
            m_wots.crypto_suite.domain_separator(),
            m_hybrid.crypto_suite.domain_separator()
        );
        assert_ne!(
            m_hybrid.crypto_suite.domain_separator(),
            m_future.crypto_suite.domain_separator()
        );
        assert_ne!(
            m_wots.derive_subnet_id().unwrap(),
            m_hybrid.derive_subnet_id().unwrap()
        );
        assert_ne!(
            m_hybrid.derive_subnet_id().unwrap(),
            m_future.derive_subnet_id().unwrap()
        );

        // JSON + binary roundtrip for ReservedFutureHash + CustomAssetFee + CustomStfAdapter
        let custom_asset = AssetId::from_bytes([0x42; 32]);
        let custom = m_future
            .with_fee_model(FeeModel::CustomAssetFee {
                asset_id: custom_asset,
                base_fee: 25,
                burn_bps: 100,
            })
            .with_execution(ExecutionEngine::CustomStfAdapter {
                adapter_id: "ai-kv-rollup-v1".to_owned(),
                max_step_ms: 500,
                max_payload_bytes: 65_536,
                deterministic_hash: [0x99; 32],
            });
        let j = custom.to_json().expect("custom to_json");
        assert_eq!(custom, VernamSubnetManifest::from_json(&j).unwrap());
        let b = custom.to_canonical_bytes().expect("custom bin");
        assert_eq!(custom, VernamSubnetManifest::from_canonical_bytes(&b).unwrap());

        // Invalid ReservedFutureHash(1) or invalid BFT quorum MUST be rejected
        let bad_suite = base
            .clone()
            .with_crypto_suite(CryptoSuiteId::ReservedFutureHash(1));
        assert!(bad_suite.validate().is_err());

        let bad_bft = base.with_consensus(ConsensusProfile::FederatedBft {
            committee_size: 6,
            quorum: 4, // 4*3 = 12 == 6*2 -> not strictly > 2/3!
        });
        assert!(bad_bft.validate().is_err());
    }

    #[test]
    fn test_turnstile_vault_blocks_over_withdrawal_and_enforces_maturity_and_nullifiers() {
        let (creator_seed, creator_tree, creator) = make_keypair(22);
        let (_s2, _t2, alice) = make_keypair(23);
        let (_s3, _t3, attacker) = make_keypair(24);

        let manifest = SubnetPreset::AiAgentSwarm
            .build_manifest("SwarmShard", 700, creator, 1)
            .with_exit_maturity_secs(3_600);
        let custom_asset = AssetId::from_bytes([0x77; 32]);

        let mut vault = SubnetTurnstileVault::new();
        let subnet_id = vault.register_manifest(&manifest).expect("register subnet");

        // Deposit 10_000 VRNM and 5_000 custom_asset
        vault.deposit(subnet_id, AssetId::VRNM, 10_000).unwrap();
        vault.deposit(subnet_id, custom_asset, 5_000).unwrap();

        let sign_exit = |leaf: u32, asset: AssetId, recip: VernamAddress, amt: u64, nul: [u8; 32]| {
            SignedTurnstileExitProof::sign(
                &creator_tree,
                &creator_seed,
                leaf,
                700,
                subnet_id,
                asset,
                recip,
                amt,
                nul,
                [0xAA; 32],
            )
            .unwrap()
        };

        // Compromised subnet tries to mint/withdraw 10_001 VRNM (> 10_000 deposited) -> BLOCKED!
        let over_proof = sign_exit(0, AssetId::VRNM, attacker, 10_001, [0x01; 32]);
        assert!(matches!(
            vault.request_exit(&over_proof, 1_000),
            Err(SovereignSubnetError::TurnstileOverWithdrawal {
                requested: 10_001,
                available: 10_000,
                ..
            })
        ));

        // Legitimate exit of 6_000 VRNM queued at t=1_000 (matures at t=4_600)
        let ok_proof = sign_exit(1, AssetId::VRNM, alice, 6_000, [0x11; 32]);
        let exit1 = vault.request_exit(&ok_proof, 1_000).expect("queue exit1");
        assert_eq!(exit1.mature_at_secs, 4_600);

        // Nullifier replay MUST be rejected!
        let replay_nul = sign_exit(2, AssetId::VRNM, attacker, 1, [0x11; 32]);
        assert!(matches!(
            vault.request_exit(&replay_nul, 1_001),
            Err(SovereignSubnetError::NullifierAlreadySpent { .. })
        ));

        // Second exit attempting 4_001 VRNM (6_000 pending + 4_001 = 10_001 > 10_000) -> BLOCKED!
        let over_proof2 = sign_exit(3, AssetId::VRNM, attacker, 4_001, [0x12; 32]);
        assert!(matches!(
            vault.request_exit(&over_proof2, 1_002),
            Err(SovereignSubnetError::TurnstileOverWithdrawal {
                requested: 4_001,
                available: 4_000,
                ..
            })
        ));

        // Cross-asset isolation: custom_asset still has full 5_000 available, cannot withdraw 5_001
        let over_custom = sign_exit(4, custom_asset, attacker, 5_001, [0x13; 32]);
        assert!(matches!(
            vault.request_exit(&over_custom, 1_003),
            Err(SovereignSubnetError::TurnstileOverWithdrawal {
                requested: 5_001,
                available: 5_000,
                ..
            })
        ));

        // Early claim at t=4_599 MUST fail (T_maturity enforced)
        assert!(matches!(
            vault.claim_mature_exit(exit1.exit_id, 4_599),
            Err(SovereignSubnetError::ExitNotMature {
                now_secs: 4_599,
                mature_at_secs: 4_600,
            })
        ));

        // Mature claim at t=4_600 succeeds
        let claimed = vault.claim_mature_exit(exit1.exit_id, 4_600).unwrap();
        assert_eq!(claimed.amount, 6_000);
        assert_eq!(claimed.recipient, alice);

        // Double-claim MUST fail
        assert!(matches!(
            vault.claim_mature_exit(exit1.exit_id, 5_000),
            Err(SovereignSubnetError::ExitAlreadyFinalized(_))
        ));

        // Remaining available is strictly 4_000
        let b = vault.bucket(subnet_id, AssetId::VRNM);
        assert_eq!(b.total_deposited, 10_000);
        assert_eq!(b.total_withdrawn, 6_000);
        assert_eq!(b.pending_exits_total, 0);
        assert_eq!(b.available_for_exit().unwrap(), 4_000);
        vault.verify_containment_invariant().unwrap();
    }

    #[test]
    fn test_closure_stf_adapter_determinism_and_payload_bounds() {
        let subnet_id = SubnetId::from_bytes([0x55; 32]);
        // Simple deterministic counter STF: state is 8-byte LE u64; payload is 8-byte LE delta.
        let adapter = ClosureStfAdapter::new(
            "counter-stf-v1",
            [0x33; 32],
            64,
            |inp: &StfInput| -> Result<(Vec<u8>, [u8; 32]), SovereignSubnetError> {
                if inp.prev_state.len() != 8 || inp.payload.len() != 8 {
                    return Err(SovereignSubnetError::StfExecutionFailed(
                        "expected 8-byte state and 8-byte delta".into(),
                    ));
                }
                let prev = u64::from_le_bytes(inp.prev_state[0..8].try_into().unwrap());
                let delta = u64::from_le_bytes(inp.payload[0..8].try_into().unwrap());
                let next = prev
                    .checked_add(delta)
                    .ok_or(SovereignSubnetError::ArithmeticOverflow("counter"))?;
                let new_state = next.to_le_bytes().to_vec();
                let mut h = Sha3_256::new();
                h.update(b"COUNTER_RECEIPT");
                h.update(&new_state);
                Ok((new_state, h.finalize()))
            },
        )
        .expect("closure adapter");

        let genesis = 100u64.to_le_bytes().to_vec();
        let prev_root = compute_stf_state_root(subnet_id, 0, &genesis);
        let input = StfInput {
            subnet_id,
            block_height: 1,
            prev_state_root: prev_root,
            prev_state: genesis.clone(),
            payload: 42u64.to_le_bytes().to_vec(),
        };

        let out1 = adapter.execute_step(&input).expect("step 1");
        let out2 = adapter.execute_step(&input).expect("step 2");
        assert_eq!(out1, out2);
        assert_eq!(out1.new_state, 142u64.to_le_bytes().to_vec());

        // Oversized payload (> 64 bytes) MUST be rejected before execution
        let huge = StfInput {
            payload: vec![0u8; 65],
            ..input
        };
        assert!(matches!(
            adapter.execute_step(&huge),
            Err(SovereignSubnetError::StfPayloadTooLarge {
                actual: 65,
                max: 64
            })
        ));
    }

    #[cfg(not(feature = "mainnet"))]
    #[test]
    fn test_subprocess_stf_adapter_deterministic_execution() {
        let (sh_digest, _) = compute_binary_sha3_256(Path::new("/bin/sh")).expect("hash /bin/sh");
        // Pure POSIX shell builtins (works under strict `env_clear()`): reads JSON stdin line
        // and emits deterministic line-delimited JSON response.
        let script = r#"IFS= read -r line; printf '{"new_state_hex":"0001020304050607","receipts_root":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}\n'"#;
        let adapter = SubprocessStfAdapter::new(
            "sh-deterministic-v1",
            "/bin/sh",
            vec!["-c".to_owned(), script.to_owned()],
            sh_digest,
            [0xAA; 32],
            2_000,
            4_096,
            4_096,
        )
        .expect("subprocess adapter");

        let subnet_id = SubnetId::from_bytes([0x88; 32]);
        let prev_state = vec![1, 2, 3, 4];
        let input = StfInput {
            subnet_id,
            block_height: 1,
            prev_state_root: compute_stf_state_root(subnet_id, 0, &prev_state),
            prev_state,
            payload: b"transfer:alice->bob:10".to_vec(),
        };

        let out1 = adapter.execute_step(&input).expect("subprocess run 1");
        let out2 = adapter.execute_step(&input).expect("subprocess run 2");
        assert_eq!(out1, out2);
        assert_eq!(out1.new_state, vec![0, 1, 2, 3, 4, 5, 6, 7]);
        assert_eq!(out1.receipts_root, [0xAA; 32]);
        assert_eq!(
            out1.new_state_root,
            compute_stf_state_root(subnet_id, 1, &[0, 1, 2, 3, 4, 5, 6, 7])
        );
    }

    #[cfg(not(feature = "mainnet"))]
    #[test]
    fn test_subprocess_stf_adapter_rejects_timeout_and_oversize_input_and_output() {
        let (sh_digest, _) = compute_binary_sha3_256(Path::new("/bin/sh")).expect("hash /bin/sh");
        let subnet_id = SubnetId::from_bytes([0x99; 32]);
        let base_input = StfInput {
            subnet_id,
            block_height: 1,
            prev_state_root: compute_stf_state_root(subnet_id, 0, b"init"),
            prev_state: b"init".to_vec(),
            payload: b"tx".to_vec(),
        };

        // 1. Infinite busy-loop subprocess MUST be killed cleanly on wall-clock timeout
        let timeout_adapter = SubprocessStfAdapter::new(
            "sh-hang",
            "/bin/sh",
            vec!["-c".to_owned(), "while :; do :; done".to_owned()],
            sh_digest,
            [0xBB; 32],
            80, // 80ms strict timeout
            1_024,
            1_024,
        )
        .unwrap();
        let start = Instant::now();
        let res = timeout_adapter.execute_step(&base_input);
        assert!(matches!(
            res,
            Err(SovereignSubnetError::StfTimeout { max_step_ms: 80 })
        ));
        assert!(start.elapsed() < Duration::from_secs(2));

        // 2. Oversized stdout flood MUST be rejected with StfOutputTooLarge (no OOM)
        let flood_script = "i=0; while [ $i -lt 60 ]; do printf 'aaaaaaaaaaaaaaaaaaaa'; i=$((i+1)); done";
        let flood_adapter = SubprocessStfAdapter::new(
            "sh-flood",
            "/bin/sh",
            vec!["-c".to_owned(), flood_script.to_owned()],
            sh_digest,
            [0xCC; 32],
            2_000,
            1_024,
            256, // strict 256-byte stdout cap; script emits 1_200 bytes
        )
        .unwrap();
        assert!(matches!(
            flood_adapter.execute_step(&base_input),
            Err(SovereignSubnetError::StfOutputTooLarge { max: 256 })
        ));

        // 3. Oversized input payload MUST be rejected before spawning
        let big_in = StfInput {
            payload: vec![0x41; 1_025],
            ..base_input
        };
        assert!(matches!(
            flood_adapter.execute_step(&big_in),
            Err(SovereignSubnetError::StfPayloadTooLarge {
                actual: 1_025,
                max: 1_024
            })
        ));
    }

    #[test]
    fn test_optimistic_stf_fraud_proof_slashes_cheating_sequencer_and_freezes_turnstile() {
        let (seq_seed, seq_tree, sequencer) = make_keypair(30);
        let (_ch_seed, _ch_tree, challenger) = make_keypair(31);
        let (_u_seed, _u_tree, user) = make_keypair(32);

        let stf = ClosureStfAdapter::new(
            "sum-stf-v1",
            [0x44; 32],
            1_024,
            |inp: &StfInput| -> Result<(Vec<u8>, [u8; 32]), SovereignSubnetError> {
                let prev = u64::from_le_bytes(inp.prev_state[0..8].try_into().unwrap());
                let delta = u64::from_le_bytes(inp.payload[0..8].try_into().unwrap());
                let next = prev
                    .checked_add(delta)
                    .ok_or(SovereignSubnetError::ArithmeticOverflow("sum"))?;
                Ok((next.to_le_bytes().to_vec(), [0x12; 32]))
            },
        )
        .unwrap();

        let manifest = SubnetPreset::AiAgentSwarm
            .build_manifest("OptimisticSwarm", 4242, sequencer, 0)
            .with_consensus(ConsensusProfile::L2OptimisticRollup {
                challenge_window_secs: 600,
                sequencer,
            })
            .with_execution(ExecutionEngine::CustomStfAdapter {
                adapter_id: stf.adapter_id().to_owned(),
                max_step_ms: 500,
                max_payload_bytes: 1_024,
                deterministic_hash: stf.deterministic_hash(),
            })
            .with_exit_maturity_secs(600);

        let genesis_state = 1_000u64.to_le_bytes().to_vec();
        let mut rollup =
            OptimisticSubnetRollup::from_manifest(&manifest, &genesis_state, 50_000).unwrap();
        let subnet_id = rollup.subnet_id();

        let mut vault = SubnetTurnstileVault::new();
        vault.register_manifest(&manifest).unwrap();
        vault.deposit(subnet_id, AssetId::VRNM, 20_000).unwrap();

        // Block 1: HONEST anchor -> false fraud proof MUST be rejected!
        let payload1 = 250u64.to_le_bytes().to_vec();
        let out1 = stf
            .execute_step(&StfInput {
                subnet_id,
                block_height: 1,
                prev_state_root: rollup.latest_state_root(),
                prev_state: genesis_state.clone(),
                payload: payload1.clone(),
            })
            .unwrap();
        let anchor1 = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            0,
            4242,
            subnet_id,
            manifest.crypto_suite,
            1,
            rollup.latest_state_root(),
            out1.new_state_root,
            out1.receipts_root,
            compute_stf_payload_hash(subnet_id, &payload1),
            10_000,
            600,
        )
        .unwrap();
        rollup.submit_anchor(anchor1.clone(), 10_000).unwrap();

        let false_proof = OptimisticStfFraudProof {
            anchor: anchor1,
            prev_state: genesis_state,
            payload: payload1,
            challenger,
        };
        assert!(matches!(
            rollup.verify_and_slash_fraud_proof(&false_proof, &stf, 10_100, Some(&mut vault)),
            Err(SovereignSubnetError::FraudProofStateIsHonest)
        ));
        assert_eq!(rollup.sequencer_bond(), 50_000);

        // Block 2: MALICIOUS sequencer posts forged state root & tries to queue turnstile exit!
        let payload2 = 500u64.to_le_bytes().to_vec();
        let forged_root = [0xDE; 32];
        let anchor2 = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            1,
            4242,
            subnet_id,
            manifest.crypto_suite,
            2,
            rollup.latest_state_root(),
            forged_root,
            [0x12; 32],
            compute_stf_payload_hash(subnet_id, &payload2),
            10_200,
            600,
        )
        .unwrap();
        rollup.submit_anchor(anchor2.clone(), 10_200).unwrap();

        let exit_proof = SignedTurnstileExitProof::sign(
            &seq_tree,
            &seq_seed,
            2,
            4242,
            subnet_id,
            AssetId::VRNM,
            user,
            15_000,
            [0xEE; 32],
            forged_root,
        )
        .unwrap();
        let pending_exit = vault.request_exit(&exit_proof, 10_205).unwrap();

        // 1-of-N challenger submits OptimisticStfFraudProof within challenge window
        let fraud_proof = OptimisticStfFraudProof {
            anchor: anchor2,
            prev_state: out1.new_state.clone(),
            payload: payload2.clone(),
            challenger,
        };
        let slash = rollup
            .verify_and_slash_fraud_proof(&fraud_proof, &stf, 10_300, Some(&mut vault))
            .expect("fraud proof must slash cheating sequencer");

        assert_eq!(slash.block_height, 2);
        assert_eq!(slash.slashed_sequencer, sequencer);
        assert_eq!(slash.challenger, challenger);
        assert_eq!(slash.claimed_root, forged_root);
        assert_eq!(slash.total_slashed, 50_000);
        assert_eq!(slash.challenger_reward, 25_000);
        assert_eq!(slash.burned_bond, 25_000);
        assert_eq!(slash.frozen_exits, 1);
        assert_eq!(rollup.sequencer_bond(), 0);
        assert!(rollup.is_halted());
        assert_eq!(rollup.latest_height(), 1);
        assert_eq!(rollup.latest_state_root(), out1.new_state_root);

        // Pending exit from the fraudulent state is permanently FROZEN even after maturity!
        assert!(matches!(
            vault.claim_mature_exit(pending_exit.exit_id, 20_000),
            Err(SovereignSubnetError::ExitFrozenByFraud(_))
        ));
        // MED-04: Deposits into a frozen subnet are also blocked!
        assert!(matches!(
            vault.deposit(subnet_id, AssetId::VRNM, 100),
            Err(SovereignSubnetError::ExitFrozenByFraud(_))
        ));
        vault.verify_containment_invariant().unwrap();
    }

    #[cfg(not(feature = "mainnet"))]
    #[test]
    fn test_optimistic_fraud_proof_with_subprocess_adapter_and_expired_window_rejection() {
        let (seq_seed, seq_tree, sequencer) = make_keypair(33);
        let (_ch_seed, _ch_tree, challenger) = make_keypair(34);
        let (sh_digest, _) = compute_binary_sha3_256(Path::new("/bin/sh")).expect("hash /bin/sh");

        let script = r#"IFS= read -r line; printf '{"new_state_hex":"cafebabe","receipts_root":"2222222222222222222222222222222222222222222222222222222222222222"}\n'"#;
        let sub_stf = SubprocessStfAdapter::new(
            "sh-rollup-v1",
            "/bin/sh",
            vec!["-c".to_owned(), script.to_owned()],
            sh_digest,
            [0x55; 32],
            2_000,
            4_096,
            4_096,
        )
        .unwrap();

        let manifest = SubnetPreset::AiAgentSwarm
            .build_manifest("SubprocessRollup", 7777, sequencer, 2)
            .with_consensus(ConsensusProfile::L2OptimisticRollup {
                challenge_window_secs: 300,
                sequencer,
            })
            .with_execution(sub_stf.to_execution_engine())
            .with_exit_maturity_secs(300);

        let genesis = b"genesis-v1".to_vec();
        let mut rollup =
            OptimisticSubnetRollup::from_manifest(&manifest, &genesis, 10_000).unwrap();
        let subnet_id = rollup.subnet_id();
        let payload = b"batch-1".to_vec();

        // Malicious sequencer commits bogus root instead of `cafebabe`'s state root
        let bad_anchor = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            0,
            7777,
            subnet_id,
            manifest.crypto_suite,
            1,
            rollup.latest_state_root(),
            [0xFA; 32],
            [0x22; 32],
            compute_stf_payload_hash(subnet_id, &payload),
            1_000,
            300,
        )
        .unwrap();
        rollup.submit_anchor(bad_anchor.clone(), 1_000).unwrap();

        // 1. Expired challenge window (1_301 > 1_300) MUST be rejected
        let proof = OptimisticStfFraudProof {
            anchor: bad_anchor.clone(),
            prev_state: genesis.clone(),
            payload: payload.clone(),
            challenger,
        };
        assert!(matches!(
            rollup.verify_and_slash_fraud_proof(&proof, &sub_stf, 1_301, None),
            Err(SovereignSubnetError::ChallengeWindowExpired {
                now_secs: 1_301,
                deadline_secs: 1_300
            })
        ));

        // 2. Wrong pre-state preimage MUST be rejected
        let bad_pre = OptimisticStfFraudProof {
            prev_state: b"tampered".to_vec(),
            ..proof.clone()
        };
        assert!(matches!(
            rollup.verify_and_slash_fraud_proof(&bad_pre, &sub_stf, 1_100, None),
            Err(SovereignSubnetError::FraudProofPreimageMismatch(
                "prev_state_root"
            ))
        ));

        // 3. Valid 1-of-N fraud proof re-executes SubprocessStfAdapter and slashes sequencer!
        let slash = rollup
            .verify_and_slash_fraud_proof(&proof, &sub_stf, 1_100, None)
            .expect("subprocess fraud proof must slash");
        assert_eq!(
            slash.honest_root,
            compute_stf_state_root(subnet_id, 1, &[0xCA, 0xFE, 0xBA, 0xBE])
        );
        assert_eq!(slash.total_slashed, 10_000);
        assert_eq!(rollup.sequencer_bond(), 0);
    }

    #[test]
    fn test_multi_subnet_turnstile_isolation_and_manifest_bounds() {
        let (creator_seed, creator_tree, creator) = make_keypair(35);
        let (_s2, _t2, user) = make_keypair(36);

        // L2OptimisticRollup with exit_maturity_secs < challenge_window_secs MUST fail validation
        let bad_maturity = SubnetPreset::AiAgentSwarm
            .build_manifest("BadWindow", 101, creator, 0)
            .with_consensus(ConsensusProfile::L2OptimisticRollup {
                challenge_window_secs: 3_600,
                sequencer: creator,
            })
            .with_exit_maturity_secs(1_000);
        assert!(bad_maturity.validate().is_err());

        // Oversized binary/JSON manifests strictly rejected
        assert!(matches!(
            VernamSubnetManifest::from_canonical_bytes(&vec![0u8; MAX_SUBNET_MANIFEST_BYTES + 1]),
            Err(SovereignSubnetError::SizeLimitExceeded { .. })
        ));
        assert!(matches!(
            VernamSubnetManifest::from_json(&" ".repeat(MAX_SUBNET_JSON_BYTES + 1)),
            Err(SovereignSubnetError::SizeLimitExceeded { .. })
        ));

        // Two subnets sharing one L1 turnstile vault are 100% isolated per (SubnetId, AssetId)
        let m_a = SubnetPreset::MinimalCash.build_manifest("SubnetA", 201, creator, 1);
        let m_b = SubnetPreset::ComputeMarket.build_manifest("SubnetB", 202, creator, 2);
        let mut vault = SubnetTurnstileVault::new();
        let sid_a = vault.register_manifest(&m_a).unwrap();
        let sid_b = vault.register_manifest(&m_b).unwrap();
        assert_ne!(sid_a, sid_b);

        vault.deposit(sid_a, AssetId::VRNM, 50_000).unwrap();
        vault.deposit(sid_b, AssetId::VRNM, 100).unwrap();

        // Compromised SubnetB cannot touch SubnetA's 50_000 VRNM
        let bad_b = SignedTurnstileExitProof::sign(
            &creator_tree,
            &creator_seed,
            0,
            202,
            sid_b,
            AssetId::VRNM,
            user,
            101,
            [0x01; 32],
            [0x11; 32],
        )
        .unwrap();
        assert!(matches!(
            vault.request_exit(&bad_b, 500),
            Err(SovereignSubnetError::TurnstileOverWithdrawal {
                requested: 101,
                available: 100,
                ..
            })
        ));
        // SubnetA still has its full 50_000 intact
        let ok_a = SignedTurnstileExitProof::sign(
            &creator_tree,
            &creator_seed,
            1,
            201,
            sid_a,
            AssetId::VRNM,
            user,
            50_000,
            [0x01; 32],
            [0x22; 32],
        )
        .unwrap();
        let ex_a = vault
            .request_exit(&ok_a, 500)
            .expect("SubnetA can exit its own deposit with independent nullifier namespace");
        let rec_a = vault
            .claim_mature_exit(ex_a.exit_id, 500 + m_a.exit_maturity_secs)
            .unwrap();
        assert_eq!(rec_a.amount, 50_000);
        vault.verify_containment_invariant().unwrap();
    }

    #[test]
    fn test_crit10_crit11_high04_suffix_prune_no_zero_bond_time_and_receipts_binding() {
        let (seq_seed, seq_tree, sequencer) = make_keypair(40);
        let (_ch_seed, _ch_tree, challenger) = make_keypair(41);

        let stf = ClosureStfAdapter::new(
            "pinned-stf-v1",
            [0x71; 32],
            1_024,
            |inp: &StfInput| -> Result<(Vec<u8>, [u8; 32]), SovereignSubnetError> {
                let mut next = inp.prev_state.clone();
                next.extend_from_slice(&inp.payload);
                let mut h = Sha3_256::new();
                h.update(b"PINNED_REC");
                h.update(&next);
                Ok((next, h.finalize()))
            },
        )
        .unwrap();
        let wrong_stf = ClosureStfAdapter::new(
            "other-stf-v1",
            [0x72; 32],
            1_024,
            |_inp: &StfInput| Ok((vec![0xFF], [0xFF; 32])),
        )
        .unwrap();

        let manifest = SubnetPreset::AiAgentSwarm
            .build_manifest("HardenedRollup", 8888, sequencer, 1)
            .with_consensus(ConsensusProfile::L2OptimisticRollup {
                challenge_window_secs: 600,
                sequencer,
            })
            .with_execution(ExecutionEngine::CustomStfAdapter {
                adapter_id: stf.adapter_id().to_owned(),
                max_step_ms: 500,
                max_payload_bytes: 1_024,
                deterministic_hash: stf.deterministic_hash(),
            })
            .with_exit_maturity_secs(600);

        let genesis = b"g0".to_vec();
        let mut rollup =
            OptimisticSubnetRollup::from_manifest(&manifest, &genesis, 20_000).unwrap();
        let sid = rollup.subnet_id();

        // CRIT-11: Backdated submitted_at_secs=0 when L1 now_secs=10_000 MUST be rejected!
        let p1 = b"a".to_vec();
        let out1 = stf
            .execute_step(&StfInput {
                subnet_id: sid,
                block_height: 1,
                prev_state_root: rollup.latest_state_root(),
                prev_state: genesis.clone(),
                payload: p1.clone(),
            })
            .unwrap();
        let backdated_anchor = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            0,
            8888,
            sid,
            manifest.crypto_suite,
            1,
            rollup.latest_state_root(),
            out1.new_state_root,
            out1.receipts_root,
            compute_stf_payload_hash(sid, &p1),
            0, // attacker backdated timestamp!
            600,
        )
        .unwrap();
        assert!(matches!(
            rollup.submit_anchor(backdated_anchor, 10_000),
            Err(SovereignSubnetError::InvalidAnchor(_))
        ));

        // Submit fraudulent H=1 (honest state root, FORGED receipts_root -> HIGH-04!)
        // and child H=2 building on H=1 to verify suffix pruning (CRIT-10!).
        let forged_receipts = [0xEE; 32];
        let a1 = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            1,
            8888,
            sid,
            manifest.crypto_suite,
            1,
            rollup.latest_state_root(),
            out1.new_state_root,
            forged_receipts,
            compute_stf_payload_hash(sid, &p1),
            10_000,
            600,
        )
        .unwrap();
        rollup.submit_anchor(a1.clone(), 10_000).unwrap();

        let p2 = b"b".to_vec();
        let a2 = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            2,
            8888,
            sid,
            manifest.crypto_suite,
            2,
            rollup.latest_state_root(),
            [0xBB; 32],
            [0xCC; 32],
            compute_stf_payload_hash(sid, &p2),
            10_050,
            600,
        )
        .unwrap();
        rollup.submit_anchor(a2.clone(), 10_050).unwrap();

        let fp1 = OptimisticStfFraudProof {
            anchor: a1,
            prev_state: genesis.clone(),
            payload: p1.clone(),
            challenger,
        };
        // HIGH-04: Unpinned wrong_stf MUST be rejected!
        assert!(matches!(
            rollup.verify_and_slash_fraud_proof(&fp1, &wrong_stf, 10_100, None),
            Err(SovereignSubnetError::InvalidAnchor(_))
        ));

        // HIGH-04: Fraudulent receipts_root with honest state_root MUST slash!
        let slash = rollup
            .verify_and_slash_fraud_proof(&fp1, &stf, 10_100, None)
            .expect("forged receipts_root must slash");
        assert_eq!(slash.claimed_receipts_root, forged_receipts);
        assert_eq!(slash.honest_receipts_root, out1.receipts_root);
        assert_eq!(rollup.latest_height(), 0);
        assert!(rollup.is_halted());

        // CRIT-10: Stale child anchor H=2 was pruned and CANNOT be challenged to un-revert H=1!
        let fp2 = OptimisticStfFraudProof {
            anchor: a2,
            prev_state: out1.new_state.clone(),
            payload: p2,
            challenger,
        };
        assert!(matches!(
            rollup.verify_and_slash_fraud_proof(&fp2, &stf, 10_110, None),
            Err(SovereignSubnetError::InvalidAnchor(_))
        ));
        assert_eq!(rollup.latest_height(), 0);

        // CRIT-10: Zero-bond / post-slash re-anchoring at H=1 MUST be rejected!
        let second_a1 = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            3,
            8888,
            sid,
            manifest.crypto_suite,
            1,
            rollup.latest_state_root(),
            [0xDD; 32],
            [0xDD; 32],
            compute_stf_payload_hash(sid, &p1),
            10_120,
            600,
        )
        .unwrap();
        assert!(rollup.submit_anchor(second_a1, 10_120).is_err());
    }

    #[cfg(not(feature = "mainnet"))]
    #[test]
    fn test_crit12_subprocess_digest_check_large_stdin_and_grandchild_no_deadlock() {
        let (sh_digest, _) = compute_binary_sha3_256(Path::new("/bin/sh")).expect("hash /bin/sh");
        let subnet_id = SubnetId::from_bytes([0x9A; 32]);

        // 1. Wrong binary digest MUST fail immediately
        let mut wrong_digest = sh_digest;
        wrong_digest[0] ^= 0xFF;
        assert!(SubprocessStfAdapter::new(
            "bad-digest",
            "/bin/sh",
            vec!["-c".to_owned(), "exit 0".to_owned()],
            wrong_digest,
            [0x11; 32],
            200,
            1_024,
            1_024,
        )
        .is_err());

        // 2. Relative / traversal path MUST be rejected
        assert!(SubprocessStfAdapter::new(
            "rel-path",
            "../bin/sh",
            vec![],
            sh_digest,
            [0x11; 32],
            200,
            1_024,
            1_024,
        )
        .is_err());

        // 3. Stdin > 64 KiB pipe buffer with child ignoring stdin MUST timeout cleanly (ZERO deadlock!)
        let large_stdin_adapter = SubprocessStfAdapter::new(
            "large-stdin-hang",
            "/bin/sh",
            vec!["-c".to_owned(), "while :; do :; done".to_owned()],
            sh_digest,
            [0x22; 32],
            120,
            200_000,
            4_096,
        )
        .unwrap();
        let big_payload = vec![0x5A; 100_000]; // hex-encodes to > 200 KiB JSON (> 64 KiB pipe buffer!)
        let big_input = StfInput {
            subnet_id,
            block_height: 1,
            prev_state_root: compute_stf_state_root(subnet_id, 0, b"init"),
            prev_state: b"init".to_vec(),
            payload: big_payload,
        };
        let t0 = Instant::now();
        assert!(matches!(
            large_stdin_adapter.execute_step(&big_input),
            Err(SovereignSubnetError::StfTimeout { max_step_ms: 120 })
        ));
        assert!(t0.elapsed() < Duration::from_secs(2));

        // 4. Grandchild holding stdout open MUST NOT deadlock on timeout!
        let grandchild_adapter = SubprocessStfAdapter::new(
            "grandchild-fd-leak",
            "/bin/sh",
            vec![
                "-c".to_owned(),
                "(while :; do :; done) & while :; do :; done".to_owned(),
            ],
            sh_digest,
            [0x33; 32],
            120,
            1_024,
            1_024,
        )
        .unwrap();
        let small_input = StfInput {
            subnet_id,
            block_height: 1,
            prev_state_root: compute_stf_state_root(subnet_id, 0, b"init"),
            prev_state: b"init".to_vec(),
            payload: b"tx".to_vec(),
        };
        let t1 = Instant::now();
        assert!(matches!(
            grandchild_adapter.execute_step(&small_input),
            Err(SovereignSubnetError::StfTimeout { max_step_ms: 120 })
        ));
        assert!(t1.elapsed() < Duration::from_secs(2));
    }

    #[test]
    fn test_med04_unauthenticated_exit_and_clock_regression_rejected() {
        let (creator_seed, creator_tree, creator) = make_keypair(42);
        let (atk_seed, atk_tree, attacker) = make_keypair(43);

        let manifest = SubnetPreset::MinimalCash
            .build_manifest("AuthExit", 909, creator, 1)
            .with_exit_maturity_secs(300);
        let mut vault = SubnetTurnstileVault::new();
        let sid = vault.register_manifest(&manifest).unwrap();
        vault.deposit(sid, AssetId::VRNM, 5_000).unwrap();

        // Attacker-signed exit proof MUST be rejected
        let forged = SignedTurnstileExitProof::sign(
            &atk_tree,
            &atk_seed,
            0,
            909,
            sid,
            AssetId::VRNM,
            attacker,
            1_000,
            [0x77; 32],
            [0x11; 32],
        )
        .unwrap();
        assert!(matches!(
            vault.request_exit(&forged, 1_000),
            Err(SovereignSubnetError::InvalidSignature(_))
        ));

        // Valid exit advances vault monotonic clock to 1_000
        let ok = SignedTurnstileExitProof::sign(
            &creator_tree,
            &creator_seed,
            0,
            909,
            sid,
            AssetId::VRNM,
            creator,
            1_000,
            [0x78; 32],
            [0x11; 32],
        )
        .unwrap();
        vault.request_exit(&ok, 1_000).unwrap();

        // Backdated now_secs=500 (< 1_000) MUST be rejected
        let backdated = SignedTurnstileExitProof::sign(
            &creator_tree,
            &creator_seed,
            1,
            909,
            sid,
            AssetId::VRNM,
            creator,
            1_000,
            [0x79; 32],
            [0x11; 32],
        )
        .unwrap();
        assert!(matches!(
            vault.request_exit(&backdated, 500),
            Err(SovereignSubnetError::ContainmentViolation(_))
        ));
    }
}
