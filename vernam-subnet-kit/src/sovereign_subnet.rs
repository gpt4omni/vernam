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
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
use std::io::{Read, Write};
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
use std::path::{Path, PathBuf};
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
use std::process::{Command, Stdio};
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
use std::sync::mpsc;
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
use std::thread;
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
use std::time::{Duration, Instant};

use vernam_rs::address::VernamAddress;
use vernam_rs::ct_hardening::ct_eq_bytes;
use vernam_rs::keccak::{Sha3_256, ct_eq_32};
use vernam_rs::ots_sig::{
    OtsError, OtsMerkleTree, OtsPublicKey, OtsSecretSeed, OtsSignature, SpentLeafRegistry,
    TxDomain, verify_ots_signature,
};
use vernam_rs::uss_it::{UssMessageLimbs, UssSignature, UssVerifierShare};
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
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

/// Minimum commit-to-reveal delay for L-04 fraud proof anti-front-running (seconds, `MED-12`).
pub const MIN_FRAUD_COMMIT_DELAY_SECS: u64 = 5;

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

/// Domain tag for BFT quorum-signed L2 turnstile withdrawal proofs (`C-02`).
const TURNSTILE_BFT_EXIT_PROOF_DOMAIN_V1: &[u8] = b"VRNM-TURNSTILE-BFT-EXIT-V1";

/// Domain tag for L2 withdrawal Merkle leaf commitments (`C-02`, `L-05`).
const TURNSTILE_WITHDRAWAL_LEAF_DOMAIN_V1: &[u8] = b"VRNM-L2-WITHDRAWAL-LEAF-V1";

/// Domain tag for L2 withdrawal Merkle internal nodes (`C-02`, `L-05`).
const TURNSTILE_MERKLE_NODE_DOMAIN_V1: &[u8] = b"VRNM-L2-MERKLE-NODE-V1";

/// Maximum supported depth for an L2 withdrawal Merkle inclusion proof.
pub const MAX_EXIT_MERKLE_DEPTH: usize = 64;

/// Domain tag for STF state-root commitments.
const STF_STATE_ROOT_DOMAIN_V1: &[u8] = b"VRNM-STF-STATE-V1";

/// Domain tag for STF payload commitments.
const STF_PAYLOAD_HASH_DOMAIN_V1: &[u8] = b"VRNM-STF-PAYLOAD-V1";

/// Domain tag for L1 optimistic state-root anchor signing.
const STF_ANCHOR_SIGN_DOMAIN_V1: &[u8] = b"VRNM-STF-ANCHOR-V1";

/// Domain tag for binding SubprocessStfAdapter binary digest + canonical args (`H-03`).
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
const SUBPROC_STF_HASH_DOMAIN_V1: &[u8] = b"VRNM-SUBPROC-STF-V1";

/// Domain tag for fraud-proof challenger commit-reveal anti-front-running (`L-04`).
const FRAUD_PROOF_COMMIT_DOMAIN_V1: &[u8] = b"VRNM-FRAUD-COMMIT-V1";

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
    /// Non-deterministic local host I/O error (binary missing, OS spawn failure) that must NOT
    /// trigger false sequencer slashing (`C-01`).
    StfHostIoError(String),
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
            Self::StfHostIoError(msg) => write!(f, "STF local host I/O error: {msg}"),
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

/// Compute the canonical domain-separated SHA3-256 commitment root over a BFT validator
/// committee (`M-02`). Sorts member addresses canonically and rejects zero or duplicate entries.
pub fn compute_bft_committee_root(
    committee_members: &[VernamAddress],
) -> Result<[u8; 32], SovereignSubnetError> {
    if committee_members.is_empty() {
        return Err(SovereignSubnetError::InvalidManifest(
            "BFT committee cannot be empty".into(),
        ));
    }
    let mut sorted = BTreeSet::new();
    for &addr in committee_members {
        if addr == VernamAddress::ZERO {
            return Err(SovereignSubnetError::InvalidManifest(
                "BFT committee member cannot be zero address".into(),
            ));
        }
        if !sorted.insert(addr) {
            return Err(SovereignSubnetError::InvalidManifest(
                "duplicate validator address in BFT committee".into(),
            ));
        }
    }
    let mut h = Sha3_256::new();
    h.update(b"VRNM-BFT-COMMITTEE-ROOT-V1");
    h.update(&(sorted.len() as u32).to_le_bytes());
    for addr in &sorted {
        h.update(addr.as_bytes());
    }
    Ok(h.finalize())
}

/// Axis 1: Consensus & finality topology for a sovereign subnet.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConsensusProfile {
    SoloOperator,
    FederatedBft {
        committee_size: u16,
        quorum: u16,
        /// Canonical SHA3-256 commitment to the exact validator committee (`M-02`).
        committee_root: [u8; 32],
    },
    PermissionlessBft {
        min_bond_vern: u64,
        pop_required: bool,
        /// Canonical SHA3-256 commitment to the exact validator committee (`M-02`).
        committee_root: [u8; 32],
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
                ..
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
                committee_root,
            } => {
                out.push(2);
                out.extend_from_slice(&committee_size.to_le_bytes());
                out.extend_from_slice(&quorum.to_le_bytes());
                out.extend_from_slice(&committee_root);
            }
            Self::PermissionlessBft {
                min_bond_vern,
                pop_required,
                committee_root,
            } => {
                out.push(3);
                out.extend_from_slice(&min_bond_vern.to_le_bytes());
                out.push(u8::from(pop_required));
                out.extend_from_slice(&committee_root);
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
                committee_root: r.read_bytes32()?,
            }),
            3 => Ok(Self::PermissionlessBft {
                min_bond_vern: r.read_u64()?,
                pop_required: r.read_bool()?,
                committee_root: r.read_bytes32()?,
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
                committee_root,
            } => format!(
                "{{\"kind\":\"FederatedBft\",\"committee_size\":{committee_size},\"quorum\":{quorum},\"committee_root\":\"{}\"}}",
                encode_hex_32(&committee_root)
            ),
            Self::PermissionlessBft {
                min_bond_vern,
                pop_required,
                committee_root,
            } => format!(
                "{{\"kind\":\"PermissionlessBft\",\"min_bond_vern\":{min_bond_vern},\"pop_required\":{pop_required},\"committee_root\":\"{}\"}}",
                encode_hex_32(&committee_root)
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
                tiny_json::require_exact_keys(
                    obj,
                    &["kind", "committee_size", "quorum", "committee_root"],
                )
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
                let root_hex = obj["committee_root"]
                    .as_str()
                    .map_err(SovereignSubnetError::InvalidJson)?;
                let committee_root = decode_hex_32(root_hex)?;
                Ok(Self::FederatedBft {
                    committee_size,
                    quorum,
                    committee_root,
                })
            }
            "PermissionlessBft" => {
                tiny_json::require_exact_keys(
                    obj,
                    &["kind", "min_bond_vern", "pop_required", "committee_root"],
                )
                .map_err(SovereignSubnetError::InvalidJson)?;
                let root_hex = obj["committee_root"]
                    .as_str()
                    .map_err(SovereignSubnetError::InvalidJson)?;
                let committee_root = decode_hex_32(root_hex)?;
                Ok(Self::PermissionlessBft {
                    min_bond_vern: obj["min_bond_vern"]
                        .as_u64()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                    pop_required: obj["pop_required"]
                        .as_bool()
                        .map_err(SovereignSubnetError::InvalidJson)?,
                    committee_root,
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
        if let Self::ReservedFutureHash(id) = *self {
            return Err(SovereignSubnetError::InvalidManifest(format!(
                "ReservedFutureHash({id}) is not implemented; unimplemented crypto suites are rejected"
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
        if self.creator == VernamAddress::ZERO {
            return Err(SovereignSubnetError::InvalidManifest(
                "subnet creator cannot be zero address".into(),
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
            && self.exit_maturity_secs <= challenge_window_secs
        {
            return Err(SovereignSubnetError::InvalidManifest(
                "L2OptimisticRollup requires strict exit_maturity_secs > challenge_window_secs".into(),
            ));
        }
        Ok(())
    }

    /// Fluent customization helpers for overriding any axis on top of a preset.
    pub fn with_consensus(mut self, consensus: ConsensusProfile) -> Self {
        self.consensus = consensus;
        self
    }

    /// Pin a BFT validator committee's canonical `committee_root` into a `FederatedBft` or
    /// `PermissionlessBft` manifest (`M-02`).
    pub fn with_bft_committee(
        mut self,
        committee_members: &[VernamAddress],
    ) -> Result<Self, SovereignSubnetError> {
        let root = compute_bft_committee_root(committee_members)?;
        match &mut self.consensus {
            ConsensusProfile::FederatedBft { committee_root, .. }
            | ConsensusProfile::PermissionlessBft { committee_root, .. } => {
                *committee_root = root;
                Ok(self)
            }
            _ => Err(SovereignSubnetError::InvalidManifest(
                "with_bft_committee is only valid for BFT consensus profiles".into(),
            )),
        }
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
                exit_maturity_secs: 7_200,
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
                    committee_root: [0u8; 32],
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
                    committee_root: [0u8; 32],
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
                    committee_root: [0u8; 32],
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

/// Canonical L2 withdrawal Merkle leaf commitment (`C-02`, `L-05`).
pub fn compute_exit_withdrawal_leaf(
    subnet_id: SubnetId,
    asset_id: AssetId,
    recipient: VernamAddress,
    amount: u64,
    nullifier: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(TURNSTILE_WITHDRAWAL_LEAF_DOMAIN_V1);
    h.update(subnet_id.as_bytes());
    h.update(asset_id.as_bytes());
    h.update(recipient.as_bytes());
    h.update(&amount.to_le_bytes());
    h.update(nullifier);
    h.finalize()
}

/// Merkle inclusion proof authenticating an L2 withdrawal leaf against an anchored `l2_state_root`
/// (`C-02`, `L-05`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExitMerkleProof {
    pub leaf_index: u64,
    pub siblings: Vec<[u8; 32]>,
}

impl ExitMerkleProof {
    /// Single-leaf tree proof where `l2_state_root == leaf`.
    pub fn single_leaf() -> Self {
        Self {
            leaf_index: 0,
            siblings: Vec::new(),
        }
    }
}

/// Recompute the Merkle root from `leaf` and `proof` using domain-separated SHA3-256 nodes (`C-02`).
pub fn compute_exit_merkle_root(
    leaf: [u8; 32],
    proof: &ExitMerkleProof,
) -> Result<[u8; 32], SovereignSubnetError> {
    if proof.siblings.len() > MAX_EXIT_MERKLE_DEPTH {
        return Err(SovereignSubnetError::InvalidEncoding(format!(
            "exit Merkle proof depth {} exceeds max {MAX_EXIT_MERKLE_DEPTH}",
            proof.siblings.len()
        )));
    }
    if proof.siblings.is_empty() && proof.leaf_index != 0 {
        return Err(SovereignSubnetError::InvalidEncoding(
            "single-leaf Merkle proof must use leaf_index == 0".into(),
        ));
    }
    let mut cur = leaf;
    let mut idx = proof.leaf_index;
    for sib in &proof.siblings {
        let mut h = Sha3_256::new();
        h.update(TURNSTILE_MERKLE_NODE_DOMAIN_V1);
        if (idx & 1) == 0 {
            h.update(&cur);
            h.update(sib);
        } else {
            h.update(sib);
            h.update(&cur);
        }
        cur = h.finalize();
        idx >>= 1;
    }
    if idx != 0 {
        return Err(SovereignSubnetError::InvalidEncoding(
            "exit Merkle proof leaf_index exceeds tree width".into(),
        ));
    }
    Ok(cur)
}

/// Compute the canonical L2 withdrawals Merkle root (`VRNM-L2-WITHDRAWAL-LEAF-V1` /
/// `VRNM-L2-MERKLE-NODE-V1`) over `leaves` (`CRIT-4`).
///
/// Returns `[0u8; 32]` when `leaves` is empty, `leaves[0]` for a single leaf, and a
/// zero-padded power-of-two domain-separated Merkle tree for 2 or more leaves.
pub fn compute_withdrawals_merkle_root(
    leaves: &[[u8; 32]],
) -> Result<[u8; 32], SovereignSubnetError> {
    if leaves.is_empty() {
        return Ok([0u8; 32]);
    }
    if leaves.len() == 1 {
        return Ok(leaves[0]);
    }
    let width = leaves
        .len()
        .checked_next_power_of_two()
        .ok_or(SovereignSubnetError::ArithmeticOverflow(
            "withdrawals_tree_width",
        ))?;
    let depth = width.trailing_zeros() as usize;
    if depth > MAX_EXIT_MERKLE_DEPTH {
        return Err(SovereignSubnetError::InvalidEncoding(format!(
            "withdrawals Merkle tree depth {depth} exceeds max {MAX_EXIT_MERKLE_DEPTH}"
        )));
    }
    let mut level = Vec::with_capacity(width);
    level.extend_from_slice(leaves);
    level.resize(width, [0u8; 32]);
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len() / 2);
        for pair in level.chunks_exact(2) {
            let mut h = Sha3_256::new();
            h.update(TURNSTILE_MERKLE_NODE_DOMAIN_V1);
            h.update(&pair[0]);
            h.update(&pair[1]);
            next.push(h.finalize());
        }
        level = next;
    }
    Ok(level[0])
}

/// Build the canonical L2 withdrawals Merkle root and inclusion proof for `leaves[leaf_index]`
/// (`CRIT-4`).
pub fn build_exit_merkle_proof(
    leaves: &[[u8; 32]],
    leaf_index: usize,
) -> Result<([u8; 32], ExitMerkleProof), SovereignSubnetError> {
    if leaf_index >= leaves.len() {
        return Err(SovereignSubnetError::InvalidEncoding(format!(
            "withdrawal leaf_index {leaf_index} out of bounds for {} leaves",
            leaves.len()
        )));
    }
    if leaves.len() == 1 {
        return Ok((leaves[0], ExitMerkleProof::single_leaf()));
    }
    let width = leaves
        .len()
        .checked_next_power_of_two()
        .ok_or(SovereignSubnetError::ArithmeticOverflow(
            "withdrawals_tree_width",
        ))?;
    let depth = width.trailing_zeros() as usize;
    if depth > MAX_EXIT_MERKLE_DEPTH {
        return Err(SovereignSubnetError::InvalidEncoding(format!(
            "withdrawals Merkle tree depth {depth} exceeds max {MAX_EXIT_MERKLE_DEPTH}"
        )));
    }
    let mut level = Vec::with_capacity(width);
    level.extend_from_slice(leaves);
    level.resize(width, [0u8; 32]);
    let mut siblings = Vec::with_capacity(depth);
    let mut idx = leaf_index;
    while level.len() > 1 {
        let sib_idx = idx ^ 1;
        siblings.push(level[sib_idx]);
        let mut next = Vec::with_capacity(level.len() / 2);
        for pair in level.chunks_exact(2) {
            let mut h = Sha3_256::new();
            h.update(TURNSTILE_MERKLE_NODE_DOMAIN_V1);
            h.update(&pair[0]);
            h.update(&pair[1]);
            next.push(h.finalize());
        }
        level = next;
        idx >>= 1;
    }
    Ok((
        level[0],
        ExitMerkleProof {
            leaf_index: leaf_index as u64,
            siblings,
        },
    ))
}

/// Individual BFT validator WOTS+ (and optional IT-USS) attestation over an L2 exit (`C-02`, `M-04`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BftExitAttestation {
    pub validator_pubkey: OtsPublicKey,
    pub validator_sig: OtsSignature,
    pub uss_signature: Option<UssSignature>,
}

/// Authenticated L2 withdrawal proof required to queue a turnstile exit (`C-02`, `M-04`, `MED-04`).
///
/// - For `L2OptimisticRollup`: verified against an anchored, unslashed `l2_state_root` +
///   `merkle_proof` + sequencer WOTS+ signature (and IT-USS when `HybridWotsUss`).
/// - For `FederatedBft` / `PermissionlessBft`: verified against `merkle_proof` + a genuine
///   `quorum`-of-`committee_size` BFT certificate in `bft_quorum_attestations` (never single-key).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedTurnstileExitProof {
    pub chain_id: u64,
    pub subnet_id: SubnetId,
    pub crypto_suite: CryptoSuiteId,
    pub asset_id: AssetId,
    pub recipient: VernamAddress,
    pub amount: u64,
    pub nullifier: [u8; 32],
    pub l2_state_root: [u8; 32],
    pub merkle_proof: ExitMerkleProof,
    pub authorizer_pubkey: OtsPublicKey,
    pub authorizer_sig: OtsSignature,
    pub uss_signature: Option<UssSignature>,
    pub bft_quorum_attestations: Vec<BftExitAttestation>,
}

impl SignedTurnstileExitProof {
    /// Canonical domain-separated SHA3-256 signing digest binding `crypto_suite` and all
    /// withdrawal proof fields for optimistic rollup sequencer authorization (`M-04`).
    #[allow(clippy::too_many_arguments)]
    pub fn canonical_digest(
        chain_id: u64,
        subnet_id: SubnetId,
        crypto_suite: CryptoSuiteId,
        asset_id: AssetId,
        recipient: VernamAddress,
        amount: u64,
        nullifier: &[u8; 32],
        l2_state_root: &[u8; 32],
        authorizer_pubkey: &OtsPublicKey,
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(TURNSTILE_EXIT_PROOF_DOMAIN_V1);
        h.update(&crypto_suite.domain_separator());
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

    /// Canonical domain-separated SHA3-256 digest co-signed by `>= quorum` distinct BFT
    /// committee validators for `FederatedBft` / `PermissionlessBft` exits (`C-02`, `M-04`).
    #[allow(clippy::too_many_arguments)]
    pub fn canonical_bft_digest(
        chain_id: u64,
        subnet_id: SubnetId,
        crypto_suite: CryptoSuiteId,
        asset_id: AssetId,
        recipient: VernamAddress,
        amount: u64,
        nullifier: &[u8; 32],
        l2_state_root: &[u8; 32],
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(TURNSTILE_BFT_EXIT_PROOF_DOMAIN_V1);
        h.update(&crypto_suite.domain_separator());
        h.update(&chain_id.to_le_bytes());
        h.update(subnet_id.as_bytes());
        h.update(asset_id.as_bytes());
        h.update(recipient.as_bytes());
        h.update(&amount.to_le_bytes());
        h.update(nullifier);
        h.update(l2_state_root);
        h.finalize()
    }

    /// Attach a single-use IT-USS signature required when `crypto_suite == CryptoSuiteId::HybridWotsUss`.
    pub fn with_uss_signature(mut self, uss_sig: UssSignature) -> Self {
        self.uss_signature = Some(uss_sig);
        self
    }

    /// Production constructor consuming a durably WAL-burned [`vernam_rs::vernam_persist::OneTimeOtsLeaf`].
    #[allow(clippy::too_many_arguments)]
    pub fn sign_with_verified_leaf(
        authorizer_tree: &OtsMerkleTree,
        authorizer_seed: &OtsSecretSeed,
        leaf: vernam_rs::vernam_persist::OneTimeOtsLeaf,
        chain_id: u64,
        subnet_id: SubnetId,
        crypto_suite: CryptoSuiteId,
        asset_id: AssetId,
        recipient: VernamAddress,
        amount: u64,
        nullifier: [u8; 32],
        l2_state_root: [u8; 32],
        merkle_proof: ExitMerkleProof,
    ) -> Result<Self, SovereignSubnetError> {
        crypto_suite.validate()?;
        let authorizer_pubkey = authorizer_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            subnet_id,
            crypto_suite,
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
            crypto_suite,
            asset_id,
            recipient,
            amount,
            nullifier,
            l2_state_root,
            merkle_proof,
            authorizer_pubkey,
            authorizer_sig,
            uss_signature: None,
            bft_quorum_attestations: Vec::new(),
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
        crypto_suite: CryptoSuiteId,
        asset_id: AssetId,
        recipient: VernamAddress,
        amount: u64,
        nullifier: [u8; 32],
        l2_state_root: [u8; 32],
        merkle_proof: ExitMerkleProof,
    ) -> Result<Self, SovereignSubnetError> {
        crypto_suite.validate()?;
        let authorizer_pubkey = authorizer_tree.public_key();
        let digest = Self::canonical_digest(
            chain_id,
            subnet_id,
            crypto_suite,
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
            crypto_suite,
            asset_id,
            recipient,
            amount,
            nullifier,
            l2_state_root,
            merkle_proof,
            authorizer_pubkey,
            authorizer_sig,
            uss_signature: None,
            bft_quorum_attestations: Vec::new(),
        })
    }

    /// Build a BFT quorum-certified exit proof from pre-signed validator attestations (`C-02`).
    #[allow(clippy::too_many_arguments)]
    pub fn from_bft_attestations(
        chain_id: u64,
        subnet_id: SubnetId,
        crypto_suite: CryptoSuiteId,
        asset_id: AssetId,
        recipient: VernamAddress,
        amount: u64,
        nullifier: [u8; 32],
        l2_state_root: [u8; 32],
        merkle_proof: ExitMerkleProof,
        bft_quorum_attestations: Vec<BftExitAttestation>,
    ) -> Result<Self, SovereignSubnetError> {
        crypto_suite.validate()?;
        let first = bft_quorum_attestations.first().ok_or_else(|| {
            SovereignSubnetError::InvalidSignature(
                "BFT exit proof requires at least one validator attestation".into(),
            )
        })?;
        Ok(Self {
            chain_id,
            subnet_id,
            crypto_suite,
            asset_id,
            recipient,
            amount,
            nullifier,
            l2_state_root,
            merkle_proof,
            authorizer_pubkey: first.validator_pubkey,
            authorizer_sig: first.validator_sig.clone(),
            uss_signature: first.uss_signature.clone(),
            bft_quorum_attestations,
        })
    }

    /// Test/bench-sim helper signing a BFT quorum exit proof across multiple committee validators (`C-02`).
    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[allow(clippy::too_many_arguments)]
    pub fn sign_bft_quorum(
        signers: &[(&OtsMerkleTree, &OtsSecretSeed, u32, Option<UssSignature>)],
        chain_id: u64,
        subnet_id: SubnetId,
        crypto_suite: CryptoSuiteId,
        asset_id: AssetId,
        recipient: VernamAddress,
        amount: u64,
        nullifier: [u8; 32],
        l2_state_root: [u8; 32],
        merkle_proof: ExitMerkleProof,
    ) -> Result<Self, SovereignSubnetError> {
        crypto_suite.validate()?;
        let digest = Self::canonical_bft_digest(
            chain_id,
            subnet_id,
            crypto_suite,
            asset_id,
            recipient,
            amount,
            &nullifier,
            &l2_state_root,
        );
        let mut attestations = Vec::with_capacity(signers.len());
        for (tree, seed, leaf_idx, uss_sig) in signers {
            let validator_sig = tree.sign_leaf_raw(
                seed,
                *leaf_idx,
                TxDomain::ValidatorConsensus,
                chain_id,
                &digest,
            )?;
            attestations.push(BftExitAttestation {
                validator_pubkey: tree.public_key(),
                validator_sig,
                uss_signature: uss_sig.clone(),
            });
        }
        Self::from_bft_attestations(
            chain_id,
            subnet_id,
            crypto_suite,
            asset_id,
            recipient,
            amount,
            nullifier,
            l2_state_root,
            merkle_proof,
            attestations,
        )
    }

    /// Verify L2 withdrawal Merkle leaf inclusion against `self.l2_state_root` (`C-02`, `CRIT-4`).
    pub fn verify_merkle_inclusion(&self) -> Result<(), SovereignSubnetError> {
        if ct_eq_32(&self.l2_state_root, &[0u8; 32]) {
            return Err(SovereignSubnetError::InvalidSignature(
                "exit proof withdrawals root cannot be zero".into(),
            ));
        }
        let leaf = compute_exit_withdrawal_leaf(
            self.subnet_id,
            self.asset_id,
            self.recipient,
            self.amount,
            &self.nullifier,
        );
        let computed_root = compute_exit_merkle_root(leaf, &self.merkle_proof)?;
        if !ct_eq_32(&computed_root, &self.l2_state_root) {
            return Err(SovereignSubnetError::InvalidSignature(
                "exit proof withdrawal leaf does not match l2_state_root Merkle commitment".into(),
            ));
        }
        Ok(())
    }

    /// Verify chain_id, crypto_suite, Merkle inclusion, authorized sequencer address, and WOTS+
    /// signature, returning the signing digest.
    pub fn verify(
        &self,
        expected_chain_id: u64,
        expected_crypto_suite: CryptoSuiteId,
        expected_authorizer: VernamAddress,
    ) -> Result<[u8; 32], SovereignSubnetError> {
        expected_crypto_suite.validate()?;
        if self.crypto_suite != expected_crypto_suite {
            return Err(SovereignSubnetError::InvalidSignature(
                "exit proof crypto_suite does not match subnet manifest".into(),
            ));
        }
        if self.chain_id != expected_chain_id {
            return Err(SovereignSubnetError::InvalidSignature(format!(
                "exit proof chain_id mismatch: expected {expected_chain_id}, got {}",
                self.chain_id
            )));
        }
        self.verify_merkle_inclusion()?;
        let signer_addr = self.authorizer_pubkey.address();
        if !ct_eq_32(signer_addr.as_bytes(), expected_authorizer.as_bytes()) {
            return Err(SovereignSubnetError::InvalidSignature(
                "exit proof signer does not match registered subnet exit authorizer".into(),
            ));
        }
        let digest = Self::canonical_digest(
            self.chain_id,
            self.subnet_id,
            self.crypto_suite,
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

/// Consensus-specific exit authorization mode pinned inside [`SubnetTurnstileVault`] (`C-02`).
#[derive(Debug, Clone, PartialEq, Eq)]
enum SubnetExitAuthMode {
    SoloOperator {
        operator: VernamAddress,
    },
    OptimisticRollup {
        sequencer: VernamAddress,
        challenge_window_secs: u64,
    },
    BftQuorum {
        committee: BTreeSet<VernamAddress>,
        quorum: u16,
    },
}

/// Recorded unslashed L1 rollup anchor metadata used to authenticate optimistic exits (`C-02`, `H-02`, `CRIT-4`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct AnchoredRootRecord {
    block_height: u64,
    state_root: [u8; 32],
    challenge_deadline_secs: u64,
}

/// Registered per-subnet configuration pinned inside [`SubnetTurnstileVault`].
#[derive(Debug, Clone, PartialEq, Eq)]
struct SubnetTurnstileConfig {
    chain_id: u64,
    crypto_suite: CryptoSuiteId,
    auth_mode: SubnetExitAuthMode,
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
    uss_verifier_shares: BTreeMap<(VernamAddress, u64), UssVerifierShare>,
    burned_uss_slots: BTreeSet<(VernamAddress, u64)>,
    anchored_roots: BTreeMap<SubnetId, BTreeMap<[u8; 32], AnchoredRootRecord>>,
    last_recorded_anchor: BTreeMap<SubnetId, (u64, [u8; 32])>,
    /// Per-subnet monotonic anchor submission timestamp (`M-03`), decoupled from global L1 clock.
    last_anchor_submitted_at: BTreeMap<SubnetId, u64>,
    emergency_escape_roots: BTreeMap<SubnetId, [u8; 32]>,
    frozen_subnets: BTreeSet<SubnetId>,
    last_l1_time_secs: u64,
}

impl SubnetTurnstileVault {
    pub fn new() -> Self {
        Self::default()
    }

    /// Register a single-use IT-USS verifier share for `signer` (required when a subnet uses
    /// `CryptoSuiteId::HybridWotsUss`, `M-04`, `LOW-7`).
    ///
    /// Rejects `share.slot_id != slot_id` and refuses overwriting any existing or already-burned slot.
    pub fn register_uss_verifier_share(
        &mut self,
        signer: VernamAddress,
        slot_id: u64,
        share: UssVerifierShare,
    ) -> Result<(), SovereignSubnetError> {
        if share.slot_id != slot_id {
            return Err(SovereignSubnetError::InvalidSignature(format!(
                "USS verifier share slot_id {} does not match requested slot_id {slot_id}",
                share.slot_id
            )));
        }
        let key = (signer, slot_id);
        if self.burned_uss_slots.contains(&key) || self.uss_verifier_shares.contains_key(&key) {
            return Err(SovereignSubnetError::ReplayDetected(format!(
                "USS slot {slot_id} already registered or burned for signer"
            )));
        }
        self.uss_verifier_shares.insert(key, share);
        Ok(())
    }

    /// Verify (without mutating yet) an optional `UssSignature` when `suite == HybridWotsUss`.
    fn check_hybrid_uss(
        &self,
        suite: CryptoSuiteId,
        signer: VernamAddress,
        digest: &[u8; 32],
        uss_sig: Option<&UssSignature>,
    ) -> Result<Option<u64>, SovereignSubnetError> {
        suite.validate()?;
        if suite != CryptoSuiteId::HybridWotsUss {
            return Ok(None);
        }
        let sig = uss_sig.ok_or_else(|| {
            SovereignSubnetError::InvalidSignature(
                "HybridWotsUss subnet requires a valid single-use UssSignature".into(),
            )
        })?;
        let key = (signer, sig.slot_id);
        if self.burned_uss_slots.contains(&key) {
            return Err(SovereignSubnetError::ReplayDetected(format!(
                "USS slot {} already burned for signer",
                sig.slot_id
            )));
        }
        let share = self.uss_verifier_shares.get(&key).ok_or_else(|| {
            SovereignSubnetError::InvalidSignature(format!(
                "no registered UssVerifierShare for slot {}",
                sig.slot_id
            ))
        })?;
        let msg_limbs = UssMessageLimbs::pack_bytes_injective(digest).map_err(|e| {
            SovereignSubnetError::InvalidSignature(format!("USS message pack failed: {e}"))
        })?;
        share.verify(&msg_limbs, sig).map_err(|e| {
            SovereignSubnetError::InvalidSignature(format!("USS verification failed: {e}"))
        })?;
        Ok(Some(sig.slot_id))
    }

    /// Register an optimistic rollup subnet directly from its validated [`VernamSubnetManifest`].
    ///
    /// For `FederatedBft` and `PermissionlessBft` manifests, callers MUST use
    /// [`Self::register_bft_manifest`] with the explicit validator committee so BFT quorum
    /// authorization can never collapse to a single key (`C-02`).
    pub fn register_manifest(
        &mut self,
        manifest: &VernamSubnetManifest,
    ) -> Result<SubnetId, SovereignSubnetError> {
        manifest.validate()?;
        let id = manifest.derive_subnet_id()?;
        if self.subnet_configs.contains_key(&id) {
            return Err(SovereignSubnetError::SubnetAlreadyRegistered(id));
        }
        let auth_mode = match manifest.consensus {
            ConsensusProfile::SoloOperator => SubnetExitAuthMode::SoloOperator {
                operator: manifest.creator,
            },
            ConsensusProfile::L2OptimisticRollup {
                sequencer,
                challenge_window_secs,
            } => SubnetExitAuthMode::OptimisticRollup {
                sequencer,
                challenge_window_secs,
            },
            ConsensusProfile::FederatedBft { .. } | ConsensusProfile::PermissionlessBft { .. } => {
                return Err(SovereignSubnetError::InvalidManifest(
                    "BFT subnets cannot collapse exit authorization to manifest.creator; call register_bft_manifest with the validator committee".into(),
                ));
            }
        };
        self.subnet_configs.insert(
            id,
            SubnetTurnstileConfig {
                chain_id: manifest.chain_id,
                crypto_suite: manifest.crypto_suite,
                auth_mode,
                maturity_secs: manifest.exit_maturity_secs,
            },
        );
        Ok(id)
    }

    /// Register a `FederatedBft` or `PermissionlessBft` subnet with its explicit multi-validator
    /// committee (`C-02`, `M-02`).
    ///
    /// Verifies that `manifest.consensus` pins a non-zero `committee_root` matching the exact
    /// canonical hash of `committee_members` so front-runners can NEVER substitute a rogue committee.
    pub fn register_bft_manifest(
        &mut self,
        manifest: &VernamSubnetManifest,
        committee_members: Vec<VernamAddress>,
    ) -> Result<SubnetId, SovereignSubnetError> {
        manifest.validate()?;
        let id = manifest.derive_subnet_id()?;
        if self.subnet_configs.contains_key(&id) {
            return Err(SovereignSubnetError::SubnetAlreadyRegistered(id));
        }
        let computed_committee_root = compute_bft_committee_root(&committee_members)?;
        let committee: BTreeSet<VernamAddress> = committee_members.into_iter().collect();
        let (quorum, expected_committee_root) = match manifest.consensus {
            ConsensusProfile::FederatedBft {
                committee_size,
                quorum,
                committee_root,
            } => {
                if committee.len() != usize::from(committee_size) {
                    return Err(SovereignSubnetError::InvalidManifest(format!(
                        "FederatedBft committee len {} != manifest committee_size {committee_size}",
                        committee.len()
                    )));
                }
                (quorum, committee_root)
            }
            ConsensusProfile::PermissionlessBft { committee_root, .. } => {
                if committee.len() < 4 || committee.len() > usize::from(u16::MAX) {
                    return Err(SovereignSubnetError::InvalidManifest(
                        "PermissionlessBft committee must have at least 4 distinct validators"
                            .into(),
                    ));
                }
                let n = committee.len() as u64;
                (((2 * n) / 3 + 1) as u16, committee_root)
            }
            ConsensusProfile::SoloOperator | ConsensusProfile::L2OptimisticRollup { .. } => {
                return Err(SovereignSubnetError::InvalidManifest(
                    "non-BFT manifests must be registered via register_manifest".into(),
                ));
            }
        };
        if ct_eq_32(&expected_committee_root, &[0u8; 32]) {
            return Err(SovereignSubnetError::InvalidManifest(
                "BFT manifest must pin a non-zero committee_root committing to the validator committee".into(),
            ));
        }
        if !ct_eq_32(&expected_committee_root, &computed_committee_root) {
            return Err(SovereignSubnetError::InvalidManifest(
                "BFT committee_members do not match manifest pinned committee_root".into(),
            ));
        }
        self.subnet_configs.insert(
            id,
            SubnetTurnstileConfig {
                chain_id: manifest.chain_id,
                crypto_suite: manifest.crypto_suite,
                auth_mode: SubnetExitAuthMode::BftQuorum { committee, quorum },
                maturity_secs: manifest.exit_maturity_secs,
            },
        );
        Ok(id)
    }

    /// Record an authenticated L1 [`SubnetStateAnchor`] strictly bound to a live, unhalted
    /// [`OptimisticSubnetRollup`] so optimistic exits can prove inclusion against an actually
    /// committed, unslashed L2 withdrawals root (`C-02`, `CRIT-3`, `CRIT-4`).
    ///
    /// Enforces:
    /// 1. Live rollup membership: `anchor` MUST match the exact unslashed anchor stored in `rollup`
    ///    at `anchor.block_height`, and `rollup` MUST match the vault's registered sequencer,
    ///    chain_id, crypto_suite, and challenge_window_secs with non-zero bond.
    /// 2. Strictly monotonic L1 time (`now_secs >= last_l1_time_secs`,
    ///    `anchor.submitted_at_secs >= last_l1_time_secs`, `anchor.submitted_at_secs <= now_secs`).
    /// 3. Strictly sequential `block_height` and `prev_state_root` chaining (never overwrites
    ///    existing roots or accepts offline/off-rollup anchors).
    /// 4. WOTS+ one-time leaf burn and IT-USS slot burn (with verifier share eviction).
    pub fn record_rollup_anchor(
        &mut self,
        rollup: &OptimisticSubnetRollup,
        anchor: &SubnetStateAnchor,
        now_secs: u64,
    ) -> Result<(), SovereignSubnetError> {
        let cfg = self
            .subnet_configs
            .get(&anchor.subnet_id)
            .ok_or(SovereignSubnetError::SubnetNotRegistered(anchor.subnet_id))?
            .clone();
        if self.frozen_subnets.contains(&anchor.subnet_id)
            || rollup.is_halted()
            || rollup.sequencer_bond() == 0
        {
            return Err(SovereignSubnetError::ExitFrozenByFraud([0u8; 32]));
        }
        if !rollup.subnet_id().ct_eq(&anchor.subnet_id) {
            return Err(SovereignSubnetError::InvalidAnchor(
                "rollup subnet_id does not match anchor subnet_id".into(),
            ));
        }
        let (expected_sequencer, expected_window) = match cfg.auth_mode {
            SubnetExitAuthMode::OptimisticRollup {
                sequencer,
                challenge_window_secs,
            } => (sequencer, challenge_window_secs),
            SubnetExitAuthMode::SoloOperator { .. } | SubnetExitAuthMode::BftQuorum { .. } => {
                return Err(SovereignSubnetError::InvalidAnchor(
                    "record_rollup_anchor is only valid for L2OptimisticRollup subnets".into(),
                ));
            }
        };
        if rollup.chain_id != cfg.chain_id
            || rollup.crypto_suite != cfg.crypto_suite
            || !ct_eq_32(rollup.sequencer.as_bytes(), expected_sequencer.as_bytes())
            || rollup.challenge_window_secs != expected_window
        {
            return Err(SovereignSubnetError::InvalidAnchor(
                "rollup configuration does not match vault-registered subnet manifest".into(),
            ));
        }
        if now_secs < self.last_l1_time_secs {
            return Err(SovereignSubnetError::ContainmentViolation(format!(
                "L1 clock regression: now_secs {now_secs} < last_l1_time_secs {}",
                self.last_l1_time_secs
            )));
        }
        // M-03: Enforce anchor submission timestamp monotonicity PER SUBNET so exits or anchors
        // on unrelated subnets advancing global `last_l1_time_secs` can NEVER brick sequential
        // anchor recording for this subnet.
        let prev_subnet_anchor_t = self
            .last_anchor_submitted_at
            .get(&anchor.subnet_id)
            .copied()
            .unwrap_or(0);
        if anchor.submitted_at_secs < prev_subnet_anchor_t || anchor.submitted_at_secs > now_secs {
            return Err(SovereignSubnetError::InvalidAnchor(format!(
                "backdated or future anchor submitted_at_secs {} outside [prev_subnet_anchor_t={prev_subnet_anchor_t}, now={now_secs}]",
                anchor.submitted_at_secs
            )));
        }
        if anchor.crypto_suite != cfg.crypto_suite {
            return Err(SovereignSubnetError::InvalidAnchor(
                "anchor crypto_suite mismatch".into(),
            ));
        }
        let signer_addr = anchor.sequencer_pubkey.address();
        if !ct_eq_32(signer_addr.as_bytes(), expected_sequencer.as_bytes()) {
            return Err(SovereignSubnetError::InvalidAnchor(
                "anchor signer does not match registered sequencer".into(),
            ));
        }
        let expected_deadline = anchor
            .submitted_at_secs
            .checked_add(expected_window)
            .ok_or(SovereignSubnetError::ArithmeticOverflow("anchor_deadline"))?;
        if anchor.challenge_deadline_secs != expected_deadline {
            return Err(SovereignSubnetError::InvalidAnchor(
                "anchor challenge_deadline_secs mismatch".into(),
            ));
        }
        if rollup.slashed_heights.contains(&anchor.block_height) {
            return Err(SovereignSubnetError::AlreadySlashed(anchor.block_height));
        }
        let recorded = rollup.anchors.get(&anchor.block_height).ok_or_else(|| {
            SovereignSubnetError::InvalidAnchor(format!(
                "off-rollup anchor at height {} is not committed in live OptimisticSubnetRollup",
                anchor.block_height
            ))
        })?;
        if recorded != anchor {
            return Err(SovereignSubnetError::InvalidAnchor(
                "anchor does not match live OptimisticSubnetRollup anchor at this height".into(),
            ));
        }
        if let Some(&(prev_h, prev_root)) = self.last_recorded_anchor.get(&anchor.subnet_id) {
            let expected_next_h = prev_h
                .checked_add(1)
                .ok_or(SovereignSubnetError::ArithmeticOverflow("anchor_height"))?;
            if anchor.block_height != expected_next_h {
                return Err(SovereignSubnetError::InvalidAnchor(format!(
                    "non-sequential anchor height {}: expected {expected_next_h}",
                    anchor.block_height
                )));
            }
            if !ct_eq_32(&anchor.prev_state_root, &prev_root) {
                return Err(SovereignSubnetError::InvalidAnchor(
                    "anchor prev_state_root does not chain to last vault-recorded state root"
                        .into(),
                ));
            }
        } else if anchor.block_height != 1 {
            return Err(SovereignSubnetError::InvalidAnchor(format!(
                "first recorded rollup anchor must be height 1, got {}",
                anchor.block_height
            )));
        }

        let digest = anchor.verify_signature(cfg.chain_id)?;
        if rollup.slashed_anchors.contains(&digest) {
            return Err(SovereignSubnetError::AlreadySlashed(anchor.block_height));
        }
        self.spent_leaves
            .check_unspent(signer_addr, anchor.sequencer_sig.leaf_index, digest)
            .map_err(|e| SovereignSubnetError::ReplayDetected(e.to_string()))?;
        let uss_slot = self.check_hybrid_uss(
            cfg.crypto_suite,
            signer_addr,
            &digest,
            anchor.uss_signature.as_ref(),
        )?;

        self.spent_leaves
            .mark_spent(signer_addr, anchor.sequencer_sig.leaf_index, digest)
            .map_err(|e| SovereignSubnetError::ReplayDetected(e.to_string()))?;
        if let Some(slot_id) = uss_slot {
            self.burned_uss_slots.insert((signer_addr, slot_id));
            self.uss_verifier_shares.remove(&(signer_addr, slot_id));
        }
        self.last_l1_time_secs = now_secs;
        self.last_anchor_submitted_at
            .insert(anchor.subnet_id, anchor.submitted_at_secs);
        self.last_recorded_anchor.insert(
            anchor.subnet_id,
            (anchor.block_height, anchor.claimed_new_state_root),
        );
        if !ct_eq_32(&anchor.claimed_withdrawals_root, &[0u8; 32]) {
            let roots = self.anchored_roots.entry(anchor.subnet_id).or_default();
            if roots.contains_key(&anchor.claimed_withdrawals_root) {
                // Never overwrite an already-recorded withdrawals root with a different deadline.
                return Ok(());
            }
            roots.insert(
                anchor.claimed_withdrawals_root,
                AnchoredRootRecord {
                    block_height: anchor.block_height,
                    state_root: anchor.claimed_new_state_root,
                    challenge_deadline_secs: anchor.challenge_deadline_secs,
                },
            );
        }
        Ok(())
    }

    /// Synchronize all currently unslashed anchored withdrawal roots from a verified, unhalted
    /// [`OptimisticSubnetRollup`] into this turnstile vault (`C-02`, `CRIT-3`, `CRIT-4`).
    pub fn sync_rollup_anchors(
        &mut self,
        rollup: &OptimisticSubnetRollup,
    ) -> Result<(), SovereignSubnetError> {
        let subnet_id = rollup.subnet_id();
        let cfg = self
            .subnet_configs
            .get(&subnet_id)
            .ok_or(SovereignSubnetError::SubnetNotRegistered(subnet_id))?;
        let (expected_sequencer, expected_window) = match cfg.auth_mode {
            SubnetExitAuthMode::OptimisticRollup {
                sequencer,
                challenge_window_secs,
            } => (sequencer, challenge_window_secs),
            SubnetExitAuthMode::SoloOperator { .. } | SubnetExitAuthMode::BftQuorum { .. } => {
                return Err(SovereignSubnetError::InvalidAnchor(
                    "sync_rollup_anchors is only valid for L2OptimisticRollup subnets".into(),
                ));
            }
        };
        if rollup.chain_id != cfg.chain_id
            || rollup.crypto_suite != cfg.crypto_suite
            || !ct_eq_32(rollup.sequencer.as_bytes(), expected_sequencer.as_bytes())
            || rollup.challenge_window_secs != expected_window
        {
            return Err(SovereignSubnetError::InvalidAnchor(
                "rollup configuration does not match vault-registered subnet manifest".into(),
            ));
        }
        if rollup.is_halted()
            || rollup.sequencer_bond() == 0
            || self.frozen_subnets.contains(&subnet_id)
        {
            return Err(SovereignSubnetError::ExitFrozenByFraud([0u8; 32]));
        }
        let entry = self.anchored_roots.entry(subnet_id).or_default();
        entry.clear();
        for (&height, anchor) in &rollup.anchors {
            if !ct_eq_32(&anchor.claimed_withdrawals_root, &[0u8; 32]) {
                entry.entry(anchor.claimed_withdrawals_root).or_insert(
                    AnchoredRootRecord {
                        block_height: height,
                        state_root: anchor.claimed_new_state_root,
                        challenge_deadline_secs: anchor.challenge_deadline_secs,
                    },
                );
            }
        }
        if let Some((&last_h, last_anchor)) = rollup.anchors.iter().next_back() {
            self.last_recorded_anchor
                .insert(subnet_id, (last_h, last_anchor.claimed_new_state_root));
            self.last_anchor_submitted_at
                .insert(subnet_id, last_anchor.submitted_at_secs);
        }
        Ok(())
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
    /// 1. Withdrawal leaf Merkle inclusion proof against `proof.l2_state_root` (`C-02`).
    /// 2. For `L2OptimisticRollup`: `proof.l2_state_root` MUST be an anchored, unslashed L1
    ///    rollup root, plus sequencer WOTS+ (and IT-USS if `HybridWotsUss`) verification (`C-02`, `M-04`).
    /// 3. For `FederatedBft`/`PermissionlessBft`: genuine `quorum`-of-`committee` distinct validator
    ///    signatures (and IT-USS if `HybridWotsUss`) over `canonical_bft_digest` (`C-02`, `M-04`).
    /// 4. Monotonic L1 timestamp progression (`now_secs >= last_l1_time_secs`, `MED-04`).
    /// 5. Hard gross `Delta_out` blast-radius containment (`withdrawn + pending + amount <= deposited`).
    /// 6. Nullifier replay protection (`(subnet_id, nullifier)` permanently unique).
    /// 7. `T_maturity` challenge delay coupled to anchor deadline (`H-02`).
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

        let cfg = self
            .subnet_configs
            .get(&subnet_id)
            .ok_or(SovereignSubnetError::SubnetNotRegistered(subnet_id))?
            .clone();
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

        // Stage leaves and USS slots to burn only after every validation & containment check passes.
        let mut leaves_to_burn: Vec<(VernamAddress, u32, [u8; 32])> = Vec::new();
        let mut uss_to_burn: Vec<(VernamAddress, u64)> = Vec::new();
        let mut min_mature_from_anchor = 0u64;

        match &cfg.auth_mode {
            SubnetExitAuthMode::SoloOperator { operator } => {
                let proof_digest = proof.verify(cfg.chain_id, cfg.crypto_suite, *operator)?;
                self.spent_leaves
                    .check_unspent(*operator, proof.authorizer_sig.leaf_index, proof_digest)
                    .map_err(|e| SovereignSubnetError::ReplayDetected(e.to_string()))?;
                if let Some(slot_id) = self.check_hybrid_uss(
                    cfg.crypto_suite,
                    *operator,
                    &proof_digest,
                    proof.uss_signature.as_ref(),
                )? {
                    uss_to_burn.push((*operator, slot_id));
                }
                leaves_to_burn.push((*operator, proof.authorizer_sig.leaf_index, proof_digest));
            }
            SubnetExitAuthMode::OptimisticRollup { sequencer, .. } => {
                // C-02: Require `proof.l2_state_root` to match an anchored, unslashed rollup root.
                let anchor_rec = self
                    .anchored_roots
                    .get(&subnet_id)
                    .and_then(|roots| roots.get(&proof.l2_state_root))
                    .copied()
                    .ok_or_else(|| {
                        SovereignSubnetError::InvalidAnchor(
                            "exit proof l2_state_root is not an anchored unslashed rollup state root"
                                .into(),
                        )
                    })?;
                min_mature_from_anchor = anchor_rec.challenge_deadline_secs;
                // H-10: Once an anchor is finalized (`now_secs > anchor_rec.challenge_deadline_secs`),
                // allow permissionless trustless exits using ONLY the recipient's own WOTS+ signature
                // and `ExitMerkleProof` against the anchored unslashed withdrawals root (eliminating
                // sequencer censorship / fund freeze without relaxing pre-finality security).
                let signer_addr = proof.authorizer_pubkey.address();
                let is_sequencer = ct_eq_32(signer_addr.as_bytes(), sequencer.as_bytes());
                let is_recipient = ct_eq_32(signer_addr.as_bytes(), recipient.as_bytes());
                let anchor_finalized = now_secs > anchor_rec.challenge_deadline_secs;
                let authorized_signer = if is_sequencer {
                    *sequencer
                } else if is_recipient && anchor_finalized {
                    recipient
                } else if is_recipient && !anchor_finalized {
                    return Err(SovereignSubnetError::ExitNotMature {
                        now_secs,
                        mature_at_secs: anchor_rec.challenge_deadline_secs,
                    });
                } else {
                    return Err(SovereignSubnetError::InvalidSignature(
                        "optimistic exit signer must be the registered sequencer (or the exit recipient once the anchor is finalized)".into(),
                    ));
                };
                let proof_digest = proof.verify(cfg.chain_id, cfg.crypto_suite, authorized_signer)?;
                self.spent_leaves
                    .check_unspent(
                        authorized_signer,
                        proof.authorizer_sig.leaf_index,
                        proof_digest,
                    )
                    .map_err(|e| SovereignSubnetError::ReplayDetected(e.to_string()))?;
                if let Some(slot_id) = self.check_hybrid_uss(
                    cfg.crypto_suite,
                    authorized_signer,
                    &proof_digest,
                    proof.uss_signature.as_ref(),
                )? {
                    uss_to_burn.push((authorized_signer, slot_id));
                }
                leaves_to_burn.push((
                    authorized_signer,
                    proof.authorizer_sig.leaf_index,
                    proof_digest,
                ));
            }
            SubnetExitAuthMode::BftQuorum { committee, quorum } => {
                cfg.crypto_suite.validate()?;
                if proof.crypto_suite != cfg.crypto_suite {
                    return Err(SovereignSubnetError::InvalidSignature(
                        "BFT exit proof crypto_suite does not match subnet manifest".into(),
                    ));
                }
                if proof.chain_id != cfg.chain_id {
                    return Err(SovereignSubnetError::InvalidSignature(format!(
                        "BFT exit proof chain_id mismatch: expected {}, got {}",
                        cfg.chain_id, proof.chain_id
                    )));
                }
                proof.verify_merkle_inclusion()?;
                if proof.bft_quorum_attestations.len() < usize::from(*quorum) {
                    return Err(SovereignSubnetError::InvalidSignature(format!(
                        "insufficient BFT quorum attestations: got {}, need >= {quorum}",
                        proof.bft_quorum_attestations.len()
                    )));
                }
                let bft_digest = SignedTurnstileExitProof::canonical_bft_digest(
                    proof.chain_id,
                    proof.subnet_id,
                    proof.crypto_suite,
                    proof.asset_id,
                    proof.recipient,
                    proof.amount,
                    &proof.nullifier,
                    &proof.l2_state_root,
                );
                let mut seen_validators = BTreeSet::new();
                for att in &proof.bft_quorum_attestations {
                    let val_addr = att.validator_pubkey.address();
                    if !committee.contains(&val_addr) {
                        return Err(SovereignSubnetError::InvalidSignature(
                            "BFT exit attestation signer is not in registered subnet committee"
                                .into(),
                        ));
                    }
                    if !seen_validators.insert(val_addr) {
                        return Err(SovereignSubnetError::InvalidSignature(
                            "duplicate validator attestation in BFT exit quorum certificate".into(),
                        ));
                    }
                    verify_ots_signature(
                        &att.validator_pubkey,
                        TxDomain::ValidatorConsensus,
                        cfg.chain_id,
                        &bft_digest,
                        &att.validator_sig,
                    )?;
                    self.spent_leaves
                        .check_unspent(val_addr, att.validator_sig.leaf_index, bft_digest)
                        .map_err(|e| SovereignSubnetError::ReplayDetected(e.to_string()))?;
                    if let Some(slot_id) = self.check_hybrid_uss(
                        cfg.crypto_suite,
                        val_addr,
                        &bft_digest,
                        att.uss_signature.as_ref(),
                    )? {
                        uss_to_burn.push((val_addr, slot_id));
                    }
                    leaves_to_burn.push((val_addr, att.validator_sig.leaf_index, bft_digest));
                }
                if seen_validators.len() < usize::from(*quorum) {
                    return Err(SovereignSubnetError::InvalidSignature(format!(
                        "insufficient distinct BFT validators: got {}, need >= {quorum}",
                        seen_validators.len()
                    )));
                }
            }
        }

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
        let base_mature = now_secs
            .checked_add(cfg.maturity_secs)
            .ok_or(SovereignSubnetError::ArithmeticOverflow("mature_at_secs"))?;
        let mature_at_secs = base_mature.max(min_mature_from_anchor);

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
        for (addr, leaf_idx, digest) in leaves_to_burn {
            self.spent_leaves
                .mark_spent(addr, leaf_idx, digest)
                .map_err(|e| SovereignSubnetError::ReplayDetected(e.to_string()))?;
        }
        for key in uss_to_burn {
            self.burned_uss_slots.insert(key);
            self.uss_verifier_shares.remove(&key);
        }
        self.spent_nullifiers.insert((subnet_id, nullifier));
        self.buckets
            .entry((subnet_id, asset_id))
            .or_default()
            .pending_exits_total = next_pending;
        self.pending_exits.insert(exit_id, exit);
        self.last_l1_time_secs = now_secs;
        Ok(exit)
    }

    /// Sync unslashed anchors from `rollup` and immediately process `request_exit` (`C-02`).
    pub fn request_exit_with_rollup(
        &mut self,
        proof: &SignedTurnstileExitProof,
        rollup: &OptimisticSubnetRollup,
        now_secs: u64,
    ) -> Result<PendingTurnstileExit, SovereignSubnetError> {
        self.sync_rollup_anchors(rollup)?;
        self.request_exit(proof, now_secs)
    }

    /// Finalize and claim a queued exit strictly after maturity (`now_secs > mature_at_secs`)
    /// so no exit can ever race with an inclusive challenge deadline at `now_secs == T + W` (`H-02`).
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
        if now_secs <= exit.mature_at_secs {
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
    ///
    /// Releases the nullifiers of unclaimed frozen exits (`HIGH-18`) so honest users with
    /// in-flight withdrawals at freeze time are not permanently locked out of
    /// [`Self::emergency_withdraw_from_reverted_root`]. Already-claimed exits retain their spent
    /// nullifiers permanently.
    pub fn freeze_subnet_exits(&mut self, subnet_id: SubnetId) -> usize {
        self.frozen_subnets.insert(subnet_id);
        let mut frozen_count = 0usize;
        for exit in self.pending_exits.values_mut() {
            if exit.subnet_id.ct_eq(&subnet_id) && !exit.claimed && !exit.frozen_by_fraud {
                exit.frozen_by_fraud = true;
                self.spent_nullifiers
                    .remove(&(exit.subnet_id, exit.nullifier));
                if let Some(b) = self.buckets.get_mut(&(exit.subnet_id, exit.asset_id)) {
                    b.pending_exits_total = b.pending_exits_total.saturating_sub(exit.amount);
                }
                frozen_count += 1;
            }
        }
        frozen_count
    }

    /// Freeze all pending exits, prune anchored roots at `>= slashed_from_height`, and pin the
    /// reverted finalized honest L2 withdrawals root (`VRNM-L2-WITHDRAWAL-LEAF-V1` domain) for
    /// L1-verifiable emergency escape-hatch withdrawals (`L-05`, `CRIT-4`, `HIGH-17`).
    pub fn freeze_subnet_exits_with_reverted_root(
        &mut self,
        subnet_id: SubnetId,
        reverted_honest_withdrawals_root: [u8; 32],
        slashed_from_height: u64,
    ) -> usize {
        let frozen_count = self.freeze_subnet_exits(subnet_id);
        if let Some(roots) = self.anchored_roots.get_mut(&subnet_id) {
            roots.retain(|_, rec| rec.block_height < slashed_from_height);
        }
        if ct_eq_32(&reverted_honest_withdrawals_root, &[0u8; 32]) {
            self.emergency_escape_roots.remove(&subnet_id);
        } else {
            self.emergency_escape_roots
                .insert(subnet_id, reverted_honest_withdrawals_root);
        }
        frozen_count
    }

    /// Inspect the currently pinned emergency escape withdrawals root for a frozen subnet.
    pub fn emergency_escape_root(&self, subnet_id: SubnetId) -> Option<[u8; 32]> {
        self.emergency_escape_roots.get(&subnet_id).copied()
    }

    /// Inspect the anchored STF state root paired with an unslashed withdrawals root.
    pub fn anchored_state_root_for_withdrawals(
        &self,
        subnet_id: SubnetId,
        withdrawals_root: &[u8; 32],
    ) -> Option<[u8; 32]> {
        self.anchored_roots
            .get(&subnet_id)
            .and_then(|roots| roots.get(withdrawals_root))
            .map(|rec| rec.state_root)
    }

    /// L1-verifiable emergency escape hatch allowing honest users to withdraw remaining funds
    /// from a fraud-frozen subnet directly against the reverted finalized honest
    /// `withdrawals_root` without any sequencer signature (`L-05`, `CRIT-4`, `HIGH-17`, `HIGH-18`).
    pub fn emergency_withdraw_from_reverted_root(
        &mut self,
        subnet_id: SubnetId,
        asset_id: AssetId,
        recipient: VernamAddress,
        amount: u64,
        nullifier: [u8; 32],
        merkle_proof: &ExitMerkleProof,
    ) -> Result<TurnstileClaimReceipt, SovereignSubnetError> {
        if !self.frozen_subnets.contains(&subnet_id) {
            return Err(SovereignSubnetError::ContainmentViolation(
                "emergency escape hatch is only active after a verified fraud halt".into(),
            ));
        }
        let honest_root = *self.emergency_escape_roots.get(&subnet_id).ok_or_else(|| {
            SovereignSubnetError::ContainmentViolation(
                "no reverted finalized honest withdrawals root recorded for frozen subnet".into(),
            )
        })?;
        if ct_eq_32(&honest_root, &[0u8; 32]) {
            return Err(SovereignSubnetError::ContainmentViolation(
                "reverted honest withdrawals root is empty".into(),
            ));
        }
        if amount == 0 {
            return Err(SovereignSubnetError::InvalidAmount(
                "emergency withdrawal amount must be > 0",
            ));
        }
        if self.spent_nullifiers.contains(&(subnet_id, nullifier)) {
            return Err(SovereignSubnetError::NullifierAlreadySpent {
                subnet_id,
                nullifier,
            });
        }
        let leaf = compute_exit_withdrawal_leaf(subnet_id, asset_id, recipient, amount, &nullifier);
        let computed_root = compute_exit_merkle_root(leaf, merkle_proof)?;
        if !ct_eq_32(&computed_root, &honest_root) {
            return Err(SovereignSubnetError::InvalidSignature(
                "emergency withdrawal Merkle proof does not match reverted honest state root"
                    .into(),
            ));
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
        let next_withdrawn = bucket
            .total_withdrawn
            .checked_add(amount)
            .ok_or(SovereignSubnetError::ArithmeticOverflow(
                "emergency_withdrawn_add",
            ))?;
        let mut h = Sha3_256::new();
        h.update(b"VRNM-TURNSTILE-ESCAPE-V1");
        h.update(subnet_id.as_bytes());
        h.update(asset_id.as_bytes());
        h.update(recipient.as_bytes());
        h.update(&amount.to_le_bytes());
        h.update(&nullifier);
        let exit_id = h.finalize();

        self.spent_nullifiers.insert((subnet_id, nullifier));
        self.buckets
            .entry((subnet_id, asset_id))
            .or_default()
            .total_withdrawn = next_withdrawn;
        Ok(TurnstileClaimReceipt {
            exit_id,
            subnet_id,
            asset_id,
            recipient,
            amount,
        })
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
    /// Consensus-validated monotonic block timestamp (seconds) bound into VM `LOAD_TIMESTAMP` (`H-04`).
    pub block_timestamp_secs: u64,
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
    /// Canonical L2 withdrawals Merkle root (`VRNM-L2-WITHDRAWAL-LEAF-V1` /
    /// `VRNM-L2-MERKLE-NODE-V1`) committing all active L2->L1 turnstile withdrawal leaves
    /// at this block height (`CRIT-4`). Zero `[0u8; 32]` when no withdrawals exist.
    pub withdrawals_root: [u8; 32],
}

/// Universal deterministic state transition function trait for custom Vernam sovereign subnets.
pub trait CustomStateMachine {
    fn adapter_id(&self) -> &str;
    fn deterministic_hash(&self) -> [u8; 32];
    fn execute_step(&self, input: &StfInput) -> Result<StfOutput, SovereignSubnetError>;
}

/// Type alias for optional withdrawals-root extractor closure on [`ClosureStfAdapter`].
type WithdrawalsRootFn = Box<dyn Fn(&StfInput, &[u8]) -> Result<[u8; 32], SovereignSubnetError>>;

/// Pure-Rust closure adapter implementing [`CustomStateMachine`] with strict payload cap checks.
pub struct ClosureStfAdapter<F>
where
    F: Fn(&StfInput) -> Result<(Vec<u8>, [u8; 32]), SovereignSubnetError>,
{
    adapter_id: String,
    deterministic_hash: [u8; 32],
    max_payload_bytes: usize,
    step_fn: F,
    withdrawals_fn: Option<WithdrawalsRootFn>,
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
            withdrawals_fn: None,
        })
    }

    /// Attach a deterministic withdrawals-root extractor producing a canonical
    /// `VRNM-L2-WITHDRAWAL-LEAF-V1` / `VRNM-L2-MERKLE-NODE-V1` Merkle root from `(input, new_state)`
    /// (`CRIT-4`).
    pub fn with_withdrawals_root_fn(
        mut self,
        f: impl Fn(&StfInput, &[u8]) -> Result<[u8; 32], SovereignSubnetError> + 'static,
    ) -> Self {
        self.withdrawals_fn = Some(Box::new(f));
        self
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
        let withdrawals_root = match &self.withdrawals_fn {
            Some(f) => f(input, &new_state)?,
            None => [0u8; 32],
        };
        Ok(StfOutput {
            new_state,
            new_state_root,
            receipts_root,
            withdrawals_root,
        })
    }
}

#[cfg(all(
    any(test, all(feature = "bench-sim", not(feature = "mainnet"))),
    target_os = "linux",
    any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64"
    )
))]
const SUBPROC_O_NOFOLLOW: i32 = 0o100000;

#[cfg(all(
    any(test, all(feature = "bench-sim", not(feature = "mainnet"))),
    target_os = "linux",
    not(any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64"
    ))
))]
const SUBPROC_O_NOFOLLOW: i32 = 0o400000;

#[cfg(all(
    any(test, all(feature = "bench-sim", not(feature = "mainnet"))),
    any(
        target_os = "macos",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    )
))]
const SUBPROC_O_NOFOLLOW: i32 = 0x0100;

#[cfg(all(
    any(test, all(feature = "bench-sim", not(feature = "mainnet"))),
    unix,
    not(any(
        target_os = "linux",
        target_os = "macos",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    ))
))]
const SUBPROC_O_NOFOLLOW: i32 = 0;

/// Open a regular executable file with `O_NOFOLLOW`, verify via `fstat`, and compute its
/// SHA3-256 digest from the exact open file handle to prevent path TOCTOU (`H-03`).
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
fn open_and_hash_binary_fd(
    path: &Path,
) -> Result<([u8; 32], PathBuf, std::fs::File), SovereignSubnetError> {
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
        SovereignSubnetError::StfHostIoError(format!("failed to canonicalize STF binary: {e}"))
    })?;
    let mut opts = std::fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        if SUBPROC_O_NOFOLLOW != 0 {
            opts.custom_flags(SUBPROC_O_NOFOLLOW);
        }
    }
    let mut file = opts.open(&canonical).map_err(|e| {
        SovereignSubnetError::StfHostIoError(format!("failed to open STF binary: {e}"))
    })?;
    let fmeta = file.metadata().map_err(|e| {
        SovereignSubnetError::StfHostIoError(format!("failed to fstat STF binary: {e}"))
    })?;
    if !fmeta.is_file() {
        return Err(SovereignSubnetError::StfHostIoError(
            "SubprocessStfAdapter target must be a regular file".into(),
        ));
    }
    let mut hasher = Sha3_256::new();
    let mut buf = [0u8; 16_384];
    loop {
        let n = file.read(&mut buf).map_err(|e| {
            SovereignSubnetError::StfHostIoError(format!("failed to hash STF binary: {e}"))
        })?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok((hasher.finalize(), canonical, file))
}

/// Compute the SHA3-256 digest of a regular executable file on disk (`CRIT-12`, `H-03`).
///
/// Rejects relative paths, `".."` traversal segments, and non-regular files.
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
pub fn compute_binary_sha3_256(path: &Path) -> Result<([u8; 32], PathBuf), SovereignSubnetError> {
    let (digest, canonical, _file) = open_and_hash_binary_fd(path)?;
    Ok((digest, canonical))
}

/// Derive the canonical cryptographic `deterministic_hash` of a [`SubprocessStfAdapter`] binding
/// `adapter_id`, `stf_binary_sha3_256`, every argument byte-for-byte, and execution caps (`H-03`).
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
pub fn compute_subprocess_deterministic_hash(
    adapter_id: &str,
    stf_binary_sha3_256: &[u8; 32],
    args: &[String],
    max_step_ms: u32,
    max_payload_bytes: u32,
    max_output_bytes: usize,
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(SUBPROC_STF_HASH_DOMAIN_V1);
    h.update(&(adapter_id.len() as u64).to_le_bytes());
    h.update(adapter_id.as_bytes());
    h.update(stf_binary_sha3_256);
    h.update(&(args.len() as u64).to_le_bytes());
    for arg in args {
        h.update(&(arg.len() as u64).to_le_bytes());
        h.update(arg.as_bytes());
    }
    h.update(&max_step_ms.to_le_bytes());
    h.update(&max_payload_bytes.to_le_bytes());
    h.update(&(max_output_bytes as u64).to_le_bytes());
    h.finalize()
}

/// Best-effort safe-Rust descendant process-tree termination on Linux (`CRIT-12`, `M-03`).
///
/// Must ONLY be called while `root_pid` has NOT yet been reaped (`wait`/`try_wait` returned
/// `None` or un-reaped zombie) so PID reuse cannot target unrelated processes. Uses an explicit
/// `visited` cycle guard on `/proc` traversal.
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
fn kill_descendant_tree_before_reap(root_pid: u32) {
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
        let mut visited: BTreeSet<u32> = BTreeSet::new();
        visited.insert(root_pid);
        let mut stack = vec![root_pid];
        let mut descendants = Vec::new();
        while let Some(cur) = stack.pop() {
            if let Some(children) = parent_to_children.get(&cur) {
                for &ch in children {
                    if visited.insert(ch) {
                        descendants.push(ch);
                        stack.push(ch);
                    }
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

/// Non-reaping check on Linux whether `pid` has transitioned to zombie (`'Z'`) state (`M-03`).
#[cfg(all(
    any(test, all(feature = "bench-sim", not(feature = "mainnet"))),
    target_os = "linux"
))]
fn is_unreaped_zombie(pid: u32) -> bool {
    let Ok(stat) = std::fs::read_to_string(format!("/proc/{pid}/stat")) else {
        return false;
    };
    if let Some(rparen) = stat.rfind(')') {
        stat[rparen + 1..].trim_start().starts_with('Z')
    } else {
        false
    }
}

/// Dev/test external subprocess STF adapter speaking line-delimited JSON over `stdin`/`stdout`
/// with FD-pinned `stf_binary_sha3_256` verification (`/proc/self/fd/<fd>` on Linux), canonical
/// argument hashing into `deterministic_hash`, cleared environment, bounded wall-clock timeout,
/// and pre-reap descendant process-tree termination (`CRIT-12`, `H-03`, `M-03`, `L-01`).
///
/// # Mainnet Security Policy (`CRIT-12`, `L-01`)
/// This adapter is compiled ONLY under `#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]`.
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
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

#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
impl SubprocessStfAdapter {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        adapter_id: impl Into<String>,
        program: impl Into<String>,
        args: Vec<String>,
        stf_binary_sha3_256: [u8; 32],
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
        // H-03: Forbid unhashed external script file paths passed as arguments.
        for arg in &args {
            if arg.contains('\0') {
                return Err(SovereignSubnetError::InvalidManifest(
                    "SubprocessStfAdapter arg contains NUL byte".into(),
                ));
            }
            let p = Path::new(arg);
            if p.is_absolute() || (!arg.starts_with('-') && p.exists()) {
                return Err(SovereignSubnetError::InvalidManifest(format!(
                    "SubprocessStfAdapter forbids unhashed external script/file path arg '{arg}'"
                )));
            }
        }
        let (actual_digest, canonical_program) =
            compute_binary_sha3_256(Path::new(&program_str))?;
        if !ct_eq_32(&actual_digest, &stf_binary_sha3_256) {
            return Err(SovereignSubnetError::StfHostIoError(
                "STF binary SHA3-256 digest mismatch".into(),
            ));
        }
        let deterministic_hash = compute_subprocess_deterministic_hash(
            &adapter_id,
            &stf_binary_sha3_256,
            &args,
            max_step_ms,
            max_payload_bytes,
            max_output_bytes,
        );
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

#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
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

        // H-03: Open with O_NOFOLLOW, hash the exact open FD, and keep it open across exec
        // via `/proc/self/fd/<fd>` on Linux to eliminate path-based binary TOCTOU.
        let (actual_digest, canonical_program, binary_fd) =
            open_and_hash_binary_fd(&self.program)?;
        if !ct_eq_32(&actual_digest, &self.stf_binary_sha3_256) {
            return Err(SovereignSubnetError::StfHostIoError(
                "STF binary SHA3-256 digest mismatch before execution".into(),
            ));
        }

        let req_bytes = format!(
            "{{\"subnet_id\":\"{}\",\"block_height\":{},\"block_timestamp_secs\":{},\"prev_state_root\":\"{}\",\"prev_state_hex\":\"{}\",\"payload_hex\":\"{}\"}}\n",
            input.subnet_id.to_hex(),
            input.block_height,
            input.block_timestamp_secs,
            encode_hex_32(&input.prev_state_root),
            encode_hex(&input.prev_state),
            encode_hex(&input.payload),
        )
        .into_bytes();

        // Start wall-clock deadline BEFORE spawning or writing stdin so large (>64 KiB)
        // payloads can NEVER deadlock if the child ignores stdin.
        let deadline = Instant::now() + Duration::from_millis(u64::from(self.max_step_ms));

        #[cfg(target_os = "linux")]
        let exec_target = {
            use std::os::unix::io::AsRawFd;
            let fd_path = PathBuf::from(format!("/proc/self/fd/{}", binary_fd.as_raw_fd()));
            if fd_path.exists() {
                fd_path
            } else {
                canonical_program
            }
        };
        #[cfg(not(target_os = "linux"))]
        let exec_target = canonical_program;

        let mut cmd = Command::new(&exec_target);
        cmd.args(&self.args)
            .env_clear()
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());

        let mut child = cmd
            .spawn()
            .map_err(|e| SovereignSubnetError::StfHostIoError(format!("spawn failed: {e}")))?;
        drop(binary_fd);
        let child_pid = child.id();

        let Some(mut stdin) = child.stdin.take() else {
            kill_descendant_tree_before_reap(child_pid);
            let _ = child.kill();
            let _ = child.wait();
            return Err(SovereignSubnetError::StfHostIoError(
                "failed to acquire child stdin".into(),
            ));
        };
        let Some(stdout) = child.stdout.take() else {
            drop(stdin);
            kill_descendant_tree_before_reap(child_pid);
            let _ = child.kill();
            let _ = child.wait();
            return Err(SovereignSubnetError::StfHostIoError(
                "failed to acquire child stdout".into(),
            ));
        };

        let cap_plus_one = self
            .max_output_bytes
            .checked_add(1)
            .ok_or(SovereignSubnetError::ArithmeticOverflow("max_output_bytes"))?;
        let (out_tx, out_rx) = mpsc::channel::<std::io::Result<Vec<u8>>>();
        let reader_handle = thread::spawn(move || {
            let mut buf = Vec::new();
            let mut limited = stdout.take(cap_plus_one as u64);
            let res = limited.read_to_end(&mut buf).map(|_| buf);
            let _ = out_tx.send(res);
        });

        let writer_handle = thread::spawn(move || {
            let _ = stdin.write_all(&req_bytes);
            drop(stdin);
        });

        // M-03: Wait for stdout EOF BEFORE reaping `child` so `child_pid` can NEVER be recycled
        // prior to killing descendant processes. Once killed, pipes close and helper threads join.
        let mut zombie_since: Option<Instant> = None;
        let raw_stdout = loop {
            match out_rx.try_recv() {
                Ok(Ok(bytes)) => break bytes,
                Ok(Err(e)) => {
                    kill_descendant_tree_before_reap(child_pid);
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = writer_handle.join();
                    let _ = reader_handle.join();
                    return Err(SovereignSubnetError::StfExecutionFailed(format!(
                        "stdout read: {e}"
                    )));
                }
                Err(mpsc::TryRecvError::Disconnected) => {
                    kill_descendant_tree_before_reap(child_pid);
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = writer_handle.join();
                    let _ = reader_handle.join();
                    return Err(SovereignSubnetError::StfExecutionFailed(
                        "stdout reader terminated unexpectedly".into(),
                    ));
                }
                Err(mpsc::TryRecvError::Empty) => {}
            }

            let now = Instant::now();
            if now >= deadline {
                kill_descendant_tree_before_reap(child_pid);
                let _ = child.kill();
                let _ = child.wait();
                let _ = writer_handle.join();
                let _ = reader_handle.join();
                return Err(SovereignSubnetError::StfTimeout {
                    max_step_ms: self.max_step_ms,
                });
            }

            #[cfg(target_os = "linux")]
            if is_unreaped_zombie(child_pid) {
                let first = *zombie_since.get_or_insert(now);
                if now.saturating_duration_since(first) >= Duration::from_millis(50) {
                    // Child exited but a descendant still holds stdout open: kill before reap!
                    kill_descendant_tree_before_reap(child_pid);
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = writer_handle.join();
                    let _ = reader_handle.join();
                    return Err(SovereignSubnetError::StfTimeout {
                        max_step_ms: self.max_step_ms,
                    });
                }
            }
            let _ = &zombie_since;

            thread::sleep(Duration::from_millis(2));
        };

        // Stdout reached EOF (or cap_plus_one): now reap `child` within the remaining deadline.
        let status = loop {
            match child.try_wait() {
                Ok(Some(st)) => break st,
                Ok(None) => {
                    if Instant::now() >= deadline {
                        kill_descendant_tree_before_reap(child_pid);
                        let _ = child.kill();
                        let _ = child.wait();
                        let _ = writer_handle.join();
                        let _ = reader_handle.join();
                        return Err(SovereignSubnetError::StfTimeout {
                            max_step_ms: self.max_step_ms,
                        });
                    }
                    thread::sleep(Duration::from_millis(2));
                }
                Err(e) => {
                    kill_descendant_tree_before_reap(child_pid);
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = writer_handle.join();
                    let _ = reader_handle.join();
                    return Err(SovereignSubnetError::StfExecutionFailed(format!(
                        "try_wait failed: {e}"
                    )));
                }
            }
        };

        let _ = writer_handle.join();
        let _ = reader_handle.join();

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
        let withdrawals_root = if obj.contains_key("withdrawals_root") {
            tiny_json::require_exact_keys(obj, &["new_state_hex", "receipts_root", "withdrawals_root"])
                .map_err(SovereignSubnetError::InvalidJson)?;
            decode_hex_32(
                obj["withdrawals_root"]
                    .as_str()
                    .map_err(SovereignSubnetError::InvalidJson)?,
            )?
        } else {
            tiny_json::require_exact_keys(obj, &["new_state_hex", "receipts_root"])
                .map_err(SovereignSubnetError::InvalidJson)?;
            [0u8; 32]
        };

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
            withdrawals_root,
        })
    }
}

// ============================================================================
// L1 State-Root Anchoring & 1-of-N Optimistic Fraud Proof Slashing
// ============================================================================

/// WOTS+-signed (and optional IT-USS-signed under `HybridWotsUss`) L1 state-root, receipts-root,
/// and withdrawals-root anchor posted by an optimistic subnet sequencer (`CRIT-4`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubnetStateAnchor {
    pub chain_id: u64,
    pub subnet_id: SubnetId,
    pub crypto_suite: CryptoSuiteId,
    pub block_height: u64,
    pub prev_state_root: [u8; 32],
    pub claimed_new_state_root: [u8; 32],
    pub claimed_receipts_root: [u8; 32],
    /// Canonical L2 withdrawals Merkle root (`VRNM-L2-WITHDRAWAL-LEAF-V1` / `VRNM-L2-MERKLE-NODE-V1`)
    /// verified during fraud proofs and pinned into [`SubnetTurnstileVault`] (`CRIT-4`).
    pub claimed_withdrawals_root: [u8; 32],
    pub payload_hash: [u8; 32],
    pub submitted_at_secs: u64,
    pub challenge_deadline_secs: u64,
    pub sequencer_pubkey: OtsPublicKey,
    pub sequencer_sig: OtsSignature,
    pub uss_signature: Option<UssSignature>,
}

impl SubnetStateAnchor {
    /// Attach a single-use IT-USS signature required when `crypto_suite == CryptoSuiteId::HybridWotsUss`.
    pub fn with_uss_signature(mut self, uss_sig: UssSignature) -> Self {
        self.uss_signature = Some(uss_sig);
        self
    }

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
        claimed_withdrawals_root: &[u8; 32],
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
        h.update(claimed_withdrawals_root);
        h.update(payload_hash);
        h.update(&submitted_at_secs.to_le_bytes());
        h.update(&challenge_deadline_secs.to_le_bytes());
        h.finalize()
    }

    /// Production constructor signing a state-root anchor using a WAL-burned
    /// [`vernam_rs::vernam_persist::OneTimeOtsLeaf`] (`MED-03`, `CRIT-4`).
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
        claimed_withdrawals_root: [u8; 32],
        payload_hash: [u8; 32],
        submitted_at_secs: u64,
        challenge_window_secs: u64,
    ) -> Result<Self, SovereignSubnetError> {
        crypto_suite.validate()?;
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
            &claimed_withdrawals_root,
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
            claimed_withdrawals_root,
            payload_hash,
            submitted_at_secs,
            challenge_deadline_secs,
            sequencer_pubkey: sequencer_tree.public_key(),
            sequencer_sig,
            uss_signature: None,
        })
    }

    /// Sign a state-root anchor using a raw WOTS+ Merkle tree leaf index
    /// (gated off on mainnet builds, `MED-03`, `CRIT-4`).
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
        claimed_withdrawals_root: [u8; 32],
        payload_hash: [u8; 32],
        submitted_at_secs: u64,
        challenge_window_secs: u64,
    ) -> Result<Self, SovereignSubnetError> {
        crypto_suite.validate()?;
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
            &claimed_withdrawals_root,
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
            claimed_withdrawals_root,
            payload_hash,
            submitted_at_secs,
            challenge_deadline_secs,
            sequencer_pubkey: sequencer_tree.public_key(),
            sequencer_sig,
            uss_signature: None,
        })
    }

    /// Verify the sequencer's WOTS+ signature on this anchor and reject unimplemented suites.
    pub fn verify_signature(&self, expected_chain_id: u64) -> Result<[u8; 32], SovereignSubnetError> {
        self.crypto_suite.validate()?;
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
            &self.claimed_withdrawals_root,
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

/// Compute the commit-reveal hash binding `(challenger, salt, anchor_digest)` to prevent mempool
/// challenger-reward front-running (`L-04`).
pub fn compute_fraud_proof_commitment(
    challenger: VernamAddress,
    challenger_salt: &[u8; 32],
    anchor_digest: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(FRAUD_PROOF_COMMIT_DOMAIN_V1);
    h.update(challenger.as_bytes());
    h.update(challenger_salt);
    h.update(anchor_digest);
    h.finalize()
}

/// 1-of-N optimistic re-execution fraud proof challenging an invalid [`SubnetStateAnchor`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OptimisticStfFraudProof {
    pub anchor: SubnetStateAnchor,
    pub prev_state: Vec<u8>,
    pub payload: Vec<u8>,
    pub challenger: VernamAddress,
    /// Secret 32-byte salt revealed after [`OptimisticSubnetRollup::commit_fraud_proof`] (`L-04`).
    pub challenger_salt: [u8; 32],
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
    pub claimed_withdrawals_root: [u8; 32],
    pub honest_withdrawals_root: [u8; 32],
    pub total_slashed: u64,
    pub challenger_reward: u64,
    pub burned_bond: u64,
    /// Bond held in escrow until all surviving unfinalized ancestors pass their challenge window
    /// (`HIGH-17`), ensuring self-slashing `h + 1` cannot drain incentives to challenge `h`.
    pub escrowed_bond: u64,
    pub frozen_exits: usize,
}

/// Escrowed slash bond held while earlier unfinalized ancestors remain challengeable (`HIGH-17`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct PendingSlashEscrow {
    challenger: VernamAddress,
    total_bond: u64,
    unlock_after_secs: u64,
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
    pending_slash_escrow: Option<PendingSlashEscrow>,
    halted: bool,
    last_l1_time_secs: u64,
    latest_height: u64,
    latest_state_root: [u8; 32],
    genesis_withdrawals_root: [u8; 32],
    latest_withdrawals_root: [u8; 32],
    anchors: BTreeMap<u64, SubnetStateAnchor>,
    slashed_heights: BTreeSet<u64>,
    slashed_anchors: BTreeSet<[u8; 32]>,
    spent_leaves: SpentLeafRegistry,
    uss_verifier_shares: BTreeMap<(VernamAddress, u64), UssVerifierShare>,
    burned_uss_slots: BTreeSet<(VernamAddress, u64)>,
    fraud_commitments: BTreeMap<[u8; 32], (VernamAddress, u64)>,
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
        Self::from_manifest_with_genesis_withdrawals_root(
            manifest,
            genesis_state,
            [0u8; 32],
            initial_sequencer_bond,
        )
    }

    /// Initialize an L1 optimistic anchor controller with an explicit canonical genesis
    /// withdrawals root (`VRNM-L2-WITHDRAWAL-LEAF-V1` domain, `CRIT-4`).
    pub fn from_manifest_with_genesis_withdrawals_root(
        manifest: &VernamSubnetManifest,
        genesis_state: &[u8],
        genesis_withdrawals_root: [u8; 32],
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
            pending_slash_escrow: None,
            halted: false,
            last_l1_time_secs: 0,
            latest_height: 0,
            latest_state_root: genesis_root,
            genesis_withdrawals_root,
            latest_withdrawals_root: genesis_withdrawals_root,
            anchors: BTreeMap::new(),
            slashed_heights: BTreeSet::new(),
            slashed_anchors: BTreeSet::new(),
            spent_leaves: SpentLeafRegistry::default(),
            uss_verifier_shares: BTreeMap::new(),
            burned_uss_slots: BTreeSet::new(),
            fraud_commitments: BTreeMap::new(),
        })
    }

    /// Register a single-use IT-USS verifier share for `sequencer` when `HybridWotsUss` is active
    /// (`M-04`, `LOW-7`). Rejects `share.slot_id != slot_id` and duplicate/burned slots.
    pub fn register_uss_verifier_share(
        &mut self,
        signer: VernamAddress,
        slot_id: u64,
        share: UssVerifierShare,
    ) -> Result<(), SovereignSubnetError> {
        if share.slot_id != slot_id {
            return Err(SovereignSubnetError::InvalidSignature(format!(
                "USS verifier share slot_id {} does not match requested slot_id {slot_id}",
                share.slot_id
            )));
        }
        let key = (signer, slot_id);
        if self.burned_uss_slots.contains(&key) || self.uss_verifier_shares.contains_key(&key) {
            return Err(SovereignSubnetError::ReplayDetected(format!(
                "USS slot {slot_id} already registered or burned for signer"
            )));
        }
        self.uss_verifier_shares.insert(key, share);
        Ok(())
    }

    /// Step 1 of two-step commit-reveal fraud proof submission preventing mempool challenger
    /// front-running (`L-04`).
    pub fn commit_fraud_proof(
        &mut self,
        challenger: VernamAddress,
        commit_hash: [u8; 32],
        now_secs: u64,
    ) -> Result<(), SovereignSubnetError> {
        if challenger == VernamAddress::ZERO {
            return Err(SovereignSubnetError::InvalidAnchor(
                "fraud proof challenger cannot be zero address".into(),
            ));
        }
        if now_secs < self.last_l1_time_secs {
            return Err(SovereignSubnetError::InvalidAnchor(format!(
                "L1 clock regression: now_secs {now_secs} < last_l1_time_secs {}",
                self.last_l1_time_secs
            )));
        }
        if self.fraud_commitments.contains_key(&commit_hash) {
            return Err(SovereignSubnetError::ReplayDetected(
                "fraud proof commitment already registered".into(),
            ));
        }
        self.fraud_commitments
            .insert(commit_hash, (challenger, now_secs));
        self.last_l1_time_secs = now_secs;
        Ok(())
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

    #[inline]
    pub const fn latest_withdrawals_root(&self) -> [u8; 32] {
        self.latest_withdrawals_root
    }

    #[inline]
    pub const fn escrowed_slash_bond(&self) -> u64 {
        match self.pending_slash_escrow {
            Some(e) => e.total_bond,
            None => 0,
        }
    }

    /// Returns `true` iff `err` is a deterministic STF / payload invalidity fault (as opposed to
    /// a local host I/O error) that proves an anchored block is invalid and MUST slash the
    /// sequencer (`C-01`).
    fn is_deterministic_stf_fault(err: &SovereignSubnetError) -> bool {
        matches!(
            err,
            SovereignSubnetError::StfPayloadTooLarge { .. }
                | SovereignSubnetError::StfOutputTooLarge { .. }
                | SovereignSubnetError::StfTimeout { .. }
                | SovereignSubnetError::StfExecutionFailed(_)
                | SovereignSubnetError::InvalidEncoding(_)
                | SovereignSubnetError::TrailingBytes { .. }
                | SovereignSubnetError::SizeLimitExceeded { .. }
                | SovereignSubnetError::InvalidJson(_)
                | SovereignSubnetError::InvalidHex(_)
                | SovereignSubnetError::ArithmeticOverflow(_)
                | SovereignSubnetError::InvalidAmount(_)
                | SovereignSubnetError::InvalidSignature(_)
                | SovereignSubnetError::ReplayDetected(_)
        )
    }

    /// Submit and authenticate a new sequential L1 state-root anchor against L1 consensus time
    /// `now_secs` (`CRIT-10`, `CRIT-11`, `M-04`).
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

        // M-04: Enforce dual IT-USS verification whenever HybridWotsUss is active.
        let mut uss_slot_to_burn: Option<u64> = None;
        if self.crypto_suite == CryptoSuiteId::HybridWotsUss {
            let uss_sig = anchor.uss_signature.as_ref().ok_or_else(|| {
                SovereignSubnetError::InvalidSignature(
                    "HybridWotsUss anchor requires a valid single-use UssSignature".into(),
                )
            })?;
            let key = (signer_addr, uss_sig.slot_id);
            if self.burned_uss_slots.contains(&key) {
                return Err(SovereignSubnetError::ReplayDetected(format!(
                    "USS slot {} already burned",
                    uss_sig.slot_id
                )));
            }
            let share = self.uss_verifier_shares.get(&key).ok_or_else(|| {
                SovereignSubnetError::InvalidSignature(format!(
                    "no registered UssVerifierShare for slot {}",
                    uss_sig.slot_id
                ))
            })?;
            let msg_limbs = UssMessageLimbs::pack_bytes_injective(&digest).map_err(|e| {
                SovereignSubnetError::InvalidSignature(format!("USS message pack failed: {e}"))
            })?;
            share.verify(&msg_limbs, uss_sig).map_err(|e| {
                SovereignSubnetError::InvalidSignature(format!("USS verification failed: {e}"))
            })?;
            uss_slot_to_burn = Some(uss_sig.slot_id);
        }

        self.spent_leaves
            .mark_spent(signer_addr, anchor.sequencer_sig.leaf_index, digest)
            .map_err(|e| SovereignSubnetError::ReplayDetected(e.to_string()))?;
        if let Some(slot_id) = uss_slot_to_burn {
            self.burned_uss_slots.insert((signer_addr, slot_id));
            self.uss_verifier_shares.remove(&(signer_addr, slot_id));
        }

        self.latest_height = anchor.block_height;
        self.latest_state_root = anchor.claimed_new_state_root;
        self.latest_withdrawals_root = anchor.claimed_withdrawals_root;
        self.last_l1_time_secs = now_secs;
        self.anchors.insert(anchor.block_height, anchor);
        Ok(())
    }

    /// Verify a 1-of-N [`OptimisticStfFraudProof`] by deterministically re-executing `stf`.
    ///
    /// Enforces:
    /// - Prior commit-reveal commitment via [`Self::commit_fraud_proof`] (`L-04`).
    /// - Exact STF identity match against the manifest-pinned `(adapter_id, deterministic_hash)`
    ///   (`HIGH-04`).
    /// - Deterministic STF faults (oversized payload/output, timeout, malformed payload, invalid
    ///   state transition) on commitment-verified `(prev_state, payload)` ALWAYS slash & prune
    ///   the malicious sequencer instead of aborting (`C-01`).
    /// - Both `claimed_new_state_root` and `claimed_receipts_root` verification (`HIGH-04`).
    /// - Full suffix pruning (`anchors.split_off(&height)`) + rollup halt + turnstile freeze with
    ///   reverted honest root escape hatch (`CRIT-10`, `L-05`).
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

        // L-04 & MED-12: Require matching prior commit-reveal commitment bound to
        // (challenger, salt, anchor) with a strictly positive minimum commit-to-reveal delay.
        let expected_commit = compute_fraud_proof_commitment(
            proof.challenger,
            &proof.challenger_salt,
            &recorded_digest,
        );
        let Some(&(committed_challenger, committed_at)) =
            self.fraud_commitments.get(&expected_commit)
        else {
            return Err(SovereignSubnetError::InvalidAnchor(
                "missing prior fraud-proof commitment (call commit_fraud_proof first to prevent challenger front-running)".into(),
            ));
        };
        let min_reveal_secs = committed_at
            .checked_add(MIN_FRAUD_COMMIT_DELAY_SECS)
            .ok_or(SovereignSubnetError::ArithmeticOverflow("fraud_commit_delay"))?;
        if !ct_eq_32(committed_challenger.as_bytes(), proof.challenger.as_bytes())
            || now_secs < min_reveal_secs
        {
            return Err(SovereignSubnetError::InvalidAnchor(
                "fraud-proof commitment challenger mismatch or minimum commit-reveal delay not elapsed".into(),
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

        // C-01 & CRIT-4: Re-execute the deterministic STF honestly. Any deterministic STF
        // rejection or mismatch in state_root, receipts_root, or withdrawals_root slashes!
        let (honest_root, honest_receipts_root, honest_withdrawals_root) = match stf.execute_step(
            &StfInput {
                subnet_id: self.subnet_id,
                block_height: height,
                block_timestamp_secs: recorded.submitted_at_secs,
                prev_state_root: recorded.prev_state_root,
                prev_state: proof.prev_state.clone(),
                payload: proof.payload.clone(),
            },
        ) {
            Ok(honest_out) => {
                let state_matches =
                    ct_eq_32(&honest_out.new_state_root, &recorded.claimed_new_state_root);
                let receipts_matches =
                    ct_eq_32(&honest_out.receipts_root, &recorded.claimed_receipts_root);
                let withdrawals_matches = ct_eq_32(
                    &honest_out.withdrawals_root,
                    &recorded.claimed_withdrawals_root,
                );
                if state_matches && receipts_matches && withdrawals_matches {
                    return Err(SovereignSubnetError::FraudProofStateIsHonest);
                }
                (
                    honest_out.new_state_root,
                    honest_out.receipts_root,
                    honest_out.withdrawals_root,
                )
            }
            Err(err) if Self::is_deterministic_stf_fault(&err) => {
                ([0u8; 32], [0u8; 32], [0u8; 32])
            }
            Err(host_err) => return Err(host_err),
        };

        // Fraud proven! Prune the entire fraudulent suffix (>= height), halt further anchor
        // submission, revert rollup head, and check whether earlier unfinalized ancestors remain.
        //
        // HIGH-17: Never pin an unfinalized ancestor into `emergency_escape_roots` and never
        // release the sequencer bond to a colluding self-slasher while earlier unfinalized
        // ancestors remain challengeable!
        let _pruned_suffix = self.anchors.split_off(&height);
        let reclaimed_escrow = self
            .pending_slash_escrow
            .take()
            .map(|e| e.total_bond)
            .unwrap_or(0);
        let available_bond = self
            .sequencer_bond
            .checked_add(reclaimed_escrow)
            .ok_or(SovereignSubnetError::ArithmeticOverflow("slash_bond_total"))?;

        let mut max_unfinalized_deadline: Option<u64> = None;
        let mut highest_finalized_withdrawals_root = self.genesis_withdrawals_root;
        for anchor in self.anchors.values() {
            if now_secs > anchor.challenge_deadline_secs {
                highest_finalized_withdrawals_root = anchor.claimed_withdrawals_root;
            } else {
                max_unfinalized_deadline = Some(
                    max_unfinalized_deadline
                        .map_or(anchor.challenge_deadline_secs, |cur| {
                            cur.max(anchor.challenge_deadline_secs)
                        }),
                );
            }
        }

        let (challenger_reward, burned_bond, escrowed_bond) =
            if let Some(unlock_after_secs) = max_unfinalized_deadline {
                // Hold the entire slash bond in escrow until all surviving unfinalized ancestors
                // finalize (or an earlier ancestor is slashed, superseding this escrow).
                self.pending_slash_escrow = Some(PendingSlashEscrow {
                    challenger: proof.challenger,
                    total_bond: available_bond,
                    unlock_after_secs,
                });
                (0u64, 0u64, available_bond)
            } else {
                let reward = available_bond / 2;
                let burned = available_bond
                    .checked_sub(reward)
                    .ok_or(SovereignSubnetError::ArithmeticOverflow("burned_bond"))?;
                (reward, burned, 0u64)
            };

        self.sequencer_bond = 0;
        self.halted = true;
        self.slashed_heights.insert(height);
        self.slashed_anchors.insert(recorded_digest);
        self.latest_height = prev_height;
        self.latest_state_root = recorded.prev_state_root;
        self.latest_withdrawals_root = if prev_height == 0 {
            self.genesis_withdrawals_root
        } else {
            self.anchors
                .get(&prev_height)
                .map(|a| a.claimed_withdrawals_root)
                .unwrap_or(self.genesis_withdrawals_root)
        };
        self.last_l1_time_secs = now_secs;

        let frozen_exits = match turnstile {
            Some(vault) => vault.freeze_subnet_exits_with_reverted_root(
                self.subnet_id,
                highest_finalized_withdrawals_root,
                height,
            ),
            None => 0,
        };

        Ok(FraudSlashReceipt {
            subnet_id: self.subnet_id,
            block_height: height,
            slashed_sequencer: self.sequencer,
            challenger: proof.challenger,
            claimed_root: recorded.claimed_new_state_root,
            honest_root,
            claimed_receipts_root: recorded.claimed_receipts_root,
            honest_receipts_root,
            claimed_withdrawals_root: recorded.claimed_withdrawals_root,
            honest_withdrawals_root,
            total_slashed: available_bond,
            challenger_reward,
            burned_bond,
            escrowed_bond,
            frozen_exits,
        })
    }

    /// Release an escrowed fraud-slash reward and promote the highest now-finalized ancestor's
    /// `withdrawals_root` into `turnstile.emergency_escape_roots` strictly after all surviving
    /// unfinalized ancestors pass their challenge deadlines (`HIGH-17`).
    pub fn finalize_slashed_ancestors_and_release_reward(
        &mut self,
        now_secs: u64,
        turnstile: Option<&mut SubnetTurnstileVault>,
    ) -> Result<(VernamAddress, u64, u64), SovereignSubnetError> {
        if !self.halted {
            return Err(SovereignSubnetError::InvalidAnchor(
                "rollup is not halted by fraud".into(),
            ));
        }
        if now_secs < self.last_l1_time_secs {
            return Err(SovereignSubnetError::InvalidAnchor(format!(
                "L1 clock regression: now_secs {now_secs} < last_l1_time_secs {}",
                self.last_l1_time_secs
            )));
        }
        let escrow = self.pending_slash_escrow.ok_or_else(|| {
            SovereignSubnetError::InvalidAnchor("no pending escrowed slash bond to release".into())
        })?;
        if now_secs <= escrow.unlock_after_secs {
            return Err(SovereignSubnetError::ExitNotMature {
                now_secs,
                mature_at_secs: escrow.unlock_after_secs,
            });
        }
        let mut highest_finalized_withdrawals_root = self.genesis_withdrawals_root;
        for anchor in self.anchors.values() {
            if now_secs > anchor.challenge_deadline_secs {
                highest_finalized_withdrawals_root = anchor.claimed_withdrawals_root;
            } else {
                return Err(SovereignSubnetError::ExitNotMature {
                    now_secs,
                    mature_at_secs: anchor.challenge_deadline_secs,
                });
            }
        }
        self.pending_slash_escrow = None;
        self.last_l1_time_secs = now_secs;
        if let Some(vault) = turnstile {
            let prune_from = self.latest_height.saturating_add(1);
            let _ = vault.freeze_subnet_exits_with_reverted_root(
                self.subnet_id,
                highest_finalized_withdrawals_root,
                prune_from,
            );
        }
        let reward = escrow.total_bond / 2;
        let burned = escrow
            .total_bond
            .checked_sub(reward)
            .ok_or(SovereignSubnetError::ArithmeticOverflow("burned_bond"))?;
        Ok((escrow.challenger, reward, burned))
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

        // M-04: Unimplemented ReservedFutureHash suites MUST be rejected until implemented.
        assert!(m_future.validate().is_err());

        // JSON + binary roundtrip for HybridWotsUss + CustomAssetFee + CustomStfAdapter
        let custom_asset = AssetId::from_bytes([0x42; 32]);
        let custom = m_hybrid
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
            committee_root: [0x11; 32],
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
            .with_execution(ExecutionEngine::CustomStfAdapter {
                adapter_id: "turnstile-test-stf".to_owned(),
                max_step_ms: 500,
                max_payload_bytes: 1_024,
                deterministic_hash: [0x22; 32],
            })
            .with_exit_maturity_secs(7_200);
        let custom_asset = AssetId::from_bytes([0x77; 32]);

        let mut vault = SubnetTurnstileVault::new();
        let subnet_id = vault.register_manifest(&manifest).expect("register subnet");
        let mut rollup =
            OptimisticSubnetRollup::from_manifest(&manifest, b"genesis", 50_000).unwrap();

        // Deposit 10_000 VRNM and 5_000 custom_asset
        vault.deposit(subnet_id, AssetId::VRNM, 10_000).unwrap();
        vault.deposit(subnet_id, custom_asset, 5_000).unwrap();

        let mut anchor_height = 1u64;
        let mut next_leaf = 0u32;
        let mut sign_and_anchor_exit =
            |vault: &mut SubnetTurnstileVault,
             rollup: &mut OptimisticSubnetRollup,
             asset: AssetId,
             recip: VernamAddress,
             amt: u64,
             nul: [u8; 32],
             at_secs: u64| {
                let leaf = compute_exit_withdrawal_leaf(subnet_id, asset, recip, amt, &nul);
                let anchor_leaf = next_leaf;
                next_leaf += 1;
                let st_root = compute_stf_state_root(subnet_id, anchor_height, &leaf);
                let anchor = SubnetStateAnchor::sign(
                    &creator_tree,
                    &creator_seed,
                    anchor_leaf,
                    700,
                    subnet_id,
                    manifest.crypto_suite,
                    anchor_height,
                    rollup.latest_state_root(),
                    st_root,
                    [0x00; 32],
                    leaf,
                    [0x01; 32],
                    at_secs,
                    3_600,
                )
                .unwrap();
                anchor_height += 1;
                rollup.submit_anchor(anchor.clone(), at_secs).unwrap();
                vault.record_rollup_anchor(rollup, &anchor, at_secs).unwrap();

                let exit_leaf = next_leaf;
                next_leaf += 1;
                SignedTurnstileExitProof::sign(
                    &creator_tree,
                    &creator_seed,
                    exit_leaf,
                    700,
                    subnet_id,
                    manifest.crypto_suite,
                    asset,
                    recip,
                    amt,
                    nul,
                    leaf,
                    ExitMerkleProof::single_leaf(),
                )
                .unwrap()
            };

        // Compromised subnet tries to mint/withdraw 10_001 VRNM (> 10_000 deposited) -> BLOCKED!
        let over_proof = sign_and_anchor_exit(
            &mut vault,
            &mut rollup,
            AssetId::VRNM,
            attacker,
            10_001,
            [0x01; 32],
            900,
        );
        assert!(matches!(
            vault.request_exit(&over_proof, 1_000),
            Err(SovereignSubnetError::TurnstileOverWithdrawal {
                requested: 10_001,
                available: 10_000,
                ..
            })
        ));

        // Legitimate exit of 6_000 VRNM queued at t=1_000 (matures strictly after t=8_200)
        let ok_proof = sign_and_anchor_exit(
            &mut vault,
            &mut rollup,
            AssetId::VRNM,
            alice,
            6_000,
            [0x11; 32],
            1_000,
        );
        let exit1 = vault.request_exit(&ok_proof, 1_000).expect("queue exit1");
        assert_eq!(exit1.mature_at_secs, 8_200);

        // Nullifier replay MUST be rejected!
        let replay_nul = sign_and_anchor_exit(
            &mut vault,
            &mut rollup,
            AssetId::VRNM,
            attacker,
            1,
            [0x11; 32],
            1_001,
        );
        assert!(matches!(
            vault.request_exit(&replay_nul, 1_001),
            Err(SovereignSubnetError::NullifierAlreadySpent { .. })
        ));

        // Second exit attempting 4_001 VRNM (6_000 pending + 4_001 = 10_001 > 10_000) -> BLOCKED!
        let over_proof2 = sign_and_anchor_exit(
            &mut vault,
            &mut rollup,
            AssetId::VRNM,
            attacker,
            4_001,
            [0x12; 32],
            1_002,
        );
        assert!(matches!(
            vault.request_exit(&over_proof2, 1_002),
            Err(SovereignSubnetError::TurnstileOverWithdrawal {
                requested: 4_001,
                available: 4_000,
                ..
            })
        ));

        // Cross-asset isolation: custom_asset still has full 5_000 available, cannot withdraw 5_001
        let over_custom = sign_and_anchor_exit(
            &mut vault,
            &mut rollup,
            custom_asset,
            attacker,
            5_001,
            [0x13; 32],
            1_003,
        );
        assert!(matches!(
            vault.request_exit(&over_custom, 1_003),
            Err(SovereignSubnetError::TurnstileOverWithdrawal {
                requested: 5_001,
                available: 5_000,
                ..
            })
        ));

        // H-02: Boundary claim at exact t == mature_at_secs (8_200) MUST fail!
        assert!(matches!(
            vault.claim_mature_exit(exit1.exit_id, 8_200),
            Err(SovereignSubnetError::ExitNotMature {
                now_secs: 8_200,
                mature_at_secs: 8_200,
            })
        ));

        // Strictly mature claim at t=8_201 succeeds
        let claimed = vault.claim_mature_exit(exit1.exit_id, 8_201).unwrap();
        assert_eq!(claimed.amount, 6_000);
        assert_eq!(claimed.recipient, alice);

        // Double-claim MUST fail
        assert!(matches!(
            vault.claim_mature_exit(exit1.exit_id, 9_000),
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
            block_timestamp_secs: 1_700_000_000,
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

    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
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
            block_timestamp_secs: 1_700_000_000,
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

    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[test]
    fn test_subprocess_stf_adapter_rejects_timeout_and_oversize_input_and_output() {
        let (sh_digest, _) = compute_binary_sha3_256(Path::new("/bin/sh")).expect("hash /bin/sh");
        let subnet_id = SubnetId::from_bytes([0x99; 32]);
        let base_input = StfInput {
            subnet_id,
            block_height: 1,
            block_timestamp_secs: 1_700_000_000,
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
        let flood_script =
            "i=0; while [ $i -lt 60 ]; do printf 'aaaaaaaaaaaaaaaaaaaa'; i=$((i+1)); done";
        let flood_adapter = SubprocessStfAdapter::new(
            "sh-flood",
            "/bin/sh",
            vec!["-c".to_owned(), flood_script.to_owned()],
            sh_digest,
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
            .with_exit_maturity_secs(1_200);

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
                block_timestamp_secs: 10_000,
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
            out1.withdrawals_root,
            compute_stf_payload_hash(subnet_id, &payload1),
            10_000,
            600,
        )
        .unwrap();
        rollup.submit_anchor(anchor1.clone(), 10_000).unwrap();

        let salt1 = [0xA1; 32];
        let a1_digest = anchor1.verify_signature(4242).unwrap();
        rollup
            .commit_fraud_proof(
                challenger,
                compute_fraud_proof_commitment(challenger, &salt1, &a1_digest),
                10_050,
            )
            .unwrap();
        let false_proof = OptimisticStfFraudProof {
            anchor: anchor1,
            prev_state: genesis_state,
            payload: payload1,
            challenger,
            challenger_salt: salt1,
        };
        assert!(matches!(
            rollup.verify_and_slash_fraud_proof(&false_proof, &stf, 10_100, Some(&mut vault)),
            Err(SovereignSubnetError::FraudProofStateIsHonest)
        ));
        assert_eq!(rollup.sequencer_bond(), 50_000);

        // Block 2: MALICIOUS sequencer posts forged state & withdrawals root (after Block 1
        // has finalized at t > 10_600) and queues a turnstile exit against that forged root!
        let payload2 = 500u64.to_le_bytes().to_vec();
        let forged_root =
            compute_exit_withdrawal_leaf(subnet_id, AssetId::VRNM, user, 15_000, &[0xEE; 32]);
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
            forged_root,
            compute_stf_payload_hash(subnet_id, &payload2),
            10_700,
            600,
        )
        .unwrap();
        rollup.submit_anchor(anchor2.clone(), 10_700).unwrap();

        let exit_proof = SignedTurnstileExitProof::sign(
            &seq_tree,
            &seq_seed,
            2,
            4242,
            subnet_id,
            manifest.crypto_suite,
            AssetId::VRNM,
            user,
            15_000,
            [0xEE; 32],
            forged_root,
            ExitMerkleProof::single_leaf(),
        )
        .unwrap();
        let pending_exit = vault
            .request_exit_with_rollup(&exit_proof, &rollup, 10_705)
            .unwrap();

        // 1-of-N challenger commits then reveals OptimisticStfFraudProof within challenge window
        let salt2 = [0xA2; 32];
        let a2_digest = anchor2.verify_signature(4242).unwrap();
        rollup
            .commit_fraud_proof(
                challenger,
                compute_fraud_proof_commitment(challenger, &salt2, &a2_digest),
                10_750,
            )
            .unwrap();
        let fraud_proof = OptimisticStfFraudProof {
            anchor: anchor2,
            prev_state: out1.new_state.clone(),
            payload: payload2.clone(),
            challenger,
            challenger_salt: salt2,
        };
        let slash = rollup
            .verify_and_slash_fraud_proof(&fraud_proof, &stf, 10_800, Some(&mut vault))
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

    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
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
            .with_exit_maturity_secs(600);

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
            [0x00; 32],
            compute_stf_payload_hash(subnet_id, &payload),
            1_000,
            300,
        )
        .unwrap();
        rollup.submit_anchor(bad_anchor.clone(), 1_000).unwrap();

        let salt = [0xB1; 32];
        let bad_digest = bad_anchor.verify_signature(7777).unwrap();
        rollup
            .commit_fraud_proof(
                challenger,
                compute_fraud_proof_commitment(challenger, &salt, &bad_digest),
                1_050,
            )
            .unwrap();

        // 1. Expired challenge window (1_301 > 1_300) MUST be rejected
        let proof = OptimisticStfFraudProof {
            anchor: bad_anchor.clone(),
            prev_state: genesis.clone(),
            payload: payload.clone(),
            challenger,
            challenger_salt: salt,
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
        let (v0_seed, v0_tree, v0) = make_keypair(35);
        let (v1_seed, v1_tree, v1) = make_keypair(55);
        let (v2_seed, v2_tree, v2) = make_keypair(56);
        let (_v3_seed, _v3_tree, v3) = make_keypair(57);
        let (_s2, _t2, user) = make_keypair(36);
        let committee = vec![v0, v1, v2, v3];

        // L2OptimisticRollup with exit_maturity_secs <= challenge_window_secs MUST fail validation (H-02)
        let bad_maturity = SubnetPreset::AiAgentSwarm
            .build_manifest("BadWindow", 101, v0, 0)
            .with_consensus(ConsensusProfile::L2OptimisticRollup {
                challenge_window_secs: 3_600,
                sequencer: v0,
            })
            .with_exit_maturity_secs(3_600);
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

        // Two BFT subnets sharing one L1 turnstile vault are 100% isolated per (SubnetId, AssetId)
        let committee_root = compute_bft_committee_root(&committee).unwrap();
        let m_a = SubnetPreset::MinimalCash
            .build_manifest("SubnetA", 201, v0, 1)
            .with_consensus(ConsensusProfile::FederatedBft {
                committee_size: 4,
                quorum: 3,
                committee_root,
            });
        let m_b = SubnetPreset::ComputeMarket
            .build_manifest("SubnetB", 202, v0, 2)
            .with_bft_committee(&committee)
            .unwrap();
        let mut vault = SubnetTurnstileVault::new();
        // C-02: BFT manifests cannot collapse to single-key register_manifest!
        assert!(vault.register_manifest(&m_a).is_err());
        let sid_a = vault.register_bft_manifest(&m_a, committee.clone()).unwrap();
        let sid_b = vault.register_bft_manifest(&m_b, committee).unwrap();
        assert_ne!(sid_a, sid_b);

        vault.deposit(sid_a, AssetId::VRNM, 50_000).unwrap();
        vault.deposit(sid_b, AssetId::VRNM, 100).unwrap();

        // Compromised SubnetB (even with 3-of-4 BFT quorum) cannot touch SubnetA's 50_000 VRNM
        let leaf_b = compute_exit_withdrawal_leaf(sid_b, AssetId::VRNM, user, 101, &[0x01; 32]);
        let bad_b = SignedTurnstileExitProof::sign_bft_quorum(
            &[
                (&v0_tree, &v0_seed, 0, None),
                (&v1_tree, &v1_seed, 0, None),
                (&v2_tree, &v2_seed, 0, None),
            ],
            202,
            sid_b,
            m_b.crypto_suite,
            AssetId::VRNM,
            user,
            101,
            [0x01; 32],
            leaf_b,
            ExitMerkleProof::single_leaf(),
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
        let leaf_a = compute_exit_withdrawal_leaf(sid_a, AssetId::VRNM, user, 50_000, &[0x01; 32]);
        let ok_a = SignedTurnstileExitProof::sign_bft_quorum(
            &[
                (&v0_tree, &v0_seed, 1, None),
                (&v1_tree, &v1_seed, 1, None),
                (&v2_tree, &v2_seed, 1, None),
            ],
            201,
            sid_a,
            m_a.crypto_suite,
            AssetId::VRNM,
            user,
            50_000,
            [0x01; 32],
            leaf_a,
            ExitMerkleProof::single_leaf(),
        )
        .unwrap();
        let ex_a = vault
            .request_exit(&ok_a, 500)
            .expect("SubnetA can exit its own deposit with independent nullifier namespace");
        let rec_a = vault
            .claim_mature_exit(ex_a.exit_id, 500 + m_a.exit_maturity_secs + 1)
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
            .with_exit_maturity_secs(1_200);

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
                block_timestamp_secs: 10_000,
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
            out1.withdrawals_root,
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
            out1.withdrawals_root,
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
            [0x00; 32],
            compute_stf_payload_hash(sid, &p2),
            10_050,
            600,
        )
        .unwrap();
        rollup.submit_anchor(a2.clone(), 10_050).unwrap();

        let salt1 = [0xC1; 32];
        let a1_digest = a1.verify_signature(8888).unwrap();
        rollup
            .commit_fraud_proof(
                challenger,
                compute_fraud_proof_commitment(challenger, &salt1, &a1_digest),
                10_080,
            )
            .unwrap();
        let fp1 = OptimisticStfFraudProof {
            anchor: a1,
            prev_state: genesis.clone(),
            payload: p1.clone(),
            challenger,
            challenger_salt: salt1,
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
        let salt2 = [0xC2; 32];
        let a2_digest = a2.verify_signature(8888).unwrap();
        rollup
            .commit_fraud_proof(
                challenger,
                compute_fraud_proof_commitment(challenger, &salt2, &a2_digest),
                10_105,
            )
            .unwrap();
        let fp2 = OptimisticStfFraudProof {
            anchor: a2,
            prev_state: out1.new_state.clone(),
            payload: p2,
            challenger,
            challenger_salt: salt2,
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
            [0x00; 32],
            compute_stf_payload_hash(sid, &p1),
            10_120,
            600,
        )
        .unwrap();
        assert!(rollup.submit_anchor(second_a1, 10_120).is_err());
    }

    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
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
            120,
            200_000,
            4_096,
        )
        .unwrap();
        let big_payload = vec![0x5A; 100_000]; // hex-encodes to > 200 KiB JSON (> 64 KiB pipe buffer!)
        let big_input = StfInput {
            subnet_id,
            block_height: 1,
            block_timestamp_secs: 1_700_000_000,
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
            120,
            1_024,
            1_024,
        )
        .unwrap();
        let small_input = StfInput {
            subnet_id,
            block_height: 1,
            block_timestamp_secs: 1_700_000_000,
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
        let (v0_seed, v0_tree, v0) = make_keypair(42);
        let (v1_seed, v1_tree, v1) = make_keypair(58);
        let (v2_seed, v2_tree, v2) = make_keypair(59);
        let (_v3_seed, _v3_tree, v3) = make_keypair(60);
        let (atk_seed, atk_tree, attacker) = make_keypair(43);

        let committee = vec![v0, v1, v2, v3];
        let manifest = SubnetPreset::MinimalCash
            .build_manifest("AuthExit", 909, v0, 1)
            .with_consensus(ConsensusProfile::FederatedBft {
                committee_size: 4,
                quorum: 3,
                committee_root: compute_bft_committee_root(&committee).unwrap(),
            })
            .with_exit_maturity_secs(300);
        let mut vault = SubnetTurnstileVault::new();
        let sid = vault
            .register_bft_manifest(&manifest, committee)
            .unwrap();
        vault.deposit(sid, AssetId::VRNM, 5_000).unwrap();

        // Attacker-signed single-key exit proof MUST be rejected
        let leaf_atk = compute_exit_withdrawal_leaf(sid, AssetId::VRNM, attacker, 1_000, &[0x77; 32]);
        let forged = SignedTurnstileExitProof::sign_bft_quorum(
            &[(&atk_tree, &atk_seed, 0, None)],
            909,
            sid,
            manifest.crypto_suite,
            AssetId::VRNM,
            attacker,
            1_000,
            [0x77; 32],
            leaf_atk,
            ExitMerkleProof::single_leaf(),
        )
        .unwrap();
        assert!(matches!(
            vault.request_exit(&forged, 1_000),
            Err(SovereignSubnetError::InvalidSignature(_))
        ));

        // Valid 3-of-4 BFT exit advances vault monotonic clock to 1_000
        let leaf_ok = compute_exit_withdrawal_leaf(sid, AssetId::VRNM, v0, 1_000, &[0x78; 32]);
        let ok = SignedTurnstileExitProof::sign_bft_quorum(
            &[
                (&v0_tree, &v0_seed, 0, None),
                (&v1_tree, &v1_seed, 0, None),
                (&v2_tree, &v2_seed, 0, None),
            ],
            909,
            sid,
            manifest.crypto_suite,
            AssetId::VRNM,
            v0,
            1_000,
            [0x78; 32],
            leaf_ok,
            ExitMerkleProof::single_leaf(),
        )
        .unwrap();
        vault.request_exit(&ok, 1_000).unwrap();

        // Backdated now_secs=500 (< 1_000) MUST be rejected
        let leaf_back = compute_exit_withdrawal_leaf(sid, AssetId::VRNM, v0, 1_000, &[0x79; 32]);
        let backdated = SignedTurnstileExitProof::sign_bft_quorum(
            &[
                (&v0_tree, &v0_seed, 1, None),
                (&v1_tree, &v1_seed, 1, None),
                (&v2_tree, &v2_seed, 1, None),
            ],
            909,
            sid,
            manifest.crypto_suite,
            AssetId::VRNM,
            v0,
            1_000,
            [0x79; 32],
            leaf_back,
            ExitMerkleProof::single_leaf(),
        )
        .unwrap();
        assert!(matches!(
            vault.request_exit(&backdated, 500),
            Err(SovereignSubnetError::ContainmentViolation(_))
        ));
    }

    #[test]
    fn test_r14_c01_oversized_or_unexecutable_anchored_payload_slashes_sequencer() {
        let (seq_seed, seq_tree, sequencer) = make_keypair(70);
        let (_ch_seed, _ch_tree, challenger) = make_keypair(71);

        let stf = ClosureStfAdapter::new(
            "strict-64b-stf",
            [0x77; 32],
            64,
            |inp: &StfInput| -> Result<(Vec<u8>, [u8; 32]), SovereignSubnetError> {
                if inp.payload.len() != 8 {
                    return Err(SovereignSubnetError::StfExecutionFailed(
                        "malformed payload length".into(),
                    ));
                }
                Ok((inp.payload.clone(), [0x42; 32]))
            },
        )
        .unwrap();

        let manifest = SubnetPreset::AiAgentSwarm
            .build_manifest("C01Rollup", 4343, sequencer, 0)
            .with_consensus(ConsensusProfile::L2OptimisticRollup {
                challenge_window_secs: 600,
                sequencer,
            })
            .with_execution(ExecutionEngine::CustomStfAdapter {
                adapter_id: stf.adapter_id().to_owned(),
                max_step_ms: 500,
                max_payload_bytes: 64,
                deterministic_hash: stf.deterministic_hash(),
            })
            .with_exit_maturity_secs(1_200);

        let genesis = b"g0".to_vec();
        let mut rollup =
            OptimisticSubnetRollup::from_manifest(&manifest, &genesis, 40_000).unwrap();
        let sid = rollup.subnet_id();
        let mut vault = SubnetTurnstileVault::new();
        vault.register_manifest(&manifest).unwrap();
        vault.deposit(sid, AssetId::VRNM, 10_000).unwrap();

        // Malicious sequencer commits an OVERSIZED 128-byte payload (> 64-byte cap) with a forged root!
        let oversized_payload = vec![0xAB; 128];
        let bad_anchor = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            0,
            4343,
            sid,
            manifest.crypto_suite,
            1,
            rollup.latest_state_root(),
            [0xDE; 32],
            [0xAD; 32],
            [0x00; 32],
            compute_stf_payload_hash(sid, &oversized_payload),
            1_000,
            600,
        )
        .unwrap();
        rollup.submit_anchor(bad_anchor.clone(), 1_000).unwrap();

        let salt = [0x99; 32];
        let digest = bad_anchor.verify_signature(4343).unwrap();
        rollup
            .commit_fraud_proof(
                challenger,
                compute_fraud_proof_commitment(challenger, &salt, &digest),
                1_010,
            )
            .unwrap();
        let fp = OptimisticStfFraudProof {
            anchor: bad_anchor,
            prev_state: genesis,
            payload: oversized_payload,
            challenger,
            challenger_salt: salt,
        };
        // C-01: Must NOT abort with StfPayloadTooLarge; MUST SLASH 100% of sequencer bond & halt!
        let slash = rollup
            .verify_and_slash_fraud_proof(&fp, &stf, 1_020, Some(&mut vault))
            .expect("oversized anchored payload must slash malicious sequencer");
        assert_eq!(slash.total_slashed, 40_000);
        assert_eq!(rollup.sequencer_bond(), 0);
        assert!(rollup.is_halted());
        assert_eq!(rollup.latest_height(), 0);
    }

    #[test]
    fn test_r14_c02_l04_l05_m04_turnstile_root_pin_bft_quorum_hybrid_uss_commit_reveal_and_escape() {
        use vernam_rs::uss_it::{UssParams, UssSigningSlot};

        let (seq_seed, seq_tree, sequencer) = make_keypair(72);
        let (_ch_seed, _ch_tree, challenger) = make_keypair(73);
        let (_fr_seed, _fr_tree, frontrunner) = make_keypair(74);
        let (_u_seed, _u_tree, alice) = make_keypair(75);

        // 1. M-04: HybridWotsUss subnet rejects OTS-only anchor and OTS-only exit; accepts dual WOTS+ + IT-USS.
        let stf = ClosureStfAdapter::new(
            "hybrid-stf",
            [0x81; 32],
            1_024,
            |inp: &StfInput| Ok((inp.payload.clone(), [0x55; 32])),
        )
        .unwrap();
        let hybrid_manifest = SubnetPreset::AiAgentSwarm
            .build_manifest("HybridRollup", 4545, sequencer, 1)
            .with_crypto_suite(CryptoSuiteId::HybridWotsUss)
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
            .with_exit_maturity_secs(1_200);

        let genesis = b"honest-genesis".to_vec();
        let mut rollup =
            OptimisticSubnetRollup::from_manifest(&hybrid_manifest, &genesis, 30_000).unwrap();
        let sid = rollup.subnet_id();
        let mut vault = SubnetTurnstileVault::new();
        vault.register_manifest(&hybrid_manifest).unwrap();
        vault.deposit(sid, AssetId::VRNM, 10_000).unwrap();

        // Fabricated unanchored root MUST fail C-02 check even with valid sequencer WOTS+ sig
        let alice_leaf =
            compute_exit_withdrawal_leaf(sid, AssetId::VRNM, alice, 4_000, &[0x10; 32]);
        let unanchored_exit = SignedTurnstileExitProof::sign(
            &seq_tree,
            &seq_seed,
            0,
            4545,
            sid,
            CryptoSuiteId::HybridWotsUss,
            AssetId::VRNM,
            alice,
            4_000,
            [0x10; 32],
            alice_leaf,
            ExitMerkleProof::single_leaf(),
        )
        .unwrap();
        assert!(matches!(
            vault.request_exit(&unanchored_exit, 1_000),
            Err(SovereignSubnetError::InvalidAnchor(_))
        ));

        // Provision single-use IT-USS key slot for sequencer
        let uss_params = UssParams::new(4, 1).unwrap();
        let uss_slot = UssSigningSlot::generate(1, uss_params).unwrap();
        let verifier_share = uss_slot.derive_verifier_share(0).unwrap();
        rollup
            .register_uss_verifier_share(sequencer, 1, verifier_share.clone())
            .unwrap();
        vault
            .register_uss_verifier_share(sequencer, 1, verifier_share)
            .unwrap();

        // Anchor without UssSignature MUST be rejected on HybridWotsUss subnet (M-04)!
        let bad_payload = b"bad-block".to_vec();
        let anchor_no_uss = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            1,
            4545,
            sid,
            CryptoSuiteId::HybridWotsUss,
            1,
            rollup.latest_state_root(),
            alice_leaf,
            [0x99; 32],
            alice_leaf,
            compute_stf_payload_hash(sid, &bad_payload),
            1_000,
            600,
        )
        .unwrap();
        assert!(matches!(
            rollup.submit_anchor(anchor_no_uss.clone(), 1_000),
            Err(SovereignSubnetError::InvalidSignature(_))
        ));

        // Attach genuine single-use IT-USS signature -> submit_anchor succeeds!
        let a_digest = anchor_no_uss.verify_signature(4545).unwrap();
        let uss_msg = UssMessageLimbs::pack_bytes_injective(&a_digest).unwrap();
        let uss_sig = uss_slot.sign_and_consume(&uss_msg);
        let anchor_hybrid = anchor_no_uss.with_uss_signature(uss_sig);
        rollup.submit_anchor(anchor_hybrid.clone(), 1_000).unwrap();

        // L-04: Mempool front-runner copying (prev_state, payload, salt) with substituted
        // challenger address MUST be rejected!
        let salt = [0x33; 32];
        rollup
            .commit_fraud_proof(
                challenger,
                compute_fraud_proof_commitment(challenger, &salt, &a_digest),
                1_050,
            )
            .unwrap();
        let frontrun_fp = OptimisticStfFraudProof {
            anchor: anchor_hybrid.clone(),
            prev_state: genesis.clone(),
            payload: bad_payload.clone(),
            challenger: frontrunner,
            challenger_salt: salt,
        };
        assert!(matches!(
            rollup.verify_and_slash_fraud_proof(&frontrun_fp, &stf, 1_100, Some(&mut vault)),
            Err(SovereignSubnetError::InvalidAnchor(_))
        ));

        // Legitimate challenger reveals and slashes sequencer; vault pins reverted honest genesis root!
        let honest_fp = OptimisticStfFraudProof {
            anchor: anchor_hybrid,
            prev_state: genesis,
            payload: bad_payload,
            challenger,
            challenger_salt: salt,
        };
        rollup
            .verify_and_slash_fraud_proof(&honest_fp, &stf, 1_100, Some(&mut vault))
            .unwrap();

        // L-05: Emergency escape hatch lets honest user recover funds from reverted honest root
        // (here test a 1-leaf escape against a reverted honest root matching alice_leaf).
        vault.freeze_subnet_exits_with_reverted_root(sid, alice_leaf, 1);
        let escape_rcpt = vault
            .emergency_withdraw_from_reverted_root(
                sid,
                AssetId::VRNM,
                alice,
                4_000,
                [0x10; 32],
                &ExitMerkleProof::single_leaf(),
            )
            .expect("L-05 emergency escape hatch must allow honest user recovery");
        assert_eq!(escape_rcpt.amount, 4_000);
        assert_eq!(escape_rcpt.recipient, alice);
        // Double emergency withdraw with same nullifier MUST fail!
        assert!(matches!(
            vault.emergency_withdraw_from_reverted_root(
                sid,
                AssetId::VRNM,
                alice,
                4_000,
                [0x10; 32],
                &ExitMerkleProof::single_leaf(),
            ),
            Err(SovereignSubnetError::NullifierAlreadySpent { .. })
        ));
        vault.verify_containment_invariant().unwrap();
    }

    #[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
    #[test]
    fn test_r14_h03_subprocess_binds_args_into_deterministic_hash_and_forbids_external_script_paths()
    {
        let (sh_digest, _) = compute_binary_sha3_256(Path::new("/bin/sh")).expect("hash /bin/sh");
        // External file path in args MUST be rejected (unhashed script protection, H-03)
        assert!(SubprocessStfAdapter::new(
            "ext-script",
            "/bin/sh",
            vec!["/etc/hosts".to_owned()],
            sh_digest,
            500,
            1_024,
            1_024,
        )
        .is_err());

        // Different inline args MUST produce strictly different deterministic_hash values (H-03)
        let a1 = SubprocessStfAdapter::new(
            "sh-arg-bind",
            "/bin/sh",
            vec!["-c".to_owned(), "echo one".to_owned()],
            sh_digest,
            500,
            1_024,
            1_024,
        )
        .unwrap();
        let a2 = SubprocessStfAdapter::new(
            "sh-arg-bind",
            "/bin/sh",
            vec!["-c".to_owned(), "echo two".to_owned()],
            sh_digest,
            500,
            1_024,
            1_024,
        )
        .unwrap();
        assert_ne!(a1.deterministic_hash(), a2.deterministic_hash());
    }

    #[test]
    fn test_r15_crit3_crit4_high17_high18_med12_low7_full_adversarial_suite() {
        use vernam_rs::uss_it::{UssParams, UssSigningSlot};

        let (seq_seed, seq_tree, sequencer) = make_keypair(80);
        let (_c1s, _c1t, colluder) = make_keypair(81);
        let (_c2s, _c2t, honest_challenger) = make_keypair(82);
        let (_as, _at, alice) = make_keypair(83);
        let (_bs, _bt, bob) = make_keypair(84);

        let sid_placeholder = SubnetId::from_bytes([0u8; 32]);
        let _ = sid_placeholder;

        // Build an honest STF that commits BOTH VRNM-STF-STATE-V1 state roots AND
        // VRNM-L2-WITHDRAWAL-LEAF-V1 withdrawals roots from state bytes (concatenated 32-byte leaves).
        let stf = ClosureStfAdapter::new(
            "e2e-withdrawals-stf",
            [0x91; 32],
            4_096,
            |inp: &StfInput| -> Result<(Vec<u8>, [u8; 32]), SovereignSubnetError> {
                if inp.payload.len() % 32 != 0 {
                    return Err(SovereignSubnetError::StfExecutionFailed(
                        "payload must be concatenated 32-byte withdrawal leaves".into(),
                    ));
                }
                let mut next = inp.prev_state.clone();
                next.extend_from_slice(&inp.payload);
                let mut h = Sha3_256::new();
                h.update(b"E2E_RCPT");
                h.update(&next);
                Ok((next, h.finalize()))
            },
        )
        .unwrap()
        .with_withdrawals_root_fn(|_inp, new_state| {
            let mut leaves = Vec::with_capacity(new_state.len() / 32);
            for chunk in new_state.chunks_exact(32) {
                let mut l = [0u8; 32];
                l.copy_from_slice(chunk);
                leaves.push(l);
            }
            compute_withdrawals_merkle_root(&leaves)
        });

        let manifest = SubnetPreset::AiAgentSwarm
            .build_manifest("R15HardenedRollup", 9001, sequencer, 7)
            .with_consensus(ConsensusProfile::L2OptimisticRollup {
                challenge_window_secs: 600,
                sequencer,
            })
            .with_execution(ExecutionEngine::CustomStfAdapter {
                adapter_id: stf.adapter_id().to_owned(),
                max_step_ms: 500,
                max_payload_bytes: 4_096,
                deterministic_hash: stf.deterministic_hash(),
            })
            .with_exit_maturity_secs(1_200);

        let genesis = Vec::new();
        let mut rollup =
            OptimisticSubnetRollup::from_manifest(&manifest, &genesis, 100_000).unwrap();
        let sid = rollup.subnet_id();
        let mut vault = SubnetTurnstileVault::new();
        vault.register_manifest(&manifest).unwrap();
        vault.deposit(sid, AssetId::VRNM, 50_000).unwrap();

        // LOW-7: register_uss_verifier_share rejects slot_id mismatch and duplicate overwrite!
        let uss_params = UssParams::new(4, 1).unwrap();
        let uss_slot = UssSigningSlot::generate(42, uss_params).unwrap();
        let uss_share = uss_slot.derive_verifier_share(0).unwrap();
        assert!(vault.register_uss_verifier_share(sequencer, 99, uss_share.clone()).is_err());
        assert!(rollup.register_uss_verifier_share(sequencer, 99, uss_share.clone()).is_err());
        vault.register_uss_verifier_share(sequencer, 42, uss_share.clone()).unwrap();
        assert!(vault.register_uss_verifier_share(sequencer, 42, uss_share.clone()).is_err());
        rollup.register_uss_verifier_share(sequencer, 42, uss_share.clone()).unwrap();
        assert!(rollup.register_uss_verifier_share(sequencer, 42, uss_share).is_err());

        // CRIT-3: Offline/off-rollup backdated anchor (submitted_at_secs=0) MUST be rejected!
        let alice_leaf = compute_exit_withdrawal_leaf(sid, AssetId::VRNM, alice, 10_000, &[0x11; 32]);
        let bob_leaf = compute_exit_withdrawal_leaf(sid, AssetId::VRNM, bob, 15_000, &[0x22; 32]);
        let offline_anchor = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            0,
            9001,
            sid,
            manifest.crypto_suite,
            1,
            rollup.latest_state_root(),
            [0xAA; 32],
            [0xBB; 32],
            alice_leaf,
            [0xCC; 32],
            0,
            600,
        )
        .unwrap();
        assert!(matches!(
            vault.record_rollup_anchor(&rollup, &offline_anchor, 1_000),
            Err(SovereignSubnetError::InvalidAnchor(_))
        ));

        // CRIT-4: Block 1 honestly executes BOTH Alice and Bob withdrawal leaves into state + withdrawals_root!
        let mut payload1 = Vec::with_capacity(64);
        payload1.extend_from_slice(&alice_leaf);
        payload1.extend_from_slice(&bob_leaf);
        let out1 = stf
            .execute_step(&StfInput {
                subnet_id: sid,
                block_height: 1,
                block_timestamp_secs: 1_000,
                prev_state_root: rollup.latest_state_root(),
                prev_state: genesis.clone(),
                payload: payload1.clone(),
            })
            .unwrap();
        let (expected_wroot1, alice_proof) = build_exit_merkle_proof(&[alice_leaf, bob_leaf], 0).unwrap();
        let (_, bob_proof) = build_exit_merkle_proof(&[alice_leaf, bob_leaf], 1).unwrap();
        assert_eq!(out1.withdrawals_root, expected_wroot1);
        assert_ne!(out1.new_state_root, out1.withdrawals_root);

        let anchor1 = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            1,
            9001,
            sid,
            manifest.crypto_suite,
            1,
            rollup.latest_state_root(),
            out1.new_state_root,
            out1.receipts_root,
            out1.withdrawals_root,
            compute_stf_payload_hash(sid, &payload1),
            1_000,
            600,
        )
        .unwrap();
        rollup.submit_anchor(anchor1.clone(), 1_000).unwrap();
        vault.record_rollup_anchor(&rollup, &anchor1, 1_000).unwrap();
        // CRIT-3: Replaying exact same anchor/leaf on record_rollup_anchor MUST fail!
        assert!(vault.record_rollup_anchor(&rollup, &anchor1, 1_001).is_err());

        // Honest Alice exit succeeds end-to-end against Block 1's withdrawals_root!
        let alice_exit_proof = SignedTurnstileExitProof::sign(
            &seq_tree,
            &seq_seed,
            2,
            9001,
            sid,
            manifest.crypto_suite,
            AssetId::VRNM,
            alice,
            10_000,
            [0x11; 32],
            out1.withdrawals_root,
            alice_proof.clone(),
        )
        .unwrap();
        let alice_pending = vault.request_exit(&alice_exit_proof, 1_010).unwrap();
        // Alice claims after maturity (1_010 + 1_200 = 2_210 -> claim at 2_211)
        let alice_claim = vault.claim_mature_exit(alice_pending.exit_id, 2_211).unwrap();
        assert_eq!(alice_claim.amount, 10_000);
        assert_eq!(alice_claim.recipient, alice);

        // Bob queues an in-flight exit from finalized Block 1 at t = 2_250 (not yet mature until 3_450)
        let bob_exit_proof = SignedTurnstileExitProof::sign(
            &seq_tree,
            &seq_seed,
            3,
            9001,
            sid,
            manifest.crypto_suite,
            AssetId::VRNM,
            bob,
            15_000,
            [0x22; 32],
            out1.withdrawals_root,
            bob_proof.clone(),
        )
        .unwrap();
        let bob_pending = vault.request_exit(&bob_exit_proof, 2_250).unwrap();

        // HIGH-17: Malicious sequencer posts fraudulent Block 2 (t=2_300, deadline 2_900) with a
        // forged withdrawals_root stealing 30_000 VRNM, chains fraudulent Block 3 (t=2_350), and
        // self-slashes Block 3 via colluder at t=2_400 while Block 2 is still unfinalized!
        let theft_leaf = compute_exit_withdrawal_leaf(sid, AssetId::VRNM, colluder, 30_000, &[0x99; 32]);
        let p2 = vec![0x42; 32];
        let anchor2 = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            4,
            9001,
            sid,
            manifest.crypto_suite,
            2,
            rollup.latest_state_root(),
            [0xDE; 32],
            [0xAD; 32],
            theft_leaf,
            compute_stf_payload_hash(sid, &p2),
            2_300,
            600,
        )
        .unwrap();
        rollup.submit_anchor(anchor2.clone(), 2_300).unwrap();

        let p3 = vec![0x43; 32];
        let anchor3 = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            5,
            9001,
            sid,
            manifest.crypto_suite,
            3,
            rollup.latest_state_root(),
            [0xEE; 32],
            [0xFF; 32],
            theft_leaf,
            compute_stf_payload_hash(sid, &p3),
            2_350,
            600,
        )
        .unwrap();
        rollup.submit_anchor(anchor3.clone(), 2_350).unwrap();

        // MED-12: Same-timestamp commit-and-reveal MUST be rejected!
        let salt3 = [0xD3; 32];
        let a3_digest = anchor3.verify_signature(9001).unwrap();
        rollup
            .commit_fraud_proof(
                colluder,
                compute_fraud_proof_commitment(colluder, &salt3, &a3_digest),
                2_390,
            )
            .unwrap();
        // Wait: to challenge Block 3, colluder needs a valid prev_state hashing to Block 2's
        // claimed_new_state_root (so let's make Block 2 have an honest state_root but forged withdrawals_root!)
        // Re-test MED-12 directly against Block 2 with honest_challenger:
        let salt2 = [0xD2; 32];
        let a2_digest = anchor2.verify_signature(9001).unwrap();
        rollup
            .commit_fraud_proof(
                honest_challenger,
                compute_fraud_proof_commitment(honest_challenger, &salt2, &a2_digest),
                2_395,
            )
            .unwrap();
        let fp2 = OptimisticStfFraudProof {
            anchor: anchor2.clone(),
            prev_state: out1.new_state.clone(),
            payload: p2.clone(),
            challenger: honest_challenger,
            challenger_salt: salt2,
        };
        // Reveal at exact commit timestamp 2_395 (< 2_395 + MIN_FRAUD_COMMIT_DELAY_SECS) MUST FAIL!
        assert!(matches!(
            rollup.verify_and_slash_fraud_proof(&fp2, &stf, 2_395, Some(&mut vault)),
            Err(SovereignSubnetError::InvalidAnchor(_))
        ));

        // Now test HIGH-17 self-slashing on a fresh rollup where Block 2 has honest state_root
        // (so Block 3 has a known prev_state) but FORGED withdrawals_root!
        let mut rollup_h17 =
            OptimisticSubnetRollup::from_manifest(&manifest, &genesis, 100_000).unwrap();
        let mut vault_h17 = SubnetTurnstileVault::new();
        vault_h17.register_manifest(&manifest).unwrap();
        vault_h17.deposit(sid, AssetId::VRNM, 50_000).unwrap();
        rollup_h17.submit_anchor(anchor1.clone(), 1_000).unwrap();

        let out2_honest = stf
            .execute_step(&StfInput {
                subnet_id: sid,
                block_height: 2,
                block_timestamp_secs: 2_300,
                prev_state_root: rollup_h17.latest_state_root(),
                prev_state: out1.new_state.clone(),
                payload: p2.clone(),
            })
            .unwrap();
        // Block 2 lies about claimed_withdrawals_root (forging theft_leaf!)
        let bad_a2 = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            6,
            9001,
            sid,
            manifest.crypto_suite,
            2,
            rollup_h17.latest_state_root(),
            out2_honest.new_state_root,
            out2_honest.receipts_root,
            theft_leaf,
            compute_stf_payload_hash(sid, &p2),
            2_300,
            600,
        )
        .unwrap();
        rollup_h17.submit_anchor(bad_a2.clone(), 2_300).unwrap();

        // Block 3 builds on Block 2 and intentionally lies so colluder can self-slash Block 3!
        let bad_a3 = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            7,
            9001,
            sid,
            manifest.crypto_suite,
            3,
            rollup_h17.latest_state_root(),
            [0xFE; 32],
            [0xFE; 32],
            theft_leaf,
            compute_stf_payload_hash(sid, &p3),
            2_350,
            600,
        )
        .unwrap();
        rollup_h17.submit_anchor(bad_a3.clone(), 2_350).unwrap();

        let bad_a3_digest = bad_a3.verify_signature(9001).unwrap();
        let salt_col = [0xC3; 32];
        rollup_h17
            .commit_fraud_proof(
                colluder,
                compute_fraud_proof_commitment(colluder, &salt_col, &bad_a3_digest),
                2_360,
            )
            .unwrap();
        let fp3_self = OptimisticStfFraudProof {
            anchor: bad_a3,
            prev_state: out2_honest.new_state.clone(),
            payload: p3,
            challenger: colluder,
            challenger_salt: salt_col,
        };
        let self_slash = rollup_h17
            .verify_and_slash_fraud_proof(&fp3_self, &stf, 2_400, Some(&mut vault_h17))
            .unwrap();
        // HIGH-17: Colluder gets ZERO immediate reward; 100% of bond is held in escrow because
        // Block 2 is still unfinalized (deadline 2_900 >= 2_400)!
        assert_eq!(self_slash.challenger_reward, 0);
        assert_eq!(self_slash.escrowed_bond, 100_000);
        assert_eq!(rollup_h17.escrowed_slash_bond(), 100_000);
        // HIGH-17: emergency_escape_root MUST be finalized Block 1 (out1.withdrawals_root),
        // NEVER unfinalized fraudulent Block 2's theft_leaf!
        assert_eq!(
            vault_h17.emergency_escape_root(sid),
            Some(out1.withdrawals_root)
        );
        assert!(vault_h17
            .emergency_withdraw_from_reverted_root(
                sid,
                AssetId::VRNM,
                colluder,
                30_000,
                [0x99; 32],
                &ExitMerkleProof::single_leaf(),
            )
            .is_err());

        // Honest challenger now slashes fraudulent Block 2 and reclaims 100% of the escrowed bond!
        let bad_a2_digest = bad_a2.verify_signature(9001).unwrap();
        let salt_hon = [0xC2; 32];
        rollup_h17
            .commit_fraud_proof(
                honest_challenger,
                compute_fraud_proof_commitment(honest_challenger, &salt_hon, &bad_a2_digest),
                2_410,
            )
            .unwrap();
        let fp2_hon = OptimisticStfFraudProof {
            anchor: bad_a2,
            prev_state: out1.new_state.clone(),
            payload: p2,
            challenger: honest_challenger,
            challenger_salt: salt_hon,
        };
        let hon_slash = rollup_h17
            .verify_and_slash_fraud_proof(&fp2_hon, &stf, 2_420, Some(&mut vault_h17))
            .unwrap();
        assert_eq!(hon_slash.challenger_reward, 50_000);
        assert_eq!(hon_slash.burned_bond, 50_000);
        assert_eq!(hon_slash.escrowed_bond, 0);
        assert_eq!(rollup_h17.escrowed_slash_bond(), 0);

        // Now slash Block 2 on the primary `rollup` + `vault` (at t=2_400 >= 2_395 + 5) to verify
        // HIGH-18 + CRIT-4: Bob's frozen in-flight exit nullifier is released and Bob recovers 15_000
        // via emergency_withdraw_from_reverted_root, while Alice's already-claimed nullifier stays spent!
        let slash2 = rollup
            .verify_and_slash_fraud_proof(&fp2, &stf, 2_400, Some(&mut vault))
            .unwrap();
        assert_eq!(slash2.frozen_exits, 1);
        assert_eq!(vault.emergency_escape_root(sid), Some(out1.withdrawals_root));
        assert!(matches!(
            vault.claim_mature_exit(bob_pending.exit_id, 5_000),
            Err(SovereignSubnetError::ExitFrozenByFraud(_))
        ));
        // HIGH-18 + CRIT-4: Honest Bob recovers his 15_000 VRNM via emergency escape hatch!
        let bob_escape = vault
            .emergency_withdraw_from_reverted_root(
                sid,
                AssetId::VRNM,
                bob,
                15_000,
                [0x22; 32],
                &bob_proof,
            )
            .expect("HIGH-18 + CRIT-4: frozen in-flight exit user must recover via emergency escape");
        assert_eq!(bob_escape.amount, 15_000);
        assert_eq!(bob_escape.recipient, bob);
        // Alice's ALREADY-CLAIMED exit MUST NOT be double-withdrawable via emergency escape!
        assert!(matches!(
            vault.emergency_withdraw_from_reverted_root(
                sid,
                AssetId::VRNM,
                alice,
                10_000,
                [0x11; 32],
                &alice_proof,
            ),
            Err(SovereignSubnetError::NullifierAlreadySpent { .. })
        ));
        vault.verify_containment_invariant().unwrap();
    }

    #[test]
    fn test_r16_h10_m02_m03_trustless_finalized_exit_bft_committee_pin_and_per_subnet_anchor_clock()
    {
        // H-10: A censoring/offline sequencer CANNOT freeze user funds once an anchor is finalized!
        let (seq_seed, seq_tree, seq) = make_keypair(0xD1);
        let (alice_seed, alice_tree, alice) = make_keypair(0xD2);
        let (atk_seed, atk_tree, _attacker) = make_keypair(0xD3);
        let (seq2_seed, seq2_tree, seq2) = make_keypair(0xD4);

        let manifest = SubnetPreset::AiAgentSwarm
            .build_manifest("H10Rollup", 1, seq, 1)
            .with_consensus(ConsensusProfile::L2OptimisticRollup {
                challenge_window_secs: 600,
                sequencer: seq,
            })
            .with_execution(ExecutionEngine::CustomStfAdapter {
                adapter_id: "h10-stf".to_owned(),
                deterministic_hash: [0x10; 32],
                max_payload_bytes: 65_536,
                max_step_ms: 100,
            })
            .with_exit_maturity_secs(1_200);
        let mut rollup = OptimisticSubnetRollup::from_manifest(&manifest, b"genesis", 50_000).unwrap();
        let sid = rollup.subnet_id();
        let mut vault = SubnetTurnstileVault::new();
        vault.register_manifest(&manifest).unwrap();
        vault.deposit(sid, AssetId::VRNM, 50_000).unwrap();

        let nullifier = [0x99u8; 32];
        let alice_leaf = compute_exit_withdrawal_leaf(sid, AssetId::VRNM, alice, 10_000, &nullifier);
        let (wroot, merkle_proof) = build_exit_merkle_proof(&[alice_leaf], 0).unwrap();
        let anchor1 = SubnetStateAnchor::sign(
            &seq_tree,
            &seq_seed,
            0,
            1,
            sid,
            manifest.crypto_suite,
            1,
            rollup.latest_state_root(),
            [0x11; 32],
            [0x22; 32],
            wroot,
            [0x33; 32],
            1_000,
            600,
        )
        .unwrap();
        rollup.submit_anchor(anchor1.clone(), 1_000).unwrap();

        // M-03: Register a second rollup subnet B and record its anchor at t=1_005 BEFORE recording
        // Subnet A's anchor submitted at t=1_000 -> Subnet A's anchor MUST NOT be bricked!
        let manifest_b = SubnetPreset::AiAgentSwarm
            .build_manifest("M03RollupB", 1, seq2, 2)
            .with_consensus(ConsensusProfile::L2OptimisticRollup {
                challenge_window_secs: 600,
                sequencer: seq2,
            })
            .with_execution(ExecutionEngine::CustomStfAdapter {
                adapter_id: "m03-stf".to_owned(),
                deterministic_hash: [0x20; 32],
                max_payload_bytes: 65_536,
                max_step_ms: 100,
            })
            .with_exit_maturity_secs(1_200);
        let mut rollup_b =
            OptimisticSubnetRollup::from_manifest(&manifest_b, b"genesisB", 50_000).unwrap();
        let sid_b = rollup_b.subnet_id();
        vault.register_manifest(&manifest_b).unwrap();
        let anchor_b = SubnetStateAnchor::sign(
            &seq2_tree,
            &seq2_seed,
            0,
            1,
            sid_b,
            manifest_b.crypto_suite,
            1,
            rollup_b.latest_state_root(),
            [0x44; 32],
            [0x55; 32],
            [0x66; 32],
            [0x77; 32],
            1_005,
            600,
        )
        .unwrap();
        rollup_b.submit_anchor(anchor_b.clone(), 1_005).unwrap();
        vault.record_rollup_anchor(&rollup_b, &anchor_b, 1_005).unwrap();
        // Now record Subnet A's anchor (submitted_at=1_000 < global last_l1_time=1_005) at now=1_006:
        vault
            .record_rollup_anchor(&rollup, &anchor1, 1_006)
            .expect("M-03: other-subnet anchor advancing global clock must NOT brick Subnet A");

        // H-10: Alice signs her own exit proof (NO sequencer co-signature!).
        let alice_self_exit = SignedTurnstileExitProof::sign(
            &alice_tree,
            &alice_seed,
            0,
            1,
            sid,
            manifest.crypto_suite,
            AssetId::VRNM,
            alice,
            10_000,
            nullifier,
            wroot,
            merkle_proof.clone(),
        )
        .unwrap();

        // Before anchor finalization (now=1_600 <= challenge_deadline=1_600): rejected as ExitNotMature.
        assert!(matches!(
            vault.request_exit(&alice_self_exit, 1_600),
            Err(SovereignSubnetError::ExitNotMature { .. })
        ));

        // Unrelated 3rd-party attacker signing for Alice even AFTER finalization MUST be rejected!
        let attacker_forged = SignedTurnstileExitProof::sign(
            &atk_tree,
            &atk_seed,
            0,
            1,
            sid,
            manifest.crypto_suite,
            AssetId::VRNM,
            alice,
            10_000,
            nullifier,
            wroot,
            merkle_proof,
        )
        .unwrap();
        assert!(matches!(
            vault.request_exit(&attacker_forged, 1_601),
            Err(SovereignSubnetError::InvalidSignature(_))
        ));

        // After anchor finalization (now=1_601 > 1_600): Alice exits trustlessly with ZERO sequencer sig!
        let pending = vault
            .request_exit(&alice_self_exit, 1_601)
            .expect("H-10: recipient must exit trustlessly on finalized optimistic anchor");
        let claimed = vault
            .claim_mature_exit(pending.exit_id, 1_601 + 1_200 + 1)
            .unwrap();
        assert_eq!(claimed.amount, 10_000);
        assert_eq!(claimed.recipient, alice);

        // M-02: BFT committee takeover front-running is blocked by pinned `committee_root`!
        let (_, _, v0) = make_keypair(0xE1);
        let (_, _, v1) = make_keypair(0xE2);
        let (_, _, v2) = make_keypair(0xE3);
        let (_, _, v3) = make_keypair(0xE4);
        let (_, _, rogue) = make_keypair(0xE5);
        let honest_committee = vec![v0, v1, v2, v3];
        let rogue_committee = vec![v0, v1, v2, rogue];

        let bft_unpinned = SubnetPreset::ComputeMarket.build_manifest("UnpinnedBft", 1, v0, 10);
        assert!(
            vault
                .register_bft_manifest(&bft_unpinned, honest_committee.clone())
                .is_err()
        );
        let bft_pinned = bft_unpinned
            .with_bft_committee(&honest_committee)
            .unwrap();
        assert!(
            vault
                .register_bft_manifest(&bft_pinned, rogue_committee)
                .is_err()
        );
        vault
            .register_bft_manifest(&bft_pinned, honest_committee)
            .unwrap();
        vault.verify_containment_invariant().unwrap();
    }
}
