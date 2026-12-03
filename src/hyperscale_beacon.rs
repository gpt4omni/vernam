#![forbid(unsafe_code)]
//! Vernam v6.0 Hyperscale Core: `10 x 256` Strict All-`K` `VernamBeacon`
//! (`HyperscaleBeaconCluster`, soundness `<= 2^-201.3` at `beta = 0.20`, two-phase commit-then-reveal
//! with zero selective-abort or last-revealer grinding bias, genuine per-validator WOTS+ signatures)
//! and `w = 48` External Full-Execution Watchtower Assignment & Challenge Engine
//! (`WatchtowerCohortSelector`, `WatchtowerFraudChallenge`, `WatchtowerChallengeVerifier`).
//!
//! Cryptographic & Security Invariants:
//! - Zero external crates (`std` + workspace-local `vernam-primitives` only).
//! - `#![forbid(unsafe_code)]`: strictly zero unsafe blocks.
//! - Genuine asymmetric WOTS+ (`HashOtsValidatorKey` / `HashOtsPublicKey` / `ValidatorAuthRegistry`)
//!   authentication across beacon dealer commitments, dealer reveals, sub-committee quorum votes,
//!   abort certificates, and watchtower fraud challenges (zero public-input hash tags).
//! - Objective cryptographic fault witnesses anchored in finalized L1 `GlobalCheckpointRoot`s
//!   and validated against L1 consensus timestamps.
//! - Strictly checked arithmetic, strictly bounded wire decoders, constant-time digest checks.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;

use vernam_primitives::field::{PublicField, add_mod, inv_mod, is_canonical, mul_mod, sub_mod};
use vernam_primitives::supply::VERN_PER_VRNM;

use crate::hyperscale_das::{
    FRACTAL_SHARD_INCLUSION_WIRE_BYTES, FractalShardInclusionProof, GlobalCheckpointRoot,
    HYPERSCALE_SHARDS, HyperscaleDasError, InboundClaimLeaf, InboundClaimSumNode,
    LivenessGlassBreakProof, MAX_TELEPORT_MERKLE_DEPTH, RotationEpoch, SpentBitmapMapEntry,
    T_MATURITY_SECS, MAX_TELEPORT_TTL_SECS, TURNSTILE_FLOOR_VERN, TeleportOutboxRecord,
    build_inbound_sum_tree_levels, canonical_inbound_tree_height, compute_shard_state_root,
    compute_shard_state_root_v4, empty_inbound_claims_root, extract_inbound_sum_merkle_path,
    fold_merkle_path_slice, hash_bitmap_word_leaf, hash_bitmap_words_root,
    hash_inbound_sum_internal, hash_inbound_sum_leaf, hash_inbound_sum_root, hash_spent_map_root,
    merkle_path_padded, merkle_root_padded, padded_merkle_depth, rotation_epoch_for_timestamp,
    walk_inbound_sum_path,
};
use crate::keccak::{Sha3_256, Shake256Reader, Shake256Xof, ct_eq_32};
use crate::safety_finality::{
    ConsensusAuthVerifier, HashOtsPublicKey, HashOtsValidatorKey, ValidatorAuthRegistry,
    ValidatorVoteSig,
};
use crate::tokenomics::ValidatorId;

// ============================================================================
// Protocol Constants (Blueprint v3 sections 4.1, 6.1, 6.3)
// ============================================================================

/// Number of independent parallel IT-VSS beacon sub-committees (`K = 10`).
pub const BEACON_SUBCOMMITTEES_K: usize = 10;

/// Members per beacon sub-committee (`N_b = 256`, total `2,560` validators per round).
pub const BEACON_SUBCOMMITTEE_SIZE: usize = 256;

/// Maximum Byzantine faults per sub-committee (`f_max = 85`, `3 * 85 + 1 = 256`).
pub const BEACON_MAX_FAULTS_F: usize = 85;

/// Privacy / reconstruction threshold per sub-committee (`t = f_max + 1 = 86`).
pub const BEACON_THRESHOLD_T: usize = 86;

/// Mandatory BFT finalization quorum per sub-committee (`2f + 1 = 171`).
pub const BEACON_BFT_QUORUM: usize = 2 * BEACON_MAX_FAULTS_F + 1;

/// Total participating validators across all `K = 10` sub-committees (`2,560`).
pub const BEACON_TOTAL_VALIDATORS: usize = BEACON_SUBCOMMITTEES_K * BEACON_SUBCOMMITTEE_SIZE;

/// Guaranteed 10-year (`350,400` rotations) secrecy soundness bits at `beta = 0.20` (`2^-201.3`).
pub const BEACON_SOUNDNESS_BITS_BETA_20: u32 = 201;

/// Mandatory external full-execution watchtowers per shard (`w = 48`).
pub const WATCHTOWERS_PER_SHARD: usize = 48;

/// Staggered rolling rotation cohorts (`16` cohorts x `15 min` = `4 hours` full turnover).
pub const ROTATION_COHORTS: usize = 16;

/// Maximum bounded wire size for a WOTS+-authenticated [`SubCommitteeBeaconOutput`] (`<= 256 KiB`).
pub const MAX_SUBCOMMITTEE_OUTPUT_WIRE_BYTES: usize = 262_144;

/// Maximum bounded wire size for a WOTS+-authenticated [`WatchtowerFraudChallenge`] (`<= 16 KiB`).
pub const MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES: usize = 16_384;

/// Maximum inbound claim records embedded in a legacy flat `ForgedCumIn` watchtower witness.
/// Production shards with unlimited inbound claims (`160,000+`) use O(log N) `ForgedCumInMerkle` (C-03).
pub const MAX_WATCHTOWER_INBOUND_CLAIMS: usize = 64;

/// Maximum raw bytes permitted for a malformed `committed_invalid_sig` inside `UnauthorizedDebit` (H-02).
pub const MAX_INVALID_SIG_BYTES: usize = 4_096;

/// Upper bound on beacon retries per `RotationEpoch` (`10 * 85 = 850`, matching the natural
/// `< 1/3` Byzantine slashing bound so no `< 1/3` coalition can ever exhaust retries and halt
/// global beacon generation, `R16-CRIT-08`).
pub const MAX_BEACON_RETRIES_PER_EPOCH: u64 =
    (BEACON_SUBCOMMITTEES_K * (BEACON_SUBCOMMITTEE_SIZE - BEACON_BFT_QUORUM)) as u64;

/// Validator WOTS+ parameters matching `safety_finality.rs` (`VW2+`, w = 16, n = 16, len = 35).
const VAL_WOTS_MIN_HEIGHT: u8 = 2;
const VAL_WOTS_MAX_HEIGHT: u8 = 12;
const VAL_WOTS_FIXED_PREFIX_BYTES: usize = 4 + 1 + 4 + 16 + (35 * 16); // 585 bytes
const VAL_WOTS_HASH_BYTES: usize = 16;

const DOMAIN_BEACON_DEALER_COMMIT: &[u8] = b"VRNM_BEACON_DEALER_COMMIT_V3";
const DOMAIN_BEACON_COMMIT_SIGN: &[u8] = b"VRNM_BEACON_COMMIT_SIGN_V3";
const DOMAIN_BEACON_VSS_SHARE_LEAF: &[u8] = b"VRNM_BEACON_VSS_SHARE_LEAF_V4";
const DOMAIN_BEACON_VSS_COMMIT_SIGN: &[u8] = b"VRNM_BEACON_VSS_COMMIT_SIGN_V4";
const DOMAIN_BEACON_RECOVERY_SHARE_SIGN: &[u8] = b"VRNM_BEACON_RECOVERY_SHARE_SIGN_V4";
const DOMAIN_BEACON_REVEAL_SIGN: &[u8] = b"VRNM_BEACON_REVEAL_SIGN_V3";
const DOMAIN_BEACON_SUB_OUT: &[u8] = b"VRNM_BEACON_SUB_OUT_V3";
const DOMAIN_BEACON_VOTE_SIGN: &[u8] = b"VRNM_BEACON_VOTE_SIGN_V3";
const DOMAIN_BEACON_ABORT_SIGN: &[u8] = b"VRNM_BEACON_ABORT_SIGN_V3";
const DOMAIN_BEACON_FINAL: &[u8] = b"VRNM_BEACON_FINAL_V3";
const DOMAIN_WATCHTOWER_SORTITION: &[u8] = b"VRNM_WATCHTOWER_SORTITION_V3";
const DOMAIN_WATCHTOWER_COHORT_ROOT: &[u8] = b"VRNM_WATCHTOWER_COHORT_ROOT_V3";
const DOMAIN_WATCHTOWER_CHALLENGE: &[u8] = b"VRNM_WATCHTOWER_CHALLENGE_V3";
const DOMAIN_WATCHTOWER_AUTH: &[u8] = b"VRNM_WATCHTOWER_AUTH_V3";
const DOMAIN_WATCHTOWER_WITNESS: &[u8] = b"VRNM_WATCHTOWER_WITNESS_V3";
const DOMAIN_WATCHTOWER_INBOUND_ROOT: &[u8] = b"VRNM_WATCHTOWER_INBOUND_ROOT_V3";
const DOMAIN_SHARD_ACCOUNT_LEAF: &[u8] = b"VRNM_SHARD_ACCOUNT_LEAF_V3";
const DOMAIN_SHARD_ACCOUNTS_ROOT: &[u8] = b"VRNM_SHARD_ACCOUNTS_ROOT_V3";
const DOMAIN_TX_AUTH_COMMIT: &[u8] = b"VRNM_TX_AUTH_COMMIT_V4";
const DOMAIN_SHARD_DEBIT_TX: &[u8] = b"VRNM_SHARD_DEBIT_TX_V4";
const DOMAIN_EXECUTION_STEP_LEAF: &[u8] = b"VRNM_EXECUTION_STEP_LEAF_V4";
const DOMAIN_WAVE_HEADER_DIGEST: &[u8] = b"VRNM_WAVE_HEADER_DIGEST_V4";
const DOMAIN_SHARD_FREEZE_ORDER: &[u8] = b"VRNM_SHARD_FREEZE_ORDER_V3";

// ============================================================================
// Errors
// ============================================================================

/// Errors produced by `hyperscale_beacon` operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HyperscaleBeaconError {
    InvalidSubcommitteeCount {
        expected: usize,
        actual: usize,
    },
    InvalidSubcommitteeSize {
        subcommittee_id: usize,
        expected: usize,
        actual: usize,
    },
    InvalidValidatorKey(&'static str),
    DuplicateValidatorPubkey([u8; 32]),
    DuplicateValidatorId(ValidatorId),
    SubcommitteeOutOfRange(u8),
    ContextMismatch(&'static str),
    InvalidPhase(&'static str),
    InsufficientCommitments {
        subcommittee_id: u8,
        have: usize,
        need: usize,
    },
    DealerNotCommitted {
        subcommittee_id: u8,
        member_index: u16,
    },
    ConflictingDealerCommitment {
        subcommittee_id: u8,
        member_index: u16,
    },
    InvalidDealerReveal {
        subcommittee_id: u8,
        member_index: u16,
    },
    IncompleteDealerReveals {
        subcommittee_id: u8,
        revealed: usize,
        committed: usize,
    },
    FieldOutputMismatch {
        subcommittee_id: u8,
    },
    NonCanonicalFieldElement,
    InsufficientQuorum {
        have: usize,
        need: usize,
    },
    InvalidSignerSet(&'static str),
    InvalidVoteAuthentication {
        subcommittee_id: u8,
        signer_index: u16,
    },
    WotsLeafReused {
        validator_id: ValidatorId,
        leaf_index: u32,
    },
    ConflictingSubcommitteeOutput(u8),
    IncompleteSubcommittees {
        finalized: usize,
        required: usize,
        missing: Vec<u8>,
    },
    RevealDeadlineNotReached {
        now: u64,
        deadline: u64,
    },
    RevealWindowClosed {
        now: u64,
        deadline: u64,
    },
    InvalidAbortReport(&'static str),
    DealerSlashed {
        subcommittee_id: u8,
        member_index: u16,
    },
    MaxRetriesExceeded {
        max_retries: u64,
    },
    InvalidVssShare {
        subcommittee_id: u8,
        dealer_index: u16,
        holder_index: u16,
    },
    ArithmeticOverflow(&'static str),
    WirePayloadTooLarge {
        max: usize,
        actual: usize,
    },
    WireDecodeError(&'static str),
    ShardOutOfRange(u16),
    ActiveCommitteeOverlap([u8; 32]),
    RegAggWatchtowerOverlap([u8; 32]),
    InsufficientIncomingWatchtowers {
        have: usize,
        need: usize,
    },
    InvalidWatchtowerIndex(u8),
    UnassignedWatchtower([u8; 32]),
    ChallengeOutsideMaturityWindow {
        src_ts: u64,
        challenge_ts: u64,
    },
    TrivialNoFaultChallenge(&'static str),
    InvalidChallengeSignature,
    InvalidFaultWitness(&'static str),
    WotsSigningFailed(&'static str),
}

impl fmt::Display for HyperscaleBeaconError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Error for HyperscaleBeaconError {}

// ============================================================================
// Internal WOTS+ Wire & Anti-Reuse Helpers
// ============================================================================

fn validate_ots_pubkey(pk: &HashOtsPublicKey) -> Result<(), HyperscaleBeaconError> {
    if !(VAL_WOTS_MIN_HEIGHT..=VAL_WOTS_MAX_HEIGHT).contains(&pk.tree_height) {
        return Err(HyperscaleBeaconError::InvalidValidatorKey(
            "HashOtsPublicKey tree_height must be in 2..=12",
        ));
    }
    Ok(())
}

fn extract_validated_wots_leaf(sig: &ValidatorVoteSig) -> Result<u32, HyperscaleBeaconError> {
    let bytes = &sig.ots_sig_bytes;
    if bytes.len() < VAL_WOTS_FIXED_PREFIX_BYTES + (VAL_WOTS_MIN_HEIGHT as usize) * VAL_WOTS_HASH_BYTES
    {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "ValidatorVoteSig ots_sig_bytes too short",
        ));
    }
    if &bytes[0..4] != b"VW2+" {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "ValidatorVoteSig missing VW2+ magic",
        ));
    }
    let h = bytes[4];
    if !(VAL_WOTS_MIN_HEIGHT..=VAL_WOTS_MAX_HEIGHT).contains(&h) {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "ValidatorVoteSig tree_height out of 2..=12",
        ));
    }
    let expected_len = VAL_WOTS_FIXED_PREFIX_BYTES + (h as usize) * VAL_WOTS_HASH_BYTES;
    if bytes.len() != expected_len {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "ValidatorVoteSig ots_sig_bytes length mismatch for tree_height",
        ));
    }
    let leaf_idx = u32::from_le_bytes(bytes[5..9].try_into().expect("4 bytes"));
    let max_leaves = 1u32 << h;
    if leaf_idx >= max_leaves {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "ValidatorVoteSig leaf_index >= 2^tree_height",
        ));
    }
    Ok(leaf_idx)
}

fn encode_vote_sig(sig: &ValidatorVoteSig, out: &mut Vec<u8>) -> Result<(), HyperscaleBeaconError> {
    let _leaf = extract_validated_wots_leaf(sig)?;
    let sig_len = u16::try_from(sig.ots_sig_bytes.len())
        .map_err(|_| HyperscaleBeaconError::WireDecodeError("ots_sig_bytes exceeds u16"))?;
    out.extend_from_slice(&sig.validator_id.to_le_bytes());
    out.extend_from_slice(&sig_len.to_le_bytes());
    out.extend_from_slice(&sig.ots_sig_bytes);
    match sig.uss_tag {
        None => out.push(0),
        Some(tag) => {
            out.push(1);
            out.extend_from_slice(&tag);
        }
    }
    Ok(())
}

fn decode_vote_sig(
    bytes: &[u8],
    off: &mut usize,
) -> Result<ValidatorVoteSig, HyperscaleBeaconError> {
    if bytes.len().saturating_sub(*off) < 11 {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "truncated ValidatorVoteSig header",
        ));
    }
    let validator_id = u64::from_le_bytes(bytes[*off..*off + 8].try_into().expect("8 bytes"));
    *off += 8;
    let sig_len = u16::from_le_bytes([bytes[*off], bytes[*off + 1]]) as usize;
    *off += 2;
    let min_sig = VAL_WOTS_FIXED_PREFIX_BYTES + (VAL_WOTS_MIN_HEIGHT as usize) * VAL_WOTS_HASH_BYTES;
    let max_sig = VAL_WOTS_FIXED_PREFIX_BYTES + (VAL_WOTS_MAX_HEIGHT as usize) * VAL_WOTS_HASH_BYTES;
    if !(min_sig..=max_sig).contains(&sig_len) || bytes.len().saturating_sub(*off) < sig_len + 1 {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "invalid or truncated ValidatorVoteSig ots_sig_bytes",
        ));
    }
    let ots_sig_bytes = bytes[*off..*off + sig_len].to_vec();
    *off += sig_len;
    let uss_flag = bytes[*off];
    *off += 1;
    let uss_tag = match uss_flag {
        0 => None,
        1 => {
            if bytes.len().saturating_sub(*off) < 16 {
                return Err(HyperscaleBeaconError::WireDecodeError(
                    "truncated ValidatorVoteSig uss_tag",
                ));
            }
            let mut tag = [0u8; 16];
            tag.copy_from_slice(&bytes[*off..*off + 16]);
            *off += 16;
            Some(tag)
        }
        _ => {
            return Err(HyperscaleBeaconError::WireDecodeError(
                "invalid ValidatorVoteSig uss_tag flag",
            ));
        }
    };
    let sig = ValidatorVoteSig {
        validator_id,
        ots_sig_bytes,
        uss_tag,
    };
    let _leaf = extract_validated_wots_leaf(&sig)?;
    Ok(sig)
}

/// Length-bounded raw codec for `committed_invalid_sig` inside `UnauthorizedDebit` (H-02).
/// Deliberately does NOT call `extract_validated_wots_leaf`, so malicious shards committing
/// empty (`b""`) or malformed non-`VW2+` bytes remain 100% slashable.
fn encode_raw_invalid_sig(
    sig: &ValidatorVoteSig,
    out: &mut Vec<u8>,
) -> Result<(), HyperscaleBeaconError> {
    if sig.ots_sig_bytes.len() > MAX_INVALID_SIG_BYTES {
        return Err(HyperscaleBeaconError::WirePayloadTooLarge {
            max: MAX_INVALID_SIG_BYTES,
            actual: sig.ots_sig_bytes.len(),
        });
    }
    let sig_len = u16::try_from(sig.ots_sig_bytes.len())
        .map_err(|_| HyperscaleBeaconError::WireDecodeError("invalid sig length exceeds u16"))?;
    out.extend_from_slice(&sig.validator_id.to_le_bytes());
    out.extend_from_slice(&sig_len.to_le_bytes());
    out.extend_from_slice(&sig.ots_sig_bytes);
    match sig.uss_tag {
        None => out.push(0),
        Some(tag) => {
            out.push(1);
            out.extend_from_slice(&tag);
        }
    }
    Ok(())
}

fn decode_raw_invalid_sig(
    bytes: &[u8],
    off: &mut usize,
) -> Result<ValidatorVoteSig, HyperscaleBeaconError> {
    if bytes.len().saturating_sub(*off) < 11 {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "truncated raw invalid ValidatorVoteSig header",
        ));
    }
    let validator_id = u64::from_le_bytes(bytes[*off..*off + 8].try_into().expect("8 bytes"));
    *off += 8;
    let sig_len = u16::from_le_bytes([bytes[*off], bytes[*off + 1]]) as usize;
    *off += 2;
    if sig_len > MAX_INVALID_SIG_BYTES || bytes.len().saturating_sub(*off) < sig_len + 1 {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "invalid or truncated raw invalid ValidatorVoteSig bytes",
        ));
    }
    let ots_sig_bytes = bytes[*off..*off + sig_len].to_vec();
    *off += sig_len;
    let uss_flag = bytes[*off];
    *off += 1;
    let uss_tag = match uss_flag {
        0 => None,
        1 => {
            if bytes.len().saturating_sub(*off) < 16 {
                return Err(HyperscaleBeaconError::WireDecodeError(
                    "truncated raw invalid ValidatorVoteSig uss_tag",
                ));
            }
            let mut tag = [0u8; 16];
            tag.copy_from_slice(&bytes[*off..*off + 16]);
            *off += 16;
            Some(tag)
        }
        _ => {
            return Err(HyperscaleBeaconError::WireDecodeError(
                "invalid raw invalid ValidatorVoteSig uss_tag flag",
            ));
        }
    };
    Ok(ValidatorVoteSig {
        validator_id,
        ots_sig_bytes,
        uss_tag,
    })
}

fn encode_ots_pubkey(pk: &HashOtsPublicKey, out: &mut Vec<u8>) -> Result<(), HyperscaleBeaconError> {
    validate_ots_pubkey(pk)?;
    out.extend_from_slice(&pk.validator_id.to_le_bytes());
    out.push(pk.tree_height);
    out.extend_from_slice(&pk.pub_seed);
    out.extend_from_slice(&pk.merkle_root);
    Ok(())
}

fn decode_ots_pubkey(
    bytes: &[u8],
    off: &mut usize,
) -> Result<HashOtsPublicKey, HyperscaleBeaconError> {
    if bytes.len().saturating_sub(*off) < 41 {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "truncated HashOtsPublicKey",
        ));
    }
    let validator_id = u64::from_le_bytes(bytes[*off..*off + 8].try_into().expect("8 bytes"));
    *off += 8;
    let tree_height = bytes[*off];
    *off += 1;
    let mut pub_seed = [0u8; 16];
    pub_seed.copy_from_slice(&bytes[*off..*off + 16]);
    *off += 16;
    let mut merkle_root = [0u8; 16];
    merkle_root.copy_from_slice(&bytes[*off..*off + 16]);
    *off += 16;
    let pk = HashOtsPublicKey {
        validator_id,
        tree_height,
        pub_seed,
        merkle_root,
    };
    validate_ots_pubkey(&pk)?;
    Ok(pk)
}

fn encode_hash_vec(path: &[[u8; 32]], out: &mut Vec<u8>) -> Result<(), HyperscaleBeaconError> {
    if path.len() > MAX_TELEPORT_MERKLE_DEPTH {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "merkle path exceeds MAX_TELEPORT_MERKLE_DEPTH",
        ));
    }
    out.push(path.len() as u8);
    for node in path {
        out.extend_from_slice(node);
    }
    Ok(())
}

fn decode_hash_vec(
    bytes: &[u8],
    off: &mut usize,
) -> Result<Vec<[u8; 32]>, HyperscaleBeaconError> {
    if bytes.len().saturating_sub(*off) < 1 {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "truncated merkle path length",
        ));
    }
    let len = bytes[*off] as usize;
    *off += 1;
    if len > MAX_TELEPORT_MERKLE_DEPTH || bytes.len().saturating_sub(*off) < len * 32 {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "invalid or truncated merkle path",
        ));
    }
    let mut path = Vec::with_capacity(len);
    for _ in 0..len {
        let mut h = [0u8; 32];
        h.copy_from_slice(&bytes[*off..*off + 32]);
        *off += 32;
        path.push(h);
    }
    Ok(path)
}

fn read_32(bytes: &[u8], off: &mut usize) -> Result<[u8; 32], HyperscaleBeaconError> {
    if bytes.len().saturating_sub(*off) < 32 {
        return Err(HyperscaleBeaconError::WireDecodeError("truncated 32-byte digest"));
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(&bytes[*off..*off + 32]);
    *off += 32;
    Ok(out)
}

fn read_u64(bytes: &[u8], off: &mut usize) -> Result<u64, HyperscaleBeaconError> {
    if bytes.len().saturating_sub(*off) < 8 {
        return Err(HyperscaleBeaconError::WireDecodeError("truncated u64"));
    }
    let v = u64::from_le_bytes(bytes[*off..*off + 8].try_into().expect("8 bytes"));
    *off += 8;
    Ok(v)
}

fn read_inclusion_proof(
    bytes: &[u8],
    off: &mut usize,
) -> Result<FractalShardInclusionProof, HyperscaleBeaconError> {
    if bytes.len().saturating_sub(*off) < FRACTAL_SHARD_INCLUSION_WIRE_BYTES {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "truncated FractalShardInclusionProof",
        ));
    }
    let proof = FractalShardInclusionProof::from_wire_bytes(
        &bytes[*off..*off + FRACTAL_SHARD_INCLUSION_WIRE_BYTES],
    )
    .map_err(|_| HyperscaleBeaconError::WireDecodeError("invalid FractalShardInclusionProof"))?;
    *off += FRACTAL_SHARD_INCLUSION_WIRE_BYTES;
    Ok(proof)
}

// ============================================================================
// 1. 10 x 256 Strict All-K VernamBeacon (`HyperscaleBeaconCluster`)
// ============================================================================

/// Two-phase commit-then-reveal round state inside [`HyperscaleBeaconCluster`] (`HIGH-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BeaconRoundPhase {
    /// Phase 1: Accepting WOTS+-signed dealer commitments across all `K = 10` sub-committees.
    CommitPhase,
    /// Phase 2: Commitments locked across all `K = 10` sub-committees; accepting WOTS+-signed
    /// dealer reveals, deterministic `2f + 1` WOTS+-signed sub-committee outputs, or
    /// post-deadline `2f + 1` WOTS+-signed abort certificates.
    RevealPhase,
}

/// Compute a domain-separated SHA3-256 dealer commitment for a secret field element `secret`
/// and 32-byte blinding nonce inside sub-committee `subcommittee_id`.
pub fn compute_dealer_commitment(
    chain_id: u64,
    rotation_epoch: RotationEpoch,
    retry_nonce: u64,
    subcommittee_id: u8,
    dealer_pubkey: &[u8; 32],
    secret: PublicField,
    blinding: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DOMAIN_BEACON_DEALER_COMMIT);
    h.update(&chain_id.to_le_bytes());
    h.update(&rotation_epoch.0.to_le_bytes());
    h.update(&retry_nonce.to_le_bytes());
    h.update(&[subcommittee_id]);
    h.update(dealer_pubkey);
    h.update(&secret.as_u128().to_le_bytes());
    h.update(blinding);
    h.finalize()
}

/// Verify a dealer's secret reveal against its prior commitment in constant time.
#[allow(clippy::too_many_arguments)]
pub fn verify_dealer_reveal(
    chain_id: u64,
    rotation_epoch: RotationEpoch,
    retry_nonce: u64,
    subcommittee_id: u8,
    dealer_pubkey: &[u8; 32],
    secret: PublicField,
    blinding: &[u8; 32],
    expected_commitment: &[u8; 32],
) -> bool {
    let recomputed = compute_dealer_commitment(
        chain_id,
        rotation_epoch,
        retry_nonce,
        subcommittee_id,
        dealer_pubkey,
        secret,
        blinding,
    );
    ct_eq_32(&recomputed, expected_commitment)
}

/// Compute the canonical signing message for a Phase-1 WOTS+-signed dealer commitment.
pub fn compute_dealer_commitment_signing_message(
    chain_id: u64,
    rotation_epoch: RotationEpoch,
    retry_nonce: u64,
    subcommittee_id: u8,
    member_index: u16,
    dealer_pubkey: &[u8; 32],
    commitment: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DOMAIN_BEACON_COMMIT_SIGN);
    h.update(&chain_id.to_le_bytes());
    h.update(&rotation_epoch.0.to_le_bytes());
    h.update(&retry_nonce.to_le_bytes());
    h.update(&[subcommittee_id]);
    h.update(&member_index.to_le_bytes());
    h.update(dealer_pubkey);
    h.update(commitment);
    h.finalize()
}

/// Compute the canonical signing message for a Phase-2 WOTS+-signed dealer reveal.
#[allow(clippy::too_many_arguments)]
pub fn compute_dealer_reveal_signing_message(
    chain_id: u64,
    rotation_epoch: RotationEpoch,
    retry_nonce: u64,
    subcommittee_id: u8,
    member_index: u16,
    dealer_pubkey: &[u8; 32],
    secret: PublicField,
    blinding: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DOMAIN_BEACON_REVEAL_SIGN);
    h.update(&chain_id.to_le_bytes());
    h.update(&rotation_epoch.0.to_le_bytes());
    h.update(&retry_nonce.to_le_bytes());
    h.update(&[subcommittee_id]);
    h.update(&member_index.to_le_bytes());
    h.update(dealer_pubkey);
    h.update(&secret.as_u128().to_le_bytes());
    h.update(blinding);
    h.finalize()
}

/// Compute the canonical 256-bit digest of a sub-committee's `F_(2^127 - 1)` output `Gamma_{e,c}`.
pub fn compute_subcommittee_output_digest(
    chain_id: u64,
    rotation_epoch: RotationEpoch,
    retry_nonce: u64,
    subcommittee_id: u8,
    field_output: PublicField,
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DOMAIN_BEACON_SUB_OUT);
    h.update(&chain_id.to_le_bytes());
    h.update(&rotation_epoch.0.to_le_bytes());
    h.update(&retry_nonce.to_le_bytes());
    h.update(&[subcommittee_id]);
    h.update(&field_output.as_u128().to_le_bytes());
    h.finalize()
}

/// Compute the canonical signing message authenticated by a sub-committee member's WOTS+
/// [`HashOtsValidatorKey`] (`CRIT-04`: replaces public-input hash tag).
pub fn compute_subcommittee_vote_signing_message(
    chain_id: u64,
    rotation_epoch: RotationEpoch,
    retry_nonce: u64,
    subcommittee_id: u8,
    member_index: u16,
    member_pubkey: &[u8; 32],
    output_digest: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DOMAIN_BEACON_VOTE_SIGN);
    h.update(&chain_id.to_le_bytes());
    h.update(&rotation_epoch.0.to_le_bytes());
    h.update(&retry_nonce.to_le_bytes());
    h.update(&[subcommittee_id]);
    h.update(&member_index.to_le_bytes());
    h.update(member_pubkey);
    h.update(output_digest);
    h.finalize()
}

/// Compute the canonical signing message for a `2f + 1` WOTS+-signed [`BeaconAbortCertificate`] (`CRIT-06`).
pub fn compute_abort_cert_signing_message(
    chain_id: u64,
    rotation_epoch: RotationEpoch,
    retry_nonce: u64,
    subcommittee_id: u8,
    reveal_deadline_secs: u64,
    accused_non_revealers: &[u16],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DOMAIN_BEACON_ABORT_SIGN);
    h.update(&chain_id.to_le_bytes());
    h.update(&rotation_epoch.0.to_le_bytes());
    h.update(&retry_nonce.to_le_bytes());
    h.update(&[subcommittee_id]);
    h.update(&reveal_deadline_secs.to_le_bytes());
    h.update(&(accused_non_revealers.len() as u16).to_le_bytes());
    for &idx in accused_non_revealers {
        h.update(&idx.to_le_bytes());
    }
    h.finalize()
}

/// Phase-1 WOTS+-signed dealer commitment message (`HIGH-02`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedDealerCommitment {
    pub chain_id: u64,
    pub rotation_epoch: RotationEpoch,
    pub retry_nonce: u64,
    pub subcommittee_id: u8,
    pub member_index: u16,
    pub commitment: [u8; 32],
    pub signature: ValidatorVoteSig,
}

impl SignedDealerCommitment {
    /// Sign a dealer commitment using the member's stateful WOTS+ key.
    pub fn sign(
        chain_id: u64,
        rotation_epoch: RotationEpoch,
        retry_nonce: u64,
        subcommittee_id: u8,
        member_index: u16,
        commitment: [u8; 32],
        signer_key: &HashOtsValidatorKey,
    ) -> Result<Self, HyperscaleBeaconError> {
        let msg = compute_dealer_commitment_signing_message(
            chain_id,
            rotation_epoch,
            retry_nonce,
            subcommittee_id,
            member_index,
            &signer_key.public_commitment,
            &commitment,
        );
        let signature = signer_key
            .try_sign_message(&msg)
            .map_err(|_| HyperscaleBeaconError::WotsSigningFailed("dealer commitment WOTS+ sign"))?;
        Ok(Self {
            chain_id,
            rotation_epoch,
            retry_nonce,
            subcommittee_id,
            member_index,
            commitment,
            signature,
        })
    }
}

/// Phase-2 WOTS+-signed dealer reveal message (`HIGH-02`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedDealerReveal {
    pub chain_id: u64,
    pub rotation_epoch: RotationEpoch,
    pub retry_nonce: u64,
    pub subcommittee_id: u8,
    pub member_index: u16,
    pub secret: PublicField,
    pub blinding: [u8; 32],
    pub signature: ValidatorVoteSig,
}

impl SignedDealerReveal {
    /// Sign a dealer reveal using the member's stateful WOTS+ key.
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        chain_id: u64,
        rotation_epoch: RotationEpoch,
        retry_nonce: u64,
        subcommittee_id: u8,
        member_index: u16,
        secret: PublicField,
        blinding: [u8; 32],
        signer_key: &HashOtsValidatorKey,
    ) -> Result<Self, HyperscaleBeaconError> {
        let msg = compute_dealer_reveal_signing_message(
            chain_id,
            rotation_epoch,
            retry_nonce,
            subcommittee_id,
            member_index,
            &signer_key.public_commitment,
            secret,
            &blinding,
        );
        let signature = signer_key
            .try_sign_message(&msg)
            .map_err(|_| HyperscaleBeaconError::WotsSigningFailed("dealer reveal WOTS+ sign"))?;
        Ok(Self {
            chain_id,
            rotation_epoch,
            retry_nonce,
            subcommittee_id,
            member_index,
            secret,
            blinding,
            signature,
        })
    }
}

/// Depth of the 256-leaf IT-VSS share Merkle tree (`log2(256) = 8`).
pub const BEACON_VSS_TREE_DEPTH: usize = 8;

/// Compute the domain-separated SHA3-256 leaf digest committing one holder's Shamir shares
/// `(holder_index, share_value, blinding_shares, share_blinding)` for dealer `dealer_index`
/// (`H-01`, `R15-CRIT-01`).
#[allow(clippy::too_many_arguments)]
pub fn compute_vss_share_leaf(
    chain_id: u64,
    rotation_epoch: RotationEpoch,
    retry_nonce: u64,
    subcommittee_id: u8,
    dealer_index: u16,
    holder_index: u16,
    share_value: PublicField,
    blinding_shares: &[PublicField; 3],
    share_blinding: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DOMAIN_BEACON_VSS_SHARE_LEAF);
    h.update(&chain_id.to_le_bytes());
    h.update(&rotation_epoch.0.to_le_bytes());
    h.update(&retry_nonce.to_le_bytes());
    h.update(&[subcommittee_id]);
    h.update(&dealer_index.to_le_bytes());
    h.update(&holder_index.to_le_bytes());
    h.update(&share_value.as_u128().to_le_bytes());
    for bs in blinding_shares {
        h.update(&bs.as_u128().to_le_bytes());
    }
    h.update(share_blinding);
    h.finalize()
}

/// Compute the canonical signing message for a Phase-1 WOTS+-signed IT-VSS dealer commitment (H-01).
#[allow(clippy::too_many_arguments)]
pub fn compute_vss_commitment_signing_message(
    chain_id: u64,
    rotation_epoch: RotationEpoch,
    retry_nonce: u64,
    subcommittee_id: u8,
    member_index: u16,
    dealer_pubkey: &[u8; 32],
    commitment: &[u8; 32],
    vss_shares_root: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DOMAIN_BEACON_VSS_COMMIT_SIGN);
    h.update(&chain_id.to_le_bytes());
    h.update(&rotation_epoch.0.to_le_bytes());
    h.update(&retry_nonce.to_le_bytes());
    h.update(&[subcommittee_id]);
    h.update(&member_index.to_le_bytes());
    h.update(dealer_pubkey);
    h.update(commitment);
    h.update(vss_shares_root);
    h.finalize()
}

/// Compute the canonical signing message for a Phase-2 WOTS+-signed threshold recovery share
/// (`H-01`, `R15-CRIT-01`).
#[allow(clippy::too_many_arguments)]
pub fn compute_recovery_share_signing_message(
    chain_id: u64,
    rotation_epoch: RotationEpoch,
    retry_nonce: u64,
    subcommittee_id: u8,
    dealer_index: u16,
    holder_index: u16,
    holder_pubkey: &[u8; 32],
    share_value: PublicField,
    blinding_shares: &[PublicField; 3],
    share_blinding: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DOMAIN_BEACON_RECOVERY_SHARE_SIGN);
    h.update(&chain_id.to_le_bytes());
    h.update(&rotation_epoch.0.to_le_bytes());
    h.update(&retry_nonce.to_le_bytes());
    h.update(&[subcommittee_id]);
    h.update(&dealer_index.to_le_bytes());
    h.update(&holder_index.to_le_bytes());
    h.update(holder_pubkey);
    h.update(&share_value.as_u128().to_le_bytes());
    for bs in blinding_shares {
        h.update(&bs.as_u128().to_le_bytes());
    }
    h.update(share_blinding);
    h.finalize()
}

/// Phase-1 WOTS+-signed dealer commitment paired with a `t`-of-`N` (`86`-of-`256`) Shamir IT-VSS
/// share commitment Merkle root so withholding dealers cannot selectively abort or grind randomness (H-01).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedDealerVssCommitment {
    pub chain_id: u64,
    pub rotation_epoch: RotationEpoch,
    pub retry_nonce: u64,
    pub subcommittee_id: u8,
    pub member_index: u16,
    pub commitment: [u8; 32],
    pub vss_shares_root: [u8; 32],
    pub signature: ValidatorVoteSig,
}

/// One holder's Shamir secret + commitment-blinding shares and Merkle proof against
/// `vss_shares_root` (`H-01`, `R15-CRIT-01`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DealerVssShare {
    pub holder_index: u16,
    pub share_value: PublicField,
    /// Shamir evaluations of the 3 blinding-limb polynomials `Q0, Q1, Q2` (`120 + 120 + 16 = 256` bits)
    /// binding `P(0)` and `blinding` directly to Phase-1 `commitment`.
    pub blinding_shares: [PublicField; 3],
    pub share_blinding: [u8; 32],
    pub share_merkle_path: Vec<[u8; 32]>,
}

/// Split a 32-byte dealer commitment blinding into 3 canonical `< PRIME_P` limbs `(120, 120, 16 bits)`.
fn split_blinding_into_field_limbs(blinding: &[u8; 32]) -> [u128; 3] {
    let mut b0_bytes = [0u8; 16];
    b0_bytes[..15].copy_from_slice(&blinding[0..15]);
    let mut b1_bytes = [0u8; 16];
    b1_bytes[..15].copy_from_slice(&blinding[15..30]);
    let b2 = u16::from_le_bytes([blinding[30], blinding[31]]) as u128;
    [
        u128::from_le_bytes(b0_bytes),
        u128::from_le_bytes(b1_bytes),
        b2,
    ]
}

/// Reassemble a 32-byte dealer commitment blinding from 3 reconstructed limbs, enforcing strict bit bounds.
fn reassemble_blinding_from_field_limbs(limbs: [u128; 3]) -> Option<[u8; 32]> {
    if limbs[0] >= (1u128 << 120) || limbs[1] >= (1u128 << 120) || limbs[2] >= (1u128 << 16) {
        return None;
    }
    let mut out = [0u8; 32];
    let b0_bytes = limbs[0].to_le_bytes();
    let b1_bytes = limbs[1].to_le_bytes();
    let b2_bytes = (limbs[2] as u16).to_le_bytes();
    out[0..15].copy_from_slice(&b0_bytes[..15]);
    out[15..30].copy_from_slice(&b1_bytes[..15]);
    out[30..32].copy_from_slice(&b2_bytes);
    Some(out)
}

/// Result of dealing a `t`-of-`N` (`86`-of-`256`) Shamir IT-VSS polynomial over `F_(2^127 - 1)` (H-01).
#[derive(Debug, Clone)]
pub struct VssDealerDealOutput {
    pub signed_commitment: SignedDealerVssCommitment,
    pub shares: Vec<DealerVssShare>,
}

impl VssDealerDealOutput {
    /// Deal degree-`(BEACON_THRESHOLD_T - 1)` Shamir polynomials `P(X)` (`P(0) = secret`) and
    /// `Q0(X), Q1(X), Q2(X)` (`Q(0) = blinding`) across all `256` sub-committee members,
    /// committing every share tuple in `vss_shares_root` (`H-01`, `R15-CRIT-01`).
    #[allow(clippy::too_many_arguments)]
    pub fn deal(
        chain_id: u64,
        rotation_epoch: RotationEpoch,
        retry_nonce: u64,
        subcommittee_id: u8,
        dealer_index: u16,
        secret: PublicField,
        blinding: &[u8; 32],
        poly_seed: &[u8; 32],
        signer_key: &HashOtsValidatorKey,
    ) -> Result<Self, HyperscaleBeaconError> {
        // Derive 4 x (t - 1) deterministic coefficients and 256 per-holder blindings from poly_seed via SHAKE256.
        let mut xof = Shake256Xof::new();
        xof.update(b"VRNM_BEACON_VSS_POLY_V4");
        xof.update(&chain_id.to_le_bytes());
        xof.update(&rotation_epoch.0.to_le_bytes());
        xof.update(&retry_nonce.to_le_bytes());
        xof.update(&[subcommittee_id]);
        xof.update(&dealer_index.to_le_bytes());
        xof.update(poly_seed);
        let mut reader = xof.finalize_xof();

        let blinding_limbs = split_blinding_into_field_limbs(blinding);
        let constants = [
            secret.as_u128(),
            blinding_limbs[0],
            blinding_limbs[1],
            blinding_limbs[2],
        ];
        let mut polys: [Vec<u128>; 4] = core::array::from_fn(|p| {
            let mut coeffs = Vec::with_capacity(BEACON_THRESHOLD_T);
            coeffs.push(constants[p]);
            for _ in 1..BEACON_THRESHOLD_T {
                let mut raw = [0u8; 16];
                let c = loop {
                    reader.squeeze(&mut raw);
                    let v = u128::from_le_bytes(raw) & ((1u128 << 127) - 1);
                    if is_canonical(v) {
                        break v;
                    }
                };
                coeffs.push(c);
            }
            coeffs
        });

        let mut raw_shares = Vec::with_capacity(BEACON_SUBCOMMITTEE_SIZE);
        let mut leaves = Vec::with_capacity(BEACON_SUBCOMMITTEE_SIZE);
        for holder in 0..BEACON_SUBCOMMITTEE_SIZE {
            let x = (holder as u128) + 1;
            let mut evals = [PublicField::ZERO; 4];
            for (p, coeffs) in polys.iter().enumerate() {
                let mut acc = 0u128;
                for &coeff in coeffs.iter().rev() {
                    acc = add_mod(mul_mod(acc, x), coeff);
                }
                evals[p] = PublicField::new(acc)
                    .map_err(|_| HyperscaleBeaconError::NonCanonicalFieldElement)?;
            }
            let share_value = evals[0];
            let blinding_shares = [evals[1], evals[2], evals[3]];
            let mut share_blinding = [0u8; 32];
            reader.squeeze(&mut share_blinding);
            let leaf = compute_vss_share_leaf(
                chain_id,
                rotation_epoch,
                retry_nonce,
                subcommittee_id,
                dealer_index,
                holder as u16,
                share_value,
                &blinding_shares,
                &share_blinding,
            );
            leaves.push(leaf);
            raw_shares.push((holder as u16, share_value, blinding_shares, share_blinding));
        }
        for poly in &mut polys {
            poly.fill(0);
        }

        let vss_shares_root = merkle_root_padded(&leaves)
            .map_err(|_| HyperscaleBeaconError::InvalidFaultWitness("vss merkle root failed"))?;
        let mut shares = Vec::with_capacity(BEACON_SUBCOMMITTEE_SIZE);
        for (holder_index, share_value, blinding_shares, share_blinding) in raw_shares {
            let share_merkle_path = merkle_path_padded(&leaves, holder_index as usize)
                .map_err(|_| HyperscaleBeaconError::InvalidFaultWitness("vss merkle path failed"))?;
            shares.push(DealerVssShare {
                holder_index,
                share_value,
                blinding_shares,
                share_blinding,
                share_merkle_path,
            });
        }

        let commitment = compute_dealer_commitment(
            chain_id,
            rotation_epoch,
            retry_nonce,
            subcommittee_id,
            &signer_key.public_commitment,
            secret,
            blinding,
        );
        let sign_msg = compute_vss_commitment_signing_message(
            chain_id,
            rotation_epoch,
            retry_nonce,
            subcommittee_id,
            dealer_index,
            &signer_key.public_commitment,
            &commitment,
            &vss_shares_root,
        );
        let signature = signer_key
            .try_sign_message(&sign_msg)
            .map_err(|_| HyperscaleBeaconError::WotsSigningFailed("dealer vss commitment WOTS+ sign"))?;
        Ok(Self {
            signed_commitment: SignedDealerVssCommitment {
                chain_id,
                rotation_epoch,
                retry_nonce,
                subcommittee_id,
                member_index: dealer_index,
                commitment,
                vss_shares_root,
                signature,
            },
            shares,
        })
    }

    /// Phase-1 full VSS bundle authentication (`R16-CRIT-08`): verify that all `256` leaves
    /// match `signed_commitment.vss_shares_root`, lie on exact degree-`< 86` polynomials
    /// `(P, Q0, Q1, Q2)`, and bind `(P(0), Q(0))` to `signed_commitment.commitment`!
    pub fn verify_all_shares(
        &self,
        dealer_key_root: &[u8; 32],
    ) -> Result<(), HyperscaleBeaconError> {
        let sc = &self.signed_commitment;
        if self.shares.len() != BEACON_SUBCOMMITTEE_SIZE {
            return Err(HyperscaleBeaconError::InvalidVssShare {
                subcommittee_id: sc.subcommittee_id,
                dealer_index: sc.member_index,
                holder_index: 0,
            });
        }
        let mut leaves = Vec::with_capacity(BEACON_SUBCOMMITTEE_SIZE);
        let mut all_points = Vec::with_capacity(BEACON_SUBCOMMITTEE_SIZE);
        for (i, share) in self.shares.iter().enumerate() {
            if share.holder_index != i as u16 {
                return Err(HyperscaleBeaconError::InvalidVssShare {
                    subcommittee_id: sc.subcommittee_id,
                    dealer_index: sc.member_index,
                    holder_index: share.holder_index,
                });
            }
            let leaf = compute_vss_share_leaf(
                sc.chain_id,
                sc.rotation_epoch,
                sc.retry_nonce,
                sc.subcommittee_id,
                sc.member_index,
                share.holder_index,
                share.share_value,
                &share.blinding_shares,
                &share.share_blinding,
            );
            leaves.push(leaf);
            all_points.push((
                (share.holder_index as u128) + 1,
                [
                    share.share_value.as_u128(),
                    share.blinding_shares[0].as_u128(),
                    share.blinding_shares[1].as_u128(),
                    share.blinding_shares[2].as_u128(),
                ],
            ));
        }
        let root = merkle_root_padded(&leaves).map_err(|_| {
            HyperscaleBeaconError::InvalidVssShare {
                subcommittee_id: sc.subcommittee_id,
                dealer_index: sc.member_index,
                holder_index: 0,
            }
        })?;
        if !ct_eq_32(&root, &sc.vss_shares_root) {
            return Err(HyperscaleBeaconError::InvalidVssShare {
                subcommittee_id: sc.subcommittee_id,
                dealer_index: sc.member_index,
                holder_index: 0,
            });
        }
        let evals = verify_vss_degree_and_reconstruct_all(
            &all_points,
            sc.subcommittee_id,
            sc.member_index,
        )?;
        let secret = PublicField::new(evals[0])
            .map_err(|_| HyperscaleBeaconError::NonCanonicalFieldElement)?;
        let blinding = reassemble_blinding_from_field_limbs([evals[1], evals[2], evals[3]])
            .ok_or(HyperscaleBeaconError::InvalidVssShare {
                subcommittee_id: sc.subcommittee_id,
                dealer_index: sc.member_index,
                holder_index: 0,
            })?;
        if !verify_dealer_reveal(
            sc.chain_id,
            sc.rotation_epoch,
            sc.retry_nonce,
            sc.subcommittee_id,
            dealer_key_root,
            secret,
            &blinding,
            &sc.commitment,
        ) {
            return Err(HyperscaleBeaconError::InvalidVssShare {
                subcommittee_id: sc.subcommittee_id,
                dealer_index: sc.member_index,
                holder_index: 0,
            });
        }
        Ok(())
    }
}

/// Phase-2 WOTS+-signed threshold recovery share submitted by an honest holder to reconstruct a
/// withholding dealer's committed secret without aborting the round (`H-01`, `R15-CRIT-01`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedDealerRecoveryShare {
    pub chain_id: u64,
    pub rotation_epoch: RotationEpoch,
    pub retry_nonce: u64,
    pub subcommittee_id: u8,
    pub dealer_index: u16,
    pub holder_index: u16,
    pub share_value: PublicField,
    pub blinding_shares: [PublicField; 3],
    pub share_blinding: [u8; 32],
    pub share_merkle_path: Vec<[u8; 32]>,
    pub signature: ValidatorVoteSig,
}

impl SignedDealerRecoveryShare {
    /// Sign a holder's recovery share using the holder's stateful WOTS+ key.
    #[allow(clippy::too_many_arguments)]
    pub fn sign(
        chain_id: u64,
        rotation_epoch: RotationEpoch,
        retry_nonce: u64,
        subcommittee_id: u8,
        dealer_index: u16,
        share: &DealerVssShare,
        holder_key: &HashOtsValidatorKey,
    ) -> Result<Self, HyperscaleBeaconError> {
        let sign_msg = compute_recovery_share_signing_message(
            chain_id,
            rotation_epoch,
            retry_nonce,
            subcommittee_id,
            dealer_index,
            share.holder_index,
            &holder_key.public_commitment,
            share.share_value,
            &share.blinding_shares,
            &share.share_blinding,
        );
        let signature = holder_key
            .try_sign_message(&sign_msg)
            .map_err(|_| HyperscaleBeaconError::WotsSigningFailed("recovery share WOTS+ sign"))?;
        Ok(Self {
            chain_id,
            rotation_epoch,
            retry_nonce,
            subcommittee_id,
            dealer_index,
            holder_index: share.holder_index,
            share_value: share.share_value,
            blinding_shares: share.blinding_shares,
            share_blinding: share.share_blinding,
            share_merkle_path: share.share_merkle_path.clone(),
            signature,
        })
    }
}

/// Fast barycentric Lagrange evaluator & degree-`< t` consistency checker over `F_(2^127 - 1)`
/// (`R15-CRIT-01`). Precomputes the `t` denominator inverses once (`O(t^2)`), then evaluates
/// all `4` polynomials (`P, Q0, Q1, Q2`) at `x = 0` and every extra point `x_k` (`k >= t`)
/// using prefix/suffix products with ZERO inversions per extra point!
fn verify_vss_degree_and_reconstruct_all(
    all_points: &[(u128, [u128; 4])],
    subcommittee_id: u8,
    dealer_index: u16,
) -> Result<[u128; 4], HyperscaleBeaconError> {
    if all_points.len() < BEACON_THRESHOLD_T {
        return Err(HyperscaleBeaconError::InvalidVssShare {
            subcommittee_id,
            dealer_index,
            holder_index: 0,
        });
    }
    let basis = &all_points[..BEACON_THRESHOLD_T];
    let t = basis.len();
    let mut weights = vec![0u128; t];
    for i in 0..t {
        let xi = basis[i].0;
        let mut den = 1u128;
        for (j, &(xj, _)) in basis.iter().enumerate() {
            if i == j {
                continue;
            }
            den = mul_mod(den, sub_mod(xi, xj));
        }
        weights[i] = inv_mod(den).ok_or(HyperscaleBeaconError::InvalidVssShare {
            subcommittee_id,
            dealer_index,
            holder_index: (xi - 1) as u16,
        })?;
    }

    let mut pref = vec![1u128; t + 1];
    let mut suff = vec![1u128; t + 1];
    let eval_all_at = |target_x: u128, pref: &mut [u128], suff: &mut [u128]| -> [u128; 4] {
        pref[0] = 1;
        for i in 0..t {
            pref[i + 1] = mul_mod(pref[i], sub_mod(target_x, basis[i].0));
        }
        suff[t] = 1;
        for i in (0..t).rev() {
            suff[i] = mul_mod(suff[i + 1], sub_mod(target_x, basis[i].0));
        }
        let mut out = [0u128; 4];
        for i in 0..t {
            let li = mul_mod(mul_mod(pref[i], suff[i + 1]), weights[i]);
            for p in 0..4 {
                out[p] = add_mod(out[p], mul_mod(basis[i].1[p], li));
            }
        }
        out
    };

    // Verify exact degree-(t - 1) consistency for EVERY share beyond the first t points.
    for &(extra_x, extra_ys) in &all_points[t..] {
        let expected_ys = eval_all_at(extra_x, &mut pref, &mut suff);
        if expected_ys != extra_ys {
            return Err(HyperscaleBeaconError::InvalidVssShare {
                subcommittee_id,
                dealer_index,
                holder_index: (extra_x - 1) as u16,
            });
        }
    }

    Ok(eval_all_at(0, &mut pref, &mut suff))
}

/// Evaluate polynomial `coeffs` (`coeffs[0] + coeffs[1]*x + ...`) at `x` over `F_(2^127 - 1)`.
fn eval_field_poly(coeffs: &[u128], x: u128) -> u128 {
    let mut acc = 0u128;
    for &c in coeffs.iter().rev() {
        acc = add_mod(mul_mod(acc, x), c);
    }
    acc
}

/// Derive a deterministic non-zero RLC challenge `r in F_(2^127 - 1) \ {0}` binding
/// `(vss_root, expected_commit)` for joint 4-polynomial Berlekamp-Welch decoding (`R16-CRIT-08`).
fn derive_vss_bw_rlc_challenge(vss_root: &[u8; 32], expected_commit: &[u8; 32]) -> u128 {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_BEACON_VSS_BW_RLC_V1");
    h.update(vss_root);
    h.update(expected_commit);
    let d = h.finalize();
    let v = u128::from_le_bytes(d[0..16].try_into().expect("16 bytes")) & ((1u128 << 127) - 1);
    if v == 0 || !is_canonical(v) { 1 } else { v }
}

/// Fault-tolerant Reed-Solomon / Berlekamp-Welch recovery decoder over `>= BEACON_BFT_QUORUM (171)`
/// Merkle-authenticated shares (`R16-CRIT-08`).
///
/// - Fast path: verifies exact degree `< 86` across all collected shares (`O(t^2)`).
/// - Error-correcting path: when `1..=floor((m - 86) / 2)` poisoned leaves exist (even among the
///   first 86 submitted shares!), runs Berlekamp-Welch on the joint RLC of `(P, Q0, Q1, Q2)`,
///   extracts all matching inliers, and succeeds iff `>= BEACON_BFT_QUORUM (171)` inliers uniquely
///   agree on exact degree-`< 86` polynomials `(P, Q0, Q1, Q2)`.
fn verify_vss_degree_and_reconstruct_bw(
    all_points: &[(u128, [u128; 4])],
    vss_root: &[u8; 32],
    expected_commit: &[u8; 32],
    subcommittee_id: u8,
    dealer_index: u16,
) -> Result<Option<[u128; 4]>, HyperscaleBeaconError> {
    if all_points.len() < BEACON_BFT_QUORUM {
        return Ok(None);
    }
    if let Ok(evals) = verify_vss_degree_and_reconstruct_all(all_points, subcommittee_id, dealer_index)
    {
        return Ok(Some(evals));
    }
    let m = all_points.len();
    let max_e = (m - BEACON_THRESHOLD_T) / 2;
    if max_e == 0 {
        return Ok(None);
    }
    let r = derive_vss_bw_rlc_challenge(vss_root, expected_commit);
    let r2 = mul_mod(r, r);
    let r3 = mul_mod(r2, r);
    let rlc_points: Vec<(u64, u128)> = all_points
        .iter()
        .map(|&(x, ys)| {
            let y_rlc = add_mod(
                add_mod(ys[0], mul_mod(r, ys[1])),
                add_mod(mul_mod(r2, ys[2]), mul_mod(r3, ys[3])),
            );
            (x as u64, y_rlc)
        })
        .collect();

    if let Some(r_coeffs) =
        crate::vault_recovery::berlekamp_welch_decode(&rlc_points, BEACON_THRESHOLD_T, max_e)
    {
        let mut inliers = Vec::with_capacity(m);
        for (&(x, ys), &(_, y_rlc)) in all_points.iter().zip(rlc_points.iter()) {
            if eval_field_poly(&r_coeffs, x) == y_rlc {
                inliers.push((x, ys));
            }
        }
        if inliers.len() >= BEACON_BFT_QUORUM {
            let evals = verify_vss_degree_and_reconstruct_all(
                &inliers,
                subcommittee_id,
                dealer_index,
            )?;
            return Ok(Some(evals));
        }
    }
    Ok(None)
}

/// Finalized `2f + 1` (`>= 171 / 256`) WOTS+-authenticated beacon output produced by one of the
/// `K = 10` sub-committees for `(chain_id, rotation_epoch, retry_nonce)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubCommitteeBeaconOutput {
    pub chain_id: u64,
    pub rotation_epoch: RotationEpoch,
    pub retry_nonce: u64,
    pub subcommittee_id: u8,
    /// Sub-committee field output `Gamma_{e,c} in F_(2^127 - 1)` (strictly `< PRIME_P`).
    pub field_output: PublicField,
    /// Canonical 256-bit sub-committee digest participating in the Strict All-K XOR combiner.
    pub output_digest: [u8; 32],
    /// Strictly ascending unique signer indices in `0..256` (length `>= 171`).
    pub signer_indices: Vec<u16>,
    /// Genuine per-signer WOTS+ [`ValidatorVoteSig`]s (parallel to `signer_indices`).
    pub vote_signatures: Vec<ValidatorVoteSig>,
}

impl SubCommitteeBeaconOutput {
    /// Bounded canonical wire serialization (checked `<= MAX_SUBCOMMITTEE_OUTPUT_WIRE_BYTES`).
    pub fn to_wire_bytes(&self) -> Result<Vec<u8>, HyperscaleBeaconError> {
        if self.signer_indices.len() != self.vote_signatures.len()
            || self.signer_indices.len() > BEACON_SUBCOMMITTEE_SIZE
        {
            return Err(HyperscaleBeaconError::InvalidSignerSet(
                "signer_indices and vote_signatures length mismatch or exceeds 256",
            ));
        }
        let mut prev_idx: Option<u16> = None;
        for &idx in &self.signer_indices {
            if (idx as usize) >= BEACON_SUBCOMMITTEE_SIZE {
                return Err(HyperscaleBeaconError::InvalidSignerSet(
                    "signer index >= 256",
                ));
            }
            if let Some(prev) = prev_idx {
                if idx <= prev {
                    return Err(HyperscaleBeaconError::InvalidSignerSet(
                        "signer_indices must be strictly ascending without duplicates",
                    ));
                }
            }
            prev_idx = Some(idx);
        }
        let mut out = Vec::with_capacity(75 + self.signer_indices.len() * 650);
        out.extend_from_slice(&self.chain_id.to_le_bytes());
        out.extend_from_slice(&self.rotation_epoch.0.to_le_bytes());
        out.extend_from_slice(&self.retry_nonce.to_le_bytes());
        out.push(self.subcommittee_id);
        out.extend_from_slice(&self.field_output.as_u128().to_le_bytes());
        out.extend_from_slice(&self.output_digest);
        out.extend_from_slice(&(self.signer_indices.len() as u16).to_le_bytes());
        for (&idx, sig) in self.signer_indices.iter().zip(self.vote_signatures.iter()) {
            out.extend_from_slice(&idx.to_le_bytes());
            encode_vote_sig(sig, &mut out)?;
            if out.len() > MAX_SUBCOMMITTEE_OUTPUT_WIRE_BYTES {
                return Err(HyperscaleBeaconError::WirePayloadTooLarge {
                    max: MAX_SUBCOMMITTEE_OUTPUT_WIRE_BYTES,
                    actual: out.len(),
                });
            }
        }
        Ok(out)
    }

    /// Strictly bounded wire decoder rejecting oversized, truncated, non-canonical, out-of-range,
    /// duplicate, or unsorted payloads immediately at decode time (`LOW-01`).
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, HyperscaleBeaconError> {
        if bytes.len() > MAX_SUBCOMMITTEE_OUTPUT_WIRE_BYTES {
            return Err(HyperscaleBeaconError::WirePayloadTooLarge {
                max: MAX_SUBCOMMITTEE_OUTPUT_WIRE_BYTES,
                actual: bytes.len(),
            });
        }
        let header_len = 75usize;
        if bytes.len() < header_len {
            return Err(HyperscaleBeaconError::WireDecodeError(
                "SubCommitteeBeaconOutput truncated header",
            ));
        }
        let chain_id = u64::from_le_bytes(bytes[0..8].try_into().expect("8 bytes"));
        let rotation_epoch = RotationEpoch(u64::from_le_bytes(
            bytes[8..16].try_into().expect("8 bytes"),
        ));
        let retry_nonce = u64::from_le_bytes(bytes[16..24].try_into().expect("8 bytes"));
        let subcommittee_id = bytes[24];
        if (subcommittee_id as usize) >= BEACON_SUBCOMMITTEES_K {
            return Err(HyperscaleBeaconError::SubcommitteeOutOfRange(
                subcommittee_id,
            ));
        }
        let raw_field = u128::from_le_bytes(bytes[25..41].try_into().expect("16 bytes"));
        let field_output = PublicField::new(raw_field)
            .map_err(|_| HyperscaleBeaconError::NonCanonicalFieldElement)?;
        let mut output_digest = [0u8; 32];
        output_digest.copy_from_slice(&bytes[41..73]);
        let signer_count = u16::from_le_bytes([bytes[73], bytes[74]]) as usize;
        if signer_count > BEACON_SUBCOMMITTEE_SIZE {
            return Err(HyperscaleBeaconError::InvalidSignerSet(
                "decoded signer_count exceeds 256",
            ));
        }

        let mut signer_indices = Vec::with_capacity(signer_count);
        let mut vote_signatures = Vec::with_capacity(signer_count);
        let mut off = header_len;
        let mut prev_idx: Option<u16> = None;
        for _ in 0..signer_count {
            if bytes.len().saturating_sub(off) < 2 {
                return Err(HyperscaleBeaconError::WireDecodeError(
                    "SubCommitteeBeaconOutput truncated signer index",
                ));
            }
            let idx = u16::from_le_bytes([bytes[off], bytes[off + 1]]);
            off += 2;
            // LOW-01: Enforce idx < 256 and strict ascending order at decode time!
            if (idx as usize) >= BEACON_SUBCOMMITTEE_SIZE {
                return Err(HyperscaleBeaconError::InvalidSignerSet(
                    "decoded signer index >= 256",
                ));
            }
            if let Some(prev) = prev_idx {
                if idx <= prev {
                    return Err(HyperscaleBeaconError::InvalidSignerSet(
                        "decoded signer_indices must be strictly ascending without duplicates",
                    ));
                }
            }
            prev_idx = Some(idx);
            let sig = decode_vote_sig(bytes, &mut off)?;
            signer_indices.push(idx);
            vote_signatures.push(sig);
        }
        if off != bytes.len() {
            return Err(HyperscaleBeaconError::WireDecodeError(
                "SubCommitteeBeaconOutput trailing bytes after signatures",
            ));
        }

        Ok(Self {
            chain_id,
            rotation_epoch,
            retry_nonce,
            subcommittee_id,
            field_output,
            output_digest,
            signer_indices,
            vote_signatures,
        })
    }
}

/// Quorum-signed (`>= 2f + 1 = 171`) WOTS+ abort certificate authorizing
/// [`HyperscaleBeaconCluster::abort_and_retry`] after `reveal_deadline_secs` (`CRIT-06`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BeaconAbortCertificate {
    pub chain_id: u64,
    pub rotation_epoch: RotationEpoch,
    pub retry_nonce: u64,
    pub subcommittee_id: u8,
    pub reveal_deadline_secs: u64,
    /// Strictly ascending unique member indices of locked-commitment non-revealers in `subcommittee_id`.
    pub accused_non_revealers: Vec<u16>,
    /// Strictly ascending unique quorum signer indices (`>= 171`) in `subcommittee_id`.
    pub signer_indices: Vec<u16>,
    /// Genuine WOTS+ signatures matching `signer_indices`.
    pub signatures: Vec<ValidatorVoteSig>,
}

/// Slashing record emitted for a non-revealing dealer when a sub-committee aborts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BeaconSlashRecord {
    pub rotation_epoch: RotationEpoch,
    pub retry_nonce: u64,
    pub subcommittee_id: u8,
    pub member_index: u16,
    pub offender_pubkey: [u8; 32],
}

/// Receipt returned when an incomplete beacon attempt aborts, slashes proven non-revealers,
/// clears all partial outputs/commitments/reveals, and deterministically advances `retry_nonce`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BeaconRetryReceipt {
    pub rotation_epoch: RotationEpoch,
    pub aborted_retry_nonce: u64,
    pub next_retry_nonce: u64,
    pub slashed_offenders: Vec<BeaconSlashRecord>,
}

/// Finalized Strict All-`K` (`10 / 10`) `VernamBeacon` output for a `RotationEpoch`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FinalizedHyperscaleBeacon {
    pub chain_id: u64,
    pub rotation_epoch: RotationEpoch,
    pub retry_nonce: u64,
    /// Algebraic sum `sum_{c=0..10} Gamma_{e,c} mod (2^127 - 1)`.
    pub gamma_field: PublicField,
    /// Bitwise XOR of all 10 finalized sub-committee digests (`XOR_{c=0..10} digest_c`).
    pub xor_combined_digest: [u8; 32],
    /// Final domain-separated 256-bit beacon randomness seed used for sortition & custody pinning.
    pub beacon_seed: [u8; 32],
    /// Number of finalized sub-committees (always strictly `10`).
    pub finalized_subcommittees: u8,
    /// Soundness security level in bits at `beta = 0.20` (`201` -> `<= 2^-201.3`).
    pub soundness_bits_beta_20: u32,
}

impl FinalizedHyperscaleBeacon {
    /// Verify a [`LivenessGlassBreakProof`] directly against this finalized beacon, authenticating
    /// BOTH `stalled_rotation_epoch` (from `anchored_global_ckpt.timestamp_secs`) AND
    /// `reconstitution_rotation_epoch` + `beacon_randomness` (from `self`, `H-04`).
    pub fn verify_liveness_glass_break(
        &self,
        proof: &LivenessGlassBreakProof,
        expected_fixed_m: u16,
        expected_global_root: &[u8; 32],
    ) -> Result<(), HyperscaleDasError> {
        let expected_stalled_epoch =
            rotation_epoch_for_timestamp(proof.anchored_global_ckpt.timestamp_secs);
        proof.verify(
            expected_fixed_m,
            expected_global_root,
            expected_stalled_epoch,
            self.rotation_epoch,
            &self.beacon_seed,
        )
    }
}

/// `10 x 256` Strict All-`K` `VernamBeacon` coordinator (Blueprint v3 section 6.1).
///
/// Enforces:
/// - Exactly `K = 10` disjoint sub-committees of `N_b = 256` validators (`2,560` unique WOTS+
///   [`HashOtsPublicKey`]s registered inside [`ValidatorAuthRegistry`]),
/// - Two-phase commit-then-reveal (`HIGH-02`) + `t`-of-`N` (`86`-of-`256`) Shamir IT-VSS threshold
///   share recovery (`H-01`): ALL `10` sub-committees must lock `>= t = 86` WOTS+-signed dealer
///   commitments before `RevealPhase` opens; withholding IT-VSS dealers are deterministically
///   reconstructed by `>= 86` honest holders without aborting or biasing randomness,
/// - Genuine WOTS+ vote authentication (`CRIT-04`) with single-use leaf anti-reuse tracking:
///   each sub-committee requires `>= 2f + 1 = 171` verified distinct unslashed member WOTS+ signatures,
/// - Strict All-`K` Finalization: outputs a beacon IF AND ONLY IF all `10 / 10` sub-committees
///   finalize valid `2f + 1` outputs; any abort requires a `2f + 1` WOTS+-signed
///   [`BeaconAbortCertificate`] after `reveal_deadline_secs` naming ALL committed non-revealers in
///   its sub-committee, slashes missing dealers across ALL unfinalized sub-committees, permanently
///   bans slashed members from future retries in this epoch, and bounds retries (`H-01`).
#[derive(Debug)]
pub struct HyperscaleBeaconCluster {
    chain_id: u64,
    rotation_epoch: RotationEpoch,
    retry_nonce: u64,
    phase: BeaconRoundPhase,
    reveal_deadline_secs: u64,
    consensus_time_secs: u64,
    subcommittees: Vec<Vec<HashOtsPublicKey>>,
    subcommittee_key_roots: Vec<Vec<[u8; 32]>>,
    auth_registry: ValidatorAuthRegistry,
    dealer_commitments: [Vec<Option<[u8; 32]>>; BEACON_SUBCOMMITTEES_K],
    dealer_vss_roots: [Vec<Option<[u8; 32]>>; BEACON_SUBCOMMITTEES_K],
    dealer_recovery_shares:
        [Vec<BTreeMap<u16, (PublicField, [PublicField; 3])>>; BEACON_SUBCOMMITTEES_K],
    dealer_reveals: [Vec<Option<PublicField>>; BEACON_SUBCOMMITTEES_K],
    finalized_outputs: [Option<SubCommitteeBeaconOutput>; BEACON_SUBCOMMITTEES_K],
    slashed_members: [[bool; BEACON_SUBCOMMITTEE_SIZE]; BEACON_SUBCOMMITTEES_K],
    used_wots_leaves: BTreeMap<(ValidatorId, u32), [u8; 32]>,
    slash_log: Vec<BeaconSlashRecord>,
    /// When `true`, legacy non-VSS `submit_dealer_commitment` is rejected in favor of
    /// mandatory Phase-1 VSS share commitments (`R16-CRIT-08`).
    require_vss_commitments: bool,
}

impl HyperscaleBeaconCluster {
    /// Construct a new `10 x 256` Strict All-`K` beacon cluster from genuine per-validator WOTS+
    /// [`HashOtsPublicKey`]s, verifying all `2,560` validator IDs and 32-byte key commitments are
    /// pairwise distinct across all 10 sub-committees.
    pub fn new(
        chain_id: u64,
        rotation_epoch: RotationEpoch,
        subcommittees: Vec<Vec<HashOtsPublicKey>>,
    ) -> Result<Self, HyperscaleBeaconError> {
        if subcommittees.len() != BEACON_SUBCOMMITTEES_K {
            return Err(HyperscaleBeaconError::InvalidSubcommitteeCount {
                expected: BEACON_SUBCOMMITTEES_K,
                actual: subcommittees.len(),
            });
        }
        let mut seen_ids = BTreeSet::new();
        let mut seen_roots = BTreeSet::new();
        let mut auth_registry = ValidatorAuthRegistry::new();
        let mut subcommittee_key_roots = Vec::with_capacity(BEACON_SUBCOMMITTEES_K);

        for (c, members) in subcommittees.iter().enumerate() {
            if members.len() != BEACON_SUBCOMMITTEE_SIZE {
                return Err(HyperscaleBeaconError::InvalidSubcommitteeSize {
                    subcommittee_id: c,
                    expected: BEACON_SUBCOMMITTEE_SIZE,
                    actual: members.len(),
                });
            }
            let mut roots = Vec::with_capacity(BEACON_SUBCOMMITTEE_SIZE);
            for pk in members {
                validate_ots_pubkey(pk)?;
                if !seen_ids.insert(pk.validator_id) {
                    return Err(HyperscaleBeaconError::DuplicateValidatorId(pk.validator_id));
                }
                let root = pk.key_root();
                if !seen_roots.insert(root) {
                    return Err(HyperscaleBeaconError::DuplicateValidatorPubkey(root));
                }
                auth_registry.register_public_key(pk.clone());
                roots.push(root);
            }
            subcommittee_key_roots.push(roots);
        }

        Ok(Self {
            chain_id,
            rotation_epoch,
            retry_nonce: 0,
            phase: BeaconRoundPhase::CommitPhase,
            reveal_deadline_secs: 0,
            consensus_time_secs: 0,
            subcommittees,
            subcommittee_key_roots,
            auth_registry,
            dealer_commitments: core::array::from_fn(|_| vec![None; BEACON_SUBCOMMITTEE_SIZE]),
            dealer_vss_roots: core::array::from_fn(|_| vec![None; BEACON_SUBCOMMITTEE_SIZE]),
            dealer_recovery_shares: core::array::from_fn(|_| {
                vec![BTreeMap::new(); BEACON_SUBCOMMITTEE_SIZE]
            }),
            dealer_reveals: core::array::from_fn(|_| vec![None; BEACON_SUBCOMMITTEE_SIZE]),
            finalized_outputs: core::array::from_fn(|_| None),
            slashed_members: [[false; BEACON_SUBCOMMITTEE_SIZE]; BEACON_SUBCOMMITTEES_K],
            used_wots_leaves: BTreeMap::new(),
            slash_log: Vec::new(),
            require_vss_commitments: false,
        })
    }

    /// Construct a production `10 x 256` Strict All-`K` beacon cluster with mandatory Phase-1
    /// IT-VSS commitments enabled (rejecting legacy non-VSS `submit_dealer_commitment`, `R16-CRIT-08`).
    pub fn new_strict_vss(
        chain_id: u64,
        rotation_epoch: RotationEpoch,
        subcommittees: Vec<Vec<HashOtsPublicKey>>,
    ) -> Result<Self, HyperscaleBeaconError> {
        let mut cluster = Self::new(chain_id, rotation_epoch, subcommittees)?;
        cluster.require_vss_commitments = true;
        Ok(cluster)
    }

    /// Enable or disable mandatory Phase-1 IT-VSS commitments (`R16-CRIT-08`).
    pub fn set_require_vss_commitments(&mut self, require: bool) {
        self.require_vss_commitments = require;
    }

    pub const fn chain_id(&self) -> u64 {
        self.chain_id
    }

    pub const fn rotation_epoch(&self) -> RotationEpoch {
        self.rotation_epoch
    }

    pub const fn retry_nonce(&self) -> u64 {
        self.retry_nonce
    }

    pub const fn phase(&self) -> BeaconRoundPhase {
        self.phase
    }

    pub const fn reveal_deadline_secs(&self) -> u64 {
        self.reveal_deadline_secs
    }

    pub const fn consensus_time_secs(&self) -> u64 {
        self.consensus_time_secs
    }

    /// Monotonically advance the beacon cluster's consensus clock (`R17-CRIT-06`) so direct
    /// dealer reveals arriving at or after `reveal_deadline_secs` are strictly rejected.
    pub fn advance_consensus_time(&mut self, now_secs: u64) {
        if now_secs > self.consensus_time_secs {
            self.consensus_time_secs = now_secs;
        }
    }

    pub fn finalized_count(&self) -> usize {
        self.finalized_outputs.iter().filter(|o| o.is_some()).count()
    }

    pub fn committed_count(&self, subcommittee_id: u8) -> usize {
        self.dealer_commitments
            .get(subcommittee_id as usize)
            .map_or(0, |v| v.iter().filter(|c| c.is_some()).count())
    }

    pub fn revealed_count(&self, subcommittee_id: u8) -> usize {
        self.dealer_reveals
            .get(subcommittee_id as usize)
            .map_or(0, |v| v.iter().filter(|r| r.is_some()).count())
    }

    pub fn slash_log(&self) -> &[BeaconSlashRecord] {
        &self.slash_log
    }

    /// Returns `true` iff `(subcommittee_id, member_index)` has been slashed and banned for the
    /// remainder of this rotation epoch (`H-01`).
    pub fn is_member_slashed(&self, subcommittee_id: u8, member_index: u16) -> bool {
        let cid = subcommittee_id as usize;
        let idx = member_index as usize;
        if cid >= BEACON_SUBCOMMITTEES_K || idx >= BEACON_SUBCOMMITTEE_SIZE {
            return false;
        }
        self.slashed_members[cid][idx]
    }

    /// Return the number of remaining unslashed members in `subcommittee_id`.
    pub fn active_member_count(&self, subcommittee_id: u8) -> usize {
        let cid = subcommittee_id as usize;
        if cid >= BEACON_SUBCOMMITTEES_K {
            return 0;
        }
        self.slashed_members[cid].iter().filter(|&&s| !s).count()
    }

    /// Return the 32-byte WOTS+ key commitment roots of all `256` members of `subcommittee_id`.
    pub fn subcommittee_members(&self, subcommittee_id: u8) -> Option<&[[u8; 32]]> {
        self.subcommittee_key_roots
            .get(subcommittee_id as usize)
            .map(Vec::as_slice)
    }

    /// Return the registered [`HashOtsPublicKey`]s of all `256` members of `subcommittee_id`.
    pub fn subcommittee_public_keys(&self, subcommittee_id: u8) -> Option<&[HashOtsPublicKey]> {
        self.subcommittees
            .get(subcommittee_id as usize)
            .map(Vec::as_slice)
    }

    /// Verify one member's WOTS+ signature via [`ValidatorAuthRegistry`] and enforce single-use
    /// leaf anti-reuse (allowing only idempotent re-verification of the exact same message digest).
    fn verify_member_wots_sig(
        &self,
        subcommittee_id: u8,
        member_index: u16,
        msg_digest: &[u8; 32],
        sig: &ValidatorVoteSig,
        pending_leaves: &mut BTreeMap<(ValidatorId, u32), [u8; 32]>,
    ) -> Result<(), HyperscaleBeaconError> {
        let pk = &self.subcommittees[subcommittee_id as usize][member_index as usize];
        if sig.validator_id != pk.validator_id {
            return Err(HyperscaleBeaconError::InvalidVoteAuthentication {
                subcommittee_id,
                signer_index: member_index,
            });
        }
        let leaf_idx = extract_validated_wots_leaf(sig).map_err(|_| {
            HyperscaleBeaconError::InvalidVoteAuthentication {
                subcommittee_id,
                signer_index: member_index,
            }
        })?;
        if !self
            .auth_registry
            .verify_validator_vote_non_repudiable(pk.validator_id, msg_digest, sig)
        {
            return Err(HyperscaleBeaconError::InvalidVoteAuthentication {
                subcommittee_id,
                signer_index: member_index,
            });
        }
        let key = (pk.validator_id, leaf_idx);
        if let Some(prev_msg) = self.used_wots_leaves.get(&key) {
            if !ct_eq_32(prev_msg, msg_digest) {
                return Err(HyperscaleBeaconError::WotsLeafReused {
                    validator_id: pk.validator_id,
                    leaf_index: leaf_idx,
                });
            }
        }
        if let Some(prev_msg) = pending_leaves.get(&key) {
            if !ct_eq_32(prev_msg, msg_digest) {
                return Err(HyperscaleBeaconError::WotsLeafReused {
                    validator_id: pk.validator_id,
                    leaf_index: leaf_idx,
                });
            }
        }
        pending_leaves.insert(key, *msg_digest);
        Ok(())
    }

    /// Phase 1 (`HIGH-02`): Verify and lock a dealer's WOTS+-signed commitment before any reveal opens.
    pub fn submit_dealer_commitment(
        &mut self,
        msg: SignedDealerCommitment,
    ) -> Result<(), HyperscaleBeaconError> {
        if self.require_vss_commitments {
            return Err(HyperscaleBeaconError::InvalidPhase(
                "R16-CRIT-08: non-VSS dealer commitments are disabled; use submit_dealer_vss_commitment_verified",
            ));
        }
        if self.phase != BeaconRoundPhase::CommitPhase {
            return Err(HyperscaleBeaconError::InvalidPhase(
                "dealer commitments are only accepted during CommitPhase",
            ));
        }
        let cid = msg.subcommittee_id as usize;
        if cid >= BEACON_SUBCOMMITTEES_K {
            return Err(HyperscaleBeaconError::SubcommitteeOutOfRange(
                msg.subcommittee_id,
            ));
        }
        if (msg.member_index as usize) >= BEACON_SUBCOMMITTEE_SIZE {
            return Err(HyperscaleBeaconError::InvalidSignerSet(
                "dealer member_index >= 256",
            ));
        }
        // H-01: Permanently exclude slashed non-revealers from subsequent retries in this epoch.
        if self.slashed_members[cid][msg.member_index as usize] {
            return Err(HyperscaleBeaconError::DealerSlashed {
                subcommittee_id: msg.subcommittee_id,
                member_index: msg.member_index,
            });
        }
        if msg.chain_id != self.chain_id
            || msg.rotation_epoch != self.rotation_epoch
            || msg.retry_nonce != self.retry_nonce
        {
            return Err(HyperscaleBeaconError::ContextMismatch(
                "dealer commitment does not match active (chain_id, rotation_epoch, retry_nonce)",
            ));
        }
        let member_root = self.subcommittee_key_roots[cid][msg.member_index as usize];
        let sign_msg = compute_dealer_commitment_signing_message(
            self.chain_id,
            self.rotation_epoch,
            self.retry_nonce,
            msg.subcommittee_id,
            msg.member_index,
            &member_root,
            &msg.commitment,
        );
        let mut pending_leaves = BTreeMap::new();
        self.verify_member_wots_sig(
            msg.subcommittee_id,
            msg.member_index,
            &sign_msg,
            &msg.signature,
            &mut pending_leaves,
        )?;

        if let Some(existing) = self.dealer_commitments[cid][msg.member_index as usize] {
            if !ct_eq_32(&existing, &msg.commitment) {
                return Err(HyperscaleBeaconError::ConflictingDealerCommitment {
                    subcommittee_id: msg.subcommittee_id,
                    member_index: msg.member_index,
                });
            }
            self.used_wots_leaves.extend(pending_leaves);
            return Ok(());
        }
        self.used_wots_leaves.extend(pending_leaves);
        self.dealer_commitments[cid][msg.member_index as usize] = Some(msg.commitment);
        Ok(())
    }

    /// Phase 1 (IT-VSS, `H-01`): Verify and lock a dealer's WOTS+-signed commitment paired with
    /// its `t`-of-`N` (`86`-of-`256`) Shamir share Merkle root so honest holders can reconstruct
    /// the secret if the dealer withholds its reveal (eliminating selective-abort grinding!).
    pub fn submit_dealer_vss_commitment(
        &mut self,
        msg: SignedDealerVssCommitment,
    ) -> Result<(), HyperscaleBeaconError> {
        if self.phase != BeaconRoundPhase::CommitPhase {
            return Err(HyperscaleBeaconError::InvalidPhase(
                "dealer VSS commitments are only accepted during CommitPhase",
            ));
        }
        let cid = msg.subcommittee_id as usize;
        if cid >= BEACON_SUBCOMMITTEES_K {
            return Err(HyperscaleBeaconError::SubcommitteeOutOfRange(
                msg.subcommittee_id,
            ));
        }
        if (msg.member_index as usize) >= BEACON_SUBCOMMITTEE_SIZE {
            return Err(HyperscaleBeaconError::InvalidSignerSet(
                "dealer member_index >= 256",
            ));
        }
        if self.slashed_members[cid][msg.member_index as usize] {
            return Err(HyperscaleBeaconError::DealerSlashed {
                subcommittee_id: msg.subcommittee_id,
                member_index: msg.member_index,
            });
        }
        if msg.chain_id != self.chain_id
            || msg.rotation_epoch != self.rotation_epoch
            || msg.retry_nonce != self.retry_nonce
        {
            return Err(HyperscaleBeaconError::ContextMismatch(
                "dealer VSS commitment does not match active (chain_id, rotation_epoch, retry_nonce)",
            ));
        }
        if ct_eq_32(&msg.vss_shares_root, &[0u8; 32]) {
            return Err(HyperscaleBeaconError::InvalidVssShare {
                subcommittee_id: msg.subcommittee_id,
                dealer_index: msg.member_index,
                holder_index: 0,
            });
        }
        let member_root = self.subcommittee_key_roots[cid][msg.member_index as usize];
        let sign_msg = compute_vss_commitment_signing_message(
            self.chain_id,
            self.rotation_epoch,
            self.retry_nonce,
            msg.subcommittee_id,
            msg.member_index,
            &member_root,
            &msg.commitment,
            &msg.vss_shares_root,
        );
        let mut pending_leaves = BTreeMap::new();
        self.verify_member_wots_sig(
            msg.subcommittee_id,
            msg.member_index,
            &sign_msg,
            &msg.signature,
            &mut pending_leaves,
        )?;

        if let Some(existing) = self.dealer_commitments[cid][msg.member_index as usize] {
            let vss_matches = self.dealer_vss_roots[cid][msg.member_index as usize]
                .map_or(false, |r| ct_eq_32(&r, &msg.vss_shares_root));
            if !ct_eq_32(&existing, &msg.commitment) || !vss_matches {
                return Err(HyperscaleBeaconError::ConflictingDealerCommitment {
                    subcommittee_id: msg.subcommittee_id,
                    member_index: msg.member_index,
                });
            }
            self.used_wots_leaves.extend(pending_leaves);
            return Ok(());
        }
        self.used_wots_leaves.extend(pending_leaves);
        self.dealer_commitments[cid][msg.member_index as usize] = Some(msg.commitment);
        self.dealer_vss_roots[cid][msg.member_index as usize] = Some(msg.vss_shares_root);
        Ok(())
    }

    /// Phase 1 (Authenticated IT-VSS, `R16-CRIT-08`): Verify ALL 256 shares inside `bundle`
    /// match `vss_shares_root`, lie on exact degree-`< 86` polynomials `(P, Q0, Q1, Q2)`, and
    /// bind `(P(0), Q(0))` to `commitment` BEFORE locking the dealer's Phase-1 commitment!
    pub fn submit_dealer_vss_commitment_verified(
        &mut self,
        bundle: &VssDealerDealOutput,
    ) -> Result<(), HyperscaleBeaconError> {
        let sc = &bundle.signed_commitment;
        let cid = sc.subcommittee_id as usize;
        if cid >= BEACON_SUBCOMMITTEES_K {
            return Err(HyperscaleBeaconError::SubcommitteeOutOfRange(
                sc.subcommittee_id,
            ));
        }
        if (sc.member_index as usize) >= BEACON_SUBCOMMITTEE_SIZE {
            return Err(HyperscaleBeaconError::InvalidSignerSet(
                "dealer member_index >= 256",
            ));
        }
        let dealer_root = self.subcommittee_key_roots[cid][sc.member_index as usize];
        bundle.verify_all_shares(&dealer_root)?;
        self.submit_dealer_vss_commitment(sc.clone())
    }

    /// Lock all `K = 10` sub-committees' dealer commitments (requiring `>= t = 86` per
    /// sub-committee) and open `RevealPhase` with consensus deadline `reveal_deadline_secs`.
    pub fn open_reveal_phase(
        &mut self,
        reveal_deadline_secs: u64,
    ) -> Result<(), HyperscaleBeaconError> {
        if self.phase != BeaconRoundPhase::CommitPhase {
            return Err(HyperscaleBeaconError::InvalidPhase(
                "RevealPhase is already open",
            ));
        }
        if reveal_deadline_secs == 0 {
            return Err(HyperscaleBeaconError::InvalidPhase(
                "reveal_deadline_secs must be > 0",
            ));
        }
        for c in 0..BEACON_SUBCOMMITTEES_K {
            let have = self.committed_count(c as u8);
            if have < BEACON_THRESHOLD_T {
                return Err(HyperscaleBeaconError::InsufficientCommitments {
                    subcommittee_id: c as u8,
                    have,
                    need: BEACON_THRESHOLD_T,
                });
            }
        }
        self.phase = BeaconRoundPhase::RevealPhase;
        self.reveal_deadline_secs = reveal_deadline_secs;
        Ok(())
    }

    /// Phase 2a (`HIGH-02`, `R17-CRIT-06`): Verify a committed dealer's WOTS+-signed secret reveal
    /// against its locked Phase-1 commitment using the cluster's current `consensus_time_secs`,
    /// rejecting any reveal once consensus time reaches `reveal_deadline_secs`.
    pub fn submit_dealer_reveal(
        &mut self,
        msg: SignedDealerReveal,
    ) -> Result<(), HyperscaleBeaconError> {
        self.submit_dealer_reveal_at(msg, self.consensus_time_secs)
    }

    /// Phase 2a (`HIGH-02`, `R17-CRIT-06`): Verify a committed dealer's WOTS+-signed secret reveal
    /// at explicit consensus timestamp `now_secs`, strictly rejecting any direct reveal once
    /// `now_secs >= self.reveal_deadline_secs` or `self.consensus_time_secs >= self.reveal_deadline_secs`
    /// so a single Byzantine dealer can NEVER split partitions against `abort_and_retry` or
    /// `submit_recovery_share`.
    pub fn submit_dealer_reveal_at(
        &mut self,
        msg: SignedDealerReveal,
        now_secs: u64,
    ) -> Result<(), HyperscaleBeaconError> {
        if self.phase != BeaconRoundPhase::RevealPhase {
            return Err(HyperscaleBeaconError::InvalidPhase(
                "dealer reveals are only accepted during RevealPhase",
            ));
        }
        let effective_now = now_secs.max(self.consensus_time_secs);
        if effective_now >= self.reveal_deadline_secs {
            return Err(HyperscaleBeaconError::RevealWindowClosed {
                now: effective_now,
                deadline: self.reveal_deadline_secs,
            });
        }
        let cid = msg.subcommittee_id as usize;
        if cid >= BEACON_SUBCOMMITTEES_K {
            return Err(HyperscaleBeaconError::SubcommitteeOutOfRange(
                msg.subcommittee_id,
            ));
        }
        if (msg.member_index as usize) >= BEACON_SUBCOMMITTEE_SIZE {
            return Err(HyperscaleBeaconError::InvalidSignerSet(
                "dealer member_index >= 256",
            ));
        }
        if self.slashed_members[cid][msg.member_index as usize] {
            return Err(HyperscaleBeaconError::DealerSlashed {
                subcommittee_id: msg.subcommittee_id,
                member_index: msg.member_index,
            });
        }
        if msg.chain_id != self.chain_id
            || msg.rotation_epoch != self.rotation_epoch
            || msg.retry_nonce != self.retry_nonce
        {
            return Err(HyperscaleBeaconError::ContextMismatch(
                "dealer reveal does not match active (chain_id, rotation_epoch, retry_nonce)",
            ));
        }
        if !is_canonical(msg.secret.as_u128()) {
            return Err(HyperscaleBeaconError::NonCanonicalFieldElement);
        }
        let expected_commit = self.dealer_commitments[cid][msg.member_index as usize].ok_or(
            HyperscaleBeaconError::DealerNotCommitted {
                subcommittee_id: msg.subcommittee_id,
                member_index: msg.member_index,
            },
        )?;
        let member_root = self.subcommittee_key_roots[cid][msg.member_index as usize];
        if !verify_dealer_reveal(
            self.chain_id,
            self.rotation_epoch,
            self.retry_nonce,
            msg.subcommittee_id,
            &member_root,
            msg.secret,
            &msg.blinding,
            &expected_commit,
        ) {
            return Err(HyperscaleBeaconError::InvalidDealerReveal {
                subcommittee_id: msg.subcommittee_id,
                member_index: msg.member_index,
            });
        }
        let sign_msg = compute_dealer_reveal_signing_message(
            self.chain_id,
            self.rotation_epoch,
            self.retry_nonce,
            msg.subcommittee_id,
            msg.member_index,
            &member_root,
            msg.secret,
            &msg.blinding,
        );
        let mut pending_leaves = BTreeMap::new();
        self.verify_member_wots_sig(
            msg.subcommittee_id,
            msg.member_index,
            &sign_msg,
            &msg.signature,
            &mut pending_leaves,
        )?;
        if let Some(existing) = self.dealer_reveals[cid][msg.member_index as usize] {
            if existing != msg.secret {
                return Err(HyperscaleBeaconError::InvalidDealerReveal {
                    subcommittee_id: msg.subcommittee_id,
                    member_index: msg.member_index,
                });
            }
        }
        self.used_wots_leaves.extend(pending_leaves);
        if effective_now > self.consensus_time_secs {
            self.consensus_time_secs = effective_now;
        }
        self.dealer_reveals[cid][msg.member_index as usize] = Some(msg.secret);
        Ok(())
    }

    /// Phase 2a-VSS (`H-01`, `R15-CRIT-01`): Submit an unslashed holder's WOTS+-signed Shamir
    /// recovery share for a committed IT-VSS dealer who withheld its direct reveal past
    /// `self.reveal_deadline_secs`.
    ///
    /// Security invariants (`R15-CRIT-01`):
    /// 1. Enforces `now_secs >= self.reveal_deadline_secs` BEFORE accepting recovery shares or
    ///    slashing/banning the dealer (zero premature slashing during the open reveal window).
    /// 2. Requires `>= BEACON_BFT_QUORUM (171 = 2f + 1 = f + t)` Merkle-verified shares with exact
    ///    degree-`< BEACON_THRESHOLD_T (86)` polynomial consistency across ALL collected shares for
    ///    both `P(X)` and blinding polynomials `Q0, Q1, Q2`. By the Reed-Solomon uniqueness bound
    ///    (`2 * 171 - 256 = 86 = t`), at most ONE degree-`< 86` polynomial can match `>= 171` of
    ///    the `256` committed leaves, eliminating subset divergence across honest validators!
    /// 3. Cryptographically binds `P(0)` and reconstructed `blinding = (Q0(0), Q1(0), Q2(0))`
    ///    directly to the dealer's Phase-1 `commitment` via `verify_dealer_reveal`, eliminating
    ///    2-value randomness grinding / equivocation between direct reveal and VSS recovery!
    /// 4. Validates degree consistency and commitment binding on a temporary view strictly BEFORE
    ///    mutating `shares_map`, `used_wots_leaves`, `dealer_reveals`, or `slashed_members`
    ///    (zero state poisoning on error!).
    pub fn submit_recovery_share(
        &mut self,
        msg: SignedDealerRecoveryShare,
        now_secs: u64,
    ) -> Result<Option<PublicField>, HyperscaleBeaconError> {
        if self.phase != BeaconRoundPhase::RevealPhase {
            return Err(HyperscaleBeaconError::InvalidPhase(
                "recovery shares are only accepted during RevealPhase",
            ));
        }
        if now_secs < self.reveal_deadline_secs {
            return Err(HyperscaleBeaconError::RevealDeadlineNotReached {
                now: now_secs,
                deadline: self.reveal_deadline_secs,
            });
        }
        let cid = msg.subcommittee_id as usize;
        if cid >= BEACON_SUBCOMMITTEES_K {
            return Err(HyperscaleBeaconError::SubcommitteeOutOfRange(
                msg.subcommittee_id,
            ));
        }
        if (msg.dealer_index as usize) >= BEACON_SUBCOMMITTEE_SIZE
            || (msg.holder_index as usize) >= BEACON_SUBCOMMITTEE_SIZE
        {
            return Err(HyperscaleBeaconError::InvalidSignerSet(
                "dealer_index or holder_index >= 256",
            ));
        }
        if self.slashed_members[cid][msg.holder_index as usize] {
            return Err(HyperscaleBeaconError::DealerSlashed {
                subcommittee_id: msg.subcommittee_id,
                member_index: msg.holder_index,
            });
        }
        if msg.chain_id != self.chain_id
            || msg.rotation_epoch != self.rotation_epoch
            || msg.retry_nonce != self.retry_nonce
        {
            return Err(HyperscaleBeaconError::ContextMismatch(
                "recovery share does not match active (chain_id, rotation_epoch, retry_nonce)",
            ));
        }
        if !is_canonical(msg.share_value.as_u128())
            || msg
                .blinding_shares
                .iter()
                .any(|bs| !is_canonical(bs.as_u128()))
        {
            return Err(HyperscaleBeaconError::NonCanonicalFieldElement);
        }
        let expected_commit = self.dealer_commitments[cid][msg.dealer_index as usize].ok_or(
            HyperscaleBeaconError::DealerNotCommitted {
                subcommittee_id: msg.subcommittee_id,
                member_index: msg.dealer_index,
            },
        )?;
        let expected_vss_root = self.dealer_vss_roots[cid][msg.dealer_index as usize].ok_or(
            HyperscaleBeaconError::DealerNotCommitted {
                subcommittee_id: msg.subcommittee_id,
                member_index: msg.dealer_index,
            },
        )?;
        if msg.share_merkle_path.len() != BEACON_VSS_TREE_DEPTH {
            return Err(HyperscaleBeaconError::InvalidVssShare {
                subcommittee_id: msg.subcommittee_id,
                dealer_index: msg.dealer_index,
                holder_index: msg.holder_index,
            });
        }
        let share_leaf = compute_vss_share_leaf(
            self.chain_id,
            self.rotation_epoch,
            self.retry_nonce,
            msg.subcommittee_id,
            msg.dealer_index,
            msg.holder_index,
            msg.share_value,
            &msg.blinding_shares,
            &msg.share_blinding,
        );
        let folded_root = fold_merkle_path_slice(
            share_leaf,
            msg.holder_index as usize,
            &msg.share_merkle_path,
        )
        .map_err(|_| HyperscaleBeaconError::InvalidVssShare {
            subcommittee_id: msg.subcommittee_id,
            dealer_index: msg.dealer_index,
            holder_index: msg.holder_index,
        })?;
        if !ct_eq_32(&folded_root, &expected_vss_root) {
            return Err(HyperscaleBeaconError::InvalidVssShare {
                subcommittee_id: msg.subcommittee_id,
                dealer_index: msg.dealer_index,
                holder_index: msg.holder_index,
            });
        }
        let holder_root = self.subcommittee_key_roots[cid][msg.holder_index as usize];
        let sign_msg = compute_recovery_share_signing_message(
            self.chain_id,
            self.rotation_epoch,
            self.retry_nonce,
            msg.subcommittee_id,
            msg.dealer_index,
            msg.holder_index,
            &holder_root,
            msg.share_value,
            &msg.blinding_shares,
            &msg.share_blinding,
        );
        let mut pending_leaves = BTreeMap::new();
        self.verify_member_wots_sig(
            msg.subcommittee_id,
            msg.holder_index,
            &sign_msg,
            &msg.signature,
            &mut pending_leaves,
        )?;

        let share_tuple = (msg.share_value, msg.blinding_shares);
        let existing_shares = &self.dealer_recovery_shares[cid][msg.dealer_index as usize];
        if let Some(&prev_tuple) = existing_shares.get(&msg.holder_index) {
            if prev_tuple != share_tuple {
                return Err(HyperscaleBeaconError::InvalidVssShare {
                    subcommittee_id: msg.subcommittee_id,
                    dealer_index: msg.dealer_index,
                    holder_index: msg.holder_index,
                });
            }
            self.used_wots_leaves.extend(pending_leaves);
            return Ok(self.dealer_reveals[cid][msg.dealer_index as usize]);
        }

        // R16-CRIT-08: Never lock onto the first 86 submitted shares or reject honest shares
        // when poisoned leaves exist among the first 86! Collect ALL Merkle-authenticated shares
        // (up to 256) and run fault-tolerant Berlekamp-Welch decoding once >= BEACON_BFT_QUORUM
        // (171) shares are present, requiring >= 171 agreeing degree-< 86 inliers + commitment bind!
        let candidate_count = existing_shares.len() + 1;
        let mut reconstructed_opt: Option<PublicField> = None;

        if candidate_count >= BEACON_BFT_QUORUM {
            let mut all_points: Vec<(u128, [u128; 4])> = Vec::with_capacity(candidate_count);
            let mut inserted = false;
            for (&h, &(sv, bs)) in existing_shares.iter() {
                if !inserted && msg.holder_index < h {
                    all_points.push((
                        (msg.holder_index as u128) + 1,
                        [
                            msg.share_value.as_u128(),
                            msg.blinding_shares[0].as_u128(),
                            msg.blinding_shares[1].as_u128(),
                            msg.blinding_shares[2].as_u128(),
                        ],
                    ));
                    inserted = true;
                }
                all_points.push((
                    (h as u128) + 1,
                    [
                        sv.as_u128(),
                        bs[0].as_u128(),
                        bs[1].as_u128(),
                        bs[2].as_u128(),
                    ],
                ));
            }
            if !inserted {
                all_points.push((
                    (msg.holder_index as u128) + 1,
                    [
                        msg.share_value.as_u128(),
                        msg.blinding_shares[0].as_u128(),
                        msg.blinding_shares[1].as_u128(),
                        msg.blinding_shares[2].as_u128(),
                    ],
                ));
            }

            if let Some(evals_at_zero) = verify_vss_degree_and_reconstruct_bw(
                &all_points,
                &expected_vss_root,
                &expected_commit,
                msg.subcommittee_id,
                msg.dealer_index,
            )? {
                let reconstructed = PublicField::new(evals_at_zero[0])
                    .map_err(|_| HyperscaleBeaconError::NonCanonicalFieldElement)?;
                let reconstructed_blinding = reassemble_blinding_from_field_limbs([
                    evals_at_zero[1],
                    evals_at_zero[2],
                    evals_at_zero[3],
                ])
                .ok_or(HyperscaleBeaconError::InvalidVssShare {
                    subcommittee_id: msg.subcommittee_id,
                    dealer_index: msg.dealer_index,
                    holder_index: msg.holder_index,
                })?;
                let dealer_root = self.subcommittee_key_roots[cid][msg.dealer_index as usize];
                if !verify_dealer_reveal(
                    self.chain_id,
                    self.rotation_epoch,
                    self.retry_nonce,
                    msg.subcommittee_id,
                    &dealer_root,
                    reconstructed,
                    &reconstructed_blinding,
                    &expected_commit,
                ) {
                    return Err(HyperscaleBeaconError::InvalidVssShare {
                        subcommittee_id: msg.subcommittee_id,
                        dealer_index: msg.dealer_index,
                        holder_index: msg.holder_index,
                    });
                }
                if let Some(existing_reveal) = self.dealer_reveals[cid][msg.dealer_index as usize] {
                    if existing_reveal != reconstructed {
                        return Err(HyperscaleBeaconError::InvalidVssShare {
                            subcommittee_id: msg.subcommittee_id,
                            dealer_index: msg.dealer_index,
                            holder_index: msg.holder_index,
                        });
                    }
                }
                reconstructed_opt = Some(reconstructed);
            }
        }

        // Atomic commit ONLY after all degree-consistency & commitment-binding checks succeed!
        self.used_wots_leaves.extend(pending_leaves);
        if now_secs > self.consensus_time_secs {
            self.consensus_time_secs = now_secs;
        }
        self.dealer_recovery_shares[cid][msg.dealer_index as usize]
            .insert(msg.holder_index, share_tuple);

        let Some(reconstructed) = reconstructed_opt else {
            return Ok(None);
        };

        // R17-CRIT-06: `>= 2f + 1` (171, including `>= f + 1` honest) unslashed holders signed
        // valid post-deadline recovery shares for `dealer_index`. Deterministically populate the
        // reconstructed secret AND slash/ban the dealer even if a selective reveal had populated
        // `dealer_reveals` locally, guaranteeing identical slashing across all partitions!
        self.dealer_reveals[cid][msg.dealer_index as usize] = Some(reconstructed);
        if !self.slashed_members[cid][msg.dealer_index as usize] {
            self.slashed_members[cid][msg.dealer_index as usize] = true;
            self.slash_log.push(BeaconSlashRecord {
                rotation_epoch: self.rotation_epoch,
                retry_nonce: self.retry_nonce,
                subcommittee_id: msg.subcommittee_id,
                member_index: msg.dealer_index,
                offender_pubkey: self.subcommittee_key_roots[cid][msg.dealer_index as usize],
            });
        }
        Ok(Some(reconstructed))
    }

    /// Deterministically compute the expected `field_output` for `subcommittee_id` from all
    /// locked dealer reveals. Returns `Ok(None)` if any locked dealer has not yet revealed.
    pub fn expected_subcommittee_field_output(
        &self,
        subcommittee_id: u8,
    ) -> Result<Option<PublicField>, HyperscaleBeaconError> {
        let cid = subcommittee_id as usize;
        if cid >= BEACON_SUBCOMMITTEES_K {
            return Err(HyperscaleBeaconError::SubcommitteeOutOfRange(
                subcommittee_id,
            ));
        }
        if self.phase != BeaconRoundPhase::RevealPhase {
            return Ok(None);
        }
        let mut sum = 0u128;
        let mut committed = 0usize;
        for m in 0..BEACON_SUBCOMMITTEE_SIZE {
            if self.dealer_commitments[cid][m].is_some() {
                committed += 1;
                let Some(secret) = self.dealer_reveals[cid][m] else {
                    return Ok(None);
                };
                sum = add_mod(sum, secret.as_u128());
            }
        }
        if committed < BEACON_THRESHOLD_T {
            return Ok(None);
        }
        let field = PublicField::new(sum)
            .map_err(|_| HyperscaleBeaconError::NonCanonicalFieldElement)?;
        Ok(Some(field))
    }

    /// Phase 2b (`CRIT-04` + `HIGH-02`): Verify and record one sub-committee's `2f + 1` (`>= 171`)
    /// WOTS+-authenticated beacon output, strictly verifying `field_output` equals the
    /// deterministic sum of all locked committed dealer reveals in `subcommittee_id`.
    pub fn submit_subcommittee_output(
        &mut self,
        output: SubCommitteeBeaconOutput,
    ) -> Result<(), HyperscaleBeaconError> {
        if self.phase != BeaconRoundPhase::RevealPhase {
            return Err(HyperscaleBeaconError::InvalidPhase(
                "sub-committee outputs are only accepted during RevealPhase",
            ));
        }
        let cid = output.subcommittee_id as usize;
        if cid >= BEACON_SUBCOMMITTEES_K {
            return Err(HyperscaleBeaconError::SubcommitteeOutOfRange(
                output.subcommittee_id,
            ));
        }
        if output.chain_id != self.chain_id
            || output.rotation_epoch != self.rotation_epoch
            || output.retry_nonce != self.retry_nonce
        {
            return Err(HyperscaleBeaconError::ContextMismatch(
                "sub-committee output does not match active (chain_id, rotation_epoch, retry_nonce)",
            ));
        }
        if !is_canonical(output.field_output.as_u128()) {
            return Err(HyperscaleBeaconError::NonCanonicalFieldElement);
        }

        // HIGH-02: Require all locked commitments in this sub-committee to be revealed and match.
        let expected_field = match self.expected_subcommittee_field_output(output.subcommittee_id)? {
            Some(f) => f,
            None => {
                return Err(HyperscaleBeaconError::IncompleteDealerReveals {
                    subcommittee_id: output.subcommittee_id,
                    revealed: self.revealed_count(output.subcommittee_id),
                    committed: self.committed_count(output.subcommittee_id),
                });
            }
        };
        if output.field_output != expected_field {
            return Err(HyperscaleBeaconError::FieldOutputMismatch {
                subcommittee_id: output.subcommittee_id,
            });
        }

        let expected_digest = compute_subcommittee_output_digest(
            self.chain_id,
            self.rotation_epoch,
            self.retry_nonce,
            output.subcommittee_id,
            output.field_output,
        );
        if !ct_eq_32(&output.output_digest, &expected_digest) {
            return Err(HyperscaleBeaconError::ContextMismatch(
                "sub-committee output_digest mismatch",
            ));
        }

        if output.signer_indices.len() != output.vote_signatures.len() {
            return Err(HyperscaleBeaconError::InvalidSignerSet(
                "signer_indices and vote_signatures length mismatch",
            ));
        }
        if output.signer_indices.len() < BEACON_BFT_QUORUM {
            return Err(HyperscaleBeaconError::InsufficientQuorum {
                have: output.signer_indices.len(),
                need: BEACON_BFT_QUORUM,
            });
        }
        if output.signer_indices.len() > BEACON_SUBCOMMITTEE_SIZE {
            return Err(HyperscaleBeaconError::InvalidSignerSet(
                "signer count exceeds 256",
            ));
        }

        let member_roots = &self.subcommittee_key_roots[cid];
        let mut prev_idx: Option<u16> = None;
        let mut pending_leaves = BTreeMap::new();
        for (&idx, sig) in output
            .signer_indices
            .iter()
            .zip(output.vote_signatures.iter())
        {
            if (idx as usize) >= BEACON_SUBCOMMITTEE_SIZE {
                return Err(HyperscaleBeaconError::InvalidSignerSet(
                    "signer index >= 256",
                ));
            }
            if self.slashed_members[cid][idx as usize] {
                return Err(HyperscaleBeaconError::DealerSlashed {
                    subcommittee_id: output.subcommittee_id,
                    member_index: idx,
                });
            }
            if let Some(prev) = prev_idx {
                if idx <= prev {
                    return Err(HyperscaleBeaconError::InvalidSignerSet(
                        "signer_indices must be strictly ascending without duplicates",
                    ));
                }
            }
            prev_idx = Some(idx);

            let sign_msg = compute_subcommittee_vote_signing_message(
                self.chain_id,
                self.rotation_epoch,
                self.retry_nonce,
                output.subcommittee_id,
                idx,
                &member_roots[idx as usize],
                &output.output_digest,
            );
            self.verify_member_wots_sig(
                output.subcommittee_id,
                idx,
                &sign_msg,
                sig,
                &mut pending_leaves,
            )?;
        }

        if let Some(existing) = &self.finalized_outputs[cid] {
            if !ct_eq_32(&existing.output_digest, &output.output_digest) {
                return Err(HyperscaleBeaconError::ConflictingSubcommitteeOutput(
                    output.subcommittee_id,
                ));
            }
            self.used_wots_leaves.extend(pending_leaves);
            return Ok(());
        }

        self.used_wots_leaves.extend(pending_leaves);
        self.finalized_outputs[cid] = Some(output);
        Ok(())
    }

    /// Strict All-`K` Finalization gate (R2-CRIT-04 fix):
    /// Combines all `10` sub-committee outputs via field sum + bitwise XOR IF AND ONLY IF
    /// ALL `10 / 10` sub-committees have finalized valid `2f + 1` outputs.
    pub fn finalize_round(&self) -> Result<FinalizedHyperscaleBeacon, HyperscaleBeaconError> {
        let mut missing = Vec::new();
        for (c, slot) in self.finalized_outputs.iter().enumerate() {
            if slot.is_none() {
                missing.push(c as u8);
            }
        }
        if !missing.is_empty() {
            return Err(HyperscaleBeaconError::IncompleteSubcommittees {
                finalized: BEACON_SUBCOMMITTEES_K - missing.len(),
                required: BEACON_SUBCOMMITTEES_K,
                missing,
            });
        }

        let mut field_sum = 0u128;
        let mut xor_combined = [0u8; 32];
        for slot in &self.finalized_outputs {
            let out = slot.as_ref().expect("checked all 10 present");
            field_sum = add_mod(field_sum, out.field_output.as_u128());
            for (acc, &b) in xor_combined.iter_mut().zip(out.output_digest.iter()) {
                *acc ^= b;
            }
        }
        let gamma_field = PublicField::new(field_sum)
            .map_err(|_| HyperscaleBeaconError::NonCanonicalFieldElement)?;

        let mut h = Sha3_256::new();
        h.update(DOMAIN_BEACON_FINAL);
        h.update(&self.chain_id.to_le_bytes());
        h.update(&self.rotation_epoch.0.to_le_bytes());
        h.update(&self.retry_nonce.to_le_bytes());
        h.update(&gamma_field.as_u128().to_le_bytes());
        h.update(&xor_combined);
        let beacon_seed = h.finalize();

        Ok(FinalizedHyperscaleBeacon {
            chain_id: self.chain_id,
            rotation_epoch: self.rotation_epoch,
            retry_nonce: self.retry_nonce,
            gamma_field,
            xor_combined_digest: xor_combined,
            beacon_seed,
            finalized_subcommittees: BEACON_SUBCOMMITTEES_K as u8,
            soundness_bits_beta_20: BEACON_SOUNDNESS_BITS_BETA_20,
        })
    }

    /// Abort an incomplete beacon attempt (`CRIT-06` hardened):
    /// Requires a `2f + 1` (`>= 171`) WOTS+-signed [`BeaconAbortCertificate`] from an unfinalized
    /// sub-committee strictly after `reveal_deadline_secs`, naming ONLY dealers with locked
    /// Phase-1 commitments lacking valid Phase-2 reveals. Wipes all partial outputs, commitments,
    /// and reveals across all 10 sub-committees, records slashes, and advances `retry_nonce`.
    pub fn abort_and_retry(
        &mut self,
        cert: &BeaconAbortCertificate,
        now_secs: u64,
    ) -> Result<BeaconRetryReceipt, HyperscaleBeaconError> {
        if self.phase != BeaconRoundPhase::RevealPhase {
            return Err(HyperscaleBeaconError::InvalidPhase(
                "abort_and_retry requires RevealPhase with locked commitments",
            ));
        }
        if self.finalized_count() == BEACON_SUBCOMMITTEES_K {
            return Err(HyperscaleBeaconError::InvalidAbortReport(
                "cannot abort a round where all 10 sub-committees already finalized",
            ));
        }
        // H-01: Bound maximum beacon retries per epoch to prevent WOTS+ key exhaustion.
        if self.retry_nonce >= MAX_BEACON_RETRIES_PER_EPOCH {
            return Err(HyperscaleBeaconError::MaxRetriesExceeded {
                max_retries: MAX_BEACON_RETRIES_PER_EPOCH,
            });
        }
        if now_secs < self.reveal_deadline_secs {
            return Err(HyperscaleBeaconError::RevealDeadlineNotReached {
                now: now_secs,
                deadline: self.reveal_deadline_secs,
            });
        }
        if cert.chain_id != self.chain_id
            || cert.rotation_epoch != self.rotation_epoch
            || cert.retry_nonce != self.retry_nonce
            || cert.reveal_deadline_secs != self.reveal_deadline_secs
        {
            return Err(HyperscaleBeaconError::ContextMismatch(
                "BeaconAbortCertificate context does not match active round",
            ));
        }
        let cid = cert.subcommittee_id as usize;
        if cid >= BEACON_SUBCOMMITTEES_K {
            return Err(HyperscaleBeaconError::SubcommitteeOutOfRange(
                cert.subcommittee_id,
            ));
        }
        if self.finalized_outputs[cid].is_some() {
            return Err(HyperscaleBeaconError::InvalidAbortReport(
                "cannot report abort for an already finalized sub-committee",
            ));
        }
        if cert.accused_non_revealers.is_empty() {
            return Err(HyperscaleBeaconError::InvalidAbortReport(
                "abort certificate must name at least one committed non-revealer",
            ));
        }

        // H-01: Collect the COMPLETE exact set of committed non-revealers in cert.subcommittee_id
        // and require cert.accused_non_revealers to name EVERY ONE of them (zero selective omission!).
        let expected_missing_in_cid: Vec<u16> = (0..BEACON_SUBCOMMITTEE_SIZE)
            .filter(|&m| {
                self.dealer_commitments[cid][m].is_some() && self.dealer_reveals[cid][m].is_none()
            })
            .map(|m| m as u16)
            .collect();

        // Verify accused non-revealers are strictly ascending, in range, AND objectively
        // committed without a valid reveal (impossible to falsely slash honest revealers!).
        let mut prev_accused: Option<u16> = None;
        let mut newly_slashed = Vec::with_capacity(cert.accused_non_revealers.len());
        for &m_idx in &cert.accused_non_revealers {
            if (m_idx as usize) >= BEACON_SUBCOMMITTEE_SIZE {
                return Err(HyperscaleBeaconError::InvalidSignerSet(
                    "accused non-revealer member index >= 256",
                ));
            }
            if let Some(prev) = prev_accused {
                if m_idx <= prev {
                    return Err(HyperscaleBeaconError::InvalidAbortReport(
                        "accused_non_revealers must be strictly ascending without duplicates",
                    ));
                }
            }
            prev_accused = Some(m_idx);
            if self.dealer_commitments[cid][m_idx as usize].is_none() {
                return Err(HyperscaleBeaconError::InvalidAbortReport(
                    "accused member did not lock a dealer commitment",
                ));
            }
            if self.dealer_reveals[cid][m_idx as usize].is_some() {
                return Err(HyperscaleBeaconError::InvalidAbortReport(
                    "cannot slash an honest dealer who submitted a valid reveal",
                ));
            }
            newly_slashed.push(BeaconSlashRecord {
                rotation_epoch: self.rotation_epoch,
                retry_nonce: self.retry_nonce,
                subcommittee_id: cert.subcommittee_id,
                member_index: m_idx,
                offender_pubkey: self.subcommittee_key_roots[cid][m_idx as usize],
            });
        }
        if cert.accused_non_revealers != expected_missing_in_cid {
            return Err(HyperscaleBeaconError::InvalidAbortReport(
                "accused_non_revealers must cover all committed non-revealers in subcommittee",
            ));
        }
        // R16-HIGH-10: Slash STRICTLY `cert.accused_non_revealers` inside `cert.subcommittee_id`
        // backed by the `>= 2f + 1` quorum signatures in `cert`. NEVER slash uncertified
        // local-state dealers in other sub-committees (which causes mass false slashing and
        // consensus splits under normal network delay)!

        // Verify >= 2f + 1 (171) genuine WOTS+ signatures from unslashed members of this sub-committee.
        if cert.signer_indices.len() != cert.signatures.len() {
            return Err(HyperscaleBeaconError::InvalidSignerSet(
                "abort cert signer_indices and signatures length mismatch",
            ));
        }
        if cert.signer_indices.len() < BEACON_BFT_QUORUM {
            return Err(HyperscaleBeaconError::InsufficientQuorum {
                have: cert.signer_indices.len(),
                need: BEACON_BFT_QUORUM,
            });
        }
        if cert.signer_indices.len() > BEACON_SUBCOMMITTEE_SIZE {
            return Err(HyperscaleBeaconError::InvalidSignerSet(
                "abort cert signer count exceeds 256",
            ));
        }
        let abort_msg = compute_abort_cert_signing_message(
            self.chain_id,
            self.rotation_epoch,
            self.retry_nonce,
            cert.subcommittee_id,
            cert.reveal_deadline_secs,
            &cert.accused_non_revealers,
        );
        let mut prev_signer: Option<u16> = None;
        let mut pending_leaves = BTreeMap::new();
        for (&idx, sig) in cert.signer_indices.iter().zip(cert.signatures.iter()) {
            if (idx as usize) >= BEACON_SUBCOMMITTEE_SIZE {
                return Err(HyperscaleBeaconError::InvalidSignerSet(
                    "abort cert signer index >= 256",
                ));
            }
            if self.slashed_members[cid][idx as usize] {
                return Err(HyperscaleBeaconError::DealerSlashed {
                    subcommittee_id: cert.subcommittee_id,
                    member_index: idx,
                });
            }
            if let Some(prev) = prev_signer {
                if idx <= prev {
                    return Err(HyperscaleBeaconError::InvalidSignerSet(
                        "abort cert signer_indices must be strictly ascending without duplicates",
                    ));
                }
            }
            prev_signer = Some(idx);
            self.verify_member_wots_sig(
                cert.subcommittee_id,
                idx,
                &abort_msg,
                sig,
                &mut pending_leaves,
            )?;
        }

        // Ensure every sub-committee still retains >= BEACON_BFT_QUORUM unslashed members for retry.
        let mut projected_slashed = self.slashed_members;
        for rec in &newly_slashed {
            projected_slashed[rec.subcommittee_id as usize][rec.member_index as usize] = true;
        }
        for c in 0..BEACON_SUBCOMMITTEES_K {
            let remaining = projected_slashed[c].iter().filter(|&&s| !s).count();
            if remaining < BEACON_BFT_QUORUM {
                return Err(HyperscaleBeaconError::InsufficientQuorum {
                    have: remaining,
                    need: BEACON_BFT_QUORUM,
                });
            }
        }

        let next_retry = self
            .retry_nonce
            .checked_add(1)
            .ok_or(HyperscaleBeaconError::ArithmeticOverflow("retry_nonce"))?;
        let aborted_nonce = self.retry_nonce;

        // Commit leaf burns, permanently ban slashed offenders, wipe ALL partial outputs,
        // commitments, VSS roots, recovery shares, and reveals, and advance retry_nonce.
        self.used_wots_leaves.extend(pending_leaves);
        self.slashed_members = projected_slashed;
        for slot in &mut self.finalized_outputs {
            *slot = None;
        }
        for c in 0..BEACON_SUBCOMMITTEES_K {
            self.dealer_commitments[c].fill(None);
            self.dealer_vss_roots[c].fill(None);
            for shares in &mut self.dealer_recovery_shares[c] {
                shares.clear();
            }
            self.dealer_reveals[c].fill(None);
        }
        self.phase = BeaconRoundPhase::CommitPhase;
        self.reveal_deadline_secs = 0;
        if now_secs > self.consensus_time_secs {
            self.consensus_time_secs = now_secs;
        }
        self.retry_nonce = next_retry;
        self.slash_log.extend(newly_slashed.iter().copied());

        Ok(BeaconRetryReceipt {
            rotation_epoch: self.rotation_epoch,
            aborted_retry_nonce: aborted_nonce,
            next_retry_nonce: next_retry,
            slashed_offenders: newly_slashed,
        })
    }
}

// ============================================================================
// 2. w = 48 External Full-Execution Watchtower Assignment & Challenge Engine
// ============================================================================

/// Assigned `w = 48` external full-execution watchtowers for one shard during one `RotationEpoch`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WatchtowerAssignment {
    pub chain_id: u64,
    pub rotation_epoch: RotationEpoch,
    pub shard_id: u16,
    pub beacon_seed: [u8; 32],
    pub watchtowers: [[u8; 32]; WATCHTOWERS_PER_SHARD],
    pub cohort_root: [u8; 32],
}

impl WatchtowerAssignment {
    /// Constant-time check verifying that `pubkey` is assigned at `watchtower_index`.
    pub fn verify_member_at(&self, watchtower_index: u8, pubkey: &[u8; 32]) -> bool {
        let idx = watchtower_index as usize;
        if idx >= WATCHTOWERS_PER_SHARD {
            return false;
        }
        ct_eq_32(&self.watchtowers[idx], pubkey)
    }

    /// Returns `true` iff `pubkey` appears anywhere in the assigned `w = 48` watchtower cohort.
    pub fn contains(&self, pubkey: &[u8; 32]) -> bool {
        let mut found = false;
        for wt in &self.watchtowers {
            found |= ct_eq_32(wt, pubkey);
        }
        found
    }
}

/// Deterministic, zero-modulo-bias Fisher-Yates watchtower selector (Blueprint v3 section 4.1).
pub struct WatchtowerCohortSelector;

impl WatchtowerCohortSelector {
    /// Compute the domain-separated SHA3-256 commitment over the `48` assigned watchtowers.
    pub fn derive_cohort_root(
        chain_id: u64,
        rotation_epoch: RotationEpoch,
        shard_id: u16,
        watchtowers: &[[u8; 32]; WATCHTOWERS_PER_SHARD],
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(DOMAIN_WATCHTOWER_COHORT_ROOT);
        h.update(&chain_id.to_le_bytes());
        h.update(&rotation_epoch.0.to_le_bytes());
        h.update(&shard_id.to_le_bytes());
        for pk in watchtowers {
            h.update(pk);
        }
        h.finalize()
    }

    /// Deterministically select `w = 48` watchtowers from `incoming_next_epoch_cohort` using
    /// unbiased Fisher-Yates sortition seeded by `beacon.beacon_seed`.
    pub fn select_watchtowers(
        beacon: &FinalizedHyperscaleBeacon,
        shard_id: u16,
        active_shard_committee: &[[u8; 32]],
        incoming_next_epoch_cohort: &[[u8; 32]],
    ) -> Result<WatchtowerAssignment, HyperscaleBeaconError> {
        if (shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleBeaconError::ShardOutOfRange(shard_id));
        }
        let mut active_set = BTreeSet::new();
        for &pk in active_shard_committee {
            if !active_set.insert(pk) {
                return Err(HyperscaleBeaconError::DuplicateValidatorPubkey(pk));
            }
        }
        let mut incoming_sorted = BTreeSet::new();
        for &pk in incoming_next_epoch_cohort {
            if active_set.contains(&pk) {
                return Err(HyperscaleBeaconError::ActiveCommitteeOverlap(pk));
            }
            if !incoming_sorted.insert(pk) {
                return Err(HyperscaleBeaconError::DuplicateValidatorPubkey(pk));
            }
        }
        if incoming_sorted.len() < WATCHTOWERS_PER_SHARD {
            return Err(HyperscaleBeaconError::InsufficientIncomingWatchtowers {
                have: incoming_sorted.len(),
                need: WATCHTOWERS_PER_SHARD,
            });
        }

        let mut pool: Vec<[u8; 32]> = incoming_sorted.into_iter().collect();
        let watchtowers = Self::fisher_yates_pick_48(
            beacon.chain_id,
            beacon.rotation_epoch,
            shard_id,
            &beacon.beacon_seed,
            &mut pool,
        );
        let cohort_root = Self::derive_cohort_root(
            beacon.chain_id,
            beacon.rotation_epoch,
            shard_id,
            &watchtowers,
        );
        Ok(WatchtowerAssignment {
            chain_id: beacon.chain_id,
            rotation_epoch: beacon.rotation_epoch,
            shard_id,
            beacon_seed: beacon.beacon_seed,
            watchtowers,
            cohort_root,
        })
    }

    /// Select `w = 48` watchtowers from a broader candidate pool by explicitly excluding BOTH
    /// `active_shard_committee` AND `reg_agg_committee`.
    pub fn select_watchtowers_disjoint_from_active_and_reg_agg(
        beacon: &FinalizedHyperscaleBeacon,
        shard_id: u16,
        active_shard_committee: &[[u8; 32]],
        reg_agg_committee: &[[u8; 32]],
        candidate_pool: &[[u8; 32]],
    ) -> Result<WatchtowerAssignment, HyperscaleBeaconError> {
        if (shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleBeaconError::ShardOutOfRange(shard_id));
        }
        let excluded: BTreeSet<[u8; 32]> = active_shard_committee
            .iter()
            .chain(reg_agg_committee.iter())
            .copied()
            .collect();
        let filtered: Vec<[u8; 32]> = candidate_pool
            .iter()
            .copied()
            .filter(|pk| !excluded.contains(pk))
            .collect::<BTreeSet<[u8; 32]>>()
            .into_iter()
            .collect();
        Self::select_watchtowers(beacon, shard_id, active_shard_committee, &filtered)
    }

    /// Verify disjoint role scheduling (`RegAgg intersect Watchtower == empty`, R2-PERF-01).
    pub fn verify_disjoint_from_reg_agg(
        assignment: &WatchtowerAssignment,
        reg_agg_committee: &[[u8; 32]],
    ) -> Result<(), HyperscaleBeaconError> {
        let reg_set: BTreeSet<[u8; 32]> = reg_agg_committee.iter().copied().collect();
        for &wt in &assignment.watchtowers {
            if reg_set.contains(&wt) {
                return Err(HyperscaleBeaconError::RegAggWatchtowerOverlap(wt));
            }
        }
        Ok(())
    }

    fn fisher_yates_pick_48(
        chain_id: u64,
        rotation_epoch: RotationEpoch,
        shard_id: u16,
        beacon_seed: &[u8; 32],
        pool: &mut [[u8; 32]],
    ) -> [[u8; 32]; WATCHTOWERS_PER_SHARD] {
        debug_assert!(pool.len() >= WATCHTOWERS_PER_SHARD);
        let mut xof = Shake256Xof::new();
        xof.update(DOMAIN_WATCHTOWER_SORTITION);
        xof.update(&chain_id.to_le_bytes());
        xof.update(&rotation_epoch.0.to_le_bytes());
        xof.update(&shard_id.to_le_bytes());
        xof.update(beacon_seed);
        let mut reader = xof.finalize_xof();

        let n = pool.len();
        let mut chosen = [[0u8; 32]; WATCHTOWERS_PER_SHARD];
        for (i, slot) in chosen.iter_mut().enumerate() {
            let remaining = (n - i) as u64;
            let offset = next_unbiased_u64(&mut reader, remaining) as usize;
            pool.swap(i, i + offset);
            *slot = pool[i];
        }
        chosen
    }
}

/// Rejection-sampled uniform integer in `0..bound` from a `Shake256Reader` (zero modulo bias).
fn next_unbiased_u64(reader: &mut Shake256Reader, bound: u64) -> u64 {
    debug_assert!(bound > 0);
    if bound == 1 {
        return 0;
    }
    let threshold = u64::MAX - (u64::MAX % bound);
    loop {
        let mut buf = [0u8; 8];
        reader.squeeze(&mut buf);
        let v = u64::from_le_bytes(buf);
        if v < threshold {
            return v % bound;
        }
    }
}

// ============================================================================
// Objective Cryptographic Fault Commitments & Witnesses (`CRIT-05`)
// ============================================================================

/// Compute canonical commitment over a shard's verified inbound claim amounts for `ForgedCumIn`.
pub fn compute_verified_inbound_claims_root(claim_amounts: &[u128]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DOMAIN_WATCHTOWER_INBOUND_ROOT);
    h.update(&(claim_amounts.len() as u64).to_le_bytes());
    for &amt in claim_amounts {
        h.update(&amt.to_le_bytes());
    }
    h.finalize()
}

/// Compute canonical transaction authorization commitment bound into an account leaf (`C-01`).
///
/// Cryptographically commits `validator_id`, `tx_digest`, and `ots_sig_bytes` so an attacker
/// cannot flip `committed_invalid_sig.validator_id` to frame an honest shard debit.
pub fn compute_tx_auth_commitment(
    validator_id: ValidatorId,
    tx_digest: &[u8; 32],
    ots_sig_bytes: &[u8],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DOMAIN_TX_AUTH_COMMIT);
    h.update(&validator_id.to_le_bytes());
    h.update(tx_digest);
    h.update(&(ots_sig_bytes.len() as u32).to_le_bytes());
    h.update(ots_sig_bytes);
    h.finalize()
}

/// Canonical structured shard debit/transfer transaction preimage bound into `tx_digest` (`C-02`).
///
/// Binds `(chain_id, shard_id, sender, recipient, debit_amount, nonce, pre_step_state_root)` so
/// no attacker can supply an unconstrained `debit_amount` or spoof `tx_digest`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ShardDebitTx {
    pub chain_id: u64,
    pub shard_id: u16,
    pub sender: [u8; 32],
    /// Recipient account for an intra-shard transfer, or `[0u8; 32]` for a pure debit/burn step.
    pub recipient: [u8; 32],
    pub debit_amount: u64,
    pub nonce: u64,
    /// Pre-step shard state root immediately before applying this transaction.
    pub pre_step_state_root: [u8; 32],
}

impl ShardDebitTx {
    pub const WIRE_LEN: usize = 8 + 2 + 32 + 32 + 8 + 8 + 32; // 122 bytes

    /// Compute the canonical SHA3-256 transaction digest signed by `account_owner_pk` and
    /// committed in the shard's execution step Merkle tree (`C-02`).
    pub fn digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(DOMAIN_SHARD_DEBIT_TX);
        h.update(&self.chain_id.to_le_bytes());
        h.update(&self.shard_id.to_le_bytes());
        h.update(&self.sender);
        h.update(&self.recipient);
        h.update(&self.debit_amount.to_le_bytes());
        h.update(&self.nonce.to_le_bytes());
        h.update(&self.pre_step_state_root);
        h.finalize()
    }

    pub fn encode_into(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.chain_id.to_le_bytes());
        out.extend_from_slice(&self.shard_id.to_le_bytes());
        out.extend_from_slice(&self.sender);
        out.extend_from_slice(&self.recipient);
        out.extend_from_slice(&self.debit_amount.to_le_bytes());
        out.extend_from_slice(&self.nonce.to_le_bytes());
        out.extend_from_slice(&self.pre_step_state_root);
    }

    pub fn decode_from(bytes: &[u8], off: &mut usize) -> Result<Self, HyperscaleBeaconError> {
        if bytes.len().saturating_sub(*off) < Self::WIRE_LEN {
            return Err(HyperscaleBeaconError::WireDecodeError(
                "truncated ShardDebitTx",
            ));
        }
        let chain_id = read_u64(bytes, off)?;
        let shard_id = u16::from_le_bytes([bytes[*off], bytes[*off + 1]]);
        *off += 2;
        if (shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleBeaconError::ShardOutOfRange(shard_id));
        }
        let sender = read_32(bytes, off)?;
        let recipient = read_32(bytes, off)?;
        let debit_amount = read_u64(bytes, off)?;
        let nonce = read_u64(bytes, off)?;
        let pre_step_state_root = read_32(bytes, off)?;
        Ok(Self {
            chain_id,
            shard_id,
            sender,
            recipient,
            debit_amount,
            nonce,
            pre_step_state_root,
        })
    }
}

/// Optional recipient account inclusion witness for deterministic two-leaf re-execution of
/// dual-account intra-shard transfers (`tx.recipient != [0u8; 32]`, `C-02`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecipientAccountStepWitness {
    pub recipient_leaf_index: u64,
    pub recipient_prev_balance: u64,
    pub recipient_prev_auth_digest: [u8; 32],
    /// Merkle path of `recipient_leaf_index` in the intermediate `accounts_root` immediately after
    /// updating `sender`'s leaf, enabling exact O(log N) two-leaf state transition replay.
    pub recipient_mid_merkle_path: Vec<[u8; 32]>,
}

impl RecipientAccountStepWitness {
    fn encode_into(&self, out: &mut Vec<u8>) -> Result<(), HyperscaleBeaconError> {
        out.extend_from_slice(&self.recipient_leaf_index.to_le_bytes());
        out.extend_from_slice(&self.recipient_prev_balance.to_le_bytes());
        out.extend_from_slice(&self.recipient_prev_auth_digest);
        encode_hash_vec(&self.recipient_mid_merkle_path, out)
    }

    fn decode_from(bytes: &[u8], off: &mut usize) -> Result<Self, HyperscaleBeaconError> {
        let recipient_leaf_index = read_u64(bytes, off)?;
        let recipient_prev_balance = read_u64(bytes, off)?;
        let recipient_prev_auth_digest = read_32(bytes, off)?;
        let recipient_mid_merkle_path = decode_hash_vec(bytes, off)?;
        Ok(Self {
            recipient_leaf_index,
            recipient_prev_balance,
            recipient_prev_auth_digest,
            recipient_mid_merkle_path,
        })
    }
}

/// Hash a shard account leaf `(account, balance, last_auth_digest)` committed in `accounts_root`.
pub fn hash_shard_account_leaf(
    account: &[u8; 32],
    balance: u64,
    last_auth_digest: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DOMAIN_SHARD_ACCOUNT_LEAF);
    h.update(account);
    h.update(&balance.to_le_bytes());
    h.update(last_auth_digest);
    h.finalize()
}

/// Compute canonical `accounts_root` committing `(account_count, merkle_root_padded(account_leaves))`.
pub fn compute_shard_accounts_root(account_leaves: &[[u8; 32]]) -> Result<[u8; 32], HyperscaleBeaconError> {
    if account_leaves.is_empty() {
        let mut h = Sha3_256::new();
        h.update(DOMAIN_SHARD_ACCOUNTS_ROOT);
        h.update(&0u64.to_le_bytes());
        return Ok(h.finalize());
    }
    let tree_root = merkle_root_padded(account_leaves)
        .map_err(|_| HyperscaleBeaconError::InvalidFaultWitness("account merkle tree overflow"))?;
    Ok(finalize_shard_accounts_root(account_leaves.len() as u64, &tree_root))
}

fn finalize_shard_accounts_root(account_count: u64, tree_root: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DOMAIN_SHARD_ACCOUNTS_ROOT);
    h.update(&account_count.to_le_bytes());
    h.update(tree_root);
    h.finalize()
}

/// Hash one single-tx execution step leaf
/// `(step_index, pre_step_state_root, post_step_state_root, tx_digest, step_auth_commitment)`
/// committed inside a multi-tx shard wave header for O(log T) bisection (`C-02`, `R16-CRIT-06`,
/// `R16-CRIT-07`). Binding `step_auth_commitment` prevents dual-leaf WOTS+ substitution framing
/// and eliminates the `UnauthorizedDebit` / `InvalidStateRoot` blind spot!
pub fn hash_execution_step_leaf(
    step_index: u64,
    pre_step_state_root: &[u8; 32],
    post_step_state_root: &[u8; 32],
    tx_digest: &[u8; 32],
    step_auth_commitment: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DOMAIN_EXECUTION_STEP_LEAF);
    h.update(&step_index.to_le_bytes());
    h.update(pre_step_state_root);
    h.update(post_step_state_root);
    h.update(tx_digest);
    h.update(step_auth_commitment);
    h.finalize()
}

/// Compute canonical multi-tx shard wave header digest binding `(shard_id, wave_height,
/// prev_ckpt_state_root, curr_ckpt_state_root, step_count, steps_merkle_root)` (`C-02`).
pub fn compute_wave_header_digest_v4(
    shard_id: u16,
    wave_height: u64,
    prev_ckpt_state_root: &[u8; 32],
    curr_ckpt_state_root: &[u8; 32],
    step_count: u64,
    steps_merkle_root: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DOMAIN_WAVE_HEADER_DIGEST);
    h.update(&shard_id.to_le_bytes());
    h.update(&wave_height.to_le_bytes());
    h.update(prev_ckpt_state_root);
    h.update(curr_ckpt_state_root);
    h.update(&step_count.to_le_bytes());
    h.update(steps_merkle_root);
    h.finalize()
}

/// Convenience 1-step wrapper computing the canonical shard wave header digest for a single-tx
/// wave (`step_count = 1`, `step_index = 0`).
pub fn compute_wave_header_digest(
    shard_id: u16,
    wave_height: u64,
    prev_state_root: &[u8; 32],
    committed_state_root: &[u8; 32],
    tx_digest: &[u8; 32],
    step_auth_commitment: &[u8; 32],
) -> [u8; 32] {
    let leaf = hash_execution_step_leaf(
        0,
        prev_state_root,
        committed_state_root,
        tx_digest,
        step_auth_commitment,
    );
    compute_wave_header_digest_v4(
        shard_id,
        wave_height,
        prev_state_root,
        committed_state_root,
        1,
        &leaf,
    )
}

/// Objective sub-witness proving why a source-bound [`InboundClaimLeaf`] committed inside a
/// destination shard's `inbound_claims_root` is fabricated / unbacked (`R16-HIGH-11`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnbackedClaimProofKind {
    /// Claim has invalid `src_shard_id` (`== dst_shard_id` or `>= 4096`), `amount == 0`, or
    /// `src_checkpoint_seq >= curr_checkpoint_seq` (same/future checkpoint claim).
    InvalidClaimMetadata,
    /// Source shard's L1-committed `outbox_root` at `claim.src_checkpoint_seq` has
    /// `src_outbox_len <= claim.outbox_index` (outbox entry does not exist).
    OutboxIndexOutOfBounds {
        src_shard_inclusion_proof: Box<FractalShardInclusionProof>,
        src_accounts_root: [u8; 32],
        src_spent_nullifiers_root: [u8; 32],
        src_inbound_claims_root: [u8; 32],
        src_outbox_len: u64,
        src_outbox_tree_root: Option<[u8; 32]>,
    },
    /// Source shard's L1-committed [`TeleportOutboxRecord`] at `claim.outbox_index` mismatches
    /// `(src_shard_id, dst_shard_id, src_checkpoint_seq, outbox_index, amount)` OR violates the
    /// `[T_MATURITY_SECS, TELEPORT_TTL_SECS]` maturity/TTL claim window.
    OutboxRecordMismatchOrWindowViolation {
        src_shard_inclusion_proof: Box<FractalShardInclusionProof>,
        src_accounts_root: [u8; 32],
        src_spent_nullifiers_root: [u8; 32],
        src_inbound_claims_root: [u8; 32],
        src_outbox_len: u64,
        src_outbox_record: TeleportOutboxRecord,
        src_outbox_merkle_path: Vec<[u8; 32]>,
    },
    /// Two distinct leaves in the same `inbound_claims_root` claim the exact same
    /// `(src_shard_id, src_checkpoint_seq, outbox_index)` (intra-checkpoint double-claim).
    IntraCheckpointDuplicate {
        dup_leaf_index: u32,
        dup_claim: InboundClaimLeaf,
        dup_claimed_leaf: InboundClaimSumNode,
        dup_path: Vec<(bool, InboundClaimSumNode)>,
    },
    /// The exact `(src_shard_id, src_checkpoint_seq, outbox_index)` nullifier bit was ALREADY set
    /// in `prev_spent_nullifiers_root` at checkpoint `C - 1` (cross-checkpoint nullifier replay).
    PriorCheckpointNullifierReplay {
        prev_accounts_root: [u8; 32],
        prev_outbox_root: [u8; 32],
        prev_inbound_claims_root: [u8; 32],
        prev_spent_map_len: u64,
        entry_index: u64,
        entry: SpentBitmapMapEntry,
        entry_path: Vec<[u8; 32]>,
        num_words: u64,
        word_index: u64,
        word_value: u64,
        word_merkle_path: Vec<[u8; 32]>,
    },
}

/// Compact O(log N) Merkle Sum Tree fraud witness for `ForgedCumInMerkle` (`C-03`, `R16-HIGH-11`),
/// proving inbound-claim sum/tree forgery OR unbacked source-bound claim fabrication for ANY
/// number of inbound claims (`160,000+` claims in `< 3 KB`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InboundClaimsSumFraudWitness {
    /// Shard committed `empty_inbound_claims_root()` while increasing `cum_in`.
    EmptyTreeMismatch,
    /// Root node sum disagrees with `claimed_cum_in - prev_cum_in`, OR root count/height is non-canonical.
    RootSumOrShapeViolation { root: InboundClaimSumNode },
    /// An internal sum-tree node lies about `(sum, count, balance, height)` relative to `(left, right)`.
    InternalNodeViolation {
        claimed_parent: InboundClaimSumNode,
        left: InboundClaimSumNode,
        right: InboundClaimSumNode,
        path: Vec<(bool, InboundClaimSumNode)>,
    },
    /// A leaf violates `amount > 0` or its committed metadata disagrees with `(leaf_index, claim)`.
    LeafViolation {
        leaf_index: u32,
        claim: InboundClaimLeaf,
        claimed_leaf: InboundClaimSumNode,
        path: Vec<(bool, InboundClaimSumNode)>,
    },
    /// A committed source-bound [`InboundClaimLeaf`] in `inbound_claims_root` has no valid matured
    /// backing [`TeleportOutboxRecord`] addressed to `dst_shard_id`, or replays a spent nullifier
    /// (`R16-HIGH-11`).
    UnbackedClaimViolation {
        leaf_index: u32,
        claim: InboundClaimLeaf,
        claimed_leaf: InboundClaimSumNode,
        path: Vec<(bool, InboundClaimSumNode)>,
        proof: Box<UnbackedClaimProofKind>,
    },
}

fn encode_inbound_sum_path(
    path: &[(bool, InboundClaimSumNode)],
    out: &mut Vec<u8>,
) -> Result<(), HyperscaleBeaconError> {
    if path.len() > 32 {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "InboundClaimsSumFraudWitness path exceeds depth 32",
        ));
    }
    out.push(path.len() as u8);
    for (is_right, node) in path {
        out.push(if *is_right { 1 } else { 0 });
        out.extend_from_slice(&node.to_bytes());
    }
    Ok(())
}

fn decode_inbound_sum_path(
    bytes: &[u8],
    off: &mut usize,
) -> Result<Vec<(bool, InboundClaimSumNode)>, HyperscaleBeaconError> {
    if bytes.len().saturating_sub(*off) < 1 {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "truncated InboundClaimsSumFraudWitness path length",
        ));
    }
    let len = bytes[*off] as usize;
    *off += 1;
    let needed = len * (1 + InboundClaimSumNode::WIRE_LEN);
    if len > 32 || bytes.len().saturating_sub(*off) < needed {
        return Err(HyperscaleBeaconError::WireDecodeError(
            "invalid or truncated InboundClaimsSumFraudWitness path",
        ));
    }
    let mut path = Vec::with_capacity(len);
    for _ in 0..len {
        let dir = bytes[*off];
        if dir > 1 {
            return Err(HyperscaleBeaconError::WireDecodeError(
                "invalid InboundClaimsSumFraudWitness direction bit",
            ));
        }
        *off += 1;
        let node = InboundClaimSumNode::from_bytes(
            &bytes[*off..*off + InboundClaimSumNode::WIRE_LEN],
        )
        .map_err(|_| HyperscaleBeaconError::WireDecodeError("invalid InboundClaimSumNode"))?;
        *off += InboundClaimSumNode::WIRE_LEN;
        path.push((dir == 1, node));
    }
    Ok(path)
}

impl InboundClaimsSumFraudWitness {
    /// Build a compact O(log N) `InboundClaimsSumFraudWitness` from a shard's full source-bound
    /// inbound claim list of ANY length (e.g. `160,000+` claims/checkpoint) whenever
    /// `prev_cum_in + sum != claimed_cum_in`, any claim leaf is zero/overflowing, or any duplicate
    /// `(src_shard_id, src_checkpoint_seq, outbox_index)` appears (`C-03`, `R16-HIGH-11`).
    pub fn build_from_claims(
        prev_cum_in: u128,
        claimed_cum_in: u128,
        claims: &[InboundClaimLeaf],
    ) -> Result<(Self, u128), HyperscaleBeaconError> {
        if claims.is_empty() {
            if claimed_cum_in == prev_cum_in {
                return Err(HyperscaleBeaconError::TrivialNoFaultChallenge(
                    "empty inbound claims match unchanged cum_in",
                ));
            }
            return Ok((Self::EmptyTreeMismatch, prev_cum_in));
        }
        let levels = build_inbound_sum_tree_levels(claims);
        let root = levels.last().expect("non-empty")[0];

        // Check for internal overflow first.
        for lvl in (0..levels.len().saturating_sub(1)).rev() {
            let level = &levels[lvl];
            let mut idx = 0usize;
            while idx + 1 < level.len() {
                let left = level[idx];
                let right = level[idx + 1];
                let parent_pos = idx / 2;
                let parent = levels[lvl + 1][parent_pos];
                if left.sum.checked_add(right.sum) != Some(parent.sum)
                    || left.count.checked_add(right.count) != Some(parent.count)
                {
                    let path = extract_inbound_sum_merkle_path(&levels, lvl + 1, parent_pos);
                    return Ok((
                        Self::InternalNodeViolation {
                            claimed_parent: parent,
                            left,
                            right,
                            path,
                        },
                        prev_cum_in,
                    ));
                }
                idx += 2;
            }
        }

        // Check for invalid zero-amount claim leaf or out-of-range src_shard_id.
        for (i, claim) in claims.iter().enumerate() {
            if claim.amount == 0 || (claim.src_shard_id as usize) >= HYPERSCALE_SHARDS {
                let path = extract_inbound_sum_merkle_path(&levels, 0, i);
                return Ok((
                    Self::LeafViolation {
                        leaf_index: i as u32,
                        claim: *claim,
                        claimed_leaf: levels[0][i],
                        path,
                    },
                    prev_cum_in.saturating_add(root.sum),
                ));
            }
        }

        // Check for intra-checkpoint duplicate `(src_shard_id, src_checkpoint_seq, outbox_index)`.
        let mut seen: BTreeMap<(u16, u64, u64), usize> = BTreeMap::new();
        for (i, claim) in claims.iter().enumerate() {
            let key = (claim.src_shard_id, claim.src_checkpoint_seq, claim.outbox_index);
            if let Some(&first_idx) = seen.get(&key) {
                let path_a = extract_inbound_sum_merkle_path(&levels, 0, first_idx);
                let path_b = extract_inbound_sum_merkle_path(&levels, 0, i);
                return Ok((
                    Self::UnbackedClaimViolation {
                        leaf_index: first_idx as u32,
                        claim: claims[first_idx],
                        claimed_leaf: levels[0][first_idx],
                        path: path_a,
                        proof: Box::new(UnbackedClaimProofKind::IntraCheckpointDuplicate {
                            dup_leaf_index: i as u32,
                            dup_claim: *claim,
                            dup_claimed_leaf: levels[0][i],
                            dup_path: path_b,
                        }),
                    },
                    prev_cum_in.saturating_add(root.sum.saturating_sub(claim.amount)),
                ));
            }
            seen.insert(key, i);
        }

        let verified_cum_in = prev_cum_in
            .checked_add(root.sum)
            .ok_or(HyperscaleBeaconError::ArithmeticOverflow("verified_cum_in"))?;
        if verified_cum_in == claimed_cum_in {
            return Err(HyperscaleBeaconError::TrivialNoFaultChallenge(
                "inbound claims sum tree matches claimed_cum_in; no fraud proven",
            ));
        }
        Ok((Self::RootSumOrShapeViolation { root }, verified_cum_in))
    }

    fn encode_into(&self, out: &mut Vec<u8>) -> Result<(), HyperscaleBeaconError> {
        match self {
            Self::EmptyTreeMismatch => {
                out.push(0);
            }
            Self::RootSumOrShapeViolation { root } => {
                out.push(1);
                out.extend_from_slice(&root.to_bytes());
            }
            Self::InternalNodeViolation {
                claimed_parent,
                left,
                right,
                path,
            } => {
                out.push(2);
                out.extend_from_slice(&claimed_parent.to_bytes());
                out.extend_from_slice(&left.to_bytes());
                out.extend_from_slice(&right.to_bytes());
                encode_inbound_sum_path(path, out)?;
            }
            Self::LeafViolation {
                leaf_index,
                claim,
                claimed_leaf,
                path,
            } => {
                out.push(3);
                out.extend_from_slice(&leaf_index.to_le_bytes());
                out.extend_from_slice(&claim.to_bytes());
                out.extend_from_slice(&claimed_leaf.to_bytes());
                encode_inbound_sum_path(path, out)?;
            }
            Self::UnbackedClaimViolation {
                leaf_index,
                claim,
                claimed_leaf,
                path,
                proof,
            } => {
                out.push(4);
                out.extend_from_slice(&leaf_index.to_le_bytes());
                out.extend_from_slice(&claim.to_bytes());
                out.extend_from_slice(&claimed_leaf.to_bytes());
                encode_inbound_sum_path(path, out)?;
                match proof.as_ref() {
                    UnbackedClaimProofKind::InvalidClaimMetadata => {
                        out.push(0);
                    }
                    UnbackedClaimProofKind::OutboxIndexOutOfBounds {
                        src_shard_inclusion_proof,
                        src_accounts_root,
                        src_spent_nullifiers_root,
                        src_inbound_claims_root,
                        src_outbox_len,
                        src_outbox_tree_root,
                    } => {
                        out.push(1);
                        out.extend_from_slice(&src_shard_inclusion_proof.to_wire_bytes());
                        out.extend_from_slice(src_accounts_root);
                        out.extend_from_slice(src_spent_nullifiers_root);
                        out.extend_from_slice(src_inbound_claims_root);
                        out.extend_from_slice(&src_outbox_len.to_le_bytes());
                        match src_outbox_tree_root {
                            None => out.push(0),
                            Some(r) => {
                                out.push(1);
                                out.extend_from_slice(r);
                            }
                        }
                    }
                    UnbackedClaimProofKind::OutboxRecordMismatchOrWindowViolation {
                        src_shard_inclusion_proof,
                        src_accounts_root,
                        src_spent_nullifiers_root,
                        src_inbound_claims_root,
                        src_outbox_len,
                        src_outbox_record,
                        src_outbox_merkle_path,
                    } => {
                        out.push(2);
                        out.extend_from_slice(&src_shard_inclusion_proof.to_wire_bytes());
                        out.extend_from_slice(src_accounts_root);
                        out.extend_from_slice(src_spent_nullifiers_root);
                        out.extend_from_slice(src_inbound_claims_root);
                        out.extend_from_slice(&src_outbox_len.to_le_bytes());
                        out.extend_from_slice(&src_outbox_record.src_shard_id.to_le_bytes());
                        out.extend_from_slice(&src_outbox_record.dst_shard_id.to_le_bytes());
                        out.extend_from_slice(&src_outbox_record.src_checkpoint_seq.0.to_le_bytes());
                        out.extend_from_slice(&src_outbox_record.src_timestamp_secs.to_le_bytes());
                        out.extend_from_slice(&src_outbox_record.outbox_index.to_le_bytes());
                        out.extend_from_slice(&src_outbox_record.sender);
                        out.extend_from_slice(&src_outbox_record.recipient);
                        out.extend_from_slice(&src_outbox_record.amount.to_le_bytes());
                        encode_hash_vec(src_outbox_merkle_path, out)?;
                    }
                    UnbackedClaimProofKind::IntraCheckpointDuplicate {
                        dup_leaf_index,
                        dup_claim,
                        dup_claimed_leaf,
                        dup_path,
                    } => {
                        out.push(3);
                        out.extend_from_slice(&dup_leaf_index.to_le_bytes());
                        out.extend_from_slice(&dup_claim.to_bytes());
                        out.extend_from_slice(&dup_claimed_leaf.to_bytes());
                        encode_inbound_sum_path(dup_path, out)?;
                    }
                    UnbackedClaimProofKind::PriorCheckpointNullifierReplay {
                        prev_accounts_root,
                        prev_outbox_root,
                        prev_inbound_claims_root,
                        prev_spent_map_len,
                        entry_index,
                        entry,
                        entry_path,
                        num_words,
                        word_index,
                        word_value,
                        word_merkle_path,
                    } => {
                        out.push(4);
                        out.extend_from_slice(prev_accounts_root);
                        out.extend_from_slice(prev_outbox_root);
                        out.extend_from_slice(prev_inbound_claims_root);
                        out.extend_from_slice(&prev_spent_map_len.to_le_bytes());
                        out.extend_from_slice(&entry_index.to_le_bytes());
                        out.extend_from_slice(&entry.src_shard_id.to_le_bytes());
                        out.extend_from_slice(&entry.src_checkpoint_seq.to_le_bytes());
                        out.extend_from_slice(&entry.capacity_bits.to_le_bytes());
                        out.extend_from_slice(&entry.word_merkle_root);
                        encode_hash_vec(entry_path, out)?;
                        out.extend_from_slice(&num_words.to_le_bytes());
                        out.extend_from_slice(&word_index.to_le_bytes());
                        out.extend_from_slice(&word_value.to_le_bytes());
                        encode_hash_vec(word_merkle_path, out)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn decode_from(bytes: &[u8], off: &mut usize) -> Result<Self, HyperscaleBeaconError> {
        if bytes.len().saturating_sub(*off) < 1 {
            return Err(HyperscaleBeaconError::WireDecodeError(
                "missing InboundClaimsSumFraudWitness tag",
            ));
        }
        let tag = bytes[*off];
        *off += 1;
        let read_node = |b: &[u8], o: &mut usize| -> Result<InboundClaimSumNode, HyperscaleBeaconError> {
            if b.len().saturating_sub(*o) < InboundClaimSumNode::WIRE_LEN {
                return Err(HyperscaleBeaconError::WireDecodeError(
                    "truncated InboundClaimSumNode",
                ));
            }
            let node = InboundClaimSumNode::from_bytes(&b[*o..*o + InboundClaimSumNode::WIRE_LEN])
                .map_err(|_| HyperscaleBeaconError::WireDecodeError("invalid InboundClaimSumNode"))?;
            *o += InboundClaimSumNode::WIRE_LEN;
            Ok(node)
        };
        let read_claim = |b: &[u8], o: &mut usize| -> Result<InboundClaimLeaf, HyperscaleBeaconError> {
            if b.len().saturating_sub(*o) < InboundClaimLeaf::WIRE_LEN {
                return Err(HyperscaleBeaconError::WireDecodeError(
                    "truncated InboundClaimLeaf",
                ));
            }
            let c = InboundClaimLeaf::from_bytes(&b[*o..*o + InboundClaimLeaf::WIRE_LEN])
                .map_err(|_| HyperscaleBeaconError::WireDecodeError("invalid InboundClaimLeaf"))?;
            *o += InboundClaimLeaf::WIRE_LEN;
            Ok(c)
        };
        match tag {
            0 => Ok(Self::EmptyTreeMismatch),
            1 => Ok(Self::RootSumOrShapeViolation {
                root: read_node(bytes, off)?,
            }),
            2 => {
                let claimed_parent = read_node(bytes, off)?;
                let left = read_node(bytes, off)?;
                let right = read_node(bytes, off)?;
                let path = decode_inbound_sum_path(bytes, off)?;
                Ok(Self::InternalNodeViolation {
                    claimed_parent,
                    left,
                    right,
                    path,
                })
            }
            3 => {
                if bytes.len().saturating_sub(*off) < 4 {
                    return Err(HyperscaleBeaconError::WireDecodeError(
                        "truncated InboundClaimsSumFraudWitness::LeafViolation",
                    ));
                }
                let leaf_index =
                    u32::from_le_bytes(bytes[*off..*off + 4].try_into().expect("4 bytes"));
                *off += 4;
                let claim = read_claim(bytes, off)?;
                let claimed_leaf = read_node(bytes, off)?;
                let path = decode_inbound_sum_path(bytes, off)?;
                Ok(Self::LeafViolation {
                    leaf_index,
                    claim,
                    claimed_leaf,
                    path,
                })
            }
            4 => {
                if bytes.len().saturating_sub(*off) < 4 {
                    return Err(HyperscaleBeaconError::WireDecodeError(
                        "truncated UnbackedClaimViolation leaf_index",
                    ));
                }
                let leaf_index =
                    u32::from_le_bytes(bytes[*off..*off + 4].try_into().expect("4 bytes"));
                *off += 4;
                let claim = read_claim(bytes, off)?;
                let claimed_leaf = read_node(bytes, off)?;
                let path = decode_inbound_sum_path(bytes, off)?;
                if bytes.len().saturating_sub(*off) < 1 {
                    return Err(HyperscaleBeaconError::WireDecodeError(
                        "truncated UnbackedClaimProofKind tag",
                    ));
                }
                let ptag = bytes[*off];
                *off += 1;
                let proof = match ptag {
                    0 => UnbackedClaimProofKind::InvalidClaimMetadata,
                    1 => {
                        let src_shard_inclusion_proof = Box::new(read_inclusion_proof(bytes, off)?);
                        let src_accounts_root = read_32(bytes, off)?;
                        let src_spent_nullifiers_root = read_32(bytes, off)?;
                        let src_inbound_claims_root = read_32(bytes, off)?;
                        let src_outbox_len = read_u64(bytes, off)?;
                        if bytes.len().saturating_sub(*off) < 1 {
                            return Err(HyperscaleBeaconError::WireDecodeError(
                                "truncated src_outbox_tree_root flag",
                            ));
                        }
                        let has_tree = bytes[*off];
                        *off += 1;
                        let src_outbox_tree_root = match has_tree {
                            0 => None,
                            1 => Some(read_32(bytes, off)?),
                            _ => {
                                return Err(HyperscaleBeaconError::WireDecodeError(
                                    "invalid src_outbox_tree_root flag",
                                ));
                            }
                        };
                        UnbackedClaimProofKind::OutboxIndexOutOfBounds {
                            src_shard_inclusion_proof,
                            src_accounts_root,
                            src_spent_nullifiers_root,
                            src_inbound_claims_root,
                            src_outbox_len,
                            src_outbox_tree_root,
                        }
                    }
                    2 => {
                        let src_shard_inclusion_proof = Box::new(read_inclusion_proof(bytes, off)?);
                        let src_accounts_root = read_32(bytes, off)?;
                        let src_spent_nullifiers_root = read_32(bytes, off)?;
                        let src_inbound_claims_root = read_32(bytes, off)?;
                        let src_outbox_len = read_u64(bytes, off)?;
                        if bytes.len().saturating_sub(*off) < 4 {
                            return Err(HyperscaleBeaconError::WireDecodeError(
                                "truncated TeleportOutboxRecord shards",
                            ));
                        }
                        let src_shard_id = u16::from_le_bytes([bytes[*off], bytes[*off + 1]]);
                        let dst_shard_id = u16::from_le_bytes([bytes[*off + 2], bytes[*off + 3]]);
                        *off += 4;
                        let src_checkpoint_seq =
                            crate::hyperscale_das::CheckpointSeq(read_u64(bytes, off)?);
                        let src_timestamp_secs = read_u64(bytes, off)?;
                        let outbox_index = read_u64(bytes, off)?;
                        let sender = read_32(bytes, off)?;
                        let recipient = read_32(bytes, off)?;
                        if bytes.len().saturating_sub(*off) < 16 {
                            return Err(HyperscaleBeaconError::WireDecodeError(
                                "truncated TeleportOutboxRecord amount",
                            ));
                        }
                        let amount = u128::from_le_bytes(
                            bytes[*off..*off + 16].try_into().expect("16 bytes"),
                        );
                        *off += 16;
                        let src_outbox_merkle_path = decode_hash_vec(bytes, off)?;
                        UnbackedClaimProofKind::OutboxRecordMismatchOrWindowViolation {
                            src_shard_inclusion_proof,
                            src_accounts_root,
                            src_spent_nullifiers_root,
                            src_inbound_claims_root,
                            src_outbox_len,
                            src_outbox_record: TeleportOutboxRecord {
                                src_shard_id,
                                dst_shard_id,
                                src_checkpoint_seq,
                                src_timestamp_secs,
                                outbox_index,
                                sender,
                                recipient,
                                amount,
                            },
                            src_outbox_merkle_path,
                        }
                    }
                    3 => {
                        if bytes.len().saturating_sub(*off) < 4 {
                            return Err(HyperscaleBeaconError::WireDecodeError(
                                "truncated IntraCheckpointDuplicate dup_leaf_index",
                            ));
                        }
                        let dup_leaf_index =
                            u32::from_le_bytes(bytes[*off..*off + 4].try_into().expect("4 bytes"));
                        *off += 4;
                        let dup_claim = read_claim(bytes, off)?;
                        let dup_claimed_leaf = read_node(bytes, off)?;
                        let dup_path = decode_inbound_sum_path(bytes, off)?;
                        UnbackedClaimProofKind::IntraCheckpointDuplicate {
                            dup_leaf_index,
                            dup_claim,
                            dup_claimed_leaf,
                            dup_path,
                        }
                    }
                    4 => {
                        let prev_accounts_root = read_32(bytes, off)?;
                        let prev_outbox_root = read_32(bytes, off)?;
                        let prev_inbound_claims_root = read_32(bytes, off)?;
                        let prev_spent_map_len = read_u64(bytes, off)?;
                        let entry_index = read_u64(bytes, off)?;
                        if bytes.len().saturating_sub(*off) < 2 {
                            return Err(HyperscaleBeaconError::WireDecodeError(
                                "truncated SpentBitmapMapEntry src_shard_id",
                            ));
                        }
                        let entry_src_shard_id = u16::from_le_bytes([bytes[*off], bytes[*off + 1]]);
                        *off += 2;
                        let entry_src_checkpoint_seq = read_u64(bytes, off)?;
                        let capacity_bits = read_u64(bytes, off)?;
                        let word_merkle_root = read_32(bytes, off)?;
                        let entry_path = decode_hash_vec(bytes, off)?;
                        let num_words = read_u64(bytes, off)?;
                        let word_index = read_u64(bytes, off)?;
                        let word_value = read_u64(bytes, off)?;
                        let word_merkle_path = decode_hash_vec(bytes, off)?;
                        UnbackedClaimProofKind::PriorCheckpointNullifierReplay {
                            prev_accounts_root,
                            prev_outbox_root,
                            prev_inbound_claims_root,
                            prev_spent_map_len,
                            entry_index,
                            entry: SpentBitmapMapEntry {
                                src_shard_id: entry_src_shard_id,
                                src_checkpoint_seq: entry_src_checkpoint_seq,
                                capacity_bits,
                                word_merkle_root,
                            },
                            entry_path,
                            num_words,
                            word_index,
                            word_value,
                            word_merkle_path,
                        }
                    }
                    _ => {
                        return Err(HyperscaleBeaconError::WireDecodeError(
                            "unknown UnbackedClaimProofKind tag",
                        ));
                    }
                };
                Ok(Self::UnbackedClaimViolation {
                    leaf_index,
                    claim,
                    claimed_leaf,
                    path,
                    proof: Box::new(proof),
                })
            }
            _ => Err(HyperscaleBeaconError::WireDecodeError(
                "unknown InboundClaimsSumFraudWitness tag",
            )),
        }
    }

    /// Derive the committed `inbound_claims_root` and verify that this witness objectively proves
    /// a `ForgedCumIn`, sum-tree forgery, or unbacked source-bound claim fabrication (`R16-HIGH-11`).
    #[allow(clippy::too_many_arguments)]
    fn verify_and_derive_root(
        &self,
        dst_shard_id: u16,
        prev_ckpt: &GlobalCheckpointRoot,
        curr_ckpt: &GlobalCheckpointRoot,
        prev_shard_state_root: Option<&[u8; 32]>,
        src_global_ckpt: Option<(&GlobalCheckpointRoot, &[u8; 32])>,
        prev_cum_in: u128,
        claimed_cum_in: u128,
        verified_cum_in: u128,
    ) -> Result<[u8; 32], HyperscaleBeaconError> {
        match self {
            Self::EmptyTreeMismatch => {
                if verified_cum_in != prev_cum_in || claimed_cum_in == prev_cum_in {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumInMerkle EmptyTreeMismatch does not prove cum_in discrepancy",
                    ));
                }
                Ok(empty_inbound_claims_root())
            }
            Self::RootSumOrShapeViolation { root } => {
                let expected_h = canonical_inbound_tree_height(root.count);
                let bad_shape = root.count == 0 || root.height != expected_h || root.height > 32;
                let recomputed = prev_cum_in.checked_add(root.sum);
                let bad_sum = match recomputed {
                    None => true,
                    Some(v) => v == verified_cum_in && v != claimed_cum_in,
                };
                if !bad_shape && !bad_sum {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumInMerkle RootSumOrShapeViolation demonstrates no fraud",
                    ));
                }
                Ok(hash_inbound_sum_root(root))
            }
            Self::InternalNodeViolation {
                claimed_parent,
                left,
                right,
                path,
            } => {
                let expected_hash = hash_inbound_sum_internal(left, right);
                if !ct_eq_32(&expected_hash, &claimed_parent.hash) {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumInMerkle InternalNodeViolation children mismatch claimed_parent.hash",
                    ));
                }
                let (root, ovf) = walk_inbound_sum_path(*claimed_parent, path);
                if ovf {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumInMerkle InternalNodeViolation path overflowed",
                    ));
                }
                let sum_bad = left.sum.checked_add(right.sum) != Some(claimed_parent.sum);
                let count_bad = left.count.checked_add(right.count) != Some(claimed_parent.count);
                let balance_bad = left.count == 0
                    || !left.count.is_power_of_two()
                    || right.count == 0
                    || right.count > left.count;
                let height_bad = if !balance_bad {
                    let exp_lh = left.count.trailing_zeros() as u8;
                    let exp_rh = canonical_inbound_tree_height(right.count);
                    left.height != exp_lh
                        || right.height != exp_rh
                        || claimed_parent.height != exp_lh.saturating_add(1)
                        || claimed_parent.height > 32
                } else {
                    true
                };
                if !sum_bad && !count_bad && !balance_bad && !height_bad {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumInMerkle InternalNodeViolation metadata is honest; no fraud proven",
                    ));
                }
                Ok(hash_inbound_sum_root(&root))
            }
            Self::LeafViolation {
                leaf_index,
                claim,
                claimed_leaf,
                path,
            } => {
                let expected_leaf_hash = hash_inbound_sum_leaf(*leaf_index, claim);
                if !ct_eq_32(&expected_leaf_hash, &claimed_leaf.hash) {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumInMerkle LeafViolation claimed_leaf.hash mismatch",
                    ));
                }
                let (root, ovf) = walk_inbound_sum_path(*claimed_leaf, path);
                if ovf {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumInMerkle LeafViolation path overflowed",
                    ));
                }
                let bad_leaf = claim.amount == 0
                    || (claim.src_shard_id as usize) >= HYPERSCALE_SHARDS
                    || claim.src_shard_id == dst_shard_id
                    || claimed_leaf.sum != claim.amount
                    || claimed_leaf.count != 1
                    || claimed_leaf.height != 0;
                if !bad_leaf {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumInMerkle LeafViolation leaf and metadata are honest; no fraud proven",
                    ));
                }
                Ok(hash_inbound_sum_root(&root))
            }
            Self::UnbackedClaimViolation {
                leaf_index,
                claim,
                claimed_leaf,
                path,
                proof,
            } => {
                let expected_leaf_hash = hash_inbound_sum_leaf(*leaf_index, claim);
                if !ct_eq_32(&expected_leaf_hash, &claimed_leaf.hash) {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumInMerkle UnbackedClaimViolation claimed_leaf.hash mismatch",
                    ));
                }
                let (root, ovf) = walk_inbound_sum_path(*claimed_leaf, path);
                if ovf {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumInMerkle UnbackedClaimViolation path overflowed",
                    ));
                }
                let derived_claims_root = hash_inbound_sum_root(&root);
                match proof.as_ref() {
                    UnbackedClaimProofKind::InvalidClaimMetadata => {
                        let invalid_meta = claim.amount == 0
                            || (claim.src_shard_id as usize) >= HYPERSCALE_SHARDS
                            || claim.src_shard_id == dst_shard_id
                            || claim.src_checkpoint_seq >= curr_ckpt.checkpoint_seq.0;
                        if !invalid_meta {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "UnbackedClaimViolation InvalidClaimMetadata claim is well-formed",
                            ));
                        }
                    }
                    UnbackedClaimProofKind::OutboxIndexOutOfBounds {
                        src_shard_inclusion_proof,
                        src_accounts_root,
                        src_spent_nullifiers_root,
                        src_inbound_claims_root,
                        src_outbox_len,
                        src_outbox_tree_root,
                    } => {
                        let (src_ckpt, src_root) = src_global_ckpt.ok_or(
                            HyperscaleBeaconError::InvalidFaultWitness(
                                "OutboxIndexOutOfBounds requires L1-anchored src_global_ckpt",
                            ),
                        )?;
                        if src_ckpt.checkpoint_seq.0 != claim.src_checkpoint_seq
                            || src_shard_inclusion_proof.shard_id != claim.src_shard_id
                        {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "OutboxIndexOutOfBounds src checkpoint or shard_id mismatch",
                            ));
                        }
                        if (*src_outbox_len == 0) != src_outbox_tree_root.is_none() {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "OutboxIndexOutOfBounds src_outbox_len / tree_root mismatch",
                            ));
                        }
                        src_shard_inclusion_proof
                            .verify_against_checkpoint(src_ckpt, src_root)
                            .map_err(|_| {
                                HyperscaleBeaconError::InvalidFaultWitness(
                                    "OutboxIndexOutOfBounds src shard inclusion proof failed",
                                )
                            })?;
                        let src_outbox_root = TeleportOutboxRecord::hash_outbox_root(
                            *src_outbox_len,
                            src_outbox_tree_root.as_ref(),
                        );
                        let expected_src_state = compute_shard_state_root_v4(
                            src_accounts_root,
                            &src_outbox_root,
                            src_spent_nullifiers_root,
                            src_inbound_claims_root,
                        );
                        if !ct_eq_32(
                            &expected_src_state,
                            &src_shard_inclusion_proof.shard_state_root,
                        ) {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "OutboxIndexOutOfBounds src shard_state_root mismatch",
                            ));
                        }
                        if claim.outbox_index < *src_outbox_len {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "OutboxIndexOutOfBounds outbox_index exists in src outbox",
                            ));
                        }
                    }
                    UnbackedClaimProofKind::OutboxRecordMismatchOrWindowViolation {
                        src_shard_inclusion_proof,
                        src_accounts_root,
                        src_spent_nullifiers_root,
                        src_inbound_claims_root,
                        src_outbox_len,
                        src_outbox_record,
                        src_outbox_merkle_path,
                    } => {
                        let (src_ckpt, src_root) = src_global_ckpt.ok_or(
                            HyperscaleBeaconError::InvalidFaultWitness(
                                "OutboxRecordMismatchOrWindowViolation requires L1-anchored src_global_ckpt",
                            ),
                        )?;
                        if src_ckpt.checkpoint_seq.0 != claim.src_checkpoint_seq
                            || src_shard_inclusion_proof.shard_id != claim.src_shard_id
                        {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "OutboxRecordMismatchOrWindowViolation src checkpoint or shard_id mismatch",
                            ));
                        }
                        if *src_outbox_len == 0 || claim.outbox_index >= *src_outbox_len {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "OutboxRecordMismatchOrWindowViolation outbox_index out of bounds",
                            ));
                        }
                        src_shard_inclusion_proof
                            .verify_against_checkpoint(src_ckpt, src_root)
                            .map_err(|_| {
                                HyperscaleBeaconError::InvalidFaultWitness(
                                    "OutboxRecordMismatchOrWindowViolation src shard inclusion proof failed",
                                )
                            })?;
                        let exp_depth = padded_merkle_depth(*src_outbox_len as usize).map_err(|_| {
                            HyperscaleBeaconError::InvalidFaultWitness("bad src_outbox_len")
                        })?;
                        if src_outbox_merkle_path.len() != exp_depth {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "OutboxRecordMismatchOrWindowViolation outbox path depth mismatch",
                            ));
                        }
                        let tree_root = fold_merkle_path_slice(
                            src_outbox_record.hash_leaf(),
                            claim.outbox_index as usize,
                            src_outbox_merkle_path,
                        )
                        .map_err(|_| {
                            HyperscaleBeaconError::InvalidFaultWitness(
                                "OutboxRecordMismatchOrWindowViolation outbox fold failed",
                            )
                        })?;
                        let src_outbox_root = TeleportOutboxRecord::hash_outbox_root(
                            *src_outbox_len,
                            Some(&tree_root),
                        );
                        let expected_src_state = compute_shard_state_root_v4(
                            src_accounts_root,
                            &src_outbox_root,
                            src_spent_nullifiers_root,
                            src_inbound_claims_root,
                        );
                        if !ct_eq_32(
                            &expected_src_state,
                            &src_shard_inclusion_proof.shard_state_root,
                        ) {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "OutboxRecordMismatchOrWindowViolation src shard_state_root mismatch",
                            ));
                        }
                        let fields_mismatch = src_outbox_record.src_shard_id != claim.src_shard_id
                            || src_outbox_record.dst_shard_id != dst_shard_id
                            || src_outbox_record.src_checkpoint_seq.0 != claim.src_checkpoint_seq
                            || src_outbox_record.src_timestamp_secs != src_ckpt.timestamp_secs
                            || src_outbox_record.outbox_index != claim.outbox_index
                            || src_outbox_record.amount != claim.amount;
                        // R17-CRIT-05: Match `hyperscale_das.rs::claim_matured_teleport` and
                        // `refund_expired_outbound_teleport` bit-for-bit! Maturity and TTL windows
                        // are NEVER extended by `cumulative_freeze_paused_secs` (only bitmap
                        // retention is). Because an honest claim executes at some
                        // `now_secs in [prev_ckpt.timestamp_secs, curr_ckpt.timestamp_secs]` inside
                        // `[src_ts + T_MATURITY_SECS, src_ts + MAX_TELEPORT_TTL_SECS]`, the
                        // checkpoint interval `[prev_ckpt.ts, curr_ckpt.ts]` is disjoint from the
                        // valid claim window iff `curr_ckpt.ts < min_claim_ts` (immature) OR
                        // `prev_ckpt.ts > max_claim_ts` (post-TTL / post-refund double-mint!).
                        let min_claim_ts = src_ckpt.timestamp_secs.saturating_add(T_MATURITY_SECS);
                        let max_claim_ts =
                            src_ckpt.timestamp_secs.saturating_add(MAX_TELEPORT_TTL_SECS);
                        let window_violated = curr_ckpt.timestamp_secs < min_claim_ts
                            || prev_ckpt.timestamp_secs > max_claim_ts;
                        if !fields_mismatch && !window_violated {
                            return Err(HyperscaleBeaconError::TrivialNoFaultChallenge(
                                "inbound claim matches matured L1 outbox record; no fraud",
                            ));
                        }
                    }
                    UnbackedClaimProofKind::IntraCheckpointDuplicate {
                        dup_leaf_index,
                        dup_claim,
                        dup_claimed_leaf,
                        dup_path,
                    } => {
                        if *dup_leaf_index == *leaf_index {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "IntraCheckpointDuplicate requires two distinct leaf indices",
                            ));
                        }
                        if dup_claim.src_shard_id != claim.src_shard_id
                            || dup_claim.src_checkpoint_seq != claim.src_checkpoint_seq
                            || dup_claim.outbox_index != claim.outbox_index
                        {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "IntraCheckpointDuplicate leaves reference different outbox entries",
                            ));
                        }
                        let dup_hash = hash_inbound_sum_leaf(*dup_leaf_index, dup_claim);
                        if !ct_eq_32(&dup_hash, &dup_claimed_leaf.hash) {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "IntraCheckpointDuplicate dup_claimed_leaf.hash mismatch",
                            ));
                        }
                        let (dup_root_node, dup_ovf) =
                            walk_inbound_sum_path(*dup_claimed_leaf, dup_path);
                        if dup_ovf {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "IntraCheckpointDuplicate dup path overflowed",
                            ));
                        }
                        let dup_claims_root = hash_inbound_sum_root(&dup_root_node);
                        if !ct_eq_32(&dup_claims_root, &derived_claims_root) {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "IntraCheckpointDuplicate leaves do not belong to same inbound_claims_root",
                            ));
                        }
                    }
                    UnbackedClaimProofKind::PriorCheckpointNullifierReplay {
                        prev_accounts_root,
                        prev_outbox_root,
                        prev_inbound_claims_root,
                        prev_spent_map_len,
                        entry_index,
                        entry,
                        entry_path,
                        num_words,
                        word_index,
                        word_value,
                        word_merkle_path,
                    } => {
                        let prev_state_root = prev_shard_state_root.ok_or(
                            HyperscaleBeaconError::InvalidFaultWitness(
                                "PriorCheckpointNullifierReplay requires prev_shard_inclusion_proof",
                            ),
                        )?;
                        if *prev_spent_map_len == 0
                            || *entry_index >= *prev_spent_map_len
                            || entry.src_shard_id != claim.src_shard_id
                            || entry.src_checkpoint_seq != claim.src_checkpoint_seq
                            || claim.outbox_index >= entry.capacity_bits
                        {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "PriorCheckpointNullifierReplay entry metadata mismatch",
                            ));
                        }
                        let expected_num_words = entry.capacity_bits.div_ceil(64);
                        let expected_word_idx = claim.outbox_index / 64;
                        if *num_words != expected_num_words || *word_index != expected_word_idx {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "PriorCheckpointNullifierReplay bitmap word geometry mismatch",
                            ));
                        }
                        if ((*word_value >> (claim.outbox_index % 64)) & 1) == 0 {
                            return Err(HyperscaleBeaconError::TrivialNoFaultChallenge(
                                "nullifier bit was NOT set in prior checkpoint; no replay fraud",
                            ));
                        }
                        let word_depth = padded_merkle_depth(expected_num_words as usize)
                            .map_err(|_| {
                                HyperscaleBeaconError::InvalidFaultWitness("bad num_words")
                            })?;
                        if word_merkle_path.len() != word_depth {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "PriorCheckpointNullifierReplay word_merkle_path depth mismatch",
                            ));
                        }
                        let word_leaf = hash_bitmap_word_leaf(*word_index, *word_value);
                        let words_tree_root = fold_merkle_path_slice(
                            word_leaf,
                            *word_index as usize,
                            word_merkle_path,
                        )
                        .map_err(|_| {
                            HyperscaleBeaconError::InvalidFaultWitness("word Merkle fold failed")
                        })?;
                        let computed_word_root = hash_bitmap_words_root(
                            entry.capacity_bits,
                            *num_words,
                            &words_tree_root,
                        );
                        if !ct_eq_32(&computed_word_root, &entry.word_merkle_root) {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "PriorCheckpointNullifierReplay word_merkle_root mismatch",
                            ));
                        }
                        let map_depth = padded_merkle_depth(*prev_spent_map_len as usize)
                            .map_err(|_| {
                                HyperscaleBeaconError::InvalidFaultWitness("bad prev_spent_map_len")
                            })?;
                        if entry_path.len() != map_depth {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "PriorCheckpointNullifierReplay entry_path depth mismatch",
                            ));
                        }
                        let map_tree_root = fold_merkle_path_slice(
                            entry.hash_leaf(),
                            *entry_index as usize,
                            entry_path,
                        )
                        .map_err(|_| {
                            HyperscaleBeaconError::InvalidFaultWitness("entry Merkle fold failed")
                        })?;
                        let prev_spent_root =
                            hash_spent_map_root(*prev_spent_map_len, Some(&map_tree_root));
                        let expected_prev_state = compute_shard_state_root_v4(
                            prev_accounts_root,
                            prev_outbox_root,
                            &prev_spent_root,
                            prev_inbound_claims_root,
                        );
                        if !ct_eq_32(&expected_prev_state, prev_state_root) {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "PriorCheckpointNullifierReplay prev shard_state_root mismatch",
                            ));
                        }
                    }
                }
                Ok(derived_claims_root)
            }
        }
    }
}

/// Objective execution fault proven by an external full-execution watchtower within `T_maturity = 64 s`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WatchtowerFaultKind {
    /// Shard fabricated `cum_in` (the Round-2 R2-CRIT-02 exploit on a malicious shard).
    ForgedCumIn {
        claimed_cum_in: u128,
        verified_cum_in: u128,
    },
    /// Shard debited an account without valid WOTS+ authorization or miscomputed balance.
    UnauthorizedDebit {
        account: [u8; 32],
        claimed_balance: u64,
        expected_balance: u64,
    },
    /// Re-executing the shard wave produced a different Merkle state root.
    InvalidStateRoot {
        committed_state_root: [u8; 32],
        reexecuted_state_root: [u8; 32],
    },
    /// Shard checkpoint bypassed its strictly GROSS `TurnstileCap`.
    TurnstileCapBypass {
        prev_cum_out: u128,
        next_cum_out: u128,
        max_gross_cap: u128,
    },
}

impl WatchtowerFaultKind {
    /// Validate that the fault predicate is genuinely non-trivial.
    pub fn validate_non_trivial(&self) -> Result<(), HyperscaleBeaconError> {
        match *self {
            Self::ForgedCumIn {
                claimed_cum_in,
                verified_cum_in,
            } => {
                if claimed_cum_in == verified_cum_in {
                    return Err(HyperscaleBeaconError::TrivialNoFaultChallenge(
                        "claimed_cum_in equals verified_cum_in",
                    ));
                }
                Ok(())
            }
            Self::UnauthorizedDebit {
                claimed_balance,
                expected_balance,
                ..
            } => {
                if claimed_balance == expected_balance {
                    return Err(HyperscaleBeaconError::TrivialNoFaultChallenge(
                        "claimed_balance equals expected_balance",
                    ));
                }
                Ok(())
            }
            Self::InvalidStateRoot {
                committed_state_root,
                reexecuted_state_root,
            } => {
                if ct_eq_32(&committed_state_root, &reexecuted_state_root) {
                    return Err(HyperscaleBeaconError::TrivialNoFaultChallenge(
                        "committed_state_root equals reexecuted_state_root",
                    ));
                }
                Ok(())
            }
            Self::TurnstileCapBypass {
                prev_cum_out,
                next_cum_out,
                max_gross_cap,
            } => {
                // H-03: Regressing cum_out across checkpoints is itself a slashable turnstile fault.
                if next_cum_out < prev_cum_out {
                    return Ok(());
                }
                let delta = next_cum_out - prev_cum_out;
                if delta <= max_gross_cap {
                    return Err(HyperscaleBeaconError::TrivialNoFaultChallenge(
                        "gross delta_out does not exceed max_gross_cap",
                    ));
                }
                Ok(())
            }
        }
    }

    fn encode_into(&self, out: &mut Vec<u8>) {
        match *self {
            Self::ForgedCumIn {
                claimed_cum_in,
                verified_cum_in,
            } => {
                out.push(1);
                out.extend_from_slice(&claimed_cum_in.to_le_bytes());
                out.extend_from_slice(&verified_cum_in.to_le_bytes());
            }
            Self::UnauthorizedDebit {
                account,
                claimed_balance,
                expected_balance,
            } => {
                out.push(2);
                out.extend_from_slice(&account);
                out.extend_from_slice(&claimed_balance.to_le_bytes());
                out.extend_from_slice(&expected_balance.to_le_bytes());
            }
            Self::InvalidStateRoot {
                committed_state_root,
                reexecuted_state_root,
            } => {
                out.push(3);
                out.extend_from_slice(&committed_state_root);
                out.extend_from_slice(&reexecuted_state_root);
            }
            Self::TurnstileCapBypass {
                prev_cum_out,
                next_cum_out,
                max_gross_cap,
            } => {
                out.push(4);
                out.extend_from_slice(&prev_cum_out.to_le_bytes());
                out.extend_from_slice(&next_cum_out.to_le_bytes());
                out.extend_from_slice(&max_gross_cap.to_le_bytes());
            }
        }
    }

    fn decode_from(bytes: &[u8]) -> Result<(Self, usize), HyperscaleBeaconError> {
        if bytes.is_empty() {
            return Err(HyperscaleBeaconError::WireDecodeError(
                "missing WatchtowerFaultKind discriminant",
            ));
        }
        match bytes[0] {
            1 => {
                if bytes.len() < 33 {
                    return Err(HyperscaleBeaconError::WireDecodeError(
                        "truncated ForgedCumIn payload",
                    ));
                }
                let claimed_cum_in =
                    u128::from_le_bytes(bytes[1..17].try_into().expect("16 bytes"));
                let verified_cum_in =
                    u128::from_le_bytes(bytes[17..33].try_into().expect("16 bytes"));
                Ok((
                    Self::ForgedCumIn {
                        claimed_cum_in,
                        verified_cum_in,
                    },
                    33,
                ))
            }
            2 => {
                if bytes.len() < 49 {
                    return Err(HyperscaleBeaconError::WireDecodeError(
                        "truncated UnauthorizedDebit payload",
                    ));
                }
                let mut account = [0u8; 32];
                account.copy_from_slice(&bytes[1..33]);
                let claimed_balance =
                    u64::from_le_bytes(bytes[33..41].try_into().expect("8 bytes"));
                let expected_balance =
                    u64::from_le_bytes(bytes[41..49].try_into().expect("8 bytes"));
                Ok((
                    Self::UnauthorizedDebit {
                        account,
                        claimed_balance,
                        expected_balance,
                    },
                    49,
                ))
            }
            3 => {
                if bytes.len() < 65 {
                    return Err(HyperscaleBeaconError::WireDecodeError(
                        "truncated InvalidStateRoot payload",
                    ));
                }
                let mut committed_state_root = [0u8; 32];
                committed_state_root.copy_from_slice(&bytes[1..33]);
                let mut reexecuted_state_root = [0u8; 32];
                reexecuted_state_root.copy_from_slice(&bytes[33..65]);
                Ok((
                    Self::InvalidStateRoot {
                        committed_state_root,
                        reexecuted_state_root,
                    },
                    65,
                ))
            }
            4 => {
                if bytes.len() < 49 {
                    return Err(HyperscaleBeaconError::WireDecodeError(
                        "truncated TurnstileCapBypass payload",
                    ));
                }
                let prev_cum_out = u128::from_le_bytes(bytes[1..17].try_into().expect("16 bytes"));
                let next_cum_out =
                    u128::from_le_bytes(bytes[17..33].try_into().expect("16 bytes"));
                let max_gross_cap =
                    u128::from_le_bytes(bytes[33..49].try_into().expect("16 bytes"));
                Ok((
                    Self::TurnstileCapBypass {
                        prev_cum_out,
                        next_cum_out,
                        max_gross_cap,
                    },
                    49,
                ))
            }
            _ => Err(HyperscaleBeaconError::WireDecodeError(
                "unknown WatchtowerFaultKind discriminant",
            )),
        }
    }
}

/// Kind of step-chaining discontinuity proven by [`WatchtowerFaultWitness::StepChainMismatch`]
/// (`R15-CRIT-02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StepChainDiscontinuityKind {
    /// Adjacent steps `step[step_index].post_step_state_root != step[step_index + 1].pre_step_state_root`.
    AdjacentSteps,
    /// First step `step[0].pre_step_state_root != prev_ckpt.shard_state_root`.
    StepZeroPreMismatch,
    /// Last step `step[step_count - 1].post_step_state_root != curr_ckpt.shard_state_root`.
    FinalStepPostMismatch,
}

/// Cryptographic fault witness objectively proving a [`WatchtowerFaultKind`] against finalized L1
/// `GlobalCheckpointRoot`s (`CRIT-05`, `C-01`, `C-02`, `C-03`, `H-02`, `R15-CRIT-02`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WatchtowerFaultWitness {
    /// Legacy compact `ForgedCumIn` witness (retained for non-mainnet demo compatibility;
    /// production shards use [`Self::ForgedCumInMerkle`] against unified 4-component state roots).
    ForgedCumIn {
        curr_shard_inclusion_proof: Box<FractalShardInclusionProof>,
        prev_shard_inclusion_proof: Option<Box<FractalShardInclusionProof>>,
        accounts_root: [u8; 32],
        outbox_root: [u8; 32],
        inbound_claim_amounts: Vec<u128>,
    },
    /// Proves `UnauthorizedDebit` (`C-01` + `H-02` + `R15-CRIT-02`): for ANY single-tx or multi-tx
    /// wave (`step_count >= 1`), the exact `(validator_id, debit_tx_digest, committed_invalid_sig)`
    /// committed at step `step_index` in the shard's L1-anchored wave header fails WOTS+
    /// verification for `account_owner_pk` (accepting empty/malformed non-`VW2+` bytes!).
    UnauthorizedDebit {
        prev_shard_inclusion_proof: Box<FractalShardInclusionProof>,
        curr_shard_inclusion_proof: Box<FractalShardInclusionProof>,
        step_index: u64,
        step_count: u64,
        step_merkle_path: Vec<[u8; 32]>,
        prev_accounts_root: [u8; 32],
        prev_outbox_root: [u8; 32],
        prev_spent_nullifiers_root: [u8; 32],
        prev_inbound_claims_root: [u8; 32],
        curr_accounts_root: [u8; 32],
        curr_outbox_root: [u8; 32],
        curr_spent_nullifiers_root: [u8; 32],
        curr_inbound_claims_root: [u8; 32],
        account_leaf_index: u64,
        prev_account_count: u64,
        curr_account_count: u64,
        prev_auth_digest: [u8; 32],
        curr_auth_digest: [u8; 32],
        step_auth_commitment: [u8; 32],
        prev_account_merkle_path: Vec<[u8; 32]>,
        curr_account_merkle_path: Vec<[u8; 32]>,
        account_owner_pk: HashOtsPublicKey,
        debit_tx_digest: [u8; 32],
        committed_invalid_sig: ValidatorVoteSig,
    },
    /// Proves `InvalidStateRoot` (`C-02`, `R15-CRIT-02`, `R16-CRIT-06`): re-executing a canonical
    /// structured [`ShardDebitTx`] at step `step_index` of `step_count` (verified inside the
    /// L1-committed wave header with exact `step_auth_commitment` binding!) deterministically
    /// derives all 4 post-step roots (or detects overdraft / zero-debit / self-transfer /
    /// recipient-overflow invalid executions) and proves `reexecuted_state_root != claimed_post_step_state_root`.
    InvalidStateRoot {
        prev_shard_inclusion_proof: Box<FractalShardInclusionProof>,
        curr_shard_inclusion_proof: Box<FractalShardInclusionProof>,
        step_index: u64,
        step_count: u64,
        step_merkle_path: Vec<[u8; 32]>,
        step_auth_commitment: [u8; 32],
        pre_accounts_root: [u8; 32],
        pre_outbox_root: [u8; 32],
        pre_spent_nullifiers_root: [u8; 32],
        pre_inbound_claims_root: [u8; 32],
        claimed_post_step_state_root: [u8; 32],
        account_leaf_index: u64,
        account_count: u64,
        prev_balance: u64,
        prev_auth_digest: [u8; 32],
        prev_account_merkle_path: Vec<[u8; 32]>,
        tx: ShardDebitTx,
        recipient_witness: Option<RecipientAccountStepWitness>,
        valid_tx_sig: ValidatorVoteSig,
        account_owner_pk: HashOtsPublicKey,
    },
    /// Proves `TurnstileCapBypass` (or monotonic `cum_out` regression, `H-03`) directly from
    /// consecutive L1-anchored shard supply vectors (`C - 1 -> C`) and `prev_shard_total_bond`.
    TurnstileCapBypass {
        prev_shard_inclusion_proof: Box<FractalShardInclusionProof>,
        curr_shard_inclusion_proof: Box<FractalShardInclusionProof>,
    },
    /// Production O(log N) `ForgedCumIn` proof against unified 4-component `compute_shard_state_root_v4`
    /// (`C-03`, `R16-HIGH-11`), proving inbound-claim sum/tree forgery or unbacked source-bound
    /// claim fabrication for ANY number of inbound claims (`160,000+` claims/checkpoint in `< 3 KB`)
    /// alongside `spent_nullifiers_root`.
    ForgedCumInMerkle {
        curr_shard_inclusion_proof: Box<FractalShardInclusionProof>,
        prev_shard_inclusion_proof: Option<Box<FractalShardInclusionProof>>,
        accounts_root: [u8; 32],
        outbox_root: [u8; 32],
        spent_nullifiers_root: [u8; 32],
        inbound_claims_proof: InboundClaimsSumFraudWitness,
    },
    /// Proves `InvalidStateRoot` via step-chaining discontinuity (`R15-CRIT-02`): either
    /// `step[i].post_step_state_root != step[i + 1].pre_step_state_root`, or
    /// `step[0].pre_step_state_root != prev_ckpt.shard_state_root`, or
    /// `step[step_count - 1].post_step_state_root != curr_ckpt.shard_state_root`
    /// inside an L1-committed multi-tx wave header.
    StepChainMismatch {
        prev_shard_inclusion_proof: Box<FractalShardInclusionProof>,
        curr_shard_inclusion_proof: Box<FractalShardInclusionProof>,
        discontinuity_kind: StepChainDiscontinuityKind,
        step_index: u64,
        step_count: u64,
        left_pre_state_root: [u8; 32],
        left_post_state_root: [u8; 32],
        left_tx_digest: [u8; 32],
        left_step_auth_commitment: [u8; 32],
        left_step_merkle_path: Vec<[u8; 32]>,
        /// Required when `discontinuity_kind == AdjacentSteps` (opening `step_index + 1`).
        right_step: Option<([u8; 32], [u8; 32], [u8; 32], [u8; 32], Vec<[u8; 32]>)>,
    },
}

impl WatchtowerFaultWitness {
    /// Encode this witness into canonical bounded bytes.
    pub fn encode_into(&self, out: &mut Vec<u8>) -> Result<(), HyperscaleBeaconError> {
        match self {
            Self::ForgedCumIn {
                curr_shard_inclusion_proof,
                prev_shard_inclusion_proof,
                accounts_root,
                outbox_root,
                inbound_claim_amounts,
            } => {
                if inbound_claim_amounts.len() > MAX_WATCHTOWER_INBOUND_CLAIMS {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "inbound_claim_amounts exceeds MAX_WATCHTOWER_INBOUND_CLAIMS",
                    ));
                }
                out.push(1);
                out.extend_from_slice(&curr_shard_inclusion_proof.to_wire_bytes());
                match prev_shard_inclusion_proof {
                    None => out.push(0),
                    Some(prev) => {
                        out.push(1);
                        out.extend_from_slice(&prev.to_wire_bytes());
                    }
                }
                out.extend_from_slice(accounts_root);
                out.extend_from_slice(outbox_root);
                out.push(inbound_claim_amounts.len() as u8);
                for &amt in inbound_claim_amounts {
                    out.extend_from_slice(&amt.to_le_bytes());
                }
            }
            Self::UnauthorizedDebit {
                prev_shard_inclusion_proof,
                curr_shard_inclusion_proof,
                step_index,
                step_count,
                step_merkle_path,
                prev_accounts_root,
                prev_outbox_root,
                prev_spent_nullifiers_root,
                prev_inbound_claims_root,
                curr_accounts_root,
                curr_outbox_root,
                curr_spent_nullifiers_root,
                curr_inbound_claims_root,
                account_leaf_index,
                prev_account_count,
                curr_account_count,
                prev_auth_digest,
                curr_auth_digest,
                step_auth_commitment,
                prev_account_merkle_path,
                curr_account_merkle_path,
                account_owner_pk,
                debit_tx_digest,
                committed_invalid_sig,
            } => {
                out.push(2);
                out.extend_from_slice(&prev_shard_inclusion_proof.to_wire_bytes());
                out.extend_from_slice(&curr_shard_inclusion_proof.to_wire_bytes());
                out.extend_from_slice(&step_index.to_le_bytes());
                out.extend_from_slice(&step_count.to_le_bytes());
                encode_hash_vec(step_merkle_path, out)?;
                out.extend_from_slice(prev_accounts_root);
                out.extend_from_slice(prev_outbox_root);
                out.extend_from_slice(prev_spent_nullifiers_root);
                out.extend_from_slice(prev_inbound_claims_root);
                out.extend_from_slice(curr_accounts_root);
                out.extend_from_slice(curr_outbox_root);
                out.extend_from_slice(curr_spent_nullifiers_root);
                out.extend_from_slice(curr_inbound_claims_root);
                out.extend_from_slice(&account_leaf_index.to_le_bytes());
                out.extend_from_slice(&prev_account_count.to_le_bytes());
                out.extend_from_slice(&curr_account_count.to_le_bytes());
                out.extend_from_slice(prev_auth_digest);
                out.extend_from_slice(curr_auth_digest);
                out.extend_from_slice(step_auth_commitment);
                encode_hash_vec(prev_account_merkle_path, out)?;
                encode_hash_vec(curr_account_merkle_path, out)?;
                encode_ots_pubkey(account_owner_pk, out)?;
                out.extend_from_slice(debit_tx_digest);
                // H-02: Raw length-bounded codec accepting empty/malformed non-VW2+ signatures!
                encode_raw_invalid_sig(committed_invalid_sig, out)?;
            }
            Self::InvalidStateRoot {
                prev_shard_inclusion_proof,
                curr_shard_inclusion_proof,
                step_index,
                step_count,
                step_merkle_path,
                step_auth_commitment,
                pre_accounts_root,
                pre_outbox_root,
                pre_spent_nullifiers_root,
                pre_inbound_claims_root,
                claimed_post_step_state_root,
                account_leaf_index,
                account_count,
                prev_balance,
                prev_auth_digest,
                prev_account_merkle_path,
                tx,
                recipient_witness,
                valid_tx_sig,
                account_owner_pk,
            } => {
                out.push(3);
                out.extend_from_slice(&prev_shard_inclusion_proof.to_wire_bytes());
                out.extend_from_slice(&curr_shard_inclusion_proof.to_wire_bytes());
                out.extend_from_slice(&step_index.to_le_bytes());
                out.extend_from_slice(&step_count.to_le_bytes());
                encode_hash_vec(step_merkle_path, out)?;
                out.extend_from_slice(step_auth_commitment);
                out.extend_from_slice(pre_accounts_root);
                out.extend_from_slice(pre_outbox_root);
                out.extend_from_slice(pre_spent_nullifiers_root);
                out.extend_from_slice(pre_inbound_claims_root);
                out.extend_from_slice(claimed_post_step_state_root);
                out.extend_from_slice(&account_leaf_index.to_le_bytes());
                out.extend_from_slice(&account_count.to_le_bytes());
                out.extend_from_slice(&prev_balance.to_le_bytes());
                out.extend_from_slice(prev_auth_digest);
                encode_hash_vec(prev_account_merkle_path, out)?;
                tx.encode_into(out);
                match recipient_witness {
                    None => out.push(0),
                    Some(rw) => {
                        out.push(1);
                        rw.encode_into(out)?;
                    }
                }
                encode_vote_sig(valid_tx_sig, out)?;
                encode_ots_pubkey(account_owner_pk, out)?;
            }
            Self::TurnstileCapBypass {
                prev_shard_inclusion_proof,
                curr_shard_inclusion_proof,
            } => {
                out.push(4);
                out.extend_from_slice(&prev_shard_inclusion_proof.to_wire_bytes());
                out.extend_from_slice(&curr_shard_inclusion_proof.to_wire_bytes());
            }
            Self::ForgedCumInMerkle {
                curr_shard_inclusion_proof,
                prev_shard_inclusion_proof,
                accounts_root,
                outbox_root,
                spent_nullifiers_root,
                inbound_claims_proof,
            } => {
                out.push(5);
                out.extend_from_slice(&curr_shard_inclusion_proof.to_wire_bytes());
                match prev_shard_inclusion_proof {
                    None => out.push(0),
                    Some(prev) => {
                        out.push(1);
                        out.extend_from_slice(&prev.to_wire_bytes());
                    }
                }
                out.extend_from_slice(accounts_root);
                out.extend_from_slice(outbox_root);
                out.extend_from_slice(spent_nullifiers_root);
                inbound_claims_proof.encode_into(out)?;
            }
            Self::StepChainMismatch {
                prev_shard_inclusion_proof,
                curr_shard_inclusion_proof,
                discontinuity_kind,
                step_index,
                step_count,
                left_pre_state_root,
                left_post_state_root,
                left_tx_digest,
                left_step_auth_commitment,
                left_step_merkle_path,
                right_step,
            } => {
                out.push(6);
                out.extend_from_slice(&prev_shard_inclusion_proof.to_wire_bytes());
                out.extend_from_slice(&curr_shard_inclusion_proof.to_wire_bytes());
                let kind_byte = match discontinuity_kind {
                    StepChainDiscontinuityKind::AdjacentSteps => 1u8,
                    StepChainDiscontinuityKind::StepZeroPreMismatch => 2u8,
                    StepChainDiscontinuityKind::FinalStepPostMismatch => 3u8,
                };
                out.push(kind_byte);
                out.extend_from_slice(&step_index.to_le_bytes());
                out.extend_from_slice(&step_count.to_le_bytes());
                out.extend_from_slice(left_pre_state_root);
                out.extend_from_slice(left_post_state_root);
                out.extend_from_slice(left_tx_digest);
                out.extend_from_slice(left_step_auth_commitment);
                encode_hash_vec(left_step_merkle_path, out)?;
                match right_step {
                    None => out.push(0),
                    Some((r_pre, r_post, r_tx, r_auth, r_path)) => {
                        out.push(1);
                        out.extend_from_slice(r_pre);
                        out.extend_from_slice(r_post);
                        out.extend_from_slice(r_tx);
                        out.extend_from_slice(r_auth);
                        encode_hash_vec(r_path, out)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Decode a bounded [`WatchtowerFaultWitness`] from `bytes` starting at `*off`.
    pub fn decode_from(bytes: &[u8], off: &mut usize) -> Result<Self, HyperscaleBeaconError> {
        if bytes.len().saturating_sub(*off) < 1 {
            return Err(HyperscaleBeaconError::WireDecodeError(
                "missing WatchtowerFaultWitness discriminant",
            ));
        }
        let disc = bytes[*off];
        *off += 1;
        match disc {
            1 => {
                let curr_shard_inclusion_proof = Box::new(read_inclusion_proof(bytes, off)?);
                if bytes.len().saturating_sub(*off) < 1 {
                    return Err(HyperscaleBeaconError::WireDecodeError(
                        "truncated ForgedCumIn prev flag",
                    ));
                }
                let has_prev = bytes[*off];
                *off += 1;
                let prev_shard_inclusion_proof = match has_prev {
                    0 => None,
                    1 => Some(Box::new(read_inclusion_proof(bytes, off)?)),
                    _ => {
                        return Err(HyperscaleBeaconError::WireDecodeError(
                            "invalid ForgedCumIn prev flag",
                        ));
                    }
                };
                let accounts_root = read_32(bytes, off)?;
                let outbox_root = read_32(bytes, off)?;
                if bytes.len().saturating_sub(*off) < 1 {
                    return Err(HyperscaleBeaconError::WireDecodeError(
                        "truncated ForgedCumIn claim count",
                    ));
                }
                let count = bytes[*off] as usize;
                *off += 1;
                if count > MAX_WATCHTOWER_INBOUND_CLAIMS
                    || bytes.len().saturating_sub(*off) < count * 16
                {
                    return Err(HyperscaleBeaconError::WireDecodeError(
                        "invalid ForgedCumIn claim count",
                    ));
                }
                let mut inbound_claim_amounts = Vec::with_capacity(count);
                for _ in 0..count {
                    let amt = u128::from_le_bytes(
                        bytes[*off..*off + 16].try_into().expect("16 bytes"),
                    );
                    *off += 16;
                    inbound_claim_amounts.push(amt);
                }
                Ok(Self::ForgedCumIn {
                    curr_shard_inclusion_proof,
                    prev_shard_inclusion_proof,
                    accounts_root,
                    outbox_root,
                    inbound_claim_amounts,
                })
            }
            2 => {
                let prev_shard_inclusion_proof = Box::new(read_inclusion_proof(bytes, off)?);
                let curr_shard_inclusion_proof = Box::new(read_inclusion_proof(bytes, off)?);
                let step_index = read_u64(bytes, off)?;
                let step_count = read_u64(bytes, off)?;
                let step_merkle_path = decode_hash_vec(bytes, off)?;
                let prev_accounts_root = read_32(bytes, off)?;
                let prev_outbox_root = read_32(bytes, off)?;
                let prev_spent_nullifiers_root = read_32(bytes, off)?;
                let prev_inbound_claims_root = read_32(bytes, off)?;
                let curr_accounts_root = read_32(bytes, off)?;
                let curr_outbox_root = read_32(bytes, off)?;
                let curr_spent_nullifiers_root = read_32(bytes, off)?;
                let curr_inbound_claims_root = read_32(bytes, off)?;
                let account_leaf_index = read_u64(bytes, off)?;
                let prev_account_count = read_u64(bytes, off)?;
                let curr_account_count = read_u64(bytes, off)?;
                let prev_auth_digest = read_32(bytes, off)?;
                let curr_auth_digest = read_32(bytes, off)?;
                let step_auth_commitment = read_32(bytes, off)?;
                let prev_account_merkle_path = decode_hash_vec(bytes, off)?;
                let curr_account_merkle_path = decode_hash_vec(bytes, off)?;
                let account_owner_pk = decode_ots_pubkey(bytes, off)?;
                let debit_tx_digest = read_32(bytes, off)?;
                let committed_invalid_sig = decode_raw_invalid_sig(bytes, off)?;
                Ok(Self::UnauthorizedDebit {
                    prev_shard_inclusion_proof,
                    curr_shard_inclusion_proof,
                    step_index,
                    step_count,
                    step_merkle_path,
                    prev_accounts_root,
                    prev_outbox_root,
                    prev_spent_nullifiers_root,
                    prev_inbound_claims_root,
                    curr_accounts_root,
                    curr_outbox_root,
                    curr_spent_nullifiers_root,
                    curr_inbound_claims_root,
                    account_leaf_index,
                    prev_account_count,
                    curr_account_count,
                    prev_auth_digest,
                    curr_auth_digest,
                    step_auth_commitment,
                    prev_account_merkle_path,
                    curr_account_merkle_path,
                    account_owner_pk,
                    debit_tx_digest,
                    committed_invalid_sig,
                })
            }
            3 => {
                let prev_shard_inclusion_proof = Box::new(read_inclusion_proof(bytes, off)?);
                let curr_shard_inclusion_proof = Box::new(read_inclusion_proof(bytes, off)?);
                let step_index = read_u64(bytes, off)?;
                let step_count = read_u64(bytes, off)?;
                let step_merkle_path = decode_hash_vec(bytes, off)?;
                let step_auth_commitment = read_32(bytes, off)?;
                let pre_accounts_root = read_32(bytes, off)?;
                let pre_outbox_root = read_32(bytes, off)?;
                let pre_spent_nullifiers_root = read_32(bytes, off)?;
                let pre_inbound_claims_root = read_32(bytes, off)?;
                let claimed_post_step_state_root = read_32(bytes, off)?;
                let account_leaf_index = read_u64(bytes, off)?;
                let account_count = read_u64(bytes, off)?;
                let prev_balance = read_u64(bytes, off)?;
                let prev_auth_digest = read_32(bytes, off)?;
                let prev_account_merkle_path = decode_hash_vec(bytes, off)?;
                let tx = ShardDebitTx::decode_from(bytes, off)?;
                if bytes.len().saturating_sub(*off) < 1 {
                    return Err(HyperscaleBeaconError::WireDecodeError(
                        "truncated InvalidStateRoot recipient_witness flag",
                    ));
                }
                let has_recip = bytes[*off];
                *off += 1;
                let recipient_witness = match has_recip {
                    0 => None,
                    1 => Some(RecipientAccountStepWitness::decode_from(bytes, off)?),
                    _ => {
                        return Err(HyperscaleBeaconError::WireDecodeError(
                            "invalid InvalidStateRoot recipient_witness flag",
                        ));
                    }
                };
                let valid_tx_sig = decode_vote_sig(bytes, off)?;
                let account_owner_pk = decode_ots_pubkey(bytes, off)?;
                Ok(Self::InvalidStateRoot {
                    prev_shard_inclusion_proof,
                    curr_shard_inclusion_proof,
                    step_index,
                    step_count,
                    step_merkle_path,
                    step_auth_commitment,
                    pre_accounts_root,
                    pre_outbox_root,
                    pre_spent_nullifiers_root,
                    pre_inbound_claims_root,
                    claimed_post_step_state_root,
                    account_leaf_index,
                    account_count,
                    prev_balance,
                    prev_auth_digest,
                    prev_account_merkle_path,
                    tx,
                    recipient_witness,
                    valid_tx_sig,
                    account_owner_pk,
                })
            }
            4 => {
                let prev_shard_inclusion_proof = Box::new(read_inclusion_proof(bytes, off)?);
                let curr_shard_inclusion_proof = Box::new(read_inclusion_proof(bytes, off)?);
                Ok(Self::TurnstileCapBypass {
                    prev_shard_inclusion_proof,
                    curr_shard_inclusion_proof,
                })
            }
            5 => {
                let curr_shard_inclusion_proof = Box::new(read_inclusion_proof(bytes, off)?);
                if bytes.len().saturating_sub(*off) < 1 {
                    return Err(HyperscaleBeaconError::WireDecodeError(
                        "truncated ForgedCumInMerkle prev flag",
                    ));
                }
                let has_prev = bytes[*off];
                *off += 1;
                let prev_shard_inclusion_proof = match has_prev {
                    0 => None,
                    1 => Some(Box::new(read_inclusion_proof(bytes, off)?)),
                    _ => {
                        return Err(HyperscaleBeaconError::WireDecodeError(
                            "invalid ForgedCumInMerkle prev flag",
                        ));
                    }
                };
                let accounts_root = read_32(bytes, off)?;
                let outbox_root = read_32(bytes, off)?;
                let spent_nullifiers_root = read_32(bytes, off)?;
                let inbound_claims_proof = InboundClaimsSumFraudWitness::decode_from(bytes, off)?;
                Ok(Self::ForgedCumInMerkle {
                    curr_shard_inclusion_proof,
                    prev_shard_inclusion_proof,
                    accounts_root,
                    outbox_root,
                    spent_nullifiers_root,
                    inbound_claims_proof,
                })
            }
            6 => {
                let prev_shard_inclusion_proof = Box::new(read_inclusion_proof(bytes, off)?);
                let curr_shard_inclusion_proof = Box::new(read_inclusion_proof(bytes, off)?);
                if bytes.len().saturating_sub(*off) < 1 {
                    return Err(HyperscaleBeaconError::WireDecodeError(
                        "truncated StepChainMismatch kind",
                    ));
                }
                let discontinuity_kind = match bytes[*off] {
                    1 => StepChainDiscontinuityKind::AdjacentSteps,
                    2 => StepChainDiscontinuityKind::StepZeroPreMismatch,
                    3 => StepChainDiscontinuityKind::FinalStepPostMismatch,
                    _ => {
                        return Err(HyperscaleBeaconError::WireDecodeError(
                            "invalid StepChainMismatch kind",
                        ));
                    }
                };
                *off += 1;
                let step_index = read_u64(bytes, off)?;
                let step_count = read_u64(bytes, off)?;
                let left_pre_state_root = read_32(bytes, off)?;
                let left_post_state_root = read_32(bytes, off)?;
                let left_tx_digest = read_32(bytes, off)?;
                let left_step_auth_commitment = read_32(bytes, off)?;
                let left_step_merkle_path = decode_hash_vec(bytes, off)?;
                if bytes.len().saturating_sub(*off) < 1 {
                    return Err(HyperscaleBeaconError::WireDecodeError(
                        "truncated StepChainMismatch right_step flag",
                    ));
                }
                let has_right = bytes[*off];
                *off += 1;
                let right_step = match has_right {
                    0 => None,
                    1 => {
                        let r_pre = read_32(bytes, off)?;
                        let r_post = read_32(bytes, off)?;
                        let r_tx = read_32(bytes, off)?;
                        let r_auth = read_32(bytes, off)?;
                        let r_path = decode_hash_vec(bytes, off)?;
                        Some((r_pre, r_post, r_tx, r_auth, r_path))
                    }
                    _ => {
                        return Err(HyperscaleBeaconError::WireDecodeError(
                            "invalid StepChainMismatch right_step flag",
                        ));
                    }
                };
                Ok(Self::StepChainMismatch {
                    prev_shard_inclusion_proof,
                    curr_shard_inclusion_proof,
                    discontinuity_kind,
                    step_index,
                    step_count,
                    left_pre_state_root,
                    left_post_state_root,
                    left_tx_digest,
                    left_step_auth_commitment,
                    left_step_merkle_path,
                    right_step,
                })
            }
            _ => Err(HyperscaleBeaconError::WireDecodeError(
                "unknown WatchtowerFaultWitness discriminant",
            )),
        }
    }

    /// Domain-separated SHA3-256 commitment over the canonical encoding of this fault witness.
    pub fn digest(&self) -> Result<[u8; 32], HyperscaleBeaconError> {
        let mut buf = Vec::with_capacity(4_096);
        self.encode_into(&mut buf)?;
        let mut h = Sha3_256::new();
        h.update(DOMAIN_WATCHTOWER_WITNESS);
        h.update(&buf);
        Ok(h.finalize())
    }
}

/// Trusted L1 consensus verification context supplied to [`WatchtowerChallengeVerifier::verify_challenge`]
/// so watchtowers can NEVER spoof timestamps, wave headers, or shard states (`CRIT-05`).
pub struct WatchtowerL1Context<'a> {
    /// Trusted finalized `GlobalCheckpointRoot::global_root` at the challenged checkpoint `C`.
    pub expected_global_root: &'a [u8; 32],
    /// Finalized L1 `GlobalCheckpointRoot` at checkpoint `C`.
    pub anchored_global_ckpt: &'a GlobalCheckpointRoot,
    /// Previous finalized L1 `GlobalCheckpointRoot` at checkpoint `C - 1` and its trusted root.
    pub prev_global_ckpt: Option<(&'a GlobalCheckpointRoot, &'a [u8; 32])>,
    /// Current L1 consensus timestamp in seconds (`l1_now_secs - src_ts < T_MATURITY_SECS`).
    pub l1_now_secs: u64,
    /// Shard total validator bond at `C - 1` (required for `TurnstileCapBypass`).
    pub prev_shard_total_bond: Option<u128>,
    /// L1-committed wave header digest for `wave_height` (required for `InvalidStateRoot`).
    pub expected_wave_header_digest: Option<&'a [u8; 32]>,
}

/// Compact WOTS+-signed watchtower fraud challenge (`<= 16,384 B`) emitted inside `T_maturity = 64 s`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WatchtowerFraudChallenge {
    pub chain_id: u64,
    pub shard_id: u16,
    pub rotation_epoch: RotationEpoch,
    pub src_checkpoint_seq: u64,
    pub src_timestamp_secs: u64,
    pub challenge_timestamp_secs: u64,
    pub wave_height: u64,
    pub watchtower_index: u8,
    pub watchtower_pubkey: [u8; 32],
    pub fault: WatchtowerFaultKind,
    pub committed_wave_header_digest: [u8; 32],
    pub witness_digest: [u8; 32],
    pub witness: WatchtowerFaultWitness,
    pub watchtower_signature: ValidatorVoteSig,
}

impl WatchtowerFraudChallenge {
    /// Compute the canonical challenge transcript digest bound into `watchtower_signature`.
    pub fn challenge_digest(&self) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(DOMAIN_WATCHTOWER_CHALLENGE);
        h.update(&self.chain_id.to_le_bytes());
        h.update(&self.shard_id.to_le_bytes());
        h.update(&self.rotation_epoch.0.to_le_bytes());
        h.update(&self.src_checkpoint_seq.to_le_bytes());
        h.update(&self.src_timestamp_secs.to_le_bytes());
        h.update(&self.challenge_timestamp_secs.to_le_bytes());
        h.update(&self.wave_height.to_le_bytes());
        h.update(&[self.watchtower_index]);
        h.update(&self.watchtower_pubkey);
        let mut fault_bytes = Vec::with_capacity(65);
        self.fault.encode_into(&mut fault_bytes);
        h.update(&fault_bytes);
        h.update(&self.committed_wave_header_digest);
        h.update(&self.witness_digest);
        h.finalize()
    }

    /// Compute the canonical signing message authenticated by the watchtower's WOTS+ key.
    pub fn signing_message(
        watchtower_pubkey: &[u8; 32],
        cohort_root: &[u8; 32],
        challenge_digest: &[u8; 32],
    ) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(DOMAIN_WATCHTOWER_AUTH);
        h.update(watchtower_pubkey);
        h.update(cohort_root);
        h.update(challenge_digest);
        h.finalize()
    }

    /// Construct and sign a [`WatchtowerFraudChallenge`] using the assigned watchtower's genuine
    /// stateful WOTS+ [`HashOtsValidatorKey`] (`CRIT-05`).
    #[allow(clippy::too_many_arguments)]
    pub fn create_signed(
        assignment: &WatchtowerAssignment,
        watchtower_index: u8,
        signer_key: &HashOtsValidatorKey,
        src_checkpoint_seq: u64,
        src_timestamp_secs: u64,
        challenge_timestamp_secs: u64,
        wave_height: u64,
        fault: WatchtowerFaultKind,
        committed_wave_header_digest: [u8; 32],
        witness: WatchtowerFaultWitness,
    ) -> Result<Self, HyperscaleBeaconError> {
        let idx = watchtower_index as usize;
        if idx >= WATCHTOWERS_PER_SHARD {
            return Err(HyperscaleBeaconError::InvalidWatchtowerIndex(
                watchtower_index,
            ));
        }
        let watchtower_pubkey = assignment.watchtowers[idx];
        if !ct_eq_32(&signer_key.public_commitment, &watchtower_pubkey) {
            return Err(HyperscaleBeaconError::UnassignedWatchtower(
                signer_key.public_commitment,
            ));
        }
        let witness_digest = witness.digest()?;
        let mut challenge = Self {
            chain_id: assignment.chain_id,
            shard_id: assignment.shard_id,
            rotation_epoch: assignment.rotation_epoch,
            src_checkpoint_seq,
            src_timestamp_secs,
            challenge_timestamp_secs,
            wave_height,
            watchtower_index,
            watchtower_pubkey,
            fault,
            committed_wave_header_digest,
            witness_digest,
            witness,
            watchtower_signature: ValidatorVoteSig {
                validator_id: signer_key.validator_id,
                ots_sig_bytes: Vec::new(),
                uss_tag: None,
            },
        };
        let digest = challenge.challenge_digest();
        let sign_msg = Self::signing_message(&watchtower_pubkey, &assignment.cohort_root, &digest);
        challenge.watchtower_signature = signer_key
            .try_sign_message(&sign_msg)
            .map_err(|_| HyperscaleBeaconError::WotsSigningFailed("watchtower challenge WOTS+ sign"))?;
        Ok(challenge)
    }

    /// Bounded wire serialization (strictly checked `<= MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES`).
    pub fn to_wire_bytes(&self) -> Result<Vec<u8>, HyperscaleBeaconError> {
        let mut out = Vec::with_capacity(4_096);
        out.extend_from_slice(&self.chain_id.to_le_bytes());
        out.extend_from_slice(&self.shard_id.to_le_bytes());
        out.extend_from_slice(&self.rotation_epoch.0.to_le_bytes());
        out.extend_from_slice(&self.src_checkpoint_seq.to_le_bytes());
        out.extend_from_slice(&self.src_timestamp_secs.to_le_bytes());
        out.extend_from_slice(&self.challenge_timestamp_secs.to_le_bytes());
        out.extend_from_slice(&self.wave_height.to_le_bytes());
        out.push(self.watchtower_index);
        out.extend_from_slice(&self.watchtower_pubkey);
        self.fault.encode_into(&mut out);
        out.extend_from_slice(&self.committed_wave_header_digest);
        out.extend_from_slice(&self.witness_digest);
        self.witness.encode_into(&mut out)?;
        encode_vote_sig(&self.watchtower_signature, &mut out)?;
        if out.len() > MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES {
            return Err(HyperscaleBeaconError::WirePayloadTooLarge {
                max: MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES,
                actual: out.len(),
            });
        }
        Ok(out)
    }

    /// Strictly bounded wire decoder for [`WatchtowerFraudChallenge`].
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, HyperscaleBeaconError> {
        if bytes.len() > MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES {
            return Err(HyperscaleBeaconError::WirePayloadTooLarge {
                max: MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES,
                actual: bytes.len(),
            });
        }
        let prefix_len = 8 + 2 + 8 + 8 + 8 + 8 + 8 + 1 + 32;
        if bytes.len() < prefix_len + 1 + 64 {
            return Err(HyperscaleBeaconError::WireDecodeError(
                "WatchtowerFraudChallenge truncated",
            ));
        }
        let chain_id = u64::from_le_bytes(bytes[0..8].try_into().expect("8 bytes"));
        let shard_id = u16::from_le_bytes([bytes[8], bytes[9]]);
        if (shard_id as usize) >= HYPERSCALE_SHARDS {
            return Err(HyperscaleBeaconError::ShardOutOfRange(shard_id));
        }
        let rotation_epoch = RotationEpoch(u64::from_le_bytes(
            bytes[10..18].try_into().expect("8 bytes"),
        ));
        let src_checkpoint_seq = u64::from_le_bytes(bytes[18..26].try_into().expect("8 bytes"));
        let src_timestamp_secs = u64::from_le_bytes(bytes[26..34].try_into().expect("8 bytes"));
        let challenge_timestamp_secs =
            u64::from_le_bytes(bytes[34..42].try_into().expect("8 bytes"));
        let wave_height = u64::from_le_bytes(bytes[42..50].try_into().expect("8 bytes"));
        let watchtower_index = bytes[50];
        if (watchtower_index as usize) >= WATCHTOWERS_PER_SHARD {
            return Err(HyperscaleBeaconError::InvalidWatchtowerIndex(
                watchtower_index,
            ));
        }
        let mut watchtower_pubkey = [0u8; 32];
        watchtower_pubkey.copy_from_slice(&bytes[51..83]);

        let (fault, fault_len) = WatchtowerFaultKind::decode_from(&bytes[83..])?;
        let mut off = 83 + fault_len;
        let committed_wave_header_digest = read_32(bytes, &mut off)?;
        let witness_digest = read_32(bytes, &mut off)?;
        let witness = WatchtowerFaultWitness::decode_from(bytes, &mut off)?;
        let watchtower_signature = decode_vote_sig(bytes, &mut off)?;
        if off != bytes.len() {
            return Err(HyperscaleBeaconError::WireDecodeError(
                "WatchtowerFraudChallenge trailing bytes after signature",
            ));
        }
        let recomputed_witness_digest = witness.digest()?;
        if !ct_eq_32(&recomputed_witness_digest, &witness_digest) {
            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                "decoded witness_digest does not match witness payload",
            ));
        }

        Ok(Self {
            chain_id,
            shard_id,
            rotation_epoch,
            src_checkpoint_seq,
            src_timestamp_secs,
            challenge_timestamp_secs,
            wave_height,
            watchtower_index,
            watchtower_pubkey,
            fault,
            committed_wave_header_digest,
            witness_digest,
            witness,
            watchtower_signature,
        })
    }
}

/// Objective shard freeze order emitted upon verifying a [`WatchtowerFraudChallenge`].
/// Freezes ONLY `shard_id` strictly before `T_maturity = 64 s`, leaving all other 4,095 shards live.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ShardFreezeOrder {
    pub chain_id: u64,
    pub shard_id: u16,
    pub freeze_from_checkpoint: u64,
    pub challenger_pubkey: [u8; 32],
    pub order_digest: [u8; 32],
}

/// Verifier enforcing watchtower assignment, genuine WOTS+ signatures via [`ValidatorAuthRegistry`],
/// L1 consensus timestamp maturity-window checks, non-trivial fault predicates, and objective
/// cryptographic fault witnesses (`CRIT-05`).
pub struct WatchtowerChallengeVerifier;

impl WatchtowerChallengeVerifier {
    /// Verify `challenge` against `assignment`, `auth_registry`, and trusted L1 `l1_ctx`,
    /// emitting an objective [`ShardFreezeOrder`] iff cryptographic fraud is proven.
    pub fn verify_challenge(
        assignment: &WatchtowerAssignment,
        auth_registry: &ValidatorAuthRegistry,
        l1_ctx: &WatchtowerL1Context<'_>,
        challenge: &WatchtowerFraudChallenge,
    ) -> Result<ShardFreezeOrder, HyperscaleBeaconError> {
        Self::verify_challenge_with_src_ckpt(assignment, auth_registry, l1_ctx, None, challenge)
    }

    /// Verify `challenge` with an optional L1-anchored historical source checkpoint
    /// `src_global_ckpt` (for cross-shard `UnbackedClaimViolation` proofs referencing a source
    /// shard's historical `outbox_root`, `R16-HIGH-11`).
    pub fn verify_challenge_with_src_ckpt(
        assignment: &WatchtowerAssignment,
        auth_registry: &ValidatorAuthRegistry,
        l1_ctx: &WatchtowerL1Context<'_>,
        src_global_ckpt: Option<(&GlobalCheckpointRoot, &[u8; 32])>,
        challenge: &WatchtowerFraudChallenge,
    ) -> Result<ShardFreezeOrder, HyperscaleBeaconError> {
        if challenge.chain_id != assignment.chain_id
            || challenge.shard_id != assignment.shard_id
            || challenge.rotation_epoch != assignment.rotation_epoch
        {
            return Err(HyperscaleBeaconError::ContextMismatch(
                "challenge context does not match WatchtowerAssignment",
            ));
        }
        if (challenge.watchtower_index as usize) >= WATCHTOWERS_PER_SHARD {
            return Err(HyperscaleBeaconError::InvalidWatchtowerIndex(
                challenge.watchtower_index,
            ));
        }
        if !assignment.verify_member_at(challenge.watchtower_index, &challenge.watchtower_pubkey) {
            return Err(HyperscaleBeaconError::UnassignedWatchtower(
                challenge.watchtower_pubkey,
            ));
        }

        // CRIT-05 (Timestamps): Anchor src_checkpoint_seq and src_timestamp_secs strictly to L1
        // finalized GlobalCheckpointRoot, authenticate assignment.rotation_epoch against the L1
        // checkpoint timestamp (R15-MED-01), and verify maturity window against L1 consensus time!
        if challenge.src_checkpoint_seq != l1_ctx.anchored_global_ckpt.checkpoint_seq.0
            || challenge.src_timestamp_secs != l1_ctx.anchored_global_ckpt.timestamp_secs
        {
            return Err(HyperscaleBeaconError::ContextMismatch(
                "challenge checkpoint_seq or src_timestamp_secs disagrees with L1 GlobalCheckpointRoot",
            ));
        }
        let expected_rotation_epoch =
            rotation_epoch_for_timestamp(l1_ctx.anchored_global_ckpt.timestamp_secs);
        if assignment.rotation_epoch != expected_rotation_epoch {
            return Err(HyperscaleBeaconError::ContextMismatch(
                "WatchtowerAssignment rotation_epoch disagrees with L1 GlobalCheckpointRoot timestamp",
            ));
        }
        if challenge.challenge_timestamp_secs < l1_ctx.anchored_global_ckpt.timestamp_secs
            || challenge.challenge_timestamp_secs > l1_ctx.l1_now_secs
            || l1_ctx.l1_now_secs < l1_ctx.anchored_global_ckpt.timestamp_secs
        {
            return Err(HyperscaleBeaconError::ChallengeOutsideMaturityWindow {
                src_ts: l1_ctx.anchored_global_ckpt.timestamp_secs,
                challenge_ts: challenge.challenge_timestamp_secs,
            });
        }
        let l1_elapsed = l1_ctx.l1_now_secs - l1_ctx.anchored_global_ckpt.timestamp_secs;
        let challenge_elapsed =
            challenge.challenge_timestamp_secs - l1_ctx.anchored_global_ckpt.timestamp_secs;
        if l1_elapsed >= T_MATURITY_SECS || challenge_elapsed >= T_MATURITY_SECS {
            return Err(HyperscaleBeaconError::ChallengeOutsideMaturityWindow {
                src_ts: l1_ctx.anchored_global_ckpt.timestamp_secs,
                challenge_ts: l1_ctx.l1_now_secs,
            });
        }

        challenge.fault.validate_non_trivial()?;

        // CRIT-05 (Witness Digest Binding): Witness payload must match signed witness_digest.
        let recomputed_witness_digest = challenge.witness.digest()?;
        if !ct_eq_32(&recomputed_witness_digest, &challenge.witness_digest) {
            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                "challenge witness_digest does not match witness payload",
            ));
        }

        // CRIT-05 (Asymmetric WOTS+ Signature): Verify assigned watchtower's genuine WOTS+ key.
        let wt_vid = challenge.watchtower_signature.validator_id;
        let wt_pk = auth_registry
            .ots_keys
            .get(&wt_vid)
            .ok_or(HyperscaleBeaconError::InvalidChallengeSignature)?;
        validate_ots_pubkey(wt_pk).map_err(|_| HyperscaleBeaconError::InvalidChallengeSignature)?;
        if !ct_eq_32(&wt_pk.key_root(), &challenge.watchtower_pubkey) {
            return Err(HyperscaleBeaconError::UnassignedWatchtower(wt_pk.key_root()));
        }
        let _leaf = extract_validated_wots_leaf(&challenge.watchtower_signature)
            .map_err(|_| HyperscaleBeaconError::InvalidChallengeSignature)?;
        let digest = challenge.challenge_digest();
        let sign_msg = WatchtowerFraudChallenge::signing_message(
            &challenge.watchtower_pubkey,
            &assignment.cohort_root,
            &digest,
        );
        if !auth_registry.verify_validator_vote_non_repudiable(
            wt_vid,
            &sign_msg,
            &challenge.watchtower_signature,
        ) {
            return Err(HyperscaleBeaconError::InvalidChallengeSignature);
        }

        // CRIT-05 (Objective Cryptographic Fault Witness Verification):
        Self::verify_fault_witness(l1_ctx, src_global_ckpt, challenge)?;

        let mut h = Sha3_256::new();
        h.update(DOMAIN_SHARD_FREEZE_ORDER);
        h.update(&challenge.chain_id.to_le_bytes());
        h.update(&challenge.shard_id.to_le_bytes());
        h.update(&challenge.src_checkpoint_seq.to_le_bytes());
        h.update(&digest);
        let order_digest = h.finalize();

        Ok(ShardFreezeOrder {
            chain_id: challenge.chain_id,
            shard_id: challenge.shard_id,
            freeze_from_checkpoint: challenge.src_checkpoint_seq,
            challenger_pubkey: challenge.watchtower_pubkey,
            order_digest,
        })
    }

    fn verify_fault_witness(
        l1_ctx: &WatchtowerL1Context<'_>,
        src_global_ckpt: Option<(&GlobalCheckpointRoot, &[u8; 32])>,
        challenge: &WatchtowerFraudChallenge,
    ) -> Result<(), HyperscaleBeaconError> {
        match (challenge.fault, &challenge.witness) {
            (
                WatchtowerFaultKind::ForgedCumIn {
                    claimed_cum_in,
                    verified_cum_in,
                },
                WatchtowerFaultWitness::ForgedCumIn {
                    curr_shard_inclusion_proof,
                    prev_shard_inclusion_proof,
                    accounts_root,
                    outbox_root,
                    inbound_claim_amounts,
                },
            ) => {
                if curr_shard_inclusion_proof.shard_id != challenge.shard_id {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumIn inclusion proof shard_id mismatch",
                    ));
                }
                curr_shard_inclusion_proof
                    .verify_against_checkpoint(
                        l1_ctx.anchored_global_ckpt,
                        l1_ctx.expected_global_root,
                    )
                    .map_err(|_| {
                        HyperscaleBeaconError::InvalidFaultWitness(
                            "ForgedCumIn curr shard inclusion proof failed L1 verification",
                        )
                    })?;
                if curr_shard_inclusion_proof.shard_supply.cum_in != claimed_cum_in {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumIn claimed_cum_in does not match L1-committed shard cum_in",
                    ));
                }

                // Objective Proof Path A: Global teleport inflation (claimed_cum_in > global cum_out).
                let global_cum_out = l1_ctx.anchored_global_ckpt.global_supply.cum_out;
                if claimed_cum_in > global_cum_out && verified_cum_in <= global_cum_out {
                    return Ok(());
                }

                // Objective Proof Path B: Local shard conservation failure in L1-committed supply.
                if curr_shard_inclusion_proof
                    .shard_supply
                    .check_local_conservation(challenge.shard_id)
                    .is_err()
                {
                    return Ok(());
                }

                // Objective Proof Path C: Committed inbound-claims ledger sum disagrees with cum_in.
                let (prev_ckpt, prev_root) = l1_ctx.prev_global_ckpt.ok_or(
                    HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumIn requires prev_global_ckpt when not globally inflated",
                    ),
                )?;
                let prev_proof = prev_shard_inclusion_proof.as_ref().ok_or(
                    HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumIn missing prev_shard_inclusion_proof",
                    ),
                )?;
                if prev_proof.shard_id != challenge.shard_id
                    || l1_ctx.anchored_global_ckpt.checkpoint_seq.0
                        != prev_ckpt.checkpoint_seq.0.saturating_add(1)
                {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumIn prev_shard_inclusion_proof shard or checkpoint mismatch",
                    ));
                }
                prev_proof
                    .verify_against_checkpoint(prev_ckpt, prev_root)
                    .map_err(|_| {
                        HyperscaleBeaconError::InvalidFaultWitness(
                            "ForgedCumIn prev shard inclusion proof failed L1 verification",
                        )
                    })?;

                let claims_root = compute_verified_inbound_claims_root(inbound_claim_amounts);
                let expected_state_root =
                    compute_shard_state_root(accounts_root, outbox_root, &claims_root);
                if !ct_eq_32(
                    &expected_state_root,
                    &curr_shard_inclusion_proof.shard_state_root,
                ) {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumIn inbound claims root does not match committed shard_state_root",
                    ));
                }
                let mut recomputed = prev_proof.shard_supply.cum_in;
                for &amt in inbound_claim_amounts {
                    recomputed = recomputed
                        .checked_add(amt)
                        .ok_or(HyperscaleBeaconError::ArithmeticOverflow("verified_cum_in sum"))?;
                }
                if recomputed != verified_cum_in || claimed_cum_in == recomputed {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumIn verified_cum_in mismatch or no actual cum_in discrepancy",
                    ));
                }
                Ok(())
            }
            (
                WatchtowerFaultKind::ForgedCumIn {
                    claimed_cum_in,
                    verified_cum_in,
                },
                WatchtowerFaultWitness::ForgedCumInMerkle {
                    curr_shard_inclusion_proof,
                    prev_shard_inclusion_proof,
                    accounts_root,
                    outbox_root,
                    spent_nullifiers_root,
                    inbound_claims_proof,
                },
            ) => {
                if curr_shard_inclusion_proof.shard_id != challenge.shard_id {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumInMerkle inclusion proof shard_id mismatch",
                    ));
                }
                curr_shard_inclusion_proof
                    .verify_against_checkpoint(
                        l1_ctx.anchored_global_ckpt,
                        l1_ctx.expected_global_root,
                    )
                    .map_err(|_| {
                        HyperscaleBeaconError::InvalidFaultWitness(
                            "ForgedCumInMerkle curr shard inclusion proof failed L1 verification",
                        )
                    })?;
                if curr_shard_inclusion_proof.shard_supply.cum_in != claimed_cum_in {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumInMerkle claimed_cum_in does not match L1-committed shard cum_in",
                    ));
                }

                // Objective Proof Path A: Global teleport inflation (claimed_cum_in > global cum_out).
                let global_cum_out = l1_ctx.anchored_global_ckpt.global_supply.cum_out;
                if claimed_cum_in > global_cum_out && verified_cum_in <= global_cum_out {
                    return Ok(());
                }

                // Objective Proof Path B: Local shard conservation failure in L1-committed supply.
                if curr_shard_inclusion_proof
                    .shard_supply
                    .check_local_conservation(challenge.shard_id)
                    .is_err()
                {
                    return Ok(());
                }

                // Objective Proof Path C (C-03): Unified 4-component shard_state_root + O(log N)
                // InboundClaimsSumFraudWitness supporting unlimited inbound claims (160,000+ / ckpt).
                let (prev_ckpt, prev_root) = l1_ctx.prev_global_ckpt.ok_or(
                    HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumInMerkle requires prev_global_ckpt when not globally inflated",
                    ),
                )?;
                let prev_proof = prev_shard_inclusion_proof.as_ref().ok_or(
                    HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumInMerkle missing prev_shard_inclusion_proof",
                    ),
                )?;
                let expected_seq = prev_ckpt
                    .checkpoint_seq
                    .0
                    .checked_add(1)
                    .ok_or(HyperscaleBeaconError::ArithmeticOverflow("checkpoint_seq"))?;
                if prev_proof.shard_id != challenge.shard_id
                    || l1_ctx.anchored_global_ckpt.checkpoint_seq.0 != expected_seq
                {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumInMerkle prev_shard_inclusion_proof shard or checkpoint mismatch",
                    ));
                }
                prev_proof
                    .verify_against_checkpoint(prev_ckpt, prev_root)
                    .map_err(|_| {
                        HyperscaleBeaconError::InvalidFaultWitness(
                            "ForgedCumInMerkle prev shard inclusion proof failed L1 verification",
                        )
                    })?;

                let effective_src_ckpt = src_global_ckpt.or(l1_ctx.prev_global_ckpt);
                let inbound_claims_root = inbound_claims_proof.verify_and_derive_root(
                    challenge.shard_id,
                    prev_ckpt,
                    l1_ctx.anchored_global_ckpt,
                    Some(&prev_proof.shard_state_root),
                    effective_src_ckpt,
                    prev_proof.shard_supply.cum_in,
                    claimed_cum_in,
                    verified_cum_in,
                )?;
                let expected_state_root = compute_shard_state_root_v4(
                    accounts_root,
                    outbox_root,
                    spent_nullifiers_root,
                    &inbound_claims_root,
                );
                if !ct_eq_32(
                    &expected_state_root,
                    &curr_shard_inclusion_proof.shard_state_root,
                ) {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "ForgedCumInMerkle unified 4-component shard_state_root mismatch",
                    ));
                }
                Ok(())
            }
            (
                WatchtowerFaultKind::TurnstileCapBypass {
                    prev_cum_out,
                    next_cum_out,
                    max_gross_cap,
                },
                WatchtowerFaultWitness::TurnstileCapBypass {
                    prev_shard_inclusion_proof,
                    curr_shard_inclusion_proof,
                },
            ) => {
                let (prev_ckpt, prev_root) = l1_ctx.prev_global_ckpt.ok_or(
                    HyperscaleBeaconError::InvalidFaultWitness(
                        "TurnstileCapBypass requires prev_global_ckpt in WatchtowerL1Context",
                    ),
                )?;
                let prev_bond = l1_ctx.prev_shard_total_bond.ok_or(
                    HyperscaleBeaconError::InvalidFaultWitness(
                        "TurnstileCapBypass requires prev_shard_total_bond in WatchtowerL1Context",
                    ),
                )?;
                if prev_shard_inclusion_proof.shard_id != challenge.shard_id
                    || curr_shard_inclusion_proof.shard_id != challenge.shard_id
                {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "TurnstileCapBypass inclusion proof shard_id mismatch",
                    ));
                }
                let expected_seq = prev_ckpt
                    .checkpoint_seq
                    .0
                    .checked_add(1)
                    .ok_or(HyperscaleBeaconError::ArithmeticOverflow("checkpoint_seq"))?;
                if l1_ctx.anchored_global_ckpt.checkpoint_seq.0 != expected_seq {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "TurnstileCapBypass checkpoints must be contiguous (C - 1 -> C)",
                    ));
                }
                prev_shard_inclusion_proof
                    .verify_against_checkpoint(prev_ckpt, prev_root)
                    .map_err(|_| {
                        HyperscaleBeaconError::InvalidFaultWitness(
                            "TurnstileCapBypass prev inclusion proof failed L1 verification",
                        )
                    })?;
                curr_shard_inclusion_proof
                    .verify_against_checkpoint(
                        l1_ctx.anchored_global_ckpt,
                        l1_ctx.expected_global_root,
                    )
                    .map_err(|_| {
                        HyperscaleBeaconError::InvalidFaultWitness(
                            "TurnstileCapBypass curr inclusion proof failed L1 verification",
                        )
                    })?;

                if prev_shard_inclusion_proof.shard_supply.cum_out != prev_cum_out
                    || curr_shard_inclusion_proof.shard_supply.cum_out != next_cum_out
                {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "TurnstileCapBypass cum_out values do not match L1-committed supply",
                    ));
                }
                let liquid = prev_shard_inclusion_proof
                    .shard_supply
                    .express
                    .checked_add(prev_shard_inclusion_proof.shard_supply.shielded)
                    .ok_or(HyperscaleBeaconError::ArithmeticOverflow("prev liquid L_s"))?;
                let ten_pct = liquid / 10;
                let floor = TURNSTILE_FLOOR_VERN.min(ten_pct);
                let computed_cap = ten_pct.min(floor.max(prev_bond));
                if max_gross_cap != computed_cap {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "TurnstileCapBypass max_gross_cap does not match C - 1 TurnstileCap",
                    ));
                }
                // H-03: Regressing cum_out across contiguous checkpoints is a slashable turnstile fault.
                if next_cum_out < prev_cum_out {
                    return Ok(());
                }
                let delta = next_cum_out - prev_cum_out;
                if delta <= computed_cap {
                    return Err(HyperscaleBeaconError::TrivialNoFaultChallenge(
                        "gross delta_out does not exceed computed TurnstileCap",
                    ));
                }
                Ok(())
            }
            (
                WatchtowerFaultKind::UnauthorizedDebit {
                    account,
                    claimed_balance,
                    expected_balance,
                },
                WatchtowerFaultWitness::UnauthorizedDebit {
                    prev_shard_inclusion_proof,
                    curr_shard_inclusion_proof,
                    step_index,
                    step_count,
                    step_merkle_path,
                    prev_accounts_root,
                    prev_outbox_root,
                    prev_spent_nullifiers_root,
                    prev_inbound_claims_root,
                    curr_accounts_root,
                    curr_outbox_root,
                    curr_spent_nullifiers_root,
                    curr_inbound_claims_root,
                    account_leaf_index,
                    prev_account_count,
                    curr_account_count,
                    prev_auth_digest,
                    curr_auth_digest,
                    step_auth_commitment,
                    prev_account_merkle_path,
                    curr_account_merkle_path,
                    account_owner_pk,
                    debit_tx_digest,
                    committed_invalid_sig,
                },
            ) => {
                let (prev_ckpt, prev_root) = l1_ctx.prev_global_ckpt.ok_or(
                    HyperscaleBeaconError::InvalidFaultWitness(
                        "UnauthorizedDebit requires prev_global_ckpt in WatchtowerL1Context",
                    ),
                )?;
                // C-01: Require L1-committed wave header digest and strict checkpoint contiguity!
                let l1_wave_hdr = l1_ctx.expected_wave_header_digest.ok_or(
                    HyperscaleBeaconError::InvalidFaultWitness(
                        "UnauthorizedDebit requires expected_wave_header_digest in WatchtowerL1Context",
                    ),
                )?;
                let expected_seq = prev_ckpt
                    .checkpoint_seq
                    .0
                    .checked_add(1)
                    .ok_or(HyperscaleBeaconError::ArithmeticOverflow("checkpoint_seq"))?;
                if l1_ctx.anchored_global_ckpt.checkpoint_seq.0 != expected_seq {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "UnauthorizedDebit checkpoints must be contiguous (C - 1 -> C)",
                    ));
                }
                if *step_count == 0 || *step_index >= *step_count {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "UnauthorizedDebit step_index out of bounds for step_count",
                    ));
                }
                if claimed_balance >= expected_balance {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "UnauthorizedDebit requires claimed_balance < expected_balance",
                    ));
                }
                if prev_shard_inclusion_proof.shard_id != challenge.shard_id
                    || curr_shard_inclusion_proof.shard_id != challenge.shard_id
                {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "UnauthorizedDebit inclusion proof shard_id mismatch",
                    ));
                }
                prev_shard_inclusion_proof
                    .verify_against_checkpoint(prev_ckpt, prev_root)
                    .map_err(|_| {
                        HyperscaleBeaconError::InvalidFaultWitness(
                            "UnauthorizedDebit prev shard inclusion proof failed",
                        )
                    })?;
                curr_shard_inclusion_proof
                    .verify_against_checkpoint(
                        l1_ctx.anchored_global_ckpt,
                        l1_ctx.expected_global_root,
                    )
                    .map_err(|_| {
                        HyperscaleBeaconError::InvalidFaultWitness(
                            "UnauthorizedDebit curr shard inclusion proof failed",
                        )
                    })?;

                let prev_state = compute_shard_state_root_v4(
                    prev_accounts_root,
                    prev_outbox_root,
                    prev_spent_nullifiers_root,
                    prev_inbound_claims_root,
                );
                let curr_state = compute_shard_state_root_v4(
                    curr_accounts_root,
                    curr_outbox_root,
                    curr_spent_nullifiers_root,
                    curr_inbound_claims_root,
                );
                // R15-CRIT-02: Anchor boundary steps (step 0 pre-state and final step post-state)
                // to the L1 checkpoint shard_state_root, while authenticating intermediate steps
                // directly through the L1-committed `steps_merkle_root`!
                if *step_index == 0
                    && !ct_eq_32(&prev_state, &prev_shard_inclusion_proof.shard_state_root)
                {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "UnauthorizedDebit step 0 pre-state root preimage mismatch",
                    ));
                }
                if *step_index + 1 == *step_count
                    && !ct_eq_32(&curr_state, &curr_shard_inclusion_proof.shard_state_root)
                {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "UnauthorizedDebit final step post-state root preimage mismatch",
                    ));
                }

                // Verify (account, expected_balance, prev_auth_digest) in prev_accounts_root.
                if *prev_account_count == 0
                    || *account_leaf_index >= *prev_account_count
                    || *curr_account_count == 0
                    || *account_leaf_index >= *curr_account_count
                {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "UnauthorizedDebit account_leaf_index out of bounds",
                    ));
                }
                let prev_depth = padded_merkle_depth(*prev_account_count as usize)
                    .map_err(|_| HyperscaleBeaconError::InvalidFaultWitness("bad prev_account_count"))?;
                let curr_depth = padded_merkle_depth(*curr_account_count as usize)
                    .map_err(|_| HyperscaleBeaconError::InvalidFaultWitness("bad curr_account_count"))?;
                if prev_account_merkle_path.len() != prev_depth
                    || curr_account_merkle_path.len() != curr_depth
                {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "UnauthorizedDebit account Merkle path depth mismatch",
                    ));
                }
                let prev_leaf = hash_shard_account_leaf(&account, expected_balance, prev_auth_digest);
                let prev_tree_root = fold_merkle_path_slice(
                    prev_leaf,
                    *account_leaf_index as usize,
                    prev_account_merkle_path,
                )
                .map_err(|_| {
                    HyperscaleBeaconError::InvalidFaultWitness("prev account Merkle fold failed")
                })?;
                if !ct_eq_32(
                    &finalize_shard_accounts_root(*prev_account_count, &prev_tree_root),
                    prev_accounts_root,
                ) {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "UnauthorizedDebit prev account leaf not committed in prev_accounts_root",
                    ));
                }

                // R16-CRIT-07: Open the exact `curr_auth_digest` committed in `curr_accounts_root`
                // AND authenticate `step_auth_commitment` inside `hash_execution_step_leaf`!
                // First authenticate the step leaf inside the L1 wave header so both
                // `curr_accounts_root` and `step_auth_commitment` are L1-committed.
                let step_depth = padded_merkle_depth(*step_count as usize)
                    .map_err(|_| HyperscaleBeaconError::InvalidFaultWitness("bad step_count"))?;
                if step_merkle_path.len() != step_depth {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "UnauthorizedDebit step_merkle_path depth mismatch",
                    ));
                }
                let step_leaf = hash_execution_step_leaf(
                    *step_index,
                    &prev_state,
                    &curr_state,
                    debit_tx_digest,
                    step_auth_commitment,
                );
                let steps_merkle_root =
                    fold_merkle_path_slice(step_leaf, *step_index as usize, step_merkle_path)
                        .map_err(|_| {
                            HyperscaleBeaconError::InvalidFaultWitness(
                                "UnauthorizedDebit step Merkle fold failed",
                            )
                        })?;
                let expected_wave_hdr = compute_wave_header_digest_v4(
                    challenge.shard_id,
                    challenge.wave_height,
                    &prev_shard_inclusion_proof.shard_state_root,
                    &curr_shard_inclusion_proof.shard_state_root,
                    *step_count,
                    &steps_merkle_root,
                );
                if !ct_eq_32(&challenge.committed_wave_header_digest, &expected_wave_hdr)
                    || !ct_eq_32(&expected_wave_hdr, l1_wave_hdr)
                {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "UnauthorizedDebit committed_wave_header_digest does not match L1 wave",
                    ));
                }

                let curr_leaf = hash_shard_account_leaf(&account, claimed_balance, curr_auth_digest);
                let curr_tree_root = fold_merkle_path_slice(
                    curr_leaf,
                    *account_leaf_index as usize,
                    curr_account_merkle_path,
                )
                .map_err(|_| {
                    HyperscaleBeaconError::InvalidFaultWitness("curr account Merkle fold failed")
                })?;
                if !ct_eq_32(
                    &finalize_shard_accounts_root(*curr_account_count, &curr_tree_root),
                    curr_accounts_root,
                ) {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "UnauthorizedDebit curr account leaf not committed in curr_accounts_root",
                    ));
                }

                // R16-CRIT-07 (Direct Blind-Spot Closure): On ANY honest single-tx debit step
                // where an account's balance strictly decreases (`claimed_balance < expected_balance`),
                // `curr_auth_digest` MUST equal the step's non-zero `step_auth_commitment` AND MUST
                // differ from `prev_auth_digest`. If a malicious shard leaves `last_auth_digest`
                // unchanged, zeroes it, or corrupts it away from `step_auth_commitment`, fraud is
                // proven immediately without requiring a preimage for arbitrary garbage bytes!
                if ct_eq_32(curr_auth_digest, prev_auth_digest)
                    || ct_eq_32(curr_auth_digest, &[0u8; 32])
                    || !ct_eq_32(curr_auth_digest, step_auth_commitment)
                {
                    return Ok(());
                }

                // C-01: Otherwise `curr_auth_digest == step_auth_commitment` (non-zero, updated):
                // verify `(validator_id, debit_tx_digest, ots_sig_bytes)` opens `curr_auth_digest`
                // AND fails WOTS+ verification under `account_owner_pk`!
                let committed_auth = compute_tx_auth_commitment(
                    committed_invalid_sig.validator_id,
                    debit_tx_digest,
                    &committed_invalid_sig.ots_sig_bytes,
                );
                if !ct_eq_32(&committed_auth, curr_auth_digest) {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "UnauthorizedDebit committed_invalid_sig does not match curr_auth_digest",
                    ));
                }

                validate_ots_pubkey(account_owner_pk)?;
                if !ct_eq_32(&account_owner_pk.key_root(), &account) {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "UnauthorizedDebit account_owner_pk does not match account",
                    ));
                }
                if committed_invalid_sig.validator_id == account_owner_pk.validator_id
                    && account_owner_pk.verify(debit_tx_digest, committed_invalid_sig)
                {
                    return Err(HyperscaleBeaconError::TrivialNoFaultChallenge(
                        "committed WOTS+ signature for debit is valid; no unauthorized debit",
                    ));
                }
                Ok(())
            }
            (
                WatchtowerFaultKind::InvalidStateRoot {
                    committed_state_root,
                    reexecuted_state_root,
                },
                WatchtowerFaultWitness::InvalidStateRoot {
                    prev_shard_inclusion_proof,
                    curr_shard_inclusion_proof,
                    step_index,
                    step_count,
                    step_merkle_path,
                    step_auth_commitment,
                    pre_accounts_root,
                    pre_outbox_root,
                    pre_spent_nullifiers_root,
                    pre_inbound_claims_root,
                    claimed_post_step_state_root,
                    account_leaf_index,
                    account_count,
                    prev_balance,
                    prev_auth_digest,
                    prev_account_merkle_path,
                    tx,
                    recipient_witness,
                    valid_tx_sig,
                    account_owner_pk,
                },
            ) => {
                let (prev_ckpt, prev_root) = l1_ctx.prev_global_ckpt.ok_or(
                    HyperscaleBeaconError::InvalidFaultWitness(
                        "InvalidStateRoot requires prev_global_ckpt in WatchtowerL1Context",
                    ),
                )?;
                let l1_wave_hdr = l1_ctx.expected_wave_header_digest.ok_or(
                    HyperscaleBeaconError::InvalidFaultWitness(
                        "InvalidStateRoot requires expected_wave_header_digest in WatchtowerL1Context",
                    ),
                )?;
                // C-02: Enforce contiguous checkpoints (C - 1 -> C).
                let expected_seq = prev_ckpt
                    .checkpoint_seq
                    .0
                    .checked_add(1)
                    .ok_or(HyperscaleBeaconError::ArithmeticOverflow("checkpoint_seq"))?;
                if l1_ctx.anchored_global_ckpt.checkpoint_seq.0 != expected_seq {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "InvalidStateRoot checkpoints must be contiguous (C - 1 -> C)",
                    ));
                }
                if prev_shard_inclusion_proof.shard_id != challenge.shard_id
                    || curr_shard_inclusion_proof.shard_id != challenge.shard_id
                {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "InvalidStateRoot inclusion proof shard_id mismatch",
                    ));
                }
                prev_shard_inclusion_proof
                    .verify_against_checkpoint(prev_ckpt, prev_root)
                    .map_err(|_| {
                        HyperscaleBeaconError::InvalidFaultWitness(
                            "InvalidStateRoot prev shard inclusion proof failed",
                        )
                    })?;
                curr_shard_inclusion_proof
                    .verify_against_checkpoint(
                        l1_ctx.anchored_global_ckpt,
                        l1_ctx.expected_global_root,
                    )
                    .map_err(|_| {
                        HyperscaleBeaconError::InvalidFaultWitness(
                            "InvalidStateRoot curr shard inclusion proof failed",
                        )
                    })?;

                // C-02: Authenticate step bounds, structured ShardDebitTx, pre-step state root,
                // and step commitment inside the L1-committed wave header (supporting both single-tx
                // and multi-tx bisected checkpoints!).
                if *step_count == 0 || *step_index >= *step_count {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "InvalidStateRoot step_index out of bounds for step_count",
                    ));
                }
                if tx.chain_id != challenge.chain_id || tx.shard_id != challenge.shard_id {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "InvalidStateRoot ShardDebitTx chain_id or shard_id mismatch",
                    ));
                }
                if !ct_eq_32(&committed_state_root, claimed_post_step_state_root) {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "InvalidStateRoot committed_state_root disagrees with claimed_post_step_state_root",
                    ));
                }
                let pre_step_state_root = compute_shard_state_root_v4(
                    pre_accounts_root,
                    pre_outbox_root,
                    pre_spent_nullifiers_root,
                    pre_inbound_claims_root,
                );
                if !ct_eq_32(&tx.pre_step_state_root, &pre_step_state_root) {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "InvalidStateRoot tx.pre_step_state_root disagrees with pre-step sub-roots",
                    ));
                }
                if *step_index == 0
                    && !ct_eq_32(
                        &pre_step_state_root,
                        &prev_shard_inclusion_proof.shard_state_root,
                    )
                {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "InvalidStateRoot step 0 pre-state disagrees with prev checkpoint shard_state_root",
                    ));
                }
                if *step_index + 1 == *step_count
                    && !ct_eq_32(
                        claimed_post_step_state_root,
                        &curr_shard_inclusion_proof.shard_state_root,
                    )
                {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "InvalidStateRoot final step post-state disagrees with curr checkpoint shard_state_root",
                    ));
                }

                // Recompute canonical tx_digest directly from structured ShardDebitTx (binding debit_amount!).
                let tx_digest = tx.digest();
                let step_depth = padded_merkle_depth(*step_count as usize)
                    .map_err(|_| HyperscaleBeaconError::InvalidFaultWitness("bad step_count"))?;
                if step_merkle_path.len() != step_depth {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "InvalidStateRoot step_merkle_path depth mismatch",
                    ));
                }
                let step_leaf = hash_execution_step_leaf(
                    *step_index,
                    &pre_step_state_root,
                    claimed_post_step_state_root,
                    &tx_digest,
                    step_auth_commitment,
                );
                let steps_merkle_root =
                    fold_merkle_path_slice(step_leaf, *step_index as usize, step_merkle_path)
                        .map_err(|_| {
                            HyperscaleBeaconError::InvalidFaultWitness("step Merkle fold failed")
                        })?;
                let expected_wave_hdr = compute_wave_header_digest_v4(
                    challenge.shard_id,
                    challenge.wave_height,
                    &prev_shard_inclusion_proof.shard_state_root,
                    &curr_shard_inclusion_proof.shard_state_root,
                    *step_count,
                    &steps_merkle_root,
                );
                if !ct_eq_32(&challenge.committed_wave_header_digest, &expected_wave_hdr)
                    || !ct_eq_32(&expected_wave_hdr, l1_wave_hdr)
                {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "InvalidStateRoot wave header digest does not match L1 committed wave",
                    ));
                }

                // Verify the pre-state sender leaf inside pre_accounts_root.
                if *account_count == 0 || *account_leaf_index >= *account_count {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "InvalidStateRoot invalid account_leaf_index or account_count",
                    ));
                }
                let depth = padded_merkle_depth(*account_count as usize)
                    .map_err(|_| HyperscaleBeaconError::InvalidFaultWitness("bad account_count"))?;
                if prev_account_merkle_path.len() != depth {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "InvalidStateRoot account Merkle path depth mismatch",
                    ));
                }
                let prev_leaf =
                    hash_shard_account_leaf(&tx.sender, *prev_balance, prev_auth_digest);
                let prev_tree_root = fold_merkle_path_slice(
                    prev_leaf,
                    *account_leaf_index as usize,
                    prev_account_merkle_path,
                )
                .map_err(|_| {
                    HyperscaleBeaconError::InvalidFaultWitness("prev account Merkle fold failed")
                })?;
                if !ct_eq_32(
                    &finalize_shard_accounts_root(*account_count, &prev_tree_root),
                    pre_accounts_root,
                ) {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "InvalidStateRoot prev sender leaf not committed in pre_accounts_root",
                    ));
                }

                // R15-CRIT-02: Explicitly handle invalid execution transactions committed inside
                // the L1 wave header (overdraft `debit_amount > prev_balance`, `debit_amount == 0`,
                // or self-transfer `recipient == sender`). Honest shards reject these without
                // changing state, so `computed_reexec = pre_step_state_root`!
                let is_self_transfer = !ct_eq_32(&tx.recipient, &[0u8; 32])
                    && ct_eq_32(&tx.recipient, &tx.sender);
                let computed_reexec = if tx.debit_amount == 0
                    || tx.debit_amount > *prev_balance
                    || is_self_transfer
                {
                    pre_step_state_root
                } else {
                    validate_ots_pubkey(account_owner_pk)?;
                    if !ct_eq_32(&account_owner_pk.key_root(), &tx.sender)
                        || valid_tx_sig.validator_id != account_owner_pk.validator_id
                        || !account_owner_pk.verify(&tx_digest, valid_tx_sig)
                    {
                        return Err(HyperscaleBeaconError::InvalidFaultWitness(
                            "InvalidStateRoot transaction signature failed verification",
                        ));
                    }

                    // Deterministic replay of sender debit (+ optional recipient credit for dual-account transfer).
                    let new_sender_balance = prev_balance - tx.debit_amount;
                    let new_auth = compute_tx_auth_commitment(
                        valid_tx_sig.validator_id,
                        &tx_digest,
                        &valid_tx_sig.ots_sig_bytes,
                    );
                    // R16-CRIT-06: Strictly bind `valid_tx_sig` to the exact `step_auth_commitment`
                    // committed inside `hash_execution_step_leaf`, preventing dual-leaf or
                    // dual-randomizer WOTS+ signature substitution framing of honest shards!
                    if !ct_eq_32(&new_auth, step_auth_commitment) {
                        return Err(HyperscaleBeaconError::InvalidFaultWitness(
                            "InvalidStateRoot valid_tx_sig does not match committed step_auth_commitment",
                        ));
                    }
                    let new_sender_leaf =
                        hash_shard_account_leaf(&tx.sender, new_sender_balance, &new_auth);
                    let mid_tree_root = fold_merkle_path_slice(
                        new_sender_leaf,
                        *account_leaf_index as usize,
                        prev_account_merkle_path,
                    )
                    .map_err(|_| {
                        HyperscaleBeaconError::InvalidFaultWitness(
                            "reexecuted sender Merkle fold failed",
                        )
                    })?;
                    let mid_accounts_root =
                        finalize_shard_accounts_root(*account_count, &mid_tree_root);

                    if ct_eq_32(&tx.recipient, &[0u8; 32]) {
                        if recipient_witness.is_some() {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "InvalidStateRoot unexpected recipient_witness for zero-recipient debit",
                            ));
                        }
                        compute_shard_state_root_v4(
                            &mid_accounts_root,
                            pre_outbox_root,
                            pre_spent_nullifiers_root,
                            pre_inbound_claims_root,
                        )
                    } else {
                        let rw = recipient_witness.as_ref().ok_or(
                            HyperscaleBeaconError::InvalidFaultWitness(
                                "InvalidStateRoot dual-account transfer requires recipient_witness",
                            ),
                        )?;
                        if rw.recipient_leaf_index == *account_leaf_index
                            || rw.recipient_leaf_index >= *account_count
                            || rw.recipient_mid_merkle_path.len() != depth
                        {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "InvalidStateRoot invalid recipient_leaf_index or path depth",
                            ));
                        }
                        let recip_pre_leaf = hash_shard_account_leaf(
                            &tx.recipient,
                            rw.recipient_prev_balance,
                            &rw.recipient_prev_auth_digest,
                        );
                        let recip_check_root = fold_merkle_path_slice(
                            recip_pre_leaf,
                            rw.recipient_leaf_index as usize,
                            &rw.recipient_mid_merkle_path,
                        )
                        .map_err(|_| {
                            HyperscaleBeaconError::InvalidFaultWitness(
                                "recipient pre-credit Merkle fold failed",
                            )
                        })?;
                        if !ct_eq_32(
                            &finalize_shard_accounts_root(*account_count, &recip_check_root),
                            &mid_accounts_root,
                        ) {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "InvalidStateRoot recipient leaf not committed in mid_accounts_root",
                            ));
                        }
                        match rw.recipient_prev_balance.checked_add(tx.debit_amount) {
                            None => pre_step_state_root,
                            Some(recip_new_bal) => {
                                let recip_post_leaf = hash_shard_account_leaf(
                                    &tx.recipient,
                                    recip_new_bal,
                                    &rw.recipient_prev_auth_digest,
                                );
                                let post_tree_root = fold_merkle_path_slice(
                                    recip_post_leaf,
                                    rw.recipient_leaf_index as usize,
                                    &rw.recipient_mid_merkle_path,
                                )
                                .map_err(|_| {
                                    HyperscaleBeaconError::InvalidFaultWitness(
                                        "recipient post-credit Merkle fold failed",
                                    )
                                })?;
                                let reexec_accounts_root =
                                    finalize_shard_accounts_root(*account_count, &post_tree_root);
                                compute_shard_state_root_v4(
                                    &reexec_accounts_root,
                                    pre_outbox_root,
                                    pre_spent_nullifiers_root,
                                    pre_inbound_claims_root,
                                )
                            }
                        }
                    }
                };
                if !ct_eq_32(&computed_reexec, &reexecuted_state_root) {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "InvalidStateRoot reexecuted_state_root does not match deterministic replay",
                    ));
                }
                if ct_eq_32(&computed_reexec, claimed_post_step_state_root) {
                    return Err(HyperscaleBeaconError::TrivialNoFaultChallenge(
                        "reexecuted state root matches committed state root",
                    ));
                }
                Ok(())
            }
            (
                WatchtowerFaultKind::InvalidStateRoot {
                    committed_state_root,
                    reexecuted_state_root,
                },
                WatchtowerFaultWitness::StepChainMismatch {
                    prev_shard_inclusion_proof,
                    curr_shard_inclusion_proof,
                    discontinuity_kind,
                    step_index,
                    step_count,
                    left_pre_state_root,
                    left_post_state_root,
                    left_tx_digest,
                    left_step_auth_commitment,
                    left_step_merkle_path,
                    right_step,
                },
            ) => {
                // R15-CRIT-02: Objective step-chaining discontinuity witness proving either:
                // - `step[i].post_step_state_root != step[i + 1].pre_step_state_root`, OR
                // - `step[0].pre_step_state_root != prev_ckpt.shard_state_root`, OR
                // - `step[step_count - 1].post_step_state_root != curr_ckpt.shard_state_root`
                // directly inside the L1-committed `steps_merkle_root`!
                let (prev_ckpt, prev_root) = l1_ctx.prev_global_ckpt.ok_or(
                    HyperscaleBeaconError::InvalidFaultWitness(
                        "StepChainMismatch requires prev_global_ckpt in WatchtowerL1Context",
                    ),
                )?;
                let l1_wave_hdr = l1_ctx.expected_wave_header_digest.ok_or(
                    HyperscaleBeaconError::InvalidFaultWitness(
                        "StepChainMismatch requires expected_wave_header_digest in WatchtowerL1Context",
                    ),
                )?;
                let expected_seq = prev_ckpt
                    .checkpoint_seq
                    .0
                    .checked_add(1)
                    .ok_or(HyperscaleBeaconError::ArithmeticOverflow("checkpoint_seq"))?;
                if l1_ctx.anchored_global_ckpt.checkpoint_seq.0 != expected_seq {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "StepChainMismatch checkpoints must be contiguous (C - 1 -> C)",
                    ));
                }
                if *step_count == 0 || *step_index >= *step_count {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "StepChainMismatch step_index out of bounds for step_count",
                    ));
                }
                if prev_shard_inclusion_proof.shard_id != challenge.shard_id
                    || curr_shard_inclusion_proof.shard_id != challenge.shard_id
                {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "StepChainMismatch inclusion proof shard_id mismatch",
                    ));
                }
                prev_shard_inclusion_proof
                    .verify_against_checkpoint(prev_ckpt, prev_root)
                    .map_err(|_| {
                        HyperscaleBeaconError::InvalidFaultWitness(
                            "StepChainMismatch prev shard inclusion proof failed",
                        )
                    })?;
                curr_shard_inclusion_proof
                    .verify_against_checkpoint(
                        l1_ctx.anchored_global_ckpt,
                        l1_ctx.expected_global_root,
                    )
                    .map_err(|_| {
                        HyperscaleBeaconError::InvalidFaultWitness(
                            "StepChainMismatch curr shard inclusion proof failed",
                        )
                    })?;

                let step_depth = padded_merkle_depth(*step_count as usize)
                    .map_err(|_| HyperscaleBeaconError::InvalidFaultWitness("bad step_count"))?;
                if left_step_merkle_path.len() != step_depth {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "StepChainMismatch left_step_merkle_path depth mismatch",
                    ));
                }
                let left_leaf = hash_execution_step_leaf(
                    *step_index,
                    left_pre_state_root,
                    left_post_state_root,
                    left_tx_digest,
                    left_step_auth_commitment,
                );
                let steps_merkle_root = fold_merkle_path_slice(
                    left_leaf,
                    *step_index as usize,
                    left_step_merkle_path,
                )
                .map_err(|_| {
                    HyperscaleBeaconError::InvalidFaultWitness(
                        "StepChainMismatch left step Merkle fold failed",
                    )
                })?;
                let expected_wave_hdr = compute_wave_header_digest_v4(
                    challenge.shard_id,
                    challenge.wave_height,
                    &prev_shard_inclusion_proof.shard_state_root,
                    &curr_shard_inclusion_proof.shard_state_root,
                    *step_count,
                    &steps_merkle_root,
                );
                if !ct_eq_32(&challenge.committed_wave_header_digest, &expected_wave_hdr)
                    || !ct_eq_32(&expected_wave_hdr, l1_wave_hdr)
                {
                    return Err(HyperscaleBeaconError::InvalidFaultWitness(
                        "StepChainMismatch wave header digest does not match L1 committed wave",
                    ));
                }

                match discontinuity_kind {
                    StepChainDiscontinuityKind::AdjacentSteps => {
                        let next_index = step_index
                            .checked_add(1)
                            .ok_or(HyperscaleBeaconError::ArithmeticOverflow("next step_index"))?;
                        if next_index >= *step_count {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "StepChainMismatch AdjacentSteps requires step_index + 1 < step_count",
                            ));
                        }
                        let (r_pre, r_post, r_tx, r_auth, r_path) = right_step.as_ref().ok_or(
                            HyperscaleBeaconError::InvalidFaultWitness(
                                "StepChainMismatch AdjacentSteps requires right_step",
                            ),
                        )?;
                        if r_path.len() != step_depth {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "StepChainMismatch right_step_merkle_path depth mismatch",
                            ));
                        }
                        let right_leaf =
                            hash_execution_step_leaf(next_index, r_pre, r_post, r_tx, r_auth);
                        let right_root =
                            fold_merkle_path_slice(right_leaf, next_index as usize, r_path)
                                .map_err(|_| {
                                    HyperscaleBeaconError::InvalidFaultWitness(
                                        "StepChainMismatch right step Merkle fold failed",
                                    )
                                })?;
                        if !ct_eq_32(&right_root, &steps_merkle_root) {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "StepChainMismatch right step does not authenticate against same steps_merkle_root",
                            ));
                        }
                        if !ct_eq_32(&committed_state_root, r_pre)
                            || !ct_eq_32(&reexecuted_state_root, left_post_state_root)
                        {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "StepChainMismatch fault roots do not match adjacent step state roots",
                            ));
                        }
                        if ct_eq_32(left_post_state_root, r_pre) {
                            return Err(HyperscaleBeaconError::TrivialNoFaultChallenge(
                                "adjacent steps chain cleanly; no discontinuity",
                            ));
                        }
                    }
                    StepChainDiscontinuityKind::StepZeroPreMismatch => {
                        if *step_index != 0 || right_step.is_some() {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "StepZeroPreMismatch requires step_index == 0 and right_step == None",
                            ));
                        }
                        if !ct_eq_32(&committed_state_root, left_pre_state_root)
                            || !ct_eq_32(
                                &reexecuted_state_root,
                                &prev_shard_inclusion_proof.shard_state_root,
                            )
                        {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "StepZeroPreMismatch fault roots do not match step 0 / prev ckpt roots",
                            ));
                        }
                        if ct_eq_32(
                            left_pre_state_root,
                            &prev_shard_inclusion_proof.shard_state_root,
                        ) {
                            return Err(HyperscaleBeaconError::TrivialNoFaultChallenge(
                                "step 0 pre-state matches prev checkpoint root; no mismatch",
                            ));
                        }
                    }
                    StepChainDiscontinuityKind::FinalStepPostMismatch => {
                        if *step_index + 1 != *step_count || right_step.is_some() {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "FinalStepPostMismatch requires step_index == step_count - 1 and right_step == None",
                            ));
                        }
                        if !ct_eq_32(
                            &committed_state_root,
                            &curr_shard_inclusion_proof.shard_state_root,
                        ) || !ct_eq_32(&reexecuted_state_root, left_post_state_root)
                        {
                            return Err(HyperscaleBeaconError::InvalidFaultWitness(
                                "FinalStepPostMismatch fault roots do not match final step / curr ckpt roots",
                            ));
                        }
                        if ct_eq_32(
                            left_post_state_root,
                            &curr_shard_inclusion_proof.shard_state_root,
                        ) {
                            return Err(HyperscaleBeaconError::TrivialNoFaultChallenge(
                                "final step post-state matches curr checkpoint root; no mismatch",
                            ));
                        }
                    }
                }
                Ok(())
            }
            _ => Err(HyperscaleBeaconError::InvalidFaultWitness(
                "WatchtowerFaultWitness variant does not match WatchtowerFaultKind",
            )),
        }
    }
}

/// Helper computing `TurnstileCap(s, C - 1)` from previous supply and bond for callers.
pub fn compute_expected_turnstile_cap(
    prev_express: u128,
    prev_shielded: u128,
    prev_shard_total_bond: u128,
) -> Result<u128, HyperscaleBeaconError> {
    let liquid = prev_express
        .checked_add(prev_shielded)
        .ok_or(HyperscaleBeaconError::ArithmeticOverflow("liquid L_s"))?;
    let ten_pct = liquid / 10;
    let floor = TURNSTILE_FLOOR_VERN.min(ten_pct);
    Ok(ten_pct.min(floor.max(prev_shard_total_bond)))
}

/// Re-export `VERN_PER_VRNM` unit constant check helper for watchtower supply tests.
#[inline]
pub const fn turnstile_floor_vrnm() -> u128 {
    TURNSTILE_FLOOR_VERN / (VERN_PER_VRNM as u128)
}

// ============================================================================
// Unit & Adversarial Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hyperscale_das::{
        CheckpointSeq, EmissionEpoch, FractalSumTree, FractalSupplyVectorV3, merkle_path_padded,
    };
    use vernam_primitives::field::PRIME_P;

    const TEST_WOTS_HEIGHT: u8 = 4; // 16 strictly single-use WOTS+ leaves per test validator

    fn make_validator_key(validator_id: ValidatorId) -> HashOtsValidatorKey {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_TEST_BEACON_SK_V6");
        h.update(&validator_id.to_le_bytes());
        let seed = h.finalize();
        HashOtsValidatorKey::from_seed_with_height(validator_id, seed, TEST_WOTS_HEIGHT)
    }

    fn make_10x256_keys(base: u64) -> (Vec<Vec<HashOtsValidatorKey>>, Vec<Vec<HashOtsPublicKey>>) {
        let mut sks = Vec::with_capacity(BEACON_SUBCOMMITTEES_K);
        let mut pks = Vec::with_capacity(BEACON_SUBCOMMITTEES_K);
        for c in 0..BEACON_SUBCOMMITTEES_K {
            let mut sub_sks = Vec::with_capacity(BEACON_SUBCOMMITTEE_SIZE);
            let mut sub_pks = Vec::with_capacity(BEACON_SUBCOMMITTEE_SIZE);
            for m in 0..BEACON_SUBCOMMITTEE_SIZE {
                let vid = base + (c * 1_000 + m) as u64;
                let sk = make_validator_key(vid);
                sub_pks.push(sk.public_key());
                sub_sks.push(sk);
            }
            sks.push(sub_sks);
            pks.push(sub_pks);
        }
        (sks, pks)
    }

    fn dealer_secret_and_blinding(sub_id: u8, member_idx: usize, seed_tag: u64) -> (PublicField, [u8; 32]) {
        let val = ((seed_tag as u128)
            .wrapping_mul(65_537)
            .wrapping_add((sub_id as u128) * 10_000)
            .wrapping_add((member_idx as u128) + 1))
            % PRIME_P;
        let secret = PublicField::new(val).unwrap();
        let mut h = Sha3_256::new();
        h.update(b"VRNM_TEST_BLIND_V6");
        h.update(&seed_tag.to_le_bytes());
        h.update(&[sub_id]);
        h.update(&(member_idx as u16).to_le_bytes());
        (secret, h.finalize())
    }

    /// Run Phase-1 commits for `num_dealers` (`>= 86`) across all 10 sub-committees and open RevealPhase.
    fn run_commit_phase_all_10(
        cluster: &mut HyperscaleBeaconCluster,
        sks: &[Vec<HashOtsValidatorKey>],
        num_dealers: usize,
        seed_tag: u64,
        reveal_deadline_secs: u64,
    ) {
        let chain_id = cluster.chain_id();
        let epoch = cluster.rotation_epoch();
        let nonce = cluster.retry_nonce();
        for c in 0..BEACON_SUBCOMMITTEES_K {
            for m in 0..num_dealers {
                let (secret, blinding) = dealer_secret_and_blinding(c as u8, m, seed_tag);
                let commit = compute_dealer_commitment(
                    chain_id,
                    epoch,
                    nonce,
                    c as u8,
                    &sks[c][m].public_commitment,
                    secret,
                    &blinding,
                );
                let signed = SignedDealerCommitment::sign(
                    chain_id,
                    epoch,
                    nonce,
                    c as u8,
                    m as u16,
                    commit,
                    &sks[c][m],
                )
                .unwrap();
                cluster.submit_dealer_commitment(signed).unwrap();
            }
        }
        cluster.open_reveal_phase(reveal_deadline_secs).unwrap();
    }

    /// Submit Phase-2 reveals for `0..reveal_count` dealers in `sub_id`.
    fn run_reveals_for_subcommittee(
        cluster: &mut HyperscaleBeaconCluster,
        sks: &[Vec<HashOtsValidatorKey>],
        sub_id: u8,
        reveal_count: usize,
        seed_tag: u64,
    ) {
        let chain_id = cluster.chain_id();
        let epoch = cluster.rotation_epoch();
        let nonce = cluster.retry_nonce();
        let cid = sub_id as usize;
        for m in 0..reveal_count {
            let (secret, blinding) = dealer_secret_and_blinding(sub_id, m, seed_tag);
            let signed = SignedDealerReveal::sign(
                chain_id,
                epoch,
                nonce,
                sub_id,
                m as u16,
                secret,
                blinding,
                &sks[cid][m],
            )
            .unwrap();
            cluster.submit_dealer_reveal(signed).unwrap();
        }
    }

    fn sign_subcommittee_output(
        cluster: &HyperscaleBeaconCluster,
        sks: &[Vec<HashOtsValidatorKey>],
        sub_id: u8,
        field_output: PublicField,
        num_signers: usize,
    ) -> SubCommitteeBeaconOutput {
        let output_digest = compute_subcommittee_output_digest(
            cluster.chain_id(),
            cluster.rotation_epoch(),
            cluster.retry_nonce(),
            sub_id,
            field_output,
        );
        let cid = sub_id as usize;
        let mut signer_indices = Vec::with_capacity(num_signers);
        let mut vote_signatures = Vec::with_capacity(num_signers);
        for idx in 0..num_signers {
            let m = idx as u16;
            let sign_msg = compute_subcommittee_vote_signing_message(
                cluster.chain_id(),
                cluster.rotation_epoch(),
                cluster.retry_nonce(),
                sub_id,
                m,
                &sks[cid][idx].public_commitment,
                &output_digest,
            );
            signer_indices.push(m);
            vote_signatures.push(sks[cid][idx].try_sign_message(&sign_msg).unwrap());
        }
        SubCommitteeBeaconOutput {
            chain_id: cluster.chain_id(),
            rotation_epoch: cluster.rotation_epoch(),
            retry_nonce: cluster.retry_nonce(),
            subcommittee_id: sub_id,
            field_output,
            output_digest,
            signer_indices,
            vote_signatures,
        }
    }

    fn finalize_full_beacon(
        chain_id: u64,
        epoch: RotationEpoch,
        base_id: u64,
    ) -> FinalizedHyperscaleBeacon {
        let (sks, pks) = make_10x256_keys(base_id);
        let mut cluster = HyperscaleBeaconCluster::new(chain_id, epoch, pks).unwrap();
        run_commit_phase_all_10(&mut cluster, &sks, BEACON_THRESHOLD_T, base_id, 5_000);
        for c in 0..BEACON_SUBCOMMITTEES_K as u8 {
            run_reveals_for_subcommittee(&mut cluster, &sks, c, BEACON_THRESHOLD_T, base_id);
            let field = cluster.expected_subcommittee_field_output(c).unwrap().unwrap();
            let out = sign_subcommittee_output(&cluster, &sks, c, field, BEACON_BFT_QUORUM);
            cluster.submit_subcommittee_output(out).unwrap();
        }
        cluster.finalize_round().unwrap()
    }

    #[test]
    fn test_10x256_strict_all_k_beacon_wots_commit_reveal_and_crit04_high02_low01() {
        let (sks, pks) = make_10x256_keys(10_000);
        let mut cluster = HyperscaleBeaconCluster::new(1, RotationEpoch(5), pks).unwrap();

        // HIGH-02: Cannot open RevealPhase before all 10 sub-committees have >= t=86 commitments.
        assert!(matches!(
            cluster.open_reveal_phase(10_000),
            Err(HyperscaleBeaconError::InsufficientCommitments {
                subcommittee_id: 0,
                have: 0,
                need: 86
            })
        ));

        // Phase 1: Lock >= 86 WOTS+-signed dealer commitments across all 10 sub-committees.
        run_commit_phase_all_10(&mut cluster, &sks, BEACON_THRESHOLD_T, 42, 10_000);
        assert_eq!(cluster.phase(), BeaconRoundPhase::RevealPhase);

        // HIGH-02: Late dealer commitment after RevealPhase opened MUST be rejected.
        let late_commit = SignedDealerCommitment::sign(
            1,
            RotationEpoch(5),
            0,
            0,
            200,
            [0x77u8; 32],
            &sks[0][200],
        )
        .unwrap();
        assert!(matches!(
            cluster.submit_dealer_commitment(late_commit),
            Err(HyperscaleBeaconError::InvalidPhase(_))
        ));

        // Phase 2: Reveal & finalize 9 of 10 sub-committees with genuine WOTS+ 2f+1 quorum votes.
        let mut expected_xor = [0u8; 32];
        let mut expected_field = 0u128;
        for c in 0..9u8 {
            run_reveals_for_subcommittee(&mut cluster, &sks, c, BEACON_THRESHOLD_T, 42);
            let field = cluster.expected_subcommittee_field_output(c).unwrap().unwrap();
            let out = sign_subcommittee_output(&cluster, &sks, c, field, BEACON_BFT_QUORUM);

            // Wire roundtrip check on WOTS+-signed output.
            let wire = out.to_wire_bytes().unwrap();
            let decoded = SubCommitteeBeaconOutput::from_wire_bytes(&wire).unwrap();
            assert_eq!(decoded, out);

            for (a, &b) in expected_xor.iter_mut().zip(out.output_digest.iter()) {
                *a ^= b;
            }
            expected_field = add_mod(expected_field, out.field_output.as_u128());
            cluster.submit_subcommittee_output(decoded).unwrap();
        }
        assert_eq!(cluster.finalized_count(), 9);

        // STRICT All-K gate: 9 / 10 MUST FAIL!
        assert_eq!(
            cluster.finalize_round().unwrap_err(),
            HyperscaleBeaconError::IncompleteSubcommittees {
                finalized: 9,
                required: 10,
                missing: vec![9],
            }
        );

        // HIGH-02: Sub-committee 9 with only 85/86 reveals MUST NOT finalize!
        run_reveals_for_subcommittee(&mut cluster, &sks, 9, BEACON_THRESHOLD_T - 1, 42);
        let premature_out =
            sign_subcommittee_output(&cluster, &sks, 9, PublicField::from_u64(1), BEACON_BFT_QUORUM);
        assert!(matches!(
            cluster.submit_subcommittee_output(premature_out),
            Err(HyperscaleBeaconError::IncompleteDealerReveals {
                subcommittee_id: 9,
                revealed: 85,
                committed: 86
            })
        ));

        // Reveal the 86th dealer of sub-committee 9.
        let (last_secret, last_blind) = dealer_secret_and_blinding(9, BEACON_THRESHOLD_T - 1, 42);
        let last_reveal = SignedDealerReveal::sign(
            1,
            RotationEpoch(5),
            0,
            9,
            (BEACON_THRESHOLD_T - 1) as u16,
            last_secret,
            last_blind,
            &sks[9][BEACON_THRESHOLD_T - 1],
        )
        .unwrap();
        cluster.submit_dealer_reveal(last_reveal).unwrap();
        let true_field9 = cluster.expected_subcommittee_field_output(9).unwrap().unwrap();

        // HIGH-02: Attacker trying to submit biased/arbitrary field_output != deterministic reveal sum MUST fail!
        let biased_out = sign_subcommittee_output(
            &cluster,
            &sks,
            9,
            true_field9.add(PublicField::ONE),
            BEACON_BFT_QUORUM,
        );
        assert!(matches!(
            cluster.submit_subcommittee_output(biased_out),
            Err(HyperscaleBeaconError::FieldOutputMismatch { subcommittee_id: 9 })
        ));

        // CRIT-04: Forged / tampered WOTS+ signature (e.g., outsider without private key) MUST fail!
        let mut forged = sign_subcommittee_output(&cluster, &sks, 9, true_field9, BEACON_BFT_QUORUM);
        forged.vote_signatures[42].ots_sig_bytes[100] ^= 0xFF;
        assert!(matches!(
            cluster.submit_subcommittee_output(forged),
            Err(HyperscaleBeaconError::InvalidVoteAuthentication {
                subcommittee_id: 9,
                signer_index: 42
            })
        ));

        // CRIT-04: Sub-quorum (170 < 171) MUST fail.
        let sub_q = sign_subcommittee_output(&cluster, &sks, 9, true_field9, 170);
        assert!(matches!(
            cluster.submit_subcommittee_output(sub_q),
            Err(HyperscaleBeaconError::InsufficientQuorum {
                have: 170,
                need: 171
            })
        ));

        // LOW-01: Decode-time rejection of unsorted / duplicate / >= 256 signer_indices!
        let valid_out9 = sign_subcommittee_output(&cluster, &sks, 9, true_field9, BEACON_BFT_QUORUM);
        let mut wire9 = valid_out9.to_wire_bytes().unwrap();
        // First signer index is at byte offset 75..77 -> corrupt to 256 (out of range).
        wire9[75..77].copy_from_slice(&256u16.to_le_bytes());
        assert!(matches!(
            SubCommitteeBeaconOutput::from_wire_bytes(&wire9),
            Err(HyperscaleBeaconError::InvalidSignerSet(_))
        ));
        // Duplicate / unsorted signer_indices: set index[0] = 1 (equal to index[1] = 1).
        let mut unsorted_wire = valid_out9.to_wire_bytes().unwrap();
        unsorted_wire[75..77].copy_from_slice(&1u16.to_le_bytes());
        assert!(matches!(
            SubCommitteeBeaconOutput::from_wire_bytes(&unsorted_wire),
            Err(HyperscaleBeaconError::InvalidSignerSet(_))
        ));

        // Submitting valid 10th output finalizes Strict All-K beacon!
        for (a, &b) in expected_xor.iter_mut().zip(valid_out9.output_digest.iter()) {
            *a ^= b;
        }
        expected_field = add_mod(expected_field, valid_out9.field_output.as_u128());
        cluster.submit_subcommittee_output(valid_out9).unwrap();

        let finalized = cluster.finalize_round().unwrap();
        assert_eq!(finalized.finalized_subcommittees, 10);
        assert_eq!(finalized.soundness_bits_beta_20, 201);
        assert_eq!(finalized.gamma_field.as_u128(), expected_field);
        assert_eq!(finalized.xor_combined_digest, expected_xor);
    }

    #[test]
    fn test_crit06_authenticated_abort_cert_deadline_and_honest_dealer_protection() {
        let (sks, pks) = make_10x256_keys(50_000);
        let mut cluster = HyperscaleBeaconCluster::new(1, RotationEpoch(9), pks).unwrap();
        run_commit_phase_all_10(&mut cluster, &sks, BEACON_THRESHOLD_T, 77, 20_000);

        // Reveal and finalize 9 sub-committees; in sub-committee 7, dealers 0..83 reveal while
        // committed dealers 83, 84, 85 withhold their reveals!
        for c in 0..10u8 {
            if c != 7 {
                run_reveals_for_subcommittee(&mut cluster, &sks, c, BEACON_THRESHOLD_T, 77);
                let f = cluster.expected_subcommittee_field_output(c).unwrap().unwrap();
                let out = sign_subcommittee_output(&cluster, &sks, c, f, BEACON_BFT_QUORUM);
                cluster.submit_subcommittee_output(out).unwrap();
            } else {
                run_reveals_for_subcommittee(&mut cluster, &sks, 7, BEACON_THRESHOLD_T - 3, 77);
            }
        }
        let stale_field0 = cluster.expected_subcommittee_field_output(0).unwrap().unwrap();
        let stale_out0 = sign_subcommittee_output(&cluster, &sks, 0, stale_field0, BEACON_BFT_QUORUM);

        let build_abort_cert = |cl: &HyperscaleBeaconCluster,
                                accused: Vec<u16>,
                                num_signers: usize|
         -> BeaconAbortCertificate {
            let msg = compute_abort_cert_signing_message(
                cl.chain_id(),
                cl.rotation_epoch(),
                cl.retry_nonce(),
                7,
                cl.reveal_deadline_secs(),
                &accused,
            );
            let mut signer_indices = Vec::with_capacity(num_signers);
            let mut signatures = Vec::with_capacity(num_signers);
            for i in 0..num_signers {
                signer_indices.push(i as u16);
                signatures.push(sks[7][i].try_sign_message(&msg).unwrap());
            }
            BeaconAbortCertificate {
                chain_id: cl.chain_id(),
                rotation_epoch: cl.rotation_epoch(),
                retry_nonce: cl.retry_nonce(),
                subcommittee_id: 7,
                reveal_deadline_secs: cl.reveal_deadline_secs(),
                accused_non_revealers: accused,
                signer_indices,
                signatures,
            }
        };

        // 1. CRIT-06: Aborting BEFORE reveal_deadline_secs MUST fail!
        let valid_cert = build_abort_cert(&cluster, vec![83, 84, 85], BEACON_BFT_QUORUM);
        assert!(matches!(
            cluster.abort_and_retry(&valid_cert, 19_999),
            Err(HyperscaleBeaconError::RevealDeadlineNotReached {
                now: 19_999,
                deadline: 20_000
            })
        ));

        // 2. CRIT-06: Accusing an HONEST dealer who DID reveal (index 0) MUST fail!
        let false_accuse_honest = build_abort_cert(&cluster, vec![0], BEACON_BFT_QUORUM);
        assert!(matches!(
            cluster.abort_and_retry(&false_accuse_honest, 20_000),
            Err(HyperscaleBeaconError::InvalidAbortReport(_))
        ));

        // 3. CRIT-06: Accusing a member who never committed (index 200) MUST fail!
        let false_accuse_uncommitted = build_abort_cert(&cluster, vec![200], BEACON_BFT_QUORUM);
        assert!(matches!(
            cluster.abort_and_retry(&false_accuse_uncommitted, 20_000),
            Err(HyperscaleBeaconError::InvalidAbortReport(_))
        ));

        // 4. CRIT-06: Sub-quorum (< 171) or forged signature abort cert MUST fail!
        let sub_q_cert = build_abort_cert(&cluster, vec![83, 84, 85], 170);
        assert!(matches!(
            cluster.abort_and_retry(&sub_q_cert, 20_000),
            Err(HyperscaleBeaconError::InsufficientQuorum {
                have: 170,
                need: 171
            })
        ));
        let mut forged_cert = valid_cert.clone();
        forged_cert.signatures[10].ots_sig_bytes[50] ^= 0x01;
        assert!(matches!(
            cluster.abort_and_retry(&forged_cert, 20_000),
            Err(HyperscaleBeaconError::InvalidVoteAuthentication {
                subcommittee_id: 7,
                signer_index: 10
            })
        ));

        // 5. Valid post-deadline 2f+1 WOTS+-signed abort certificate slashes ONLY proven non-revealers!
        let receipt = cluster.abort_and_retry(&valid_cert, 20_000).unwrap();
        assert_eq!(receipt.aborted_retry_nonce, 0);
        assert_eq!(receipt.next_retry_nonce, 1);
        assert_eq!(receipt.slashed_offenders.len(), 3);
        assert_eq!(cluster.slash_log().len(), 3);
        assert_eq!(cluster.finalized_count(), 0);
        assert_eq!(cluster.phase(), BeaconRoundPhase::CommitPhase);
        assert_eq!(cluster.retry_nonce(), 1);

        // Fresh retry_nonce = 1: H-01 enforces that slashed offenders 83, 84, 85 in sub-committee 7
        // are permanently excluded from committing or voting on retries!
        let banned_retry_commit = SignedDealerCommitment::sign(
            cluster.chain_id(),
            cluster.rotation_epoch(),
            cluster.retry_nonce(),
            7,
            83,
            [0x55u8; 32],
            &sks[7][83],
        )
        .unwrap();
        assert_eq!(
            cluster.submit_dealer_commitment(banned_retry_commit),
            Err(HyperscaleBeaconError::DealerSlashed {
                subcommittee_id: 7,
                member_index: 83,
            })
        );

        // Honest unslashed dealers commit across all 10 sub-committees (skipping slashed 83..86 in sub 7).
        for c in 0..BEACON_SUBCOMMITTEES_K {
            let mut committed = 0usize;
            for m in 0..BEACON_SUBCOMMITTEE_SIZE {
                if committed == BEACON_THRESHOLD_T {
                    break;
                }
                if cluster.is_member_slashed(c as u8, m as u16) {
                    continue;
                }
                let (secret, blinding) = dealer_secret_and_blinding(c as u8, m, 99);
                let commit = compute_dealer_commitment(
                    cluster.chain_id(),
                    cluster.rotation_epoch(),
                    cluster.retry_nonce(),
                    c as u8,
                    &sks[c][m].public_commitment,
                    secret,
                    &blinding,
                );
                let signed = SignedDealerCommitment::sign(
                    cluster.chain_id(),
                    cluster.rotation_epoch(),
                    cluster.retry_nonce(),
                    c as u8,
                    m as u16,
                    commit,
                    &sks[c][m],
                )
                .unwrap();
                cluster.submit_dealer_commitment(signed).unwrap();
                committed += 1;
            }
        }
        cluster.open_reveal_phase(25_000).unwrap();
        // Replaying stale retry_nonce = 0 output into retry_nonce = 1 MUST fail!
        assert!(matches!(
            cluster.submit_subcommittee_output(stale_out0),
            Err(HyperscaleBeaconError::ContextMismatch(_))
        ));
        for c in 0..10u8 {
            let cid = c as usize;
            let mut revealed = 0usize;
            for m in 0..BEACON_SUBCOMMITTEE_SIZE {
                if revealed == BEACON_THRESHOLD_T {
                    break;
                }
                if cluster.is_member_slashed(c, m as u16) {
                    continue;
                }
                let (secret, blinding) = dealer_secret_and_blinding(c, m, 99);
                let signed = SignedDealerReveal::sign(
                    cluster.chain_id(),
                    cluster.rotation_epoch(),
                    cluster.retry_nonce(),
                    c,
                    m as u16,
                    secret,
                    blinding,
                    &sks[cid][m],
                )
                .unwrap();
                cluster.submit_dealer_reveal(signed).unwrap();
                revealed += 1;
            }
            let f = cluster.expected_subcommittee_field_output(c).unwrap().unwrap();
            let output_digest = compute_subcommittee_output_digest(
                cluster.chain_id(),
                cluster.rotation_epoch(),
                cluster.retry_nonce(),
                c,
                f,
            );
            let mut signer_indices = Vec::with_capacity(BEACON_BFT_QUORUM);
            let mut vote_signatures = Vec::with_capacity(BEACON_BFT_QUORUM);
            for idx in 0..BEACON_SUBCOMMITTEE_SIZE {
                if signer_indices.len() == BEACON_BFT_QUORUM {
                    break;
                }
                if cluster.is_member_slashed(c, idx as u16) {
                    continue;
                }
                let sign_msg = compute_subcommittee_vote_signing_message(
                    cluster.chain_id(),
                    cluster.rotation_epoch(),
                    cluster.retry_nonce(),
                    c,
                    idx as u16,
                    &sks[cid][idx].public_commitment,
                    &output_digest,
                );
                signer_indices.push(idx as u16);
                vote_signatures.push(sks[cid][idx].try_sign_message(&sign_msg).unwrap());
            }
            let out = SubCommitteeBeaconOutput {
                chain_id: cluster.chain_id(),
                rotation_epoch: cluster.rotation_epoch(),
                retry_nonce: cluster.retry_nonce(),
                subcommittee_id: c,
                field_output: f,
                output_digest,
                signer_indices,
                vote_signatures,
            };
            cluster.submit_subcommittee_output(out).unwrap();
        }
        let beacon = cluster.finalize_round().unwrap();
        assert_eq!(beacon.retry_nonce, 1);
        assert_eq!(beacon.finalized_subcommittees, 10);
    }

    #[test]
    fn test_beacon_rejects_duplicate_validator_across_subcommittees() {
        let (_, mut pks) = make_10x256_keys(90_000);
        pks[4][17] = pks[0][3].clone();
        assert!(matches!(
            HyperscaleBeaconCluster::new(1, RotationEpoch(1), pks),
            Err(HyperscaleBeaconError::DuplicateValidatorId(_))
        ));
    }

    #[test]
    fn test_watchtower_cohort_selection_zero_overlap_and_disjoint_reg_agg() {
        let beacon = finalize_full_beacon(1, RotationEpoch(21), 200_000);

        let make_pk = |id: u64| make_validator_key(id).public_commitment;
        let active_committee: Vec<[u8; 32]> = (0..384).map(|i| make_pk(500_000 + i)).collect();
        let incoming_cohort: Vec<[u8; 32]> = (0..96).map(|i| make_pk(600_000 + i)).collect();
        let reg_aggs: Vec<[u8; 32]> = (0..64).map(|i| make_pk(700_000 + i)).collect();

        let assign1 = WatchtowerCohortSelector::select_watchtowers(
            &beacon,
            42,
            &active_committee,
            &incoming_cohort,
        )
        .unwrap();
        let assign2 = WatchtowerCohortSelector::select_watchtowers(
            &beacon,
            42,
            &active_committee,
            &incoming_cohort,
        )
        .unwrap();
        assert_eq!(assign1, assign2);
        assert_eq!(assign1.watchtowers.len(), WATCHTOWERS_PER_SHARD);

        let active_set: BTreeSet<[u8; 32]> = active_committee.iter().copied().collect();
        let wt_set: BTreeSet<[u8; 32]> = assign1.watchtowers.iter().copied().collect();
        assert_eq!(wt_set.len(), WATCHTOWERS_PER_SHARD);
        assert!(wt_set.is_disjoint(&active_set));

        WatchtowerCohortSelector::verify_disjoint_from_reg_agg(&assign1, &reg_aggs).unwrap();
        let mut overlapping_reg = reg_aggs.clone();
        overlapping_reg[0] = assign1.watchtowers[7];
        assert!(matches!(
            WatchtowerCohortSelector::verify_disjoint_from_reg_agg(&assign1, &overlapping_reg),
            Err(HyperscaleBeaconError::RegAggWatchtowerOverlap(_))
        ));

        let mut tainted_incoming = incoming_cohort.clone();
        tainted_incoming[10] = active_committee[100];
        assert!(matches!(
            WatchtowerCohortSelector::select_watchtowers(
                &beacon,
                42,
                &active_committee,
                &tainted_incoming
            ),
            Err(HyperscaleBeaconError::ActiveCommitteeOverlap(_))
        ));

        let mut pool = Vec::new();
        pool.extend_from_slice(&active_committee);
        pool.extend_from_slice(&reg_aggs);
        pool.extend_from_slice(&incoming_cohort);
        let disjoint_assign =
            WatchtowerCohortSelector::select_watchtowers_disjoint_from_active_and_reg_agg(
                &beacon,
                42,
                &active_committee,
                &reg_aggs,
                &pool,
            )
            .unwrap();
        WatchtowerCohortSelector::verify_disjoint_from_reg_agg(&disjoint_assign, &reg_aggs)
            .unwrap();
        assert!(
            disjoint_assign
                .watchtowers
                .iter()
                .all(|wt| !active_set.contains(wt))
        );
    }

    #[test]
    fn test_crit05_watchtower_wots_signature_l1_timestamps_and_all_4_objective_fault_witnesses() {
        let beacon = finalize_full_beacon(1, RotationEpoch(30), 300_000);
        let vrnm = VERN_PER_VRNM as u128;

        // Build real WOTS+ validator keys for watchtower cohort and register them in ValidatorAuthRegistry.
        let active_committee: Vec<[u8; 32]> = (0..384)
            .map(|i| {
                let mut h = Sha3_256::new();
                h.update(b"ACT");
                h.update(&(i as u64).to_le_bytes());
                h.finalize()
            })
            .collect();
        let mut incoming_keys: Vec<HashOtsValidatorKey> =
            (0..64).map(|i| make_validator_key(900_000 + i)).collect();
        let mut auth_registry = ValidatorAuthRegistry::new();
        let mut root_to_pos = BTreeMap::new();
        let mut incoming_roots = Vec::with_capacity(incoming_keys.len());
        for (pos, sk) in incoming_keys.iter().enumerate() {
            let pk = sk.public_key();
            let root = pk.key_root();
            auth_registry.register_public_key(pk);
            root_to_pos.insert(root, pos);
            incoming_roots.push(root);
        }
        let assign = WatchtowerCohortSelector::select_watchtowers(
            &beacon,
            42,
            &active_committee,
            &incoming_roots,
        )
        .unwrap();
        let wt_idx = 11u8;
        let wt_key = &mut incoming_keys[*root_to_pos.get(&assign.watchtowers[wt_idx as usize]).unwrap()];
        let outsider_key = make_validator_key(999_999);
        auth_registry.register_public_key(outsider_key.public_key());

        // ------------------------------------------------------------------
        // Fault 1: ForgedCumIn (committed inbound claims sum == 100 VRNM, shard claimed 500 VRNM!)
        // ------------------------------------------------------------------
        let mut tree = FractalSumTree::new();
        let s0_out = FractalSupplyVectorV3 {
            express: 9_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_000 * vrnm,
            cum_out: 500 * vrnm,
            cum_in: 0,
            cum_refunded: 0,
        };
        let s42_prev = FractalSupplyVectorV3 {
            express: 10_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        tree.update_shard(0, [0x01u8; 32], s0_out).unwrap();
        tree.update_shard(42, [0x42u8; 32], s42_prev).unwrap();
        let ckpt_prev = tree
            .finalize_checkpoint(CheckpointSeq(99), 27_068, EmissionEpoch(0))
            .unwrap();
        let prev_incl = tree.build_shard_inclusion_proof(42).unwrap();

        // Shard 42 only has 100 VRNM in verified inbound claims, yet claims cum_in = 500 VRNM!
        let verified_claims = vec![60 * vrnm, 40 * vrnm];
        let claims_root = compute_verified_inbound_claims_root(&verified_claims);
        let forged_s42_root = compute_shard_state_root(&[0xA1u8; 32], &[0xB1u8; 32], &claims_root);
        let s42_forged_cum_in = FractalSupplyVectorV3 {
            express: 10_500 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 0,
            cum_in: 500 * vrnm, // Forged! Only 100 VRNM in claims_root!
            cum_refunded: 0,
        };
        tree.update_shard(42, forged_s42_root, s42_forged_cum_in)
            .unwrap();
        let ckpt_curr = tree
            .finalize_checkpoint(CheckpointSeq(100), 27_100, EmissionEpoch(0))
            .unwrap();
        let curr_incl = tree.build_shard_inclusion_proof(42).unwrap();

        let l1_ctx = WatchtowerL1Context {
            expected_global_root: &ckpt_curr.global_root,
            anchored_global_ckpt: &ckpt_curr,
            prev_global_ckpt: Some((&ckpt_prev, &ckpt_prev.global_root)),
            l1_now_secs: 27_115,
            prev_shard_total_bond: Some(500 * vrnm),
            expected_wave_header_digest: None,
        };

        let forged_cum_in_witness = WatchtowerFaultWitness::ForgedCumIn {
            curr_shard_inclusion_proof: Box::new(curr_incl.clone()),
            prev_shard_inclusion_proof: Some(Box::new(prev_incl.clone())),
            accounts_root: [0xA1u8; 32],
            outbox_root: [0xB1u8; 32],
            inbound_claim_amounts: verified_claims,
        };
        let challenge = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            wt_key,
            100,
            27_100,
            27_112,
            45_000,
            WatchtowerFaultKind::ForgedCumIn {
                claimed_cum_in: 500 * vrnm,
                verified_cum_in: 100 * vrnm,
            },
            [0xAAu8; 32],
            forged_cum_in_witness.clone(),
        )
        .unwrap();

        let wire = challenge.to_wire_bytes().unwrap();
        assert!(wire.len() <= MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES);
        let decoded = WatchtowerFraudChallenge::from_wire_bytes(&wire).unwrap();
        assert_eq!(decoded, challenge);

        let freeze_order = WatchtowerChallengeVerifier::verify_challenge(
            &assign,
            &auth_registry,
            &l1_ctx,
            &decoded,
        )
        .unwrap();
        assert_eq!(freeze_order.shard_id, 42);
        assert_eq!(freeze_order.freeze_from_checkpoint, 100);
        assert_eq!(freeze_order.challenger_pubkey, assign.watchtowers[wt_idx as usize]);

        // CRIT-05 Adversarial #1: Tampered WOTS+ signature MUST fail!
        let mut bad_sig = challenge.clone();
        bad_sig.watchtower_signature.ots_sig_bytes[120] ^= 0xFF;
        assert_eq!(
            WatchtowerChallengeVerifier::verify_challenge(
                &assign,
                &auth_registry,
                &l1_ctx,
                &bad_sig
            ),
            Err(HyperscaleBeaconError::InvalidChallengeSignature)
        );

        // CRIT-05 Adversarial #2: Unassigned outsider key cannot sign a challenge!
        assert!(matches!(
            WatchtowerFraudChallenge::create_signed(
                &assign,
                wt_idx,
                &outsider_key,
                100,
                27_100,
                27_112,
                45_000,
                challenge.fault,
                [0xAAu8; 32],
                forged_cum_in_witness.clone(),
            ),
            Err(HyperscaleBeaconError::UnassignedWatchtower(_))
        ));

        // CRIT-05 Adversarial #3: Self-supplied fake timestamps when L1 l1_now_secs is past T_maturity MUST fail!
        let late_l1_ctx = WatchtowerL1Context {
            l1_now_secs: 27_164, // elapsed == 64 >= T_MATURITY_SECS!
            ..l1_ctx
        };
        assert!(matches!(
            WatchtowerChallengeVerifier::verify_challenge(
                &assign,
                &auth_registry,
                &late_l1_ctx,
                &challenge
            ),
            Err(HyperscaleBeaconError::ChallengeOutsideMaturityWindow { .. })
        ));

        // CRIT-05 Adversarial #4: Byzantine watchtower trying to frame an HONEST shard with fake numbers MUST fail!
        let mut honest_tree = FractalSumTree::new();
        honest_tree.update_shard(42, [0x42u8; 32], s42_prev).unwrap();
        let honest_ckpt = honest_tree
            .finalize_checkpoint(CheckpointSeq(100), 27_100, EmissionEpoch(0))
            .unwrap();
        let honest_l1 = WatchtowerL1Context {
            expected_global_root: &honest_ckpt.global_root,
            anchored_global_ckpt: &honest_ckpt,
            prev_global_ckpt: Some((&ckpt_prev, &ckpt_prev.global_root)),
            l1_now_secs: 27_115,
            prev_shard_total_bond: Some(500 * vrnm),
            expected_wave_header_digest: None,
        };
        assert!(matches!(
            WatchtowerChallengeVerifier::verify_challenge(
                &assign,
                &auth_registry,
                &honest_l1,
                &challenge
            ),
            Err(HyperscaleBeaconError::InvalidFaultWitness(_))
        ));

        // ------------------------------------------------------------------
        // Fault 2: TurnstileCapBypass (delta_out = 800 VRNM > TurnstileCap = 500 VRNM!)
        // ------------------------------------------------------------------
        let mut cap_tree = FractalSumTree::new();
        cap_tree.update_shard(42, [0x42u8; 32], s42_prev).unwrap();
        let cap_prev_ckpt = cap_tree
            .finalize_checkpoint(CheckpointSeq(10), 27_200, EmissionEpoch(0))
            .unwrap();
        let cap_prev_incl = cap_tree.build_shard_inclusion_proof(42).unwrap();
        let s42_bypass = FractalSupplyVectorV3 {
            express: 9_200 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 800 * vrnm, // > 500 VRNM gross TurnstileCap!
            cum_in: 0,
            cum_refunded: 0,
        };
        cap_tree.update_shard(42, [0x43u8; 32], s42_bypass).unwrap();
        let cap_curr_ckpt = cap_tree
            .finalize_checkpoint(CheckpointSeq(11), 27_232, EmissionEpoch(0))
            .unwrap();
        let cap_curr_incl = cap_tree.build_shard_inclusion_proof(42).unwrap();
        let cap_ctx = WatchtowerL1Context {
            expected_global_root: &cap_curr_ckpt.global_root,
            anchored_global_ckpt: &cap_curr_ckpt,
            prev_global_ckpt: Some((&cap_prev_ckpt, &cap_prev_ckpt.global_root)),
            l1_now_secs: 27_250,
            prev_shard_total_bond: Some(500 * vrnm),
            expected_wave_header_digest: None,
        };
        let cap_ch = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            wt_key,
            11,
            27_232,
            27_245,
            50_000,
            WatchtowerFaultKind::TurnstileCapBypass {
                prev_cum_out: 0,
                next_cum_out: 800 * vrnm,
                max_gross_cap: 500 * vrnm,
            },
            [0x11u8; 32],
            WatchtowerFaultWitness::TurnstileCapBypass {
                prev_shard_inclusion_proof: Box::new(cap_prev_incl),
                curr_shard_inclusion_proof: Box::new(cap_curr_incl),
            },
        )
        .unwrap();
        let cap_wire = cap_ch.to_wire_bytes().unwrap();
        assert!(cap_wire.len() <= MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES);
        let cap_dec = WatchtowerFraudChallenge::from_wire_bytes(&cap_wire).unwrap();
        WatchtowerChallengeVerifier::verify_challenge(&assign, &auth_registry, &cap_ctx, &cap_dec)
            .unwrap();

        // ------------------------------------------------------------------
        // Fault 3: UnauthorizedDebit (shard commits invalid WOTS+ signature on debit!)
        // ------------------------------------------------------------------
        let victim_key = make_validator_key(777_777);
        let victim_pk = victim_key.public_key();
        let victim_addr = victim_pk.key_root();
        let empty_in_claims = empty_inbound_claims_root();
        let prev_leaves = vec![
            hash_shard_account_leaf(&victim_addr, 1_000, &[0x00u8; 32]),
            hash_shard_account_leaf(&[0x99u8; 32], 500, &[0x00u8; 32]),
        ];
        let prev_acct_root = compute_shard_accounts_root(&prev_leaves).unwrap();
        let prev_acct_path = merkle_path_padded(&prev_leaves, 0).unwrap();
        let prev_st_root = compute_shard_state_root_v4(
            &prev_acct_root,
            &[0x01u8; 32],
            &[0x02u8; 32],
            &empty_in_claims,
        );

        let debit_tx = [0xDEu8; 32];
        let mut forged_victim_sig = victim_key.try_sign_message(&debit_tx).unwrap();
        forged_victim_sig.ots_sig_bytes[60] ^= 0xFF; // Corrupt signature committed by rogue shard!
        let bad_auth_commit = compute_tx_auth_commitment(
            forged_victim_sig.validator_id,
            &debit_tx,
            &forged_victim_sig.ots_sig_bytes,
        );
        let curr_leaves = vec![
            hash_shard_account_leaf(&victim_addr, 100, &bad_auth_commit),
            hash_shard_account_leaf(&[0x99u8; 32], 500, &[0x00u8; 32]),
        ];
        let curr_acct_root = compute_shard_accounts_root(&curr_leaves).unwrap();
        let curr_acct_path = merkle_path_padded(&curr_leaves, 0).unwrap();
        let curr_st_root = compute_shard_state_root_v4(
            &curr_acct_root,
            &[0x01u8; 32],
            &[0x02u8; 32],
            &empty_in_claims,
        );

        let mut deb_tree = FractalSumTree::new();
        deb_tree.update_shard(42, prev_st_root, s42_prev).unwrap();
        let deb_prev_ckpt = deb_tree
            .finalize_checkpoint(CheckpointSeq(20), 27_300, EmissionEpoch(0))
            .unwrap();
        let deb_prev_incl = deb_tree.build_shard_inclusion_proof(42).unwrap();
        deb_tree.update_shard(42, curr_st_root, s42_prev).unwrap();
        let deb_curr_ckpt = deb_tree
            .finalize_checkpoint(CheckpointSeq(21), 27_332, EmissionEpoch(0))
            .unwrap();
        let deb_curr_incl = deb_tree.build_shard_inclusion_proof(42).unwrap();

        let deb_wave_hdr = compute_wave_header_digest(
            42,
            60_000,
            &prev_st_root,
            &curr_st_root,
            &debit_tx,
            &bad_auth_commit,
        );
        let deb_ctx = WatchtowerL1Context {
            expected_global_root: &deb_curr_ckpt.global_root,
            anchored_global_ckpt: &deb_curr_ckpt,
            prev_global_ckpt: Some((&deb_prev_ckpt, &deb_prev_ckpt.global_root)),
            l1_now_secs: 27_340,
            prev_shard_total_bond: None,
            expected_wave_header_digest: Some(&deb_wave_hdr),
        };
        let deb_ch = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            wt_key,
            21,
            27_332,
            27_338,
            60_000,
            WatchtowerFaultKind::UnauthorizedDebit {
                account: victim_addr,
                claimed_balance: 100,
                expected_balance: 1_000,
            },
            deb_wave_hdr,
            WatchtowerFaultWitness::UnauthorizedDebit {
                prev_shard_inclusion_proof: Box::new(deb_prev_incl),
                curr_shard_inclusion_proof: Box::new(deb_curr_incl),
                step_index: 0,
                step_count: 1,
                step_merkle_path: Vec::new(),
                prev_accounts_root: prev_acct_root,
                prev_outbox_root: [0x01u8; 32],
                prev_spent_nullifiers_root: [0x02u8; 32],
                prev_inbound_claims_root: empty_in_claims,
                curr_accounts_root: curr_acct_root,
                curr_outbox_root: [0x01u8; 32],
                curr_spent_nullifiers_root: [0x02u8; 32],
                curr_inbound_claims_root: empty_in_claims,
                account_leaf_index: 0,
                prev_account_count: 2,
                curr_account_count: 2,
                prev_auth_digest: [0x00u8; 32],
                curr_auth_digest: bad_auth_commit,
                step_auth_commitment: bad_auth_commit,
                prev_account_merkle_path: prev_acct_path,
                curr_account_merkle_path: curr_acct_path,
                account_owner_pk: victim_pk.clone(),
                debit_tx_digest: debit_tx,
                committed_invalid_sig: forged_victim_sig,
            },
        )
        .unwrap();
        let deb_wire = deb_ch.to_wire_bytes().unwrap();
        assert!(deb_wire.len() <= MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES);
        let deb_dec = WatchtowerFraudChallenge::from_wire_bytes(&deb_wire).unwrap();
        WatchtowerChallengeVerifier::verify_challenge(&assign, &auth_registry, &deb_ctx, &deb_dec)
            .unwrap();

        // ------------------------------------------------------------------
        // Fault 4: InvalidStateRoot (valid structured tx re-executed != committed root!)
        // ------------------------------------------------------------------
        let valid_tx = ShardDebitTx {
            chain_id: assign.chain_id,
            shard_id: 42,
            sender: victim_addr,
            recipient: [0u8; 32],
            debit_amount: 300,
            nonce: 1,
            pre_step_state_root: prev_st_root,
        };
        let valid_tx_digest = valid_tx.digest();
        let valid_sig = victim_key.try_sign_message(&valid_tx_digest).unwrap();
        let valid_auth = compute_tx_auth_commitment(
            valid_sig.validator_id,
            &valid_tx_digest,
            &valid_sig.ots_sig_bytes,
        );
        let reexec_leaves = vec![
            hash_shard_account_leaf(&victim_addr, 700, &valid_auth),
            hash_shard_account_leaf(&[0x99u8; 32], 500, &[0x00u8; 32]),
        ];
        let reexec_acct_root = compute_shard_accounts_root(&reexec_leaves).unwrap();
        let reexec_state_root = compute_shard_state_root_v4(
            &reexec_acct_root,
            &[0x01u8; 32],
            &[0x02u8; 32],
            &empty_in_claims,
        );
        let wrong_committed_state_root = [0xFAu8; 32];

        let mut isr_tree = FractalSumTree::new();
        isr_tree.update_shard(42, prev_st_root, s42_prev).unwrap();
        let isr_prev_ckpt = isr_tree
            .finalize_checkpoint(CheckpointSeq(30), 27_400, EmissionEpoch(0))
            .unwrap();
        let isr_prev_incl = isr_tree.build_shard_inclusion_proof(42).unwrap();
        isr_tree
            .update_shard(42, wrong_committed_state_root, s42_prev)
            .unwrap();
        let isr_curr_ckpt = isr_tree
            .finalize_checkpoint(CheckpointSeq(31), 27_432, EmissionEpoch(0))
            .unwrap();
        let isr_curr_incl = isr_tree.build_shard_inclusion_proof(42).unwrap();
        let isr_wave_hdr = compute_wave_header_digest(
            42,
            70_000,
            &prev_st_root,
            &wrong_committed_state_root,
            &valid_tx_digest,
            &valid_auth,
        );
        let isr_ctx = WatchtowerL1Context {
            expected_global_root: &isr_curr_ckpt.global_root,
            anchored_global_ckpt: &isr_curr_ckpt,
            prev_global_ckpt: Some((&isr_prev_ckpt, &isr_prev_ckpt.global_root)),
            l1_now_secs: 27_445,
            prev_shard_total_bond: None,
            expected_wave_header_digest: Some(&isr_wave_hdr),
        };
        let isr_ch = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            wt_key,
            31,
            27_432,
            27_440,
            70_000,
            WatchtowerFaultKind::InvalidStateRoot {
                committed_state_root: wrong_committed_state_root,
                reexecuted_state_root: reexec_state_root,
            },
            isr_wave_hdr,
            WatchtowerFaultWitness::InvalidStateRoot {
                prev_shard_inclusion_proof: Box::new(isr_prev_incl),
                curr_shard_inclusion_proof: Box::new(isr_curr_incl),
                step_index: 0,
                step_count: 1,
                step_merkle_path: Vec::new(),
                step_auth_commitment: valid_auth,
                pre_accounts_root: prev_acct_root,
                pre_outbox_root: [0x01u8; 32],
                pre_spent_nullifiers_root: [0x02u8; 32],
                pre_inbound_claims_root: empty_in_claims,
                claimed_post_step_state_root: wrong_committed_state_root,
                account_leaf_index: 0,
                account_count: 2,
                prev_balance: 1_000,
                prev_auth_digest: [0x00u8; 32],
                prev_account_merkle_path: merkle_path_padded(&prev_leaves, 0).unwrap(),
                tx: valid_tx,
                recipient_witness: None,
                valid_tx_sig: valid_sig,
                account_owner_pk: victim_pk,
            },
        )
        .unwrap();
        let isr_wire = isr_ch.to_wire_bytes().unwrap();
        assert!(isr_wire.len() <= MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES);
        let isr_dec = WatchtowerFraudChallenge::from_wire_bytes(&isr_wire).unwrap();
        WatchtowerChallengeVerifier::verify_challenge(&assign, &auth_registry, &isr_ctx, &isr_dec)
            .unwrap();

        // Adversarial: Byzantine watchtower cannot frame an honest shard on InvalidStateRoot by
        // passing a mismatched L1 wave header digest.
        let wrong_wave_ctx = WatchtowerL1Context {
            expected_wave_header_digest: Some(&[0xEEu8; 32]),
            ..isr_ctx
        };
        assert!(matches!(
            WatchtowerChallengeVerifier::verify_challenge(
                &assign,
                &auth_registry,
                &wrong_wave_ctx,
                &isr_dec
            ),
            Err(HyperscaleBeaconError::InvalidFaultWitness(_))
        ));

        // Adversarial: Honest shard debit with a VALID committed WOTS+ signature MUST reject
        // UnauthorizedDebit (a Byzantine watchtower cannot freeze an honest shard!).
        let honest_debit_tx = [0xC1u8; 32];
        let honest_sig = victim_key.try_sign_message(&honest_debit_tx).unwrap();
        let honest_auth = compute_tx_auth_commitment(
            honest_sig.validator_id,
            &honest_debit_tx,
            &honest_sig.ots_sig_bytes,
        );
        let honest_curr_leaves = vec![
            hash_shard_account_leaf(&victim_addr, 700, &honest_auth),
            hash_shard_account_leaf(&[0x99u8; 32], 500, &[0x00u8; 32]),
        ];
        let honest_curr_acct_root = compute_shard_accounts_root(&honest_curr_leaves).unwrap();
        let honest_curr_path = merkle_path_padded(&honest_curr_leaves, 0).unwrap();
        let honest_curr_st = compute_shard_state_root_v4(
            &honest_curr_acct_root,
            &[0x01u8; 32],
            &[0x02u8; 32],
            &empty_in_claims,
        );
        let mut honest_deb_tree = FractalSumTree::new();
        honest_deb_tree.update_shard(42, prev_st_root, s42_prev).unwrap();
        let hd_prev = honest_deb_tree
            .finalize_checkpoint(CheckpointSeq(40), 27_500, EmissionEpoch(0))
            .unwrap();
        let hd_prev_incl = honest_deb_tree.build_shard_inclusion_proof(42).unwrap();
        honest_deb_tree
            .update_shard(42, honest_curr_st, s42_prev)
            .unwrap();
        let hd_curr = honest_deb_tree
            .finalize_checkpoint(CheckpointSeq(41), 27_532, EmissionEpoch(0))
            .unwrap();
        let hd_curr_incl = honest_deb_tree.build_shard_inclusion_proof(42).unwrap();
        let hd_wave_hdr = compute_wave_header_digest(
            42,
            80_000,
            &prev_st_root,
            &honest_curr_st,
            &honest_debit_tx,
            &honest_auth,
        );
        let hd_ctx = WatchtowerL1Context {
            expected_global_root: &hd_curr.global_root,
            anchored_global_ckpt: &hd_curr,
            prev_global_ckpt: Some((&hd_prev, &hd_prev.global_root)),
            l1_now_secs: 27_540,
            prev_shard_total_bond: None,
            expected_wave_header_digest: Some(&hd_wave_hdr),
        };
        let framing_ch = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            wt_key,
            41,
            27_532,
            27_538,
            80_000,
            WatchtowerFaultKind::UnauthorizedDebit {
                account: victim_addr,
                claimed_balance: 700,
                expected_balance: 1_000,
            },
            hd_wave_hdr,
            WatchtowerFaultWitness::UnauthorizedDebit {
                prev_shard_inclusion_proof: Box::new(hd_prev_incl),
                curr_shard_inclusion_proof: Box::new(hd_curr_incl),
                step_index: 0,
                step_count: 1,
                step_merkle_path: Vec::new(),
                prev_accounts_root: prev_acct_root,
                prev_outbox_root: [0x01u8; 32],
                prev_spent_nullifiers_root: [0x02u8; 32],
                prev_inbound_claims_root: empty_in_claims,
                curr_accounts_root: honest_curr_acct_root,
                curr_outbox_root: [0x01u8; 32],
                curr_spent_nullifiers_root: [0x02u8; 32],
                curr_inbound_claims_root: empty_in_claims,
                account_leaf_index: 0,
                prev_account_count: 2,
                curr_account_count: 2,
                prev_auth_digest: [0x00u8; 32],
                curr_auth_digest: honest_auth,
                step_auth_commitment: honest_auth,
                prev_account_merkle_path: merkle_path_padded(&prev_leaves, 0).unwrap(),
                curr_account_merkle_path: honest_curr_path,
                account_owner_pk: victim_key.public_key(),
                debit_tx_digest: honest_debit_tx,
                committed_invalid_sig: honest_sig,
            },
        )
        .unwrap();
        assert!(matches!(
            WatchtowerChallengeVerifier::verify_challenge(
                &assign,
                &auth_registry,
                &hd_ctx,
                &framing_ch
            ),
            Err(HyperscaleBeaconError::TrivialNoFaultChallenge(_))
        ));

        // Oversized wire payloads MUST be rejected before allocation.
        let oversized_sub = vec![0u8; MAX_SUBCOMMITTEE_OUTPUT_WIRE_BYTES + 1];
        assert!(matches!(
            SubCommitteeBeaconOutput::from_wire_bytes(&oversized_sub),
            Err(HyperscaleBeaconError::WirePayloadTooLarge { .. })
        ));
        let oversized_wt = vec![0u8; MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES + 1];
        assert!(matches!(
            WatchtowerFraudChallenge::from_wire_bytes(&oversized_wt),
            Err(HyperscaleBeaconError::WirePayloadTooLarge { .. })
        ));
    }

    #[test]
    fn test_crit04_wots_leaf_reuse_across_messages_rejected() {
        let (sks, pks) = make_10x256_keys(400_000);
        let mut cluster = HyperscaleBeaconCluster::new(1, RotationEpoch(40), pks).unwrap();

        // Legitimate commit on leaf 0 from member 0 of sub-committee 0.
        let c1 = SignedDealerCommitment::sign(
            1,
            RotationEpoch(40),
            0,
            0,
            0,
            [0x11u8; 32],
            &sks[0][0],
        )
        .unwrap();
        cluster.submit_dealer_commitment(c1).unwrap();

        // Clone the same validator's secret seed (simulating a rogue validator reusing leaf 0
        // on a different commitment digest!).
        let cloned_sk0 = make_validator_key(400_000);
        let reused_leaf_commit = SignedDealerCommitment::sign(
            1,
            RotationEpoch(40),
            0,
            0,
            0,
            [0x22u8; 32],
            &cloned_sk0,
        )
        .unwrap();
        assert_eq!(
            cluster.submit_dealer_commitment(reused_leaf_commit),
            Err(HyperscaleBeaconError::WotsLeafReused {
                validator_id: 400_000,
                leaf_index: 0,
            })
        );
    }

    fn setup_test_watchtower(
        base_id: u64,
        shard_id: u16,
    ) -> (
        FinalizedHyperscaleBeacon,
        WatchtowerAssignment,
        ValidatorAuthRegistry,
        u8,
        HashOtsValidatorKey,
    ) {
        let beacon = finalize_full_beacon(1, RotationEpoch(50), base_id);
        let active_committee: Vec<[u8; 32]> = (0..384)
            .map(|i| {
                let mut h = Sha3_256::new();
                h.update(b"ACT_R14");
                h.update(&base_id.to_le_bytes());
                h.update(&(i as u64).to_le_bytes());
                h.finalize()
            })
            .collect();
        let incoming_keys: Vec<HashOtsValidatorKey> = (0..64)
            .map(|i| make_validator_key(base_id + 50_000 + i))
            .collect();
        let mut auth_registry = ValidatorAuthRegistry::new();
        let mut root_to_pos = BTreeMap::new();
        let mut incoming_roots = Vec::with_capacity(incoming_keys.len());
        for (pos, sk) in incoming_keys.iter().enumerate() {
            let pk = sk.public_key();
            let root = pk.key_root();
            auth_registry.register_public_key(pk);
            root_to_pos.insert(root, pos);
            incoming_roots.push(root);
        }
        let assign = WatchtowerCohortSelector::select_watchtowers(
            &beacon,
            shard_id,
            &active_committee,
            &incoming_roots,
        )
        .unwrap();
        let wt_idx = 5u8;
        let wt_pos = *root_to_pos
            .get(&assign.watchtowers[wt_idx as usize])
            .unwrap();
        // Rebuild the deterministic key for wt_pos so we own it cleanly.
        let wt_key = make_validator_key(base_id + 50_000 + wt_pos as u64);
        (beacon, assign, auth_registry, wt_idx, wt_key)
    }

    #[test]
    fn test_c01_h02_unauthorized_debit_validator_id_binding_l1_wave_and_malformed_sig() {
        let (_beacon, assign, auth_registry, wt_idx, wt_key) = setup_test_watchtower(500_000, 42);
        let vrnm = VERN_PER_VRNM as u128;
        let s42 = FractalSupplyVectorV3 {
            express: 10_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        let empty_claims = empty_inbound_claims_root();
        let victim_key = make_validator_key(777_001);
        let victim_pk = victim_key.public_key();
        let victim_addr = victim_pk.key_root();
        let prev_leaves = vec![
            hash_shard_account_leaf(&victim_addr, 1_000, &[0u8; 32]),
            hash_shard_account_leaf(&[0x99u8; 32], 500, &[0u8; 32]),
        ];
        let prev_acct_root = compute_shard_accounts_root(&prev_leaves).unwrap();
        let prev_path = merkle_path_padded(&prev_leaves, 0).unwrap();
        let prev_st =
            compute_shard_state_root_v4(&prev_acct_root, &[0x01u8; 32], &[0x02u8; 32], &empty_claims);

        // 1. C-01 exploit attempt: Honest debit with valid WOTS+ sig, malicious watchtower flips
        //    committed_invalid_sig.validator_id = victim_pk.validator_id ^ 1!
        let honest_tx = [0xC1u8; 32];
        let honest_sig = victim_key.try_sign_message(&honest_tx).unwrap();
        let honest_auth = compute_tx_auth_commitment(
            honest_sig.validator_id,
            &honest_tx,
            &honest_sig.ots_sig_bytes,
        );
        let honest_curr_leaves = vec![
            hash_shard_account_leaf(&victim_addr, 700, &honest_auth),
            hash_shard_account_leaf(&[0x99u8; 32], 500, &[0u8; 32]),
        ];
        let honest_curr_acct = compute_shard_accounts_root(&honest_curr_leaves).unwrap();
        let honest_curr_path = merkle_path_padded(&honest_curr_leaves, 0).unwrap();
        let honest_curr_st = compute_shard_state_root_v4(
            &honest_curr_acct,
            &[0x01u8; 32],
            &[0x02u8; 32],
            &empty_claims,
        );
        let mut tree = FractalSumTree::new();
        tree.update_shard(42, prev_st, s42).unwrap();
        let ckpt_prev = tree
            .finalize_checkpoint(CheckpointSeq(10), 45_000, EmissionEpoch(0))
            .unwrap();
        let prev_incl = tree.build_shard_inclusion_proof(42).unwrap();
        tree.update_shard(42, honest_curr_st, s42).unwrap();
        let ckpt_curr = tree
            .finalize_checkpoint(CheckpointSeq(11), 45_032, EmissionEpoch(0))
            .unwrap();
        let curr_incl = tree.build_shard_inclusion_proof(42).unwrap();
        let wave_hdr = compute_wave_header_digest(
            42,
            100,
            &prev_st,
            &honest_curr_st,
            &honest_tx,
            &honest_auth,
        );
        let ctx = WatchtowerL1Context {
            expected_global_root: &ckpt_curr.global_root,
            anchored_global_ckpt: &ckpt_curr,
            prev_global_ckpt: Some((&ckpt_prev, &ckpt_prev.global_root)),
            l1_now_secs: 45_040,
            prev_shard_total_bond: None,
            expected_wave_header_digest: Some(&wave_hdr),
        };

        let mut flipped_sig = honest_sig.clone();
        flipped_sig.validator_id ^= 1; // Classic C-01 attack!
        let c01_attack = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            &wt_key,
            11,
            45_032,
            45_038,
            100,
            WatchtowerFaultKind::UnauthorizedDebit {
                account: victim_addr,
                claimed_balance: 700,
                expected_balance: 1_000,
            },
            wave_hdr,
            WatchtowerFaultWitness::UnauthorizedDebit {
                prev_shard_inclusion_proof: Box::new(prev_incl.clone()),
                curr_shard_inclusion_proof: Box::new(curr_incl.clone()),
                step_index: 0,
                step_count: 1,
                step_merkle_path: Vec::new(),
                prev_accounts_root: prev_acct_root,
                prev_outbox_root: [0x01u8; 32],
                prev_spent_nullifiers_root: [0x02u8; 32],
                prev_inbound_claims_root: empty_claims,
                curr_accounts_root: honest_curr_acct,
                curr_outbox_root: [0x01u8; 32],
                curr_spent_nullifiers_root: [0x02u8; 32],
                curr_inbound_claims_root: empty_claims,
                account_leaf_index: 0,
                prev_account_count: 2,
                curr_account_count: 2,
                prev_auth_digest: [0u8; 32],
                curr_auth_digest: honest_auth,
                step_auth_commitment: honest_auth,
                prev_account_merkle_path: prev_path.clone(),
                curr_account_merkle_path: honest_curr_path,
                account_owner_pk: victim_pk.clone(),
                debit_tx_digest: honest_tx,
                committed_invalid_sig: flipped_sig,
            },
        )
        .unwrap();
        assert!(
            matches!(
                WatchtowerChallengeVerifier::verify_challenge(
                    &assign,
                    &auth_registry,
                    &ctx,
                    &c01_attack
                ),
                Err(HyperscaleBeaconError::InvalidFaultWitness(_))
            ),
            "C-01: flipping validator_id on honest debit MUST fail Merkle auth commitment!"
        );

        // 2. H-02: Malicious shard commits empty b"" or non-VW2+ malformed signature bytes;
        //    watchtower MUST construct, serialize, decode, AND slash the malicious shard!
        for bad_bytes in [Vec::new(), b"NOT_VW2_MALFORMED_BYTES".to_vec()] {
            let malformed_sig = ValidatorVoteSig {
                validator_id: victim_pk.validator_id,
                ots_sig_bytes: bad_bytes,
                uss_tag: None,
            };
            let mal_tx = [0xFAu8; 32];
            let mal_auth = compute_tx_auth_commitment(
                malformed_sig.validator_id,
                &mal_tx,
                &malformed_sig.ots_sig_bytes,
            );
            let mal_leaves = vec![
                hash_shard_account_leaf(&victim_addr, 100, &mal_auth),
                hash_shard_account_leaf(&[0x99u8; 32], 500, &[0u8; 32]),
            ];
            let mal_acct = compute_shard_accounts_root(&mal_leaves).unwrap();
            let mal_path = merkle_path_padded(&mal_leaves, 0).unwrap();
            let mal_st = compute_shard_state_root_v4(
                &mal_acct,
                &[0x01u8; 32],
                &[0x02u8; 32],
                &empty_claims,
            );
            let mut mal_tree = FractalSumTree::new();
            mal_tree.update_shard(42, prev_st, s42).unwrap();
            let m_prev = mal_tree
                .finalize_checkpoint(CheckpointSeq(20), 45_100, EmissionEpoch(0))
                .unwrap();
            let m_prev_incl = mal_tree.build_shard_inclusion_proof(42).unwrap();
            mal_tree.update_shard(42, mal_st, s42).unwrap();
            let m_curr = mal_tree
                .finalize_checkpoint(CheckpointSeq(21), 45_132, EmissionEpoch(0))
                .unwrap();
            let m_curr_incl = mal_tree.build_shard_inclusion_proof(42).unwrap();
            let mal_wave_hdr = compute_wave_header_digest(
                42,
                200,
                &prev_st,
                &mal_st,
                &mal_tx,
                &mal_auth,
            );
            let mal_ctx = WatchtowerL1Context {
                expected_global_root: &m_curr.global_root,
                anchored_global_ckpt: &m_curr,
                prev_global_ckpt: Some((&m_prev, &m_prev.global_root)),
                l1_now_secs: 45_140,
                prev_shard_total_bond: None,
                expected_wave_header_digest: Some(&mal_wave_hdr),
            };
            let mal_ch = WatchtowerFraudChallenge::create_signed(
                &assign,
                wt_idx,
                &wt_key,
                21,
                45_132,
                45_138,
                200,
                WatchtowerFaultKind::UnauthorizedDebit {
                    account: victim_addr,
                    claimed_balance: 100,
                    expected_balance: 1_000,
                },
                mal_wave_hdr,
                WatchtowerFaultWitness::UnauthorizedDebit {
                    prev_shard_inclusion_proof: Box::new(m_prev_incl),
                    curr_shard_inclusion_proof: Box::new(m_curr_incl),
                    step_index: 0,
                    step_count: 1,
                    step_merkle_path: Vec::new(),
                    prev_accounts_root: prev_acct_root,
                    prev_outbox_root: [0x01u8; 32],
                    prev_spent_nullifiers_root: [0x02u8; 32],
                    prev_inbound_claims_root: empty_claims,
                    curr_accounts_root: mal_acct,
                    curr_outbox_root: [0x01u8; 32],
                    curr_spent_nullifiers_root: [0x02u8; 32],
                    curr_inbound_claims_root: empty_claims,
                    account_leaf_index: 0,
                    prev_account_count: 2,
                    curr_account_count: 2,
                    prev_auth_digest: [0u8; 32],
                    curr_auth_digest: mal_auth,
                    step_auth_commitment: mal_auth,
                    prev_account_merkle_path: prev_path.clone(),
                    curr_account_merkle_path: mal_path,
                    account_owner_pk: victim_pk.clone(),
                    debit_tx_digest: mal_tx,
                    committed_invalid_sig: malformed_sig,
                },
            )
            .unwrap();
            let wire = mal_ch.to_wire_bytes().unwrap();
            let decoded = WatchtowerFraudChallenge::from_wire_bytes(&wire).unwrap();
            assert_eq!(decoded, mal_ch);
            let order = WatchtowerChallengeVerifier::verify_challenge(
                &assign,
                &auth_registry,
                &mal_ctx,
                &decoded,
            )
            .unwrap();
            assert_eq!(order.shard_id, 42);

            // Missing expected_wave_header_digest MUST fail (C-01).
            let no_wave_ctx = WatchtowerL1Context {
                expected_wave_header_digest: None,
                ..mal_ctx
            };
            assert!(
                WatchtowerChallengeVerifier::verify_challenge(
                    &assign,
                    &auth_registry,
                    &no_wave_ctx,
                    &decoded,
                )
                .is_err()
            );
        }
    }

    #[test]
    fn test_c02_invalid_state_root_blocks_forged_amounts_and_supports_dual_acct_and_multitx() {
        let (_beacon, assign, auth_registry, wt_idx, wt_key) = setup_test_watchtower(550_000, 42);
        let vrnm = VERN_PER_VRNM as u128;
        let s42 = FractalSupplyVectorV3 {
            express: 10_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        let empty_claims = empty_inbound_claims_root();
        let alice_key = make_validator_key(888_001);
        let alice_pk = alice_key.public_key();
        let alice_addr = alice_pk.key_root();
        let bob_addr = [0xBBu8; 32];

        let pre_leaves = vec![
            hash_shard_account_leaf(&alice_addr, 1_000, &[0u8; 32]),
            hash_shard_account_leaf(&bob_addr, 500, &[0u8; 32]),
        ];
        let pre_acct_root = compute_shard_accounts_root(&pre_leaves).unwrap();
        let pre_st = compute_shard_state_root_v4(
            &pre_acct_root,
            &[0x01u8; 32],
            &[0x02u8; 32],
            &empty_claims,
        );

        // Dual-account intra-shard transfer: Alice -> Bob for 300 in a 4-step wave at step_index = 2!
        let tx = ShardDebitTx {
            chain_id: assign.chain_id,
            shard_id: 42,
            sender: alice_addr,
            recipient: bob_addr,
            debit_amount: 300,
            nonce: 7,
            pre_step_state_root: pre_st,
        };
        let tx_digest = tx.digest();
        let tx_sig = alice_key.try_sign_message(&tx_digest).unwrap();
        let tx_auth =
            compute_tx_auth_commitment(tx_sig.validator_id, &tx_digest, &tx_sig.ots_sig_bytes);

        let mid_leaves = vec![
            hash_shard_account_leaf(&alice_addr, 700, &tx_auth),
            hash_shard_account_leaf(&bob_addr, 500, &[0u8; 32]),
        ];
        let post_leaves = vec![
            hash_shard_account_leaf(&alice_addr, 700, &tx_auth),
            hash_shard_account_leaf(&bob_addr, 800, &[0u8; 32]),
        ];
        let post_acct_root = compute_shard_accounts_root(&post_leaves).unwrap();
        let honest_post_st = compute_shard_state_root_v4(
            &post_acct_root,
            &[0x01u8; 32],
            &[0x02u8; 32],
            &empty_claims,
        );
        let recip_witness = RecipientAccountStepWitness {
            recipient_leaf_index: 1,
            recipient_prev_balance: 500,
            recipient_prev_auth_digest: [0u8; 32],
            recipient_mid_merkle_path: merkle_path_padded(&mid_leaves, 1).unwrap(),
        };

        // 1. HONEST multi-tx dual-account checkpoint: attacker tries to forge debit_amount = 301
        //    OR frame honest step 2 -> MUST BE REJECTED!
        let ckpt_prev_st = [0x10u8; 32];
        let ckpt_curr_st = [0x20u8; 32];
        let honest_step_leaves = vec![
            hash_execution_step_leaf(0, &ckpt_prev_st, &[0x11u8; 32], &[0xA0u8; 32], &[0x00u8; 32]),
            hash_execution_step_leaf(1, &[0x11u8; 32], &pre_st, &[0xA1u8; 32], &[0x01u8; 32]),
            hash_execution_step_leaf(2, &pre_st, &honest_post_st, &tx_digest, &tx_auth),
            hash_execution_step_leaf(3, &honest_post_st, &ckpt_curr_st, &[0xA3u8; 32], &[0x03u8; 32]),
        ];
        let honest_steps_root = merkle_root_padded(&honest_step_leaves).unwrap();
        let honest_step2_path = merkle_path_padded(&honest_step_leaves, 2).unwrap();
        let honest_wave_hdr = compute_wave_header_digest_v4(
            42,
            500,
            &ckpt_prev_st,
            &ckpt_curr_st,
            4,
            &honest_steps_root,
        );
        let mut htree = FractalSumTree::new();
        htree.update_shard(42, ckpt_prev_st, s42).unwrap();
        let h_prev = htree
            .finalize_checkpoint(CheckpointSeq(10), 45_000, EmissionEpoch(0))
            .unwrap();
        let h_prev_incl = htree.build_shard_inclusion_proof(42).unwrap();
        htree.update_shard(42, ckpt_curr_st, s42).unwrap();
        let h_curr = htree
            .finalize_checkpoint(CheckpointSeq(11), 45_032, EmissionEpoch(0))
            .unwrap();
        let h_curr_incl = htree.build_shard_inclusion_proof(42).unwrap();
        let h_ctx = WatchtowerL1Context {
            expected_global_root: &h_curr.global_root,
            anchored_global_ckpt: &h_curr,
            prev_global_ckpt: Some((&h_prev, &h_prev.global_root)),
            l1_now_secs: 45_040,
            prev_shard_total_bond: None,
            expected_wave_header_digest: Some(&honest_wave_hdr),
        };

        // Attacker tries to spoof debit_amount = 301 on the honest dual-account tx!
        let mut spoofed_tx = tx;
        spoofed_tx.debit_amount = 301;
        let spoof_ch = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            &wt_key,
            11,
            45_032,
            45_038,
            500,
            WatchtowerFaultKind::InvalidStateRoot {
                committed_state_root: honest_post_st,
                reexecuted_state_root: [0xEEu8; 32],
            },
            honest_wave_hdr,
            WatchtowerFaultWitness::InvalidStateRoot {
                prev_shard_inclusion_proof: Box::new(h_prev_incl.clone()),
                curr_shard_inclusion_proof: Box::new(h_curr_incl.clone()),
                step_index: 2,
                step_count: 4,
                step_merkle_path: honest_step2_path,
                step_auth_commitment: tx_auth,
                pre_accounts_root: pre_acct_root,
                pre_outbox_root: [0x01u8; 32],
                pre_spent_nullifiers_root: [0x02u8; 32],
                pre_inbound_claims_root: empty_claims,
                claimed_post_step_state_root: honest_post_st,
                account_leaf_index: 0,
                account_count: 2,
                prev_balance: 1_000,
                prev_auth_digest: [0u8; 32],
                prev_account_merkle_path: merkle_path_padded(&pre_leaves, 0).unwrap(),
                tx: spoofed_tx,
                recipient_witness: Some(recip_witness.clone()),
                valid_tx_sig: tx_sig.clone(),
                account_owner_pk: alice_pk.clone(),
            },
        )
        .unwrap();
        assert!(matches!(
            WatchtowerChallengeVerifier::verify_challenge(&assign, &auth_registry, &h_ctx, &spoof_ch),
            Err(HyperscaleBeaconError::InvalidFaultWitness(_))
        ));

        // 2. ROGUE multi-tx dual-account checkpoint: step 2 commits bogus post-step root [0xFA; 32]!
        let bad_post_st = [0xFAu8; 32];
        let bad_step_leaves = vec![
            hash_execution_step_leaf(0, &ckpt_prev_st, &[0x11u8; 32], &[0xA0u8; 32], &[0x00u8; 32]),
            hash_execution_step_leaf(1, &[0x11u8; 32], &pre_st, &[0xA1u8; 32], &[0x01u8; 32]),
            hash_execution_step_leaf(2, &pre_st, &bad_post_st, &tx_digest, &tx_auth),
            hash_execution_step_leaf(3, &bad_post_st, &ckpt_curr_st, &[0xA3u8; 32], &[0x03u8; 32]),
        ];
        let bad_steps_root = merkle_root_padded(&bad_step_leaves).unwrap();
        let bad_step2_path = merkle_path_padded(&bad_step_leaves, 2).unwrap();
        let bad_wave_hdr = compute_wave_header_digest_v4(
            42,
            500,
            &ckpt_prev_st,
            &ckpt_curr_st,
            4,
            &bad_steps_root,
        );
        let bad_ctx = WatchtowerL1Context {
            expected_wave_header_digest: Some(&bad_wave_hdr),
            ..h_ctx
        };
        let bad_ch = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            &wt_key,
            11,
            45_032,
            45_038,
            500,
            WatchtowerFaultKind::InvalidStateRoot {
                committed_state_root: bad_post_st,
                reexecuted_state_root: honest_post_st,
            },
            bad_wave_hdr,
            WatchtowerFaultWitness::InvalidStateRoot {
                prev_shard_inclusion_proof: Box::new(h_prev_incl),
                curr_shard_inclusion_proof: Box::new(h_curr_incl),
                step_index: 2,
                step_count: 4,
                step_merkle_path: bad_step2_path,
                step_auth_commitment: tx_auth,
                pre_accounts_root: pre_acct_root,
                pre_outbox_root: [0x01u8; 32],
                pre_spent_nullifiers_root: [0x02u8; 32],
                pre_inbound_claims_root: empty_claims,
                claimed_post_step_state_root: bad_post_st,
                account_leaf_index: 0,
                account_count: 2,
                prev_balance: 1_000,
                prev_auth_digest: [0u8; 32],
                prev_account_merkle_path: merkle_path_padded(&pre_leaves, 0).unwrap(),
                tx,
                recipient_witness: Some(recip_witness),
                valid_tx_sig: tx_sig,
                account_owner_pk: alice_pk,
            },
        )
        .unwrap();
        let wire = bad_ch.to_wire_bytes().unwrap();
        assert!(wire.len() < 8_192 && wire.len() <= MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES);
        let decoded = WatchtowerFraudChallenge::from_wire_bytes(&wire).unwrap();
        assert_eq!(decoded, bad_ch);
        let freeze =
            WatchtowerChallengeVerifier::verify_challenge(&assign, &auth_registry, &bad_ctx, &decoded)
                .unwrap();
        assert_eq!(freeze.shard_id, 42);
    }

    #[test]
    fn test_c03_unified_v4_state_root_and_forged_cum_in_merkle_large_batch() {
        use crate::hyperscale_das::{
            ShardTurnstileState, TeleportOutboxInclusionProof, TeleportOutboxRecord,
            compute_inbound_claims_sum_root,
        };

        let (_beacon, assign, auth_registry, wt_idx, wt_key) = setup_test_watchtower(600_000, 42);
        let vrnm = VERN_PER_VRNM as u128;

        // 1. Real ShardTurnstileState on Shard 42 with 1,000 inbound claims (>> 64 legacy cap!)
        //    proves unified 4-component shard_state_root satisfies BOTH DestinationNonClaimProof
        //    AND WatchtowerChallengeVerifier::ForgedCumInMerkle simultaneously!
        let s42_prev = FractalSupplyVectorV3 {
            express: 10_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        let s0_out = FractalSupplyVectorV3 {
            express: 5_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 5_000 * vrnm,
            cum_in: 0,
            cum_refunded: 0,
        };
        let mut s42_ts =
            ShardTurnstileState::new(42, CheckpointSeq(1), s42_prev, 500 * vrnm, 2_048).unwrap();
        let s0_ts =
            ShardTurnstileState::new(0, CheckpointSeq(1), s0_out, 500 * vrnm, 2_048).unwrap();

        let s0_rec = TeleportOutboxRecord {
            src_shard_id: 0,
            dst_shard_id: 42,
            src_checkpoint_seq: CheckpointSeq(1),
            src_timestamp_secs: 45_000,
            outbox_index: 0,
            sender: [0x01u8; 32],
            recipient: [0x42u8; 32],
            amount: 1 * vrnm,
        };
        let s0_outbox_root = TeleportOutboxRecord::compute_outbox_root(&[s0_rec]).unwrap();
        let s42_outbox_root = TeleportOutboxRecord::compute_outbox_root(&[]).unwrap();

        let mut tree = FractalSumTree::new();
        tree.update_shard(
            0,
            s0_ts
                .compute_state_root(&[0x00u8; 32], &s0_outbox_root)
                .unwrap(),
            s0_out,
        )
        .unwrap();
        tree.update_shard(
            42,
            s42_ts
                .compute_state_root(&[0x42u8; 32], &s42_outbox_root)
                .unwrap(),
            s42_prev,
        )
        .unwrap();
        let ckpt1 = tree
            .finalize_checkpoint(CheckpointSeq(1), 45_000, EmissionEpoch(0))
            .unwrap();
        let s0_incl = tree.build_shard_inclusion_proof(0).unwrap();
        let outbox_proof = TeleportOutboxInclusionProof::build(
            &[s0_rec],
            0,
            [0x00u8; 32],
            s0_ts.spent_nullifiers_root().unwrap(),
            s0_ts.inbound_claims_root(),
            s0_incl,
        )
        .unwrap();
        let ckpt2 = tree
            .finalize_checkpoint(CheckpointSeq(2), 45_064, EmissionEpoch(0))
            .unwrap();
        let s42_prev_incl = tree.build_shard_inclusion_proof(42).unwrap();

        // Shard 42 claims s0_rec[0] legitimately (populates spent_nullifiers), then has 1,000 total
        // inbound claims summing to 1,000 VRNM, yet rogue committee forges cum_in = 2,500 VRNM!
        s42_ts
            .claim_matured_teleport(
                &outbox_proof,
                &ckpt1,
                &ckpt1.global_root,
                &ckpt2,
                &s42_prev_incl,
                &ckpt2.global_root,
                45_064,
            )
            .unwrap();
        for idx in 1..1_000u64 {
            s42_ts.inbound_claims_this_ckpt.push(InboundClaimLeaf {
                src_shard_id: 0,
                src_checkpoint_seq: 1,
                outbox_index: idx,
                amount: 1 * vrnm,
            });
        }
        assert_eq!(s42_ts.inbound_claims_this_ckpt.len(), 1_000);
        let unified_s42_root = s42_ts
            .compute_state_root(&[0x42u8; 32], &s42_outbox_root)
            .unwrap();
        let s42_forged = FractalSupplyVectorV3 {
            express: 12_500 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 0,
            cum_in: 2_500 * vrnm, // Forged! True sum of 1,000 claims is 1,000 VRNM!
            cum_refunded: 0,
        };
        tree.update_shard(42, unified_s42_root, s42_forged).unwrap();
        let ckpt3 = tree
            .finalize_checkpoint(CheckpointSeq(3), 45_520, EmissionEpoch(0))
            .unwrap();
        let s42_curr_incl = tree.build_shard_inclusion_proof(42).unwrap();

        // (a) SAME unified_s42_root verifies DestinationNonClaimProof for unclaimed shard 7!
        let nc = s42_ts
            .build_non_claim_proof(
                7,
                CheckpointSeq(1),
                0,
                [0x42u8; 32],
                s42_outbox_root,
                s42_curr_incl.clone(),
            )
            .unwrap();
        nc.verify(42, 7, CheckpointSeq(1), 0, &ckpt3, &ckpt3.global_root)
            .unwrap();

        // (b) SAME unified_s42_root verifies O(log N) ForgedCumInMerkle for 1,000 claims in < 5 KB!
        let (sum_proof, verified_cum_in) = InboundClaimsSumFraudWitness::build_from_claims(
            0,
            2_500 * vrnm,
            &s42_ts.inbound_claims_this_ckpt,
        )
        .unwrap();
        assert_eq!(verified_cum_in, 1_000 * vrnm);

        let ctx3 = WatchtowerL1Context {
            expected_global_root: &ckpt3.global_root,
            anchored_global_ckpt: &ckpt3,
            prev_global_ckpt: Some((&ckpt2, &ckpt2.global_root)),
            l1_now_secs: 45_540,
            prev_shard_total_bond: Some(500 * vrnm),
            expected_wave_header_digest: None,
        };
        let merkle_ch = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            &wt_key,
            3,
            45_520,
            45_535,
            900,
            WatchtowerFaultKind::ForgedCumIn {
                claimed_cum_in: 2_500 * vrnm,
                verified_cum_in,
            },
            [0xAAu8; 32],
            WatchtowerFaultWitness::ForgedCumInMerkle {
                curr_shard_inclusion_proof: Box::new(s42_curr_incl),
                prev_shard_inclusion_proof: Some(Box::new(s42_prev_incl)),
                accounts_root: [0x42u8; 32],
                outbox_root: s42_outbox_root,
                spent_nullifiers_root: s42_ts.spent_nullifiers_root().unwrap(),
                inbound_claims_proof: sum_proof,
            },
        )
        .unwrap();
        let wire = merkle_ch.to_wire_bytes().unwrap();
        assert!(wire.len() < 5_000 && wire.len() <= MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES);
        let decoded = WatchtowerFraudChallenge::from_wire_bytes(&wire).unwrap();
        assert_eq!(decoded, merkle_ch);
        let order =
            WatchtowerChallengeVerifier::verify_challenge(&assign, &auth_registry, &ctx3, &decoded)
                .unwrap();
        assert_eq!(order.shard_id, 42);

        // (c) Forged internal sum-tree node (rogue shard lies about parent.sum so root.sum == forged cum_in):
        let claim_left = InboundClaimLeaf {
            src_shard_id: 0,
            src_checkpoint_seq: 1,
            outbox_index: 0,
            amount: 100 * vrnm,
        };
        let claim_right = InboundClaimLeaf {
            src_shard_id: 0,
            src_checkpoint_seq: 1,
            outbox_index: 1,
            amount: 200 * vrnm,
        };
        let left = InboundClaimSumNode {
            hash: hash_inbound_sum_leaf(0, &claim_left),
            sum: 100 * vrnm,
            count: 1,
            height: 0,
        };
        let right = InboundClaimSumNode {
            hash: hash_inbound_sum_leaf(1, &claim_right),
            sum: 200 * vrnm,
            count: 1,
            height: 0,
        };
        let forged_parent = InboundClaimSumNode {
            hash: hash_inbound_sum_internal(&left, &right),
            sum: 999 * vrnm, // Lied! True sum is 300 VRNM!
            count: 2,
            height: 1,
        };
        let forged_claims_root = hash_inbound_sum_root(&forged_parent);
        assert_ne!(
            forged_claims_root,
            compute_inbound_claims_sum_root(&[claim_left, claim_right])
        );
        let bad_tree_state = compute_shard_state_root_v4(
            &[0x42u8; 32],
            &s42_outbox_root,
            &s42_ts.spent_nullifiers_root().unwrap(),
            &forged_claims_root,
        );
        let mut t2 = FractalSumTree::new();
        t2.update_shard(0, [0x01u8; 32], s0_out).unwrap();
        t2.update_shard(42, [0x42u8; 32], s42_prev).unwrap();
        let p_ckpt = t2
            .finalize_checkpoint(CheckpointSeq(10), 45_600, EmissionEpoch(0))
            .unwrap();
        let p_incl = t2.build_shard_inclusion_proof(42).unwrap();
        let s42_lied = FractalSupplyVectorV3 {
            express: 10_999 * vrnm,
            cum_in: 999 * vrnm,
            ..s42_prev
        };
        t2.update_shard(42, bad_tree_state, s42_lied).unwrap();
        let c_ckpt = t2
            .finalize_checkpoint(CheckpointSeq(11), 45_632, EmissionEpoch(0))
            .unwrap();
        let c_incl = t2.build_shard_inclusion_proof(42).unwrap();
        let internal_ch = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            &wt_key,
            11,
            45_632,
            45_640,
            901,
            WatchtowerFaultKind::ForgedCumIn {
                claimed_cum_in: 999 * vrnm,
                verified_cum_in: 300 * vrnm,
            },
            [0xBBu8; 32],
            WatchtowerFaultWitness::ForgedCumInMerkle {
                curr_shard_inclusion_proof: Box::new(c_incl),
                prev_shard_inclusion_proof: Some(Box::new(p_incl)),
                accounts_root: [0x42u8; 32],
                outbox_root: s42_outbox_root,
                spent_nullifiers_root: s42_ts.spent_nullifiers_root().unwrap(),
                inbound_claims_proof: InboundClaimsSumFraudWitness::InternalNodeViolation {
                    claimed_parent: forged_parent,
                    left,
                    right,
                    path: Vec::new(),
                },
            },
        )
        .unwrap();
        let ctx_int = WatchtowerL1Context {
            expected_global_root: &c_ckpt.global_root,
            anchored_global_ckpt: &c_ckpt,
            prev_global_ckpt: Some((&p_ckpt, &p_ckpt.global_root)),
            l1_now_secs: 45_645,
            prev_shard_total_bond: Some(500 * vrnm),
            expected_wave_header_digest: None,
        };
        WatchtowerChallengeVerifier::verify_challenge(
            &assign,
            &auth_registry,
            &ctx_int,
            &internal_ch,
        )
        .unwrap();
    }

    #[test]
    fn test_h01_beacon_cross_subcommittee_slash_omission_reject_and_vss_recovery() {
        // Part A: Cross-subcommittee slashing & incomplete accusation rejection in abort_and_retry.
        let (sks, pks) = make_10x256_keys(700_000);
        let mut cluster = HyperscaleBeaconCluster::new(1, RotationEpoch(15), pks).unwrap();
        run_commit_phase_all_10(&mut cluster, &sks, BEACON_THRESHOLD_T, 123, 30_000);

        // Sub-committee 3 has dealer 85 withhold; sub-committee 7 has dealers 84, 85 withhold.
        for c in 0..10u8 {
            if c == 3 {
                run_reveals_for_subcommittee(&mut cluster, &sks, 3, BEACON_THRESHOLD_T - 1, 123);
            } else if c == 7 {
                run_reveals_for_subcommittee(&mut cluster, &sks, 7, BEACON_THRESHOLD_T - 2, 123);
            } else {
                run_reveals_for_subcommittee(&mut cluster, &sks, c, BEACON_THRESHOLD_T, 123);
                let f = cluster.expected_subcommittee_field_output(c).unwrap().unwrap();
                let out = sign_subcommittee_output(&cluster, &sks, c, f, BEACON_BFT_QUORUM);
                cluster.submit_subcommittee_output(out).unwrap();
            }
        }

        let make_cert = |cl: &HyperscaleBeaconCluster, accused: Vec<u16>| {
            let msg = compute_abort_cert_signing_message(
                cl.chain_id(),
                cl.rotation_epoch(),
                cl.retry_nonce(),
                7,
                cl.reveal_deadline_secs(),
                &accused,
            );
            let mut signer_indices = Vec::with_capacity(BEACON_BFT_QUORUM);
            let mut signatures = Vec::with_capacity(BEACON_BFT_QUORUM);
            for i in 0..BEACON_BFT_QUORUM {
                signer_indices.push(i as u16);
                signatures.push(sks[7][i].try_sign_message(&msg).unwrap());
            }
            BeaconAbortCertificate {
                chain_id: cl.chain_id(),
                rotation_epoch: cl.rotation_epoch(),
                retry_nonce: cl.retry_nonce(),
                subcommittee_id: 7,
                reveal_deadline_secs: cl.reveal_deadline_secs(),
                accused_non_revealers: accused,
                signer_indices,
                signatures,
            }
        };

        // Omitting dealer 85 from sub-committee 7's abort cert MUST fail (H-01)!
        let partial_cert = make_cert(&cluster, vec![84]);
        assert!(matches!(
            cluster.abort_and_retry(&partial_cert, 30_000),
            Err(HyperscaleBeaconError::InvalidAbortReport(_))
        ));

        // R16-HIGH-10: Full accusation [84, 85] for sub-committee 7 succeeds and slashes ONLY
        // sub-committee 7's certified non-revealers (NEVER uncertified local-state dealers in
        // sub-committee 3!).
        let full_cert = make_cert(&cluster, vec![84, 85]);
        let receipt = cluster.abort_and_retry(&full_cert, 30_000).unwrap();
        assert_eq!(receipt.slashed_offenders.len(), 2);
        assert!(cluster.is_member_slashed(7, 84));
        assert!(cluster.is_member_slashed(7, 85));
        assert!(!cluster.is_member_slashed(3, 85));

        // Slashed dealer (7, 85) is permanently banned on retry_nonce = 1!
        let banned_c7 = SignedDealerCommitment::sign(
            1,
            RotationEpoch(15),
            1,
            7,
            85,
            [0x99u8; 32],
            &sks[7][85],
        )
        .unwrap();
        assert_eq!(
            cluster.submit_dealer_commitment(banned_c7),
            Err(HyperscaleBeaconError::DealerSlashed {
                subcommittee_id: 7,
                member_index: 85,
            })
        );

        // Part B: Genuine t-of-N (86-of-256) Shamir IT-VSS recovery eliminates selective-abort bias!
        let (vss_sks, vss_pks) = make_10x256_keys(800_000);
        let mut vss_cluster =
            HyperscaleBeaconCluster::new(1, RotationEpoch(20), vss_pks).unwrap();
        let mut withheld_deal: Option<VssDealerDealOutput> = None;
        let mut withheld_true_secret = PublicField::ZERO;

        for c in 0..BEACON_SUBCOMMITTEES_K {
            for m in 0..BEACON_THRESHOLD_T {
                let (secret, blinding) = dealer_secret_and_blinding(c as u8, m, 777);
                if c == 9 && m == BEACON_THRESHOLD_T - 1 {
                    let deal = VssDealerDealOutput::deal(
                        1,
                        RotationEpoch(20),
                        0,
                        9,
                        m as u16,
                        secret,
                        &blinding,
                        &[0x42u8; 32],
                        &vss_sks[9][m],
                    )
                    .unwrap();
                    vss_cluster
                        .submit_dealer_vss_commitment(deal.signed_commitment.clone())
                        .unwrap();
                    withheld_true_secret = secret;
                    withheld_deal = Some(deal);
                } else {
                    let commit = compute_dealer_commitment(
                        1,
                        RotationEpoch(20),
                        0,
                        c as u8,
                        &vss_sks[c][m].public_commitment,
                        secret,
                        &blinding,
                    );
                    let signed = SignedDealerCommitment::sign(
                        1,
                        RotationEpoch(20),
                        0,
                        c as u8,
                        m as u16,
                        commit,
                        &vss_sks[c][m],
                    )
                    .unwrap();
                    vss_cluster.submit_dealer_commitment(signed).unwrap();
                }
            }
        }
        vss_cluster.open_reveal_phase(40_000).unwrap();

        // Finalize sub-committees 0..9 normally; in sub-committee 9, dealer 85 WITHHOLDS its reveal!
        for c in 0..9u8 {
            run_reveals_for_subcommittee(&mut vss_cluster, &vss_sks, c, BEACON_THRESHOLD_T, 777);
            let f = vss_cluster.expected_subcommittee_field_output(c).unwrap().unwrap();
            let out = sign_subcommittee_output(&vss_cluster, &vss_sks, c, f, BEACON_BFT_QUORUM);
            vss_cluster.submit_subcommittee_output(out).unwrap();
        }
        run_reveals_for_subcommittee(&mut vss_cluster, &vss_sks, 9, BEACON_THRESHOLD_T - 1, 777);
        assert!(vss_cluster.expected_subcommittee_field_output(9).unwrap().is_none());

        // R15-CRIT-01: Premature recovery BEFORE reveal_deadline_secs (39_999 < 40_000) MUST fail
        // without slashing the dealer!
        let deal = withheld_deal.unwrap();
        let dealer_idx = (BEACON_THRESHOLD_T - 1) as u16;
        let early_share = SignedDealerRecoveryShare::sign(
            1,
            RotationEpoch(20),
            0,
            9,
            dealer_idx,
            &deal.shares[0],
            &vss_sks[9][0],
        )
        .unwrap();
        assert_eq!(
            vss_cluster.submit_recovery_share(early_share, 39_999),
            Err(HyperscaleBeaconError::RevealDeadlineNotReached {
                now: 39_999,
                deadline: 40_000,
            })
        );
        assert!(!vss_cluster.is_member_slashed(9, dealer_idx));

        // 171 honest holders (BEACON_BFT_QUORUM = 2f + 1 = f + t) submit Merkle-verified Shamir
        // shares post-deadline, guaranteeing Reed-Solomon uniqueness (2*171 - 256 = 86 = t) and
        // Phase-1 commitment binding!
        for h in 80..(80 + BEACON_BFT_QUORUM) {
            let rec_share = SignedDealerRecoveryShare::sign(
                1,
                RotationEpoch(20),
                0,
                9,
                dealer_idx,
                &deal.shares[h],
                &vss_sks[9][h],
            )
            .unwrap();
            let res = vss_cluster.submit_recovery_share(rec_share, 40_000).unwrap();
            if h + 1 >= 80 + BEACON_BFT_QUORUM {
                assert_eq!(res, Some(withheld_true_secret));
            } else {
                assert_eq!(res, None);
            }
        }
        // Withholding dealer (9, 85) was slashed for forcing threshold recovery, yet sub-committee 9
        // finalizes WITHOUT aborting and with ZERO selective-abort bias!
        assert!(vss_cluster.is_member_slashed(9, dealer_idx));
        let f9 = vss_cluster.expected_subcommittee_field_output(9).unwrap().unwrap();
        // Build quorum output from unslashed members (skipping slashed dealer 85).
        let digest9 = compute_subcommittee_output_digest(1, RotationEpoch(20), 0, 9, f9);
        let mut s_idxs = Vec::with_capacity(BEACON_BFT_QUORUM);
        let mut s_sigs = Vec::with_capacity(BEACON_BFT_QUORUM);
        for i in 0..BEACON_SUBCOMMITTEE_SIZE {
            if s_idxs.len() == BEACON_BFT_QUORUM {
                break;
            }
            if vss_cluster.is_member_slashed(9, i as u16) {
                continue;
            }
            let msg = compute_subcommittee_vote_signing_message(
                1,
                RotationEpoch(20),
                0,
                9,
                i as u16,
                &vss_sks[9][i].public_commitment,
                &digest9,
            );
            s_idxs.push(i as u16);
            s_sigs.push(vss_sks[9][i].try_sign_message(&msg).unwrap());
        }
        vss_cluster
            .submit_subcommittee_output(SubCommitteeBeaconOutput {
                chain_id: 1,
                rotation_epoch: RotationEpoch(20),
                retry_nonce: 0,
                subcommittee_id: 9,
                field_output: f9,
                output_digest: digest9,
                signer_indices: s_idxs,
                vote_signatures: s_sigs,
            })
            .unwrap();
        let beacon = vss_cluster.finalize_round().unwrap();
        assert_eq!(beacon.retry_nonce, 0);
        assert_eq!(beacon.finalized_subcommittees, 10);

        // Also verify H-04 FinalizedHyperscaleBeacon::verify_liveness_glass_break integration!
        use crate::hyperscale_das::{
            ROTATION_EPOCH_SECS, derive_reconstitution_binding, non_downgradable_quorum,
        };
        let mut gb_tree = FractalSumTree::new();
        gb_tree.freeze_shard(7).unwrap();
        let gb_ckpt = gb_tree
            .finalize_checkpoint(
                CheckpointSeq(1),
                19 * ROTATION_EPOCH_SECS + 50,
                EmissionEpoch(0),
            )
            .unwrap();
        let gb_incl = gb_tree.build_shard_inclusion_proof(7).unwrap();
        let gb_binding = derive_reconstitution_binding(
            &beacon.beacon_seed,
            RotationEpoch(20),
            7,
            &gb_ckpt.global_root,
            &gb_incl.shard_state_root,
        );
        let gb_proof = LivenessGlassBreakProof {
            stalled_shard_id: 7,
            anchored_global_ckpt: gb_ckpt,
            shard_inclusion_proof: gb_incl,
            stalled_rotation_epoch: RotationEpoch(19),
            reconstitution_rotation_epoch: RotationEpoch(20),
            committee_size: 384,
            quorum_size: non_downgradable_quorum(384),
            beacon_randomness: beacon.beacon_seed,
            new_committee_binding: gb_binding,
        };
        beacon
            .verify_liveness_glass_break(&gb_proof, 384, &gb_ckpt.global_root)
            .unwrap();
    }

    #[test]
    fn test_h03_turnstile_cap_bypass_catches_cum_out_regression() {
        let (_beacon, assign, auth_registry, wt_idx, wt_key) = setup_test_watchtower(900_000, 42);
        let vrnm = VERN_PER_VRNM as u128;

        // Build two separate trees so we can simulate a rogue shard checkpoint that regresses
        // cum_out from 500 VRNM down to 100 VRNM across contiguous checkpoints C=10 -> C=11.
        let prev_sup = FractalSupplyVectorV3 {
            express: 9_500 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 500 * vrnm,
            cum_in: 0,
            cum_refunded: 0,
        };
        let curr_regressed_sup = FractalSupplyVectorV3 {
            express: 9_900 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 100 * vrnm, // Regressed from 500 -> 100 VRNM!
            cum_in: 0,
            cum_refunded: 0,
        };
        let mut t_prev = FractalSumTree::new();
        t_prev.update_shard(42, [0x42u8; 32], prev_sup).unwrap();
        let ckpt_prev = t_prev
            .finalize_checkpoint(CheckpointSeq(10), 45_000, EmissionEpoch(0))
            .unwrap();
        let incl_prev = t_prev.build_shard_inclusion_proof(42).unwrap();

        let mut t_curr = FractalSumTree::new();
        t_curr
            .update_shard(42, [0x43u8; 32], curr_regressed_sup)
            .unwrap();
        let ckpt_curr = t_curr
            .finalize_checkpoint(CheckpointSeq(11), 45_032, EmissionEpoch(0))
            .unwrap();
        let incl_curr = t_curr.build_shard_inclusion_proof(42).unwrap();

        let cap = compute_expected_turnstile_cap(prev_sup.express, prev_sup.shielded, 500 * vrnm)
            .unwrap();
        let ctx = WatchtowerL1Context {
            expected_global_root: &ckpt_curr.global_root,
            anchored_global_ckpt: &ckpt_curr,
            prev_global_ckpt: Some((&ckpt_prev, &ckpt_prev.global_root)),
            l1_now_secs: 45_045,
            prev_shard_total_bond: Some(500 * vrnm),
            expected_wave_header_digest: None,
        };
        let ch = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            &wt_key,
            11,
            45_032,
            45_040,
            1234,
            WatchtowerFaultKind::TurnstileCapBypass {
                prev_cum_out: 500 * vrnm,
                next_cum_out: 100 * vrnm,
                max_gross_cap: cap,
            },
            [0x11u8; 32],
            WatchtowerFaultWitness::TurnstileCapBypass {
                prev_shard_inclusion_proof: Box::new(incl_prev),
                curr_shard_inclusion_proof: Box::new(incl_curr),
            },
        )
        .unwrap();
        let order =
            WatchtowerChallengeVerifier::verify_challenge(&assign, &auth_registry, &ctx, &ch)
                .unwrap();
        assert_eq!(order.shard_id, 42);
    }

    #[test]
    fn test_r15_crit01_vss_degree_binding_uniqueness_and_no_state_poisoning() {
        let (sks, pks) = make_10x256_keys(950_000);
        let mut cluster = HyperscaleBeaconCluster::new(1, RotationEpoch(25), pks).unwrap();
        let dealer_idx = 0u16;

        // Malicious dealer 0 commits:
        // Case A: valid degree-85 polynomial for secret_B, but Phase-1 commitment is for secret_A != secret_B!
        let (secret_a, blinding_a) = dealer_secret_and_blinding(0, 0, 111);
        let (secret_b, blinding_b) = dealer_secret_and_blinding(0, 0, 222);
        assert_ne!(secret_a, secret_b);
        let deal_b = VssDealerDealOutput::deal(
            1,
            RotationEpoch(25),
            0,
            0,
            dealer_idx,
            secret_b,
            &blinding_b,
            &[0x77u8; 32],
            &sks[0][0],
        )
        .unwrap();
        let commit_a = compute_dealer_commitment(
            1,
            RotationEpoch(25),
            0,
            0,
            &sks[0][0].public_commitment,
            secret_a,
            &blinding_a,
        );
        let mismatched_sign_msg = compute_vss_commitment_signing_message(
            1,
            RotationEpoch(25),
            0,
            0,
            dealer_idx,
            &sks[0][0].public_commitment,
            &commit_a,
            &deal_b.signed_commitment.vss_shares_root,
        );
        let mismatched_vss = SignedDealerVssCommitment {
            chain_id: 1,
            rotation_epoch: RotationEpoch(25),
            retry_nonce: 0,
            subcommittee_id: 0,
            member_index: dealer_idx,
            commitment: commit_a,
            vss_shares_root: deal_b.signed_commitment.vss_shares_root,
            signature: sks[0][0].try_sign_message(&mismatched_sign_msg).unwrap(),
        };
        cluster.submit_dealer_vss_commitment(mismatched_vss).unwrap();

        // Malicious dealer 1 commits 256 arbitrary non-degree-85 leaves!
        let mut bad_leaves = Vec::with_capacity(BEACON_SUBCOMMITTEE_SIZE);
        let mut bad_shares = Vec::with_capacity(BEACON_SUBCOMMITTEE_SIZE);
        for h in 0..BEACON_SUBCOMMITTEE_SIZE {
            let sv = PublicField::from_u64(((h as u64) * (h as u64) + 12345) ^ (if h == 86 { 999_999 } else { 0 }));
            let bs = [PublicField::from_u64(1), PublicField::from_u64(2), PublicField::from_u64(3)];
            let sb = [h as u8; 32];
            bad_leaves.push(compute_vss_share_leaf(
                1,
                RotationEpoch(25),
                0,
                0,
                1,
                h as u16,
                sv,
                &bs,
                &sb,
            ));
            bad_shares.push((sv, bs, sb));
        }
        let bad_root = merkle_root_padded(&bad_leaves).unwrap();
        let mut bad_vss_shares = Vec::with_capacity(BEACON_SUBCOMMITTEE_SIZE);
        for h in 0..BEACON_SUBCOMMITTEE_SIZE {
            bad_vss_shares.push(DealerVssShare {
                holder_index: h as u16,
                share_value: bad_shares[h].0,
                blinding_shares: bad_shares[h].1,
                share_blinding: bad_shares[h].2,
                share_merkle_path: merkle_path_padded(&bad_leaves, h).unwrap(),
            });
        }
        let (s1, b1) = dealer_secret_and_blinding(0, 1, 333);
        let c1 = compute_dealer_commitment(
            1,
            RotationEpoch(25),
            0,
            0,
            &sks[0][1].public_commitment,
            s1,
            &b1,
        );
        let bad_sign_msg = compute_vss_commitment_signing_message(
            1,
            RotationEpoch(25),
            0,
            0,
            1,
            &sks[0][1].public_commitment,
            &c1,
            &bad_root,
        );
        cluster
            .submit_dealer_vss_commitment(SignedDealerVssCommitment {
                chain_id: 1,
                rotation_epoch: RotationEpoch(25),
                retry_nonce: 0,
                subcommittee_id: 0,
                member_index: 1,
                commitment: c1,
                vss_shares_root: bad_root,
                signature: sks[0][1].try_sign_message(&bad_sign_msg).unwrap(),
            })
            .unwrap();

        // Fill remaining commitments so RevealPhase opens cleanly.
        for c in 0..BEACON_SUBCOMMITTEES_K {
            let start_m = if c == 0 { 2 } else { 0 };
            for m in start_m..BEACON_THRESHOLD_T {
                let (secret, blinding) = dealer_secret_and_blinding(c as u8, m, 444);
                let commit = compute_dealer_commitment(
                    1,
                    RotationEpoch(25),
                    0,
                    c as u8,
                    &sks[c][m].public_commitment,
                    secret,
                    &blinding,
                );
                let signed = SignedDealerCommitment::sign(
                    1,
                    RotationEpoch(25),
                    0,
                    c as u8,
                    m as u16,
                    commit,
                    &sks[c][m],
                )
                .unwrap();
                cluster.submit_dealer_commitment(signed).unwrap();
            }
        }
        cluster.open_reveal_phase(50_000).unwrap();

        // 1. Dealer 0 (P(0) != commitment): first 170 shares collect, 171st share MUST reject with
        //    InvalidVssShare WITHOUT populating dealer_reveals or poisoning shares_map!
        for h in 0..(BEACON_BFT_QUORUM - 1) {
            let rs = SignedDealerRecoveryShare::sign(
                1,
                RotationEpoch(25),
                0,
                0,
                0,
                &deal_b.shares[h],
                &sks[0][h],
            )
            .unwrap();
            assert_eq!(cluster.submit_recovery_share(rs, 50_000).unwrap(), None);
        }
        let rs_171 = SignedDealerRecoveryShare::sign(
            1,
            RotationEpoch(25),
            0,
            0,
            0,
            &deal_b.shares[BEACON_BFT_QUORUM - 1],
            &sks[0][BEACON_BFT_QUORUM - 1],
        )
        .unwrap();
        assert!(matches!(
            cluster.submit_recovery_share(rs_171, 50_000),
            Err(HyperscaleBeaconError::InvalidVssShare {
                subcommittee_id: 0,
                dealer_index: 0,
                ..
            })
        ));
        assert!(cluster.dealer_reveals[0][0].is_none());
        assert_eq!(cluster.dealer_recovery_shares[0][0].len(), BEACON_BFT_QUORUM - 1);

        // 2. R16-CRIT-08: Dealer 1 has 1 poisoned leaf (index 86) among 256 Merkle-authenticated
        //    shares (the remaining 255 lie on a degree-2 quadratic). Under Berlekamp-Welch
        //    decoding, share 86 is stored without wedging recovery, and once >= 171 honest inlier
        //    shares arrive, the poisoned leaf is filtered out cleanly without locking onto first 86!
        for h in 0..BEACON_THRESHOLD_T {
            let rs = SignedDealerRecoveryShare::sign(
                1,
                RotationEpoch(25),
                0,
                0,
                1,
                &bad_vss_shares[h],
                &sks[0][h],
            )
            .unwrap();
            assert_eq!(cluster.submit_recovery_share(rs, 50_000).unwrap(), None);
        }
        let rs_bad86 = SignedDealerRecoveryShare::sign(
            1,
            RotationEpoch(25),
            0,
            0,
            1,
            &bad_vss_shares[86],
            &sks[0][86],
        )
        .unwrap();
        assert_eq!(cluster.submit_recovery_share(rs_bad86, 50_000).unwrap(), None);
        assert!(cluster.dealer_reveals[0][1].is_none());
        let rs_ok87 = SignedDealerRecoveryShare::sign(
            1,
            RotationEpoch(25),
            0,
            0,
            1,
            &bad_vss_shares[87],
            &sks[0][87],
        )
        .unwrap();
        assert_eq!(cluster.submit_recovery_share(rs_ok87, 50_000).unwrap(), None);
        assert_eq!(cluster.dealer_recovery_shares[0][1].len(), BEACON_THRESHOLD_T + 2);
    }

    #[test]
    fn test_r15_crit02_and_med01_multitx_unauthorized_debit_step_chain_overdraft_and_epoch_binding() {
        let (_beacon, assign, auth_registry, wt_idx, wt_key) = setup_test_watchtower(960_000, 42);
        let vrnm = VERN_PER_VRNM as u128;
        let s42 = FractalSupplyVectorV3 {
            express: 10_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        let empty_claims = empty_inbound_claims_root();
        let victim_key = make_validator_key(961_001);
        let victim_pk = victim_key.public_key();
        let victim_addr = victim_pk.key_root();

        let pre_leaves = vec![
            hash_shard_account_leaf(&victim_addr, 1_000, &[0u8; 32]),
            hash_shard_account_leaf(&[0x99u8; 32], 500, &[0u8; 32]),
        ];
        let pre_acct = compute_shard_accounts_root(&pre_leaves).unwrap();
        let pre_st =
            compute_shard_state_root_v4(&pre_acct, &[0x01u8; 32], &[0x02u8; 32], &empty_claims);

        // 1. Multi-tx (step_count = 4) UnauthorizedDebit at intermediate step_index = 2!
        let bad_tx = [0xDEu8; 32];
        let bad_sig = ValidatorVoteSig {
            validator_id: victim_pk.validator_id,
            ots_sig_bytes: b"FORGED_MULTITX_SIG".to_vec(),
            uss_tag: None,
        };
        let bad_auth =
            compute_tx_auth_commitment(bad_sig.validator_id, &bad_tx, &bad_sig.ots_sig_bytes);
        let post_leaves = vec![
            hash_shard_account_leaf(&victim_addr, 100, &bad_auth),
            hash_shard_account_leaf(&[0x99u8; 32], 500, &[0u8; 32]),
        ];
        let post_acct = compute_shard_accounts_root(&post_leaves).unwrap();
        let post_st =
            compute_shard_state_root_v4(&post_acct, &[0x01u8; 32], &[0x02u8; 32], &empty_claims);

        let ckpt_prev_st = [0x10u8; 32];
        let ckpt_curr_st = [0x20u8; 32];
        let step_leaves = vec![
            hash_execution_step_leaf(0, &ckpt_prev_st, &[0x11u8; 32], &[0xA0u8; 32], &[0x00u8; 32]),
            hash_execution_step_leaf(1, &[0x11u8; 32], &pre_st, &[0xA1u8; 32], &[0x01u8; 32]),
            hash_execution_step_leaf(2, &pre_st, &post_st, &bad_tx, &bad_auth),
            hash_execution_step_leaf(3, &post_st, &ckpt_curr_st, &[0xA3u8; 32], &[0x03u8; 32]),
        ];
        let steps_root = merkle_root_padded(&step_leaves).unwrap();
        let step2_path = merkle_path_padded(&step_leaves, 2).unwrap();
        let wave_hdr = compute_wave_header_digest_v4(
            42,
            700,
            &ckpt_prev_st,
            &ckpt_curr_st,
            4,
            &steps_root,
        );
        let mut tree = FractalSumTree::new();
        tree.update_shard(42, ckpt_prev_st, s42).unwrap();
        let ckpt_prev = tree
            .finalize_checkpoint(CheckpointSeq(10), 45_000, EmissionEpoch(0))
            .unwrap();
        let prev_incl = tree.build_shard_inclusion_proof(42).unwrap();
        tree.update_shard(42, ckpt_curr_st, s42).unwrap();
        let ckpt_curr = tree
            .finalize_checkpoint(CheckpointSeq(11), 45_032, EmissionEpoch(0))
            .unwrap();
        let curr_incl = tree.build_shard_inclusion_proof(42).unwrap();
        let ctx = WatchtowerL1Context {
            expected_global_root: &ckpt_curr.global_root,
            anchored_global_ckpt: &ckpt_curr,
            prev_global_ckpt: Some((&ckpt_prev, &ckpt_prev.global_root)),
            l1_now_secs: 45_040,
            prev_shard_total_bond: None,
            expected_wave_header_digest: Some(&wave_hdr),
        };
        let multitx_unauth = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            &wt_key,
            11,
            45_032,
            45_038,
            700,
            WatchtowerFaultKind::UnauthorizedDebit {
                account: victim_addr,
                claimed_balance: 100,
                expected_balance: 1_000,
            },
            wave_hdr,
            WatchtowerFaultWitness::UnauthorizedDebit {
                prev_shard_inclusion_proof: Box::new(prev_incl.clone()),
                curr_shard_inclusion_proof: Box::new(curr_incl.clone()),
                step_index: 2,
                step_count: 4,
                step_merkle_path: step2_path,
                prev_accounts_root: pre_acct,
                prev_outbox_root: [0x01u8; 32],
                prev_spent_nullifiers_root: [0x02u8; 32],
                prev_inbound_claims_root: empty_claims,
                curr_accounts_root: post_acct,
                curr_outbox_root: [0x01u8; 32],
                curr_spent_nullifiers_root: [0x02u8; 32],
                curr_inbound_claims_root: empty_claims,
                account_leaf_index: 0,
                prev_account_count: 2,
                curr_account_count: 2,
                prev_auth_digest: [0u8; 32],
                curr_auth_digest: bad_auth,
                step_auth_commitment: bad_auth,
                prev_account_merkle_path: merkle_path_padded(&pre_leaves, 0).unwrap(),
                curr_account_merkle_path: merkle_path_padded(&post_leaves, 0).unwrap(),
                account_owner_pk: victim_pk.clone(),
                debit_tx_digest: bad_tx,
                committed_invalid_sig: bad_sig,
            },
        )
        .unwrap();
        let wire = multitx_unauth.to_wire_bytes().unwrap();
        assert!(wire.len() <= MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES);
        let dec = WatchtowerFraudChallenge::from_wire_bytes(&wire).unwrap();
        assert_eq!(dec, multitx_unauth);
        let order =
            WatchtowerChallengeVerifier::verify_challenge(&assign, &auth_registry, &ctx, &dec)
                .unwrap();
        assert_eq!(order.shard_id, 42);

        // 2. R15-CRIT-02: Adjacent-step discontinuity (step[0].post = S1_honest != step[1].pre = S1_forged)!
        let s1_honest = [0x11u8; 32];
        let s1_forged = [0x99u8; 32];
        let disc_leaves = vec![
            hash_execution_step_leaf(0, &ckpt_prev_st, &s1_honest, &[0xB0u8; 32], &[0xC0u8; 32]),
            hash_execution_step_leaf(1, &s1_forged, &ckpt_curr_st, &[0xB1u8; 32], &[0xC1u8; 32]),
        ];
        let disc_root = merkle_root_padded(&disc_leaves).unwrap();
        let disc_wave_hdr = compute_wave_header_digest_v4(
            42,
            701,
            &ckpt_prev_st,
            &ckpt_curr_st,
            2,
            &disc_root,
        );
        let disc_ctx = WatchtowerL1Context {
            expected_wave_header_digest: Some(&disc_wave_hdr),
            ..ctx
        };
        let disc_ch = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            &wt_key,
            11,
            45_032,
            45_038,
            701,
            WatchtowerFaultKind::InvalidStateRoot {
                committed_state_root: s1_forged,
                reexecuted_state_root: s1_honest,
            },
            disc_wave_hdr,
            WatchtowerFaultWitness::StepChainMismatch {
                prev_shard_inclusion_proof: Box::new(prev_incl.clone()),
                curr_shard_inclusion_proof: Box::new(curr_incl.clone()),
                discontinuity_kind: StepChainDiscontinuityKind::AdjacentSteps,
                step_index: 0,
                step_count: 2,
                left_pre_state_root: ckpt_prev_st,
                left_post_state_root: s1_honest,
                left_tx_digest: [0xB0u8; 32],
                left_step_auth_commitment: [0xC0u8; 32],
                left_step_merkle_path: merkle_path_padded(&disc_leaves, 0).unwrap(),
                right_step: Some((
                    s1_forged,
                    ckpt_curr_st,
                    [0xB1u8; 32],
                    [0xC1u8; 32],
                    merkle_path_padded(&disc_leaves, 1).unwrap(),
                )),
            },
        )
        .unwrap();
        let disc_wire = disc_ch.to_wire_bytes().unwrap();
        assert!(disc_wire.len() <= MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES);
        let disc_dec = WatchtowerFraudChallenge::from_wire_bytes(&disc_wire).unwrap();
        assert_eq!(disc_dec, disc_ch);
        WatchtowerChallengeVerifier::verify_challenge(&assign, &auth_registry, &disc_ctx, &disc_dec)
            .unwrap();

        // 3. R15-CRIT-02: Overdraft execution (`debit_amount = 5_000 > prev_balance = 1_000`) caught!
        let overdraft_tx = ShardDebitTx {
            chain_id: assign.chain_id,
            shard_id: 42,
            sender: victim_addr,
            recipient: [0u8; 32],
            debit_amount: 5_000, // Exceeds prev_balance = 1_000!
            nonce: 9,
            pre_step_state_root: pre_st,
        };
        let od_digest = overdraft_tx.digest();
        let od_sig = victim_key.try_sign_message(&od_digest).unwrap();
        let od_forged_post = [0xDDu8; 32];
        let mut od_tree = FractalSumTree::new();
        od_tree.update_shard(42, pre_st, s42).unwrap();
        let od_prev = od_tree
            .finalize_checkpoint(CheckpointSeq(10), 45_100, EmissionEpoch(0))
            .unwrap();
        let od_prev_incl = od_tree.build_shard_inclusion_proof(42).unwrap();
        od_tree.update_shard(42, od_forged_post, s42).unwrap();
        let od_curr = od_tree
            .finalize_checkpoint(CheckpointSeq(11), 45_132, EmissionEpoch(0))
            .unwrap();
        let od_curr_incl = od_tree.build_shard_inclusion_proof(42).unwrap();
        let od_auth =
            compute_tx_auth_commitment(od_sig.validator_id, &od_digest, &od_sig.ots_sig_bytes);
        let od_wave_hdr = compute_wave_header_digest(
            42,
            702,
            &pre_st,
            &od_forged_post,
            &od_digest,
            &od_auth,
        );
        let od_ctx = WatchtowerL1Context {
            expected_global_root: &od_curr.global_root,
            anchored_global_ckpt: &od_curr,
            prev_global_ckpt: Some((&od_prev, &od_prev.global_root)),
            l1_now_secs: 45_140,
            prev_shard_total_bond: None,
            expected_wave_header_digest: Some(&od_wave_hdr),
        };
        let od_ch = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            &wt_key,
            11,
            45_132,
            45_138,
            702,
            WatchtowerFaultKind::InvalidStateRoot {
                committed_state_root: od_forged_post,
                reexecuted_state_root: pre_st,
            },
            od_wave_hdr,
            WatchtowerFaultWitness::InvalidStateRoot {
                prev_shard_inclusion_proof: Box::new(od_prev_incl),
                curr_shard_inclusion_proof: Box::new(od_curr_incl),
                step_index: 0,
                step_count: 1,
                step_merkle_path: Vec::new(),
                step_auth_commitment: od_auth,
                pre_accounts_root: pre_acct,
                pre_outbox_root: [0x01u8; 32],
                pre_spent_nullifiers_root: [0x02u8; 32],
                pre_inbound_claims_root: empty_claims,
                claimed_post_step_state_root: od_forged_post,
                account_leaf_index: 0,
                account_count: 2,
                prev_balance: 1_000,
                prev_auth_digest: [0u8; 32],
                prev_account_merkle_path: merkle_path_padded(&pre_leaves, 0).unwrap(),
                tx: overdraft_tx,
                recipient_witness: None,
                valid_tx_sig: od_sig,
                account_owner_pk: victim_pk,
            },
        )
        .unwrap();
        WatchtowerChallengeVerifier::verify_challenge(&assign, &auth_registry, &od_ctx, &od_ch)
            .unwrap();

        // 4. R15-MED-01: Stale WatchtowerAssignment from wrong RotationEpoch MUST be rejected!
        let mut stale_tree = FractalSumTree::new();
        stale_tree.update_shard(42, ckpt_prev_st, s42).unwrap();
        let st_prev = stale_tree
            .finalize_checkpoint(CheckpointSeq(10), 10_000, EmissionEpoch(0))
            .unwrap();
        stale_tree.update_shard(42, ckpt_curr_st, s42).unwrap();
        let st_curr = stale_tree
            .finalize_checkpoint(CheckpointSeq(11), 10_032, EmissionEpoch(0))
            .unwrap();
        let st_ctx = WatchtowerL1Context {
            expected_global_root: &st_curr.global_root,
            anchored_global_ckpt: &st_curr,
            prev_global_ckpt: Some((&st_prev, &st_prev.global_root)),
            l1_now_secs: 10_040,
            prev_shard_total_bond: None,
            expected_wave_header_digest: Some(&disc_wave_hdr),
        };
        let stale_ch = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            &wt_key,
            11,
            10_032,
            10_038,
            701,
            disc_ch.fault,
            disc_wave_hdr,
            disc_ch.witness,
        )
        .unwrap();
        assert!(matches!(
            WatchtowerChallengeVerifier::verify_challenge(&assign, &auth_registry, &st_ctx, &stale_ch),
            Err(HyperscaleBeaconError::ContextMismatch(_))
        ));
    }

    #[test]
    fn test_r16_crit06_crit07_crit08_high10_high11_hyperscale_adversarial_regressions() {
        use crate::hyperscale_das::{
            ShardTurnstileState, compute_inbound_claims_sum_root,
        };

        let (_beacon, assign, auth_registry, wt_idx, wt_key) = setup_test_watchtower(990_000, 42);
        let vrnm = VERN_PER_VRNM as u128;
        let s42 = FractalSupplyVectorV3 {
            express: 10_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        let empty_claims = empty_inbound_claims_root();
        let alice_key = make_validator_key(991_001);
        let alice_pk = alice_key.public_key();
        let alice_addr = alice_pk.key_root();
        let bob_addr = [0xBBu8; 32];

        let pre_leaves = vec![
            hash_shard_account_leaf(&alice_addr, 1_000, &[0x11u8; 32]),
            hash_shard_account_leaf(&bob_addr, 500, &[0x22u8; 32]),
        ];
        let pre_acct = compute_shard_accounts_root(&pre_leaves).unwrap();
        let pre_st =
            compute_shard_state_root_v4(&pre_acct, &[0x01u8; 32], &[0x02u8; 32], &empty_claims);

        // =====================================================================
        // 1. CRIT-06: Dual-leaf WOTS+ substitution framing MUST be rejected!
        // =====================================================================
        let tx = ShardDebitTx {
            chain_id: assign.chain_id,
            shard_id: 42,
            sender: alice_addr,
            recipient: [0u8; 32],
            debit_amount: 100,
            nonce: 1,
            pre_step_state_root: pre_st,
        };
        let tx_digest = tx.digest();
        let sig_leaf0 = alice_key.try_sign_message(&tx_digest).unwrap();
        let sig_leaf1 = alice_key.try_sign_message(&tx_digest).unwrap();
        assert_ne!(sig_leaf0.ots_sig_bytes, sig_leaf1.ots_sig_bytes);

        let auth0 =
            compute_tx_auth_commitment(sig_leaf0.validator_id, &tx_digest, &sig_leaf0.ots_sig_bytes);
        let auth1 =
            compute_tx_auth_commitment(sig_leaf1.validator_id, &tx_digest, &sig_leaf1.ots_sig_bytes);
        let honest_post_leaves = vec![
            hash_shard_account_leaf(&alice_addr, 900, &auth0),
            hash_shard_account_leaf(&bob_addr, 500, &[0x22u8; 32]),
        ];
        let honest_post_acct = compute_shard_accounts_root(&honest_post_leaves).unwrap();
        let honest_post_st = compute_shard_state_root_v4(
            &honest_post_acct,
            &[0x01u8; 32],
            &[0x02u8; 32],
            &empty_claims,
        );
        let fake_reexec_leaves = vec![
            hash_shard_account_leaf(&alice_addr, 900, &auth1),
            hash_shard_account_leaf(&bob_addr, 500, &[0x22u8; 32]),
        ];
        let fake_reexec_acct = compute_shard_accounts_root(&fake_reexec_leaves).unwrap();
        let fake_reexec_st = compute_shard_state_root_v4(
            &fake_reexec_acct,
            &[0x01u8; 32],
            &[0x02u8; 32],
            &empty_claims,
        );
        let mut t6 = FractalSumTree::new();
        t6.update_shard(42, pre_st, s42).unwrap();
        let c6_prev = t6
            .finalize_checkpoint(CheckpointSeq(10), 45_000, EmissionEpoch(0))
            .unwrap();
        let c6_prev_incl = t6.build_shard_inclusion_proof(42).unwrap();
        t6.update_shard(42, honest_post_st, s42).unwrap();
        let c6_curr = t6
            .finalize_checkpoint(CheckpointSeq(11), 45_032, EmissionEpoch(0))
            .unwrap();
        let c6_curr_incl = t6.build_shard_inclusion_proof(42).unwrap();
        let c6_wave = compute_wave_header_digest(42, 800, &pre_st, &honest_post_st, &tx_digest, &auth0);
        let c6_ctx = WatchtowerL1Context {
            expected_global_root: &c6_curr.global_root,
            anchored_global_ckpt: &c6_curr,
            prev_global_ckpt: Some((&c6_prev, &c6_prev.global_root)),
            l1_now_secs: 45_040,
            prev_shard_total_bond: None,
            expected_wave_header_digest: Some(&c6_wave),
        };
        // Byzantine watchtower submits sig_leaf1 against honest shard that committed auth0!
        let dual_leaf_attack = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            &wt_key,
            11,
            45_032,
            45_038,
            800,
            WatchtowerFaultKind::InvalidStateRoot {
                committed_state_root: honest_post_st,
                reexecuted_state_root: fake_reexec_st,
            },
            c6_wave,
            WatchtowerFaultWitness::InvalidStateRoot {
                prev_shard_inclusion_proof: Box::new(c6_prev_incl),
                curr_shard_inclusion_proof: Box::new(c6_curr_incl),
                step_index: 0,
                step_count: 1,
                step_merkle_path: Vec::new(),
                step_auth_commitment: auth0,
                pre_accounts_root: pre_acct,
                pre_outbox_root: [0x01u8; 32],
                pre_spent_nullifiers_root: [0x02u8; 32],
                pre_inbound_claims_root: empty_claims,
                claimed_post_step_state_root: honest_post_st,
                account_leaf_index: 0,
                account_count: 2,
                prev_balance: 1_000,
                prev_auth_digest: [0x11u8; 32],
                prev_account_merkle_path: merkle_path_padded(&pre_leaves, 0).unwrap(),
                tx,
                recipient_witness: None,
                valid_tx_sig: sig_leaf1,
                account_owner_pk: alice_pk.clone(),
            },
        )
        .unwrap();
        assert!(
            matches!(
                WatchtowerChallengeVerifier::verify_challenge(
                    &assign,
                    &auth_registry,
                    &c6_ctx,
                    &dual_leaf_attack
                ),
                Err(HyperscaleBeaconError::InvalidFaultWitness(_))
            ),
            "R16-CRIT-06: dual-leaf WOTS+ substitution framing of honest shard MUST be rejected!"
        );

        // =====================================================================
        // 2. CRIT-07: Malicious shard steals Alice's balance leaving
        //    curr_auth_digest == prev_auth_digest (or mismatched garbage) ->
        //    honest watchtower MUST freeze the shard via UnauthorizedDebit!
        // =====================================================================
        for &(stolen_curr_auth, step_auth) in &[
            ([0x11u8; 32], [0x11u8; 32]), // Unchanged last_auth_digest == prev_auth_digest!
            ([0xEEu8; 32], [0xDDu8; 32]), // Corrupted curr_auth_digest != step_auth_commitment!
        ] {
            let theft_leaves = vec![
                hash_shard_account_leaf(&alice_addr, 0, &stolen_curr_auth),
                hash_shard_account_leaf(&bob_addr, 1_500, &[0x22u8; 32]),
            ];
            let theft_acct = compute_shard_accounts_root(&theft_leaves).unwrap();
            let theft_st = compute_shard_state_root_v4(
                &theft_acct,
                &[0x01u8; 32],
                &[0x02u8; 32],
                &empty_claims,
            );
            let mut t7 = FractalSumTree::new();
            t7.update_shard(42, pre_st, s42).unwrap();
            let c7_prev = t7
                .finalize_checkpoint(CheckpointSeq(20), 45_100, EmissionEpoch(0))
                .unwrap();
            let c7_prev_incl = t7.build_shard_inclusion_proof(42).unwrap();
            t7.update_shard(42, theft_st, s42).unwrap();
            let c7_curr = t7
                .finalize_checkpoint(CheckpointSeq(21), 45_132, EmissionEpoch(0))
                .unwrap();
            let c7_curr_incl = t7.build_shard_inclusion_proof(42).unwrap();
            let theft_tx_digest = [0x99u8; 32];
            let c7_wave = compute_wave_header_digest(
                42,
                801,
                &pre_st,
                &theft_st,
                &theft_tx_digest,
                &step_auth,
            );
            let c7_ctx = WatchtowerL1Context {
                expected_global_root: &c7_curr.global_root,
                anchored_global_ckpt: &c7_curr,
                prev_global_ckpt: Some((&c7_prev, &c7_prev.global_root)),
                l1_now_secs: 45_140,
                prev_shard_total_bond: None,
                expected_wave_header_digest: Some(&c7_wave),
            };
            let theft_ch = WatchtowerFraudChallenge::create_signed(
                &assign,
                wt_idx,
                &wt_key,
                21,
                45_132,
                45_138,
                801,
                WatchtowerFaultKind::UnauthorizedDebit {
                    account: alice_addr,
                    claimed_balance: 0,
                    expected_balance: 1_000,
                },
                c7_wave,
                WatchtowerFaultWitness::UnauthorizedDebit {
                    prev_shard_inclusion_proof: Box::new(c7_prev_incl),
                    curr_shard_inclusion_proof: Box::new(c7_curr_incl),
                    step_index: 0,
                    step_count: 1,
                    step_merkle_path: Vec::new(),
                    prev_accounts_root: pre_acct,
                    prev_outbox_root: [0x01u8; 32],
                    prev_spent_nullifiers_root: [0x02u8; 32],
                    prev_inbound_claims_root: empty_claims,
                    curr_accounts_root: theft_acct,
                    curr_outbox_root: [0x01u8; 32],
                    curr_spent_nullifiers_root: [0x02u8; 32],
                    curr_inbound_claims_root: empty_claims,
                    account_leaf_index: 0,
                    prev_account_count: 2,
                    curr_account_count: 2,
                    prev_auth_digest: [0x11u8; 32],
                    curr_auth_digest: stolen_curr_auth,
                    step_auth_commitment: step_auth,
                    prev_account_merkle_path: merkle_path_padded(&pre_leaves, 0).unwrap(),
                    curr_account_merkle_path: merkle_path_padded(&theft_leaves, 0).unwrap(),
                    account_owner_pk: alice_pk.clone(),
                    debit_tx_digest: theft_tx_digest,
                    committed_invalid_sig: ValidatorVoteSig {
                        validator_id: alice_pk.validator_id,
                        ots_sig_bytes: Vec::new(),
                        uss_tag: None,
                    },
                },
            )
            .unwrap();
            let wire = theft_ch.to_wire_bytes().unwrap();
            let dec = WatchtowerFraudChallenge::from_wire_bytes(&wire).unwrap();
            let order = WatchtowerChallengeVerifier::verify_challenge(
                &assign,
                &auth_registry,
                &c7_ctx,
                &dec,
            )
            .expect("R16-CRIT-07: unsigned theft with unchanged/corrupted last_auth_digest MUST freeze rogue shard!");
            assert_eq!(order.shard_id, 42);
        }

        // =====================================================================
        // 3. CRIT-08: First-86-share poisoning defeated by Berlekamp-Welch +
        //    Phase-1 VSS authentication + strict VSS mode + no 8-retry halt!
        // =====================================================================
        assert!(
            MAX_BEACON_RETRIES_PER_EPOCH >= 850,
            "R16-CRIT-08: retry cap must not allow 0.35% stake to halt global beacon"
        );
        let (sks, pks) = make_10x256_keys(992_000);
        let mut strict_cluster =
            HyperscaleBeaconCluster::new_strict_vss(1, RotationEpoch(60), pks.clone()).unwrap();
        let legacy_c = SignedDealerCommitment::sign(
            1,
            RotationEpoch(60),
            0,
            0,
            0,
            [0x55; 32],
            &sks[0][0],
        )
        .unwrap();
        assert!(
            strict_cluster.submit_dealer_commitment(legacy_c).is_err(),
            "R16-CRIT-08: strict VSS cluster MUST reject legacy non-VSS submit_dealer_commitment"
        );

        let (secret_d, blind_d) = dealer_secret_and_blinding(0, 0, 555);
        let mut poisoned_deal = VssDealerDealOutput::deal(
            1,
            RotationEpoch(60),
            0,
            0,
            0,
            secret_d,
            &blind_d,
            &[0x77; 32],
            &sks[0][0],
        )
        .unwrap();
        // Honest bundle passes Phase-1 verification.
        poisoned_deal
            .verify_all_shares(&sks[0][0].public_commitment)
            .unwrap();
        // Corrupt shares 0..5 (inside the VERY FIRST 86 shares!) and rebuild vss_shares_root!
        for bad_h in 0..5usize {
            poisoned_deal.shares[bad_h].share_value =
                PublicField::new(poisoned_deal.shares[bad_h].share_value.as_u128() ^ 0xDEAD_BEEF)
                    .unwrap();
        }
        let mut p_leaves = Vec::with_capacity(BEACON_SUBCOMMITTEE_SIZE);
        for sh in &poisoned_deal.shares {
            p_leaves.push(compute_vss_share_leaf(
                1,
                RotationEpoch(60),
                0,
                0,
                0,
                sh.holder_index,
                sh.share_value,
                &sh.blinding_shares,
                &sh.share_blinding,
            ));
        }
        let p_root = merkle_root_padded(&p_leaves).unwrap();
        for (i, sh) in poisoned_deal.shares.iter_mut().enumerate() {
            sh.share_merkle_path = merkle_path_padded(&p_leaves, i).unwrap();
        }
        let p_sign_msg = compute_vss_commitment_signing_message(
            1,
            RotationEpoch(60),
            0,
            0,
            0,
            &sks[0][0].public_commitment,
            &poisoned_deal.signed_commitment.commitment,
            &p_root,
        );
        poisoned_deal.signed_commitment.vss_shares_root = p_root;
        poisoned_deal.signed_commitment.signature = sks[0][0].try_sign_message(&p_sign_msg).unwrap();

        // Phase-1 authenticated bundle check MUST reject the 5-poisoned-leaf bundle!
        assert!(
            strict_cluster
                .submit_dealer_vss_commitment_verified(&poisoned_deal)
                .is_err(),
            "R16-CRIT-08: Phase-1 submit_dealer_vss_commitment_verified MUST reject poisoned vss_shares_root!"
        );

        // Even if submitted via raw `submit_dealer_vss_commitment` and the 5 poisoned shares arrive
        // FIRST (slots 0..5 among the first 86!), Berlekamp-Welch MUST filter them out once 171
        // honest shares arrive and reconstruct `secret_d` cleanly!
        let mut bw_cluster = HyperscaleBeaconCluster::new(1, RotationEpoch(60), pks).unwrap();
        bw_cluster
            .submit_dealer_vss_commitment(poisoned_deal.signed_commitment.clone())
            .unwrap();
        for c in 0..BEACON_SUBCOMMITTEES_K {
            let start_m = if c == 0 { 1 } else { 0 };
            for m in start_m..BEACON_THRESHOLD_T {
                let (s, b) = dealer_secret_and_blinding(c as u8, m, 555);
                let cm = compute_dealer_commitment(
                    1,
                    RotationEpoch(60),
                    0,
                    c as u8,
                    &sks[c][m].public_commitment,
                    s,
                    &b,
                );
                let sc = SignedDealerCommitment::sign(
                    1,
                    RotationEpoch(60),
                    0,
                    c as u8,
                    m as u16,
                    cm,
                    &sks[c][m],
                )
                .unwrap();
                bw_cluster.submit_dealer_commitment(sc).unwrap();
            }
        }
        bw_cluster.open_reveal_phase(60_000).unwrap();

        // Deliver the 5 POISONED shares FIRST (indices 0..5), then 171 honest shares (indices 5..176)!
        let mut reconstructed = None;
        for h in 0..(5 + BEACON_BFT_QUORUM) {
            let rs = SignedDealerRecoveryShare::sign(
                1,
                RotationEpoch(60),
                0,
                0,
                0,
                &poisoned_deal.shares[h],
                &sks[0][h],
            )
            .unwrap();
            let res = bw_cluster
                .submit_recovery_share(rs, 60_000)
                .expect("R16-CRIT-08: poisoned first-86 shares MUST NOT wedge recovery!");
            if res.is_some() {
                reconstructed = res;
            }
        }
        assert_eq!(
            reconstructed,
            Some(secret_d),
            "R16-CRIT-08: Berlekamp-Welch MUST filter out first-86 poisoned shares and reconstruct exact secret_d!"
        );
        assert!(bw_cluster.is_member_slashed(0, 0));

        // =====================================================================
        // 4. HIGH-11: Unbacked / fabricated source-bound inbound claim proofs
        //    (OutboxIndexOutOfBounds, wrong dst_shard_id, immature < 64 s, and
        //    IntraCheckpointDuplicate) MUST freeze the rogue destination shard!
        // =====================================================================
        let s0_out = FractalSupplyVectorV3 {
            express: 5_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 5_000 * vrnm,
            cum_in: 0,
            cum_refunded: 0,
        };
        let s0_ts =
            ShardTurnstileState::new(0, CheckpointSeq(1), s0_out, 500 * vrnm, 2_048).unwrap();
        // Shard 0 emitted a teleport addressed to Shard 9 (NOT Shard 42!) at ckpt 1 (ts = 45_000).
        let s0_rec_for_shard9 = TeleportOutboxRecord {
            src_shard_id: 0,
            dst_shard_id: 9,
            src_checkpoint_seq: CheckpointSeq(1),
            src_timestamp_secs: 45_000,
            outbox_index: 0,
            sender: [0x01u8; 32],
            recipient: [0x09u8; 32],
            amount: 500 * vrnm,
        };
        let s0_outbox_root =
            TeleportOutboxRecord::compute_outbox_root(&[s0_rec_for_shard9]).unwrap();
        let s0_state_root = s0_ts
            .compute_state_root(&[0x00u8; 32], &s0_outbox_root)
            .unwrap();
        let s42_outbox_root = TeleportOutboxRecord::compute_outbox_root(&[]).unwrap();

        let mut t11 = FractalSumTree::new();
        t11.update_shard(0, s0_state_root, s0_out).unwrap();
        t11.update_shard(42, pre_st, s42).unwrap();
        let ckpt_src = t11
            .finalize_checkpoint(CheckpointSeq(1), 45_000, EmissionEpoch(0))
            .unwrap();
        let s0_src_incl = t11.build_shard_inclusion_proof(0).unwrap();
        let s42_prev_incl_11 = t11.build_shard_inclusion_proof(42).unwrap();

        // Malicious Shard 42 fabricates an inbound claim referencing s0's outbox_index = 0
        // (which is actually addressed to Shard 9 AND immature at ts = 45_032 < 45_064!)
        // while keeping local AND global conservation 100% satisfied (`cum_in = 500 <= global_cum_out = 5_000`)!
        let fabricated_claim = InboundClaimLeaf {
            src_shard_id: 0,
            src_checkpoint_seq: 1,
            outbox_index: 0,
            amount: 500 * vrnm,
        };
        let fab_levels = build_inbound_sum_tree_levels(&[fabricated_claim]);
        let fab_claims_root = compute_inbound_claims_sum_root(&[fabricated_claim]);
        let fab_state_root = compute_shard_state_root_v4(
            &[0x42u8; 32],
            &s42_outbox_root,
            &[0x02u8; 32],
            &fab_claims_root,
        );
        let s42_fab_supply = FractalSupplyVectorV3 {
            express: 10_500 * vrnm,
            cum_in: 500 * vrnm,
            ..s42
        };
        t11.update_shard(42, fab_state_root, s42_fab_supply).unwrap();
        let ckpt_fab = t11
            .finalize_checkpoint(CheckpointSeq(2), 45_032, EmissionEpoch(0))
            .unwrap();
        let s42_fab_incl = t11.build_shard_inclusion_proof(42).unwrap();

        let unbacked_witness = InboundClaimsSumFraudWitness::UnbackedClaimViolation {
            leaf_index: 0,
            claim: fabricated_claim,
            claimed_leaf: fab_levels[0][0],
            path: Vec::new(),
            proof: Box::new(
                UnbackedClaimProofKind::OutboxRecordMismatchOrWindowViolation {
                    src_shard_inclusion_proof: Box::new(s0_src_incl),
                    src_accounts_root: [0x00u8; 32],
                    src_spent_nullifiers_root: s0_ts.spent_nullifiers_root().unwrap(),
                    src_inbound_claims_root: s0_ts.inbound_claims_root(),
                    src_outbox_len: 1,
                    src_outbox_record: s0_rec_for_shard9,
                    src_outbox_merkle_path: Vec::new(),
                },
            ),
        };
        let fab_ctx = WatchtowerL1Context {
            expected_global_root: &ckpt_fab.global_root,
            anchored_global_ckpt: &ckpt_fab,
            prev_global_ckpt: Some((&ckpt_src, &ckpt_src.global_root)),
            l1_now_secs: 45_040,
            prev_shard_total_bond: Some(500 * vrnm),
            expected_wave_header_digest: None,
        };
        let fab_ch = WatchtowerFraudChallenge::create_signed(
            &assign,
            wt_idx,
            &wt_key,
            2,
            45_032,
            45_038,
            950,
            WatchtowerFaultKind::ForgedCumIn {
                claimed_cum_in: 500 * vrnm,
                verified_cum_in: 0,
            },
            [0xCC; 32],
            WatchtowerFaultWitness::ForgedCumInMerkle {
                curr_shard_inclusion_proof: Box::new(s42_fab_incl),
                prev_shard_inclusion_proof: Some(Box::new(s42_prev_incl_11)),
                accounts_root: [0x42u8; 32],
                outbox_root: s42_outbox_root,
                spent_nullifiers_root: [0x02u8; 32],
                inbound_claims_proof: unbacked_witness,
            },
        )
        .unwrap();
        let fab_wire = fab_ch.to_wire_bytes().unwrap();
        let fab_dec = WatchtowerFraudChallenge::from_wire_bytes(&fab_wire).unwrap();
        assert_eq!(fab_dec, fab_ch);
        let order_fab = WatchtowerChallengeVerifier::verify_challenge_with_src_ckpt(
            &assign,
            &auth_registry,
            &fab_ctx,
            Some((&ckpt_src, &ckpt_src.global_root)),
            &fab_dec,
        )
        .expect("R16-HIGH-11: unbacked fabricated cum_in claim MUST freeze rogue shard 42!");
        assert_eq!(order_fab.shard_id, 42);
    }

    #[test]
    fn test_r17_crit05_outbox_window_matches_das_no_false_freeze_and_catches_double_mint() {
        // Reproduce ALL 3 exact R17 CRIT-05 traces from the audit report:
        // 1. Honest shard at pause_delta == 0: src_ts = 10_000, prev_ts = 10_500, curr_ts = 10_532
        //    (valid claim executed at now = 10_510 <= 10_512) -> MUST reject challenge as TrivialNoFault!
        // 2. Honest shard at pause_delta == 32 (unrelated shard 99 froze): src_ts = 10_000,
        //    prev_ts = 10_048, curr_ts = 10_080 (valid claim at now = 10_064) -> MUST reject as TrivialNoFault!
        // 3. Malicious double-mint of refunded teleport at pause_delta == 256: src_ts = 10_000,
        //    prev_ts = 10_544 (> 10_512), curr_ts = 10_600 -> MUST freeze malicious shard 42!
        let (_beacon, assign, auth_registry, wt_idx, wt_key) = setup_test_watchtower(970_500, 42);
        let vrnm = VERN_PER_VRNM as u128;
        use crate::hyperscale_das::{ShardTurnstileState, compute_inbound_claims_sum_root};

        let s0_supply = FractalSupplyVectorV3 {
            express: 5_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 5_000 * vrnm,
            cum_in: 0,
            cum_refunded: 0,
        };
        let s42_base = FractalSupplyVectorV3 {
            express: 10_000 * vrnm,
            shielded: 0,
            bonded: 500 * vrnm,
            burned: 0,
            minted: 10_500 * vrnm,
            cum_out: 0,
            cum_in: 0,
            cum_refunded: 0,
        };
        let s0_ts =
            ShardTurnstileState::new(0, CheckpointSeq(1), s0_supply, 500 * vrnm, 2_048).unwrap();
        let valid_outbox_rec = TeleportOutboxRecord {
            src_shard_id: 0,
            dst_shard_id: 42,
            src_checkpoint_seq: CheckpointSeq(1),
            src_timestamp_secs: 45_000,
            outbox_index: 0,
            sender: [0x01u8; 32],
            recipient: [0x42u8; 32],
            amount: 500 * vrnm,
        };
        let s0_outbox_root =
            TeleportOutboxRecord::compute_outbox_root(&[valid_outbox_rec]).unwrap();
        let s0_state_root = s0_ts
            .compute_state_root(&[0x00u8; 32], &s0_outbox_root)
            .unwrap();
        let s42_outbox_root = TeleportOutboxRecord::compute_outbox_root(&[]).unwrap();
        let s42_pre_state = compute_shard_state_root_v4(
            &[0x42u8; 32],
            &s42_outbox_root,
            &[0x02u8; 32],
            &empty_inbound_claims_root(),
        );
        let claim = InboundClaimLeaf {
            src_shard_id: 0,
            src_checkpoint_seq: 1,
            outbox_index: 0,
            amount: 500 * vrnm,
        };
        let claim_levels = build_inbound_sum_tree_levels(&[claim]);
        let claim_root = compute_inbound_claims_sum_root(&[claim]);
        let s42_post_state = compute_shard_state_root_v4(
            &[0x42u8; 32],
            &s42_outbox_root,
            &[0x02u8; 32],
            &claim_root,
        );
        let s42_post_supply = FractalSupplyVectorV3 {
            express: 10_500 * vrnm,
            cum_in: 500 * vrnm,
            ..s42_base
        };

        let run_case = |prev_ts: u64,
                        curr_ts: u64,
                        freeze_unrelated_during_prev_to_curr: bool,
                        freeze_unrelated_before_prev: bool,
                        leaf_nonce: u64|
         -> Result<ShardFreezeOrder, HyperscaleBeaconError> {
            let mut tree = FractalSumTree::new();
            tree.update_shard(0, s0_state_root, s0_supply).unwrap();
            tree.update_shard(42, s42_pre_state, s42_base).unwrap();
            let ckpt_src = tree
                .finalize_checkpoint(CheckpointSeq(1), 45_000, EmissionEpoch(0))
                .unwrap();
            let s0_src_incl = tree.build_shard_inclusion_proof(0).unwrap();

            if freeze_unrelated_before_prev {
                tree.freeze_shard(99).unwrap();
            }
            let ckpt_prev = tree
                .finalize_checkpoint(CheckpointSeq(2), prev_ts, EmissionEpoch(0))
                .unwrap();
            let s42_prev_incl = tree.build_shard_inclusion_proof(42).unwrap();

            if freeze_unrelated_during_prev_to_curr {
                tree.freeze_shard(99).unwrap();
            }
            tree.update_shard(42, s42_post_state, s42_post_supply).unwrap();
            let ckpt_curr = tree
                .finalize_checkpoint(CheckpointSeq(3), curr_ts, EmissionEpoch(0))
                .unwrap();
            let s42_curr_incl = tree.build_shard_inclusion_proof(42).unwrap();

            let witness = InboundClaimsSumFraudWitness::UnbackedClaimViolation {
                leaf_index: 0,
                claim,
                claimed_leaf: claim_levels[0][0],
                path: Vec::new(),
                proof: Box::new(
                    UnbackedClaimProofKind::OutboxRecordMismatchOrWindowViolation {
                        src_shard_inclusion_proof: Box::new(s0_src_incl),
                        src_accounts_root: [0x00u8; 32],
                        src_spent_nullifiers_root: s0_ts.spent_nullifiers_root().unwrap(),
                        src_inbound_claims_root: s0_ts.inbound_claims_root(),
                        src_outbox_len: 1,
                        src_outbox_record: valid_outbox_rec,
                        src_outbox_merkle_path: Vec::new(),
                    },
                ),
            };
            let ctx = WatchtowerL1Context {
                expected_global_root: &ckpt_curr.global_root,
                anchored_global_ckpt: &ckpt_curr,
                prev_global_ckpt: Some((&ckpt_prev, &ckpt_prev.global_root)),
                l1_now_secs: curr_ts + 8,
                prev_shard_total_bond: Some(500 * vrnm),
                expected_wave_header_digest: None,
            };
            let ch = WatchtowerFraudChallenge::create_signed(
                &assign,
                wt_idx,
                &wt_key,
                3,
                curr_ts,
                curr_ts + 4,
                leaf_nonce,
                WatchtowerFaultKind::ForgedCumIn {
                    claimed_cum_in: 500 * vrnm,
                    verified_cum_in: 0,
                },
                [0xDD; 32],
                WatchtowerFaultWitness::ForgedCumInMerkle {
                    curr_shard_inclusion_proof: Box::new(s42_curr_incl),
                    prev_shard_inclusion_proof: Some(Box::new(s42_prev_incl)),
                    accounts_root: [0x42u8; 32],
                    outbox_root: s42_outbox_root,
                    spent_nullifiers_root: [0x02u8; 32],
                    inbound_claims_proof: witness,
                },
            )
            .unwrap();
            WatchtowerChallengeVerifier::verify_challenge_with_src_ckpt(
                &assign,
                &auth_registry,
                &ctx,
                Some((&ckpt_src, &ckpt_src.global_root)),
                &ch,
            )
        };

        // Case 1: Honest shard (pause_delta == 0), valid claim at now = 45_510 finalized at 45_532!
        let res1 = run_case(45_500, 45_532, false, false, 1);
        assert!(
            matches!(res1, Err(HyperscaleBeaconError::TrivialNoFaultChallenge(_))),
            "R17-CRIT-05 Case 1: honest shard finalizing valid claim at curr_ts = 45_532 MUST NOT be falsely frozen, got {res1:?}"
        );

        // Case 2: Honest shard (pause_delta == 32 from unrelated shard 99), valid claim at now = 45_064 finalized at 45_080!
        let res2 = run_case(45_048, 45_080, true, false, 2);
        assert!(
            matches!(res2, Err(HyperscaleBeaconError::TrivialNoFaultChallenge(_))),
            "R17-CRIT-05 Case 2: unrelated pause_delta = 32 MUST NOT shift min_claim_ts and falsely freeze honest shard, got {res2:?}"
        );

        // Case 3: Malicious double-mint of refunded teleport at pause_delta == 256 (prev_ts = 45_544 > 45_512, curr_ts = 45_600)!
        let freeze = run_case(45_544, 45_600, true, true, 3)
            .expect("R17-CRIT-05 Case 3: post-TTL double-mint during pause_delta > 0 MUST freeze malicious shard!");
        assert_eq!(freeze.shard_id, 42);
    }

    #[test]
    fn test_r17_crit06_beacon_reveal_deadline_prevents_abort_and_recovery_split() {
        // Trace A: Late direct reveal at now_secs >= reveal_deadline_secs MUST be rejected so
        // Partition A and Partition B converge identically on BeaconAbortCertificate + retry_nonce!
        let (sks, pks) = make_10x256_keys(980_000);
        let mut part_a = HyperscaleBeaconCluster::new(1, RotationEpoch(31), pks.clone()).unwrap();
        let mut part_b = HyperscaleBeaconCluster::new(1, RotationEpoch(31), pks.clone()).unwrap();

        for c in 0..BEACON_SUBCOMMITTEES_K {
            for m in 0..BEACON_THRESHOLD_T {
                let (secret, blinding) = dealer_secret_and_blinding(c as u8, m, 31);
                let commit = compute_dealer_commitment(
                    1,
                    RotationEpoch(31),
                    0,
                    c as u8,
                    &sks[c][m].public_commitment,
                    secret,
                    &blinding,
                );
                let sc = SignedDealerCommitment::sign(
                    1,
                    RotationEpoch(31),
                    0,
                    c as u8,
                    m as u16,
                    commit,
                    &sks[c][m],
                )
                .unwrap();
                part_a.submit_dealer_commitment(sc.clone()).unwrap();
                part_b.submit_dealer_commitment(sc).unwrap();
            }
        }
        part_a.open_reveal_phase(20_000).unwrap();
        part_b.open_reveal_phase(20_000).unwrap();

        // All dealers except Byzantine dealer (7, 85) reveal on time at now_secs = 19_500.
        for c in 0..BEACON_SUBCOMMITTEES_K {
            let limit = if c == 7 {
                BEACON_THRESHOLD_T - 1
            } else {
                BEACON_THRESHOLD_T
            };
            for m in 0..limit {
                let (secret, blinding) = dealer_secret_and_blinding(c as u8, m, 31);
                let sr = SignedDealerReveal::sign(
                    1,
                    RotationEpoch(31),
                    0,
                    c as u8,
                    m as u16,
                    secret,
                    blinding,
                    &sks[c][m],
                )
                .unwrap();
                part_a.submit_dealer_reveal_at(sr.clone(), 19_500).unwrap();
                part_b.submit_dealer_reveal_at(sr, 19_500).unwrap();
            }
        }

        // At now_secs = 20_000 (== reveal_deadline_secs), Byzantine dealer (7, 85) sends a late reveal
        // to Partition B while honest quorum signs BeaconAbortCertificate accusing [85].
        let (late_sec, late_blind) = dealer_secret_and_blinding(7, 85, 31);
        let late_reveal = SignedDealerReveal::sign(
            1,
            RotationEpoch(31),
            0,
            7,
            85,
            late_sec,
            late_blind,
            &sks[7][85],
        )
        .unwrap();
        assert_eq!(
            part_b.submit_dealer_reveal_at(late_reveal.clone(), 20_000),
            Err(HyperscaleBeaconError::RevealWindowClosed {
                now: 20_000,
                deadline: 20_000,
            }),
            "R17-CRIT-06 Trace A: late reveal at deadline MUST be rejected!"
        );
        part_b.advance_consensus_time(20_000);
        assert_eq!(
            part_b.submit_dealer_reveal(late_reveal),
            Err(HyperscaleBeaconError::RevealWindowClosed {
                now: 20_000,
                deadline: 20_000,
            }),
            "R17-CRIT-06 Trace A: 1-arg submit_dealer_reveal MUST also reject once consensus clock >= deadline!"
        );

        let abort_msg = compute_abort_cert_signing_message(1, RotationEpoch(31), 0, 7, 20_000, &[85]);
        let mut signer_indices = Vec::with_capacity(BEACON_BFT_QUORUM);
        let mut signatures = Vec::with_capacity(BEACON_BFT_QUORUM);
        for i in 0..BEACON_BFT_QUORUM {
            signer_indices.push(i as u16);
            signatures.push(sks[7][i].try_sign_message(&abort_msg).unwrap());
        }
        let abort_cert = BeaconAbortCertificate {
            chain_id: 1,
            rotation_epoch: RotationEpoch(31),
            retry_nonce: 0,
            subcommittee_id: 7,
            reveal_deadline_secs: 20_000,
            accused_non_revealers: vec![85],
            signer_indices,
            signatures,
        };
        let ra = part_a.abort_and_retry(&abort_cert, 20_000).unwrap();
        let rb = part_b.abort_and_retry(&abort_cert, 20_000).unwrap();
        assert_eq!(ra.next_retry_nonce, 1);
        assert_eq!(rb.next_retry_nonce, 1);
        assert_eq!(part_a.phase(), BeaconRoundPhase::CommitPhase);
        assert_eq!(part_b.phase(), BeaconRoundPhase::CommitPhase);
        assert!(part_a.is_member_slashed(7, 85));
        assert!(part_b.is_member_slashed(7, 85));

        // Trace B: Selective pre-deadline reveal to Partition B vs 171 post-deadline VSS recovery shares!
        let mut vss_a = HyperscaleBeaconCluster::new(1, RotationEpoch(32), pks.clone()).unwrap();
        let mut vss_b = HyperscaleBeaconCluster::new(1, RotationEpoch(32), pks).unwrap();
        let mut deal_0_0 = None;
        for c in 0..BEACON_SUBCOMMITTEES_K {
            for m in 0..BEACON_THRESHOLD_T {
                let (secret, blinding) = dealer_secret_and_blinding(c as u8, m, 32);
                if c == 0 && m == 0 {
                    let deal = VssDealerDealOutput::deal(
                        1,
                        RotationEpoch(32),
                        0,
                        0,
                        0,
                        secret,
                        &blinding,
                        &[0x32u8; 32],
                        &sks[0][0],
                    )
                    .unwrap();
                    vss_a
                        .submit_dealer_vss_commitment_verified(&deal)
                        .unwrap();
                    vss_b
                        .submit_dealer_vss_commitment_verified(&deal)
                        .unwrap();
                    deal_0_0 = Some((secret, blinding, deal));
                } else {
                    let commit = compute_dealer_commitment(
                        1,
                        RotationEpoch(32),
                        0,
                        c as u8,
                        &sks[c][m].public_commitment,
                        secret,
                        &blinding,
                    );
                    let sc = SignedDealerCommitment::sign(
                        1,
                        RotationEpoch(32),
                        0,
                        c as u8,
                        m as u16,
                        commit,
                        &sks[c][m],
                    )
                    .unwrap();
                    vss_a.submit_dealer_commitment(sc.clone()).unwrap();
                    vss_b.submit_dealer_commitment(sc).unwrap();
                }
            }
        }
        vss_a.open_reveal_phase(40_000).unwrap();
        vss_b.open_reveal_phase(40_000).unwrap();

        let (sec0, blind0, deal0) = deal_0_0.unwrap();
        let selective_reveal = SignedDealerReveal::sign(
            1,
            RotationEpoch(32),
            0,
            0,
            0,
            sec0,
            blind0,
            &sks[0][0],
        )
        .unwrap();
        // Dealer (0, 0) selectively sends its reveal right before deadline ONLY to Partition B!
        vss_b
            .submit_dealer_reveal_at(selective_reveal, 39_999)
            .unwrap();
        // 171 honest holders never saw it and submit post-deadline recovery shares at 40_000 to BOTH.
        for h in 0..BEACON_BFT_QUORUM {
            let rs = SignedDealerRecoveryShare::sign(
                1,
                RotationEpoch(32),
                0,
                0,
                0,
                &deal0.shares[h],
                &sks[0][h],
            )
            .unwrap();
            let _ = vss_a.submit_recovery_share(rs.clone(), 40_000).unwrap();
            let _ = vss_b.submit_recovery_share(rs, 40_000).unwrap();
        }
        assert!(
            vss_a.is_member_slashed(0, 0) && vss_b.is_member_slashed(0, 0),
            "R17-CRIT-06 Trace B: 171 verified post-deadline recovery shares MUST slash dealer identically on ALL partitions!"
        );
    }
}
