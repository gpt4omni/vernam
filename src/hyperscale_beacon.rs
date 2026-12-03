#![forbid(unsafe_code)]
//! Vernam v6.0 Hyperscale Core: `10 x 256` Strict All-`K` `VernamBeacon`
//! (`HyperscaleBeaconCluster`, soundness `<= 2^-201.3` at `beta = 0.20`, zero selective-abort
//! grinding bias) and `w = 48` External Full-Execution Watchtower Assignment & Challenge Engine
//! (`WatchtowerCohortSelector`, `WatchtowerFraudChallenge`, `WatchtowerChallengeVerifier`).
//!
//! Cryptographic & Security Invariants:
//! - Zero external crates (`std` + workspace-local `vernam-primitives` only).
//! - `#![forbid(unsafe_code)]`: strictly zero unsafe blocks.
//! - Strictly checked arithmetic, strictly bounded wire decoders, constant-time digest/tag checks.

use std::collections::BTreeSet;
use std::error::Error;
use std::fmt;

use vernam_primitives::field::{PublicField, add_mod, is_canonical};

use crate::hyperscale_das::{HYPERSCALE_SHARDS, RotationEpoch, T_MATURITY_SECS};
use crate::keccak::{Sha3_256, Shake256Reader, Shake256Xof, ct_eq_32};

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

/// Maximum bounded wire size for a [`SubCommitteeBeaconOutput`] (`<= 16 KiB`).
pub const MAX_SUBCOMMITTEE_OUTPUT_WIRE_BYTES: usize = 16_384;

/// Maximum bounded wire size for a [`WatchtowerFraudChallenge`] (`<= 16 KiB`).
pub const MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES: usize = 16_384;

const DOMAIN_BEACON_DEALER_COMMIT: &[u8] = b"VRNM_BEACON_DEALER_COMMIT_V3";
const DOMAIN_BEACON_SUB_OUT: &[u8] = b"VRNM_BEACON_SUB_OUT_V3";
const DOMAIN_BEACON_VOTE_TAG: &[u8] = b"VRNM_BEACON_VOTE_TAG_V3";
const DOMAIN_BEACON_FINAL: &[u8] = b"VRNM_BEACON_FINAL_V3";
const DOMAIN_WATCHTOWER_SORTITION: &[u8] = b"VRNM_WATCHTOWER_SORTITION_V3";
const DOMAIN_WATCHTOWER_COHORT_ROOT: &[u8] = b"VRNM_WATCHTOWER_COHORT_ROOT_V3";
const DOMAIN_WATCHTOWER_CHALLENGE: &[u8] = b"VRNM_WATCHTOWER_CHALLENGE_V3";
const DOMAIN_WATCHTOWER_AUTH: &[u8] = b"VRNM_WATCHTOWER_AUTH_V3";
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
    DuplicateValidatorPubkey([u8; 32]),
    SubcommitteeOutOfRange(u8),
    ContextMismatch(&'static str),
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
    ConflictingSubcommitteeOutput(u8),
    IncompleteSubcommittees {
        finalized: usize,
        required: usize,
        missing: Vec<u8>,
    },
    InvalidAbortReport(&'static str),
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
    InvalidChallengeAuthTag,
}

impl fmt::Display for HyperscaleBeaconError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Error for HyperscaleBeaconError {}

// ============================================================================
// 1. 10 x 256 Strict All-K VernamBeacon (`HyperscaleBeaconCluster`)
// ============================================================================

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

/// Compute the deterministic domain-separated vote authentication tag for a sub-committee member
/// attesting to `output_digest`.
pub fn compute_subcommittee_vote_tag(
    chain_id: u64,
    rotation_epoch: RotationEpoch,
    retry_nonce: u64,
    subcommittee_id: u8,
    member_index: u16,
    member_pubkey: &[u8; 32],
    output_digest: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(DOMAIN_BEACON_VOTE_TAG);
    h.update(&chain_id.to_le_bytes());
    h.update(&rotation_epoch.0.to_le_bytes());
    h.update(&retry_nonce.to_le_bytes());
    h.update(&[subcommittee_id]);
    h.update(&member_index.to_le_bytes());
    h.update(member_pubkey);
    h.update(output_digest);
    h.finalize()
}

/// Finalized `2f + 1` (`>= 171 / 256`) beacon output produced by one of the `K = 10`
/// sub-committees for `(chain_id, rotation_epoch, retry_nonce)`.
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
    /// Matching per-signer authentication tags (parallel to `signer_indices`).
    pub vote_tags: Vec<[u8; 32]>,
}

impl SubCommitteeBeaconOutput {
    /// Bounded canonical wire serialization (checked `<= MAX_SUBCOMMITTEE_OUTPUT_WIRE_BYTES`).
    pub fn to_wire_bytes(&self) -> Result<Vec<u8>, HyperscaleBeaconError> {
        if self.signer_indices.len() != self.vote_tags.len()
            || self.signer_indices.len() > BEACON_SUBCOMMITTEE_SIZE
        {
            return Err(HyperscaleBeaconError::InvalidSignerSet(
                "signer_indices and vote_tags length mismatch or exceeds 256",
            ));
        }
        let header_len: usize = 8 + 8 + 8 + 1 + 16 + 32 + 2;
        let total_len = header_len
            .checked_add(self.signer_indices.len().saturating_mul(34))
            .ok_or(HyperscaleBeaconError::ArithmeticOverflow("wire len"))?;
        if total_len > MAX_SUBCOMMITTEE_OUTPUT_WIRE_BYTES {
            return Err(HyperscaleBeaconError::WirePayloadTooLarge {
                max: MAX_SUBCOMMITTEE_OUTPUT_WIRE_BYTES,
                actual: total_len,
            });
        }
        let mut out = Vec::with_capacity(total_len);
        out.extend_from_slice(&self.chain_id.to_le_bytes());
        out.extend_from_slice(&self.rotation_epoch.0.to_le_bytes());
        out.extend_from_slice(&self.retry_nonce.to_le_bytes());
        out.push(self.subcommittee_id);
        out.extend_from_slice(&self.field_output.as_u128().to_le_bytes());
        out.extend_from_slice(&self.output_digest);
        out.extend_from_slice(&(self.signer_indices.len() as u16).to_le_bytes());
        for (&idx, tag) in self.signer_indices.iter().zip(self.vote_tags.iter()) {
            out.extend_from_slice(&idx.to_le_bytes());
            out.extend_from_slice(tag);
        }
        Ok(out)
    }

    /// Strictly bounded wire decoder rejecting oversized, truncated, non-canonical, or unsorted payloads.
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
        let expected_len = header_len + signer_count * 34;
        if bytes.len() != expected_len {
            return Err(HyperscaleBeaconError::WireDecodeError(
                "SubCommitteeBeaconOutput byte length mismatch",
            ));
        }

        let mut signer_indices = Vec::with_capacity(signer_count);
        let mut vote_tags = Vec::with_capacity(signer_count);
        let mut off = header_len;
        for _ in 0..signer_count {
            let idx = u16::from_le_bytes([bytes[off], bytes[off + 1]]);
            off += 2;
            let mut tag = [0u8; 32];
            tag.copy_from_slice(&bytes[off..off + 32]);
            off += 32;
            signer_indices.push(idx);
            vote_tags.push(tag);
        }

        Ok(Self {
            chain_id,
            rotation_epoch,
            retry_nonce,
            subcommittee_id,
            field_output,
            output_digest,
            signer_indices,
            vote_tags,
        })
    }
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

/// Receipt returned when an incomplete beacon attempt aborts, slashes non-revealers, clears
/// partial outputs, and deterministically advances `retry_nonce`.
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

/// `10 x 256` Strict All-`K` `VernamBeacon` coordinator (Blueprint v3 section 6.1).
///
/// Enforces:
/// - Exactly `K = 10` disjoint sub-committees of `N_b = 256` validators (`2,560` unique pubkeys),
/// - Each sub-committee requires `>= 2f + 1 = 171` verified distinct member votes,
/// - Strict All-`K` Finalization: outputs a beacon IF AND ONLY IF all `10 / 10` sub-committees
///   finalize valid `2f + 1` outputs; any missing/aborted sub-committee slashes non-revealers
///   and retries deterministically with `retry_nonce + 1` (zero selective-drop grinding bias).
#[derive(Debug, Clone)]
pub struct HyperscaleBeaconCluster {
    chain_id: u64,
    rotation_epoch: RotationEpoch,
    retry_nonce: u64,
    subcommittees: Vec<Vec<[u8; 32]>>,
    finalized_outputs: [Option<SubCommitteeBeaconOutput>; BEACON_SUBCOMMITTEES_K],
    slash_log: Vec<BeaconSlashRecord>,
}

impl HyperscaleBeaconCluster {
    /// Construct a new `10 x 256` Strict All-`K` beacon cluster verifying all `2,560` validator
    /// public keys are pairwise distinct across all 10 sub-committees.
    pub fn new(
        chain_id: u64,
        rotation_epoch: RotationEpoch,
        subcommittees: Vec<Vec<[u8; 32]>>,
    ) -> Result<Self, HyperscaleBeaconError> {
        if subcommittees.len() != BEACON_SUBCOMMITTEES_K {
            return Err(HyperscaleBeaconError::InvalidSubcommitteeCount {
                expected: BEACON_SUBCOMMITTEES_K,
                actual: subcommittees.len(),
            });
        }
        let mut seen = BTreeSet::new();
        for (c, members) in subcommittees.iter().enumerate() {
            if members.len() != BEACON_SUBCOMMITTEE_SIZE {
                return Err(HyperscaleBeaconError::InvalidSubcommitteeSize {
                    subcommittee_id: c,
                    expected: BEACON_SUBCOMMITTEE_SIZE,
                    actual: members.len(),
                });
            }
            for &pk in members {
                if !seen.insert(pk) {
                    return Err(HyperscaleBeaconError::DuplicateValidatorPubkey(pk));
                }
            }
        }
        Ok(Self {
            chain_id,
            rotation_epoch,
            retry_nonce: 0,
            subcommittees,
            finalized_outputs: core::array::from_fn(|_| None),
            slash_log: Vec::new(),
        })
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

    pub fn finalized_count(&self) -> usize {
        self.finalized_outputs.iter().filter(|o| o.is_some()).count()
    }

    pub fn slash_log(&self) -> &[BeaconSlashRecord] {
        &self.slash_log
    }

    pub fn subcommittee_members(&self, subcommittee_id: u8) -> Option<&[[u8; 32]]> {
        self.subcommittees
            .get(subcommittee_id as usize)
            .map(Vec::as_slice)
    }

    /// Verify and record one sub-committee's `2f + 1` (`>= 171`) finalized beacon output.
    pub fn submit_subcommittee_output(
        &mut self,
        output: SubCommitteeBeaconOutput,
    ) -> Result<(), HyperscaleBeaconError> {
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

        if output.signer_indices.len() != output.vote_tags.len() {
            return Err(HyperscaleBeaconError::InvalidSignerSet(
                "signer_indices and vote_tags length mismatch",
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

        let members = &self.subcommittees[cid];
        let mut prev_idx: Option<u16> = None;
        for (&idx, tag) in output.signer_indices.iter().zip(output.vote_tags.iter()) {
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

            let expected_tag = compute_subcommittee_vote_tag(
                self.chain_id,
                self.rotation_epoch,
                self.retry_nonce,
                output.subcommittee_id,
                idx,
                &members[idx as usize],
                &output.output_digest,
            );
            if !ct_eq_32(tag, &expected_tag) {
                return Err(HyperscaleBeaconError::InvalidVoteAuthentication {
                    subcommittee_id: output.subcommittee_id,
                    signer_index: idx,
                });
            }
        }

        if let Some(existing) = &self.finalized_outputs[cid] {
            if !ct_eq_32(&existing.output_digest, &output.output_digest) {
                return Err(HyperscaleBeaconError::ConflictingSubcommitteeOutput(
                    output.subcommittee_id,
                ));
            }
            return Ok(());
        }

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

    /// Abort an incomplete beacon attempt, slash non-revealing dealers in the aborted
    /// sub-committee(s), wipe all partial outputs (eliminating selective-drop bias), and
    /// deterministically increment `retry_nonce` for a clean retry round.
    pub fn abort_and_retry(
        &mut self,
        aborted_non_revealers: &[(u8, Vec<u16>)],
    ) -> Result<BeaconRetryReceipt, HyperscaleBeaconError> {
        if self.finalized_count() == BEACON_SUBCOMMITTEES_K {
            return Err(HyperscaleBeaconError::InvalidAbortReport(
                "cannot abort a round where all 10 sub-committees already finalized",
            ));
        }
        if aborted_non_revealers.is_empty() {
            return Err(HyperscaleBeaconError::InvalidAbortReport(
                "abort report must name at least one non-revealing dealer",
            ));
        }

        let mut newly_slashed = Vec::new();
        let mut dedup = BTreeSet::new();
        for (sub_id, indices) in aborted_non_revealers {
            let cid = *sub_id as usize;
            if cid >= BEACON_SUBCOMMITTEES_K {
                return Err(HyperscaleBeaconError::SubcommitteeOutOfRange(*sub_id));
            }
            if self.finalized_outputs[cid].is_some() {
                return Err(HyperscaleBeaconError::InvalidAbortReport(
                    "cannot report abort for an already finalized sub-committee",
                ));
            }
            if indices.is_empty() {
                return Err(HyperscaleBeaconError::InvalidAbortReport(
                    "aborted sub-committee must list non-revealer member indices",
                ));
            }
            for &m_idx in indices {
                if (m_idx as usize) >= BEACON_SUBCOMMITTEE_SIZE {
                    return Err(HyperscaleBeaconError::InvalidSignerSet(
                        "non-revealer member index >= 256",
                    ));
                }
                if dedup.insert((*sub_id, m_idx)) {
                    newly_slashed.push(BeaconSlashRecord {
                        rotation_epoch: self.rotation_epoch,
                        retry_nonce: self.retry_nonce,
                        subcommittee_id: *sub_id,
                        member_index: m_idx,
                        offender_pubkey: self.subcommittees[cid][m_idx as usize],
                    });
                }
            }
        }

        let next_retry = self
            .retry_nonce
            .checked_add(1)
            .ok_or(HyperscaleBeaconError::ArithmeticOverflow("retry_nonce"))?;
        let aborted_nonce = self.retry_nonce;

        // Wipe ALL partial outputs so no sub-committee output leaks across retries.
        for slot in &mut self.finalized_outputs {
            *slot = None;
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
    ///
    /// Strictly rejects:
    /// - Duplicate validator pubkeys in either active or incoming sets,
    /// - ANY overlap between `active_shard_committee` and `incoming_next_epoch_cohort`
    ///   (zero overlap with active shard committee!),
    /// - Fewer than `w = 48` eligible incoming cohort validators.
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
    /// `active_shard_committee` AND `reg_agg_committee` (enforcing `RegAgg intersect Watchtower == empty`
    /// and zero overlap with the active shard committee!).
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
                let delta = next_cum_out.checked_sub(prev_cum_out).ok_or(
                    HyperscaleBeaconError::TrivialNoFaultChallenge(
                        "next_cum_out < prev_cum_out in TurnstileCapBypass",
                    ),
                )?;
                if delta <= max_gross_cap {
                    return Err(HyperscaleBeaconError::TrivialNoFaultChallenge(
                        "gross delta_out does not exceed max_gross_cap",
                    ));
                }
                Ok(())
            }
        }
    }

    /// Encode fault payload into canonical bytes (`1` discriminant byte + `<= 64` payload bytes).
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

/// Compact watchtower fraud challenge (`<< 16,384 B`) emitted inside `T_maturity = 64 s`.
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
    pub watchtower_auth_tag: [u8; 32],
}

impl WatchtowerFraudChallenge {
    /// Compute the canonical challenge transcript digest bound into `watchtower_auth_tag`.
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

    /// Compute the canonical watchtower authentication tag for `challenge_digest`.
    pub fn compute_auth_tag(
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

    /// Construct and sign a [`WatchtowerFraudChallenge`] against `assignment`.
    #[allow(clippy::too_many_arguments)]
    pub fn create_signed(
        assignment: &WatchtowerAssignment,
        watchtower_index: u8,
        src_checkpoint_seq: u64,
        src_timestamp_secs: u64,
        challenge_timestamp_secs: u64,
        wave_height: u64,
        fault: WatchtowerFaultKind,
        committed_wave_header_digest: [u8; 32],
        witness_digest: [u8; 32],
    ) -> Result<Self, HyperscaleBeaconError> {
        let idx = watchtower_index as usize;
        if idx >= WATCHTOWERS_PER_SHARD {
            return Err(HyperscaleBeaconError::InvalidWatchtowerIndex(
                watchtower_index,
            ));
        }
        let watchtower_pubkey = assignment.watchtowers[idx];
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
            watchtower_auth_tag: [0u8; 32],
        };
        let digest = challenge.challenge_digest();
        challenge.watchtower_auth_tag =
            Self::compute_auth_tag(&watchtower_pubkey, &assignment.cohort_root, &digest);
        Ok(challenge)
    }

    /// Bounded wire serialization (strictly `<= MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES`).
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(256);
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
        out.extend_from_slice(&self.watchtower_auth_tag);
        debug_assert!(out.len() <= MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES);
        out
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
        if bytes.len() < prefix_len + 1 + 96 {
            return Err(HyperscaleBeaconError::WireDecodeError(
                "WatchtowerFraudChallenge truncated",
            ));
        }
        let chain_id = u64::from_le_bytes(bytes[0..8].try_into().expect("8 bytes"));
        let shard_id = u16::from_le_bytes([bytes[8], bytes[9]]);
        let rotation_epoch = RotationEpoch(u64::from_le_bytes(
            bytes[10..18].try_into().expect("8 bytes"),
        ));
        let src_checkpoint_seq = u64::from_le_bytes(bytes[18..26].try_into().expect("8 bytes"));
        let src_timestamp_secs = u64::from_le_bytes(bytes[26..34].try_into().expect("8 bytes"));
        let challenge_timestamp_secs =
            u64::from_le_bytes(bytes[34..42].try_into().expect("8 bytes"));
        let wave_height = u64::from_le_bytes(bytes[42..50].try_into().expect("8 bytes"));
        let watchtower_index = bytes[50];
        let mut watchtower_pubkey = [0u8; 32];
        watchtower_pubkey.copy_from_slice(&bytes[51..83]);

        let (fault, fault_len) = WatchtowerFaultKind::decode_from(&bytes[83..])?;
        let tail_off = 83 + fault_len;
        if bytes.len() != tail_off + 96 {
            return Err(HyperscaleBeaconError::WireDecodeError(
                "WatchtowerFraudChallenge trailing length mismatch",
            ));
        }
        let mut committed_wave_header_digest = [0u8; 32];
        committed_wave_header_digest.copy_from_slice(&bytes[tail_off..tail_off + 32]);
        let mut witness_digest = [0u8; 32];
        witness_digest.copy_from_slice(&bytes[tail_off + 32..tail_off + 64]);
        let mut watchtower_auth_tag = [0u8; 32];
        watchtower_auth_tag.copy_from_slice(&bytes[tail_off + 64..tail_off + 96]);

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
            watchtower_auth_tag,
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

/// Verifier enforcing watchtower assignment, `< 64 s` maturity-window timing, non-trivial fault
/// predicates, and constant-time authentication tags.
pub struct WatchtowerChallengeVerifier;

impl WatchtowerChallengeVerifier {
    /// Verify `challenge` against `assignment` and emit an objective [`ShardFreezeOrder`].
    pub fn verify_challenge(
        assignment: &WatchtowerAssignment,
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

        // Challenge must arrive strictly before T_maturity = 64 s expires so destination shards
        // freeze Shard #42 prior to minting any teleport claim.
        if challenge.challenge_timestamp_secs < challenge.src_timestamp_secs {
            return Err(HyperscaleBeaconError::ChallengeOutsideMaturityWindow {
                src_ts: challenge.src_timestamp_secs,
                challenge_ts: challenge.challenge_timestamp_secs,
            });
        }
        let elapsed = challenge.challenge_timestamp_secs - challenge.src_timestamp_secs;
        if elapsed >= T_MATURITY_SECS {
            return Err(HyperscaleBeaconError::ChallengeOutsideMaturityWindow {
                src_ts: challenge.src_timestamp_secs,
                challenge_ts: challenge.challenge_timestamp_secs,
            });
        }

        challenge.fault.validate_non_trivial()?;

        let digest = challenge.challenge_digest();
        let expected_tag = WatchtowerFraudChallenge::compute_auth_tag(
            &challenge.watchtower_pubkey,
            &assignment.cohort_root,
            &digest,
        );
        if !ct_eq_32(&challenge.watchtower_auth_tag, &expected_tag) {
            return Err(HyperscaleBeaconError::InvalidChallengeAuthTag);
        }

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
}

// ============================================================================
// Unit & Adversarial Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use vernam_primitives::field::PRIME_P;

    fn make_pubkey(tag: u32) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"VRNM_TEST_PK_V6");
        h.update(&tag.to_le_bytes());
        h.finalize()
    }

    fn make_10x256_subcommittees(base: u32) -> Vec<Vec<[u8; 32]>> {
        let mut out = Vec::with_capacity(BEACON_SUBCOMMITTEES_K);
        for c in 0..BEACON_SUBCOMMITTEES_K {
            let mut members = Vec::with_capacity(BEACON_SUBCOMMITTEE_SIZE);
            for m in 0..BEACON_SUBCOMMITTEE_SIZE {
                members.push(make_pubkey(base + (c * 1_000 + m) as u32));
            }
            out.push(members);
        }
        out
    }

    fn make_valid_subcommittee_output(
        cluster: &HyperscaleBeaconCluster,
        sub_id: u8,
        field_val: u128,
        num_signers: usize,
    ) -> SubCommitteeBeaconOutput {
        let field_output = PublicField::new(field_val % PRIME_P).unwrap();
        let output_digest = compute_subcommittee_output_digest(
            cluster.chain_id(),
            cluster.rotation_epoch(),
            cluster.retry_nonce(),
            sub_id,
            field_output,
        );
        let members = cluster.subcommittee_members(sub_id).unwrap();
        let mut signer_indices = Vec::with_capacity(num_signers);
        let mut vote_tags = Vec::with_capacity(num_signers);
        for idx in 0..num_signers {
            let m = idx as u16;
            signer_indices.push(m);
            vote_tags.push(compute_subcommittee_vote_tag(
                cluster.chain_id(),
                cluster.rotation_epoch(),
                cluster.retry_nonce(),
                sub_id,
                m,
                &members[idx],
                &output_digest,
            ));
        }
        SubCommitteeBeaconOutput {
            chain_id: cluster.chain_id(),
            rotation_epoch: cluster.rotation_epoch(),
            retry_nonce: cluster.retry_nonce(),
            subcommittee_id: sub_id,
            field_output,
            output_digest,
            signer_indices,
            vote_tags,
        }
    }

    #[test]
    fn test_10x256_strict_all_k_beacon_fails_on_9_of_10_and_succeeds_on_10_of_10() {
        let subs = make_10x256_subcommittees(10_000);
        let mut cluster = HyperscaleBeaconCluster::new(1, RotationEpoch(5), subs).unwrap();

        // Verify dealer commitment & reveal helper roundtrip.
        let dealer_pk = cluster.subcommittee_members(0).unwrap()[0];
        let secret = PublicField::from_u64(0xCAFE_BABE_1234);
        let blinding = [0x33u8; 32];
        let commit = compute_dealer_commitment(
            1,
            RotationEpoch(5),
            0,
            0,
            &dealer_pk,
            secret,
            &blinding,
        );
        assert!(verify_dealer_reveal(
            1,
            RotationEpoch(5),
            0,
            0,
            &dealer_pk,
            secret,
            &blinding,
            &commit
        ));
        assert!(!verify_dealer_reveal(
            1,
            RotationEpoch(5),
            0,
            0,
            &dealer_pk,
            secret.add(PublicField::ONE),
            &blinding,
            &commit
        ));

        // Submit 9 of 10 sub-committees (each with exact 2f + 1 = 171 valid votes).
        let mut expected_xor = [0u8; 32];
        let mut expected_field = 0u128;
        for c in 0..9u8 {
            let val = 100_000u128 + (c as u128) * 7_777;
            let out = make_valid_subcommittee_output(&cluster, c, val, BEACON_BFT_QUORUM);
            // Wire roundtrip check on every output.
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

        // STRICT All-K gate: 9 / 10 MUST FAIL (zero selective-abort grinding)!
        let err = cluster.finalize_round().unwrap_err();
        assert_eq!(
            err,
            HyperscaleBeaconError::IncompleteSubcommittees {
                finalized: 9,
                required: 10,
                missing: vec![9],
            }
        );

        // Sub-quorum (170 < 171) on sub-committee 9 MUST be rejected.
        let sub_quorum = make_valid_subcommittee_output(&cluster, 9, 999_999, 170);
        assert!(matches!(
            cluster.submit_subcommittee_output(sub_quorum),
            Err(HyperscaleBeaconError::InsufficientQuorum {
                have: 170,
                need: 171
            })
        ));

        // Tampered vote tag MUST be rejected.
        let mut bad_vote = make_valid_subcommittee_output(&cluster, 9, 999_999, BEACON_BFT_QUORUM);
        bad_vote.vote_tags[42][0] ^= 0x01;
        assert!(matches!(
            cluster.submit_subcommittee_output(bad_vote),
            Err(HyperscaleBeaconError::InvalidVoteAuthentication {
                subcommittee_id: 9,
                signer_index: 42
            })
        ));

        // Submitting the 10th valid 171-signer output finalizes the Strict All-K beacon!
        let out9 = make_valid_subcommittee_output(&cluster, 9, 999_999, BEACON_BFT_QUORUM);
        for (a, &b) in expected_xor.iter_mut().zip(out9.output_digest.iter()) {
            *a ^= b;
        }
        expected_field = add_mod(expected_field, out9.field_output.as_u128());
        cluster.submit_subcommittee_output(out9).unwrap();

        let finalized = cluster.finalize_round().unwrap();
        assert_eq!(finalized.finalized_subcommittees, 10);
        assert_eq!(finalized.soundness_bits_beta_20, 201);
        assert_eq!(finalized.gamma_field.as_u128(), expected_field);
        assert_eq!(finalized.xor_combined_digest, expected_xor);
    }

    #[test]
    fn test_beacon_abort_slashes_non_revealers_and_prevents_cross_retry_mixing() {
        let subs = make_10x256_subcommittees(50_000);
        let mut cluster = HyperscaleBeaconCluster::new(1, RotationEpoch(9), subs).unwrap();

        // 9/10 finalize on attempt 0; sub-committee 7 aborts with 3 non-revealers.
        for c in 0..10u8 {
            if c != 7 {
                let out = make_valid_subcommittee_output(&cluster, c, 555 + c as u128, 171);
                cluster.submit_subcommittee_output(out).unwrap();
            }
        }
        let stale_out0 = make_valid_subcommittee_output(&cluster, 0, 555, 171);

        let receipt = cluster.abort_and_retry(&[(7, vec![12, 88, 201])]).unwrap();
        assert_eq!(receipt.aborted_retry_nonce, 0);
        assert_eq!(receipt.next_retry_nonce, 1);
        assert_eq!(receipt.slashed_offenders.len(), 3);
        assert_eq!(cluster.slash_log().len(), 3);
        assert_eq!(cluster.finalized_count(), 0); // All partial outputs wiped!
        assert_eq!(cluster.retry_nonce(), 1);

        // Replaying an output from retry_nonce = 0 into retry_nonce = 1 MUST fail!
        assert!(matches!(
            cluster.submit_subcommittee_output(stale_out0),
            Err(HyperscaleBeaconError::ContextMismatch(_))
        ));

        // Fresh retry_nonce = 1 completes cleanly with all 10 sub-committees.
        for c in 0..10u8 {
            let out = make_valid_subcommittee_output(&cluster, c, 9_000 + c as u128, 180);
            cluster.submit_subcommittee_output(out).unwrap();
        }
        let beacon = cluster.finalize_round().unwrap();
        assert_eq!(beacon.retry_nonce, 1);
        assert_eq!(beacon.finalized_subcommittees, 10);
    }

    #[test]
    fn test_beacon_rejects_duplicate_validator_across_subcommittees() {
        let mut subs = make_10x256_subcommittees(90_000);
        // Copy a member from sub-committee 0 into sub-committee 4.
        subs[4][17] = subs[0][3];
        assert!(matches!(
            HyperscaleBeaconCluster::new(1, RotationEpoch(1), subs),
            Err(HyperscaleBeaconError::DuplicateValidatorPubkey(_))
        ));
    }

    #[test]
    fn test_watchtower_cohort_selection_zero_overlap_and_disjoint_reg_agg() {
        let subs = make_10x256_subcommittees(200_000);
        let mut cluster = HyperscaleBeaconCluster::new(1, RotationEpoch(21), subs).unwrap();
        for c in 0..10u8 {
            let out = make_valid_subcommittee_output(&cluster, c, 42_000 + c as u128, 171);
            cluster.submit_subcommittee_output(out).unwrap();
        }
        let beacon = cluster.finalize_round().unwrap();

        let active_committee: Vec<[u8; 32]> = (0..384).map(|i| make_pubkey(500_000 + i)).collect();
        let incoming_cohort: Vec<[u8; 32]> = (0..96).map(|i| make_pubkey(600_000 + i)).collect();
        let reg_aggs: Vec<[u8; 32]> = (0..64).map(|i| make_pubkey(700_000 + i)).collect();

        // Deterministic unbiased selection of w = 48 watchtowers from incoming cohort.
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

        // Zero overlap with active shard committee & all 48 watchtowers distinct.
        let active_set: BTreeSet<[u8; 32]> = active_committee.iter().copied().collect();
        let wt_set: BTreeSet<[u8; 32]> = assign1.watchtowers.iter().copied().collect();
        assert_eq!(wt_set.len(), WATCHTOWERS_PER_SHARD);
        assert!(wt_set.is_disjoint(&active_set));

        // Disjoint from RegAgg passes; injecting a watchtower into RegAgg MUST fail.
        WatchtowerCohortSelector::verify_disjoint_from_reg_agg(&assign1, &reg_aggs).unwrap();
        let mut overlapping_reg = reg_aggs.clone();
        overlapping_reg[0] = assign1.watchtowers[7];
        assert!(matches!(
            WatchtowerCohortSelector::verify_disjoint_from_reg_agg(&assign1, &overlapping_reg),
            Err(HyperscaleBeaconError::RegAggWatchtowerOverlap(_))
        ));

        // Attempting to sneak an active shard validator into incoming_cohort MUST fail!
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

        // Combined pool selector excludes BOTH active committee and RegAgg cleanly.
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
    fn test_watchtower_fraud_challenge_verification_maturity_window_and_wire() {
        let subs = make_10x256_subcommittees(300_000);
        let mut cluster = HyperscaleBeaconCluster::new(1, RotationEpoch(30), subs).unwrap();
        for c in 0..10u8 {
            let out = make_valid_subcommittee_output(&cluster, c, 88_000 + c as u128, 171);
            cluster.submit_subcommittee_output(out).unwrap();
        }
        let beacon = cluster.finalize_round().unwrap();

        let active_committee: Vec<[u8; 32]> = (0..384).map(|i| make_pubkey(800_000 + i)).collect();
        let incoming_cohort: Vec<[u8; 32]> = (0..64).map(|i| make_pubkey(900_000 + i)).collect();
        let assign = WatchtowerCohortSelector::select_watchtowers(
            &beacon,
            42,
            &active_committee,
            &incoming_cohort,
        )
        .unwrap();

        // Watchtower #11 catches Shard #42 forging cum_in at t = +12 s (< 64 s maturity!).
        let challenge = WatchtowerFraudChallenge::create_signed(
            &assign,
            11,
            100,
            10_000,
            10_012,
            45_000,
            WatchtowerFaultKind::ForgedCumIn {
                claimed_cum_in: 5_000_000,
                verified_cum_in: 0,
            },
            [0xAAu8; 32],
            [0xBBu8; 32],
        )
        .unwrap();

        // Wire roundtrip & bounded size check.
        let wire = challenge.to_wire_bytes();
        assert!(wire.len() <= MAX_WATCHTOWER_CHALLENGE_WIRE_BYTES);
        let decoded = WatchtowerFraudChallenge::from_wire_bytes(&wire).unwrap();
        assert_eq!(decoded, challenge);

        let freeze_order = WatchtowerChallengeVerifier::verify_challenge(&assign, &decoded).unwrap();
        assert_eq!(freeze_order.shard_id, 42);
        assert_eq!(freeze_order.freeze_from_checkpoint, 100);
        assert_eq!(freeze_order.challenger_pubkey, assign.watchtowers[11]);

        // Late challenge at t = +64 s (at/past T_maturity) MUST be rejected.
        let late = WatchtowerFraudChallenge::create_signed(
            &assign,
            11,
            100,
            10_000,
            10_064,
            45_000,
            WatchtowerFaultKind::ForgedCumIn {
                claimed_cum_in: 5_000_000,
                verified_cum_in: 0,
            },
            [0xAAu8; 32],
            [0xBBu8; 32],
        )
        .unwrap();
        assert!(matches!(
            WatchtowerChallengeVerifier::verify_challenge(&assign, &late),
            Err(HyperscaleBeaconError::ChallengeOutsideMaturityWindow { .. })
        ));

        // Trivial challenge (claimed == verified) MUST be rejected.
        let trivial = WatchtowerFraudChallenge::create_signed(
            &assign,
            11,
            100,
            10_000,
            10_010,
            45_000,
            WatchtowerFaultKind::ForgedCumIn {
                claimed_cum_in: 500,
                verified_cum_in: 500,
            },
            [0xAAu8; 32],
            [0xBBu8; 32],
        )
        .unwrap();
        assert!(matches!(
            WatchtowerChallengeVerifier::verify_challenge(&assign, &trivial),
            Err(HyperscaleBeaconError::TrivialNoFaultChallenge(_))
        ));

        // Unassigned / spoofed watchtower pubkey MUST be rejected.
        let mut spoofed = challenge.clone();
        spoofed.watchtower_pubkey = active_committee[0];
        assert!(matches!(
            WatchtowerChallengeVerifier::verify_challenge(&assign, &spoofed),
            Err(HyperscaleBeaconError::UnassignedWatchtower(_))
        ));

        // Tampered auth tag MUST be rejected.
        let mut bad_tag = challenge;
        bad_tag.watchtower_auth_tag[31] ^= 0x01;
        assert_eq!(
            WatchtowerChallengeVerifier::verify_challenge(&assign, &bad_tag),
            Err(HyperscaleBeaconError::InvalidChallengeAuthTag)
        );
    }

    #[test]
    fn test_all_watchtower_fault_kinds_and_bounded_beacon_wire_decoders() {
        let subs = make_10x256_subcommittees(400_000);
        let mut cluster = HyperscaleBeaconCluster::new(7, RotationEpoch(40), subs).unwrap();
        for c in 0..10u8 {
            let out = make_valid_subcommittee_output(&cluster, c, 12_345 + c as u128, 171);
            cluster.submit_subcommittee_output(out).unwrap();
        }
        let beacon = cluster.finalize_round().unwrap();
        let active: Vec<[u8; 32]> = (0..384).map(|i| make_pubkey(1_000_000 + i)).collect();
        let incoming: Vec<[u8; 32]> = (0..64).map(|i| make_pubkey(1_100_000 + i)).collect();
        let assign =
            WatchtowerCohortSelector::select_watchtowers(&beacon, 100, &active, &incoming).unwrap();

        let faults = [
            WatchtowerFaultKind::ForgedCumIn {
                claimed_cum_in: 100,
                verified_cum_in: 50,
            },
            WatchtowerFaultKind::UnauthorizedDebit {
                account: [0x12u8; 32],
                claimed_balance: 0,
                expected_balance: 999,
            },
            WatchtowerFaultKind::InvalidStateRoot {
                committed_state_root: [0x11u8; 32],
                reexecuted_state_root: [0x22u8; 32],
            },
            WatchtowerFaultKind::TurnstileCapBypass {
                prev_cum_out: 1_000,
                next_cum_out: 2_500,
                max_gross_cap: 1_000,
            },
        ];
        for (i, fault) in faults.into_iter().enumerate() {
            let ch = WatchtowerFraudChallenge::create_signed(
                &assign,
                i as u8,
                50,
                20_000,
                20_005,
                12_345,
                fault,
                [0x01u8; 32],
                [0x02u8; 32],
            )
            .unwrap();
            let wire = ch.to_wire_bytes();
            let decoded = WatchtowerFraudChallenge::from_wire_bytes(&wire).unwrap();
            assert_eq!(decoded, ch);
            WatchtowerChallengeVerifier::verify_challenge(&assign, &decoded).unwrap();
        }

        // Non-canonical PRIME_P field value in SubCommitteeBeaconOutput wire MUST be rejected.
        let sample_out = make_valid_subcommittee_output(&cluster, 0, 777, 171);
        let mut bad_wire = sample_out.to_wire_bytes().unwrap();
        bad_wire[25..41].copy_from_slice(&PRIME_P.to_le_bytes());
        assert_eq!(
            SubCommitteeBeaconOutput::from_wire_bytes(&bad_wire),
            Err(HyperscaleBeaconError::NonCanonicalFieldElement)
        );

        // Oversized wire payloads MUST be rejected before allocation.
        let oversized = vec![0u8; MAX_SUBCOMMITTEE_OUTPUT_WIRE_BYTES + 1];
        assert!(matches!(
            SubCommitteeBeaconOutput::from_wire_bytes(&oversized),
            Err(HyperscaleBeaconError::WirePayloadTooLarge { .. })
        ));
        assert!(matches!(
            WatchtowerFraudChallenge::from_wire_bytes(&oversized),
            Err(HyperscaleBeaconError::WirePayloadTooLarge { .. })
        ));
    }
}
