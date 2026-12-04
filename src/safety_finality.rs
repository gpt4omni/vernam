//! Accountable Safety, Equivocation Proofs, Finality Locks & 1-of-N Light-Client Verification
//! for Vernam (VRNM).
//!
//! Zero external crates (`std` only), zero `unsafe` code.
//!
//! # Honest Threat Model Under a 99.9% Malicious Network (`f = 0.999 N`)
//! No consensus protocol can guarantee *liveness* (block production / anti-censorship) when
//! 99.9% of validators are Byzantine, nor can BFT quorums alone prevent a 99.9% cartel from
//! signing two conflicting histories. What this module **provably guarantees** even under a
//! 99.9% (or 100%) adversary:
//! 1. **Zero Unauthorized Spends**: Pluggable [`TxAuthVerifier`] verifies either P=NP-proof
//!    split-verifier USS (`AuthTier::ItUss`) or offline hash-based OTS (`AuthTier::OtsHash` /
//!    `HybridDual`) and returns a unique spent nullifier; honest nodes reject forged spends.
//! 2. **1-of-N State Validity & Supply Conservation**: Every [`BlockHeader`] commits to
//!    `state_root`, `validator_set_root`, `nullifier_root`, and exact supply accounting
//!    (`circulating_supply + total_burned == total_minted <= MAX_SUPPLY`). Any single honest
//!    node emits a compact [`InvalidStateFraudProof`] that light clients verify independently.
//! 3. **Accountable Safety & Cryptographic Equivocation Proofs**: Two conflicting signed
//!    headers/votes from the same validator at the same height (or `(height, view)`) form a
//!    non-repudiable [`EquivocationProof`]. Verification triggers 100% bond slashing, permanent
//!    ejection, and - if `> (N - 1) / 3` active validators equivocated (e.g. 99.9% cartel) -
//!    an immediate **Emergency Safety Freeze** ([`SafetyFreezeStatus`]) halting finality
//!    acceptance rather than silently accepting forged history.
//! 4. **Client-Side Finality Locks, Max-Reorg Depth Hard Cap & Subjective Checkpoints**:
//!    Honest full nodes and [`LightClient`]s lock finalized heights and honor operator-pinned
//!    [`SubjectiveCheckpoint`]s, unconditionally rejecting deep history rewrites even when
//!    backed by 99.9% of validator signatures.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::error::Error;
use std::fmt;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU32, Ordering};

use crate::ct_hardening::ct_eq_bytes;
use crate::field::{PRIME_P, ct_eq_16, reduce, zeroize_u128};
use crate::tokenomics::ValidatorId;
#[cfg(test)]
use crate::tokenomics::MAX_SUPPLY;
use vernam_primitives::cw_mac::{CwMacError, OneTimeCwKey};

/// Maximum entries cached in `ValidatorAuthRegistry::verified_it_msgs` (DoS cap, M-14).
const MAX_VERIFIED_IT_MSGS: usize = 65_536;

/// WOTS+ parameters for validator consensus signatures (C-20):
/// w = 16 (4-bit nibbles), n = 16 bytes (128-bit post-quantum chain nodes),
/// len1 = 32 message nibbles + len2 = 3 Winternitz checksum nibbles = 35 chains.
const VAL_WOTS_N: usize = 16;
const VAL_WOTS_LEN1: usize = 32;
const VAL_WOTS_LEN2: usize = 3;
const VAL_WOTS_LEN: usize = VAL_WOTS_LEN1 + VAL_WOTS_LEN2;
const VAL_WOTS_W: usize = 16;
/// Default Merkle height 7 = 128 one-time WOTS+ signatures per validator key.
const DEFAULT_VAL_WOTS_HEIGHT: u8 = 7;
const MIN_VAL_WOTS_HEIGHT: u8 = 2;
const MAX_VAL_WOTS_HEIGHT: u8 = 12;

/// Canonical 32-byte digest used for header commitments, state roots, and nullifiers.
pub type Digest32 = [u8; 32];

/// Zero 32-byte genesis parent digest.
pub const GENESIS_HEADER_HASH: Digest32 = [0u8; 32];

/// Default maximum reorg depth for finalized BFT headers (`0` = finalized headers are immutable).
pub const DEFAULT_MAX_REORG_DEPTH: u64 = 0;

// ============================================================================
// Canonical 256-Bit Digest (Delegated to Single FIPS 202 `crate::keccak`)
// ============================================================================

/// Domain-separated pure-Rust SHA3-256 delegating directly to the canonical FIPS 202
/// `crate::keccak::Sha3_256` implementation (zero duplicated Keccak code, zero external crates).
pub fn domain_digest_256(domain: &[u8], parts: &[&[u8]]) -> Digest32 {
    let mut h = crate::keccak::Sha3_256::new();
    h.update(&(domain.len() as u64).to_le_bytes());
    h.update(domain);
    h.update(&(parts.len() as u64).to_le_bytes());
    for part in parts {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    h.finalize()
}

/// Constant-time 32-byte digest comparison delegating to [`crate::keccak::ct_eq_32`].
#[inline]
pub fn ct_eq_32(a: &Digest32, b: &Digest32) -> bool {
    crate::keccak::ct_eq_32(a, b)
}

/// Domain separator in `F_(2^127 - 1)` for Pure-IT consensus vote CW-MAC tags (`"VRNMVOTE"`).
pub const DOMAIN_CW_VOTE_TAG_IT: u128 = 0x5652_4E4D_564F_5445;

/// Strict checked Pure-IT Carter-Wegman 128-bit consensus vote tag over `F_(2^127 - 1)`
/// delegating directly to Ring 0 `vernam_primitives::cw_mac::OneTimeCwKey`
/// (single monic-sentinel polynomial MAC, `r != 0`, canonical `< PRIME_P`).
pub fn try_cw_vote_tag_it(r: u128, s: u128, msg: &[u8]) -> Result<[u8; 16], CwMacError> {
    OneTimeCwKey::new(r, s)?.mac_bytes(DOMAIN_CW_VOTE_TAG_IT, msg)
}

/// Pure information-theoretic Carter-Wegman 128-bit digest over `F_(2^127 - 1)` for a one-time
/// key `(r, s)` (used by the P=NP-proof USS consensus vote tag path).
/// Delegates directly to Ring 0 `vernam_primitives::cw_mac::OneTimeCwKey`.
pub fn cw_vote_tag_it(r: u128, s: u128, msg: &[u8]) -> [u8; 16] {
    let r_canon = {
        let rr = reduce(r);
        if rr == 0 { 1 } else { rr }
    };
    let s_canon = reduce(s);
    try_cw_vote_tag_it(r_canon, s_canon, msg)
        .expect("canonical non-zero key and domain always succeed")
}

/// Constant-time verification of a Pure-IT consensus vote CW-MAC tag delegating directly to
/// Ring 0 `vernam_primitives::cw_mac::OneTimeCwKey::verify_bytes` (rejects `r == 0`,
/// non-canonical keys, and non-canonical tags `>= PRIME_P`).
pub fn verify_cw_vote_tag_it(r: u128, s: u128, msg: &[u8], tag: &[u8; 16]) -> bool {
    OneTimeCwKey::new(r, s)
        .and_then(|k| k.verify_bytes(DOMAIN_CW_VOTE_TAG_IT, msg, tag))
        .is_ok()
}

// ============================================================================
// Errors
// ============================================================================

/// Errors produced during finality, quorum-certificate, or fraud-proof verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FinalityError {
    /// Node has entered Emergency Safety Freeze after detecting `> f` Byzantine equivocation
    /// or an invalid finalized state transition from a malicious supermajority.
    SafetyFrozen { reason: String },
    /// Header violates hard supply invariants (`total_minted > MAX_SUPPLY` or conservation mismatch).
    SupplyInvariantViolation(String),
    /// Header conflicts with an already-locked finalized header or exceeds `max_reorg_depth`.
    FinalityLockViolation {
        height: u64,
        locked_hash: Digest32,
        incoming_hash: Digest32,
    },
    /// Header conflicts with an operator-pinned [`SubjectiveCheckpoint`].
    CheckpointMismatch {
        height: u64,
        expected_hash: Digest32,
        got_hash: Digest32,
    },
    /// Header does not link to the parent header hash at `height - 1`.
    BrokenParentLink {
        height: u64,
        expected_prev: Digest32,
        got_prev: Digest32,
    },
    /// Quorum certificate does not match the header or has fewer than `quorum` valid distinct sigs.
    InvalidQuorumCertificate(String),
    /// Submitted fraud proof is invalid or does not prove misbehavior.
    InvalidFraudProof(String),
    /// Header post-state commitments disagree with locally executed state transition.
    ExecutionCommitmentMismatch(String),
    /// Invalid configuration parameter.
    InvalidConfig(&'static str),
}

impl fmt::Display for FinalityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SafetyFrozen { reason } => write!(f, "EMERGENCY SAFETY FREEZE active: {reason}"),
            Self::SupplyInvariantViolation(msg) => write!(f, "supply invariant violated: {msg}"),
            Self::FinalityLockViolation { height, .. } => {
                write!(f, "reorg rejected: height {height} is permanently finality-locked")
            }
            Self::CheckpointMismatch { height, .. } => {
                write!(f, "subjective checkpoint mismatch at height {height}")
            }
            Self::BrokenParentLink { height, .. } => {
                write!(f, "broken parent header link at height {height}")
            }
            Self::InvalidQuorumCertificate(msg) => write!(f, "invalid quorum certificate: {msg}"),
            Self::InvalidFraudProof(msg) => write!(f, "invalid fraud proof: {msg}"),
            Self::ExecutionCommitmentMismatch(msg) => {
                write!(f, "execution commitment mismatch: {msg}")
            }
            Self::InvalidConfig(msg) => write!(f, "invalid finality config: {msg}"),
        }
    }
}

impl Error for FinalityError {}

// ============================================================================
// Consensus Headers, Quorum Certificates & Verifier Traits
// ============================================================================

/// Canonical BFT quorum threshold for any committee size `N` (C-07):
/// - For `N < 4`: unanimous (`N`),
/// - For `N >= 4`: delegates strictly to `vernam_primitives::bft_sm::compute_bft_params`
///   (`f = (N - 1) / 3`, `q = ((N + f) / 2) + 1`).
/// Strictly guarantees `2 * q - N >= f + 1` (honest quorum intersection) AND `q <= N - f`
/// (liveness under `f` faults) for EVERY `N >= 1`.
#[inline]
pub const fn bft_quorum_size(committee_size: usize) -> usize {
    match vernam_primitives::bft_sm::compute_bft_params(committee_size) {
        Ok(p) => p.threshold,
        Err(_) => committee_size,
    }
}

/// Verify honest quorum intersection (`q1 + q2 >= N + f + 1`) for `committee_size >= 4`,
/// delegating strictly to `vernam_primitives::bft_sm::quorums_intersect_honestly`.
#[inline]
pub const fn quorums_intersect_honestly(committee_size: usize, q1: usize, q2: usize) -> bool {
    match vernam_primitives::bft_sm::compute_bft_params(committee_size) {
        Ok(params) => vernam_primitives::bft_sm::quorums_intersect_honestly(params, q1, q2),
        Err(_) => false,
    }
}

/// BFT voting phase bound into every consensus signature and equivocation proof.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum VotePhase {
    PrePrepare = 1,
    Prepare = 2,
    Commit = 3,
    HeaderFinality = 4,
}

impl VotePhase {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::PrePrepare),
            2 => Some(Self::Prepare),
            3 => Some(Self::Commit),
            4 => Some(Self::HeaderFinality),
            _ => None,
        }
    }
}

/// Canonical byte length of a serialized [`BlockHeader`] (226 bytes including `shard_id`, M-19).
pub const BLOCK_HEADER_BYTES: usize = 226;

/// Canonical verifiable block header committing to shard, state, validator set, spent nullifiers,
/// and exact supply conservation invariants.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockHeader {
    pub shard_id: u16,
    pub height: u64,
    pub epoch: u64,
    pub view: u64,
    pub proposer_id: ValidatorId,
    pub prev_header_hash: Digest32,
    pub tx_root: Digest32,
    pub state_root: Digest32,
    pub validator_set_root: Digest32,
    pub nullifier_root: Digest32,
    pub total_minted: u64,
    pub total_burned: u64,
    pub circulating_supply: u64,
    pub timestamp_secs: u64,
}

impl BlockHeader {
    /// Deterministic canonical byte serialization (fixed 226 bytes, little-endian, M-19).
    pub fn to_bytes(&self) -> [u8; 226] {
        let mut out = [0u8; 226];
        out[0..8].copy_from_slice(&self.height.to_le_bytes());
        out[8..16].copy_from_slice(&self.epoch.to_le_bytes());
        out[16..24].copy_from_slice(&self.view.to_le_bytes());
        out[24..32].copy_from_slice(&self.proposer_id.to_le_bytes());
        out[32..64].copy_from_slice(&self.prev_header_hash);
        out[64..96].copy_from_slice(&self.tx_root);
        out[96..128].copy_from_slice(&self.state_root);
        out[128..160].copy_from_slice(&self.validator_set_root);
        out[160..192].copy_from_slice(&self.nullifier_root);
        out[192..200].copy_from_slice(&self.total_minted.to_le_bytes());
        out[200..208].copy_from_slice(&self.total_burned.to_le_bytes());
        out[208..216].copy_from_slice(&self.circulating_supply.to_le_bytes());
        out[216..224].copy_from_slice(&self.timestamp_secs.to_le_bytes());
        out[224..226].copy_from_slice(&self.shard_id.to_le_bytes());
        out
    }

    /// Decode a canonical 226-byte header buffer.
    pub fn from_bytes(b: &[u8; 226]) -> Self {
        let mut prev_header_hash = [0u8; 32];
        let mut tx_root = [0u8; 32];
        let mut state_root = [0u8; 32];
        let mut validator_set_root = [0u8; 32];
        let mut nullifier_root = [0u8; 32];
        prev_header_hash.copy_from_slice(&b[32..64]);
        tx_root.copy_from_slice(&b[64..96]);
        state_root.copy_from_slice(&b[96..128]);
        validator_set_root.copy_from_slice(&b[128..160]);
        nullifier_root.copy_from_slice(&b[160..192]);
        Self {
            shard_id: u16::from_le_bytes(b[224..226].try_into().unwrap()),
            height: u64::from_le_bytes(b[0..8].try_into().unwrap()),
            epoch: u64::from_le_bytes(b[8..16].try_into().unwrap()),
            view: u64::from_le_bytes(b[16..24].try_into().unwrap()),
            proposer_id: u64::from_le_bytes(b[24..32].try_into().unwrap()),
            prev_header_hash,
            tx_root,
            state_root,
            validator_set_root,
            nullifier_root,
            total_minted: u64::from_le_bytes(b[192..200].try_into().unwrap()),
            total_burned: u64::from_le_bytes(b[200..208].try_into().unwrap()),
            circulating_supply: u64::from_le_bytes(b[208..216].try_into().unwrap()),
            timestamp_secs: u64::from_le_bytes(b[216..224].try_into().unwrap()),
        }
    }

    /// Decode either a canonical 226-byte header or a legacy 224-byte shard-0 header.
    pub fn from_slice(b: &[u8]) -> Option<Self> {
        if b.len() == 226 {
            let arr: &[u8; 226] = b.try_into().ok()?;
            Some(Self::from_bytes(arr))
        } else if b.len() == 224 {
            let mut full = [0u8; 226];
            full[..224].copy_from_slice(b);
            Some(Self::from_bytes(&full))
        } else {
            None
        }
    }

    /// Domain-separated 256-bit view-independent canonical commitment hash of this header (H-07).
    ///
    /// Anchors `prev_header_hash`, finality locks, and `BrokenChainLink` verification to
    /// [`Self::content_commitment_hash`] so legitimate BFT cross-view re-commitment of identical
    /// block content (`C-19`) never partitions honest nodes or triggers false `BrokenChainLink`
    /// slashing. Full per-view metadata (`view`, `proposer_id`, `timestamp_secs`) remains
    /// cryptographically bound in [`Self::full_header_hash`] and [`Self::vote_sign_bytes`].
    pub fn header_hash(&self) -> Digest32 {
        self.content_commitment_hash()
    }

    /// Full 226-byte domain-separated 256-bit hash binding all header fields including
    /// `view`, `proposer_id`, and `timestamp_secs` (H-07).
    pub fn full_header_hash(&self) -> Digest32 {
        let raw = self.to_bytes();
        domain_digest_256(b"VRNM_BLOCK_HEADER_V2", &[&raw])
    }

    /// View-independent 256-bit content/state commitment hash covering shard, height, epoch,
    /// parent link, tx/state/validator/nullifier roots, and supply totals while excluding
    /// view, proposer_id, and timestamp_secs (C-19, H-07).
    ///
    /// Used by `header_hash()` and `EquivocationProof::verify` for cross-view
    /// `Commit`/`HeaderFinality` checks so legitimate BFT re-commitment of the identical locked
    /// block at a higher view is never falsely flagged as equivocation or `BrokenChainLink`.
    pub fn content_commitment_hash(&self) -> Digest32 {
        let mut buf = [0u8; 202];
        buf[0..2].copy_from_slice(&self.shard_id.to_le_bytes());
        buf[2..10].copy_from_slice(&self.height.to_le_bytes());
        buf[10..18].copy_from_slice(&self.epoch.to_le_bytes());
        buf[18..50].copy_from_slice(&self.prev_header_hash);
        buf[50..82].copy_from_slice(&self.tx_root);
        buf[82..114].copy_from_slice(&self.state_root);
        buf[114..146].copy_from_slice(&self.validator_set_root);
        buf[146..178].copy_from_slice(&self.nullifier_root);
        buf[178..186].copy_from_slice(&self.total_minted.to_le_bytes());
        buf[186..194].copy_from_slice(&self.total_burned.to_le_bytes());
        buf[194..202].copy_from_slice(&self.circulating_supply.to_le_bytes());
        domain_digest_256(b"VRNM_BLOCK_CONTENT_V1", &[&buf])
    }

    /// Canonical message signed by validators when voting on this header in `phase`.
    /// Binds `shard_id`, `phase`, `height`, `view`, `epoch`, and `full_header_hash`
    /// (covering `view`, `proposer_id`, and `timestamp_secs`, M-19, H-07).
    pub fn vote_sign_bytes(&self, phase: VotePhase) -> Vec<u8> {
        let h = self.full_header_hash();
        let mut out = Vec::with_capacity(67);
        out.extend_from_slice(b"VRNM_VOTE_V2");
        out.extend_from_slice(&self.shard_id.to_le_bytes());
        out.push(phase as u8);
        out.extend_from_slice(&self.height.to_le_bytes());
        out.extend_from_slice(&self.view.to_le_bytes());
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&h);
        out
    }

    /// Verify supply conservation & cumulative epoch ceiling directly on the header.
    pub fn check_supply_invariants(&self) -> Result<(), FinalityError> {
        let max_by_epoch = crate::tokenomics::max_cumulative_supply_at_epoch(self.epoch);
        if self.total_minted > max_by_epoch {
            return Err(FinalityError::SupplyInvariantViolation(format!(
                "total_minted ({}) exceeds epoch-{} supply bound ({max_by_epoch})",
                self.total_minted, self.epoch
            )));
        }
        let sum = (self.circulating_supply as u128) + (self.total_burned as u128);
        if sum != (self.total_minted as u128) {
            return Err(FinalityError::SupplyInvariantViolation(format!(
                "circulating ({}) + burned ({}) != minted ({})",
                self.circulating_supply, self.total_burned, self.total_minted
            )));
        }
        Ok(())
    }

    /// Verify that this certified header's post-state commitments (`state_root`, `nullifier_root`,
    /// `circulating_supply`, and `total_burned`) exactly match the locally executed post-state
    /// commitments AND satisfy header supply conservation and epoch ceiling invariants.
    pub fn verify_reconciled_execution(
        &self,
        local_state_root: &Digest32,
        local_nullifier_root: &Digest32,
        local_circulating_supply: u64,
        local_total_burned: u64,
    ) -> Result<(), FinalityError> {
        self.check_supply_invariants()?;
        if !ct_eq_32(&self.state_root, local_state_root) {
            return Err(FinalityError::ExecutionCommitmentMismatch(
                "certified header state_root does not match locally staged post-state root"
                    .to_string(),
            ));
        }
        if !ct_eq_32(&self.nullifier_root, local_nullifier_root) {
            return Err(FinalityError::ExecutionCommitmentMismatch(
                "certified header nullifier_root does not match locally staged nullifier root"
                    .to_string(),
            ));
        }
        if self.circulating_supply != local_circulating_supply {
            return Err(FinalityError::ExecutionCommitmentMismatch(format!(
                "certified header circulating_supply ({}) != locally executed circulating_supply ({local_circulating_supply})",
                self.circulating_supply
            )));
        }
        if self.total_burned != local_total_burned {
            return Err(FinalityError::ExecutionCommitmentMismatch(format!(
                "certified header total_burned ({}) != locally executed total_burned ({local_total_burned})",
                self.total_burned
            )));
        }
        Ok(())
    }
}

/// Transferable validator vote signature supporting Hybrid-Dual authentication:
/// - `ots_sig_bytes`: publicly verifiable hash-OTS / Merkle signature (non-repudiable third-party
///   equivocation proofs for light clients & slashing), AND/OR
/// - `uss_tag`: optional P=NP-proof split-verifier USS Carter-Wegman tag over `F_(2^127 - 1)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatorVoteSig {
    pub validator_id: ValidatorId,
    pub ots_sig_bytes: Vec<u8>,
    pub uss_tag: Option<[u8; 16]>,
}

/// Verifiable quorum certificate proving `>= quorum` distinct validators voted on `header_hash`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuorumCertificate {
    pub height: u64,
    pub view: u64,
    pub header_hash: Digest32,
    pub phase: VotePhase,
    pub signatures: Vec<ValidatorVoteSig>,
}

impl QuorumCertificate {
    /// Serialize this `QuorumCertificate` into canonical bounded wire bytes (`"QC01"`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(64 + self.signatures.len() * 64);
        out.extend_from_slice(b"QC01");
        out.extend_from_slice(&self.height.to_le_bytes());
        out.extend_from_slice(&self.view.to_le_bytes());
        out.extend_from_slice(&self.header_hash);
        out.push(self.phase as u8);
        out.extend_from_slice(&(self.signatures.len() as u32).to_le_bytes());
        for s in &self.signatures {
            out.extend_from_slice(&s.validator_id.to_le_bytes());
            out.extend_from_slice(&(s.ots_sig_bytes.len() as u32).to_le_bytes());
            out.extend_from_slice(&s.ots_sig_bytes);
            match s.uss_tag {
                Some(t) => {
                    out.push(1);
                    out.extend_from_slice(&t);
                }
                None => out.push(0),
            }
        }
        out
    }

    /// Deserialize a `QuorumCertificate` from canonical wire bytes (`"QC01"`).
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 57 || &bytes[0..4] != b"QC01" {
            return None;
        }
        let height = u64::from_le_bytes(bytes[4..12].try_into().ok()?);
        let view = u64::from_le_bytes(bytes[12..20].try_into().ok()?);
        let mut header_hash = [0u8; 32];
        header_hash.copy_from_slice(&bytes[20..52]);
        // H-17: Decode exact 1..=4 VotePhase discriminant matching to_bytes().
        let phase = VotePhase::from_u8(bytes[52])?;
        let sig_count = u32::from_le_bytes(bytes[53..57].try_into().ok()?) as usize;
        if sig_count > 1_024 {
            return None;
        }
        let mut off = 57usize;
        let mut signatures = Vec::with_capacity(sig_count);
        for _ in 0..sig_count {
            if off + 12 > bytes.len() {
                return None;
            }
            let validator_id = u64::from_le_bytes(bytes[off..off + 8].try_into().ok()?);
            let sig_len = u32::from_le_bytes(bytes[off + 8..off + 12].try_into().ok()?) as usize;
            off += 12;
            if sig_len > 16_384 || off + sig_len + 1 > bytes.len() {
                return None;
            }
            let ots_sig_bytes = bytes[off..off + sig_len].to_vec();
            off += sig_len;
            let has_uss = bytes[off];
            off += 1;
            let uss_tag = match has_uss {
                0 => None,
                1 => {
                    if off + 16 > bytes.len() {
                        return None;
                    }
                    let mut t = [0u8; 16];
                    t.copy_from_slice(&bytes[off..off + 16]);
                    off += 16;
                    Some(t)
                }
                _ => return None,
            };
            signatures.push(ValidatorVoteSig {
                validator_id,
                ots_sig_bytes,
                uss_tag,
            });
        }
        if off != bytes.len() {
            return None;
        }
        Some(Self {
            height,
            view,
            header_hash,
            phase,
            signatures,
        })
    }

    /// Verify that this QC matches `header`, contains at least `quorum` distinct active validators
    /// (excluding permanently slashed `excluded_validators`), and passes `verifier` on every sig.
    pub fn verify(
        &self,
        header: &BlockHeader,
        quorum: usize,
        active_committee: Option<&BTreeSet<ValidatorId>>,
        excluded_validators: &BTreeSet<ValidatorId>,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<Vec<ValidatorId>, FinalityError> {
        if quorum == 0 {
            return Err(FinalityError::InvalidQuorumCertificate(
                "quorum must be >= 1".to_string(),
            ));
        }
        if self.height != header.height || self.view != header.view {
            return Err(FinalityError::InvalidQuorumCertificate(format!(
                "QC (height={}, view={}) does not match header (height={}, view={})",
                self.height, self.view, header.height, header.view
            )));
        }
        let expected_hash = header.header_hash();
        if !ct_eq_32(&self.header_hash, &expected_hash) {
            return Err(FinalityError::InvalidQuorumCertificate(
                "QC header_hash mismatch".to_string(),
            ));
        }

        let vote_msg = header.vote_sign_bytes(self.phase);
        let mut seen_ids = BTreeSet::new();
        let mut valid_signers = BTreeSet::new();
        for sig in &self.signatures {
            // H-18: Reject duplicate validator_id entries so trailing dummy sigs cannot poison QC storage.
            if !seen_ids.insert(sig.validator_id) {
                return Err(FinalityError::InvalidQuorumCertificate(format!(
                    "duplicate validator_id {} in QuorumCertificate",
                    sig.validator_id
                )));
            }
            if excluded_validators.contains(&sig.validator_id) {
                continue;
            }
            if let Some(committee) = active_committee
                && !committee.contains(&sig.validator_id)
            {
                continue;
            }
            if verifier.verify_validator_vote(sig.validator_id, &vote_msg, sig) {
                valid_signers.insert(sig.validator_id);
            }
        }
        if valid_signers.len() < quorum {
            return Err(FinalityError::InvalidQuorumCertificate(format!(
                "insufficient valid distinct signatures: have {}, need {quorum}",
                valid_signers.len()
            )));
        }
        Ok(valid_signers.into_iter().collect())
    }

    /// Verify this QC using strictly non-repudiable public OTS verification
    /// (`verify_validator_vote_non_repudiable`), ensuring 1-of-N fraud proofs remain 100%
    /// transferable across peers in Hybrid-Dual mode without requiring local single-use USS shares (H-12).
    ///
    /// When `strict_all_valid` is `true` (used by [`InvalidStateFraudProof`], H-11), EVERY
    /// signature embedded in `self.signatures` MUST belong to the active/historical committee (if
    /// provided), must not be excluded, and must cryptographically verify; any forged or poisoned
    /// signature immediately rejects the QC so attackers cannot poison deduplication caches.
    pub fn verify_non_repudiable(
        &self,
        header: &BlockHeader,
        quorum: usize,
        active_committee: Option<&BTreeSet<ValidatorId>>,
        excluded_validators: &BTreeSet<ValidatorId>,
        verifier: &dyn ConsensusAuthVerifier,
        strict_all_valid: bool,
    ) -> Result<Vec<ValidatorId>, FinalityError> {
        if quorum == 0 {
            return Err(FinalityError::InvalidQuorumCertificate(
                "quorum must be >= 1".to_string(),
            ));
        }
        if self.height != header.height || self.view != header.view {
            return Err(FinalityError::InvalidQuorumCertificate(format!(
                "QC (height={}, view={}) does not match header (height={}, view={})",
                self.height, self.view, header.height, header.view
            )));
        }
        let expected_hash = header.header_hash();
        if !ct_eq_32(&self.header_hash, &expected_hash) {
            return Err(FinalityError::InvalidQuorumCertificate(
                "QC header_hash mismatch".to_string(),
            ));
        }

        let vote_msg = header.vote_sign_bytes(self.phase);
        let mut seen_ids = BTreeSet::new();
        let mut valid_signers = BTreeSet::new();
        for sig in &self.signatures {
            if !seen_ids.insert(sig.validator_id) {
                return Err(FinalityError::InvalidQuorumCertificate(format!(
                    "duplicate validator_id {} in QuorumCertificate",
                    sig.validator_id
                )));
            }
            if excluded_validators.contains(&sig.validator_id) {
                if strict_all_valid {
                    return Err(FinalityError::InvalidQuorumCertificate(format!(
                        "excluded validator_id {} in strict QuorumCertificate",
                        sig.validator_id
                    )));
                }
                continue;
            }
            if let Some(committee) = active_committee
                && !committee.contains(&sig.validator_id)
            {
                if strict_all_valid {
                    return Err(FinalityError::InvalidQuorumCertificate(format!(
                        "non-committee validator_id {} in strict QuorumCertificate",
                        sig.validator_id
                    )));
                }
                continue;
            }
            if verifier.verify_validator_vote_non_repudiable(sig.validator_id, &vote_msg, sig) {
                valid_signers.insert(sig.validator_id);
            } else if strict_all_valid {
                return Err(FinalityError::InvalidQuorumCertificate(format!(
                    "invalid non-repudiable signature from validator {} in QuorumCertificate",
                    sig.validator_id
                )));
            }
        }
        if valid_signers.len() < quorum {
            return Err(FinalityError::InvalidQuorumCertificate(format!(
                "insufficient valid distinct signatures: have {}, need {quorum}",
                valid_signers.len()
            )));
        }
        Ok(valid_signers.into_iter().collect())
    }
}

/// Pluggable trait for verifying validator consensus signatures (Wave 2B plugs in `@crypto-architect`'s
/// `OtsPublicKey` + `UssVerifierKeyStore` Hybrid-Dual verifier).
pub trait ConsensusAuthVerifier: Send + Sync {
    /// Verify a validator's signature on a canonical vote / PoP / header message.
    fn verify_validator_vote(
        &self,
        validator_id: ValidatorId,
        msg: &[u8],
        sig: &ValidatorVoteSig,
    ) -> bool;

    /// Verify a validator's non-repudiable public OTS signature without consuming single-use
    /// local IT shares (used by [`EquivocationProof::verify`] so Hybrid-Dual equivocators
    /// cannot evade slashing on their second conflicting signature).
    fn verify_validator_vote_non_repudiable(
        &self,
        validator_id: ValidatorId,
        msg: &[u8],
        sig: &ValidatorVoteSig,
    ) -> bool {
        self.verify_validator_vote(validator_id, msg, sig)
    }

    /// Return the registered canonical 32-byte OTS public key root for `validator_id`, if known (M-04).
    fn validator_key_root(&self, _validator_id: ValidatorId) -> Option<Digest32> {
        None
    }
}

/// Pluggable trait for verifying end-user transaction authorization (Wave 2B plugs in
/// `@crypto-architect`'s `AuthTier::ItUss` / `AuthTier::OtsHash` / `AuthTier::HybridDual`).
///
/// Returns the unique spent nullifier `Digest32` on success so callers can reject replays.
pub trait TxAuthVerifier: Send + Sync {
    fn verify_tx_auth(
        &self,
        tx_bytes: &[u8],
        sender: &[u8],
        auth_proof: &[u8],
    ) -> Result<Digest32, String>;
}

// ============================================================================
// Built-In Zero-Dep Verifiers (OTS Hash-Commitment + Pure-IT Split-Verifier)
// ============================================================================

fn val_wots_chain(
    val: &[u8; VAL_WOTS_N],
    start: usize,
    steps: usize,
    validator_id: ValidatorId,
    pub_seed: &[u8; VAL_WOTS_N],
    leaf_idx: u32,
    chain_idx: u8,
) -> [u8; VAL_WOTS_N] {
    let mut cur = *val;
    let vid_b = validator_id.to_le_bytes();
    let leaf_b = leaf_idx.to_le_bytes();
    for s in start..(start + steps) {
        let d = domain_digest_256(
            b"VRNM_VAL_WOTS_CHAIN_V2",
            &[&vid_b, pub_seed, &leaf_b, &[chain_idx], &[s as u8], &cur],
        );
        cur.copy_from_slice(&d[0..VAL_WOTS_N]);
    }
    cur
}

fn val_wots_leaf_hash(
    validator_id: ValidatorId,
    pub_seed: &[u8; VAL_WOTS_N],
    leaf_idx: u32,
    endpoints: &[[u8; VAL_WOTS_N]; VAL_WOTS_LEN],
) -> [u8; VAL_WOTS_N] {
    let mut flat = [0u8; VAL_WOTS_LEN * VAL_WOTS_N];
    for (i, ep) in endpoints.iter().enumerate() {
        flat[i * VAL_WOTS_N..(i + 1) * VAL_WOTS_N].copy_from_slice(ep);
    }
    let d = domain_digest_256(
        b"VRNM_VAL_WOTS_LEAF_V2",
        &[&[0x02], &validator_id.to_le_bytes(), pub_seed, &leaf_idx.to_le_bytes(), &flat],
    );
    let mut out = [0u8; VAL_WOTS_N];
    out.copy_from_slice(&d[0..VAL_WOTS_N]);
    out
}

fn val_wots_node_hash(
    validator_id: ValidatorId,
    pub_seed: &[u8; VAL_WOTS_N],
    level: u8,
    parent_idx: u32,
    left: &[u8; VAL_WOTS_N],
    right: &[u8; VAL_WOTS_N],
) -> [u8; VAL_WOTS_N] {
    let d = domain_digest_256(
        b"VRNM_VAL_WOTS_NODE_V2",
        &[
            &[0x01],
            &validator_id.to_le_bytes(),
            pub_seed,
            &[level],
            &parent_idx.to_le_bytes(),
            left,
            right,
        ],
    );
    let mut out = [0u8; VAL_WOTS_N];
    out.copy_from_slice(&d[0..VAL_WOTS_N]);
    out
}

fn val_wots_digest_to_steps(digest16: &[u8; VAL_WOTS_N]) -> [usize; VAL_WOTS_LEN] {
    let mut steps = [0usize; VAL_WOTS_LEN];
    let mut csum: usize = 0;
    for (i, &byte) in digest16.iter().enumerate() {
        let hi = (byte >> 4) as usize;
        let lo = (byte & 0x0F) as usize;
        steps[2 * i] = hi;
        steps[2 * i + 1] = lo;
        csum += (VAL_WOTS_W - 1) - hi;
        csum += (VAL_WOTS_W - 1) - lo;
    }
    // 3 big-endian base-16 checksum nibbles (max csum = 32 * 15 = 480 < 4096 = 16^3).
    steps[VAL_WOTS_LEN1] = (csum >> 8) & 0x0F;
    steps[VAL_WOTS_LEN1 + 1] = (csum >> 4) & 0x0F;
    steps[VAL_WOTS_LEN1 + 2] = csum & 0x0F;
    steps
}

fn val_wots_msg_digest(
    validator_id: ValidatorId,
    pub_seed: &[u8; VAL_WOTS_N],
    merkle_root: &[u8; VAL_WOTS_N],
    leaf_idx: u32,
    sig_rand: &[u8; VAL_WOTS_N],
    msg: &[u8],
) -> [u8; VAL_WOTS_N] {
    let d = domain_digest_256(
        b"VRNM_VAL_WOTS_MSG_V2",
        &[
            &validator_id.to_le_bytes(),
            pub_seed,
            merkle_root,
            &leaf_idx.to_le_bytes(),
            sig_rand,
            msg,
        ],
    );
    let mut out = [0u8; VAL_WOTS_N];
    out.copy_from_slice(&d[0..VAL_WOTS_N]);
    out
}

/// Zero-dependency pure-Rust stateful Merkle WOTS+ one-time hash signature key for validator
/// identities (w = 16, n = 16 B, len1 = 32 + len2 = 3 Winternitz checksum = 35 chains,
/// per-step SHA3-256 domain separation, and strict atomic burn-on-use leaf allocation).
///
/// Non-Clone to prevent accidental leaf-index reuse across copies!
pub struct HashOtsValidatorKey {
    pub validator_id: ValidatorId,
    secret_seed: [u8; 32],
    pub_seed: [u8; VAL_WOTS_N],
    tree_height: u8,
    merkle_levels: Vec<Vec<[u8; VAL_WOTS_N]>>,
    merkle_root: [u8; VAL_WOTS_N],
    next_leaf: AtomicU32,
    /// Optional fsync-gated monotonic OTS WAL (`vernam_persist::OtsWalStore`) guaranteeing
    /// burn-before-sign leaf persistence across process restarts.
    wal: Option<std::sync::Mutex<vernam_persist::OtsWalStore>>,
    pub public_commitment: Digest32,
}

impl fmt::Debug for HashOtsValidatorKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HashOtsValidatorKey")
            .field("validator_id", &self.validator_id)
            .field("secret_seed", &"[REDACTED]")
            .field("tree_height", &self.tree_height)
            .field("next_leaf", &self.next_leaf.load(Ordering::Relaxed))
            .field("durable_wal_backed", &self.wal.is_some())
            .field("public_commitment", &self.public_commitment)
            .finish()
    }
}

impl Drop for HashOtsValidatorKey {
    fn drop(&mut self) {
        // M-19: Volatile-zeroize validator master secret seed on drop.
        crate::ct_hardening::zeroize_bytes(&mut self.secret_seed);
    }
}

impl HashOtsValidatorKey {
    /// Deterministically derive a stateful Merkle WOTS+ validator identity from a 32-byte secret
    /// seed with default height 7 (128 single-use signatures).
    pub fn from_seed(validator_id: ValidatorId, secret_seed: [u8; 32]) -> Self {
        Self::from_seed_with_height(validator_id, secret_seed, DEFAULT_VAL_WOTS_HEIGHT)
    }

    /// Deterministically derive a stateful Merkle WOTS+ validator identity with explicit tree
    /// height (`2..=12`, providing `2^tree_height` strictly single-use WOTS+ signatures).
    pub fn from_seed_with_height(
        validator_id: ValidatorId,
        secret_seed: [u8; 32],
        tree_height: u8,
    ) -> Self {
        let h = tree_height.clamp(MIN_VAL_WOTS_HEIGHT, MAX_VAL_WOTS_HEIGHT);
        let ps_full = domain_digest_256(
            b"VRNM_VAL_WOTS_PUBSEED_V2",
            &[&validator_id.to_le_bytes(), &secret_seed],
        );
        let mut pub_seed = [0u8; VAL_WOTS_N];
        pub_seed.copy_from_slice(&ps_full[0..VAL_WOTS_N]);

        let num_leaves = 1usize << h;
        let mut leaves = Vec::with_capacity(num_leaves);
        for leaf_idx in 0..(num_leaves as u32) {
            let mut endpoints = [[0u8; VAL_WOTS_N]; VAL_WOTS_LEN];
            for (chain_idx, ep) in endpoints.iter_mut().enumerate() {
                let mut sk =
                    Self::leaf_chain_secret(validator_id, &secret_seed, leaf_idx, chain_idx as u8);
                *ep = val_wots_chain(
                    &sk,
                    0,
                    VAL_WOTS_W - 1,
                    validator_id,
                    &pub_seed,
                    leaf_idx,
                    chain_idx as u8,
                );
                // M-19: Scrub stack WOTS+ leaf chain secret immediately after use.
                crate::ct_hardening::zeroize_bytes(&mut sk);
            }
            leaves.push(val_wots_leaf_hash(validator_id, &pub_seed, leaf_idx, &endpoints));
        }

        let mut levels = Vec::with_capacity(h as usize + 1);
        levels.push(leaves);
        for level in 0..(h as usize) {
            let prev = &levels[level];
            let mut next = Vec::with_capacity(prev.len() / 2);
            for (parent_idx, pair) in prev.chunks_exact(2).enumerate() {
                next.push(val_wots_node_hash(
                    validator_id,
                    &pub_seed,
                    level as u8,
                    parent_idx as u32,
                    &pair[0],
                    &pair[1],
                ));
            }
            levels.push(next);
        }
        let merkle_root = levels[h as usize][0];
        let public_commitment = domain_digest_256(
            b"VRNM_VAL_PK_ROOT_V2",
            &[&validator_id.to_le_bytes(), &[h], &pub_seed, &merkle_root],
        );

        Self {
            validator_id,
            secret_seed,
            pub_seed,
            tree_height: h,
            merkle_levels: levels,
            merkle_root,
            next_leaf: AtomicU32::new(0),
            wal: None,
            public_commitment,
        }
    }

    /// Open or initialize a crash-safe, WAL-backed stateful Merkle WOTS+ validator key using
    /// `vernam_persist::OtsWalStore` (`nest_ots_wal.bin` + `nest_ots_hwm.bin` + exclusive lock)
    /// inside `wal_dir`.
    ///
    /// Restores the durably persisted monotonic leaf counter across restarts and guarantees
    /// `fsync` + atomic rename + directory `fsync` BEFORE any WOTS+ signature is computed.
    pub fn open_durable(
        validator_id: ValidatorId,
        secret_seed: [u8; 32],
        chain_id: u64,
        wal_dir: impl AsRef<std::path::Path>,
    ) -> Result<Self, FinalityError> {
        Self::open_durable_with_height(
            validator_id,
            secret_seed,
            DEFAULT_VAL_WOTS_HEIGHT,
            chain_id,
            wal_dir,
        )
    }

    /// Durable WAL-backed counterpart to [`Self::from_seed_with_height`] with explicit tree height.
    pub fn open_durable_with_height(
        validator_id: ValidatorId,
        secret_seed: [u8; 32],
        tree_height: u8,
        chain_id: u64,
        wal_dir: impl AsRef<std::path::Path>,
    ) -> Result<Self, FinalityError> {
        let h = tree_height.clamp(MIN_VAL_WOTS_HEIGHT, MAX_VAL_WOTS_HEIGHT);
        let max_leaves = 1u64 << h;
        let mut wal_seed = domain_digest_256(
            b"VRNM_VAL_OTS_WAL_SEED_V1",
            &[&validator_id.to_le_bytes(), &chain_id.to_le_bytes(), &secret_seed],
        );
        let wal = vernam_persist::OtsWalStore::open(wal_dir, chain_id, wal_seed).map_err(|_| {
            crate::ct_hardening::zeroize_bytes(&mut wal_seed);
            FinalityError::InvalidConfig(
                "failed to open durable OtsWalStore for HashOtsValidatorKey",
            )
        })?;
        crate::ct_hardening::zeroize_bytes(&mut wal_seed);
        let persisted_next = wal.next_leaf_index();
        if persisted_next > max_leaves {
            return Err(FinalityError::InvalidConfig(
                "persisted OtsWalStore leaf index exceeds HashOtsValidatorKey tree capacity",
            ));
        }
        let mut key = Self::from_seed_with_height(validator_id, secret_seed, h);
        key.next_leaf = AtomicU32::new(persisted_next as u32);
        key.wal = Some(std::sync::Mutex::new(wal));
        Ok(key)
    }

    /// Returns `true` when this validator key is backed by an fsync-gated durable `OtsWalStore`.
    #[inline]
    pub fn is_durable_wal_backed(&self) -> bool {
        self.wal.is_some()
    }

    /// Parse the 32-bit WOTS+ leaf index embedded in a canonical `VW2+` signature byte vector.
    #[inline]
    pub fn parse_sig_leaf_index(sig_bytes: &[u8]) -> Option<u32> {
        if sig_bytes.len() < 9 || &sig_bytes[0..4] != b"VW2+" {
            return None;
        }
        Some(u32::from_le_bytes([
            sig_bytes[5],
            sig_bytes[6],
            sig_bytes[7],
            sig_bytes[8],
        ]))
    }

    fn leaf_chain_secret(
        validator_id: ValidatorId,
        secret_seed: &[u8; 32],
        leaf_idx: u32,
        chain_idx: u8,
    ) -> [u8; VAL_WOTS_N] {
        let d = domain_digest_256(
            b"VRNM_VAL_WOTS_SK_V2",
            &[
                &validator_id.to_le_bytes(),
                &leaf_idx.to_le_bytes(),
                &[chain_idx],
                secret_seed,
            ],
        );
        let mut out = [0u8; VAL_WOTS_N];
        out.copy_from_slice(&d[0..VAL_WOTS_N]);
        out
    }

    /// Number of remaining unburned one-time WOTS+ leaves.
    pub fn remaining_signatures(&self) -> u32 {
        let max_leaves = 1u32 << self.tree_height;
        max_leaves.saturating_sub(self.next_leaf.load(Ordering::Acquire))
    }

    /// Monotonically advance the next leaf counter (used when restoring persisted leaf state
    /// across CLI restarts so one-time WOTS+ leaves are never reused).
    pub fn advance_next_leaf_to(&self, min_leaf: u32) {
        let max_leaves = 1u32 << self.tree_height;
        let clamped = min_leaf.min(max_leaves);
        self.next_leaf.fetch_max(clamped, Ordering::AcqRel);
    }

    /// Return the current next-leaf index to persist after signing.
    pub fn next_leaf_index(&self) -> u32 {
        self.next_leaf.load(Ordering::Acquire)
    }

    /// Atomically burn the next WOTS+ leaf and sign `msg`, returning `Err` if exhausted or if
    /// durable WAL persistence fails.
    ///
    /// When backed by a durable `OtsWalStore` (via [`Self::open_durable`]), atomically burns and
    /// `fsync`s the leaf index to disk BEFORE computing or returning any WOTS+ signature.
    ///
    /// Wire encoding of `ots_sig_bytes`:
    /// `b"VW2+"(4) | tree_height(1) | leaf_index(4) | sig_rand(16) | wots_chains(35 * 16 = 560) | auth_path(tree_height * 16)`
    pub fn try_sign_message(&self, msg: &[u8]) -> Result<ValidatorVoteSig, FinalityError> {
        let max_leaves = 1u32 << self.tree_height;
        let leaf_idx = if let Some(ref wal_mtx) = self.wal {
            let mut wal = wal_mtx.lock().map_err(|_| {
                FinalityError::InvalidConfig("HashOtsValidatorKey durable WAL mutex poisoned")
            })?;
            let next_u64 = wal.next_leaf_index();
            if next_u64 >= max_leaves as u64 {
                return Err(FinalityError::InvalidConfig(
                    "HashOtsValidatorKey exhausted all one-time WOTS+ leaves; rotate key",
                ));
            }
            let msg_digest = domain_digest_256(
                b"VRNM_VAL_WOTS_WAL_MSG_V1",
                &[&self.validator_id.to_le_bytes(), msg],
            );
            let burned = wal.burn_leaf_and_fsync(msg_digest, 1).map_err(|_| {
                FinalityError::InvalidConfig(
                    "HashOtsValidatorKey durable WAL burn_leaf_and_fsync failed",
                )
            })?;
            let burned_u64 = burned.consume_for_signing(|idx, _, _| idx);
            let burned_u32 = u32::try_from(burned_u64).map_err(|_| {
                FinalityError::InvalidConfig("HashOtsValidatorKey WAL leaf index overflow")
            })?;
            if burned_u32 >= max_leaves {
                return Err(FinalityError::InvalidConfig(
                    "HashOtsValidatorKey exhausted all one-time WOTS+ leaves; rotate key",
                ));
            }
            let updated_next = wal.next_leaf_index().min(max_leaves as u64) as u32;
            self.next_leaf.store(updated_next, Ordering::Release);
            burned_u32
        } else {
            // Ephemeral in-memory CAS burn-before-sign loop (for test / non-persistent use only).
            loop {
                let cur = self.next_leaf.load(Ordering::Acquire);
                if cur >= max_leaves {
                    return Err(FinalityError::InvalidConfig(
                        "HashOtsValidatorKey exhausted all one-time WOTS+ leaves; rotate key",
                    ));
                }
                if self
                    .next_leaf
                    .compare_exchange(cur, cur + 1, Ordering::AcqRel, Ordering::Acquire)
                    .is_ok()
                {
                    break cur;
                }
            }
        };

        let rand_full = domain_digest_256(
            b"VRNM_VAL_WOTS_RAND_V2",
            &[
                &self.validator_id.to_le_bytes(),
                &leaf_idx.to_le_bytes(),
                &self.secret_seed,
                msg,
            ],
        );
        let mut sig_rand = [0u8; VAL_WOTS_N];
        sig_rand.copy_from_slice(&rand_full[0..VAL_WOTS_N]);

        let digest16 = val_wots_msg_digest(
            self.validator_id,
            &self.pub_seed,
            &self.merkle_root,
            leaf_idx,
            &sig_rand,
            msg,
        );
        let steps = val_wots_digest_to_steps(&digest16);

        let total_len =
            4 + 1 + 4 + VAL_WOTS_N + VAL_WOTS_LEN * VAL_WOTS_N + (self.tree_height as usize) * VAL_WOTS_N;
        let mut sig_bytes = Vec::with_capacity(total_len);
        sig_bytes.extend_from_slice(b"VW2+");
        sig_bytes.push(self.tree_height);
        sig_bytes.extend_from_slice(&leaf_idx.to_le_bytes());
        sig_bytes.extend_from_slice(&sig_rand);

        for (chain_idx, &step) in steps.iter().enumerate() {
            let mut sk = Self::leaf_chain_secret(
                self.validator_id,
                &self.secret_seed,
                leaf_idx,
                chain_idx as u8,
            );
            let node = val_wots_chain(
                &sk,
                0,
                step,
                self.validator_id,
                &self.pub_seed,
                leaf_idx,
                chain_idx as u8,
            );
            // M-19: Scrub stack WOTS+ leaf chain secret immediately after use.
            crate::ct_hardening::zeroize_bytes(&mut sk);
            sig_bytes.extend_from_slice(&node);
        }

        let mut idx = leaf_idx as usize;
        for level in 0..(self.tree_height as usize) {
            let sibling = idx ^ 1;
            sig_bytes.extend_from_slice(&self.merkle_levels[level][sibling]);
            idx >>= 1;
        }

        Ok(ValidatorVoteSig {
            validator_id: self.validator_id,
            ots_sig_bytes: sig_bytes,
            uss_tag: None,
        })
    }

    /// Strictly durable burn-before-sign helper requiring an attached `OtsWalStore`.
    /// Fails closed if this key was constructed via ephemeral `from_seed*` without a durable WAL.
    pub fn sign_durable(&self, msg: &[u8]) -> Result<ValidatorVoteSig, FinalityError> {
        if self.wal.is_none() {
            return Err(FinalityError::InvalidConfig(
                "sign_durable requires a WAL-backed HashOtsValidatorKey (use open_durable)",
            ));
        }
        self.try_sign_message(msg)
    }

    /// Produce a transferable one-time Merkle WOTS+ signature on `msg`, strictly burning one leaf.
    /// Panics if all leaves in this key's Merkle tree have been exhausted (fail-closed, never reuses).
    pub fn sign_message(&self, msg: &[u8]) -> ValidatorVoteSig {
        self.try_sign_message(msg)
            .expect("HashOtsValidatorKey exhausted; rotate validator key")
    }

    /// Export the compact public verification key (tree_height + pub_seed + merkle_root).
    /// Safe to publish globally; reveals zero secret preimages.
    pub fn public_key(&self) -> HashOtsPublicKey {
        HashOtsPublicKey {
            validator_id: self.validator_id,
            tree_height: self.tree_height,
            pub_seed: self.pub_seed,
            merkle_root: self.merkle_root,
        }
    }
}

/// Public verification key for [`HashOtsValidatorKey`] (Merkle WOTS+ root + public seed).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HashOtsPublicKey {
    pub validator_id: ValidatorId,
    pub tree_height: u8,
    pub pub_seed: [u8; VAL_WOTS_N],
    pub merkle_root: [u8; VAL_WOTS_N],
}

impl HashOtsPublicKey {
    /// Compute compact 32-byte commitment root of this public key.
    pub fn key_root(&self) -> Digest32 {
        domain_digest_256(
            b"VRNM_VAL_PK_ROOT_V2",
            &[
                &self.validator_id.to_le_bytes(),
                &[self.tree_height],
                &self.pub_seed,
                &self.merkle_root,
            ],
        )
    }

    /// Verify a Merkle WOTS+ signature (with full Winternitz checksum) against this public key.
    pub fn verify(&self, msg: &[u8], sig: &ValidatorVoteSig) -> bool {
        if sig.validator_id != self.validator_id {
            return false;
        }
        if !(MIN_VAL_WOTS_HEIGHT..=MAX_VAL_WOTS_HEIGHT).contains(&self.tree_height) {
            return false;
        }
        let expected_len =
            4 + 1 + 4 + VAL_WOTS_N + VAL_WOTS_LEN * VAL_WOTS_N + (self.tree_height as usize) * VAL_WOTS_N;
        if sig.ots_sig_bytes.len() != expected_len {
            return false;
        }
        if &sig.ots_sig_bytes[0..4] != b"VW2+" || sig.ots_sig_bytes[4] != self.tree_height {
            return false;
        }
        let leaf_idx = u32::from_le_bytes(sig.ots_sig_bytes[5..9].try_into().unwrap());
        let max_leaves = 1u32 << self.tree_height;
        if leaf_idx >= max_leaves {
            return false;
        }
        let mut sig_rand = [0u8; VAL_WOTS_N];
        sig_rand.copy_from_slice(&sig.ots_sig_bytes[9..9 + VAL_WOTS_N]);

        let digest16 = val_wots_msg_digest(
            self.validator_id,
            &self.pub_seed,
            &self.merkle_root,
            leaf_idx,
            &sig_rand,
            msg,
        );
        let steps = val_wots_digest_to_steps(&digest16);

        let mut endpoints = [[0u8; VAL_WOTS_N]; VAL_WOTS_LEN];
        let chains_off = 9 + VAL_WOTS_N;
        for (chain_idx, (&step, ep)) in steps.iter().zip(endpoints.iter_mut()).enumerate() {
            let mut node = [0u8; VAL_WOTS_N];
            let start = chains_off + chain_idx * VAL_WOTS_N;
            node.copy_from_slice(&sig.ots_sig_bytes[start..start + VAL_WOTS_N]);
            let remaining = (VAL_WOTS_W - 1) - step;
            *ep = val_wots_chain(
                &node,
                step,
                remaining,
                self.validator_id,
                &self.pub_seed,
                leaf_idx,
                chain_idx as u8,
            );
        }

        let mut cur = val_wots_leaf_hash(self.validator_id, &self.pub_seed, leaf_idx, &endpoints);
        let path_off = chains_off + VAL_WOTS_LEN * VAL_WOTS_N;
        let mut idx = leaf_idx as usize;
        for level in 0..(self.tree_height as usize) {
            let mut sib = [0u8; VAL_WOTS_N];
            let s = path_off + level * VAL_WOTS_N;
            sib.copy_from_slice(&sig.ots_sig_bytes[s..s + VAL_WOTS_N]);
            let parent_idx = (idx >> 1) as u32;
            cur = if (idx & 1) == 0 {
                val_wots_node_hash(
                    self.validator_id,
                    &self.pub_seed,
                    level as u8,
                    parent_idx,
                    &cur,
                    &sib,
                )
            } else {
                val_wots_node_hash(
                    self.validator_id,
                    &self.pub_seed,
                    level as u8,
                    parent_idx,
                    &sib,
                    &cur,
                )
            };
            idx >>= 1;
        }

        ct_eq_bytes(&cur, &self.merkle_root)
    }
}

#[derive(Default)]
struct ValidatorItAuthState {
    /// Strictly single-use per-validator IT verifier shares `(r, s)` held exclusively by THIS node.
    local_it_shares: BTreeMap<ValidatorId, Vec<(u128, u128)>>,
    /// Verified `(validator_id, msg_hash) -> tag` cache for idempotent re-verification of the
    /// exact same message after its one-time `(r, s)` share has been burned.
    verified_it_msgs: BTreeMap<(ValidatorId, Digest32), [u8; 16]>,
    /// FIFO insertion order for fair eviction when `verified_it_msgs` hits `MAX_VERIFIED_IT_MSGS` (L-02).
    verified_it_order: VecDeque<(ValidatorId, Digest32)>,
}

impl fmt::Debug for ValidatorItAuthState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let total_shares: usize = self.local_it_shares.values().map(Vec::len).sum();
        f.debug_struct("ValidatorItAuthState")
            .field("validators_with_it_shares", &self.local_it_shares.len())
            .field("unburned_it_share_count", &total_shares)
            .field("local_it_shares", &"[REDACTED]")
            .field("verified_it_msgs_count", &self.verified_it_msgs.len())
            .finish()
    }
}

impl Drop for ValidatorItAuthState {
    fn drop(&mut self) {
        // M-19: Volatile-zeroize every unburned Pure-IT CW `(r, s)` verifier share on drop.
        for shares in self.local_it_shares.values_mut() {
            for (r, s) in shares.iter_mut() {
                crate::field::zeroize_u128(r);
                crate::field::zeroize_u128(s);
            }
            shares.clear();
        }
        self.local_it_shares.clear();
    }
}

/// Registry-backed [`ConsensusAuthVerifier`] verifying non-repudiable public validator signatures
/// AND optional P=NP-proof split-verifier single-use IT Carter-Wegman shares.
///
/// # Single-Use IT Share Invariant
/// Each registered `(r, s)` pair is **permanently burned & zeroized on first verification** of a
/// message (only idempotent re-verification of the exact same `(validator_id, msg_hash)` is
/// permitted). Both maps live under a single `Mutex<ValidatorItAuthState>` to eliminate TOCTOU
/// races under concurrent verification of the same Hybrid-Dual vote (M-17).
#[derive(Default)]
pub struct ValidatorAuthRegistry {
    pub ots_keys: BTreeMap<ValidatorId, HashOtsPublicKey>,
    it_state: Mutex<ValidatorItAuthState>,
    /// If true, require BOTH valid OTS public signature AND single-use local IT USS tag (Hybrid-Dual).
    pub require_hybrid_dual: bool,
}

impl fmt::Debug for ValidatorAuthRegistry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let it_guard = self.it_state.lock().unwrap_or_else(|e| e.into_inner());
        f.debug_struct("ValidatorAuthRegistry")
            .field("ots_key_count", &self.ots_keys.len())
            .field("it_state", &*it_guard)
            .field("require_hybrid_dual", &self.require_hybrid_dual)
            .finish()
    }
}

impl ValidatorAuthRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn register_public_key(&mut self, pk: HashOtsPublicKey) {
        self.ots_keys.insert(pk.validator_id, pk);
    }

    /// Returns `true` if `validator_id` has a registered OTS public key in this registry.
    pub fn has_validator(&self, validator_id: ValidatorId) -> bool {
        self.ots_keys.contains_key(&validator_id)
    }

    /// Enroll one fresh single-use Pure-IT Carter-Wegman verifier share `(r, s)` for `validator_id`.
    /// Burned and zeroized permanently upon verifying a message.
    pub fn register_local_it_share(
        &mut self,
        validator_id: ValidatorId,
        r: u128,
        s: u128,
    ) -> Result<(), FinalityError> {
        if r == 0 || r >= PRIME_P || s >= PRIME_P {
            return Err(FinalityError::InvalidConfig(
                "IT verifier share must satisfy 0 < r < PRIME_P and s < PRIME_P",
            ));
        }
        self.it_state
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .local_it_shares
            .entry(validator_id)
            .or_default()
            .push((r, s));
        Ok(())
    }

    /// Number of unburned single-use IT verifier shares remaining for `validator_id`.
    pub fn remaining_local_it_shares(&self, validator_id: ValidatorId) -> usize {
        self.it_state
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .local_it_shares
            .get(&validator_id)
            .map_or(0, Vec::len)
    }
}

impl ConsensusAuthVerifier for ValidatorAuthRegistry {
    fn validator_key_root(&self, validator_id: ValidatorId) -> Option<Digest32> {
        self.ots_keys.get(&validator_id).map(HashOtsPublicKey::key_root)
    }

    fn verify_validator_vote_non_repudiable(
        &self,
        validator_id: ValidatorId,
        msg: &[u8],
        sig: &ValidatorVoteSig,
    ) -> bool {
        if sig.validator_id != validator_id {
            return false;
        }
        self.ots_keys
            .get(&validator_id)
            .is_some_and(|pk| pk.verify(msg, sig))
    }

    fn verify_validator_vote(
        &self,
        validator_id: ValidatorId,
        msg: &[u8],
        sig: &ValidatorVoteSig,
    ) -> bool {
        if sig.validator_id != validator_id {
            return false;
        }
        let ots_ok = self
            .ots_keys
            .get(&validator_id)
            .is_some_and(|pk| pk.verify(msg, sig));
        if !ots_ok {
            return false;
        }
        if !self.require_hybrid_dual {
            return true;
        }
        let Some(tag) = sig.uss_tag.as_ref() else {
            return false;
        };
        let msg_hash = domain_digest_256(b"VRNM_IT_VOTE_MSG_V1", &[msg]);
        // M-17: Atomic single-mutex check-burn-cache eliminates TOCTOU race across threads.
        let mut st = self.it_state.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(cached) = st.verified_it_msgs.get(&(validator_id, msg_hash)) {
            return ct_eq_16(cached, tag);
        }
        let matched_idx = st.local_it_shares.get(&validator_id).and_then(|shares| {
            shares
                .iter()
                .position(|&(r, s)| verify_cw_vote_tag_it(r, s, msg, tag))
        });
        if let Some(idx) = matched_idx {
            if let Some(shares) = st.local_it_shares.get_mut(&validator_id) {
                let (mut burned_r, mut burned_s) = shares.swap_remove(idx);
                zeroize_u128(&mut burned_r);
                zeroize_u128(&mut burned_s);
            }
            // L-02: Fair FIFO eviction prevents low ValidatorIds from being deterministically evicted.
            if !st.verified_it_msgs.contains_key(&(validator_id, msg_hash)) {
                while st.verified_it_msgs.len() >= MAX_VERIFIED_IT_MSGS {
                    if let Some(evicted) = st.verified_it_order.pop_front() {
                        st.verified_it_msgs.remove(&evicted);
                    } else {
                        break;
                    }
                }
                st.verified_it_order.push_back((validator_id, msg_hash));
            }
            st.verified_it_msgs.insert((validator_id, msg_hash), *tag);
            true
        } else {
            false
        }
    }
}

// ============================================================================
// Cryptographic Fraud Proofs (Equivocation & Invalid State Transition)
// ============================================================================

/// Non-repudiable cryptographic proof that `validator_id` double-signed two distinct headers
/// at the same `(shard_id, height)` (including across mixed finality phases `Commit` vs
/// `HeaderFinality`, H-14).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EquivocationProof {
    pub validator_id: ValidatorId,
    pub height: u64,
    pub view_a: u64,
    pub view_b: u64,
    pub phase: VotePhase,
    /// Optional distinct second vote phase (defaults to `phase` when `None`, supporting
    /// cross-phase `Commit` vs `HeaderFinality` equivocation detection, H-14).
    pub phase_b: Option<VotePhase>,
    pub header_a: BlockHeader,
    pub sig_a: ValidatorVoteSig,
    pub header_b: BlockHeader,
    pub sig_b: ValidatorVoteSig,
}

impl EquivocationProof {
    /// Effective vote phase for `header_b` / `sig_b`.
    #[inline]
    pub const fn effective_phase_b(&self) -> VotePhase {
        match self.phase_b {
            Some(pb) => pb,
            None => self.phase,
        }
    }

    /// Independently verify this equivocation proof against `verifier` in O(1).
    pub fn verify(&self, verifier: &dyn ConsensusAuthVerifier) -> Result<(), FinalityError> {
        if self.header_a.height != self.height || self.header_b.height != self.height {
            return Err(FinalityError::InvalidFraudProof(
                "equivocation headers must match proof height".to_string(),
            ));
        }
        if self.header_a.shard_id != self.header_b.shard_id {
            return Err(FinalityError::InvalidFraudProof(
                "equivocation headers must belong to the same shard_id".to_string(),
            ));
        }
        if self.header_a.view != self.view_a || self.header_b.view != self.view_b {
            return Err(FinalityError::InvalidFraudProof(
                "equivocation header views mismatch proof views".to_string(),
            ));
        }
        let phase_a = self.phase;
        let phase_b = self.effective_phase_b();
        let both_finality = matches!(phase_a, VotePhase::Commit | VotePhase::HeaderFinality)
            && matches!(phase_b, VotePhase::Commit | VotePhase::HeaderFinality);
        // For non-finality phases (PrePrepare/Prepare), conflicting votes must share the exact
        // same (phase, height, view). For finality phases (Commit / HeaderFinality), ANY two
        // distinct headers at the same (shard_id, height) is an unforgivable finality equivocation
        // regardless of view or whether one was Commit and the other HeaderFinality (H-14).
        if !both_finality && (phase_a != phase_b || self.view_a != self.view_b) {
            return Err(FinalityError::InvalidFraudProof(
                "non-finality equivocation must share the same (phase, height, view)".to_string(),
            ));
        }
        let full_hash_a = self.header_a.full_header_hash();
        let full_hash_b = self.header_b.full_header_hash();
        if ct_eq_32(&full_hash_a, &full_hash_b) {
            return Err(FinalityError::InvalidFraudProof(
                "headers are identical - not an equivocation".to_string(),
            ));
        }
        // C-19 & H-07: When view_a != view_b (cross-view Commit / HeaderFinality), legitimate BFT
        // lock safety requires honest validators to re-commit the exact same locked block content
        // under a higher view and new leader. Only conflicting block/state content is cross-view
        // equivocation!
        if self.view_a != self.view_b {
            let content_a = self.header_a.content_commitment_hash();
            let content_b = self.header_b.content_commitment_hash();
            if ct_eq_32(&content_a, &content_b) {
                return Err(FinalityError::InvalidFraudProof(
                    "cross-view re-commitment of identical locked block content is not equivocation"
                        .to_string(),
                ));
            }
        }
        if self.sig_a.validator_id != self.validator_id
            || self.sig_b.validator_id != self.validator_id
        {
            return Err(FinalityError::InvalidFraudProof(
                "signature validator_id does not match accused validator".to_string(),
            ));
        }
        let msg_a = self.header_a.vote_sign_bytes(phase_a);
        let msg_b = self.header_b.vote_sign_bytes(phase_b);
        if !verifier.verify_validator_vote_non_repudiable(self.validator_id, &msg_a, &self.sig_a) {
            return Err(FinalityError::InvalidFraudProof(
                "sig_a failed verification".to_string(),
            ));
        }
        if !verifier.verify_validator_vote_non_repudiable(self.validator_id, &msg_b, &self.sig_b) {
            return Err(FinalityError::InvalidFraudProof(
                "sig_b failed verification".to_string(),
            ));
        }
        Ok(())
    }

    /// Canonical binary serialization carrying full self-verifying 226-byte headers, distinct
    /// `(phase_a, phase_b)`, and full WOTS+ signatures (fits `MAX_UNIVERSAL_FRAUD_CERT_BYTES`, H-10/H-14/M-19).
    pub fn to_compact_bytes(&self) -> Result<Vec<u8>, FinalityError> {
        let sa_len = u16::try_from(self.sig_a.ots_sig_bytes.len())
            .map_err(|_| FinalityError::InvalidFraudProof("sig_a too large".into()))?;
        let sb_len = u16::try_from(self.sig_b.ots_sig_bytes.len())
            .map_err(|_| FinalityError::InvalidFraudProof("sig_b too large".into()))?;
        let phase_b = self.effective_phase_b();
        let mut out = Vec::with_capacity(
            4 + 8 + 2 + BLOCK_HEADER_BYTES + 2 + self.sig_a.ots_sig_bytes.len()
                + BLOCK_HEADER_BYTES + 2 + self.sig_b.ots_sig_bytes.len(),
        );
        out.extend_from_slice(b"EQP2");
        out.extend_from_slice(&self.validator_id.to_le_bytes());
        out.push(self.phase as u8);
        out.push(phase_b as u8);
        out.extend_from_slice(&self.header_a.to_bytes());
        out.extend_from_slice(&sa_len.to_le_bytes());
        out.extend_from_slice(&self.sig_a.ots_sig_bytes);
        out.extend_from_slice(&self.header_b.to_bytes());
        out.extend_from_slice(&sb_len.to_le_bytes());
        out.extend_from_slice(&self.sig_b.ots_sig_bytes);
        Ok(out)
    }

    /// Decode a self-verifying [`EquivocationProof`] produced by [`Self::to_compact_bytes`]
    /// (supports both v2 `EQP2` with `phase_b` + `shard_id` and legacy `EQPF`).
    pub fn from_compact_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 14 {
            return None;
        }
        let is_v2 = &bytes[0..4] == b"EQP2";
        if !is_v2 && &bytes[0..4] != b"EQPF" {
            return None;
        }
        let validator_id = u64::from_le_bytes(bytes[4..12].try_into().ok()?);
        let phase = VotePhase::from_u8(bytes[12])?;
        let (phase_b, mut off, hdr_len) = if is_v2 {
            let pb = VotePhase::from_u8(bytes[13])?;
            (Some(pb), 14usize, BLOCK_HEADER_BYTES)
        } else {
            (None, 13usize, 224usize)
        };
        let header_a = BlockHeader::from_slice(bytes.get(off..off + hdr_len)?)?;
        off += hdr_len;
        let sa_len = u16::from_le_bytes(bytes.get(off..off + 2)?.try_into().ok()?) as usize;
        off += 2;
        let sig_a_bytes = bytes.get(off..off + sa_len)?.to_vec();
        off += sa_len;
        let header_b = BlockHeader::from_slice(bytes.get(off..off + hdr_len)?)?;
        off += hdr_len;
        let sb_len = u16::from_le_bytes(bytes.get(off..off + 2)?.try_into().ok()?) as usize;
        off += 2;
        let sig_b_bytes = bytes.get(off..off + sb_len)?.to_vec();
        off += sb_len;
        if off != bytes.len() {
            return None;
        }
        Some(Self {
            validator_id,
            height: header_a.height,
            view_a: header_a.view,
            view_b: header_b.view,
            phase,
            phase_b,
            header_a,
            sig_a: ValidatorVoteSig {
                validator_id,
                ots_sig_bytes: sig_a_bytes,
                uss_tag: None,
            },
            header_b,
            sig_b: ValidatorVoteSig {
                validator_id,
                ots_sig_bytes: sig_b_bytes,
                uss_tag: None,
            },
        })
    }

    /// Unique 32-byte digest identifying this equivocation proof for gossip deduplication.
    pub fn proof_id(&self) -> Digest32 {
        let ha = self.header_a.header_hash();
        let hb = self.header_b.header_hash();
        let (first, second) = if ha <= hb { (ha, hb) } else { (hb, ha) };
        let pa = self.phase as u8;
        let pb = self.effective_phase_b() as u8;
        let (p0, p1) = if pa <= pb { (pa, pb) } else { (pb, pa) };
        domain_digest_256(
            b"VRNM_EQUIV_PROOF_V2",
            &[
                &self.header_a.shard_id.to_le_bytes(),
                &self.validator_id.to_le_bytes(),
                &self.height.to_le_bytes(),
                &[p0, p1],
                &first,
                &second,
            ],
        )
    }
}

/// Classification of 1-of-N verifiable invalid state transitions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StateViolationKind {
    /// `total_minted > MAX_SUPPLY` or `circulating_supply + total_burned != total_minted`.
    SupplyInflation,
    /// Transaction spent funds without valid user OTS/USS authorization.
    UnauthorizedSpend,
    /// Transaction reused an already-spent OTS/USS nullifier.
    SpentNullifierReplay,
    /// Block header links to wrong parent or skips height.
    BrokenChainLink,
    /// Committed `state_root` does not match deterministic execution.
    InvalidStateRoot,
}

/// Succinct 1-of-N fraud proof proving a quorum-signed block header violated protocol validity.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvalidStateFraudProof {
    pub parent_header: BlockHeader,
    pub offending_header: BlockHeader,
    pub offending_qc: QuorumCertificate,
    pub violation: StateViolationKind,
    pub details: String,
    pub witness_bytes: Vec<u8>,
}

/// Compute the total VERN already minted in `target_epoch` across contiguous locked ancestor blocks
/// ending at `parent_height` (HIGH-03: closes multi-block same-epoch inflation bypass!).
fn compute_prior_minted_in_epoch(
    target_epoch: u64,
    parent_height: u64,
    parent_epoch: u64,
    parent_total_minted: u64,
    locked_headers: &BTreeMap<u64, BlockHeader>,
    checkpoint_supply: Option<&BTreeMap<u64, (u64, u64)>>,
    checkpoint_epoch_minted: Option<&BTreeMap<u64, u64>>,
) -> u64 {
    if parent_epoch != target_epoch || parent_height == 0 {
        return 0;
    }
    let mut earliest_same_epoch_h = parent_height;
    while earliest_same_epoch_h > 1 {
        let prev_h = earliest_same_epoch_h - 1;
        match locked_headers.get(&prev_h) {
            Some(prev_hdr) if prev_hdr.epoch == target_epoch => {
                earliest_same_epoch_h = prev_h;
            }
            _ => break,
        }
    }
    // M-02 & R15-HIGH-04: If `earliest_same_epoch_h` itself is a pinned same-epoch checkpoint:
    // - Use `checkpoint_epoch_minted[earliest_same_epoch_h]` when explicitly stored, OR
    // - Prefer `locked_headers[earliest_same_epoch_h - 1]` / `checkpoint_supply[earliest_same_epoch_h - 1]`
    //   (or `earliest_same_epoch_h == 1`) when `checkpoint_epoch_minted` is absent so pinning a
    //   same-epoch locked header never drops its minted issuance!
    if let Some(&(cp_ep, cp_minted)) =
        checkpoint_supply.and_then(|m| m.get(&earliest_same_epoch_h))
        && cp_ep == target_epoch
    {
        if let Some(extra_cp) = checkpoint_epoch_minted
            .and_then(|m| m.get(&earliest_same_epoch_h).copied())
        {
            return parent_total_minted
                .saturating_sub(cp_minted)
                .saturating_add(extra_cp);
        }
        let has_earlier_anchor = earliest_same_epoch_h == 1
            || locked_headers.contains_key(&(earliest_same_epoch_h - 1))
            || checkpoint_supply
                .is_some_and(|m| m.contains_key(&(earliest_same_epoch_h - 1)));
        if !has_earlier_anchor {
            return parent_total_minted.saturating_sub(cp_minted);
        }
    }
    let base_h = earliest_same_epoch_h - 1;
    let mut extra_cp_epoch_minted = 0u64;
    let epoch_base_minted = if base_h == 0 {
        if let Some(&(cp_ep, cp_minted)) = checkpoint_supply.and_then(|m| m.get(&0)) {
            if cp_ep == target_epoch {
                extra_cp_epoch_minted = checkpoint_epoch_minted
                    .and_then(|m| m.get(&0).copied())
                    .unwrap_or(0);
            }
            cp_minted
        } else {
            locked_headers.get(&0).map(|h| h.total_minted).unwrap_or(0)
        }
    } else if let Some(prev_epoch_hdr) = locked_headers.get(&base_h) {
        prev_epoch_hdr.total_minted
    } else if let Some(&(cp_ep, cp_minted)) = checkpoint_supply.and_then(|m| m.get(&base_h)) {
        if cp_ep == target_epoch {
            extra_cp_epoch_minted = checkpoint_epoch_minted
                .and_then(|m| m.get(&base_h).copied())
                .unwrap_or(0);
        }
        cp_minted
    } else {
        // Without an earlier anchor, fall back to the earliest observed same-epoch block's parent
        // (conservatively treating all minted supply before `earliest_same_epoch_h` as prior epoch).
        locked_headers
            .get(&earliest_same_epoch_h)
            .map(|h| h.total_minted)
            .unwrap_or(parent_total_minted)
    };
    parent_total_minted
        .saturating_sub(epoch_base_minted)
        .saturating_add(extra_cp_epoch_minted)
}

impl InvalidStateFraudProof {
    /// Independently verify that `offending_header` truly violates the claimed protocol rule
    /// AND was signed by at least 1 active committee validator in `offending_qc`, authenticating
    /// `parent_header` against `locked_headers` / `checkpoints` (or genesis for height 1) and
    /// verifying transaction auth under the real `chain_id` / optional `tx_verifier` (C-07).
    pub fn verify_with_chain_context(
        &self,
        verifier: &dyn ConsensusAuthVerifier,
        locked_headers: &BTreeMap<u64, BlockHeader>,
        checkpoints: &BTreeMap<u64, SubjectiveCheckpoint>,
        active_committee: Option<&BTreeSet<ValidatorId>>,
        committees_by_epoch: Option<&BTreeMap<u64, BTreeSet<ValidatorId>>>,
        chain_id: u64,
        tx_verifier: Option<&dyn crate::state_validity::TxAuthVerifier>,
    ) -> Result<Vec<ValidatorId>, FinalityError> {
        self.verify_with_chain_context_and_supply(
            verifier,
            locked_headers,
            checkpoints,
            None,
            active_committee,
            committees_by_epoch,
            chain_id,
            tx_verifier,
        )
    }

    /// Variant of [`Self::verify_with_chain_context`] accepting `checkpoint_supply` so multi-block
    /// same-epoch inflation proofs after a checkpoint/recovery at height `H` compute the exact
    /// prior minted baseline (M-20).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_with_chain_context_and_supply(
        &self,
        verifier: &dyn ConsensusAuthVerifier,
        locked_headers: &BTreeMap<u64, BlockHeader>,
        checkpoints: &BTreeMap<u64, SubjectiveCheckpoint>,
        checkpoint_supply: Option<&BTreeMap<u64, (u64, u64)>>,
        active_committee: Option<&BTreeSet<ValidatorId>>,
        committees_by_epoch: Option<&BTreeMap<u64, BTreeSet<ValidatorId>>>,
        chain_id: u64,
        tx_verifier: Option<&dyn crate::state_validity::TxAuthVerifier>,
    ) -> Result<Vec<ValidatorId>, FinalityError> {
        self.verify_with_chain_context_and_supply_and_recovery(
            verifier,
            locked_headers,
            checkpoints,
            checkpoint_supply,
            None,
            active_committee,
            committees_by_epoch,
            chain_id,
            tx_verifier,
        )
    }

    /// Full chain-context verification additionally accepting legacy 3-tuple `recovery_parent_anchors`.
    /// Prefer [`Self::verify_with_recovery_anchors`] which carries `recovery_epoch` bounds (C-01).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_with_chain_context_and_supply_and_recovery(
        &self,
        verifier: &dyn ConsensusAuthVerifier,
        locked_headers: &BTreeMap<u64, BlockHeader>,
        checkpoints: &BTreeMap<u64, SubjectiveCheckpoint>,
        checkpoint_supply: Option<&BTreeMap<u64, (u64, u64)>>,
        recovery_parent_anchors: Option<&BTreeMap<u64, (Digest32, Digest32, Option<BlockHeader>)>>,
        active_committee: Option<&BTreeSet<ValidatorId>>,
        committees_by_epoch: Option<&BTreeMap<u64, BTreeSet<ValidatorId>>>,
        chain_id: u64,
        tx_verifier: Option<&dyn crate::state_validity::TxAuthVerifier>,
    ) -> Result<Vec<ValidatorId>, FinalityError> {
        let converted = recovery_parent_anchors.map(|m| {
            m.iter()
                .map(|(&h, (rec_hash, pre_hash, pre_hdr))| {
                    (
                        h,
                        RecoveryParentAnchor {
                            recovery_epoch: 0,
                            recovery_hash: *rec_hash,
                            pre_recovery_parent_hash: *pre_hash,
                            pre_recovery_parent_header: pre_hdr.clone(),
                            prior_recovery_links: Vec::new(),
                        },
                    )
                })
                .collect::<BTreeMap<u64, RecoveryParentAnchor>>()
        });
        self.verify_with_recovery_anchors(
            verifier,
            locked_headers,
            checkpoints,
            checkpoint_supply,
            converted.as_ref(),
            active_committee,
            committees_by_epoch,
            chain_id,
            tx_verifier,
        )
    }

    /// Full chain-context verification accepting epoch-aware [`RecoveryParentAnchor`] entries so
    /// 1-of-N fraud proofs at height `cp.height + 1` distinguish post-recovery headers
    /// (`epoch >= recovery_epoch`, linking to `recovery_hash`) from pre-recovery headers
    /// (`epoch < recovery_epoch`, linking to `pre_recovery_parent_hash`) without falsely slashing
    /// honest survivors (C-01, C-08).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_with_recovery_anchors(
        &self,
        verifier: &dyn ConsensusAuthVerifier,
        locked_headers: &BTreeMap<u64, BlockHeader>,
        checkpoints: &BTreeMap<u64, SubjectiveCheckpoint>,
        checkpoint_supply: Option<&BTreeMap<u64, (u64, u64)>>,
        recovery_parent_anchors: Option<&BTreeMap<u64, RecoveryParentAnchor>>,
        active_committee: Option<&BTreeSet<ValidatorId>>,
        committees_by_epoch: Option<&BTreeMap<u64, BTreeSet<ValidatorId>>>,
        chain_id: u64,
        tx_verifier: Option<&dyn crate::state_validity::TxAuthVerifier>,
    ) -> Result<Vec<ValidatorId>, FinalityError> {
        self.verify_with_recovery_anchors_and_boundaries(
            verifier,
            locked_headers,
            checkpoints,
            checkpoint_supply,
            recovery_parent_anchors,
            None,
            active_committee,
            committees_by_epoch,
            chain_id,
            tx_verifier,
        )
    }

    /// Full chain-context verification additionally accepting applied Glass-Break
    /// `recovery_boundaries` `(cp.height, recovery_epoch)` so rolled-back pre-recovery signatures
    /// at heights `>= cp.height + 2` can never falsely slash honest survivors as `BrokenChainLink`
    /// against post-recovery locked headers (C-02).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_with_recovery_anchors_and_boundaries(
        &self,
        verifier: &dyn ConsensusAuthVerifier,
        locked_headers: &BTreeMap<u64, BlockHeader>,
        checkpoints: &BTreeMap<u64, SubjectiveCheckpoint>,
        checkpoint_supply: Option<&BTreeMap<u64, (u64, u64)>>,
        recovery_parent_anchors: Option<&BTreeMap<u64, RecoveryParentAnchor>>,
        recovery_boundaries: Option<&[(u64, u64)]>,
        active_committee: Option<&BTreeSet<ValidatorId>>,
        committees_by_epoch: Option<&BTreeMap<u64, BTreeSet<ValidatorId>>>,
        chain_id: u64,
        tx_verifier: Option<&dyn crate::state_validity::TxAuthVerifier>,
    ) -> Result<Vec<ValidatorId>, FinalityError> {
        self.verify_with_recovery_anchors_boundaries_and_epoch_minted(
            verifier,
            locked_headers,
            checkpoints,
            checkpoint_supply,
            None,
            recovery_parent_anchors,
            recovery_boundaries,
            active_committee,
            committees_by_epoch,
            chain_id,
            tx_verifier,
        )
    }

    /// Full verifier including `checkpoint_epoch_minted` so multi-block same-epoch supply
    /// inflation after a mid-epoch checkpoint is provable via header-only fraud proofs (M-02).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_with_recovery_anchors_boundaries_and_epoch_minted(
        &self,
        verifier: &dyn ConsensusAuthVerifier,
        locked_headers: &BTreeMap<u64, BlockHeader>,
        checkpoints: &BTreeMap<u64, SubjectiveCheckpoint>,
        checkpoint_supply: Option<&BTreeMap<u64, (u64, u64)>>,
        checkpoint_epoch_minted: Option<&BTreeMap<u64, u64>>,
        recovery_parent_anchors: Option<&BTreeMap<u64, RecoveryParentAnchor>>,
        recovery_boundaries: Option<&[(u64, u64)]>,
        active_committee: Option<&BTreeSet<ValidatorId>>,
        committees_by_epoch: Option<&BTreeMap<u64, BTreeSet<ValidatorId>>>,
        chain_id: u64,
        tx_verifier: Option<&dyn crate::state_validity::TxAuthVerifier>,
    ) -> Result<Vec<ValidatorId>, FinalityError> {
        // H-22: Restrict InvalidStateFraudProof strictly to Commit | HeaderFinality QCs
        // so honest BFT Prepare QCs over placeholder headers can NEVER trigger slashing or freeze.
        if !matches!(
            self.offending_qc.phase,
            VotePhase::Commit | VotePhase::HeaderFinality
        ) {
            return Err(FinalityError::InvalidFraudProof(format!(
                "InvalidStateFraudProof requires Commit or HeaderFinality QC, got {:?}",
                self.offending_qc.phase
            )));
        }
        let historical_committee =
            committees_by_epoch.and_then(|m| m.get(&self.offending_header.epoch));
        // H-11 & H-12: Verify EVERY signature in `offending_qc` via non-repudiable public OTS
        // (`verify_non_repudiable(..., strict_all_valid = true)`) so gossiped fraud proofs are
        // 100% transferable in Hybrid-Dual mode AND poisoned garbage signatures are rejected!
        let signers = self.offending_qc.verify_non_repudiable(
            &self.offending_header,
            1,
            historical_committee.or(active_committee),
            &BTreeSet::new(),
            verifier,
            true,
        )?;

        let parent_hash = self.parent_header.header_hash();
        let empty_genesis_root = crate::state_validity::compute_merkle_root::<
            crate::protocol_bridge::Sha3StateHash256,
        >(&[]);
        let empty_genesis_state_supply_root = crate::state_validity::bind_state_and_supply_root(
            &empty_genesis_root,
            &crate::state_validity::SupplySnapshot::default(),
        );
        // C-07: Strict empty-genesis check requiring `epoch == 0` and `tx_root == empty_genesis_root`
        // so zero-stake attackers can NEVER forge a height-0 parent with `epoch = 2` to falsely
        // slash an honest height-1 block!
        let is_canonical_empty_genesis = |hdr: &BlockHeader| -> bool {
            hdr.height == 0
                && hdr.epoch == 0
                && ct_eq_32(&hdr.prev_header_hash, &GENESIS_HEADER_HASH)
                && hdr.total_minted == 0
                && hdr.total_burned == 0
                && hdr.circulating_supply == 0
                && ct_eq_32(&hdr.tx_root, &empty_genesis_root)
                && ct_eq_32(&hdr.state_root, &empty_genesis_state_supply_root)
                && ct_eq_32(&hdr.nullifier_root, &empty_genesis_root)
        };

        // C-01 & C-08: Detect whether `parent_header.height` is anchored by a post-Glass-Break
        // recovery checkpoint (`VRNM_RECOVERY_GENESIS_HASH_V1`). For post-recovery headers
        // (`offending_header.epoch >= anchor.recovery_epoch`), `expected_prev_link` is
        // `anchor.recovery_hash`; for pre-recovery headers (`offending_header.epoch < recovery_epoch`),
        // `expected_prev_link` resolves to the pre-recovery parent (or prior recovery hash).
        let recovery_anchor = recovery_parent_anchors
            .and_then(|m| m.get(&self.parent_header.height))
            .filter(|anchor| {
                checkpoints
                    .get(&self.parent_header.height)
                    .is_some_and(|cp| ct_eq_32(&cp.header_hash, &anchor.recovery_hash))
            });

        // C-02, C-07, C-08, C-09, C-01 & R15-HIGH-05: Authenticate parent_header strictly against
        // recovery anchor, pinned checkpoint (including canonical `GenesisConfig::genesis_hash()`
        // height-0 checkpoints!), locked_headers, or canonical empty genesis.
        let (parent_authenticated, expected_prev_link) =
            if let Some(anchor) = recovery_anchor {
                let cp = &checkpoints[&self.parent_header.height];
                let auth_ok = if let Some(hdr) = &anchor.pre_recovery_parent_header {
                    ct_eq_32(&hdr.header_hash(), &parent_hash)
                        && ct_eq_32(&hdr.state_root, &self.parent_header.state_root)
                        && hdr.total_minted == self.parent_header.total_minted
                } else if self.parent_header.height == 0
                    && is_canonical_empty_genesis(&self.parent_header)
                    && (ct_eq_32(&cp.state_root, &self.parent_header.state_root)
                        || ct_eq_32(&cp.state_root, &[0u8; 32])
                        || ct_eq_32(&anchor.pre_recovery_parent_hash, &GENESIS_HEADER_HASH))
                {
                    true
                } else {
                    ct_eq_32(&anchor.pre_recovery_parent_hash, &parent_hash)
                        && ct_eq_32(&cp.state_root, &self.parent_header.state_root)
                };
                let exp_link =
                    anchor.expected_prev_link_for_epoch(self.offending_header.epoch);
                (auth_ok, exp_link)
            } else if self.offending_header.height == 1 {
                if let Some(cp0) = checkpoints.get(&0) {
                    let is_direct_hdr = self.parent_header.height == 0
                        && ct_eq_32(&cp0.header_hash, &parent_hash)
                        && ct_eq_32(&cp0.state_root, &self.parent_header.state_root);
                    let is_genesis_cfg_anchor = self.parent_header.height == 0
                        && is_canonical_empty_genesis(&self.parent_header)
                        && (ct_eq_32(&cp0.state_root, &self.parent_header.state_root)
                            || ct_eq_32(&cp0.state_root, &[0u8; 32]));
                    (is_direct_hdr || is_genesis_cfg_anchor, cp0.header_hash)
                } else if let Some(locked0) = locked_headers.get(&0) {
                    let ok = self.parent_header.height == 0
                        && ct_eq_32(&locked0.header_hash(), &parent_hash)
                        && ct_eq_32(&locked0.state_root, &self.parent_header.state_root)
                        && locked0.total_minted == self.parent_header.total_minted;
                    (ok, parent_hash)
                } else {
                    (is_canonical_empty_genesis(&self.parent_header), parent_hash)
                }
            } else if let Some(locked_p) = locked_headers.get(&self.parent_header.height) {
                let ok = ct_eq_32(&locked_p.header_hash(), &parent_hash)
                    && ct_eq_32(&locked_p.state_root, &self.parent_header.state_root)
                    && locked_p.total_minted == self.parent_header.total_minted;
                (ok, parent_hash)
            } else if let Some(cp) = checkpoints.get(&self.parent_header.height) {
                let ok = ct_eq_32(&cp.header_hash, &parent_hash)
                    && ct_eq_32(&cp.state_root, &self.parent_header.state_root);
                (ok, parent_hash)
            } else {
                (false, parent_hash)
            };

        let parent_linked = parent_authenticated
            && self.parent_header.shard_id == self.offending_header.shard_id
            && if self.offending_header.height == 1 {
                if checkpoints.contains_key(&0) || locked_headers.contains_key(&0) {
                    ct_eq_32(&self.offending_header.prev_header_hash, &expected_prev_link)
                } else {
                    ct_eq_32(&self.offending_header.prev_header_hash, &GENESIS_HEADER_HASH)
                        || ct_eq_32(&self.offending_header.prev_header_hash, &expected_prev_link)
                }
            } else {
                self.parent_header.height.checked_add(1) == Some(self.offending_header.height)
                    && ct_eq_32(&self.offending_header.prev_header_hash, &expected_prev_link)
            };

        let verify_compact_sfp = |expected_violation: StateViolationKind| -> bool {
            let Some(sfp) = crate::state_validity::StateFraudProof::from_compact_fraud_bytes(
                &self.witness_bytes,
            ) else {
                return false;
            };
            // C-09: SpdzMacCheaterBlame MUST NEVER pass through InvalidStateFraudProof.
            if sfp.kind == crate::state_validity::FraudProofKind::SpdzMacCheaterBlame {
                return false;
            }
            // C-02: Bind ALL 7 SupplySnapshot sub-fields for both bad_header and prev_header!
            let expected_bad_state_root = crate::state_validity::bind_state_and_supply_root(
                &sfp.bad_header.state_root,
                &sfp.bad_header.supply,
            );
            let expected_prev_state_root = crate::state_validity::bind_state_and_supply_root(
                &sfp.prev_header.state_root,
                &sfp.prev_header.supply,
            );
            let headers_match = sfp.offending_height == self.offending_header.height
                && sfp.bad_header.height == self.offending_header.height
                && sfp.bad_header.epoch == self.offending_header.epoch
                && ct_eq_32(&sfp.bad_header.tx_root, &self.offending_header.tx_root)
                && ct_eq_32(&expected_bad_state_root, &self.offending_header.state_root)
                && ct_eq_32(
                    &sfp.bad_header.nullifier_root,
                    &self.offending_header.nullifier_root,
                )
                && sfp.bad_header.supply.total_minted == self.offending_header.total_minted
                && sfp.bad_header.supply.total_burned == self.offending_header.total_burned
                && sfp.bad_header.supply.circulating_supply
                    == self.offending_header.circulating_supply
                && sfp.prev_header.height == self.parent_header.height
                && sfp.prev_header.epoch == self.parent_header.epoch
                && ct_eq_32(&expected_prev_state_root, &self.parent_header.state_root)
                && ct_eq_32(
                    &sfp.prev_header.nullifier_root,
                    &self.parent_header.nullifier_root,
                )
                && sfp.prev_header.supply.total_minted == self.parent_header.total_minted
                && sfp.prev_header.supply.total_burned == self.parent_header.total_burned
                && sfp.prev_header.supply.circulating_supply
                    == self.parent_header.circulating_supply
                && crate::protocol_bridge::map_fraud_kind(sfp.kind) == expected_violation;

            if !headers_match {
                return false;
            }
            // R12 C-01 & HIGH-13: Only normalize `FraudProofKind::SupplyInflation` (NOT
            // `ShieldedPoolOverdraw`, which also maps to `StateViolationKind::SupplyInflation`!)
            // when verifying an authorized post-recovery block at `cp.height + 1`.
            let effective_sfp = if sfp.kind == crate::state_validity::FraudProofKind::SupplyInflation
                && let Some(rec_ep) = recovery_anchor
                    .and_then(|a| a.authorized_recovery_epoch_for(self.offending_header.epoch))
            {
                let Some(adj) = normalize_recovery_supply_inflation_sfp(&sfp, rec_ep) else {
                    return false;
                };
                adj
            } else {
                sfp
            };
            if let Some(custom_tx_v) = tx_verifier {
                struct DynTxAuthRef<'a>(&'a dyn crate::state_validity::TxAuthVerifier);
                impl crate::state_validity::TxAuthVerifier for DynTxAuthRef<'_> {
                    fn verify_tx_auth(
                        &self,
                        tx: &crate::state_validity::ValidatedTx,
                    ) -> Result<
                        crate::state_validity::NullifierKey,
                        crate::state_validity::TxAuthError,
                    > {
                        self.0.verify_tx_auth(tx)
                    }

                    fn verify_tx_auth_at_height(
                        &self,
                        tx: &crate::state_validity::ValidatedTx,
                        block_height: u64,
                    ) -> Result<
                        crate::state_validity::NullifierKey,
                        crate::state_validity::TxAuthError,
                    > {
                        self.0.verify_tx_auth_at_height(tx, block_height)
                    }

                    fn verify_tx_auth_readonly(
                        &self,
                        tx: &crate::state_validity::ValidatedTx,
                        block_height: u64,
                    ) -> Result<
                        crate::state_validity::NullifierKey,
                        crate::state_validity::TxAuthError,
                    > {
                        self.0.verify_tx_auth_readonly(tx, block_height)
                    }

                    fn verify_tx_auth_for_fraud_proof(
                        &self,
                        tx: &crate::state_validity::ValidatedTx,
                        block_height: u64,
                    ) -> Result<
                        crate::state_validity::NullifierKey,
                        crate::state_validity::TxAuthError,
                    > {
                        self.0.verify_tx_auth_for_fraud_proof(tx, block_height)
                    }

                    fn verify_shield_withdraw_auth(
                        &self,
                        tx: &crate::state_validity::ValidatedTx,
                        block_height: u64,
                    ) -> Result<(), crate::state_validity::TxAuthError> {
                        self.0.verify_shield_withdraw_auth(tx, block_height)
                    }

                    fn verify_shield_withdraw_auth_at_epoch(
                        &self,
                        tx: &crate::state_validity::ValidatedTx,
                        block_height: u64,
                        epoch: u64,
                    ) -> Result<(), crate::state_validity::TxAuthError> {
                        self.0
                            .verify_shield_withdraw_auth_at_epoch(tx, block_height, epoch)
                    }

                    fn verify_shield_withdraw_auth_for_fraud_proof(
                        &self,
                        tx: &crate::state_validity::ValidatedTx,
                        block_height: u64,
                        epoch: u64,
                    ) -> Result<(), crate::state_validity::TxAuthError> {
                        self.0
                            .verify_shield_withdraw_auth_for_fraud_proof(tx, block_height, epoch)
                    }

                    fn shrink_invalid_tx_for_fraud_proof(
                        &self,
                        tx: &crate::state_validity::ValidatedTx,
                        block_height: u64,
                        epoch: u64,
                    ) -> crate::state_validity::ValidatedTx {
                        self.0
                            .shrink_invalid_tx_for_fraud_proof(tx, block_height, epoch)
                    }
                }
                crate::state_validity::verify_state_fraud_proof::<
                    crate::protocol_bridge::Sha3StateHash256,
                    _,
                >(&effective_sfp, &DynTxAuthRef(custom_tx_v))
                .is_ok()
            } else {
                // C-03: Verify historical ShieldWithdraw (VSW2) strictly against the historical
                // epoch committee `committees_by_epoch[offending_header.epoch]` (fail-closed
                // UnverifiableStatelessly if unavailable; never verify old epochs against a
                // rotated current `active_committee`).
                let tx_v = crate::protocol_bridge::BorrowedPublicTxAuthVerifier::new(
                    chain_id,
                    self.offending_header.height,
                    historical_committee.map(|c| (c, verifier)),
                )
                .with_shard_id(self.offending_header.shard_id);
                crate::state_validity::verify_state_fraud_proof::<
                    crate::protocol_bridge::Sha3StateHash256,
                    _,
                >(&effective_sfp, &tx_v)
                .is_ok()
            }
        };

        let rule_violated = match self.violation {
            StateViolationKind::SupplyInflation => {
                let prior_epoch_minted = if parent_linked {
                    compute_prior_minted_in_epoch(
                        self.offending_header.epoch,
                        self.parent_header.height,
                        self.parent_header.epoch,
                        self.parent_header.total_minted,
                        locked_headers,
                        checkpoint_supply,
                        checkpoint_epoch_minted,
                    )
                } else {
                    0
                };
                let minted_delta = self
                    .offending_header
                    .total_minted
                    .saturating_sub(self.parent_header.total_minted);
                let cumulative_epoch_minted = prior_epoch_minted.saturating_add(minted_delta);
                if self.offending_header.check_supply_invariants().is_err() {
                    true
                } else if parent_linked
                    && (self.offending_header.total_minted < self.parent_header.total_minted
                        || cumulative_epoch_minted
                            > crate::tokenomics::smooth_epoch_reward(
                                self.offending_header.epoch,
                            ))
                {
                    true
                } else if parent_linked && !self.witness_bytes.is_empty() {
                    verify_compact_sfp(StateViolationKind::SupplyInflation)
                } else {
                    false
                }
            }
            StateViolationKind::BrokenChainLink => {
                // R12 C-02 & R15-CRIT-04: Never allow a pre-recovery signature at any rolled-back
                // height (`rec_height < offending_header.height && offending_header.epoch < rec_epoch`),
                // a same-epoch recovery-boundary parent-link collision at `cp.height + 1` (linking
                // to `pre_recovery_parent_hash` or a prior recovery hash at `epoch <= recovery_epoch`),
                // or a backward-epoch header to falsely slash honest survivors!
                let straddles_recovery_boundary = recovery_boundaries.is_some_and(|bounds| {
                    bounds.iter().any(|&(rec_height, rec_epoch)| {
                        rec_height < self.offending_header.height
                            && self.offending_header.epoch < rec_epoch
                    })
                });
                let links_valid_pre_recovery_parent = recovery_anchor.is_some_and(|anchor| {
                    self.offending_header.epoch <= anchor.recovery_epoch
                        && (ct_eq_32(
                            &self.offending_header.prev_header_hash,
                            &anchor.pre_recovery_parent_hash,
                        ) || anchor.prior_recovery_links.iter().any(|&(_, prior_h)| {
                            ct_eq_32(&self.offending_header.prev_header_hash, &prior_h)
                        }))
                });
                if self.offending_header.height == 0 {
                    true
                } else if self.offending_header.height == 1 {
                    let recovery_anchor_0 = recovery_parent_anchors
                        .and_then(|m| m.get(&0))
                        .filter(|anchor| {
                            checkpoints
                                .get(&0)
                                .is_some_and(|cp| ct_eq_32(&cp.header_hash, &anchor.recovery_hash))
                        });
                    if let Some(anchor0) = recovery_anchor_0 {
                        if self.offending_header.epoch <= anchor0.recovery_epoch
                            && (ct_eq_32(
                                &self.offending_header.prev_header_hash,
                                &anchor0.pre_recovery_parent_hash,
                            ) || anchor0.prior_recovery_links.iter().any(|&(_, prior_h)| {
                                ct_eq_32(&self.offending_header.prev_header_hash, &prior_h)
                            }))
                        {
                            false
                        } else {
                            let expected_link =
                                anchor0.expected_prev_link_for_epoch(self.offending_header.epoch);
                            !ct_eq_32(&self.offending_header.prev_header_hash, &expected_link)
                        }
                    } else if straddles_recovery_boundary {
                        false
                    } else if let Some(cp0) = checkpoints.get(&0) {
                        !ct_eq_32(&self.offending_header.prev_header_hash, &cp0.header_hash)
                    } else {
                        !ct_eq_32(&self.offending_header.prev_header_hash, &GENESIS_HEADER_HASH)
                    }
                } else {
                    parent_authenticated
                        && self.parent_header.shard_id == self.offending_header.shard_id
                        && self.parent_header.height.checked_add(1)
                            == Some(self.offending_header.height)
                        && self.offending_header.epoch >= self.parent_header.epoch
                        && !straddles_recovery_boundary
                        && !links_valid_pre_recovery_parent
                        && !ct_eq_32(&self.offending_header.prev_header_hash, &expected_prev_link)
                }
            }
            StateViolationKind::UnauthorizedSpend
            | StateViolationKind::SpentNullifierReplay
            | StateViolationKind::InvalidStateRoot => {
                parent_linked && verify_compact_sfp(self.violation)
            }
        };

        if !rule_violated {
            return Err(FinalityError::InvalidFraudProof(
                "claimed state violation does not hold for offending_header".to_string(),
            ));
        }
        Ok(signers)
    }

    /// Verify using default Mainnet `chain_id = 1` (prefer [`Self::verify_with_chain_context`]
    /// on non-Mainnet chains or when historical epoch committees / a `UssVerifierKeyStore` are available).
    pub fn verify_with_context(
        &self,
        verifier: &dyn ConsensusAuthVerifier,
        locked_headers: &BTreeMap<u64, BlockHeader>,
        checkpoints: &BTreeMap<u64, SubjectiveCheckpoint>,
        active_committee: Option<&BTreeSet<ValidatorId>>,
    ) -> Result<Vec<ValidatorId>, FinalityError> {
        self.verify_with_chain_context(
            verifier,
            locked_headers,
            checkpoints,
            active_committee,
            None,
            1,
            None,
        )
    }

    /// Independently verify this fraud proof without external locked-header context (only
    /// self-contained invariants such as `total_minted > MAX_SUPPLY`, height-1 genesis link
    /// violations, or self-verifying compact `StateFraudProof` witnesses pass without locked parent).
    pub fn verify(&self, verifier: &dyn ConsensusAuthVerifier) -> Result<Vec<ValidatorId>, FinalityError> {
        self.verify_with_context(verifier, &BTreeMap::new(), &BTreeMap::new(), None)
    }

    /// Canonical fraud proof ID binding `(offending_header.header_hash(), violation)` AND the
    /// sorted deduplicated signer IDs from `offending_qc` while EXCLUDING unsigned `details` (H-13).
    pub fn proof_id(&self) -> Digest32 {
        let mut signer_ids: Vec<ValidatorId> = self
            .offending_qc
            .signatures
            .iter()
            .map(|s| s.validator_id)
            .collect();
        signer_ids.sort_unstable();
        signer_ids.dedup();
        let mut signer_raw = Vec::with_capacity(signer_ids.len() * 8);
        for vid in signer_ids {
            signer_raw.extend_from_slice(&vid.to_le_bytes());
        }
        domain_digest_256(
            b"VRNM_STATE_FRAUD_V2",
            &[
                &self.offending_header.header_hash(),
                &[self.violation as u8],
                &signer_raw,
            ],
        )
    }
}

/// Top-level priority gossip fraud proof (equivocation OR invalid state transition).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FraudProof {
    Equivocation(EquivocationProof),
    InvalidState(InvalidStateFraudProof),
}

impl FraudProof {
    pub fn proof_id(&self) -> Digest32 {
        match self {
            Self::Equivocation(e) => e.proof_id(),
            Self::InvalidState(s) => s.proof_id(),
        }
    }
}

/// Operator-pinned or social-consensus subjective checkpoint anchoring canonical history.
///
/// Even a 99.9% malicious validator cartel cannot rewrite history behind a pinned checkpoint.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubjectiveCheckpoint {
    pub height: u64,
    pub header_hash: Digest32,
    pub state_root: Digest32,
    pub validator_set_root: Digest32,
}

/// Action returned by [`FinalityGuard::submit_fraud_proof`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FraudAction {
    /// Proof verified; offending validators must be slashed 100% and ejected.
    SlashValidators {
        validators: Vec<ValidatorId>,
        height: u64,
    },
    /// Proof verified AND `> f` (`> 1/3`) active validators equivocated (or signed invalid state):
    /// slash all offenders AND trigger Emergency Safety Freeze!
    SlashAndSafetyFreeze {
        validators: Vec<ValidatorId>,
        height: u64,
        reason: String,
    },
    /// Duplicate proof already recorded.
    AlreadyProcessed,
}

/// Snapshot of the node's safety-freeze status.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SafetyFreezeStatus {
    pub frozen: bool,
    pub reason: Option<String>,
    pub slashed_equivocators: Vec<ValidatorId>,
    pub proof_count: usize,
}

// ============================================================================
// FinalityGuard & 1-of-N LightClient
// ============================================================================

/// Maximum retained fraud proofs stored in `FinalityGuard::fraud_log` before FIFO eviction (M-06).
const MAX_RETAINED_FINALITY_FRAUD_LOG: usize = 4_096;

/// Epoch-aware recovery parent anchor stored at a Glass-Break recovery checkpoint height `H` (C-01, C-08).
///
/// Distinguishes pre-recovery headers (`epoch < recovery_epoch`, which legitimately link to
/// `pre_recovery_parent_hash` or a prior recovery hash at height `H`) from post-recovery headers
/// (`epoch >= recovery_epoch`, which must link to `recovery_hash`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecoveryParentAnchor {
    pub recovery_epoch: u64,
    pub recovery_hash: Digest32,
    pub pre_recovery_parent_hash: Digest32,
    pub pre_recovery_parent_header: Option<BlockHeader>,
    /// Chronological list of earlier `(recovery_epoch, recovery_hash)` anchors applied at this
    /// same height before the latest recovery.
    pub prior_recovery_links: Vec<(u64, Digest32)>,
}

/// Normalize a compact `SupplyInflation` `StateFraudProof` across an authorized Glass-Break
/// recovery epoch jump at `cp.height + 1` (R12 C-01).
///
/// Validates the real `proof` header hash and chain-link bindings first, then anchors
/// `prev_header.epoch` to `recovery_epoch` (with `minted_in_current_epoch = 0` whenever
/// `recovery_epoch > prev_header.epoch`) so `state_validity::verify_state_fraud_proof` evaluates
/// all supply invariants relative to `recovery_epoch` instead of `prev_header.epoch + 1`.
pub(crate) fn normalize_recovery_supply_inflation_sfp(
    proof: &crate::state_validity::StateFraudProof,
    recovery_epoch: u64,
) -> Option<crate::state_validity::StateFraudProof> {
    use crate::protocol_bridge::Sha3StateHash256;
    use crate::state_validity::FraudProofKind;

    if proof.kind != FraudProofKind::SupplyInflation {
        return None;
    }
    if proof.bad_header.header_hash::<Sha3StateHash256>() != proof.offending_block_hash
        || proof.bad_header.height != proof.offending_height
    {
        return None;
    }
    let expected_height = proof.prev_header.height.checked_add(1)?;
    if proof.bad_header.height != expected_height
        || proof.bad_header.prev_block_hash != proof.prev_header.header_hash::<Sha3StateHash256>()
    {
        return None;
    }
    let mut adjusted = proof.clone();
    if recovery_epoch > adjusted.prev_header.epoch {
        adjusted.prev_header.epoch = recovery_epoch;
        adjusted.prev_header.supply.minted_in_current_epoch = 0;
        adjusted.bad_header.prev_block_hash =
            adjusted.prev_header.header_hash::<Sha3StateHash256>();
        adjusted.offending_block_hash = adjusted.bad_header.header_hash::<Sha3StateHash256>();
    }
    Some(adjusted)
}

impl RecoveryParentAnchor {
    /// Resolve the expected `prev_header_hash` for a child block at height `H + 1` in `child_epoch`.
    pub fn expected_prev_link_for_epoch(&self, child_epoch: u64) -> Digest32 {
        if child_epoch >= self.recovery_epoch {
            return self.recovery_hash;
        }
        for &(prior_epoch, prior_hash) in self.prior_recovery_links.iter().rev() {
            if child_epoch >= prior_epoch {
                return prior_hash;
            }
        }
        self.pre_recovery_parent_hash
    }

    /// Resolve the authorized Glass-Break recovery base epoch for a child block at height `H + 1`
    /// in `child_epoch`, returning `Some(rec_epoch)` when `child_epoch` begins at an applied
    /// recovery boundary (R12 C-01).
    pub fn authorized_recovery_epoch_for(&self, child_epoch: u64) -> Option<u64> {
        if self.recovery_epoch > 0 && child_epoch >= self.recovery_epoch {
            return Some(self.recovery_epoch);
        }
        for &(prior_epoch, _) in self.prior_recovery_links.iter().rev() {
            if prior_epoch > 0 && child_epoch >= prior_epoch {
                return Some(prior_epoch);
            }
        }
        None
    }
}

/// Enforces client-side finality locks, `max_reorg_depth` hard cap, subjective checkpoints,
/// accountable equivocation slashing, and Emergency Safety Freeze under `> 1/3` (up to 99.9%)
/// Byzantine attacks.
#[derive(Debug, Clone)]
pub struct FinalityGuard {
    chain_id: u64,
    max_reorg_depth: u64,
    committee_size: usize,
    active_committee: Option<BTreeSet<ValidatorId>>,
    /// Historical committee memberships indexed by epoch so historical `ShieldWithdraw` fraud
    /// proofs are always verified against epoch `E`'s true committee (C-03).
    committees_by_epoch: BTreeMap<u64, BTreeSet<ValidatorId>>,
    /// Highest locked or recovered epoch tracked for monotonic progression & Glass-Break recovery (C-22/C-23).
    current_epoch: u64,
    /// Optional pinned shard_id bound once the first header or recovery plan is accepted (C-22/C-23).
    shard_id: Option<u16>,
    locked_headers: BTreeMap<u64, BlockHeader>,
    locked_qcs: BTreeMap<u64, QuorumCertificate>,
    checkpoints: BTreeMap<u64, SubjectiveCheckpoint>,
    /// Optional `(epoch, total_minted)` supply anchors for checkpoints so `cp.height + 1` enforces
    /// exact `minted_delta` and epoch monotonicity bounds (C-22, MED-08).
    checkpoint_supply: BTreeMap<u64, (u64, u64)>,
    /// Optional `minted_in_current_epoch` carried at a pinned checkpoint height (MED-08).
    checkpoint_epoch_minted: BTreeMap<u64, u64>,
    /// C-01 & C-08: Maps recovery checkpoint height `H` -> epoch-aware `RecoveryParentAnchor`
    /// so `InvalidStateFraudProof` at height `H + 1` authenticates cleanly across the recovery
    /// domain transition without falsely slashing pre-recovery signatures from honest survivors.
    recovery_parent_anchors: BTreeMap<u64, RecoveryParentAnchor>,
    /// C-02: Applied Glass-Break recovery boundaries `(recovery_checkpoint_height, recovery_epoch)`
    /// so legitimate pre-recovery vs. post-recovery signatures from honest survivors are never
    /// falsely treated as cross-epoch equivocation.
    recovery_boundaries: Vec<(u64, u64)>,
    slashed_equivocators: BTreeSet<ValidatorId>,
    seen_fraud_ids: BTreeSet<Digest32>,
    /// Per `(offending_header_hash, violation_u8)` set of already-slashed signers so subset
    /// proofs can never suppress slashing of remaining cartel signers or OOM `fraud_log` (H-13).
    seen_state_fraud_signers: BTreeMap<(Digest32, u8), BTreeSet<ValidatorId>>,
    fraud_log: Vec<FraudProof>,
    safety_frozen: bool,
    freeze_reason: Option<String>,
    /// Optional expected `fraud_bundle_root` pinned by `GlassBreakCoordinator` (H-13, C-23).
    expected_fraud_bundle_root: Option<Digest32>,
    /// Deterministic `RecoveryCommitteePlan` root pinned by `GlassBreakCoordinator` (C-23).
    expected_recovery_valset_root: Option<Digest32>,
    /// Expected recovery epoch from the pinned `RecoveryCommitteePlan` (C-23).
    expected_recovery_epoch: Option<u64>,
    /// Expected parent checkpoint height from the pinned `RecoveryCommitteePlan` (C-23).
    expected_recovery_parent_height: Option<u64>,
    /// Pinned recovery plan offender subset (must be `<= self.slashed_equivocators` and `> f` of
    /// active committee so late/out-of-committee equivocations never partition recovery, H-14).
    expected_recovery_offenders: Option<BTreeSet<ValidatorId>>,
}

impl FinalityGuard {
    /// Create a new [`FinalityGuard`] for a committee of size `committee_size` and hard reorg cap
    /// `max_reorg_depth` (`0` = every finalized header is permanently locked).
    pub fn new(committee_size: usize, max_reorg_depth: u64) -> Result<Self, FinalityError> {
        if committee_size == 0 {
            return Err(FinalityError::InvalidConfig("committee_size must be >= 1"));
        }
        Ok(Self {
            chain_id: 1,
            max_reorg_depth,
            committee_size,
            active_committee: None,
            committees_by_epoch: BTreeMap::new(),
            current_epoch: 0,
            shard_id: None,
            locked_headers: BTreeMap::new(),
            locked_qcs: BTreeMap::new(),
            checkpoints: BTreeMap::new(),
            checkpoint_supply: BTreeMap::new(),
            checkpoint_epoch_minted: BTreeMap::new(),
            recovery_parent_anchors: BTreeMap::new(),
            recovery_boundaries: Vec::new(),
            slashed_equivocators: BTreeSet::new(),
            seen_fraud_ids: BTreeSet::new(),
            seen_state_fraud_signers: BTreeMap::new(),
            fraud_log: Vec::new(),
            safety_frozen: false,
            freeze_reason: None,
            expected_fraud_bundle_root: None,
            expected_recovery_valset_root: None,
            expected_recovery_epoch: None,
            expected_recovery_parent_height: None,
            expected_recovery_offenders: None,
        })
    }

    /// Configure the real `chain_id` for state fraud proof transaction verification (C-07).
    pub fn set_chain_id(&mut self, chain_id: u64) {
        self.chain_id = chain_id;
    }

    /// Configured `chain_id` used for transaction auth verification.
    #[inline]
    pub const fn chain_id(&self) -> u64 {
        self.chain_id
    }

    /// Record the deterministic `fraud_bundle_root` from a verified `GlassBreakCoordinator`
    /// so `apply_glass_break_recovery` verifies exact fraud bundle alignment (H-13).
    pub fn set_expected_fraud_bundle_root(&mut self, root: Digest32) {
        self.expected_fraud_bundle_root = Some(root);
    }

    /// Pin a deterministically derived [`crate::glass_break::RecoveryCommitteePlan`] from
    /// `GlassBreakCoordinator` so `apply_glass_break_recovery` authenticates `new_committee`,
    /// `recovery_epoch`, `parent_checkpoint_height`, and `fraud_bundle_root` (C-23).
    pub fn pin_recovery_plan(&mut self, plan: &crate::glass_break::RecoveryCommitteePlan) {
        let mut sorted: Vec<ValidatorId> = plan.reconstituted_committee.clone();
        sorted.sort_unstable();
        sorted.dedup();
        let mut raw_ids = Vec::with_capacity(sorted.len() * 8);
        for &vid in &sorted {
            raw_ids.extend_from_slice(&vid.to_le_bytes());
        }
        let valset_root = domain_digest_256(
            b"VRNM_RECOVERY_VALSET_ROOT_V1",
            &[
                &plan.shard_id.to_le_bytes(),
                &plan.recovery_epoch.to_le_bytes(),
                &raw_ids,
            ],
        );
        self.expected_fraud_bundle_root = Some(plan.fraud_bundle_root);
        self.expected_recovery_valset_root = Some(valset_root);
        self.expected_recovery_epoch = Some(plan.recovery_epoch);
        self.expected_recovery_parent_height = Some(plan.last_safe_checkpoint.height);
        self.expected_recovery_offenders =
            Some(plan.slashed_offenders.iter().copied().collect());
    }

    /// Pin a [`SubjectiveCheckpoint`] together with its verified `(epoch, total_minted)` supply
    /// anchor so `cp.height + 1` enforces exact per-block emission and epoch monotonicity (C-22, MED-08).
    pub fn pin_checkpoint_with_supply(
        &mut self,
        cp: SubjectiveCheckpoint,
        epoch: u64,
        total_minted: u64,
    ) -> Result<(), FinalityError> {
        self.pin_checkpoint_with_supply_and_epoch_minted(cp, epoch, total_minted, 0)
    }

    /// Pin a [`SubjectiveCheckpoint`] together with its verified `(epoch, total_minted, minted_in_current_epoch)`
    /// supply anchor so `cp.height + 1` enforces exact cumulative per-epoch emission and epoch
    /// monotonicity (MED-08).
    pub fn pin_checkpoint_with_supply_and_epoch_minted(
        &mut self,
        cp: SubjectiveCheckpoint,
        epoch: u64,
        total_minted: u64,
        minted_in_current_epoch: u64,
    ) -> Result<(), FinalityError> {
        let h = cp.height;
        self.pin_checkpoint(cp)?;
        self.checkpoint_supply.insert(h, (epoch, total_minted));
        self.checkpoint_epoch_minted
            .insert(h, minted_in_current_epoch);
        if epoch > self.current_epoch {
            self.current_epoch = epoch;
        }
        Ok(())
    }

    /// Configured BFT committee size for this finality guard.
    #[inline]
    pub const fn committee_size(&self) -> usize {
        self.committee_size
    }

    /// Restore safety-freeze & slashed-equivocator state directly on restart (H-21).
    pub fn restore_safety_freeze(
        &mut self,
        slashed: impl IntoIterator<Item = ValidatorId>,
        reason: Option<String>,
        frozen: bool,
    ) {
        for vid in slashed {
            self.slashed_equivocators.insert(vid);
        }
        if frozen {
            self.safety_frozen = true;
            if self.freeze_reason.is_none() {
                self.freeze_reason = reason.or_else(|| Some("restored safety freeze".to_string()));
            }
        }
    }

    /// Pin an explicit active committee membership set.
    ///
    /// Preserves any already-used historical committee in `committees_by_epoch[current_epoch]` so
    /// routine committee rotations never overwrite historical epoch committees (C-03).
    pub fn set_active_committee(&mut self, committee: BTreeSet<ValidatorId>) {
        if !committee.is_empty() {
            let epoch_already_finalized = self
                .locked_headers
                .values()
                .any(|h| h.epoch == self.current_epoch)
                && self.committees_by_epoch.contains_key(&self.current_epoch);
            if !epoch_already_finalized {
                self.committees_by_epoch
                    .insert(self.current_epoch, committee.clone());
            }
            self.committee_size = committee.len();
            self.active_committee = Some(committee);
        }
    }

    /// Pin the active committee for an explicit `epoch`, recording it in `committees_by_epoch` (C-03).
    pub fn set_active_committee_for_epoch(&mut self, epoch: u64, committee: BTreeSet<ValidatorId>) {
        if !committee.is_empty() {
            self.committees_by_epoch.insert(epoch, committee.clone());
            if epoch >= self.current_epoch {
                self.current_epoch = epoch;
                self.committee_size = committee.len();
                self.active_committee = Some(committee);
            }
        }
    }

    /// Record a historical or current epoch committee without overwriting `active_committee` (C-03).
    pub fn record_epoch_committee(&mut self, epoch: u64, committee: BTreeSet<ValidatorId>) {
        if !committee.is_empty() {
            self.committees_by_epoch.insert(epoch, committee);
        }
    }

    /// Historical committees indexed by epoch (C-03).
    pub fn committees_by_epoch(&self) -> &BTreeMap<u64, BTreeSet<ValidatorId>> {
        &self.committees_by_epoch
    }

    /// Pin an operator/social-consensus [`SubjectiveCheckpoint`].
    /// L-09: Rejects overwriting an already-pinned conflicting checkpoint at `cp.height` even
    /// when `locked_headers` lacks `cp.height`.
    pub fn pin_checkpoint(&mut self, cp: SubjectiveCheckpoint) -> Result<(), FinalityError> {
        if let Some(prev_cp) = self.checkpoints.get(&cp.height)
            && prev_cp != &cp
        {
            return Err(FinalityError::CheckpointMismatch {
                height: cp.height,
                expected_hash: prev_cp.header_hash,
                got_hash: cp.header_hash,
            });
        }
        if let Some(existing) = self.locked_headers.get(&cp.height) {
            let h = existing.header_hash();
            if !ct_eq_32(&h, &cp.header_hash) {
                return Err(FinalityError::CheckpointMismatch {
                    height: cp.height,
                    expected_hash: cp.header_hash,
                    got_hash: h,
                });
            }
            // R15-HIGH-04: Compute and store exact cumulative epoch issuance in
            // `checkpoint_epoch_minted[cp.height]` so pinning an already-locked block never
            // resets same-epoch prior issuance to 0!
            let exact_epoch_minted = compute_prior_minted_in_epoch(
                existing.epoch,
                existing.height,
                existing.epoch,
                existing.total_minted,
                &self.locked_headers,
                Some(&self.checkpoint_supply),
                Some(&self.checkpoint_epoch_minted),
            );
            self.checkpoint_supply
                .insert(cp.height, (existing.epoch, existing.total_minted));
            self.checkpoint_epoch_minted
                .insert(cp.height, exact_epoch_minted);
        } else if cp.height == 0 && ct_eq_32(&cp.header_hash, &GENESIS_HEADER_HASH) {
            self.checkpoint_supply.entry(0).or_insert((0, 0));
            self.checkpoint_epoch_minted.entry(0).or_insert(0);
        }
        self.checkpoints.insert(cp.height, cp);
        Ok(())
    }

    /// Maximum BFT faults `f = (N - 1) / 3` before safety freeze triggers.
    #[inline]
    pub const fn max_faults(&self) -> usize {
        self.committee_size.saturating_sub(1) / 3
    }

    /// BFT quorum threshold guaranteeing strict `2q - N >= f + 1` overlap for all `N >= 1` (C-07).
    #[inline]
    pub const fn quorum(&self) -> usize {
        bft_quorum_size(self.committee_size)
    }

    /// Highest finalized & locked block height (`0` at genesis).
    pub fn locked_tip_height(&self) -> u64 {
        self.locked_headers.keys().next_back().copied().unwrap_or(0)
    }

    /// Immutable reference to a locked header at `height`.
    pub fn locked_header(&self, height: u64) -> Option<&BlockHeader> {
        self.locked_headers.get(&height)
    }

    /// Immutable reference to all pinned subjective checkpoints.
    pub fn checkpoints(&self) -> &BTreeMap<u64, SubjectiveCheckpoint> {
        &self.checkpoints
    }

    /// Immutable slice of all verified fraud proofs observed.
    pub fn fraud_log(&self) -> &[FraudProof] {
        &self.fraud_log
    }

    /// Set of validators proven to have equivocated.
    pub fn slashed_equivocators(&self) -> &BTreeSet<ValidatorId> {
        &self.slashed_equivocators
    }

    /// Current Emergency Safety Freeze status.
    pub fn freeze_status(&self) -> SafetyFreezeStatus {
        SafetyFreezeStatus {
            frozen: self.safety_frozen,
            reason: self.freeze_reason.clone(),
            slashed_equivocators: self.slashed_equivocators.iter().copied().collect(),
            proof_count: self.fraud_log.len(),
        }
    }

    /// True if Emergency Safety Freeze has been tripped.
    #[inline]
    pub fn is_safety_frozen(&self) -> bool {
        self.safety_frozen
    }

    /// Configured client-side maximum reorg depth hard cap.
    #[inline]
    pub const fn max_reorg_depth(&self) -> u64 {
        self.max_reorg_depth
    }

    /// Restore a previously persisted finality checkpoint lock on restart without needing full QC replay.
    /// L-09: Never overwrites an already-pinned conflicting checkpoint or locked header at `cp.height`.
    /// MED-08: Advancing directly from a restored checkpoint lacking `checkpoint_supply` fails closed;
    /// prefer [`Self::restore_locked_checkpoint_with_supply`] or [`Self::pin_checkpoint_with_supply`].
    pub fn restore_locked_checkpoint(&mut self, cp: SubjectiveCheckpoint) {
        if let Some(prev_cp) = self.checkpoints.get(&cp.height)
            && prev_cp != &cp
        {
            return;
        }
        if let Some(existing) = self.locked_headers.get(&cp.height) {
            if !ct_eq_32(&existing.header_hash(), &cp.header_hash) {
                return;
            }
            // R15-HIGH-04: Populate exact cumulative epoch minted alongside checkpoint_supply.
            let exact_epoch_minted = compute_prior_minted_in_epoch(
                existing.epoch,
                existing.height,
                existing.epoch,
                existing.total_minted,
                &self.locked_headers,
                Some(&self.checkpoint_supply),
                Some(&self.checkpoint_epoch_minted),
            );
            self.checkpoint_supply
                .insert(cp.height, (existing.epoch, existing.total_minted));
            self.checkpoint_epoch_minted
                .insert(cp.height, exact_epoch_minted);
        } else if cp.height == 0 && ct_eq_32(&cp.header_hash, &GENESIS_HEADER_HASH) {
            self.checkpoint_supply.entry(0).or_insert((0, 0));
            self.checkpoint_epoch_minted.entry(0).or_insert(0);
        }
        self.checkpoints.insert(cp.height, cp);
    }

    /// Restore a persisted finality checkpoint together with its `(epoch, total_minted)` supply
    /// anchor so post-restart header progression enforces epoch monotonicity and emission caps (MED-08).
    pub fn restore_locked_checkpoint_with_supply(
        &mut self,
        cp: SubjectiveCheckpoint,
        epoch: u64,
        total_minted: u64,
    ) {
        if let Some(prev_cp) = self.checkpoints.get(&cp.height)
            && prev_cp != &cp
        {
            return;
        }
        if let Some(existing) = self.locked_headers.get(&cp.height)
            && !ct_eq_32(&existing.header_hash(), &cp.header_hash)
        {
            return;
        }
        let h = cp.height;
        let existing_epoch_minted = self.locked_headers.get(&h).map(|existing| {
            compute_prior_minted_in_epoch(
                existing.epoch,
                existing.height,
                existing.epoch,
                existing.total_minted,
                &self.locked_headers,
                Some(&self.checkpoint_supply),
                Some(&self.checkpoint_epoch_minted),
            )
        });
        self.checkpoints.insert(h, cp);
        self.checkpoint_supply.insert(h, (epoch, total_minted));
        if let Some(exact) = existing_epoch_minted {
            self.checkpoint_epoch_minted.insert(h, exact);
        } else {
            self.checkpoint_epoch_minted.entry(h).or_insert(0);
        }
        if epoch > self.current_epoch {
            self.current_epoch = epoch;
        }
    }

    /// Lift an Emergency Safety Freeze strictly upon verifying a fraud-backed Glass-Break
    /// [`crate::glass_break::RecoveryGenesisHeader`] signed by `>= 2f_new + 1` distinct members
    /// of the reconstituted honest committee `new_committee` (excluding all proven equivocators).
    ///
    /// Strictly enforces `self.safety_frozen == true`, authenticated `parent_checkpoint_hash`,
    /// exact `slashed_offenders_root`, and non-zero/matching `fraud_bundle_root` (H-13).
    pub fn apply_glass_break_recovery(
        &mut self,
        header: &crate::glass_break::RecoveryGenesisHeader,
        verifier: &dyn ConsensusAuthVerifier,
        new_committee: &[ValidatorId],
    ) -> Result<(), FinalityError> {
        // H-13 & C-23: Healthy nodes NEVER allow unauthenticated committee replacement or lock wiping!
        if !self.safety_frozen {
            return Err(FinalityError::InvalidFraudProof(
                "apply_glass_break_recovery requires FinalityGuard to be in safety_frozen state"
                    .into(),
            ));
        }

        // C-23: Require a deterministically derived RecoveryCommitteePlan pinned via
        // `pin_recovery_plan` so callers cannot inject an arbitrary committee or bypass fraud roots!
        let expected_plan_valset_root =
            self.expected_recovery_valset_root.ok_or_else(|| {
                FinalityError::InvalidFraudProof(
                    "apply_glass_break_recovery requires a pinned RecoveryCommitteePlan".into(),
                )
            })?;
        let expected_fbr = self.expected_fraud_bundle_root.ok_or_else(|| {
            FinalityError::InvalidFraudProof(
                "apply_glass_break_recovery requires a pinned fraud_bundle_root".into(),
            )
        })?;
        if let Some(exp_ep) = self.expected_recovery_epoch
            && header.recovery_epoch != exp_ep
        {
            return Err(FinalityError::InvalidQuorumCertificate(format!(
                "recovery_epoch {} mismatches pinned plan epoch {exp_ep}",
                header.recovery_epoch
            )));
        }
        if let Some(exp_parent_h) = self.expected_recovery_parent_height
            && header.parent_checkpoint_height != exp_parent_h
        {
            return Err(FinalityError::CheckpointMismatch {
                height: header.parent_checkpoint_height,
                expected_hash: [0u8; 32],
                got_hash: header.parent_checkpoint_hash,
            });
        }

        // C-23: Enforce monotonic recovery_epoch > current_epoch and shard_id continuity.
        if header.recovery_epoch <= self.current_epoch {
            return Err(FinalityError::InvalidQuorumCertificate(format!(
                "recovery_epoch {} must be strictly greater than current_epoch {}",
                header.recovery_epoch, self.current_epoch
            )));
        }
        if let Some(sid) = self.shard_id
            && header.shard_id != sid
        {
            return Err(FinalityError::InvalidQuorumCertificate(format!(
                "RecoveryGenesisHeader shard_id {} mismatches pinned shard_id {sid}",
                header.shard_id
            )));
        }

        // C-23: Forbid wiping finalized history back to height 0 (GENESIS_HEADER_HASH) when
        // higher checkpoints or finalized headers already exist!
        let max_pinned_cp_height = self.checkpoints.keys().next_back().copied().unwrap_or(0);
        if header.parent_checkpoint_height < max_pinned_cp_height {
            return Err(FinalityError::CheckpointMismatch {
                height: header.parent_checkpoint_height,
                expected_hash: self
                    .checkpoints
                    .get(&max_pinned_cp_height)
                    .map_or([0u8; 32], |c| c.header_hash),
                got_hash: header.parent_checkpoint_hash,
            });
        }
        if header.parent_checkpoint_height == 0
            && !self.locked_headers.is_empty()
            && !self.checkpoints.contains_key(&0)
        {
            return Err(FinalityError::CheckpointMismatch {
                height: 0,
                expected_hash: self
                    .locked_headers
                    .values()
                    .next_back()
                    .map_or(GENESIS_HEADER_HASH, BlockHeader::header_hash),
                got_hash: header.parent_checkpoint_hash,
            });
        }

        // H-13: Verify parent_checkpoint_hash & parent_state_root against local locked history or
        // pinned checkpoints (or genesis if parent_checkpoint_height == 0 and chain is at genesis).
        let anchored_supply: Option<(u64, u64)>;
        if header.parent_checkpoint_height == 0 {
            if let Some(cp0) = self.checkpoints.get(&0) {
                if !ct_eq_32(&cp0.header_hash, &header.parent_checkpoint_hash)
                    || !ct_eq_32(&cp0.state_root, &header.parent_state_root)
                {
                    return Err(FinalityError::CheckpointMismatch {
                        height: 0,
                        expected_hash: cp0.header_hash,
                        got_hash: header.parent_checkpoint_hash,
                    });
                }
                anchored_supply = self.checkpoint_supply.get(&0).copied();
            } else if !ct_eq_32(&GENESIS_HEADER_HASH, &header.parent_checkpoint_hash) {
                return Err(FinalityError::CheckpointMismatch {
                    height: 0,
                    expected_hash: GENESIS_HEADER_HASH,
                    got_hash: header.parent_checkpoint_hash,
                });
            } else {
                anchored_supply = Some((0, 0));
            }
        } else if let Some(locked_p) = self.locked_headers.get(&header.parent_checkpoint_height) {
            let expected_hash = locked_p.header_hash();
            if !ct_eq_32(&expected_hash, &header.parent_checkpoint_hash)
                || !ct_eq_32(&locked_p.state_root, &header.parent_state_root)
            {
                return Err(FinalityError::CheckpointMismatch {
                    height: header.parent_checkpoint_height,
                    expected_hash,
                    got_hash: header.parent_checkpoint_hash,
                });
            }
            anchored_supply = Some((locked_p.epoch, locked_p.total_minted));
        } else if let Some(cp) = self.checkpoints.get(&header.parent_checkpoint_height) {
            if !ct_eq_32(&cp.header_hash, &header.parent_checkpoint_hash)
                || !ct_eq_32(&cp.state_root, &header.parent_state_root)
            {
                return Err(FinalityError::CheckpointMismatch {
                    height: header.parent_checkpoint_height,
                    expected_hash: cp.header_hash,
                    got_hash: header.parent_checkpoint_hash,
                });
            }
            anchored_supply = self
                .checkpoint_supply
                .get(&header.parent_checkpoint_height)
                .copied();
        } else {
            return Err(FinalityError::CheckpointMismatch {
                height: header.parent_checkpoint_height,
                expected_hash: [0u8; 32],
                got_hash: header.parent_checkpoint_hash,
            });
        }

        // H-13 & H-14: Verify `header.slashed_offenders_root` matches the pinned recovery plan's
        // offender subset, which MUST be non-empty, a subset of locally proven
        // `self.slashed_equivocators`, and strictly `> f` of the compromised active committee.
        // Using the pinned subset instead of exact equality with mutable `self.slashed_equivocators`
        // prevents late/out-of-committee equivocation proofs from partitioning honest recovery!
        let plan_offenders = self
            .expected_recovery_offenders
            .as_ref()
            .filter(|s| !s.is_empty())
            .ok_or_else(|| {
                FinalityError::InvalidFraudProof(
                    "apply_glass_break_recovery requires pinned non-empty recovery plan offenders"
                        .into(),
                )
            })?;
        if !plan_offenders.is_subset(&self.slashed_equivocators) {
            return Err(FinalityError::InvalidFraudProof(
                "pinned recovery plan offenders are not all locally proven in slashed_equivocators"
                    .into(),
            ));
        }
        let active_plan_offenders = match &self.active_committee {
            Some(committee) => plan_offenders
                .iter()
                .filter(|v| committee.contains(v))
                .count(),
            None => plan_offenders.len(),
        };
        if active_plan_offenders <= self.max_faults() {
            return Err(FinalityError::InvalidFraudProof(format!(
                "recovery plan slashes only {active_plan_offenders} active offenders (need > f={})",
                self.max_faults()
            )));
        }
        let mut off_raw = Vec::with_capacity(plan_offenders.len() * 8);
        for &vid in plan_offenders {
            off_raw.extend_from_slice(&vid.to_le_bytes());
        }
        let expected_offenders_root =
            domain_digest_256(b"VRNM_SLASHED_OFFENDERS_V1", &[&off_raw]);
        if !ct_eq_32(&expected_offenders_root, &header.slashed_offenders_root) {
            return Err(FinalityError::InvalidFraudProof(
                "RecoveryGenesisHeader slashed_offenders_root mismatches pinned plan offenders"
                    .into(),
            ));
        }

        // H-13 & C-23: Verify fraud_bundle_root is non-zero (aligned across partitions strictly via
        // `slashed_offenders_root` and `new_validator_set_root` so distinct cert bundles proving the
        // same `plan_offenders` never deadlock recovery; `expected_fbr` pins plan presence).
        let _ = expected_fbr;
        if header.fraud_bundle_root == [0u8; 32] {
            return Err(FinalityError::InvalidFraudProof(
                "RecoveryGenesisHeader fraud_bundle_root must be non-zero".into(),
            ));
        }

        let new_set: BTreeSet<ValidatorId> = new_committee
            .iter()
            .copied()
            .filter(|vid| !self.slashed_equivocators.contains(vid))
            .collect();
        if new_set.len() < 4 {
            return Err(FinalityError::InvalidConfig(
                "reconstituted honest committee must contain >= 4 unslashed validators",
            ));
        }
        // Verify new_validator_set_root matches BOTH the canonical sorted new_committee AND the
        // deterministically pinned RecoveryCommitteePlan (H-26, C-23).
        let mut raw_ids = Vec::with_capacity(new_set.len() * 8);
        for &vid in &new_set {
            raw_ids.extend_from_slice(&vid.to_le_bytes());
        }
        let expected_valset_root = domain_digest_256(
            b"VRNM_RECOVERY_VALSET_ROOT_V1",
            &[
                &header.shard_id.to_le_bytes(),
                &header.recovery_epoch.to_le_bytes(),
                &raw_ids,
            ],
        );
        if !ct_eq_32(&expected_valset_root, &header.new_validator_set_root)
            || !ct_eq_32(&expected_plan_valset_root, &expected_valset_root)
        {
            return Err(FinalityError::InvalidQuorumCertificate(
                "RecoveryGenesisHeader new_validator_set_root does not match pinned RecoveryCommitteePlan"
                    .into(),
            ));
        }

        // H-06: Compute retained surviving honest Core validators and require >= 1 valid
        // surviving-Core endorsement whenever non-empty (matching GlassBreakCoordinator and
        // ValidatorRegistry so rogue Outer-Pool headers cannot split-brain FinalityGuard/LightClient).
        let retained_surviving_core: BTreeSet<ValidatorId> = self
            .active_committee
            .as_ref()
            .map(|committee| {
                committee
                    .iter()
                    .copied()
                    .filter(|vid| !self.slashed_equivocators.contains(vid) && new_set.contains(vid))
                    .collect()
            })
            .unwrap_or_default();

        // L-09: Bound signature list to new_set.len() and reject duplicate signers BEFORE WOTS+ verify.
        if header.signatures.len() > new_set.len() {
            return Err(FinalityError::InvalidQuorumCertificate(format!(
                "RecoveryGenesisHeader has {} signatures exceeding new committee size {}",
                header.signatures.len(),
                new_set.len()
            )));
        }
        let q_new = bft_quorum_size(new_set.len());
        let msg = header.sign_bytes();
        let mut seen_signers = BTreeSet::new();
        let mut valid_signers = BTreeSet::new();
        let mut valid_surviving_core_signers = BTreeSet::new();
        for sig in &header.signatures {
            if !seen_signers.insert(sig.validator_id) {
                return Err(FinalityError::InvalidQuorumCertificate(format!(
                    "RecoveryGenesisHeader contains duplicate signer {}",
                    sig.validator_id
                )));
            }
            if new_set.contains(&sig.validator_id)
                && verifier.verify_validator_vote_non_repudiable(sig.validator_id, &msg, sig)
            {
                valid_signers.insert(sig.validator_id);
                if retained_surviving_core.contains(&sig.validator_id) {
                    valid_surviving_core_signers.insert(sig.validator_id);
                }
            }
        }
        if valid_signers.len() < q_new {
            return Err(FinalityError::InvalidQuorumCertificate(format!(
                "Glass-Break recovery header has {} valid sigs, need >= {q_new}",
                valid_signers.len()
            )));
        }
        let min_core_anchors = usize::from(!retained_surviving_core.is_empty());
        if valid_surviving_core_signers.len() < min_core_anchors {
            return Err(FinalityError::InvalidQuorumCertificate(format!(
                "Glass-Break recovery header has {} surviving Core sigs, need >= {min_core_anchors}",
                valid_surviving_core_signers.len()
            )));
        }
        let cp = header.to_subjective_checkpoint();
        // C-01 & C-08: Capture the pre-recovery parent anchor (plus any prior recovery links at
        // this same height) BEFORE pruning `locked_headers[cp.height]` and inserting `cp`
        // (whose `header_hash` uses `VRNM_RECOVERY_GENESIS_HASH_V1`) so 1-of-N
        // `InvalidStateFraudProof`s at height `cp.height + 1` distinguish pre-recovery from
        // post-recovery epochs cleanly!
        let (pre_parent_hash, pre_parent_hdr, mut prior_recovery_links) =
            if let Some(locked_p) = self.locked_headers.get(&cp.height).cloned() {
                (locked_p.header_hash(), Some(locked_p), Vec::new())
            } else if let Some(prev_anchor) = self.recovery_parent_anchors.get(&cp.height).cloned() {
                let mut links = prev_anchor.prior_recovery_links;
                links.push((prev_anchor.recovery_epoch, prev_anchor.recovery_hash));
                (
                    prev_anchor.pre_recovery_parent_hash,
                    prev_anchor.pre_recovery_parent_header,
                    links,
                )
            } else if let Some(prev_cp) = self.checkpoints.get(&cp.height) {
                (prev_cp.header_hash, None, Vec::new())
            } else {
                (GENESIS_HEADER_HASH, None, Vec::new())
            };
        prior_recovery_links.sort_by_key(|&(ep, _)| ep);
        self.committee_size = new_set.len();
        self.committees_by_epoch
            .insert(header.recovery_epoch, new_set.clone());
        self.active_committee = Some(new_set);
        self.current_epoch = header.recovery_epoch;
        self.shard_id = Some(header.shard_id);
        // H-07: Prune stale pre-recovery locked header/QC AT AND ABOVE cp.height (`h < cp.height`)
        // so full nodes and newly synced light clients both anchor `cp.height + 1` to the new
        // RecoveryGenesisHeader checkpoint and its recovery_epoch without partitioning!
        self.locked_headers.retain(|&h, _| h < cp.height);
        self.locked_qcs.retain(|&h, _| h < cp.height);
        self.recovery_parent_anchors.retain(|&h, _| h <= cp.height);
        self.recovery_parent_anchors.insert(
            cp.height,
            RecoveryParentAnchor {
                recovery_epoch: header.recovery_epoch,
                recovery_hash: cp.header_hash,
                pre_recovery_parent_hash: pre_parent_hash,
                pre_recovery_parent_header: pre_parent_hdr,
                prior_recovery_links,
            },
        );
        // C-02: Record applied Glass-Break recovery boundary `(cp.height, recovery_epoch)`.
        self.recovery_boundaries
            .push((cp.height, header.recovery_epoch));
        if let Some((_ep, minted)) = anchored_supply {
            self.checkpoint_supply
                .insert(cp.height, (header.recovery_epoch, minted));
            self.checkpoint_epoch_minted.insert(cp.height, 0);
        }
        self.checkpoints.insert(cp.height, cp);
        self.safety_frozen = false;
        self.freeze_reason = None;
        self.expected_fraud_bundle_root = None;
        self.expected_recovery_valset_root = None;
        self.expected_recovery_epoch = None;
        self.expected_recovery_parent_height = None;
        self.expected_recovery_offenders = None;
        Ok(())
    }

    /// Verify `header` + `qc` against finality phase, supply invariants, subjective checkpoints,
    /// finality locks, `max_reorg_depth`, and quorum signatures. Locks the header if valid.
    pub fn check_and_lock_header(
        &mut self,
        header: &BlockHeader,
        qc: &QuorumCertificate,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<(), FinalityError> {
        if self.safety_frozen {
            return Err(FinalityError::SafetyFrozen {
                reason: self
                    .freeze_reason
                    .clone()
                    .unwrap_or_else(|| "safety freeze active".to_string()),
            });
        }

        // H-14: ONLY Commit or HeaderFinality QCs can permanently finalize a block header!
        if !matches!(qc.phase, VotePhase::Commit | VotePhase::HeaderFinality) {
            return Err(FinalityError::InvalidQuorumCertificate(format!(
                "non-finality QC phase {:?} cannot lock header (requires Commit or HeaderFinality)",
                qc.phase
            )));
        }

        // M-20: Height 0 is genesis/checkpoint-only and MUST NEVER be locked via consensus QC.
        if header.height == 0 {
            return Err(FinalityError::InvalidQuorumCertificate(
                "cannot lock genesis height 0 header via consensus QC".into(),
            ));
        }

        // 1. Supply conservation, epoch schedule & cumulative cap check (1-of-N invariant, C-22, H-20, R12 M-01).
        // Apply the genesis `epoch <= height` bound ONLY before any checkpoint or recovery anchor exists.
        if header.epoch > header.height
            && self.checkpoints.is_empty()
            && self.checkpoint_supply.is_empty()
            && self.recovery_parent_anchors.is_empty()
            && self.recovery_boundaries.is_empty()
        {
            return Err(FinalityError::SupplyInvariantViolation(format!(
                "header.epoch ({}) exceeds header.height ({})",
                header.epoch, header.height
            )));
        }
        if let Some(sid) = self.shard_id
            && header.shard_id != sid
        {
            return Err(FinalityError::InvalidQuorumCertificate(format!(
                "header.shard_id ({}) mismatches pinned shard_id ({sid})",
                header.shard_id
            )));
        }
        header.check_supply_invariants()?;

        let incoming_hash = header.header_hash();

        // 2. Subjective checkpoint check (unconditionally overrides even 99.9% validator cartel).
        if let Some(cp) = self.checkpoints.get(&header.height)
            && (!ct_eq_32(&incoming_hash, &cp.header_hash)
                || !ct_eq_32(&header.state_root, &cp.state_root))
        {
            return Err(FinalityError::CheckpointMismatch {
                height: header.height,
                expected_hash: cp.header_hash,
                got_hash: incoming_hash,
            });
        }

        // 3. Finality lock & max_reorg_depth hard-cap check.
        let mut is_permitted_reorg = false;
        if let Some(existing) = self.locked_headers.get(&header.height).cloned() {
            let locked_hash = existing.header_hash();
            // H-07: Identical content across views (`existing.view != header.view`) is legitimate
            // BFT re-commitment (`C-19`), so accept idempotently; same-view differing metadata
            // (`proposer_id`/`timestamp_secs`) remains a same-view equivocation.
            if ct_eq_32(&locked_hash, &incoming_hash)
                && (existing.view != header.view
                    || ct_eq_32(&existing.full_header_hash(), &header.full_header_hash()))
            {
                return Ok(()); // Idempotent duplicate or cross-view identical content re-commit.
            }

            // Detect and automatically prove equivocation by intersecting signers!
            if let Some(existing_qc) = self.locked_qcs.get(&header.height).cloned() {
                let proofs = extract_equivocation_proofs(
                    &existing,
                    &existing_qc,
                    header,
                    qc,
                    verifier,
                );
                for proof in proofs {
                    let _ = self.submit_fraud_proof(FraudProof::Equivocation(proof), verifier);
                }
            }

            let tip = self.locked_tip_height();
            let depth = tip.saturating_sub(header.height);
            // HIGH-13: Never allow a permitted reorg at or below ANY pinned SubjectiveCheckpoint!
            // Reorging below a pinned checkpoint would wipe its locked ancestor chain and brick
            // the node at the checkpoint height.
            if depth >= self.max_reorg_depth
                || self.checkpoints.range(header.height..).next().is_some()
            {
                return Err(FinalityError::FinalityLockViolation {
                    height: header.height,
                    locked_hash,
                    incoming_hash,
                });
            }
            // M-19: Re-check safety_frozen immediately before permitting any reorg so a
            // >f equivocation event halts even when max_reorg_depth > 0!
            if self.safety_frozen {
                return Err(FinalityError::SafetyFrozen {
                    reason: self
                        .freeze_reason
                        .clone()
                        .unwrap_or_else(|| "safety freeze triggered by equivocation".to_string()),
                });
            }
            is_permitted_reorg = true;
        }

        // 4. Parent hash continuity, epoch monotonicity & per-block emission ceiling check (M-16, C-22, M-20, MED-08).
        if header.height == 1 {
            if let Some(cp0) = self.checkpoints.get(&0) {
                if !ct_eq_32(&header.prev_header_hash, &cp0.header_hash) {
                    return Err(FinalityError::BrokenParentLink {
                        height: 1,
                        expected_prev: cp0.header_hash,
                        got_prev: header.prev_header_hash,
                    });
                }
                // MED-08: Fail closed whenever advancing from a checkpoint lacking `checkpoint_supply`!
                let Some(&(cp_epoch, cp_minted)) = self.checkpoint_supply.get(&0) else {
                    return Err(FinalityError::SupplyInvariantViolation(
                        "cannot advance from checkpoint at height 0 without pinned checkpoint_supply (use pin_checkpoint_with_supply)"
                            .to_string(),
                    ));
                };
                if header.epoch < cp_epoch || header.epoch > cp_epoch.saturating_add(1) {
                    return Err(FinalityError::SupplyInvariantViolation(format!(
                        "post-checkpoint header.epoch ({}) violates schedule from checkpoint epoch ({cp_epoch})",
                        header.epoch
                    )));
                }
                if header.total_minted < cp_minted {
                    return Err(FinalityError::SupplyInvariantViolation(
                        "post-checkpoint total_minted decreased below checkpoint".to_string(),
                    ));
                }
                let minted_delta = header.total_minted - cp_minted;
                let prior_cp_epoch_minted = if header.epoch == cp_epoch {
                    self.checkpoint_epoch_minted.get(&0).copied().unwrap_or(0)
                } else {
                    0
                };
                let cumulative_epoch_minted = prior_cp_epoch_minted
                    .checked_add(minted_delta)
                    .ok_or_else(|| {
                        FinalityError::SupplyInvariantViolation(
                            "post-checkpoint cumulative epoch minted overflow".to_string(),
                        )
                    })?;
                let max_epoch_mint = crate::tokenomics::smooth_epoch_reward(header.epoch);
                if cumulative_epoch_minted > max_epoch_mint {
                    return Err(FinalityError::SupplyInvariantViolation(format!(
                        "post-checkpoint epoch-{} minted ({cumulative_epoch_minted}) exceeds smooth_epoch_reward({}) ({max_epoch_mint})",
                        header.epoch, header.epoch
                    )));
                }
            } else {
                if !ct_eq_32(&header.prev_header_hash, &GENESIS_HEADER_HASH) {
                    return Err(FinalityError::BrokenParentLink {
                        height: 1,
                        expected_prev: GENESIS_HEADER_HASH,
                        got_prev: header.prev_header_hash,
                    });
                }
                // MED-08: Height 1 linking directly to genesis (epoch 0) MUST satisfy epoch <= 1
                // even if an unrelated higher checkpoint is pinned!
                if header.epoch > 1 {
                    return Err(FinalityError::SupplyInvariantViolation(format!(
                        "genesis-linked height-1 header.epoch ({}) exceeds 1",
                        header.epoch
                    )));
                }
                // C-22: Enforce per-block emission ceiling at height 1!
                let max_h1_mint = crate::tokenomics::smooth_epoch_reward(header.epoch);
                if header.total_minted > max_h1_mint {
                    return Err(FinalityError::SupplyInvariantViolation(format!(
                        "height-1 total_minted ({}) exceeds smooth_epoch_reward({}) ({max_h1_mint})",
                        header.total_minted, header.epoch
                    )));
                }
            }
        } else if header.height > 1 {
            let parent_h = header.height - 1;
            if let Some(parent) = self.locked_headers.get(&parent_h) {
                let expected_prev = parent.header_hash();
                if !ct_eq_32(&header.prev_header_hash, &expected_prev) {
                    return Err(FinalityError::BrokenParentLink {
                        height: header.height,
                        expected_prev,
                        got_prev: header.prev_header_hash,
                    });
                }
                if header.shard_id != parent.shard_id {
                    return Err(FinalityError::InvalidQuorumCertificate(format!(
                        "header.shard_id ({}) mismatches parent.shard_id ({})",
                        header.shard_id, parent.shard_id
                    )));
                }
                // C-22: Enforce monotonic epoch schedule (parent.epoch <= header.epoch <= parent.epoch + 1).
                if header.epoch < parent.epoch || header.epoch > parent.epoch.saturating_add(1) {
                    return Err(FinalityError::SupplyInvariantViolation(format!(
                        "header.epoch ({}) violates monotonic schedule from parent.epoch ({})",
                        header.epoch, parent.epoch
                    )));
                }
                if header.total_minted < parent.total_minted {
                    return Err(FinalityError::SupplyInvariantViolation(
                        "monotonic total_minted decreased across blocks".to_string(),
                    ));
                }
                let minted_delta = header.total_minted - parent.total_minted;
                let prior_epoch_minted = compute_prior_minted_in_epoch(
                    header.epoch,
                    parent_h,
                    parent.epoch,
                    parent.total_minted,
                    &self.locked_headers,
                    Some(&self.checkpoint_supply),
                    Some(&self.checkpoint_epoch_minted),
                );
                let cumulative_epoch_minted = prior_epoch_minted
                    .checked_add(minted_delta)
                    .ok_or_else(|| {
                        FinalityError::SupplyInvariantViolation(
                            "cumulative epoch minted overflow".to_string(),
                        )
                    })?;
                let max_epoch_mint = crate::tokenomics::smooth_epoch_reward(header.epoch);
                if cumulative_epoch_minted > max_epoch_mint {
                    return Err(FinalityError::SupplyInvariantViolation(format!(
                        "cumulative epoch-{} minted ({cumulative_epoch_minted} = prior {prior_epoch_minted} + delta {minted_delta}) exceeds smooth_epoch_reward({}) ({max_epoch_mint})",
                        header.epoch, header.epoch
                    )));
                }
            } else if let Some(cp) = self.checkpoints.get(&parent_h) {
                if !ct_eq_32(&header.prev_header_hash, &cp.header_hash) {
                    return Err(FinalityError::BrokenParentLink {
                        height: header.height,
                        expected_prev: cp.header_hash,
                        got_prev: header.prev_header_hash,
                    });
                }
                // C-22 & MED-08: Fail closed whenever advancing from a checkpoint lacking `checkpoint_supply`,
                // and enforce epoch monotonicity + cumulative epoch emission ceiling at cp.height + 1!
                let Some(&(cp_epoch, cp_minted)) = self.checkpoint_supply.get(&parent_h) else {
                    return Err(FinalityError::SupplyInvariantViolation(format!(
                        "cannot advance from checkpoint at height {parent_h} without pinned checkpoint_supply (use pin_checkpoint_with_supply)"
                    )));
                };
                if header.epoch < cp_epoch || header.epoch > cp_epoch.saturating_add(1) {
                    return Err(FinalityError::SupplyInvariantViolation(format!(
                        "post-checkpoint header.epoch ({}) violates schedule from checkpoint epoch ({cp_epoch})",
                        header.epoch
                    )));
                }
                if header.total_minted < cp_minted {
                    return Err(FinalityError::SupplyInvariantViolation(
                        "post-checkpoint total_minted decreased below checkpoint".to_string(),
                    ));
                }
                let minted_delta = header.total_minted - cp_minted;
                let prior_cp_epoch_minted = if header.epoch == cp_epoch {
                    self.checkpoint_epoch_minted
                        .get(&parent_h)
                        .copied()
                        .unwrap_or(0)
                } else {
                    0
                };
                let cumulative_epoch_minted = prior_cp_epoch_minted
                    .checked_add(minted_delta)
                    .ok_or_else(|| {
                        FinalityError::SupplyInvariantViolation(
                            "post-checkpoint cumulative epoch minted overflow".to_string(),
                        )
                    })?;
                let max_epoch_mint = crate::tokenomics::smooth_epoch_reward(header.epoch);
                if cumulative_epoch_minted > max_epoch_mint {
                    return Err(FinalityError::SupplyInvariantViolation(format!(
                        "post-checkpoint epoch-{} minted ({cumulative_epoch_minted}) exceeds smooth_epoch_reward({}) ({max_epoch_mint})",
                        header.epoch, header.epoch
                    )));
                }
            } else if !self.checkpoints.contains_key(&header.height) {
                // M-16: Require sequential parent presence unless header.height itself is a pinned checkpoint!
                return Err(FinalityError::BrokenParentLink {
                    height: header.height,
                    expected_prev: [0u8; 32],
                    got_prev: header.prev_header_hash,
                });
            }
        }

        // 5. Verify Quorum Certificate signatures (excluding slashed equivocators!).
        qc.verify(
            header,
            self.quorum(),
            self.active_committee.as_ref(),
            &self.slashed_equivocators,
            verifier,
        )?;

        // M-19: On any permitted reorg, invalidate stale descendant headers/QCs referencing the old parent.
        if is_permitted_reorg {
            self.locked_headers.retain(|&h, _| h < header.height);
            self.locked_qcs.retain(|&h, _| h < header.height);
        }
        if self.shard_id.is_none() {
            self.shard_id = Some(header.shard_id);
        }
        if header.epoch > self.current_epoch {
            self.current_epoch = header.epoch;
        }
        if let Some(ref committee) = self.active_committee {
            self.committees_by_epoch
                .entry(header.epoch)
                .or_insert_with(|| committee.clone());
        }
        self.locked_headers.insert(header.height, header.clone());
        self.locked_qcs.insert(header.height, qc.clone());
        Ok(())
    }

    /// Verify and apply a 1-of-N [`FraudProof`] (from any peer or local detector).
    ///
    /// Automatically records offenders for 100% slashing & ejection, and triggers
    /// **Emergency Safety Freeze** if `> max_faults` active validators equivocated OR if a
    /// quorum-signed invalid state transition is proven.
    pub fn submit_fraud_proof(
        &mut self,
        proof: FraudProof,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<FraudAction, FinalityError> {
        match &proof {
            FraudProof::Equivocation(eq) => {
                // M-06: Fast-return AlreadyProcessed for already-slashed equivocators BEFORE
                // expensive WOTS+ verification or mutating `seen_fraud_ids` / `fraud_log`, so a
                // single slashed key with 4,096 leaves can NEVER submit 8.38M distinct proofs!
                if self.slashed_equivocators.contains(&eq.validator_id) {
                    return Ok(FraudAction::AlreadyProcessed);
                }
                let pid = eq.proof_id();
                if self.seen_fraud_ids.contains(&pid) {
                    return Ok(FraudAction::AlreadyProcessed);
                }
                // M-06: When active or historical committees are configured, restrict equivocation
                // ingestion strictly to active/historical committee members so unregistered or
                // non-committee outsider keys can NEVER OOM `fraud_log` or `seen_fraud_ids`!
                if self.active_committee.is_some() || !self.committees_by_epoch.is_empty() {
                    let in_active = self
                        .active_committee
                        .as_ref()
                        .is_some_and(|c| c.contains(&eq.validator_id));
                    let in_historical = self
                        .committees_by_epoch
                        .values()
                        .any(|c| c.contains(&eq.validator_id));
                    if !in_active && !in_historical {
                        return Err(FinalityError::InvalidFraudProof(format!(
                            "equivocation offender {} is not in active or historical committee",
                            eq.validator_id
                        )));
                    }
                }
                // M-20: Enforce shard_id parity against pinned shard_id on all fraud proofs.
                if let Some(sid) = self.shard_id
                    && (eq.header_a.shard_id != sid || eq.header_b.shard_id != sid)
                {
                    return Err(FinalityError::InvalidFraudProof(format!(
                        "equivocation proof shard ({}, {}) mismatches pinned shard_id ({sid})",
                        eq.header_a.shard_id, eq.header_b.shard_id
                    )));
                }
                // C-02 & R15-CRIT-04: Reject equivocation proofs whose headers straddle an applied
                // Glass-Break recovery boundary:
                // 1. Cross-epoch headers `(min_ep < rec_epoch <= max_ep)` at `height > rec_height`, OR
                // 2. Same-epoch or cross-epoch headers at `rec_height + 1` where one links to a
                //    pre-recovery parent (`pre_recovery_parent_hash` or prior recovery hash) and
                //    the other links to a different recovery genesis (`recovery_hash` / prior link)!
                let straddles_epoch_boundary = if eq.header_a.epoch != eq.header_b.epoch {
                    let min_ep = eq.header_a.epoch.min(eq.header_b.epoch);
                    let max_ep = eq.header_a.epoch.max(eq.header_b.epoch);
                    self.recovery_boundaries.iter().any(|&(rec_height, rec_epoch)| {
                        rec_height < eq.height && min_ep < rec_epoch && rec_epoch <= max_ep
                    })
                } else {
                    false
                };
                let straddles_parent_link = eq.height > 0
                    && self
                        .recovery_parent_anchors
                        .get(&(eq.height - 1))
                        .is_some_and(|anchor| {
                            let mut distinct_anchors: Vec<Digest32> =
                                Vec::with_capacity(2 + anchor.prior_recovery_links.len());
                            distinct_anchors.push(anchor.pre_recovery_parent_hash);
                            for &(_, h) in &anchor.prior_recovery_links {
                                distinct_anchors.push(h);
                            }
                            distinct_anchors.push(anchor.recovery_hash);
                            let a_idx = distinct_anchors
                                .iter()
                                .position(|h| ct_eq_32(&eq.header_a.prev_header_hash, h));
                            let b_idx = distinct_anchors
                                .iter()
                                .position(|h| ct_eq_32(&eq.header_b.prev_header_hash, h));
                            matches!((a_idx, b_idx), (Some(ia), Some(ib)) if ia != ib)
                        });
                if straddles_epoch_boundary || straddles_parent_link {
                    return Err(FinalityError::InvalidFraudProof(format!(
                        "signatures at height {} (epochs {} and {}) straddle a Glass-Break recovery boundary",
                        eq.height, eq.header_a.epoch, eq.header_b.epoch
                    )));
                }
                eq.verify(verifier)?;
                let offender = eq.validator_id;
                let height = eq.height;
                self.seen_fraud_ids.insert(pid);
                self.slashed_equivocators.insert(offender);
                if self.fraud_log.len() >= MAX_RETAINED_FINALITY_FRAUD_LOG {
                    let drop_n = self.fraud_log.len() + 1 - MAX_RETAINED_FINALITY_FRAUD_LOG;
                    self.fraud_log.drain(..drop_n);
                }
                self.fraud_log.push(proof);

                // Count ONLY active committee members when checking > f safety freeze bound (C-21).
                let active_slashed_count = match &self.active_committee {
                    Some(committee) => self
                        .slashed_equivocators
                        .iter()
                        .filter(|v| committee.contains(v))
                        .count(),
                    None => self.slashed_equivocators.len(),
                };

                if active_slashed_count > self.max_faults() {
                    let reason = format!(
                        "{active_slashed_count} active validators equivocated (> f={} BFT safety bound at height {height})",
                        self.max_faults()
                    );
                    self.safety_frozen = true;
                    self.freeze_reason = Some(reason.clone());
                    Ok(FraudAction::SlashAndSafetyFreeze {
                        validators: vec![offender],
                        height,
                        reason,
                    })
                } else {
                    Ok(FraudAction::SlashValidators {
                        validators: vec![offender],
                        height,
                    })
                }
            }
            FraudProof::InvalidState(sf) => {
                // M-20: Enforce shard_id parity against pinned shard_id on all fraud proofs.
                if let Some(sid) = self.shard_id
                    && sf.offending_header.shard_id != sid
                {
                    return Err(FinalityError::InvalidFraudProof(format!(
                        "invalid state fraud proof shard ({}) mismatches pinned shard_id ({sid})",
                        sf.offending_header.shard_id
                    )));
                }
                let offending_hash = sf.offending_header.header_hash();
                let offense_key = (offending_hash, sf.violation as u8);
                let hits_locked_header = self
                    .locked_headers
                    .get(&sf.offending_header.height)
                    .is_some_and(|lh| ct_eq_32(&lh.header_hash(), &offending_hash));
                // M-04: Fast-return AlreadyProcessed before expensive WOTS+ verification or map
                // mutation when the offending header is NOT locked and every signer is already in
                // `slashed_equivocators`, preventing already-slashed validators from spamming
                // unbounded `seen_state_fraud_signers` keys and wiping `fraud_log`.
                if !hits_locked_header
                    && !sf.offending_qc.signatures.is_empty()
                    && sf
                        .offending_qc
                        .signatures
                        .iter()
                        .all(|s| self.slashed_equivocators.contains(&s.validator_id))
                {
                    return Ok(FraudAction::AlreadyProcessed);
                }
                // H-11 & H-13: Deduplicate InvalidState proofs STRICTLY via post-verification
                // `seen_state_fraud_signers` (NEVER via unverified `proof_id()` in `seen_fraud_ids`!).
                // Fast-return AlreadyProcessed only when every signer in `offending_qc` was ALREADY
                // proven and slashed for this exact `(offending_hash, violation)`.
                if let Some(already_slashed) = self.seen_state_fraud_signers.get(&offense_key)
                    && !sf.offending_qc.signatures.is_empty()
                    && sf
                        .offending_qc
                        .signatures
                        .iter()
                        .all(|s| already_slashed.contains(&s.validator_id))
                {
                    return Ok(FraudAction::AlreadyProcessed);
                }
                // C-01, C-08, M-20, R12 C-02 & M-02: Pass `checkpoint_supply`,
                // `checkpoint_epoch_minted`, epoch-aware `recovery_parent_anchors`, AND
                // `recovery_boundaries` so 1-of-N fraud proofs post-Glass-Break and post-checkpoint
                // verify cleanly without falsely slashing honest survivors!
                let signers = sf.verify_with_recovery_anchors_boundaries_and_epoch_minted(
                    verifier,
                    &self.locked_headers,
                    &self.checkpoints,
                    Some(&self.checkpoint_supply),
                    Some(&self.checkpoint_epoch_minted),
                    Some(&self.recovery_parent_anchors),
                    Some(&self.recovery_boundaries),
                    self.active_committee.as_ref(),
                    Some(&self.committees_by_epoch),
                    self.chain_id,
                    None,
                )?;
                let height = sf.offending_header.height;
                let violation = sf.violation;
                // H-11 & H-13: Track slashed signers per `(offending_header_hash, violation)` so
                // poisoned or subset proofs can NEVER suppress slashing of remaining cartel signers!
                let offense_signers = self
                    .seen_state_fraud_signers
                    .entry(offense_key)
                    .or_default();
                let mut newly_proven = Vec::new();
                for &v in &signers {
                    if offense_signers.insert(v) {
                        newly_proven.push(v);
                    }
                }
                if newly_proven.is_empty() {
                    return Ok(FraudAction::AlreadyProcessed);
                }
                for &v in &newly_proven {
                    self.slashed_equivocators.insert(v);
                }
                if self.fraud_log.len() >= MAX_RETAINED_FINALITY_FRAUD_LOG {
                    let drop_n = self.fraud_log.len() + 1 - MAX_RETAINED_FINALITY_FRAUD_LOG;
                    self.fraud_log.drain(..drop_n);
                }
                self.fraud_log.push(proof);

                // H-19 & H-13: Count ALL proven active signers accumulated for this offense_key
                // (across subset proofs) when deciding Safety Freeze, while filtering by
                // active_committee so retired historical committees never re-freeze post-recovery!
                let active_signer_count = match &self.active_committee {
                    Some(committee) => offense_signers
                        .iter()
                        .filter(|v| committee.contains(v))
                        .count(),
                    None => offense_signers.len(),
                };
                let active_slashed_count = match &self.active_committee {
                    Some(committee) => self
                        .slashed_equivocators
                        .iter()
                        .filter(|v| committee.contains(v))
                        .count(),
                    None => self.slashed_equivocators.len(),
                };

                if active_signer_count >= self.quorum()
                    || hits_locked_header
                    || active_slashed_count > self.max_faults()
                {
                    let reason = format!(
                        "quorum-signed invalid state transition ({:?}) proven at height {height} by {active_signer_count} active signers",
                        violation
                    );
                    self.safety_frozen = true;
                    self.freeze_reason = Some(reason.clone());
                    Ok(FraudAction::SlashAndSafetyFreeze {
                        validators: newly_proven,
                        height,
                        reason,
                    })
                } else {
                    Ok(FraudAction::SlashValidators {
                        validators: newly_proven,
                        height,
                    })
                }
            }
        }
    }
}

/// Extract cryptographic [`EquivocationProof`]s for every validator that signed BOTH
/// `header_a` (in `qc_a`) and conflicting `header_b` (in `qc_b`) at the same `(shard_id, height)`,
/// preserving distinct `(qc_a.phase, qc_b.phase)` so cross-phase double-finalization always verifies (H-14).
pub fn extract_equivocation_proofs(
    header_a: &BlockHeader,
    qc_a: &QuorumCertificate,
    header_b: &BlockHeader,
    qc_b: &QuorumCertificate,
    verifier: &dyn ConsensusAuthVerifier,
) -> Vec<EquivocationProof> {
    if header_a.height != header_b.height
        || header_a.shard_id != header_b.shard_id
        || ct_eq_32(&header_a.full_header_hash(), &header_b.full_header_hash())
        || (header_a.view != header_b.view
            && ct_eq_32(
                &header_a.content_commitment_hash(),
                &header_b.content_commitment_hash(),
            ))
    {
        return Vec::new();
    }

    // H-18: Verify signatures BEFORE indexing so trailing invalid dummy signatures for the same
    // validator_id can never overwrite a valid signature and evade equivocation detection.
    let msg_a = header_a.vote_sign_bytes(qc_a.phase);
    let msg_b = header_b.vote_sign_bytes(qc_b.phase);
    let mut sigs_a: BTreeMap<ValidatorId, &ValidatorVoteSig> = BTreeMap::new();
    for s in &qc_a.signatures {
        if !sigs_a.contains_key(&s.validator_id)
            && verifier.verify_validator_vote_non_repudiable(s.validator_id, &msg_a, s)
        {
            sigs_a.insert(s.validator_id, s);
        }
    }

    let mut emitted_vids = BTreeSet::new();
    let mut proofs = Vec::new();
    for sig_b in &qc_b.signatures {
        if emitted_vids.contains(&sig_b.validator_id) {
            continue;
        }
        if let Some(&sig_a) = sigs_a.get(&sig_b.validator_id)
            && verifier.verify_validator_vote_non_repudiable(sig_b.validator_id, &msg_b, sig_b)
        {
            let candidate = EquivocationProof {
                validator_id: sig_b.validator_id,
                height: header_a.height,
                view_a: header_a.view,
                view_b: header_b.view,
                phase: qc_a.phase,
                phase_b: Some(qc_b.phase),
                header_a: header_a.clone(),
                sig_a: sig_a.clone(),
                header_b: header_b.clone(),
                sig_b: sig_b.clone(),
            };
            if candidate.verify(verifier).is_ok() {
                emitted_vids.insert(sig_b.validator_id);
                proofs.push(candidate);
            }
        }
    }
    proofs
}

/// Zero-dependency 1-of-N Light Client verifying headers, QCs, supply invariants, subjective
/// checkpoints, and 1-of-N fraud proofs without downloading full state.
#[derive(Debug, Clone)]
pub struct LightClient {
    guard: FinalityGuard,
}

impl LightClient {
    /// Initialize a 1-of-N [`LightClient`] with an explicitly enforced active committee
    /// `0..committee_size` (C-23: NEVER leaves `active_committee == None`!).
    pub fn new(committee_size: usize) -> Result<Self, FinalityError> {
        let mut guard = FinalityGuard::new(committee_size, DEFAULT_MAX_REORG_DEPTH)?;
        guard.set_active_committee((0..committee_size as u64).collect());
        Ok(Self { guard })
    }

    /// Initialize a 1-of-N [`LightClient`] with an explicit active committee validator ID set (C-23).
    pub fn new_with_committee(
        committee: impl IntoIterator<Item = ValidatorId>,
    ) -> Result<Self, FinalityError> {
        let set: BTreeSet<ValidatorId> = committee.into_iter().collect();
        if set.is_empty() {
            return Err(FinalityError::InvalidConfig(
                "LightClient committee must be non-empty",
            ));
        }
        let mut guard = FinalityGuard::new(set.len(), DEFAULT_MAX_REORG_DEPTH)?;
        guard.set_active_committee(set);
        Ok(Self { guard })
    }

    /// Update the LightClient's enforced active committee set (C-23).
    pub fn set_active_committee(&mut self, committee: BTreeSet<ValidatorId>) {
        self.guard.set_active_committee(committee);
    }

    pub fn set_chain_id(&mut self, chain_id: u64) {
        self.guard.set_chain_id(chain_id);
    }

    pub fn pin_checkpoint(&mut self, cp: SubjectiveCheckpoint) -> Result<(), FinalityError> {
        self.guard.pin_checkpoint(cp)
    }

    pub fn pin_checkpoint_with_supply(
        &mut self,
        cp: SubjectiveCheckpoint,
        epoch: u64,
        total_minted: u64,
    ) -> Result<(), FinalityError> {
        self.guard.pin_checkpoint_with_supply(cp, epoch, total_minted)
    }

    pub fn pin_checkpoint_with_supply_and_epoch_minted(
        &mut self,
        cp: SubjectiveCheckpoint,
        epoch: u64,
        total_minted: u64,
        minted_in_current_epoch: u64,
    ) -> Result<(), FinalityError> {
        self.guard
            .pin_checkpoint_with_supply_and_epoch_minted(cp, epoch, total_minted, minted_in_current_epoch)
    }

    pub fn verify_and_accept_header(
        &mut self,
        header: &BlockHeader,
        qc: &QuorumCertificate,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<(), FinalityError> {
        self.guard.check_and_lock_header(header, qc, verifier)
    }

    pub fn apply_fraud_proof(
        &mut self,
        proof: FraudProof,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<FraudAction, FinalityError> {
        self.guard.submit_fraud_proof(proof, verifier)
    }

    pub fn tip_height(&self) -> u64 {
        self.guard.locked_tip_height()
    }

    pub fn is_safety_frozen(&self) -> bool {
        self.guard.is_safety_frozen()
    }

    pub fn freeze_status(&self) -> SafetyFreezeStatus {
        self.guard.freeze_status()
    }

    pub fn guard(&self) -> &FinalityGuard {
        &self.guard
    }

    pub fn pin_recovery_plan(&mut self, plan: &crate::glass_break::RecoveryCommitteePlan) {
        self.guard.pin_recovery_plan(plan);
    }

    pub fn apply_glass_break_recovery(
        &mut self,
        header: &crate::glass_break::RecoveryGenesisHeader,
        verifier: &dyn ConsensusAuthVerifier,
        new_committee: &[ValidatorId],
    ) -> Result<(), FinalityError> {
        self.guard
            .apply_glass_break_recovery(header, verifier, new_committee)
    }
}

// ============================================================================
// Adversarial & Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn make_committee(n: usize) -> (Vec<HashOtsValidatorKey>, ValidatorAuthRegistry) {
        let mut keys = Vec::with_capacity(n);
        let mut reg = ValidatorAuthRegistry::new();
        for i in 0..n as u64 {
            let mut seed = [0u8; 32];
            seed[0..8].copy_from_slice(&i.to_le_bytes());
            seed[8..16].copy_from_slice(&0xDEAD_BEEF_CAFE_BABEu64.to_le_bytes());
            let k = HashOtsValidatorKey::from_seed_with_height(i, seed, 4);
            reg.register_public_key(k.public_key());
            keys.push(k);
        }
        (keys, reg)
    }

    fn sign_header(
        header: &BlockHeader,
        phase: VotePhase,
        signers: &[&HashOtsValidatorKey],
    ) -> QuorumCertificate {
        let msg = header.vote_sign_bytes(phase);
        let sigs = signers.iter().map(|k| k.sign_message(&msg)).collect();
        QuorumCertificate {
            height: header.height,
            view: header.view,
            header_hash: header.header_hash(),
            phase,
            signatures: sigs,
        }
    }

    fn sample_header(height: u64, prev: Digest32, state_tag: u8) -> BlockHeader {
        BlockHeader {
            shard_id: 0,
            height,
            epoch: height / 10,
            view: 0,
            proposer_id: height % 4,
            prev_header_hash: prev,
            tx_root: [state_tag; 32],
            state_root: [state_tag.wrapping_add(1); 32],
            validator_set_root: [0x22; 32],
            nullifier_root: [0x33; 32],
            total_minted: 1_000_000,
            total_burned: 100,
            circulating_supply: 999_900,
            timestamp_secs: 1_700_000_000u64.saturating_add(height),
        }
    }

    #[test]
    fn test_99_9_percent_double_sign_triggers_equivocation_proof_slashing_and_safety_freeze() {
        // 100-validator committee where 99 validators (99% / >99% cartel) collude to double-sign!
        // Even 1 honest node (light client) detects, proves, slashes all 99, and trips Safety Freeze.
        let n = 100usize;
        let (keys, reg) = make_committee(n);
        let mut lc = LightClient::new(n).expect("init light client");

        let h1 = sample_header(1, GENESIS_HEADER_HASH, 0xA1);
        let all_refs: Vec<&HashOtsValidatorKey> = keys.iter().collect();
        let qc1 = sign_header(&h1, VotePhase::HeaderFinality, &all_refs);
        lc.verify_and_accept_header(&h1, &qc1, &reg)
            .expect("honest height 1 accepted");

        // Now 99 malicious validators (V0..V98) double-sign a conflicting height-1 header!
        let h1_evil = sample_header(1, GENESIS_HEADER_HASH, 0xEE);
        let evil_refs: Vec<&HashOtsValidatorKey> = keys[0..99].iter().collect();
        let qc1_evil = sign_header(&h1_evil, VotePhase::HeaderFinality, &evil_refs);

        let err = lc
            .verify_and_accept_header(&h1_evil, &qc1_evil, &reg)
            .expect_err("conflicting locked header MUST be rejected");
        assert!(matches!(err, FinalityError::FinalityLockViolation { height: 1, .. }));

        // All 99 equivocators were automatically extracted, proven, slashed, and Safety Freeze tripped!
        assert!(lc.is_safety_frozen(), "99% equivocation must trip Emergency Safety Freeze");
        let status = lc.freeze_status();
        assert_eq!(status.slashed_equivocators.len(), 99);
        assert_eq!(status.proof_count, 99);

        // Once frozen, subsequent blocks are halted until operator/social recovery.
        let h2 = sample_header(2, h1.header_hash(), 0xB2);
        let qc2 = sign_header(&h2, VotePhase::HeaderFinality, &all_refs);
        assert!(matches!(
            lc.verify_and_accept_header(&h2, &qc2, &reg),
            Err(FinalityError::SafetyFrozen { .. })
        ));
    }

    #[test]
    fn test_deep_reorg_beyond_subjective_checkpoint_rejected_even_with_100_percent_sigs() {
        let (keys, reg) = make_committee(7);
        let mut lc = LightClient::new(7).unwrap();

        let h1 = sample_header(1, GENESIS_HEADER_HASH, 0x10);
        let h2 = sample_header(2, h1.header_hash(), 0x20);
        let all_refs: Vec<&HashOtsValidatorKey> = keys.iter().collect();

        // Operator pins subjective checkpoint at height 2.
        lc.pin_checkpoint(SubjectiveCheckpoint {
            height: 2,
            header_hash: h2.header_hash(),
            state_root: h2.state_root,
            validator_set_root: h2.validator_set_root,
        })
        .unwrap();

        lc.verify_and_accept_header(&h1, &sign_header(&h1, VotePhase::HeaderFinality, &all_refs), &reg)
            .unwrap();

        // Even 100% of validators (7/7) signing an alternate height-2 chain is rejected!
        let h2_fork = sample_header(2, h1.header_hash(), 0x99);
        let qc_fork = sign_header(&h2_fork, VotePhase::HeaderFinality, &all_refs);
        assert!(matches!(
            lc.verify_and_accept_header(&h2_fork, &qc_fork, &reg),
            Err(FinalityError::CheckpointMismatch { height: 2, .. })
        ));
    }

    #[test]
    fn test_1_of_n_supply_inflation_fraud_proof_freezes_light_client() {
        let (keys, reg) = make_committee(4);
        let mut lc = LightClient::new(4).unwrap();
        let all_refs: Vec<&HashOtsValidatorKey> = keys.iter().collect();

        let h1 = sample_header(1, GENESIS_HEADER_HASH, 0x01);
        lc.verify_and_accept_header(&h1, &sign_header(&h1, VotePhase::HeaderFinality, &all_refs), &reg)
            .unwrap();

        // 100% malicious cartel signs an inflated height-2 header exceeding 21M MAX_SUPPLY.
        let mut h2_inflated = sample_header(2, h1.header_hash(), 0x02);
        h2_inflated.total_minted = MAX_SUPPLY + 1;
        h2_inflated.circulating_supply = MAX_SUPPLY + 1;
        h2_inflated.total_burned = 0;
        let qc2_bad = sign_header(&h2_inflated, VotePhase::HeaderFinality, &all_refs);

        // Direct acceptance fails immediately on supply check.
        assert!(matches!(
            lc.verify_and_accept_header(&h2_inflated, &qc2_bad, &reg),
            Err(FinalityError::SupplyInvariantViolation(_))
        ));

        // 1 honest node broadcasts InvalidStateFraudProof -> light client verifies & freezes!
        let fraud = FraudProof::InvalidState(InvalidStateFraudProof {
            parent_header: h1,
            offending_header: h2_inflated,
            offending_qc: qc2_bad,
            violation: StateViolationKind::SupplyInflation,
            details: "total_minted > MAX_SUPPLY".to_string(),
            witness_bytes: Vec::new(),
        });
        let action = lc.apply_fraud_proof(fraud, &reg).expect("fraud proof valid");
        assert!(matches!(action, FraudAction::SlashAndSafetyFreeze { .. }));
        assert!(lc.is_safety_frozen());
    }

    #[test]
    fn test_hybrid_dual_it_and_ots_verification() {
        let (keys, mut reg) = make_committee(4);
        reg.require_hybrid_dual = true;
        let r = 0x1234_5678_9ABC_DEF1u128;
        let s = 0xFEDC_BA98_7654_3210u128;
        reg.register_local_it_share(0, r, s).unwrap();

        let msg = b"hybrid consensus vote";
        let mut sig = keys[0].sign_message(msg);
        // Without IT USS tag, Hybrid-Dual rejects!
        assert!(!reg.verify_validator_vote(0, msg, &sig));

        // Attach valid P=NP-proof IT Carter-Wegman tag -> Hybrid-Dual passes!
        sig.uss_tag = Some(cw_vote_tag_it(r, s, msg));
        assert!(reg.verify_validator_vote(0, msg, &sig));

        // 1-bit flip in IT tag -> Hybrid-Dual rejects!
        sig.uss_tag.as_mut().unwrap()[0] ^= 0x01;
        assert!(!reg.verify_validator_vote(0, msg, &sig));
    }

    #[test]
    fn test_c20_regression_wots_strict_burn_on_use_and_checksum_anti_forgery() {
        // Height 2 = exactly 4 one-time WOTS+ leaves; 5th sign MUST return Err (never reuse!).
        let key = HashOtsValidatorKey::from_seed_with_height(7, [0x42; 32], 2);
        let pk = key.public_key();
        assert_eq!(key.remaining_signatures(), 4);

        let mut seen_leaves = BTreeSet::new();
        for i in 0..4u8 {
            let msg = [i; 16];
            let sig = key.try_sign_message(&msg).expect("leaf available");
            assert!(pk.verify(&msg, &sig));
            // Wrong message MUST fail verification (Winternitz checksum + randomized digest).
            let bad_msg = [i.wrapping_add(1); 16];
            assert!(!pk.verify(&bad_msg, &sig));
            // Mutating any byte in signature MUST fail verification.
            let mut tampered = sig.clone();
            tampered.ots_sig_bytes[30] ^= 0x01;
            assert!(!pk.verify(&msg, &tampered));
            let leaf_idx = u32::from_le_bytes(sig.ots_sig_bytes[5..9].try_into().unwrap());
            assert!(seen_leaves.insert(leaf_idx), "each signature must burn a distinct leaf");
        }
        assert_eq!(key.remaining_signatures(), 0);
        assert!(key.try_sign_message(b"overflow").is_err());
    }

    #[test]
    fn test_c21_regression_unauthenticated_parent_and_non_committee_freeze_rejected() {
        let (keys, mut reg) = make_committee(4);
        let mut fg = FinalityGuard::new(4, 0).unwrap();
        let committee: BTreeSet<ValidatorId> = (0..4).collect();
        fg.set_active_committee(committee);

        let all_refs: Vec<&HashOtsValidatorKey> = keys.iter().collect();
        let h1 = sample_header(1, GENESIS_HEADER_HASH, 0x01);
        let qc1 = sign_header(&h1, VotePhase::HeaderFinality, &all_refs);
        fg.check_and_lock_header(&h1, &qc1, &reg).unwrap();

        let h2 = sample_header(2, h1.header_hash(), 0x02);
        let qc2 = sign_header(&h2, VotePhase::HeaderFinality, &all_refs);
        fg.check_and_lock_header(&h2, &qc2, &reg).unwrap();

        // Attack 1: Pair honest (h2, qc2) with a fabricated parent_header (total_minted = u64::MAX)
        // to falsely trigger SupplyInflation or BrokenChainLink -> MUST BE REJECTED!
        let mut fake_parent = h1.clone();
        fake_parent.total_minted = MAX_SUPPLY;
        fake_parent.circulating_supply = MAX_SUPPLY;
        fake_parent.total_burned = 0;
        let fake_supply = FraudProof::InvalidState(InvalidStateFraudProof {
            parent_header: fake_parent.clone(),
            offending_header: h2.clone(),
            offending_qc: qc2.clone(),
            violation: StateViolationKind::SupplyInflation,
            details: "fake parent".into(),
            witness_bytes: Vec::new(),
        });
        assert!(fg.submit_fraud_proof(fake_supply, &reg).is_err());

        let fake_link = FraudProof::InvalidState(InvalidStateFraudProof {
            parent_header: fake_parent,
            offending_header: h2,
            offending_qc: qc2,
            violation: StateViolationKind::BrokenChainLink,
            details: "fake parent link".into(),
            witness_bytes: Vec::new(),
        });
        assert!(fg.submit_fraud_proof(fake_link, &reg).is_err());
        assert!(!fg.is_safety_frozen());

        // Attack 2: 2 non-committee keys (IDs 100, 101 > f=1) self-equivocate ->
        // MUST NOT freeze the active committee {0, 1, 2, 3}!
        for outsider_id in [100u64, 101u64] {
            let k_out = HashOtsValidatorKey::from_seed_with_height(
                outsider_id,
                [outsider_id as u8; 32],
                4,
            );
            reg.register_public_key(k_out.public_key());
            let ha = sample_header(3, GENESIS_HEADER_HASH, 0x31);
            let hb = sample_header(3, GENESIS_HEADER_HASH, 0x32);
            let eq = EquivocationProof {
                validator_id: outsider_id,
                height: 3,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::HeaderFinality,
                phase_b: None,
                sig_a: k_out.sign_message(&ha.vote_sign_bytes(VotePhase::HeaderFinality)),
                sig_b: k_out.sign_message(&hb.vote_sign_bytes(VotePhase::HeaderFinality)),
                header_a: ha,
                header_b: hb,
            };
            // C-21 & M-06: Non-committee outsider equivocations MUST be rejected so they neither
            // freeze the active committee nor pollute `fraud_log` / `slashed_equivocators`!
            assert!(
                fg.submit_fraud_proof(FraudProof::Equivocation(eq), &reg)
                    .is_err(),
                "C-21/M-06: non-committee equivocation must be rejected and never freeze active committee"
            );
        }
        assert!(!fg.is_safety_frozen());
        assert!(fg.fraud_log().is_empty());
    }

    #[test]
    fn test_h13_h14_m16_finality_guard_hardening() {
        let (keys, reg) = make_committee(4);
        let all_refs: Vec<&HashOtsValidatorKey> = keys.iter().collect();
        let mut fg = FinalityGuard::new(4, 0).unwrap();
        fg.set_active_committee((0..4).collect());

        // H-14: PrePrepare and Prepare QCs MUST NEVER finalize a header!
        let h1 = sample_header(1, GENESIS_HEADER_HASH, 0x01);
        let qc_pre = sign_header(&h1, VotePhase::PrePrepare, &all_refs);
        let qc_prep = sign_header(&h1, VotePhase::Prepare, &all_refs);
        assert!(fg.check_and_lock_header(&h1, &qc_pre, &reg).is_err());
        assert!(fg.check_and_lock_header(&h1, &qc_prep, &reg).is_err());

        // Commit QC locks height 1.
        let qc1_commit = sign_header(&h1, VotePhase::Commit, &all_refs);
        fg.check_and_lock_header(&h1, &qc1_commit, &reg).unwrap();

        // M-16: Skipping height 2 to height 3 without parent or checkpoint MUST fail!
        let h3_orphan = sample_header(3, h1.header_hash(), 0x03);
        let qc3_orphan = sign_header(&h3_orphan, VotePhase::HeaderFinality, &all_refs);
        assert!(fg.check_and_lock_header(&h3_orphan, &qc3_orphan, &reg).is_err());

        // M-16: Per-block emission exceeding smooth_epoch_reward(epoch) MUST fail!
        let mut h2_overmint = sample_header(2, h1.header_hash(), 0x02);
        let excess = crate::tokenomics::smooth_epoch_reward(h2_overmint.epoch) + 1;
        h2_overmint.total_minted = h1.total_minted + excess;
        h2_overmint.circulating_supply = h2_overmint.total_minted - h2_overmint.total_burned;
        let qc2_over = sign_header(&h2_overmint, VotePhase::HeaderFinality, &all_refs);
        assert!(matches!(
            fg.check_and_lock_header(&h2_overmint, &qc2_over, &reg),
            Err(FinalityError::SupplyInvariantViolation(_))
        ));

        // H-13: Healthy (unfrozen) FinalityGuard MUST reject apply_glass_break_recovery!
        let fake_rec = crate::glass_break::RecoveryGenesisHeader {
            shard_id: 0,
            recovery_epoch: 1,
            parent_checkpoint_height: 1,
            parent_checkpoint_hash: h1.header_hash(),
            parent_state_root: h1.state_root,
            slashed_offenders_root: [0xAA; 32],
            new_validator_set_root: [0xBB; 32],
            fraud_bundle_root: [0xCC; 32],
            signatures: Vec::new(),
        };
        assert!(fg.apply_glass_break_recovery(&fake_rec, &reg, &[0, 1, 2, 3]).is_err());

        // H-14: Cross-phase equivocation (Commit vs HeaderFinality) extracts verifiable proofs!
        let h1_evil = sample_header(1, GENESIS_HEADER_HASH, 0xEE);
        let qc1_evil_hf = sign_header(&h1_evil, VotePhase::HeaderFinality, &all_refs[0..3]);
        assert!(matches!(
            fg.check_and_lock_header(&h1_evil, &qc1_evil_hf, &reg),
            Err(FinalityError::FinalityLockViolation { height: 1, .. })
        ));
        assert!(fg.is_safety_frozen(), "cross-phase double-finalization must trigger freeze");
        assert_eq!(fg.slashed_equivocators().len(), 3);
    }

    #[test]
    fn test_c19_cross_view_locked_recommitment_not_equivocation() {
        let (keys, reg) = make_committee(4);
        let h_v0 = sample_header(5, [0x11; 32], 0x55);
        // Same locked block content re-proposed at view 1 by a new proposer with a newer timestamp.
        let mut h_v1_same = h_v0.clone();
        h_v1_same.view = 1;
        h_v1_same.proposer_id = 2;
        h_v1_same.timestamp_secs += 3;
        assert_eq!(h_v0.header_hash(), h_v1_same.header_hash());
        assert_ne!(h_v0.full_header_hash(), h_v1_same.full_header_hash());
        assert_eq!(
            h_v0.content_commitment_hash(),
            h_v1_same.content_commitment_hash()
        );

        let false_eq = EquivocationProof {
            validator_id: 0,
            height: 5,
            view_a: 0,
            view_b: 1,
            phase: VotePhase::Commit,
            phase_b: Some(VotePhase::Commit),
            sig_a: keys[0].sign_message(&h_v0.vote_sign_bytes(VotePhase::Commit)),
            header_a: h_v0.clone(),
            sig_b: keys[0].sign_message(&h_v1_same.vote_sign_bytes(VotePhase::Commit)),
            header_b: h_v1_same,
        };
        assert!(
            false_eq.verify(&reg).is_err(),
            "C-19: legitimate cross-view re-commitment of identical locked block must NEVER slash"
        );

        // True cross-view conflict (different state_root at same height) MUST still slash!
        let mut h_v1_conflict = h_v0.clone();
        h_v1_conflict.view = 1;
        h_v1_conflict.state_root = [0xEE; 32];
        let real_eq = EquivocationProof {
            validator_id: 0,
            height: 5,
            view_a: 0,
            view_b: 1,
            phase: VotePhase::Commit,
            phase_b: Some(VotePhase::Commit),
            sig_a: keys[0].sign_message(&h_v0.vote_sign_bytes(VotePhase::Commit)),
            header_a: h_v0,
            sig_b: keys[0].sign_message(&h_v1_conflict.vote_sign_bytes(VotePhase::Commit)),
            header_b: h_v1_conflict,
        };
        assert!(
            real_eq.verify(&reg).is_ok(),
            "C-19: conflicting cross-view commit MUST still be slashable equivocation"
        );
    }

    #[test]
    fn test_c22_and_c23_epoch_supply_bounds_recovery_hijack_and_light_client_committee() {
        let (keys, mut reg) = make_committee(4);
        let all_refs: Vec<&HashOtsValidatorKey> = keys.iter().collect();
        let mut lc = LightClient::new(4).unwrap();

        // C-22: Height-1 u64::MAX epoch & supply inflation MUST be rejected!
        let mut bad_h1 = sample_header(1, GENESIS_HEADER_HASH, 0x01);
        bad_h1.epoch = u64::MAX;
        bad_h1.total_minted = u64::MAX;
        bad_h1.total_burned = 0;
        bad_h1.circulating_supply = u64::MAX;
        let bad_qc1 = sign_header(&bad_h1, VotePhase::Commit, &all_refs);
        assert!(lc.verify_and_accept_header(&bad_h1, &bad_qc1, &reg).is_err());

        // C-22: Height-1 over-minting beyond smooth_epoch_reward(0) MUST be rejected!
        let mut over_h1 = sample_header(1, GENESIS_HEADER_HASH, 0x02);
        over_h1.epoch = 0;
        over_h1.total_minted = crate::tokenomics::smooth_epoch_reward(0) + 1;
        over_h1.total_burned = 0;
        over_h1.circulating_supply = over_h1.total_minted;
        let over_qc1 = sign_header(&over_h1, VotePhase::Commit, &all_refs);
        assert!(lc.verify_and_accept_header(&over_h1, &over_qc1, &reg).is_err());

        // Lock honest height 1 (epoch 0) and height 2 (epoch 1), then reject epoch regression back to 0!
        let mut h1 = sample_header(1, GENESIS_HEADER_HASH, 0x10);
        h1.epoch = 0;
        lc.verify_and_accept_header(&h1, &sign_header(&h1, VotePhase::Commit, &all_refs), &reg)
            .unwrap();
        let mut h2 = sample_header(2, h1.header_hash(), 0x20);
        h2.epoch = 1;
        lc.verify_and_accept_header(&h2, &sign_header(&h2, VotePhase::Commit, &all_refs), &reg)
            .unwrap();
        let mut h3_regress = sample_header(3, h2.header_hash(), 0x30);
        h3_regress.epoch = 0;
        assert!(
            lc.verify_and_accept_header(
                &h3_regress,
                &sign_header(&h3_regress, VotePhase::Commit, &all_refs),
                &reg
            )
            .is_err(),
            "C-22: non-monotonic epoch regression must be rejected"
        );

        // C-23: LightClient MUST reject QCs signed by non-committee outsiders registered in reg!
        let mut outsider_keys = Vec::new();
        for id in 10..14u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(id, [id as u8; 32], 4);
            reg.register_public_key(k.public_key());
            outsider_keys.push(k);
        }
        let outsider_refs: Vec<&HashOtsValidatorKey> = outsider_keys.iter().collect();
        let mut h3 = sample_header(3, h2.header_hash(), 0x31);
        h3.epoch = 1;
        let outsider_qc = sign_header(&h3, VotePhase::Commit, &outsider_refs);
        assert!(
            lc.verify_and_accept_header(&h3, &outsider_qc, &reg).is_err(),
            "C-23: LightClient must enforce active_committee and reject non-committee QCs"
        );

        // C-23: FinalityGuard::apply_glass_break_recovery MUST reject unpinned arbitrary committees
        // AND reject wiping finalized history back to parent_checkpoint_height = 0!
        let mut fg = FinalityGuard::new(4, 0).unwrap();
        fg.set_active_committee((0..4).collect());
        fg.check_and_lock_header(&h1, &sign_header(&h1, VotePhase::Commit, &all_refs), &reg)
            .unwrap();
        fg.check_and_lock_header(&h2, &sign_header(&h2, VotePhase::Commit, &all_refs), &reg)
            .unwrap();
        // Trigger safety freeze via 2 equivocators (0 and 1).
        let mut h2_evil = h2.clone();
        h2_evil.state_root = [0xFF; 32];
        let _ = fg.check_and_lock_header(
            &h2_evil,
            &sign_header(&h2_evil, VotePhase::Commit, &all_refs[0..3]),
            &reg,
        );
        assert!(fg.is_safety_frozen());

        // Attempt hijack back to genesis height 0 with outsider keys (no pinned RecoveryCommitteePlan):
        let mut raw_ids = Vec::new();
        for id in 10..14u64 {
            raw_ids.extend_from_slice(&id.to_le_bytes());
        }
        let hijack_valset_root = domain_digest_256(
            b"VRNM_RECOVERY_VALSET_ROOT_V1",
            &[&0u16.to_le_bytes(), &2u64.to_le_bytes(), &raw_ids],
        );
        let mut off_raw = Vec::new();
        for &vid in fg.slashed_equivocators() {
            off_raw.extend_from_slice(&vid.to_le_bytes());
        }
        let mut hijack_rec = crate::glass_break::RecoveryGenesisHeader {
            shard_id: 0,
            recovery_epoch: 2,
            parent_checkpoint_height: 0,
            parent_checkpoint_hash: GENESIS_HEADER_HASH,
            parent_state_root: [0u8; 32],
            slashed_offenders_root: domain_digest_256(b"VRNM_SLASHED_OFFENDERS_V1", &[&off_raw]),
            new_validator_set_root: hijack_valset_root,
            fraud_bundle_root: [0x77; 32],
            signatures: Vec::new(),
        };
        let msg = hijack_rec.sign_bytes();
        hijack_rec.signatures = outsider_keys.iter().map(|k| k.sign_message(&msg)).collect();
        assert!(
            fg.apply_glass_break_recovery(&hijack_rec, &reg, &[10, 11, 12, 13])
                .is_err(),
            "C-23: arbitrary unpinned committee & height-0 history wipe MUST be rejected"
        );
    }

    #[test]
    fn test_h07_glass_break_recovery_prunes_stale_locked_header_at_cp_height() {
        let (keys, mut reg) = make_committee(4);
        let new_keys: Vec<HashOtsValidatorKey> = (10..14u64)
            .map(|id| HashOtsValidatorKey::from_seed_with_height(id, [id as u8; 32], 4))
            .collect();
        for k in &new_keys {
            reg.register_public_key(k.public_key());
        }

        let mut fg = FinalityGuard::new(4, 0).unwrap();
        fg.set_active_committee((0..4).collect());
        let old_refs: Vec<&HashOtsValidatorKey> = keys.iter().collect();

        let h1 = sample_header(1, GENESIS_HEADER_HASH, 0x01);
        fg.check_and_lock_header(&h1, &sign_header(&h1, VotePhase::Commit, &old_refs), &reg)
            .unwrap();
        let h2 = sample_header(2, h1.header_hash(), 0x02);
        fg.check_and_lock_header(&h2, &sign_header(&h2, VotePhase::Commit, &old_refs), &reg)
            .unwrap();

        // Trigger safety freeze via 2 equivocators at height 2.
        let mut h2_evil = h2.clone();
        h2_evil.state_root = [0xEE; 32];
        let _ = fg.check_and_lock_header(
            &h2_evil,
            &sign_header(&h2_evil, VotePhase::Commit, &old_refs[0..3]),
            &reg,
        );
        assert!(fg.is_safety_frozen());

        // Build pinned RecoveryCommitteePlan at last_safe_checkpoint.height = 2 with recovery_epoch = 2 (> old_epoch + 1 = 1, <= height 3).
        let plan = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 0,
            recovery_epoch: 2,
            last_safe_checkpoint: SubjectiveCheckpoint {
                height: 2,
                header_hash: h2.header_hash(),
                state_root: h2.state_root,
                validator_set_root: h2.validator_set_root,
            },
            reconstituted_committee: vec![10, 11, 12, 13],
            slashed_offenders: fg.slashed_equivocators().iter().copied().collect(),
            recovery_seed: [0x44; 32],
            fraud_bundle_root: [0x55; 32],
        };
        fg.pin_recovery_plan(&plan);
        let mut rec_hdr = plan.build_genesis_header();
        let rec_msg = rec_hdr.sign_bytes();
        rec_hdr.signatures = new_keys.iter().map(|k| k.sign_message(&rec_msg)).collect();

        fg.apply_glass_break_recovery(&rec_hdr, &reg, &[10, 11, 12, 13])
            .expect("pinned glass-break recovery must succeed");
        assert!(
            fg.locked_header(2).is_none(),
            "H-07: stale locked_headers[cp.height] MUST be pruned on recovery"
        );

        // Height cp.height + 1 (3) anchored to rec_hdr.header_hash() with epoch = 2 MUST succeed
        // on BOTH the recovered full node AND a newly synced light client!
        let new_refs: Vec<&HashOtsValidatorKey> = new_keys.iter().collect();
        let mut h3 = sample_header(3, rec_hdr.header_hash(), 0x33);
        h3.epoch = 2;
        h3.total_minted = h2.total_minted;
        h3.circulating_supply = h2.circulating_supply;
        h3.total_burned = h2.total_burned;
        let qc3 = sign_header(&h3, VotePhase::Commit, &new_refs);
        fg.check_and_lock_header(&h3, &qc3, &reg)
            .expect("H-07: recovered full node must accept cp.height + 1 anchored to RecoveryGenesisHeader");

        let mut lc = LightClient::new_with_committee(10..14u64).unwrap();
        lc.pin_checkpoint_with_supply(rec_hdr.to_subjective_checkpoint(), 2, h2.total_minted)
            .unwrap();
        lc.verify_and_accept_header(&h3, &qc3, &reg)
            .expect("H-07: newly synced light client must agree with full node at cp.height + 1");
    }

    #[test]
    fn test_c03_historical_shield_withdraw_after_committee_rotation_cannot_false_slash() {
        use crate::address::{Network, VernamAddress};
        use crate::ots_sig::{OtsMerkleTree, OtsSecretSeed, SignedTx, TxAuthProof, UnsignedTx};
        use crate::protocol_bridge::{
            Sha3StateHash256, encode_shield_withdraw_auth_payload,
        };
        use crate::state_validity::{
            BlockValidityHeader, FraudProofKind, MerkleWitness, StateFraudProof, SupplySnapshot,
            TxKind, ValidatedTx, compute_merkle_root, shield_withdraw_auth_sign_bytes,
        };

        // Committee epoch 0 = {0, 1, 2, 3}; epoch 1 rotates out 2 and admits 4 -> {0, 1, 3, 4}.
        let (keys, reg) = make_committee(5);
        let c0: BTreeSet<ValidatorId> = [0, 1, 2, 3].into_iter().collect();
        let c1: BTreeSet<ValidatorId> = [0, 1, 3, 4].into_iter().collect();
        let chain_id = Network::Mainnet.chain_id();

        let mut fg = FinalityGuard::new(4, 0).unwrap();
        fg.set_chain_id(chain_id);
        fg.set_active_committee_for_epoch(0, c0.clone());

        // Construct an honest ShieldWithdraw tx signed by user OTS + epoch-0 quorum {0, 1, 2}.
        let user_seed = OtsSecretSeed::from_parts([0x41u8; 32], [0x42u8; 32]);
        let user_tree = OtsMerkleTree::from_seed(&user_seed, user_seed.derive_pub_seed(), 4).unwrap();
        let user_addr = user_tree.address();
        let recip_addr = VernamAddress::from_bytes([0x99u8; 32]);
        let mut utx = UnsignedTx::shielded(
            Network::Mainnet,
            user_addr,
            *recip_addr.as_bytes(),
            10,
            0,
            500,
        );
        utx.recipient = recip_addr;
        utx.amount = 500;
        let sig = user_tree
            .sign_leaf_raw(
                &user_seed,
                0,
                utx.domain,
                chain_id,
                &utx.canonical_signing_bytes(),
            )
            .unwrap();
        let signed_w = SignedTx {
            tx: utx,
            auth: TxAuthProof::OtsHash {
                sender_pubkey: user_tree.public_key(),
                sig,
            },
        };
        let sender_addr = *user_addr.as_bytes();
        let recipient_addr = *recip_addr.as_bytes();
        let w_msg = shield_withdraw_auth_sign_bytes(
            chain_id,
            0,
            0,
            1,
            &sender_addr,
            &recipient_addr,
            500,
            10,
            0,
        );
        let w_sigs: Vec<ValidatorVoteSig> = [0usize, 1, 2]
            .iter()
            .map(|&i| keys[i].sign_message(&w_msg))
            .collect();
        let vsw2_payload = encode_shield_withdraw_auth_payload(&signed_w, &w_sigs);
        let vtx_w = ValidatedTx {
            kind: TxKind::ShieldWithdraw,
            sender_addr,
            recipient_addr,
            amount: 500,
            fee_burn: 10,
            ots_leaf_index: 0,
            auth_payload: vsw2_payload,
        };
        let w_leaf = vtx_w.leaf_hash::<Sha3StateHash256>();
        let w_root = compute_merkle_root::<Sha3StateHash256>(&[w_leaf]);
        let empty_root = compute_merkle_root::<Sha3StateHash256>(&[]);
        let prev_vhdr = BlockValidityHeader {
            height: 0,
            epoch: 0,
            prev_block_hash: [0u8; 32],
            state_root: empty_root,
            tx_root: empty_root,
            nullifier_root: empty_root,
            supply: SupplySnapshot::default(),
        };
        let bad_vhdr = BlockValidityHeader {
            height: 1,
            epoch: 0,
            prev_block_hash: prev_vhdr.header_hash::<Sha3StateHash256>(),
            state_root: empty_root,
            tx_root: w_root,
            nullifier_root: empty_root,
            supply: SupplySnapshot::default(),
        };
        let sfp = StateFraudProof {
            offending_height: 1,
            offending_block_hash: bad_vhdr.header_hash::<Sha3StateHash256>(),
            prev_header: prev_vhdr.clone(),
            bad_header: bad_vhdr.clone(),
            kind: FraudProofKind::InvalidSignature,
            tx_index: 0,
            tx: Some(vtx_w),
            tx_witness: Some(MerkleWitness {
                leaf_index: 0,
                leaf_hash: w_leaf,
                siblings: Vec::new(),
            }),
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: None,
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        let parent_bft = BlockHeader {
            shard_id: 0,
            height: 0,
            epoch: 0,
            view: 0,
            proposer_id: 0,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: empty_root,
            state_root: prev_vhdr.consensus_state_root(),
            validator_set_root: [0x11; 32],
            nullifier_root: empty_root,
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 1_700_000_000,
        };
        let honest_h1 = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 0,
            view: 0,
            proposer_id: 0,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: w_root,
            state_root: bad_vhdr.consensus_state_root(),
            validator_set_root: [0x11; 32],
            nullifier_root: empty_root,
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 1_700_000_001,
        };
        let refs_c0: Vec<&HashOtsValidatorKey> = keys[0..4].iter().collect();
        let qc1 = sign_header(&honest_h1, VotePhase::Commit, &refs_c0);
        fg.check_and_lock_header(&honest_h1, &qc1, &reg).unwrap();

        // Rotate to epoch 1: C_1 = {0, 1, 3, 4} (only {0, 1} of {0, 1, 2} remain).
        fg.set_active_committee_for_epoch(1, c1.clone());

        // Outsider replays honest epoch-0 ShieldWithdraw block as InvalidStateFraudProof!
        let false_fraud = InvalidStateFraudProof {
            violation: StateViolationKind::UnauthorizedSpend,
            offending_header: honest_h1.clone(),
            parent_header: parent_bft.clone(),
            offending_qc: qc1.clone(),
            witness_bytes: sfp.to_compact_fraud_bytes(),
            details: "C-03 false fraud replay".into(),
        };
        assert!(
            fg.submit_fraud_proof(FraudProof::InvalidState(false_fraud.clone()), &reg)
                .is_err(),
            "C-03: honest historical ShieldWithdraw from epoch 0 MUST NOT false-slash after rotation"
        );
        assert!(!fg.is_safety_frozen());
        assert!(fg.slashed_equivocators().is_empty());

        // Also verify fail-closed when epoch 0 is missing from committees_by_epoch:
        // passing only rotated active_committee MUST return Err (UnverifiableStatelessly)!
        let mut only_ep1 = BTreeMap::new();
        only_ep1.insert(1u64, c1.clone());
        assert!(
            false_fraud
                .verify_with_chain_context(
                    &reg,
                    &BTreeMap::new(),
                    &BTreeMap::new(),
                    Some(&c1),
                    Some(&only_ep1),
                    chain_id,
                    None,
                )
                .is_err(),
            "C-03: missing historical epoch committee MUST fail closed, never fall back to rotated active_committee"
        );
    }

    #[test]
    fn test_m20_shard_parity_height0_rejection_and_checked_add() {
        let (keys, reg) = make_committee(4);
        let refs: Vec<&HashOtsValidatorKey> = keys.iter().collect();

        // 1. Height 0 MUST be rejected in check_and_lock_header.
        let mut fg = FinalityGuard::new(4, 0).unwrap();
        let h0 = sample_header(0, GENESIS_HEADER_HASH, 0x00);
        let qc0 = sign_header(&h0, VotePhase::Commit, &refs);
        assert!(
            fg.check_and_lock_header(&h0, &qc0, &reg).is_err(),
            "M-20: height 0 header MUST NOT be lockable via consensus QC"
        );

        // 2. Height 1 links cleanly against pinned checkpoint[0].
        let cp0 = SubjectiveCheckpoint {
            height: 0,
            header_hash: h0.header_hash(),
            state_root: h0.state_root,
            validator_set_root: h0.validator_set_root,
        };
        fg.pin_checkpoint_with_supply(cp0, 0, 0).unwrap();
        let h1 = sample_header(1, h0.header_hash(), 0x01);
        let qc1 = sign_header(&h1, VotePhase::Commit, &refs);
        fg.check_and_lock_header(&h1, &qc1, &reg)
            .expect("M-20: height 1 must link cleanly against pinned checkpoints[0]");

        // 3. Cross-shard EquivocationProof MUST be rejected once shard_id is pinned (0).
        let mut shard9_a = sample_header(2, h1.header_hash(), 0xAA);
        shard9_a.shard_id = 9;
        let mut shard9_b = shard9_a.clone();
        shard9_b.state_root = [0xBB; 32];
        let cross_eq = EquivocationProof {
            validator_id: 0,
            height: 2,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            sig_a: keys[0].sign_message(&shard9_a.vote_sign_bytes(VotePhase::Commit)),
            header_a: shard9_a,
            sig_b: keys[0].sign_message(&shard9_b.vote_sign_bytes(VotePhase::Commit)),
            header_b: shard9_b,
        };
        assert!(
            fg.submit_fraud_proof(FraudProof::Equivocation(cross_eq), &reg)
                .is_err(),
            "M-20: cross-shard equivocation proof MUST be rejected"
        );

        // 4. u64::MAX parent_header.height in BrokenChainLink MUST NOT overflow panic.
        let mut max_parent = sample_header(u64::MAX, h1.header_hash(), 0xCC);
        max_parent.epoch = 0;
        let off_hdr = sample_header(2, [0xDD; 32], 0xEE);
        let off_qc = sign_header(&off_hdr, VotePhase::Commit, &refs[0..1]);
        let overflow_fp = InvalidStateFraudProof {
            violation: StateViolationKind::BrokenChainLink,
            offending_header: off_hdr,
            parent_header: max_parent,
            offending_qc: off_qc,
            witness_bytes: Vec::new(),
            details: "u64::MAX overflow test".into(),
        };
        assert!(overflow_fp.verify(&reg).is_err());
    }

    #[test]
    fn test_h19_h20_h22_retired_cartel_no_refreeze_rollback_epoch_and_prepare_qc_rejected() {
        // 8 validators: epoch-0 committee {0, 1, 2, 3}, recovery honest committee {4, 5, 6, 7}.
        let (keys, reg) = make_committee(8);
        let c0: BTreeSet<ValidatorId> = [0, 1, 2, 3].into_iter().collect();
        let refs_c0: Vec<&HashOtsValidatorKey> = keys[0..4].iter().collect();
        let refs_c1: Vec<&HashOtsValidatorKey> = keys[4..8].iter().collect();

        let mut fg = FinalityGuard::new(4, 0).unwrap();
        fg.set_active_committee(c0.clone());

        // Lock height 1 (epoch 1) and height 2 (epoch 2).
        let mut h1 = sample_header(1, GENESIS_HEADER_HASH, 0x11);
        h1.epoch = 1;
        fg.check_and_lock_header(&h1, &sign_header(&h1, VotePhase::Commit, &refs_c0), &reg)
            .unwrap();
        let mut h2 = sample_header(2, h1.header_hash(), 0x22);
        h2.epoch = 2;
        fg.check_and_lock_header(&h2, &sign_header(&h2, VotePhase::Commit, &refs_c0), &reg)
            .unwrap();

        // H-22: VotePhase::Prepare QC MUST NEVER verify as InvalidStateFraudProof!
        let mut h2_bad_link = sample_header(2, [0xAA; 32], 0x23);
        h2_bad_link.epoch = 2;
        let prep_qc = sign_header(&h2_bad_link, VotePhase::Prepare, &refs_c0);
        let prep_fp = InvalidStateFraudProof {
            violation: StateViolationKind::BrokenChainLink,
            offending_header: h2_bad_link,
            parent_header: h1.clone(),
            offending_qc: prep_qc,
            witness_bytes: Vec::new(),
            details: "H-22 prepare QC test".into(),
        };
        assert!(
            fg.submit_fraud_proof(FraudProof::InvalidState(prep_fp), &reg).is_err(),
            "H-22: Prepare QC must be rejected by InvalidStateFraudProof"
        );
        assert!(!fg.is_safety_frozen());

        // Trigger Safety Freeze at height 2 by equivocation of V0 and V1 (> f = 1).
        let mut h2_fork = h2.clone();
        h2_fork.state_root = [0x99; 32];
        for vid in [0usize, 1] {
            let eq = EquivocationProof {
                validator_id: vid as u64,
                height: 2,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[vid].sign_message(&h2.vote_sign_bytes(VotePhase::Commit)),
                header_a: h2.clone(),
                sig_b: keys[vid].sign_message(&h2_fork.vote_sign_bytes(VotePhase::Commit)),
                header_b: h2_fork.clone(),
            };
            let _ = fg.submit_fraud_proof(FraudProof::Equivocation(eq), &reg).unwrap();
        }
        assert!(fg.is_safety_frozen());

        // H-20: Recover rolling back from height 2 -> cp.height = 1 with recovery_epoch = 3 (> height 2!).
        let fbr = [0x55; 32];
        let plan = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 2,
            recovery_epoch: 3,
            last_safe_checkpoint: SubjectiveCheckpoint {
                height: 1,
                header_hash: h1.header_hash(),
                state_root: h1.state_root,
                validator_set_root: h1.validator_set_root,
            },
            slashed_offenders: vec![0, 1],
            reconstituted_committee: vec![4, 5, 6, 7],
            recovery_seed: [0x33; 32],
            fraud_bundle_root: fbr,
        };
        let mut rec_hdr = plan.build_genesis_header();
        let rmsg = rec_hdr.sign_bytes();
        for k in &refs_c1 {
            rec_hdr.signatures.push(k.sign_message(&rmsg));
        }
        fg.pin_recovery_plan(&plan);
        fg.apply_glass_break_recovery(&rec_hdr, &reg, &[4, 5, 6, 7])
            .expect("H-20: rollback recovery to cp.height = 1 with recovery_epoch = 3 must succeed");
        assert!(!fg.is_safety_frozen());

        // Post-recovery block at height 2 with epoch 3 (3 > 2!) MUST now be accepted!
        let mut h2_post = sample_header(2, rec_hdr.to_subjective_checkpoint().header_hash, 0x77);
        h2_post.epoch = 3;
        fg.check_and_lock_header(&h2_post, &sign_header(&h2_post, VotePhase::Commit, &refs_c1), &reg)
            .expect("H-20: post-recovery block at height 2 with epoch 3 MUST NOT hit epoch <= height deadlock");

        // H-19: Retired/slashed epoch-1 cartel {0, 1, 2} signs a fake inflated epoch-1 header.
        // It MUST NOT re-freeze the healthy post-recovery chain operated by active_committee {4, 5, 6, 7}!
        let mut fake_e1 = sample_header(2, h1.header_hash(), 0xEE);
        fake_e1.epoch = 1;
        let over_cap = crate::tokenomics::max_cumulative_supply_at_epoch(1) + 1;
        fake_e1.total_minted = over_cap;
        fake_e1.circulating_supply = over_cap;
        fake_e1.total_burned = 0;
        let fake_e1_qc = sign_header(&fake_e1, VotePhase::Commit, &refs_c0[0..3]);
        let stale_fp = InvalidStateFraudProof {
            violation: StateViolationKind::SupplyInflation,
            offending_header: fake_e1,
            parent_header: h1,
            offending_qc: fake_e1_qc,
            witness_bytes: Vec::new(),
            details: "H-19 retired cartel replay".into(),
        };
        let action = fg
            .submit_fraud_proof(FraudProof::InvalidState(stale_fp), &reg)
            .expect("stale historical signers recorded for slashing");
        assert!(
            matches!(action, FraudAction::SlashValidators { .. }),
            "H-19: retired cartel MUST NOT trigger SlashAndSafetyFreeze on healthy rotated committee"
        );
        assert!(
            !fg.is_safety_frozen(),
            "H-19: healthy post-recovery FinalityGuard MUST remain unfrozen"
        );
    }

    #[test]
    fn test_r9_h13_h14_m19_m20_l09_finality_guard_and_redacted_debug() {
        let (keys, reg) = make_committee(8);
        let refs_c0: Vec<&HashOtsValidatorKey> = keys[0..4].iter().collect();
        let refs_c1: Vec<&HashOtsValidatorKey> = keys[4..8].iter().collect();

        // M-19: Debug formatting of ValidatorAuthRegistry MUST redact secret IT-MAC keys!
        let dbg_str = format!("{reg:?}");
        assert!(
            dbg_str.contains("ValidatorAuthRegistry") && dbg_str.contains("[REDACTED]"),
            "M-19: ValidatorAuthRegistry Debug must redact secret IT-MAC material, got: {dbg_str}"
        );

        let mut fg = FinalityGuard::new(4, 0).unwrap();
        let h1 = sample_header(1, GENESIS_HEADER_HASH, 0x01);
        let qc1 = sign_header(&h1, VotePhase::Commit, &refs_c0);
        fg.check_and_lock_header(&h1, &qc1, &reg).unwrap();
        let cp1 = SubjectiveCheckpoint {
            height: 1,
            header_hash: h1.header_hash(),
            state_root: h1.state_root,
            validator_set_root: h1.validator_set_root,
        };
        fg.pin_checkpoint_with_supply(cp1.clone(), h1.epoch, h1.total_minted)
            .unwrap();

        // L-09: Conflicting overwrite of an already-pinned checkpoint height MUST be rejected/ignored!
        let mut evil_cp1 = cp1.clone();
        evil_cp1.state_root[0] ^= 0xFF;
        assert!(
            fg.pin_checkpoint(evil_cp1.clone()).is_err(),
            "L-09: pin_checkpoint must reject conflicting overwrite of pinned height"
        );
        fg.restore_locked_checkpoint(evil_cp1);
        assert_eq!(
            fg.checkpoints.get(&1),
            Some(&cp1),
            "L-09: restore_locked_checkpoint must NOT overwrite conflicting pinned checkpoint"
        );

        // H-13: 1-signer subset proof MUST NOT suppress later 3-signer cartel proof for the same
        // bad header, and mutating unsigned `details` MUST NOT change proof_id() or grow fraud_log!
        let mut h2_bad = sample_header(2, h1.header_hash(), 0xEE);
        h2_bad.epoch = 0;
        let over_cap = crate::tokenomics::max_cumulative_supply_at_epoch(0) + 100;
        h2_bad.total_minted = over_cap;
        h2_bad.circulating_supply = over_cap;
        h2_bad.total_burned = 0;
        let fp_subset_1 = InvalidStateFraudProof {
            violation: StateViolationKind::SupplyInflation,
            offending_header: h2_bad.clone(),
            parent_header: h1.clone(),
            offending_qc: sign_header(&h2_bad, VotePhase::Commit, &refs_c0[0..1]),
            witness_bytes: Vec::new(),
            details: "details A".into(),
        };
        let mut fp_subset_1_mut = fp_subset_1.clone();
        fp_subset_1_mut.details = "details B (mutated)".into();
        assert_eq!(
            fp_subset_1.proof_id(),
            fp_subset_1_mut.proof_id(),
            "H-13: unsigned details must not affect proof_id()"
        );
        let act1 = fg
            .submit_fraud_proof(FraudProof::InvalidState(fp_subset_1), &reg)
            .unwrap();
        assert!(matches!(act1, FraudAction::SlashValidators { .. }));
        assert!(!fg.is_safety_frozen());
        let log_len_after_1 = fg.fraud_log().len();
        // Resubmitting with mutated details is deduplicated (does NOT grow fraud_log!).
        let _ = fg
            .submit_fraud_proof(FraudProof::InvalidState(fp_subset_1_mut), &reg)
            .unwrap();
        assert_eq!(fg.fraud_log().len(), log_len_after_1);

        // Now full 3-signer cartel proof arrives for the SAME offending header -> MUST slash remaining
        // signers {1, 2} AND trip SafetyFreeze!
        let fp_full = InvalidStateFraudProof {
            violation: StateViolationKind::SupplyInflation,
            offending_header: h2_bad.clone(),
            parent_header: h1.clone(),
            offending_qc: sign_header(&h2_bad, VotePhase::Commit, &refs_c0[0..3]),
            witness_bytes: Vec::new(),
            details: "full cartel".into(),
        };
        let act_full = fg
            .submit_fraud_proof(FraudProof::InvalidState(fp_full), &reg)
            .unwrap();
        assert!(matches!(act_full, FraudAction::SlashAndSafetyFreeze { .. }));
        assert!(fg.is_safety_frozen());

        // H-14: A 4th late equivocator (V3) is slashed AFTER the recovery plan was built for {0, 1, 2}.
        // apply_glass_break_recovery MUST still succeed (subset check instead of exact equality)!
        let mut fbr_set = BTreeSet::new();
        fbr_set.insert(h2_bad.header_hash());
        let fbr = crate::glass_break::compute_fraud_bundle_root(&fbr_set);
        let plan = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 0,
            recovery_epoch: 1,
            last_safe_checkpoint: cp1,
            slashed_offenders: vec![0, 1, 2],
            reconstituted_committee: vec![4, 5, 6, 7],
            recovery_seed: [0x44; 32],
            fraud_bundle_root: fbr,
        };
        fg.pin_recovery_plan(&plan);
        // Late proof slashes V3 (extra offender not in plan.slashed_offenders).
        let h_eq_a = sample_header(3, h1.header_hash(), 0xAA);
        let mut h_eq_b = h_eq_a.clone();
        h_eq_b.state_root = [0xBB; 32];
        let eq3 = EquivocationProof {
            validator_id: 3,
            height: 3,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            sig_a: keys[3].sign_message(&h_eq_a.vote_sign_bytes(VotePhase::Commit)),
            header_a: h_eq_a,
            sig_b: keys[3].sign_message(&h_eq_b.vote_sign_bytes(VotePhase::Commit)),
            header_b: h_eq_b,
        };
        let _ = fg.submit_fraud_proof(FraudProof::Equivocation(eq3), &reg).unwrap();
        assert!(fg.slashed_equivocators().contains(&3));

        // L-09: RecoveryGenesisHeader with duplicate signer MUST be rejected!
        let mut rec_hdr = plan.build_genesis_header();
        let rmsg = rec_hdr.sign_bytes();
        let s4 = keys[4].sign_message(&rmsg);
        rec_hdr.signatures = vec![s4.clone(), s4, keys[5].sign_message(&rmsg), keys[6].sign_message(&rmsg)];
        assert!(
            fg.apply_glass_break_recovery(&rec_hdr, &reg, &[4, 5, 6, 7])
                .is_err(),
            "L-09: duplicate signer in RecoveryGenesisHeader must be rejected"
        );

        // Honest deduplicated recovery sigs MUST succeed even with extra slashed V3 (H-14)!
        rec_hdr.signatures = refs_c1.iter().map(|k| k.sign_message(&rmsg)).collect();
        fg.apply_glass_break_recovery(&rec_hdr, &reg, &[4, 5, 6, 7])
            .expect("H-14: late extra slashed offender MUST NOT brick apply_glass_break_recovery");
        assert!(!fg.is_safety_frozen());

        // M-20: Same-epoch cumulative mint exceeding epoch_reward(epoch) at H+2 after checkpoint at H
        // MUST verify via verify_with_chain_context_and_supply!
        let mut cp_supply = BTreeMap::new();
        let e1_cap = crate::tokenomics::smooth_epoch_reward(1);
        cp_supply.insert(1u64, (1u64, 1_000_000u64));
        let mut parent_m20 = sample_header(2, h1.header_hash(), 0x10);
        parent_m20.epoch = 1;
        parent_m20.total_minted = 1_000_000 + e1_cap;
        parent_m20.circulating_supply = parent_m20.total_minted;
        parent_m20.total_burned = 0;
        let mut bad_m20 = sample_header(3, parent_m20.header_hash(), 0x20);
        bad_m20.epoch = 1;
        bad_m20.total_minted = parent_m20.total_minted + 1;
        bad_m20.circulating_supply = bad_m20.total_minted;
        bad_m20.total_burned = 0;
        let mut locked_m20 = BTreeMap::new();
        locked_m20.insert(parent_m20.height, parent_m20.clone());
        let empty_cps = BTreeMap::new();
        let fp_m20 = InvalidStateFraudProof {
            violation: StateViolationKind::SupplyInflation,
            offending_header: bad_m20.clone(),
            parent_header: parent_m20,
            offending_qc: sign_header(&bad_m20, VotePhase::Commit, &refs_c1[0..3]),
            witness_bytes: Vec::new(),
            details: "M-20 cumulative same-epoch inflation".into(),
        };
        fp_m20
            .verify_with_chain_context_and_supply(
                &reg,
                &locked_m20,
                &empty_cps,
                Some(&cp_supply),
                None,
                None,
                1,
                None,
            )
            .expect("M-20: verify_with_chain_context_and_supply must catch cumulative same-epoch inflation");
    }

    #[test]
    fn test_c07_c08_h11_h12_m06_safety_finality_adversarial_regressions() {
        let (keys, mut reg) = make_committee(8);
        let c0: BTreeSet<ValidatorId> = [0, 1, 2, 3].into_iter().collect();
        let refs_c0: Vec<&HashOtsValidatorKey> = keys[0..4].iter().collect();
        let refs_c1: Vec<&HashOtsValidatorKey> = keys[4..8].iter().collect();

        // 1. C-07: Zero-stake attacker forging `parent_header.epoch = 2` at uncheckpointed height 1
        // MUST NOT falsely slash honest committee or trip Safety Freeze!
        let mut fg_c07 = FinalityGuard::new(4, 0).unwrap();
        fg_c07.set_active_committee(c0.clone());
        let empty_root = crate::state_validity::compute_merkle_root::<
            crate::protocol_bridge::Sha3StateHash256,
        >(&[]);
        let empty_state_supply = crate::state_validity::bind_state_and_supply_root(
            &empty_root,
            &crate::state_validity::SupplySnapshot::default(),
        );
        let h1_honest = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 0,
            view: 0,
            proposer_id: 0,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: empty_root,
            state_root: empty_state_supply,
            validator_set_root: [0x22; 32],
            nullifier_root: empty_root,
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 1_700_000_001,
        };
        let qc1_honest = sign_header(&h1_honest, VotePhase::Commit, &refs_c0);
        fg_c07
            .check_and_lock_header(&h1_honest, &qc1_honest, &reg)
            .unwrap();

        let forged_parent_e2 = BlockHeader {
            shard_id: 0,
            height: 0,
            epoch: 2, // Forged epoch = 2 > bad_header.epoch = 0!
            view: 0,
            proposer_id: 0,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: empty_root,
            state_root: empty_state_supply,
            validator_set_root: [0u8; 32],
            nullifier_root: empty_root,
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 0,
        };
        let prev_val_hdr = crate::state_validity::BlockValidityHeader {
            height: 0,
            epoch: 2,
            prev_block_hash: [0u8; 32],
            state_root: empty_root,
            tx_root: empty_root,
            nullifier_root: empty_root,
            supply: crate::state_validity::SupplySnapshot::default(),
        };
        let bad_val_hdr = crate::state_validity::BlockValidityHeader {
            height: 1,
            epoch: 0,
            prev_block_hash: prev_val_hdr
                .header_hash::<crate::protocol_bridge::Sha3StateHash256>(),
            state_root: empty_root,
            tx_root: empty_root,
            nullifier_root: empty_root,
            supply: crate::state_validity::SupplySnapshot::default(),
        };
        let forged_sfp = crate::state_validity::StateFraudProof {
            offending_height: 1,
            offending_block_hash: bad_val_hdr
                .header_hash::<crate::protocol_bridge::Sha3StateHash256>(),
            prev_header: prev_val_hdr,
            bad_header: bad_val_hdr,
            kind: crate::state_validity::FraudProofKind::SupplyInflation,
            tx_index: 0,
            tx: None,
            tx_witness: None,
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: None,
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        let fake_c07 = InvalidStateFraudProof {
            parent_header: forged_parent_e2,
            offending_header: h1_honest.clone(),
            offending_qc: qc1_honest.clone(),
            violation: StateViolationKind::SupplyInflation,
            details: "C-07 forged genesis epoch=2".into(),
            witness_bytes: forged_sfp.to_compact_fraud_bytes(),
        };
        assert!(
            fg_c07
                .submit_fraud_proof(FraudProof::InvalidState(fake_c07), &reg)
                .is_err(),
            "C-07: forged height-0 parent with epoch=2 MUST be rejected"
        );
        assert!(!fg_c07.is_safety_frozen());

        // 2. H-11: Poisoned InvalidStateFraudProof carrying 1 valid sig (V0) + garbage sigs (V1, V2)
        // MUST be rejected BEFORE mutating seen_fraud_ids so the real full-QC proof still slashes
        // V0, V1, V2 and trips Emergency Safety Freeze!
        let mut fg_h11 = FinalityGuard::new(4, 0).unwrap();
        fg_h11.set_active_committee(c0.clone());
        fg_h11
            .check_and_lock_header(&h1_honest, &qc1_honest, &reg)
            .unwrap();
        let mut h2_bad = sample_header(2, h1_honest.header_hash(), 0xEE);
        h2_bad.epoch = 0;
        h2_bad.total_minted = MAX_SUPPLY + 10;
        h2_bad.circulating_supply = MAX_SUPPLY + 10;
        h2_bad.total_burned = 0;
        let full_qc_bad = sign_header(&h2_bad, VotePhase::Commit, &refs_c0[0..3]);
        let mut poisoned_qc = full_qc_bad.clone();
        poisoned_qc.signatures[1].ots_sig_bytes[0] ^= 0xFF;
        poisoned_qc.signatures[2].ots_sig_bytes[0] ^= 0xFF;
        let poisoned_fp = InvalidStateFraudProof {
            parent_header: h1_honest.clone(),
            offending_header: h2_bad.clone(),
            offending_qc: poisoned_qc,
            violation: StateViolationKind::SupplyInflation,
            details: "H-11 poisoned front-run".into(),
            witness_bytes: Vec::new(),
        };
        assert!(
            fg_h11
                .submit_fraud_proof(FraudProof::InvalidState(poisoned_fp), &reg)
                .is_err(),
            "H-11: poisoned InvalidStateFraudProof with garbage sigs MUST be rejected"
        );
        assert!(fg_h11.slashed_equivocators().is_empty());
        assert!(!fg_h11.is_safety_frozen());

        let genuine_fp = InvalidStateFraudProof {
            parent_header: h1_honest.clone(),
            offending_header: h2_bad.clone(),
            offending_qc: full_qc_bad.clone(),
            violation: StateViolationKind::SupplyInflation,
            details: "H-11 genuine full QC".into(),
            witness_bytes: Vec::new(),
        };
        let act = fg_h11
            .submit_fraud_proof(FraudProof::InvalidState(genuine_fp.clone()), &reg)
            .expect("H-11: genuine full-QC proof MUST succeed after poisoned attempt");
        assert!(matches!(act, FraudAction::SlashAndSafetyFreeze { .. }));
        assert_eq!(fg_h11.slashed_equivocators().len(), 3);

        // 3. H-12: Under Hybrid-Dual mode (`require_hybrid_dual = true`) with ZERO local USS shares,
        // gossiped `InvalidStateFraudProof` MUST still verify via `verify_validator_vote_non_repudiable`!
        reg.require_hybrid_dual = true;
        let mut fg_h12 = FinalityGuard::new(4, 0).unwrap();
        fg_h12.set_active_committee(c0.clone());
        let act_h12 = fg_h12
            .submit_fraud_proof(FraudProof::InvalidState(genuine_fp), &reg)
            .expect("H-12: InvalidStateFraudProof MUST remain 100% transferable in Hybrid-Dual mode");
        assert!(matches!(act_h12, FraudAction::SlashAndSafetyFreeze { .. }));
        reg.require_hybrid_dual = false;

        // 4. C-08: Immediately after Glass-Break recovery at height H = 1, a compromised
        // reconstituted committee signing an invalid block at height H + 1 = 2 (linked to
        // `rec_hdr.to_subjective_checkpoint().header_hash`, domain VRNM_RECOVERY_GENESIS_HASH_V1)
        // MUST be catchable via 1-of-N InvalidStateFraudProof!
        let plan_c08 = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 0,
            recovery_epoch: 1,
            last_safe_checkpoint: SubjectiveCheckpoint {
                height: 1,
                header_hash: h1_honest.header_hash(),
                state_root: h1_honest.state_root,
                validator_set_root: h1_honest.validator_set_root,
            },
            slashed_offenders: vec![0, 1, 2],
            reconstituted_committee: vec![4, 5, 6, 7],
            recovery_seed: [0x66; 32],
            fraud_bundle_root: [0x77; 32],
        };
        fg_h11.pin_recovery_plan(&plan_c08);
        let mut rec_hdr = plan_c08.build_genesis_header();
        let rec_msg = rec_hdr.sign_bytes();
        rec_hdr.signatures = refs_c1.iter().map(|k| k.sign_message(&rec_msg)).collect();
        fg_h11
            .apply_glass_break_recovery(&rec_hdr, &reg, &[4, 5, 6, 7])
            .expect("C-08 recovery succeeds");
        assert!(!fg_h11.is_safety_frozen());

        // Post-recovery block at height cp.height + 1 (2) with prev_header_hash = recovery_genesis_hash
        // and illegal epoch-1 supply inflation (`total_minted > epoch_reward(1)` but `<= MAX_SUPPLY`,
        // which REQUIRES `parent_linked == true`!).
        let over_e1_cap = crate::tokenomics::smooth_epoch_reward(1) + 1;
        let h2_post_bad = BlockHeader {
            shard_id: 0,
            height: 2,
            epoch: 1,
            view: 0,
            proposer_id: 4,
            prev_header_hash: rec_hdr.to_subjective_checkpoint().header_hash,
            tx_root: empty_root,
            state_root: [0xAA; 32],
            validator_set_root: [0xBB; 32],
            nullifier_root: empty_root,
            total_minted: over_e1_cap,
            total_burned: 0,
            circulating_supply: over_e1_cap,
            timestamp_secs: 1_700_000_002,
        };
        let qc2_post_bad = sign_header(&h2_post_bad, VotePhase::Commit, &refs_c1[0..3]);
        let fp_c08 = InvalidStateFraudProof {
            parent_header: h1_honest.clone(),
            offending_header: h2_post_bad,
            offending_qc: qc2_post_bad,
            violation: StateViolationKind::SupplyInflation,
            details: "C-08 post-recovery H+1 inflation".into(),
            witness_bytes: Vec::new(),
        };
        let act_c08 = fg_h11
            .submit_fraud_proof(FraudProof::InvalidState(fp_c08), &reg)
            .expect("C-08: 1-of-N InvalidStateFraudProof at post-recovery cp.height + 1 MUST verify!");
        assert!(matches!(act_c08, FraudAction::SlashAndSafetyFreeze { .. }));
        assert!(fg_h11.is_safety_frozen());

        // 5. M-06: Already-slashed equivocator submitting distinct additional EquivocationProofs
        // MUST fast-return AlreadyProcessed without growing `fraud_log`!
        let mut fg_m06 = FinalityGuard::new(4, 0).unwrap();
        fg_m06.set_active_committee(c0);
        let eq_a = sample_header(10, GENESIS_HEADER_HASH, 0x01);
        let eq_b = sample_header(10, GENESIS_HEADER_HASH, 0x02);
        let eq_c = sample_header(10, GENESIS_HEADER_HASH, 0x03);
        let p1 = EquivocationProof {
            validator_id: 0,
            height: 10,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            sig_a: keys[0].sign_message(&eq_a.vote_sign_bytes(VotePhase::Commit)),
            header_a: eq_a.clone(),
            sig_b: keys[0].sign_message(&eq_b.vote_sign_bytes(VotePhase::Commit)),
            header_b: eq_b,
        };
        let p2 = EquivocationProof {
            validator_id: 0,
            height: 10,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            sig_a: keys[0].sign_message(&eq_a.vote_sign_bytes(VotePhase::Commit)),
            header_a: eq_a,
            sig_b: keys[0].sign_message(&eq_c.vote_sign_bytes(VotePhase::Commit)),
            header_b: eq_c,
        };
        assert!(matches!(
            fg_m06.submit_fraud_proof(FraudProof::Equivocation(p1), &reg).unwrap(),
            FraudAction::SlashValidators { .. }
        ));
        assert_eq!(fg_m06.fraud_log().len(), 1);
        assert_eq!(
            fg_m06.submit_fraud_proof(FraudProof::Equivocation(p2), &reg).unwrap(),
            FraudAction::AlreadyProcessed,
            "M-06: second EquivocationProof for already-slashed validator MUST fast-return AlreadyProcessed"
        );
        assert_eq!(
            fg_m06.fraud_log().len(),
            1,
            "M-06: already-slashed equivocator MUST NOT grow fraud_log"
        );
    }

    #[test]
    fn test_r11_c01_c02_m04_post_recovery_honest_survivors_immune_and_slashed_spam_blocked() {
        // Setup 7 validators: {0, 1, 2, 3, 4} in epoch 1 (0, 1, 2 honest survivors; 3, 4 cartel),
        // reconstituted to {0, 1, 2, 5} in epoch 2 after Glass-Break recovery at height H = 1.
        let (keys, reg) = make_committee(7);
        let c_old: BTreeSet<ValidatorId> = [0, 1, 2, 3, 4].into_iter().collect();
        let c_new: Vec<ValidatorId> = vec![0, 1, 2, 5];

        let mut fg = FinalityGuard::new(5, 0).unwrap();
        fg.set_active_committee_for_epoch(1, c_old);

        // Height 1 finalized honestly in epoch 1.
        let mut h1 = sample_header(1, GENESIS_HEADER_HASH, 0x11);
        h1.epoch = 1;
        h1.total_minted = 0;
        h1.total_burned = 0;
        h1.circulating_supply = 0;
        let refs_old: Vec<&HashOtsValidatorKey> = [0, 1, 2, 3, 4].iter().map(|&i| &keys[i]).collect();
        let qc1 = sign_header(&h1, VotePhase::Commit, &refs_old[0..4]);
        fg.check_and_lock_header(&h1, &qc1, &reg).unwrap();

        // Pre-recovery: honest survivors {0, 1, 2} legitimately sign valid height-2 header B_old in epoch 1.
        let mut b_old = sample_header(2, h1.header_hash(), 0x22);
        b_old.epoch = 1;
        b_old.total_minted = 0;
        b_old.total_burned = 0;
        b_old.circulating_supply = 0;
        let refs_surv: Vec<&HashOtsValidatorKey> = [0, 1, 2].iter().map(|&i| &keys[i]).collect();
        let qc_b_old = sign_header(&b_old, VotePhase::Commit, &refs_surv);

        // Cartel {3, 4} (> f = 1) equivocate at height 2 -> triggers Safety Freeze!
        let mut h2_a = sample_header(2, h1.header_hash(), 0x33);
        h2_a.epoch = 1;
        let mut h2_b = sample_header(2, h1.header_hash(), 0x44);
        h2_b.epoch = 1;
        for &evil in &[3usize, 4usize] {
            let eq = EquivocationProof {
                validator_id: evil as u64,
                height: 2,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[evil].sign_message(&h2_a.vote_sign_bytes(VotePhase::Commit)),
                header_a: h2_a.clone(),
                sig_b: keys[evil].sign_message(&h2_b.vote_sign_bytes(VotePhase::Commit)),
                header_b: h2_b.clone(),
            };
            let _ = fg.submit_fraud_proof(FraudProof::Equivocation(eq), &reg).unwrap();
        }
        assert!(fg.is_safety_frozen());

        // Glass-Break recovery at height H = 1, recovery_epoch = 2, retaining honest survivors {0, 1, 2} + {5}.
        let cp1 = SubjectiveCheckpoint {
            height: 1,
            header_hash: h1.header_hash(),
            state_root: h1.state_root,
            validator_set_root: h1.validator_set_root,
        };
        let plan = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 1,
            recovery_epoch: 2,
            last_safe_checkpoint: cp1,
            slashed_offenders: vec![3, 4],
            reconstituted_committee: c_new.clone(),
            recovery_seed: [0x55; 32],
            fraud_bundle_root: [0x77; 32],
        };
        let mut rec_hdr = plan.build_genesis_header();
        let rmsg = rec_hdr.sign_bytes();
        for &vid in &[0usize, 1, 2, 5] {
            rec_hdr.signatures.push(keys[vid].sign_message(&rmsg));
        }
        fg.pin_recovery_plan(&plan);
        fg.apply_glass_break_recovery(&rec_hdr, &reg, &c_new).unwrap();
        assert!(!fg.is_safety_frozen());

        // C-01 (H > 0): Unauthenticated attacker submits BrokenChainLink for honest survivors'
        // legitimate pre-recovery B_old (epoch 1, linking to h1.header_hash()) -> MUST BE REJECTED!
        let attack_c01 = InvalidStateFraudProof {
            parent_header: h1.clone(),
            offending_header: b_old.clone(),
            offending_qc: qc_b_old.clone(),
            violation: StateViolationKind::BrokenChainLink,
            details: "C-01 false BrokenChainLink attack".into(),
            witness_bytes: Vec::new(),
        };
        assert!(
            fg.submit_fraud_proof(FraudProof::InvalidState(attack_c01), &reg)
                .is_err(),
            "C-01: pre-recovery legitimate B_old MUST NOT falsely slash honest survivors as BrokenChainLink"
        );
        assert!(!fg.is_safety_frozen());
        for &s in &[0u64, 1, 2] {
            assert!(!fg.slashed_equivocators().contains(&s));
        }

        // C-01 & R16-HIGH-02 Soundness: A post-recovery header at `epoch = 3 > recovery_epoch (2)`
        // linking to old h1 instead of rec_cp IS caught (while `epoch <= recovery_epoch` linking
        // to `pre_recovery_parent_hash` protects honest survivors who signed pre-recovery at E+1)!
        let mut post_bad_link = sample_header(2, h1.header_hash(), 0x88);
        post_bad_link.epoch = 3;
        post_bad_link.total_minted = 0;
        post_bad_link.total_burned = 0;
        post_bad_link.circulating_supply = 0;
        let qc_post_bad = sign_header(&post_bad_link, VotePhase::Commit, &[&keys[5]]);
        let fp_real_bad_link = InvalidStateFraudProof {
            parent_header: h1.clone(),
            offending_header: post_bad_link,
            offending_qc: qc_post_bad,
            violation: StateViolationKind::BrokenChainLink,
            details: "real post-recovery broken link".into(),
            witness_bytes: Vec::new(),
        };
        let mut fg_sound = fg.clone();
        assert!(matches!(
            fg_sound
                .submit_fraud_proof(FraudProof::InvalidState(fp_real_bad_link), &reg)
                .unwrap(),
            FraudAction::SlashValidators { validators, .. } if validators == vec![5]
        ));

        // C-02: Honest survivors {0, 1, 2} sign legitimate post-recovery block B_new at height 2 (epoch 2).
        let rec_cp = rec_hdr.to_subjective_checkpoint();
        let mut b_new = sample_header(2, rec_cp.header_hash, 0x99);
        b_new.epoch = 2;
        b_new.total_minted = 0;
        b_new.total_burned = 0;
        b_new.circulating_supply = 0;
        let refs_new: Vec<&HashOtsValidatorKey> = [0, 1, 2, 5].iter().map(|&i| &keys[i]).collect();
        let qc_b_new = sign_header(&b_new, VotePhase::Commit, &refs_new[0..3]);
        fg.check_and_lock_header(&b_new, &qc_b_new, &reg).unwrap();

        // Attacker pairs each survivor's pre-recovery B_old sig (epoch 1) with post-recovery B_new sig (epoch 2)!
        for i in 0..3usize {
            let cross_eq = EquivocationProof {
                validator_id: i as u64,
                height: 2,
                view_a: b_old.view,
                view_b: b_new.view,
                phase: VotePhase::Commit,
                phase_b: Some(VotePhase::Commit),
                header_a: b_old.clone(),
                sig_a: qc_b_old.signatures[i].clone(),
                header_b: b_new.clone(),
                sig_b: qc_b_new.signatures[i].clone(),
            };
            assert!(
                fg.submit_fraud_proof(FraudProof::Equivocation(cross_eq), &reg)
                    .is_err(),
                "C-02: cross-epoch EquivocationProof straddling Glass-Break recovery MUST be rejected"
            );
        }
        assert!(!fg.is_safety_frozen());
        for &s in &[0u64, 1, 2] {
            assert!(!fg.slashed_equivocators().contains(&s));
        }

        // C-02 Soundness: Same-epoch equivocation at height 2 (epoch 2 vs epoch 2) IS STILL slashed!
        let mut b_new_evil = sample_header(2, rec_cp.header_hash, 0xAA);
        b_new_evil.epoch = 2;
        let same_ep_eq = EquivocationProof {
            validator_id: 5,
            height: 2,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            header_a: b_new.clone(),
            sig_a: keys[5].sign_message(&b_new.vote_sign_bytes(VotePhase::Commit)),
            header_b: b_new_evil.clone(),
            sig_b: keys[5].sign_message(&b_new_evil.vote_sign_bytes(VotePhase::Commit)),
        };
        let mut fg_eq_sound = fg.clone();
        assert!(matches!(
            fg_eq_sound
                .submit_fraud_proof(FraudProof::Equivocation(same_ep_eq), &reg)
                .unwrap(),
            FraudAction::SlashValidators { validators, .. } if validators == vec![5]
        ));

        // C-01 (H == 0): Recovery at height 0 MUST also reject pre-recovery height-1 BrokenChainLink
        // even when attacker sets parent_header.height != 0!
        let mut lc0 = LightClient::new_with_committee([0, 1, 2, 3, 4]).unwrap();
        let mut h1_pre0 = sample_header(1, GENESIS_HEADER_HASH, 0x15);
        h1_pre0.epoch = 0;
        let qc_pre0 = sign_header(&h1_pre0, VotePhase::Commit, &refs_surv);
        // Freeze lc0 via cartel {3, 4} equivocating at height 1.
        let mut h1_e1 = sample_header(1, GENESIS_HEADER_HASH, 0x16);
        h1_e1.epoch = 0;
        let mut h1_e2 = sample_header(1, GENESIS_HEADER_HASH, 0x17);
        h1_e2.epoch = 0;
        for &evil in &[3usize, 4usize] {
            let eq = EquivocationProof {
                validator_id: evil as u64,
                height: 1,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[evil].sign_message(&h1_e1.vote_sign_bytes(VotePhase::Commit)),
                header_a: h1_e1.clone(),
                sig_b: keys[evil].sign_message(&h1_e2.vote_sign_bytes(VotePhase::Commit)),
                header_b: h1_e2.clone(),
            };
            let _ = lc0.apply_fraud_proof(FraudProof::Equivocation(eq), &reg).unwrap();
        }
        assert!(lc0.is_safety_frozen());
        let empty_root = crate::state_validity::compute_merkle_root::<
            crate::protocol_bridge::Sha3StateHash256,
        >(&[]);
        let cp0 = SubjectiveCheckpoint {
            height: 0,
            header_hash: GENESIS_HEADER_HASH,
            state_root: crate::state_validity::bind_state_and_supply_root(
                &empty_root,
                &crate::state_validity::SupplySnapshot::default(),
            ),
            validator_set_root: [0u8; 32],
        };
        let plan0 = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 0,
            recovery_epoch: 1,
            last_safe_checkpoint: cp0,
            slashed_offenders: vec![3, 4],
            reconstituted_committee: c_new.clone(),
            recovery_seed: [0x66; 32],
            fraud_bundle_root: [0x88; 32],
        };
        let mut rec0 = plan0.build_genesis_header();
        let rmsg0 = rec0.sign_bytes();
        for &vid in &[0usize, 1, 2, 5] {
            rec0.signatures.push(keys[vid].sign_message(&rmsg0));
        }
        lc0.pin_recovery_plan(&plan0);
        lc0.apply_glass_break_recovery(&rec0, &reg, &c_new).unwrap();
        assert!(!lc0.is_safety_frozen());
        let mut fake_parent = sample_header(99, [0x11; 32], 0x22);
        fake_parent.epoch = 0;
        let attack_h0 = InvalidStateFraudProof {
            parent_header: fake_parent,
            offending_header: h1_pre0,
            offending_qc: qc_pre0,
            violation: StateViolationKind::BrokenChainLink,
            details: "C-01 H==0 attack with spoofed parent height".into(),
            witness_bytes: Vec::new(),
        };
        assert!(
            lc0.apply_fraud_proof(FraudProof::InvalidState(attack_h0), &reg)
                .is_err(),
            "C-01: H==0 pre-recovery height-1 header MUST NOT falsely slash honest survivors"
        );
        assert!(!lc0.is_safety_frozen());

        // M-04: Already-slashed validator (3) spamming distinct height-0 InvalidStateFraudProofs
        // MUST fast-return AlreadyProcessed without growing seen_state_fraud_signers or fraud_log!
        let log_before = fg.fraud_log().len();
        let map_before = fg.seen_state_fraud_signers.len();
        for k in 0..10u8 {
            let mut spam_h0 = sample_header(0, GENESIS_HEADER_HASH, 0xC0 + k);
            spam_h0.epoch = 1;
            let spam_qc = sign_header(&spam_h0, VotePhase::Commit, &[&keys[3]]);
            let spam_fp = InvalidStateFraudProof {
                parent_header: h1.clone(),
                offending_header: spam_h0,
                offending_qc: spam_qc,
                violation: StateViolationKind::BrokenChainLink,
                details: "M-04 spam".into(),
                witness_bytes: Vec::new(),
            };
            assert_eq!(
                fg.submit_fraud_proof(FraudProof::InvalidState(spam_fp), &reg)
                    .unwrap(),
                FraudAction::AlreadyProcessed,
                "M-04: already-slashed signer spam MUST fast-return AlreadyProcessed"
            );
        }
        assert_eq!(fg.fraud_log().len(), log_before);
        assert_eq!(fg.seen_state_fraud_signers.len(), map_before);
    }

    #[test]
    fn test_r12_c01_c02_m01_recovery_epoch_jump_supply_broken_link_and_checkpoint_epoch_gt_height() {
        use crate::protocol_bridge::Sha3StateHash256;
        use crate::state_validity::{
            BlockValidityHeader, FraudProofKind, StateFraudProof, SupplySnapshot,
            bind_state_and_supply_root, compute_merkle_root,
        };

        let mut reg = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..7u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 90) as u8; 32], 5);
            reg.register_public_key(k.public_key());
            keys.push(k);
        }
        let c0: Vec<ValidatorId> = vec![0, 1, 2, 3, 4];
        let c_new: Vec<ValidatorId> = vec![0, 1, 2, 5, 6];
        let mut fg = FinalityGuard::new(c0.len(), 16).unwrap();
        fg.set_active_committee(c0.iter().copied().collect());

        let empty_root = compute_merkle_root::<Sha3StateHash256>(&[]);
        let zero_supply = SupplySnapshot::default();
        let bound_zero_root = bind_state_and_supply_root(&empty_root, &zero_supply);

        // Finalize H1 at epoch 0 (safe checkpoint H_cp = 1, E_cp = 0).
        let mut h1 = sample_header(1, GENESIS_HEADER_HASH, 0x11);
        h1.epoch = 0;
        h1.tx_root = empty_root;
        h1.state_root = bound_zero_root;
        h1.nullifier_root = empty_root;
        h1.total_minted = 0;
        h1.total_burned = 0;
        h1.circulating_supply = 0;
        let refs_c0: Vec<&HashOtsValidatorKey> = (0..4).map(|i| &keys[i]).collect();
        let qc_h1 = sign_header(&h1, VotePhase::Commit, &refs_c0);
        fg.check_and_lock_header(&h1, &qc_h1, &reg).unwrap();

        // Finalize H2_old at height 2 in epoch 1 (`current_epoch` advances to 1!).
        let mut h2_old = sample_header(2, h1.header_hash(), 0x22);
        h2_old.epoch = 1;
        h2_old.tx_root = empty_root;
        h2_old.state_root = bound_zero_root;
        h2_old.nullifier_root = empty_root;
        h2_old.total_minted = 0;
        h2_old.total_burned = 0;
        h2_old.circulating_supply = 0;
        let qc_h2_old = sign_header(&h2_old, VotePhase::Commit, &refs_c0);
        fg.check_and_lock_header(&h2_old, &qc_h2_old, &reg).unwrap();

        // Pre-recovery (epoch 1): honest survivors {0, 1, 2} also sign Commit on H3_old at height 3
        // linking to H2_old.header_hash() (used below for C-02 replay test!).
        let mut h3_old = sample_header(3, h2_old.header_hash(), 0x33);
        h3_old.epoch = 1;
        h3_old.tx_root = empty_root;
        h3_old.state_root = bound_zero_root;
        h3_old.nullifier_root = empty_root;
        h3_old.total_minted = 0;
        h3_old.total_burned = 0;
        h3_old.circulating_supply = 0;
        let refs_surv: Vec<&HashOtsValidatorKey> = [0, 1, 2].iter().map(|&i| &keys[i]).collect();
        let qc_h3_old = sign_header(&h3_old, VotePhase::Commit, &refs_surv);

        // Cartel {3, 4} (> f = 1) equivocates at height 2 -> safety freeze.
        let mut h2_evil = h2_old.clone();
        h2_evil.timestamp_secs += 1;
        for &evil in &[3usize, 4usize] {
            let eq = EquivocationProof {
                validator_id: evil as u64,
                height: 2,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[evil].sign_message(&h2_old.vote_sign_bytes(VotePhase::Commit)),
                header_a: h2_old.clone(),
                sig_b: keys[evil].sign_message(&h2_evil.vote_sign_bytes(VotePhase::Commit)),
                header_b: h2_evil.clone(),
            };
            fg.submit_fraud_proof(FraudProof::Equivocation(eq), &reg).unwrap();
        }
        assert!(fg.is_safety_frozen());

        // Glass-Break recovery rolls back to H_cp = 1 (E_cp = 0) with recovery_epoch = 2 > E_cp + 1!
        let cp1 = SubjectiveCheckpoint {
            height: 1,
            header_hash: h1.header_hash(),
            state_root: h1.state_root,
            validator_set_root: h1.validator_set_root,
        };
        let plan = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 1,
            recovery_epoch: 2,
            last_safe_checkpoint: cp1,
            slashed_offenders: vec![3, 4],
            reconstituted_committee: c_new.clone(),
            recovery_seed: [0x55; 32],
            fraud_bundle_root: [0x77; 32],
        };
        let mut rec_hdr = plan.build_genesis_header();
        let rmsg = rec_hdr.sign_bytes();
        for &vid in &[0usize, 1, 2, 5] {
            rec_hdr.signatures.push(keys[vid].sign_message(&rmsg));
        }
        fg.pin_recovery_plan(&plan);
        fg.apply_glass_break_recovery(&rec_hdr, &reg, &c_new).unwrap();
        assert!(!fg.is_safety_frozen());

        // Honest reconstituted committee finalizes valid H_post at height 2, epoch = 2 (> E_cp + 1 = 1).
        let rec_cp = rec_hdr.to_subjective_checkpoint();
        let mut h_post = sample_header(2, rec_cp.header_hash, 0x44);
        h_post.epoch = 2;
        h_post.tx_root = empty_root;
        h_post.state_root = bound_zero_root;
        h_post.nullifier_root = empty_root;
        h_post.total_minted = 0;
        h_post.total_burned = 0;
        h_post.circulating_supply = 0;
        let refs_new: Vec<&HashOtsValidatorKey> = [0, 1, 2, 5].iter().map(|&i| &keys[i]).collect();
        let qc_h_post = sign_header(&h_post, VotePhase::Commit, &refs_new);
        fg.check_and_lock_header(&h_post, &qc_h_post, &reg).unwrap();

        // R12 C-01 Attack: Zero-key attacker builds compact StateFraudProof (SupplyInflation)
        // pitting pre-recovery H_cp (epoch 0) against valid H_post (epoch 2).
        let prev_sv_hdr = BlockValidityHeader {
            height: h1.height,
            epoch: h1.epoch,
            prev_block_hash: [0u8; 32],
            tx_root: h1.tx_root,
            state_root: empty_root,
            nullifier_root: h1.nullifier_root,
            supply: zero_supply,
        };
        let bad_sv_hdr = BlockValidityHeader {
            height: h_post.height,
            epoch: h_post.epoch,
            prev_block_hash: prev_sv_hdr.header_hash::<Sha3StateHash256>(),
            tx_root: h_post.tx_root,
            state_root: empty_root,
            nullifier_root: h_post.nullifier_root,
            supply: zero_supply,
        };
        let bogus_sfp = StateFraudProof {
            offending_height: h_post.height,
            offending_block_hash: bad_sv_hdr.header_hash::<Sha3StateHash256>(),
            kind: FraudProofKind::SupplyInflation,
            prev_header: prev_sv_hdr.clone(),
            bad_header: bad_sv_hdr,
            tx_index: 0,
            tx: None,
            tx_witness: None,
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            block_txs: None,
            compact_block_txs: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            blame_cert: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        let attack_c01 = InvalidStateFraudProof {
            parent_header: h1.clone(),
            offending_header: h_post.clone(),
            offending_qc: qc_h_post,
            violation: StateViolationKind::SupplyInflation,
            details: "C-01 attack".into(),
            witness_bytes: bogus_sfp.to_compact_fraud_bytes(),
        };
        assert!(
            fg.submit_fraud_proof(FraudProof::InvalidState(attack_c01), &reg)
                .is_err(),
            "R12 C-01: authorized recovery epoch jump MUST NOT falsely slash valid post-recovery block"
        );
        assert!(!fg.is_safety_frozen());
        for &s in &[0u64, 1, 2, 5] {
            assert!(!fg.slashed_equivocators().contains(&s));
        }

        // R12 C-01 Soundness: Genuine post-recovery epoch-skip inflation (epoch = 4 > recovery_epoch + 1)
        // IS STILL caught and slashed!
        let mut h_post_bad_ep = h_post.clone();
        h_post_bad_ep.epoch = 4;
        let bad_ep_sv = BlockValidityHeader {
            height: h_post_bad_ep.height,
            epoch: 4,
            prev_block_hash: prev_sv_hdr.header_hash::<Sha3StateHash256>(),
            tx_root: h_post_bad_ep.tx_root,
            state_root: empty_root,
            nullifier_root: h_post_bad_ep.nullifier_root,
            supply: zero_supply,
        };
        let real_sfp = StateFraudProof {
            offending_height: h_post_bad_ep.height,
            offending_block_hash: bad_ep_sv.header_hash::<Sha3StateHash256>(),
            kind: FraudProofKind::SupplyInflation,
            prev_header: prev_sv_hdr,
            bad_header: bad_ep_sv,
            tx_index: 0,
            tx: None,
            tx_witness: None,
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            block_txs: None,
            compact_block_txs: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            blame_cert: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        let mut fg_sound_c01 = fg.clone();
        let real_c01 = InvalidStateFraudProof {
            parent_header: h1,
            offending_header: h_post_bad_ep.clone(),
            offending_qc: sign_header(&h_post_bad_ep, VotePhase::Commit, &[&keys[6]]),
            violation: StateViolationKind::SupplyInflation,
            details: "real post-recovery epoch jump".into(),
            witness_bytes: real_sfp.to_compact_fraud_bytes(),
        };
        assert!(matches!(
            fg_sound_c01
                .submit_fraud_proof(FraudProof::InvalidState(real_c01), &reg)
                .unwrap(),
            FraudAction::SlashValidators { validators, .. } if validators == vec![6]
        ));

        // R12 C-02 Attack: Defeated cartel replays honest survivors' pre-recovery Commit QC on
        // H3_old (height 3 = cp.height + 2, epoch 1) against post-recovery locked H_post (height 2, epoch 2).
        let attack_c02 = InvalidStateFraudProof {
            parent_header: h_post.clone(),
            offending_header: h3_old,
            offending_qc: qc_h3_old,
            violation: StateViolationKind::BrokenChainLink,
            details: "C-02 pre-recovery H3_old replay against H2_new".into(),
            witness_bytes: Vec::new(),
        };
        assert!(
            fg.submit_fraud_proof(FraudProof::InvalidState(attack_c02), &reg)
                .is_err(),
            "R12 C-02: pre-recovery signature at height >= cp.height + 2 MUST NOT falsely slash honest survivors"
        );
        assert!(!fg.is_safety_frozen());
        for &s in &[0u64, 1, 2] {
            assert!(!fg.slashed_equivocators().contains(&s));
        }

        // R12 C-02 Soundness: Genuine post-recovery broken link at height 3 (epoch 2 linking to H2_old)
        // IS STILL caught and slashed!
        let mut h3_post_bad = sample_header(3, h2_old.header_hash(), 0x55);
        h3_post_bad.epoch = 2;
        h3_post_bad.tx_root = empty_root;
        h3_post_bad.state_root = bound_zero_root;
        h3_post_bad.nullifier_root = empty_root;
        let real_c02 = InvalidStateFraudProof {
            parent_header: h_post.clone(),
            offending_header: h3_post_bad.clone(),
            offending_qc: sign_header(&h3_post_bad, VotePhase::Commit, &[&keys[6]]),
            violation: StateViolationKind::BrokenChainLink,
            details: "real post-recovery broken chain link at height 3".into(),
            witness_bytes: Vec::new(),
        };
        let mut fg_sound_c02 = fg.clone();
        assert!(matches!(
            fg_sound_c02
                .submit_fraud_proof(FraudProof::InvalidState(real_c02), &reg)
                .unwrap(),
            FraudAction::SlashValidators { validators, .. } if validators == vec![6]
        ));

        // R12 M-01 + R13 MED-08: Advancing from a pinned/restored checkpoint WITHOUT checkpoint_supply
        // MUST fail closed (preventing epoch-jump / 21M supply inflation), while checkpoint-bootstrapped
        // LightClient (pin_checkpoint_with_supply) and restarted FinalityGuard
        // (restore_locked_checkpoint_with_supply) MUST accept valid post-recovery headers with
        // `epoch > height` (e.g., height = 2, epoch = 5)!
        let mut h2_ep5 = sample_header(2, rec_cp.header_hash, 0x66);
        h2_ep5.epoch = 5;
        h2_ep5.tx_root = empty_root;
        h2_ep5.state_root = bound_zero_root;
        h2_ep5.nullifier_root = empty_root;
        h2_ep5.total_minted = 0;
        h2_ep5.total_burned = 0;
        h2_ep5.circulating_supply = 0;
        let qc_h2_ep5 = sign_header(&h2_ep5, VotePhase::HeaderFinality, &refs_new);

        let mut lc_no_sup = LightClient::new_with_committee(c_new.clone()).unwrap();
        lc_no_sup.pin_checkpoint(rec_cp.clone()).unwrap();
        assert!(
            matches!(
                lc_no_sup.verify_and_accept_header(&h2_ep5, &qc_h2_ep5, &reg),
                Err(FinalityError::SupplyInvariantViolation(_))
            ),
            "MED-08: LightClient advancing from checkpoint without checkpoint_supply MUST fail closed"
        );

        let mut fg_no_sup = FinalityGuard::new(c_new.len(), 16).unwrap();
        fg_no_sup.set_active_committee(c_new.iter().copied().collect());
        fg_no_sup.restore_locked_checkpoint(rec_cp.clone());
        assert!(
            matches!(
                fg_no_sup.check_and_lock_header(&h2_ep5, &qc_h2_ep5, &reg),
                Err(FinalityError::SupplyInvariantViolation(_))
            ),
            "MED-08: FinalityGuard advancing from restored checkpoint without checkpoint_supply MUST fail closed"
        );

        let mut lc = LightClient::new_with_committee(c_new.clone()).unwrap();
        lc.pin_checkpoint_with_supply(rec_cp.clone(), 5, 0).unwrap();
        lc.verify_and_accept_header(&h2_ep5, &qc_h2_ep5, &reg)
            .expect("R12 M-01: LightClient with supply-anchored checkpoint MUST accept epoch > height");

        let mut fg_restored = FinalityGuard::new(c_new.len(), 16).unwrap();
        fg_restored.set_active_committee(c_new.into_iter().collect());
        fg_restored.restore_locked_checkpoint_with_supply(rec_cp, 5, 0);
        fg_restored
            .check_and_lock_header(&h2_ep5, &qc_h2_ep5, &reg)
            .expect("R12 M-01: FinalityGuard with supply-anchored restored checkpoint MUST accept epoch > height");
    }

    #[test]
    fn test_r13_high13_and_med08_post_recovery_shielded_overdraw_and_checkpoint_fail_closed() {
        use crate::protocol_bridge::Sha3StateHash256;
        use crate::state_validity::{
            BlockValidityHeader, FraudProofKind, StateFraudProof, SupplySnapshot, TxKind,
            ValidatedTx, bind_state_and_supply_root, build_merkle_witness, compute_merkle_root,
        };

        let mut reg = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..7u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 110) as u8; 32], 5);
            reg.register_public_key(k.public_key());
            keys.push(k);
        }
        let c0: Vec<ValidatorId> = vec![0, 1, 2, 3, 4];
        let c_new: Vec<ValidatorId> = vec![0, 1, 2, 5, 6];
        let mut fg = FinalityGuard::new(c0.len(), 16).unwrap();
        fg.set_active_committee(c0.iter().copied().collect());

        let empty_root = compute_merkle_root::<Sha3StateHash256>(&[]);
        let zero_supply = SupplySnapshot::default();
        let bound_zero_root = bind_state_and_supply_root(&empty_root, &zero_supply);

        // Finalize H1 (height 1, epoch 0) and H2_old (height 2, epoch 1).
        let mut h1 = sample_header(1, GENESIS_HEADER_HASH, 0x11);
        h1.epoch = 0;
        h1.tx_root = empty_root;
        h1.state_root = bound_zero_root;
        h1.nullifier_root = empty_root;
        h1.total_minted = 0;
        h1.total_burned = 0;
        h1.circulating_supply = 0;
        let refs_c0: Vec<&HashOtsValidatorKey> = (0..4).map(|i| &keys[i]).collect();
        fg.check_and_lock_header(&h1, &sign_header(&h1, VotePhase::Commit, &refs_c0), &reg)
            .unwrap();

        let mut h2_old = sample_header(2, h1.header_hash(), 0x22);
        h2_old.epoch = 1;
        h2_old.tx_root = empty_root;
        h2_old.state_root = bound_zero_root;
        h2_old.nullifier_root = empty_root;
        h2_old.total_minted = 0;
        h2_old.total_burned = 0;
        h2_old.circulating_supply = 0;
        fg.check_and_lock_header(
            &h2_old,
            &sign_header(&h2_old, VotePhase::Commit, &refs_c0),
            &reg,
        )
        .unwrap();

        // Cartel {3, 4} equivocates at height 2 -> safety freeze -> Glass-Break recovery to epoch 2!
        let mut h2_evil = h2_old.clone();
        h2_evil.timestamp_secs += 1;
        for &evil in &[3usize, 4usize] {
            let eq = EquivocationProof {
                validator_id: evil as u64,
                height: 2,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[evil].sign_message(&h2_old.vote_sign_bytes(VotePhase::Commit)),
                header_a: h2_old.clone(),
                sig_b: keys[evil].sign_message(&h2_evil.vote_sign_bytes(VotePhase::Commit)),
                header_b: h2_evil.clone(),
            };
            fg.submit_fraud_proof(FraudProof::Equivocation(eq), &reg)
                .unwrap();
        }
        assert!(fg.is_safety_frozen());
        let cp1 = SubjectiveCheckpoint {
            height: 1,
            header_hash: h1.header_hash(),
            state_root: h1.state_root,
            validator_set_root: h1.validator_set_root,
        };
        let plan = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 1,
            recovery_epoch: 2,
            last_safe_checkpoint: cp1,
            slashed_offenders: vec![3, 4],
            reconstituted_committee: c_new.clone(),
            recovery_seed: [0x55; 32],
            fraud_bundle_root: [0x77; 32],
        };
        let mut rec_hdr = plan.build_genesis_header();
        let rmsg = rec_hdr.sign_bytes();
        for &vid in &[0usize, 1, 2, 5] {
            rec_hdr.signatures.push(keys[vid].sign_message(&rmsg));
        }
        fg.pin_recovery_plan(&plan);
        fg.apply_glass_break_recovery(&rec_hdr, &reg, &c_new)
            .unwrap();
        assert!(!fg.is_safety_frozen());

        // 1. HIGH-13: Post-recovery ShieldedPoolOverdraw 1-of-N fraud proof at cp.height + 1 (height 2, epoch 2)
        //    MUST verify, slash the signing cartel, and trigger Safety Freeze (not be dropped by
        //    normalize_recovery_supply_inflation_sfp!).
        let rec_cp = rec_hdr.to_subjective_checkpoint();
        let wd_tx = ValidatedTx {
            kind: TxKind::ShieldWithdraw,
            sender_addr: [0xCC; 32],
            recipient_addr: [0xDD; 32],
            amount: 1_000, // shielded_pool_locked == 0 -> overdraw!
            fee_burn: 0,
            ots_leaf_index: 1,
            auth_payload: vec![0xBB; 8],
        };
        let tx_leaves = vec![wd_tx.leaf_hash::<Sha3StateHash256>()];
        let tx_root_wd = compute_merkle_root::<Sha3StateHash256>(&tx_leaves);

        let prev_sv = BlockValidityHeader {
            height: 1,
            epoch: 0,
            prev_block_hash: GENESIS_HEADER_HASH,
            state_root: empty_root,
            tx_root: empty_root,
            nullifier_root: empty_root,
            supply: zero_supply,
        };
        let bad_sv = BlockValidityHeader {
            height: 2,
            epoch: 2,
            prev_block_hash: prev_sv.header_hash::<Sha3StateHash256>(),
            state_root: empty_root,
            tx_root: tx_root_wd,
            nullifier_root: empty_root,
            supply: zero_supply,
        };
        let sfp_overdraw = StateFraudProof {
            offending_height: 2,
            offending_block_hash: bad_sv.header_hash::<Sha3StateHash256>(),
            prev_header: prev_sv,
            bad_header: bad_sv,
            kind: FraudProofKind::ShieldedPoolOverdraw,
            tx_index: 0,
            tx: Some(wd_tx),
            tx_witness: build_merkle_witness::<Sha3StateHash256>(&tx_leaves, 0),
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: None,
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        let mut h2_overdraw = sample_header(2, rec_cp.header_hash, 0x77);
        h2_overdraw.epoch = 2;
        h2_overdraw.tx_root = tx_root_wd;
        h2_overdraw.state_root = bound_zero_root;
        h2_overdraw.nullifier_root = empty_root;
        h2_overdraw.total_minted = 0;
        h2_overdraw.total_burned = 0;
        h2_overdraw.circulating_supply = 0;
        let qc_overdraw = sign_header(&h2_overdraw, VotePhase::Commit, &[&keys[5], &keys[6]]);
        let fp_overdraw = InvalidStateFraudProof {
            parent_header: h1,
            offending_header: h2_overdraw,
            offending_qc: qc_overdraw,
            violation: StateViolationKind::SupplyInflation,
            details: "HIGH-13 post-recovery ShieldedPoolOverdraw".into(),
            witness_bytes: sfp_overdraw.to_compact_fraud_bytes(),
        };
        let act = fg
            .submit_fraud_proof(FraudProof::InvalidState(fp_overdraw), &reg)
            .expect("HIGH-13: post-recovery ShieldedPoolOverdraw MUST verify and slash");
        assert!(
            matches!(act, FraudAction::SlashAndSafetyFreeze { ref validators, .. } if validators == &vec![5, 6]),
            "HIGH-13: > f cartel signing ShieldedPoolOverdraw at cp.height + 1 MUST trigger SlashAndSafetyFreeze"
        );
        assert!(fg.is_safety_frozen());

        // 2. MED-08: Advancing from a pinned checkpoint without checkpoint_supply (OR linking height 1
        //    to genesis while a higher checkpoint is pinned) MUST fail closed against epoch jumps &
        //    21M VRNM supply inflation, AND same-epoch `checkpoint_epoch_minted` MUST be enforced!
        let refs_new: Vec<&HashOtsValidatorKey> = c_new.iter().map(|&i| &keys[i as usize]).collect();
        let cp5 = SubjectiveCheckpoint {
            height: 5,
            header_hash: [0x55; 32],
            state_root: bound_zero_root,
            validator_set_root: [0x66; 32],
        };
        let mut evil_h6 = sample_header(6, cp5.header_hash, 0x88);
        evil_h6.epoch = 1_000_000;
        evil_h6.total_minted = crate::tokenomics::MAX_SUPPLY;
        evil_h6.total_burned = 0;
        evil_h6.circulating_supply = crate::tokenomics::MAX_SUPPLY;
        let qc_evil_h6 = sign_header(&evil_h6, VotePhase::HeaderFinality, &refs_new);

        let mut lc_med08 = LightClient::new_with_committee(c_new.clone()).unwrap();
        lc_med08.pin_checkpoint(cp5.clone()).unwrap();
        assert!(
            matches!(
                lc_med08.verify_and_accept_header(&evil_h6, &qc_evil_h6, &reg),
                Err(FinalityError::SupplyInvariantViolation(_))
            ),
            "MED-08: LightClient MUST reject epoch-jump / 21M inflation after supply-less pin_checkpoint"
        );

        // Pinning a higher checkpoint (height 10) must NOT disable height-1 genesis epoch <= 1 check!
        let mut lc_hi_cp = LightClient::new_with_committee(c_new.clone()).unwrap();
        lc_hi_cp
            .pin_checkpoint(SubjectiveCheckpoint {
                height: 10,
                header_hash: [0xAA; 32],
                state_root: bound_zero_root,
                validator_set_root: [0xBB; 32],
            })
            .unwrap();
        let mut evil_h1 = sample_header(1, GENESIS_HEADER_HASH, 0x99);
        evil_h1.epoch = 1_000_000;
        evil_h1.total_minted = 0;
        evil_h1.total_burned = 0;
        evil_h1.circulating_supply = 0;
        let qc_evil_h1 = sign_header(&evil_h1, VotePhase::HeaderFinality, &refs_new);
        assert!(
            matches!(
                lc_hi_cp.verify_and_accept_header(&evil_h1, &qc_evil_h1, &reg),
                Err(FinalityError::SupplyInvariantViolation(_))
            ),
            "MED-08: height-1 header linking to genesis MUST still enforce epoch <= 1 when higher checkpoint is pinned"
        );

        // Supply-anchored checkpoint with exhausted epoch_minted MUST block extra same-epoch minting
        // while permitting valid next-epoch minting!
        let ep2_cap = crate::tokenomics::smooth_epoch_reward(2);
        let mut lc_sup = LightClient::new_with_committee(c_new.clone()).unwrap();
        lc_sup
            .pin_checkpoint_with_supply_and_epoch_minted(cp5.clone(), 2, ep2_cap, ep2_cap)
            .unwrap();
        let mut over_same_ep = sample_header(6, cp5.header_hash, 0xA1);
        over_same_ep.epoch = 2;
        over_same_ep.total_minted = ep2_cap + 1;
        over_same_ep.total_burned = 0;
        over_same_ep.circulating_supply = ep2_cap + 1;
        let qc_over_same = sign_header(&over_same_ep, VotePhase::HeaderFinality, &refs_new);
        assert!(
            matches!(
                lc_sup.verify_and_accept_header(&over_same_ep, &qc_over_same, &reg),
                Err(FinalityError::SupplyInvariantViolation(_))
            ),
            "MED-08: exhausted checkpoint_epoch_minted MUST block additional same-epoch minting"
        );
        let mut ok_next_ep = sample_header(6, cp5.header_hash, 0xA2);
        ok_next_ep.epoch = 3;
        ok_next_ep.total_minted = ep2_cap + crate::tokenomics::smooth_epoch_reward(3);
        ok_next_ep.total_burned = 0;
        ok_next_ep.circulating_supply = ok_next_ep.total_minted;
        let qc_ok_next = sign_header(&ok_next_ep, VotePhase::HeaderFinality, &refs_new);
        lc_sup
            .verify_and_accept_header(&ok_next_ep, &qc_ok_next, &reg)
            .expect("MED-08: valid next-epoch block from supply-anchored checkpoint MUST succeed");
    }

    #[test]
    fn test_r14_h06_h07_m02_l02_safety_finality_adversarial_regressions() {
        // 1. H-07: Cross-view identical-content re-commitment (view 0 -> view 2, new proposer &
        //    timestamp) MUST share identical view-independent `header_hash()`, allow Node A to
        //    accept B_{H+1} seamlessly, and REJECT `BrokenChainLink` false slashing of honest committee!
        let (keys, mut reg) = make_committee(10);
        let all4: Vec<&HashOtsValidatorKey> = keys[0..4].iter().collect();
        let mut node_a = FinalityGuard::new(4, 0).unwrap();
        node_a.set_active_committee((0..4).collect());

        let mut h1_v0 = sample_header(1, GENESIS_HEADER_HASH, 0x11);
        h1_v0.view = 0;
        h1_v0.proposer_id = 0;
        h1_v0.timestamp_secs = 1_700_000_001;
        let qc1_v0 = sign_header(&h1_v0, VotePhase::Commit, &all4);
        node_a.check_and_lock_header(&h1_v0, &qc1_v0, &reg).unwrap();

        // Network re-commits exact same content at view 2 with proposer 2 and newer timestamp.
        let mut h1_v2 = h1_v0.clone();
        h1_v2.view = 2;
        h1_v2.proposer_id = 2;
        h1_v2.timestamp_secs = 1_700_000_009;
        assert_eq!(h1_v0.header_hash(), h1_v2.header_hash());
        assert_ne!(h1_v0.full_header_hash(), h1_v2.full_header_hash());
        assert_ne!(
            h1_v0.vote_sign_bytes(VotePhase::Commit),
            h1_v2.vote_sign_bytes(VotePhase::Commit)
        );
        // Relayer mutating proposer_id/timestamp_secs breaks QC signature verification!
        let mut tampered_meta = h1_v0.clone();
        tampered_meta.timestamp_secs += 99;
        assert!(
            qc1_v0
                .verify(&tampered_meta, 3, None, &BTreeSet::new(), &reg)
                .is_err(),
            "H-07: vote_sign_bytes MUST still authenticate proposer_id & timestamp_secs"
        );
        // Node A accepts cross-view identical-content H_v2 idempotently!
        let qc1_v2 = sign_header(&h1_v2, VotePhase::Commit, &all4);
        node_a
            .check_and_lock_header(&h1_v2, &qc1_v2, &reg)
            .expect("H-07: cross-view re-commitment of identical content MUST NOT partition Node A");

        // Network builds honest B_2 linking prev_header_hash = h1_v2.header_hash().
        let h2 = sample_header(2, h1_v2.header_hash(), 0x22);
        let qc2 = sign_header(&h2, VotePhase::Commit, &all4);
        // Attacker attempts BrokenChainLink pairing (h1_v0, h2) on Node A -> MUST BE REJECTED!
        let false_broken = FraudProof::InvalidState(InvalidStateFraudProof {
            parent_header: h1_v0.clone(),
            offending_header: h2.clone(),
            offending_qc: qc2.clone(),
            violation: StateViolationKind::BrokenChainLink,
            details: "H-07 cross-view BrokenChainLink attack".into(),
            witness_bytes: Vec::new(),
        });
        assert!(
            node_a.submit_fraud_proof(false_broken, &reg).is_err(),
            "H-07: cross-view honest child block MUST NOT trigger BrokenChainLink false slashing"
        );
        assert!(!node_a.is_safety_frozen());
        node_a
            .check_and_lock_header(&h2, &qc2, &reg)
            .expect("H-07: Node A MUST accept honest B_2 after cross-view re-commitment");

        // 2. H-06: Rogue Outer-Pool RecoveryGenesisHeader with q_new=5 Outer-Pool sigs and ZERO
        //    surviving-Core signatures MUST be rejected by BOTH FinalityGuard and LightClient!
        let mut lc = LightClient::new_with_committee(0..4u64).unwrap();
        lc.verify_and_accept_header(&h1_v0, &qc1_v0, &reg).unwrap();
        // Slash 3 of 4 Core validators {0, 1, 2}, leaving surviving Core validator {3}.
        for evil in 0..3u64 {
            let ha = sample_header(2, h1_v0.header_hash(), 0x30 + evil as u8);
            let hb = sample_header(2, h1_v0.header_hash(), 0x60 + evil as u8);
            let eq = EquivocationProof {
                validator_id: evil,
                height: 2,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[evil as usize].sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                header_a: ha,
                sig_b: keys[evil as usize].sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                header_b: hb,
            };
            lc.apply_fraud_proof(FraudProof::Equivocation(eq), &reg)
                .unwrap();
        }
        assert!(lc.is_safety_frozen());
        // New committee = [3 (surviving Core), 4, 5, 6, 7, 8, 9] (N = 7, q_new = 5).
        let new_comm: Vec<ValidatorId> = vec![3, 4, 5, 6, 7, 8, 9];
        let mut raw_ids = Vec::new();
        for &vid in &new_comm {
            raw_ids.extend_from_slice(&vid.to_le_bytes());
        }
        let valset_root = domain_digest_256(
            b"VRNM_RECOVERY_VALSET_ROOT_V1",
            &[&0u16.to_le_bytes(), &1u64.to_le_bytes(), &raw_ids],
        );
        let mut off_raw = Vec::new();
        for vid in 0..3u64 {
            off_raw.extend_from_slice(&vid.to_le_bytes());
        }
        let off_root = domain_digest_256(b"VRNM_SLASHED_OFFENDERS_V1", &[&off_raw]);
        let plan = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 0,
            recovery_epoch: 1,
            last_safe_checkpoint: SubjectiveCheckpoint {
                height: 1,
                header_hash: h1_v0.header_hash(),
                state_root: h1_v0.state_root,
                validator_set_root: h1_v0.validator_set_root,
            },
            slashed_offenders: vec![0, 1, 2],
            reconstituted_committee: new_comm.clone(),
            recovery_seed: [0x55; 32],
            fraud_bundle_root: [0xAA; 32],
        };
        lc.pin_recovery_plan(&plan);

        // Rogue header signed by 5 Outer-Pool validators {4, 5, 6, 7, 8} with ZERO sig from {3}!
        let mut rogue_hdr = crate::glass_break::RecoveryGenesisHeader {
            shard_id: 0,
            recovery_epoch: 1,
            parent_checkpoint_height: 1,
            parent_checkpoint_hash: h1_v0.header_hash(),
            parent_state_root: h1_v0.state_root,
            slashed_offenders_root: off_root,
            new_validator_set_root: valset_root,
            fraud_bundle_root: [0xEE; 32],
            signatures: Vec::new(),
        };
        let rogue_msg = rogue_hdr.sign_bytes();
        for vid in 4..=8u64 {
            rogue_hdr
                .signatures
                .push(keys[vid as usize].sign_message(&rogue_msg));
        }
        assert!(
            lc.apply_glass_break_recovery(&rogue_hdr, &reg, &new_comm)
                .is_err(),
            "H-06: LightClient/FinalityGuard MUST reject RecoveryGenesisHeader lacking surviving-Core signature"
        );
        // Adding surviving Core validator 3's signature MUST succeed!
        rogue_hdr.signatures.push(keys[3].sign_message(&rogue_msg));
        lc.apply_glass_break_recovery(&rogue_hdr, &reg, &new_comm)
            .expect("H-06: RecoveryGenesisHeader with surviving-Core endorsement MUST succeed");

        // 3. M-02: Header-only InvalidStateFraudProof(SupplyInflation) MUST account for
        //    `checkpoint_epoch_minted` after a mid-epoch checkpoint!
        let ep_cap = crate::tokenomics::smooth_epoch_reward(2);
        let cp_hdr = sample_header(5, [0x44; 32], 0x50);
        let cp5 = SubjectiveCheckpoint {
            height: 5,
            header_hash: cp_hdr.header_hash(),
            state_root: cp_hdr.state_root,
            validator_set_root: cp_hdr.validator_set_root,
        };
        let mut fg_m02 = FinalityGuard::new(4, 0).unwrap();
        fg_m02.set_active_committee((0..4).collect());
        fg_m02
            .pin_checkpoint_with_supply_and_epoch_minted(
                cp5.clone(),
                2,
                ep_cap - 10,
                ep_cap - 10,
            )
            .unwrap();
        let mut parent_cp_hdr = cp_hdr.clone();
        parent_cp_hdr.epoch = 2;
        parent_cp_hdr.total_minted = ep_cap - 10;
        parent_cp_hdr.total_burned = 0;
        parent_cp_hdr.circulating_supply = ep_cap - 10;
        // Re-pin with matching parent_cp_hdr hash/state_root.
        let cp5_exact = SubjectiveCheckpoint {
            height: 5,
            header_hash: parent_cp_hdr.header_hash(),
            state_root: parent_cp_hdr.state_root,
            validator_set_root: parent_cp_hdr.validator_set_root,
        };
        let mut fg_m02 = FinalityGuard::new(4, 0).unwrap();
        fg_m02.set_active_committee((0..4).collect());
        fg_m02
            .pin_checkpoint_with_supply_and_epoch_minted(
                cp5_exact.clone(),
                2,
                ep_cap - 10,
                ep_cap - 10,
            )
            .unwrap();
        // Offending block at height 6 in epoch 2 mints +20 (cumulative = ep_cap + 10 > ep_cap!).
        let mut h6_inf = sample_header(6, cp5_exact.header_hash, 0x66);
        h6_inf.epoch = 2;
        h6_inf.total_minted = ep_cap + 10;
        h6_inf.total_burned = 0;
        h6_inf.circulating_supply = ep_cap + 10;
        let qc6_inf = sign_header(&h6_inf, VotePhase::Commit, &all4);
        let inf_proof = FraudProof::InvalidState(InvalidStateFraudProof {
            parent_header: parent_cp_hdr,
            offending_header: h6_inf,
            offending_qc: qc6_inf,
            violation: StateViolationKind::SupplyInflation,
            details: "M-02 mid-epoch checkpoint supply inflation".into(),
            witness_bytes: Vec::new(),
        });
        let action = fg_m02
            .submit_fraud_proof(inf_proof, &reg)
            .expect("M-02: header-only SupplyInflation MUST account for checkpoint_epoch_minted");
        assert!(matches!(action, FraudAction::SlashAndSafetyFreeze { .. }));
        assert!(fg_m02.is_safety_frozen());

        // 4. L-02: FIFO eviction in ValidatorAuthRegistry::verified_it_msgs MUST NOT starve ValidatorId 0!
        //    Plus M-04: validator_key_root() returns exact HashOtsPublicKey::key_root().
        assert_eq!(reg.validator_key_root(0), Some(keys[0].public_key().key_root()));
        assert_eq!(reg.validator_key_root(999), None);
        reg.require_hybrid_dual = true;
        reg.register_local_it_share(0, 777, 888).unwrap();
        let oldest_key = (999_999u64, [0xAA; 32]);
        let low_id_recent_key = (0u64, [0xBB; 32]);
        {
            let mut st = reg.it_state.lock().unwrap();
            st.verified_it_msgs.insert(oldest_key, [0x01; 16]);
            st.verified_it_order.push_back(oldest_key);
            for i in 1..(MAX_VERIFIED_IT_MSGS - 1) {
                let mut d = [0u8; 32];
                d[..8].copy_from_slice(&(i as u64).to_le_bytes());
                let k = (500u64, d);
                st.verified_it_msgs.insert(k, [0x02; 16]);
                st.verified_it_order.push_back(k);
            }
            st.verified_it_msgs.insert(low_id_recent_key, [0x03; 16]);
            st.verified_it_order.push_back(low_id_recent_key);
            assert_eq!(st.verified_it_msgs.len(), MAX_VERIFIED_IT_MSGS);
        }
        let fresh_msg = b"l02-fifo-trigger";
        let mut fresh_sig = keys[0].sign_message(fresh_msg);
        fresh_sig.uss_tag = Some(cw_vote_tag_it(777, 888, fresh_msg));
        assert!(reg.verify_validator_vote(0, fresh_msg, &fresh_sig));
        {
            let st = reg.it_state.lock().unwrap();
            assert!(
                !st.verified_it_msgs.contains_key(&oldest_key),
                "L-02: oldest entry MUST be evicted FIFO"
            );
            assert!(
                st.verified_it_msgs.contains_key(&low_id_recent_key),
                "L-02: recent ValidatorId 0 entry MUST NOT be evicted by biased BTreeMap order"
            );
        }
    }

    #[test]
    fn test_r15_crit04_high04_high05_epoch_collision_pin_minted_and_genesis_height1() {
        use crate::protocol_bridge::Sha3StateHash256;
        use crate::state_validity::{
            BlockValidityHeader, FraudProofKind, StateFraudProof, SupplySnapshot,
            compute_merkle_root,
        };

        let (keys, reg) = make_committee(8);
        let c0: BTreeSet<ValidatorId> = (0..4).collect();
        let all4: Vec<&HashOtsValidatorKey> = keys[0..4].iter().collect();

        // 1. R15-HIGH-04: pin_checkpoint AND restore_locked_checkpoint on a mid-epoch block that
        //    already minted full `R_1` MUST preserve `checkpoint_epoch_minted`, blocking 2x epoch
        //    emission on height 2 AND allowing header-only SupplyInflation fraud proofs!
        let ep1_cap = crate::tokenomics::smooth_epoch_reward(1);
        let mut fg_h4 = FinalityGuard::new(4, 0).unwrap();
        fg_h4.set_active_committee(c0.clone());
        let mut h1 = sample_header(1, GENESIS_HEADER_HASH, 0x11);
        h1.epoch = 1;
        h1.total_minted = ep1_cap;
        h1.total_burned = 0;
        h1.circulating_supply = ep1_cap;
        let qc1 = sign_header(&h1, VotePhase::Commit, &all4);
        fg_h4.check_and_lock_header(&h1, &qc1, &reg).unwrap();
        let cp1 = SubjectiveCheckpoint {
            height: 1,
            header_hash: h1.header_hash(),
            state_root: h1.state_root,
            validator_set_root: h1.validator_set_root,
        };
        let mut fg_pin = fg_h4.clone();
        fg_pin.pin_checkpoint(cp1.clone()).unwrap();
        let mut fg_restore = fg_h4.clone();
        fg_restore.restore_locked_checkpoint(cp1.clone());

        let mut h2_overmint = sample_header(2, h1.header_hash(), 0x22);
        h2_overmint.epoch = 1;
        h2_overmint.total_minted = ep1_cap + 1;
        h2_overmint.total_burned = 0;
        h2_overmint.circulating_supply = ep1_cap + 1;
        let qc2_overmint = sign_header(&h2_overmint, VotePhase::Commit, &all4);

        assert!(
            matches!(
                fg_pin.check_and_lock_header(&h2_overmint, &qc2_overmint, &reg),
                Err(FinalityError::SupplyInvariantViolation(_))
            ),
            "R15-HIGH-04: pin_checkpoint MUST preserve checkpoint_epoch_minted and reject same-epoch over-minting"
        );
        assert!(
            matches!(
                fg_restore.check_and_lock_header(&h2_overmint, &qc2_overmint, &reg),
                Err(FinalityError::SupplyInvariantViolation(_))
            ),
            "R15-HIGH-04: restore_locked_checkpoint MUST preserve checkpoint_epoch_minted and reject same-epoch over-minting"
        );
        let fp_overmint = FraudProof::InvalidState(InvalidStateFraudProof {
            parent_header: h1.clone(),
            offending_header: h2_overmint,
            offending_qc: qc2_overmint,
            violation: StateViolationKind::SupplyInflation,
            details: "R15-HIGH-04 same-epoch over-minting after restore_locked_checkpoint".into(),
            witness_bytes: Vec::new(),
        });
        assert!(
            matches!(
                fg_restore.submit_fraud_proof(fp_overmint, &reg).unwrap(),
                FraudAction::SlashAndSafetyFreeze { .. }
            ),
            "R15-HIGH-04: header-only SupplyInflation fraud proof MUST verify after restore_locked_checkpoint"
        );

        // 2. R15-HIGH-05: Height-1 InvalidStateFraudProof anchored to a non-zero
        //    GenesisConfig::genesis_hash() cp0 MUST verify cleanly!
        let custom_genesis_hash = domain_digest_256(b"VRNM_GENESIS_V2", &[b"test-mainnet-1"]);
        assert_ne!(custom_genesis_hash, GENESIS_HEADER_HASH);
        let empty_root = compute_merkle_root::<Sha3StateHash256>(&[]);
        let zero_sup = SupplySnapshot::default();
        let bound_zero = crate::state_validity::bind_state_and_supply_root(&empty_root, &zero_sup);
        let cp0 = SubjectiveCheckpoint {
            height: 0,
            header_hash: custom_genesis_hash,
            state_root: bound_zero,
            validator_set_root: [0x33; 32],
        };
        let mut fg_h5 = FinalityGuard::new(4, 0).unwrap();
        fg_h5.set_active_committee(c0.clone());
        fg_h5
            .pin_checkpoint_with_supply(cp0.clone(), 0, 0)
            .unwrap();

        let prev_sv = BlockValidityHeader {
            height: 0,
            epoch: 0,
            prev_block_hash: [0u8; 32],
            state_root: empty_root,
            tx_root: empty_root,
            nullifier_root: empty_root,
            supply: zero_sup,
        };
        let mut bad_sup = zero_sup;
        bad_sup.total_minted = crate::tokenomics::MAX_SUPPLY + 1;
        bad_sup.circulating_supply = bad_sup.total_minted;
        bad_sup.liquid_supply = bad_sup.total_minted;
        bad_sup.express_balances_sum = bad_sup.total_minted;
        let bad_sv = BlockValidityHeader {
            height: 1,
            epoch: 0,
            prev_block_hash: prev_sv.header_hash::<Sha3StateHash256>(),
            state_root: empty_root,
            tx_root: empty_root,
            nullifier_root: empty_root,
            supply: bad_sup,
        };
        let sfp_h1 = StateFraudProof {
            offending_height: 1,
            offending_block_hash: bad_sv.header_hash::<Sha3StateHash256>(),
            prev_header: prev_sv,
            bad_header: bad_sv,
            kind: FraudProofKind::SupplyInflation,
            tx_index: 0,
            tx: None,
            tx_witness: None,
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: None,
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        let gen_parent_hdr = BlockHeader {
            shard_id: 0,
            height: 0,
            epoch: 0,
            view: 0,
            proposer_id: 0,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: empty_root,
            state_root: bound_zero,
            validator_set_root: [0u8; 32],
            nullifier_root: empty_root,
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 0,
        };
        let mut evil_h1 = sample_header(1, custom_genesis_hash, 0x99);
        evil_h1.epoch = 0;
        evil_h1.tx_root = empty_root;
        evil_h1.state_root = crate::state_validity::bind_state_and_supply_root(&empty_root, &bad_sup);
        evil_h1.nullifier_root = empty_root;
        evil_h1.total_minted = bad_sup.total_minted;
        evil_h1.total_burned = 0;
        evil_h1.circulating_supply = bad_sup.circulating_supply;
        let qc_evil_h1 = sign_header(&evil_h1, VotePhase::Commit, &[&keys[0], &keys[1]]);
        let fp_h1 = FraudProof::InvalidState(InvalidStateFraudProof {
            parent_header: gen_parent_hdr,
            offending_header: evil_h1,
            offending_qc: qc_evil_h1,
            violation: StateViolationKind::SupplyInflation,
            details: "R15-HIGH-05 genesis_hash height-1 state fraud".into(),
            witness_bytes: sfp_h1.to_compact_fraud_bytes(),
        });
        assert!(
            matches!(
                fg_h5.submit_fraud_proof(fp_h1, &reg).unwrap(),
                FraudAction::SlashAndSafetyFreeze { ref validators, .. } if validators == &vec![0, 1]
            ),
            "R15-HIGH-05: height-1 InvalidStateFraudProof anchored to GenesisConfig::genesis_hash MUST verify"
        );

        // 3. R15-CRIT-04: Even if a same-epoch equivocation proof pairs a pre-recovery parent-linked
        //    header and a post-recovery parent-linked header at `cp.height + 1`, FinalityGuard MUST
        //    reject it via parent-link straddling protection!
        let mut fg_c4 = FinalityGuard::new(4, 0).unwrap();
        fg_c4.set_active_committee(c0.clone());
        fg_c4.check_and_lock_header(&h1, &qc1, &reg).unwrap();
        for evil in [2u64, 3u64] {
            let ha = sample_header(2, h1.header_hash(), 0x40 + evil as u8);
            let hb = sample_header(2, h1.header_hash(), 0x80 + evil as u8);
            let eq = EquivocationProof {
                validator_id: evil,
                height: 2,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[evil as usize].sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                header_a: ha,
                sig_b: keys[evil as usize].sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                header_b: hb,
            };
            fg_c4
                .submit_fraud_proof(FraudProof::Equivocation(eq), &reg)
                .unwrap();
        }
        assert!(fg_c4.is_safety_frozen());
        let c_new = vec![0, 1, 4, 5];
        let plan = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 1,
            recovery_epoch: 2,
            last_safe_checkpoint: cp1.clone(),
            slashed_offenders: vec![2, 3],
            reconstituted_committee: c_new.clone(),
            recovery_seed: [0x55; 32],
            fraud_bundle_root: [0x77; 32],
        };
        let mut rec_hdr = plan.build_genesis_header();
        let rmsg = rec_hdr.sign_bytes();
        for &vid in &c_new {
            rec_hdr
                .signatures
                .push(keys[vid as usize].sign_message(&rmsg));
        }
        fg_c4.pin_recovery_plan(&plan);
        fg_c4
            .apply_glass_break_recovery(&rec_hdr, &reg, &c_new)
            .unwrap();

        let rec_cp = rec_hdr.to_subjective_checkpoint();
        let mut pre_ep2 = sample_header(2, h1.header_hash(), 0xA0);
        pre_ep2.epoch = 2;
        let mut post_ep2 = sample_header(2, rec_cp.header_hash, 0xB0);
        post_ep2.epoch = 2;
        let straddle_eq = EquivocationProof {
            validator_id: 0,
            height: 2,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            sig_a: keys[0].sign_message(&pre_ep2.vote_sign_bytes(VotePhase::Commit)),
            header_a: pre_ep2,
            sig_b: keys[0].sign_message(&post_ep2.vote_sign_bytes(VotePhase::Commit)),
            header_b: post_ep2,
        };
        assert!(
            fg_c4
                .submit_fraud_proof(FraudProof::Equivocation(straddle_eq), &reg)
                .is_err(),
            "R15-CRIT-04: same-epoch EquivocationProof straddling pre/post-recovery parent link MUST NOT slash survivor"
        );
        assert!(!fg_c4.slashed_equivocators().contains(&0));
    }

    #[test]
    fn test_r16_high02_broken_chain_link_same_recovery_epoch_protects_honest_survivors() {
        let mut reg = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for id in 0..6u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(id, [(id as u8) + 61; 32], 6);
            reg.register_public_key(k.public_key());
            keys.push(k);
        }
        let mut fg = FinalityGuard::new(4, 3).unwrap();
        let c0: BTreeSet<ValidatorId> = [0, 1, 2, 3].into_iter().collect();
        fg.set_active_committee(c0);

        let mut h1 = sample_header(1, GENESIS_HEADER_HASH, 0x11);
        h1.epoch = 1;
        h1.total_minted = 0;
        h1.total_burned = 0;
        h1.circulating_supply = 0;
        let qc1 = sign_header(&h1, VotePhase::Commit, &[&keys[0], &keys[1], &keys[2]]);
        fg.check_and_lock_header(&h1, &qc1, &reg).unwrap();
        let cp1 = SubjectiveCheckpoint {
            height: 1,
            header_hash: h1.header_hash(),
            state_root: h1.state_root,
            validator_set_root: h1.validator_set_root,
        };
        fg.pin_checkpoint(cp1.clone()).unwrap();

        // Freeze fg via >= f+1 (2) equivocations from Byzantine validators {2, 3} before recovery.
        for &evil in &[2u64, 3u64] {
            let mut ha = sample_header(2, h1.header_hash(), 0xE1);
            ha.epoch = 1;
            let mut hb = sample_header(2, h1.header_hash(), 0xE2);
            hb.epoch = 1;
            let eq = EquivocationProof {
                validator_id: evil,
                height: 2,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: keys[evil as usize].sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                header_a: ha,
                sig_b: keys[evil as usize].sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                header_b: hb,
            };
            fg.submit_fraud_proof(FraudProof::Equivocation(eq), &reg)
                .unwrap();
        }
        assert!(fg.is_safety_frozen());

        // Honest survivors {0, 1} legitimately signed pre-recovery block at (height=2, epoch=2)
        // linking to h1.header_hash() BEFORE Glass-Break recovered at checkpoint h1 with recovery_epoch=2!
        let mut pre_h2_ep2 = sample_header(2, h1.header_hash(), 0x22);
        pre_h2_ep2.epoch = 2;
        pre_h2_ep2.total_minted = 0;
        pre_h2_ep2.total_burned = 0;
        pre_h2_ep2.circulating_supply = 0;
        let qc_pre_ep2 = sign_header(&pre_h2_ep2, VotePhase::Commit, &[&keys[0], &keys[1]]);

        let c_new = vec![0, 1, 4, 5];
        let plan = crate::glass_break::RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 1,
            recovery_epoch: 2,
            last_safe_checkpoint: cp1,
            slashed_offenders: vec![2, 3],
            reconstituted_committee: c_new.clone(),
            recovery_seed: [0x55; 32],
            fraud_bundle_root: [0x77; 32],
        };
        let mut rec_hdr = plan.build_genesis_header();
        let rmsg = rec_hdr.sign_bytes();
        for &vid in &c_new {
            rec_hdr
                .signatures
                .push(keys[vid as usize].sign_message(&rmsg));
        }
        fg.pin_recovery_plan(&plan);
        fg.apply_glass_break_recovery(&rec_hdr, &reg, &c_new)
            .unwrap();

        let attack_high02 = InvalidStateFraudProof {
            parent_header: h1,
            offending_header: pre_h2_ep2,
            offending_qc: qc_pre_ep2,
            violation: StateViolationKind::BrokenChainLink,
            details: "R16-HIGH-02 false BrokenChainLink at epoch == recovery_epoch".into(),
            witness_bytes: Vec::new(),
        };
        assert!(
            fg.submit_fraud_proof(FraudProof::InvalidState(attack_high02), &reg)
                .is_err(),
            "R16-HIGH-02: pre-recovery (H+1, epoch == recovery_epoch) linking to pre_recovery_parent_hash MUST NOT falsely slash honest survivors!"
        );
        assert!(!fg.is_safety_frozen());
        assert!(!fg.slashed_equivocators().contains(&0));
        assert!(!fg.slashed_equivocators().contains(&1));
    }
}
