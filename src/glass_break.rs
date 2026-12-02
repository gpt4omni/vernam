//! Novel "Glass-Break" Honest-Minority Recovery & Compact `< 4 KB` Universal Fraud Certificates
//! for Vernam (VRNM).
//!
//! Zero external crates (`std` only), zero `unsafe` code, zero admin keys.
//!
//! # Honest Threat Model Under a 99.9% Malicious Cartel (`f > (N - 1) / 3`)
//! Under standard BFT / FLP impossibility, no protocol can maintain uninterrupted automatic
//! liveness if `> 1/3` (up to `99.9%`!) of active validators collude to equivocate or sign
//! invalid state transitions. Vernam ALWAYS chooses **Safety over Liveness** — and then uses
//! **Glass-Break Honest-Minority Recovery** so the honest minority can deterministically burn
//! 100% of the cartel's bonds and cleanly reconstitute consensus from the last verified safe
//! checkpoint without any founder key, admin multisig, or central coordinator:
//!
//! 1. **Compact [`UniversalFraudCert`] (`<= 4,096 bytes` hard cap)**:
//!    Wraps consensus/DAG equivocation, invalid state transitions (`SupplyInflation`,
//!    `ShieldedPoolOverdraw`, `SpentNullifierReplay`), SPDZ MAC cheater blame, fractal shard
//!    delta fraud (`ShardDeltaFraud`), or OTS session delegation cap breaches into a single
//!    self-verifying compact binary certificate gossiped on priority wire lane `0x05`.
//! 2. **Single-Shard Isolation**:
//!    Each [`GlassBreakCoordinator`] is scoped to `shard_id: u16`. If shard `k`'s committee is
//!    compromised, ONLY shard `k` freezes and reconstitutes — all other healthy shards continue
//!    processing millions of TPS uninterrupted!
//! 3. **Deterministic Reconstitution (`Normal -> Frozen -> Reconstituting -> Recovered`)**:
//!    Every honest node independently derives the EXACT same [`RecoveryCommitteePlan`] seeded by
//!    `SHA3-256("VRNM_GLASS_BREAK_V1" || shard_id || last_safe_checkpoint || offenders || certs)`,
//!    ejecting 100% of proven offenders, retaining honest survivors, and promoting 4D-diverse
//!    PoP-verified Outer Pool candidates (`QuorumDiversityPolicy`).
//! 4. **Fraud-Backed Fork Choice**:
//!    Honest nodes and light clients strictly prefer a valid [`RecoveryGenesisHeader`] backed by
//!    verified [`UniversalFraudCert`]s over ANY heavier chain signed by slashed cartel validators.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::dynamic_quorum::{
    QuorumDiversityPolicy, QuorumDiversityProfile, compute_bft_params,
};
use crate::safety_finality::{
    ConsensusAuthVerifier, Digest32, EquivocationProof, SubjectiveCheckpoint, ValidatorVoteSig,
    domain_digest_256,
};
use crate::tokenomics::{SlashingOffense, TokenomicsEngine, ValidatorId};

/// Hard wire size cap for any serialized [`UniversalFraudCert`] (4 KiB).
pub const MAX_UNIVERSAL_FRAUD_CERT_BYTES: usize = 4_096;

/// Magic bytes for compact binary [`UniversalFraudCert`].
pub const FRAUD_CERT_MAGIC: [u8; 4] = *b"VRFC";

/// Maximum embedded offender IDs in a single compact [`UniversalFraudCert`].
pub const MAX_CERT_OFFENDERS: usize = 64;

/// Maximum compact evidence payload inside [`UniversalFraudCert`] (`<= 3,584 B` matching `#24`).
pub const MAX_COMPACT_EVIDENCE_BYTES: usize = 3_584;

/// Discriminant for every class of 1-of-N provable fraud supported by Glass-Break Recovery.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum UniversalFraudKind {
    /// Validator double-signed two conflicting headers or DAG vertices at `(epoch, height/round)`.
    Equivocation = 1,
    /// Quorum signed an invalid state transition (supply > 21M, overdraft, spent nullifier replay).
    StateFraud = 2,
    /// Dishonest-majority SPDZ MAC cheater blame (`BlameCertificate` / BDOZ culprit proof).
    SpdzBlame = 3,
    /// Fractal shard `HomomorphicDeltaNetter` or `RsErasureDa` watcher caught forged shard delta.
    ShardDeltaFraud = 4,
    /// Hot OTS session / AGI `AgentCapability` breached its signed `max_spend_cap` or `epoch_window`.
    DelegationCapBreach = 5,
    /// Off-chain 2-party `ItStreamChannel` stale-close dispute (slashes counterparty, NEVER freezes L1 shard!).
    ChannelDispute = 6,
}

impl UniversalFraudKind {
    #[inline]
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::Equivocation),
            2 => Some(Self::StateFraud),
            3 => Some(Self::SpdzBlame),
            4 => Some(Self::ShardDeltaFraud),
            5 => Some(Self::DelegationCapBreach),
            6 => Some(Self::ChannelDispute),
            _ => None,
        }
    }
}

/// Errors returned by [`UniversalFraudCert`] and [`GlassBreakCoordinator`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GlassBreakError {
    /// Serialized fraud cert exceeds the hard 4,096-byte wire cap.
    CertTooLarge { actual: usize, max: usize },
    /// Malformed or truncated binary encoding.
    InvalidEncoding(&'static str),
    /// Fraud proof carries zero offenders or invalid cryptographic signatures.
    InvalidProof(String),
    /// Invalid state machine transition (e.g., trying to reconstitute while not frozen).
    InvalidTransition(&'static str),
    /// Insufficient unslashed honest candidates to form a `>= 4`-validator diverse committee.
    InsufficientHonestCandidates { have: usize, need: usize },
    /// Recovery genesis header lacks `>= 2f_new + 1` valid distinct signatures.
    InsufficientRecoverySignatures { have: usize, need: usize },
    /// Recovery genesis header conflicts with the shard's `last_safe_checkpoint`.
    CheckpointMismatch,
}

impl fmt::Display for GlassBreakError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for GlassBreakError {}

/// Compact, self-contained `<= 4,096 B` fraud certificate that ANY single honest node (1-of-N)
/// can broadcast on priority wire lane `0x05` to trigger 100% bond slashing and Glass-Break
/// honest-minority recovery.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UniversalFraudCert {
    pub kind: UniversalFraudKind,
    /// Target shard (`0` = global/primary shard; `1..=65535` = autonomous fractal geo-shard).
    pub shard_id: u16,
    pub epoch: u64,
    pub height_or_round: u64,
    /// Proven offending validator IDs (sorted, deduplicated, non-empty).
    pub offenders: Vec<ValidatorId>,
    /// Conflicting digest A (e.g., canonical header/vertex hash or committed state root).
    pub digest_a: Digest32,
    /// Conflicting digest B (e.g., equivocating header/vertex hash or invalid root; != digest_a).
    pub digest_b: Digest32,
    /// Compact cryptographic evidence payload (`<= 3,584 B`: e.g., compact OTS/USS sigs or
    /// `StateFraudProof::to_compact_fraud_bytes()` / `BlameCertificate`).
    pub evidence_bytes: Vec<u8>,
}

impl UniversalFraudCert {
    /// Construct a validated `UniversalFraudCert`, enforcing `<= 4,096 B` wire cap strictly.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        kind: UniversalFraudKind,
        shard_id: u16,
        epoch: u64,
        height_or_round: u64,
        mut offenders: Vec<ValidatorId>,
        digest_a: Digest32,
        digest_b: Digest32,
        evidence_bytes: Vec<u8>,
    ) -> Result<Self, GlassBreakError> {
        offenders.sort_unstable();
        offenders.dedup();
        if offenders.is_empty() || offenders.len() > MAX_CERT_OFFENDERS {
            return Err(GlassBreakError::InvalidProof(
                "offenders must contain 1..=64 distinct validator IDs".into(),
            ));
        }
        if kind == UniversalFraudKind::Equivocation && digest_a == digest_b {
            return Err(GlassBreakError::InvalidProof(
                "equivocation requires two distinct conflicting digests".into(),
            ));
        }
        if evidence_bytes.len() > MAX_COMPACT_EVIDENCE_BYTES {
            return Err(GlassBreakError::CertTooLarge {
                actual: evidence_bytes.len(),
                max: MAX_COMPACT_EVIDENCE_BYTES,
            });
        }
        let cert = Self {
            kind,
            shard_id,
            epoch,
            height_or_round,
            offenders,
            digest_a,
            digest_b,
            evidence_bytes,
        };
        let encoded_len = cert.encoded_len();
        if encoded_len > MAX_UNIVERSAL_FRAUD_CERT_BYTES {
            return Err(GlassBreakError::CertTooLarge {
                actual: encoded_len,
                max: MAX_UNIVERSAL_FRAUD_CERT_BYTES,
            });
        }
        Ok(cert)
    }

    /// Build a compact, self-verifying `<= 4 KB` `UniversalFraudCert` directly from a verified
    /// [`EquivocationProof`], embedding both full signed headers (`EQPF`) so any receiver can
    /// independently verify signatures before slashing or freezing (C-19).
    pub fn from_verified_equivocation(
        shard_id: u16,
        proof: &EquivocationProof,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<Self, GlassBreakError> {
        proof
            .verify(verifier)
            .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
        let digest_a = proof.header_a.header_hash();
        let digest_b = proof.header_b.header_hash();
        let evidence = proof
            .to_compact_bytes()
            .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
        Self::new(
            UniversalFraudKind::Equivocation,
            shard_id,
            proof.header_a.epoch,
            proof.height,
            vec![proof.validator_id],
            digest_a,
            digest_b,
            evidence,
        )
    }

    /// Perform FULL cryptographic verification of this [`UniversalFraudCert`] against `verifier`
    /// BEFORE any slashing or shard freeze can occur (C-19).
    pub fn verify(&self, verifier: &dyn ConsensusAuthVerifier) -> Result<(), GlassBreakError> {
        let _ = self.to_bytes()?;
        if self.offenders.is_empty() || self.offenders.len() > MAX_CERT_OFFENDERS {
            return Err(GlassBreakError::InvalidProof("invalid offenders list".into()));
        }
        match self.kind {
            UniversalFraudKind::Equivocation => {
                if self.evidence_bytes.starts_with(b"EQPF") {
                    let eq = EquivocationProof::from_compact_bytes(&self.evidence_bytes)
                        .ok_or_else(|| {
                            GlassBreakError::InvalidProof("malformed EQPF equivocation evidence".into())
                        })?;
                    eq.verify(verifier)
                        .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
                    if self.offenders.len() != 1
                        || self.offenders[0] != eq.validator_id
                        || self.height_or_round != eq.height
                        || self.digest_a != eq.header_a.header_hash()
                        || self.digest_b != eq.header_b.header_hash()
                    {
                        return Err(GlassBreakError::InvalidProof(
                            "EQPF proof metadata mismatches UniversalFraudCert fields".into(),
                        ));
                    }
                    Ok(())
                } else if self.evidence_bytes.starts_with(b"DGEQ") {
                    let ev = &self.evidence_bytes;
                    if ev.len() < 8 {
                        return Err(GlassBreakError::InvalidProof("truncated DGEQ evidence".into()));
                    }
                    let len_a = u16::from_le_bytes([ev[4], ev[5]]) as usize;
                    let start_b = 6usize
                        .checked_add(len_a)
                        .ok_or_else(|| GlassBreakError::InvalidProof("DGEQ len_a overflow".into()))?;
                    if ev.len() < start_b + 2 {
                        return Err(GlassBreakError::InvalidProof("truncated DGEQ header B".into()));
                    }
                    let len_b = u16::from_le_bytes([ev[start_b], ev[start_b + 1]]) as usize;
                    if ev.len() != start_b + 2 + len_b {
                        return Err(GlassBreakError::InvalidProof("DGEQ byte length mismatch".into()));
                    }
                    let ha = crate::dag_consensus::DagBatchHeader::from_bytes(&ev[6..start_b])
                        .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
                    let hb = crate::dag_consensus::DagBatchHeader::from_bytes(
                        &ev[start_b + 2..start_b + 2 + len_b],
                    )
                    .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
                    if ha.shard_id != self.shard_id
                        || hb.shard_id != self.shard_id
                        || ha.epoch != self.epoch
                        || hb.epoch != self.epoch
                        || ha.author != hb.author
                        || ha.round != hb.round
                        || ha.round != self.height_or_round
                        || self.offenders.len() != 1
                        || self.offenders[0] != ha.author
                    {
                        return Err(GlassBreakError::InvalidProof(
                            "DGEQ headers mismatch UniversalFraudCert metadata".into(),
                        ));
                    }
                    let da = ha.vertex_digest();
                    let db = hb.vertex_digest();
                    if da == db || da != self.digest_a || db != self.digest_b {
                        return Err(GlassBreakError::InvalidProof(
                            "DGEQ vertex digests mismatch or identical".into(),
                        ));
                    }
                    if !verifier.verify_validator_vote_non_repudiable(
                        ha.author,
                        &ha.signing_bytes(),
                        &ha.author_sig,
                    ) || !verifier.verify_validator_vote_non_repudiable(
                        hb.author,
                        &hb.signing_bytes(),
                        &hb.author_sig,
                    ) {
                        return Err(GlassBreakError::InvalidProof(
                            "DGEQ author signatures failed cryptographic verification".into(),
                        ));
                    }
                    Ok(())
                } else {
                    Err(GlassBreakError::InvalidProof(
                        "Equivocation cert must carry self-verifying EQPF or DGEQ evidence".into(),
                    ))
                }
            }
            UniversalFraudKind::StateFraud => {
                let sfp = crate::state_validity::StateFraudProof::from_compact_fraud_bytes(
                    &self.evidence_bytes,
                )
                .ok_or_else(|| {
                    GlassBreakError::InvalidProof("malformed StateFraudProof evidence".into())
                })?;
                if sfp.offending_height != self.height_or_round
                    || sfp
                        .prev_header
                        .header_hash::<crate::protocol_bridge::Sha3StateHash256>()
                        != self.digest_a
                {
                    return Err(GlassBreakError::InvalidProof(
                        "StateFraudProof metadata mismatches cert".into(),
                    ));
                }
                let tx_v = crate::protocol_bridge::UnifiedTxAuthVerifier::public_ots(
                    1,
                    sfp.offending_height,
                );
                crate::state_validity::verify_state_fraud_proof::<
                    crate::protocol_bridge::Sha3StateHash256,
                    _,
                >(&sfp, &tx_v)
                .map_err(|e| GlassBreakError::InvalidProof(format!("{e:?}")))?;
                Ok(())
            }
            UniversalFraudKind::SpdzBlame => {
                let blame = crate::spdz_mpc::BlameCertificate::from_compact_fraud_bytes(
                    &self.evidence_bytes,
                )
                .ok_or_else(|| {
                    GlassBreakError::InvalidProof("malformed SPDZ BlameCertificate evidence".into())
                })?;
                if blame.session_id != self.height_or_round
                    || self.digest_b
                        != domain_digest_256(b"VRNM_SPDZ_BLAME_V4", &[&self.evidence_bytes])
                {
                    return Err(GlassBreakError::InvalidProof(
                        "SPDZ BlameCertificate metadata mismatch".into(),
                    ));
                }
                crate::state_validity::verify_spdz_blame_transcript(&blame, None)
                    .map_err(|e| GlassBreakError::InvalidProof(format!("{e:?}")))?;
                Ok(())
            }
            UniversalFraudKind::ShardDeltaFraud => {
                // Format: either `b"SDFG"(4) | rlc_gamma(16) | SDFP(...)` or raw `SDFP(...)`.
                let (gamma, sdfp_bytes) = if self.evidence_bytes.len() >= 20
                    && &self.evidence_bytes[0..4] == b"SDFG"
                {
                    let g = u128::from_le_bytes(self.evidence_bytes[4..20].try_into().unwrap());
                    (g, &self.evidence_bytes[20..])
                } else {
                    return Err(GlassBreakError::InvalidProof(
                        "ShardDeltaFraud evidence must carry SDFG + rlc_gamma + SDFP".into(),
                    ));
                };
                let sdfp =
                    crate::fractal_wan_mesh::ShardDeltaFraudProof::from_compact_fraud_bytes(
                        sdfp_bytes,
                    )
                    .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
                if sdfp.bad_header.shard_id != self.shard_id
                    || sdfp.bad_header.epoch != self.epoch
                    || self.digest_a
                        != domain_digest_256(b"VRNM_SHARD_HDR_V4", &[&sdfp.bad_header.to_bytes()])
                {
                    return Err(GlassBreakError::InvalidProof(
                        "ShardDeltaFraud header metadata mismatch".into(),
                    ));
                }
                sdfp.verify_fraud(gamma)
                    .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
                Ok(())
            }
            UniversalFraudKind::DelegationCapBreach => {
                if self.evidence_bytes.starts_with(b"CAPB") {
                    let cap = crate::agent_capability::CapabilityBreachProof::from_compact_fraud_bytes(
                        &self.evidence_bytes,
                    )
                    .ok_or_else(|| {
                        GlassBreakError::InvalidProof("malformed CAPB evidence".into())
                    })?;
                    if cap.cert_id != self.digest_a
                        || cap.header.shard_id != self.shard_id
                        || cap.sig_digest == [0u8; 32]
                        || !cap.verify_stateless()
                    {
                        return Err(GlassBreakError::InvalidProof(
                            "CapabilityBreachProof verification failed".into(),
                        ));
                    }
                    Ok(())
                } else if let Ok(deleg) =
                    crate::ots_session::DelegationCapBreachProof::from_compact_fraud_bytes(
                        &self.evidence_bytes,
                    )
                {
                    if deleg.cert_id != self.digest_a
                        || deleg.header.shard_id != self.shard_id
                        || deleg.offending_tx_bytes.is_empty()
                    {
                        return Err(GlassBreakError::InvalidProof(
                            "DelegationCapBreachProof metadata mismatch".into(),
                        ));
                    }
                    deleg
                        .verify()
                        .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
                    Ok(())
                } else {
                    Err(GlassBreakError::InvalidProof(
                        "DelegationCapBreach cert must carry valid CAPB or OTS breach proof".into(),
                    ))
                }
            }
            UniversalFraudKind::ChannelDispute => {
                let disp = crate::it_stream_channel::ChannelDisputeProof::from_compact_fraud_bytes(
                    &self.evidence_bytes,
                )
                .ok_or_else(|| {
                    GlassBreakError::InvalidProof("malformed CHDP channel dispute evidence".into())
                })?;
                if disp.newer_seq != self.height_or_round
                    || disp.newer_seq <= disp.stale_seq
                    || disp.newer_cumulative <= disp.stale_cumulative
                    || disp.revealed_r == 0
                    || disp.payer_hash_anchor == [0u8; 32]
                    || !disp.verify_dispute(
                        disp.revealed_r,
                        disp.revealed_newer_pad,
                        &disp.payer_hash_anchor,
                    )
                {
                    return Err(GlassBreakError::InvalidProof(
                        "ChannelDisputeProof failed cryptographic verification".into(),
                    ));
                }
                Ok(())
            }
        }
    }

    /// Exact serialized wire length in bytes (`<= 4,096`).
    pub fn encoded_len(&self) -> usize {
        // magic(4) + kind(1) + shard(2) + epoch(8) + height(8) + digest_a(32) + digest_b(32)
        // + offender_count(2) + offenders(8*k) + evidence_len(2) + evidence
        4 + 1 + 2 + 8 + 8 + 32 + 32 + 2 + self.offenders.len() * 8 + 2 + self.evidence_bytes.len()
    }

    /// Deterministic SHA3-256 hash uniquely identifying this fraud certificate.
    pub fn cert_hash(&self) -> Digest32 {
        let bytes = self.to_bytes().unwrap_or_default();
        domain_digest_256(b"VRNM_UNIVERSAL_FRAUD_CERT_V1", &[&bytes])
    }

    /// Serialize into compact binary bytes guaranteed `<= 4,096 B`.
    pub fn to_bytes(&self) -> Result<Vec<u8>, GlassBreakError> {
        let total = self.encoded_len();
        if total > MAX_UNIVERSAL_FRAUD_CERT_BYTES {
            return Err(GlassBreakError::CertTooLarge {
                actual: total,
                max: MAX_UNIVERSAL_FRAUD_CERT_BYTES,
            });
        }
        let mut out = Vec::with_capacity(total);
        out.extend_from_slice(&FRAUD_CERT_MAGIC);
        out.push(self.kind as u8);
        out.extend_from_slice(&self.shard_id.to_le_bytes());
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.height_or_round.to_le_bytes());
        out.extend_from_slice(&self.digest_a);
        out.extend_from_slice(&self.digest_b);
        out.extend_from_slice(&(self.offenders.len() as u16).to_le_bytes());
        for &vid in &self.offenders {
            out.extend_from_slice(&vid.to_le_bytes());
        }
        out.extend_from_slice(&(self.evidence_bytes.len() as u16).to_le_bytes());
        out.extend_from_slice(&self.evidence_bytes);
        Ok(out)
    }

    /// Zero-panic strict decoder enforcing magic, `<= 4,096 B` hard cap, valid kind, and exact bounds.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, GlassBreakError> {
        if bytes.len() > MAX_UNIVERSAL_FRAUD_CERT_BYTES {
            return Err(GlassBreakError::CertTooLarge {
                actual: bytes.len(),
                max: MAX_UNIVERSAL_FRAUD_CERT_BYTES,
            });
        }
        const MIN_LEN: usize = 4 + 1 + 2 + 8 + 8 + 32 + 32 + 2 + 2;
        if bytes.len() < MIN_LEN {
            return Err(GlassBreakError::InvalidEncoding("fraud cert truncated"));
        }
        if bytes[0..4] != FRAUD_CERT_MAGIC {
            return Err(GlassBreakError::InvalidEncoding("invalid fraud cert magic"));
        }
        let kind = UniversalFraudKind::from_u8(bytes[4])
            .ok_or(GlassBreakError::InvalidEncoding("unknown fraud cert kind"))?;
        let shard_id = u16::from_le_bytes([bytes[5], bytes[6]]);
        let epoch = u64::from_le_bytes([
            bytes[7], bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14],
        ]);
        let height_or_round = u64::from_le_bytes([
            bytes[15], bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22],
        ]);
        let mut digest_a = [0u8; 32];
        digest_a.copy_from_slice(&bytes[23..55]);
        let mut digest_b = [0u8; 32];
        digest_b.copy_from_slice(&bytes[55..87]);
        let offender_count = u16::from_le_bytes([bytes[87], bytes[88]]) as usize;
        if offender_count == 0 || offender_count > MAX_CERT_OFFENDERS {
            return Err(GlassBreakError::InvalidEncoding("invalid offender count"));
        }
        let offenders_end = 89usize
            .checked_add(offender_count.saturating_mul(8))
            .ok_or(GlassBreakError::InvalidEncoding("offender offset overflow"))?;
        if bytes.len() < offenders_end + 2 {
            return Err(GlassBreakError::InvalidEncoding("truncated offenders list"));
        }
        let mut offenders = Vec::with_capacity(offender_count);
        for i in 0..offender_count {
            let off = 89 + i * 8;
            let vid = u64::from_le_bytes([
                bytes[off],
                bytes[off + 1],
                bytes[off + 2],
                bytes[off + 3],
                bytes[off + 4],
                bytes[off + 5],
                bytes[off + 6],
                bytes[off + 7],
            ]);
            offenders.push(vid);
        }
        let ev_len = u16::from_le_bytes([bytes[offenders_end], bytes[offenders_end + 1]]) as usize;
        if ev_len > MAX_COMPACT_EVIDENCE_BYTES {
            return Err(GlassBreakError::CertTooLarge {
                actual: ev_len,
                max: MAX_COMPACT_EVIDENCE_BYTES,
            });
        }
        let ev_start = offenders_end + 2;
        let ev_end = ev_start
            .checked_add(ev_len)
            .ok_or(GlassBreakError::InvalidEncoding("evidence length overflow"))?;
        if bytes.len() != ev_end {
            return Err(GlassBreakError::InvalidEncoding(
                "fraud cert byte length mismatch",
            ));
        }
        Self::new(
            kind,
            shard_id,
            epoch,
            height_or_round,
            offenders,
            digest_a,
            digest_b,
            bytes[ev_start..ev_end].to_vec(),
        )
    }
}

// ============================================================================
// Glass-Break Honest-Minority Recovery State Machine
// ============================================================================

/// Candidate metadata supplied from the surviving Core + PoP-verified Outer Pool during
/// deterministic committee reconstitution.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RecoveryCandidate {
    pub validator_id: ValidatorId,
    pub was_honest_core_survivor: bool,
    pub verified_pop_epochs: u64,
    pub diversity: QuorumDiversityProfile,
}

/// Deterministic honest-minority reconstitution plan derived identically by every honest node.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecoveryCommitteePlan {
    pub shard_id: u16,
    pub compromised_epoch: u64,
    pub recovery_epoch: u64,
    pub last_safe_checkpoint: SubjectiveCheckpoint,
    pub slashed_offenders: Vec<ValidatorId>,
    pub reconstituted_committee: Vec<ValidatorId>,
    pub recovery_seed: Digest32,
    pub fraud_bundle_root: Digest32,
}

impl RecoveryCommitteePlan {
    /// Deterministic commitment to the reconstituted validator set.
    pub fn new_validator_set_root(&self) -> Digest32 {
        let mut raw = Vec::with_capacity(self.reconstituted_committee.len() * 8);
        for &vid in &self.reconstituted_committee {
            raw.extend_from_slice(&vid.to_le_bytes());
        }
        domain_digest_256(
            b"VRNM_RECOVERY_VALSET_ROOT_V1",
            &[&self.shard_id.to_le_bytes(), &self.recovery_epoch.to_le_bytes(), &raw],
        )
    }

    /// Build the canonical [`RecoveryGenesisHeader`] to be signed by `>= 2f_new + 1` members of
    /// `self.reconstituted_committee`.
    pub fn build_genesis_header(&self) -> RecoveryGenesisHeader {
        let mut off_raw = Vec::with_capacity(self.slashed_offenders.len() * 8);
        for &vid in &self.slashed_offenders {
            off_raw.extend_from_slice(&vid.to_le_bytes());
        }
        let slashed_offenders_root =
            domain_digest_256(b"VRNM_SLASHED_OFFENDERS_V1", &[&off_raw]);
        RecoveryGenesisHeader {
            shard_id: self.shard_id,
            recovery_epoch: self.recovery_epoch,
            parent_checkpoint_height: self.last_safe_checkpoint.height,
            parent_checkpoint_hash: self.last_safe_checkpoint.header_hash,
            parent_state_root: self.last_safe_checkpoint.state_root,
            slashed_offenders_root,
            new_validator_set_root: self.new_validator_set_root(),
            fraud_bundle_root: self.fraud_bundle_root,
            signatures: Vec::new(),
        }
    }
}

/// Fraud-backed recovery genesis header activating the reconstituted honest committee on
/// `shard_id` from `parent_checkpoint_hash`, superseding ANY chain built by slashed offenders.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecoveryGenesisHeader {
    pub shard_id: u16,
    pub recovery_epoch: u64,
    pub parent_checkpoint_height: u64,
    pub parent_checkpoint_hash: Digest32,
    pub parent_state_root: Digest32,
    pub slashed_offenders_root: Digest32,
    pub new_validator_set_root: Digest32,
    pub fraud_bundle_root: Digest32,
    pub signatures: Vec<ValidatorVoteSig>,
}

impl RecoveryGenesisHeader {
    /// Canonical byte payload signed by each reconstituted honest committee validator.
    pub fn sign_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(160);
        out.extend_from_slice(b"VRNM_RECOVERY_GENESIS_V1");
        out.extend_from_slice(&self.shard_id.to_le_bytes());
        out.extend_from_slice(&self.recovery_epoch.to_le_bytes());
        out.extend_from_slice(&self.parent_checkpoint_height.to_le_bytes());
        out.extend_from_slice(&self.parent_checkpoint_hash);
        out.extend_from_slice(&self.parent_state_root);
        out.extend_from_slice(&self.slashed_offenders_root);
        out.extend_from_slice(&self.new_validator_set_root);
        out.extend_from_slice(&self.fraud_bundle_root);
        out
    }

    /// Deterministic hash of this recovery genesis header.
    pub fn header_hash(&self) -> Digest32 {
        domain_digest_256(b"VRNM_RECOVERY_GENESIS_HASH_V1", &[&self.sign_bytes()])
    }

    /// Convert into a pinned [`SubjectiveCheckpoint`] for `FinalityGuard` resumption.
    pub fn to_subjective_checkpoint(&self) -> SubjectiveCheckpoint {
        SubjectiveCheckpoint {
            height: self.parent_checkpoint_height,
            header_hash: self.header_hash(),
            state_root: self.parent_state_root,
            validator_set_root: self.new_validator_set_root,
        }
    }
}

/// Lifecycle phase of a shard's [`GlassBreakCoordinator`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GlassBreakState {
    /// Normal BFT / DAG operation on `shard_id`.
    Normal,
    /// `> f` equivocators or invalid state fraud proven: halted safely on `last_safe_checkpoint`.
    Frozen {
        compromised_epoch: u64,
        last_safe_checkpoint: SubjectiveCheckpoint,
    },
    /// Deterministic honest-minority reconstitution plan derived; collecting `>= 2f_new + 1` sigs.
    Reconstituting { plan: RecoveryCommitteePlan },
    /// Recovery genesis header activated; shard cleanly resumed with 100% of offenders ejected.
    Recovered {
        recovery_header: RecoveryGenesisHeader,
        new_committee: Vec<ValidatorId>,
    },
}

/// Fork-choice outcome comparing a cartel branch against a fraud-backed recovery branch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ForkChoiceWinner {
    /// Fraud-backed Glass-Break recovery branch ALWAYS beats any chain signed by slashed offenders.
    RecoveryBranch,
    /// Competing branch is valid and has no proven fraud superseding it.
    ExistingBranch,
}

/// Per-shard zero-admin Glass-Break Honest-Minority Recovery coordinator.
///
/// Scoped to a single `shard_id` so compromising one shard NEVER halts healthy sibling shards.
#[derive(Debug, Clone)]
pub struct GlassBreakCoordinator {
    shard_id: u16,
    current_epoch: u64,
    active_committee: BTreeSet<ValidatorId>,
    last_safe_checkpoint: SubjectiveCheckpoint,
    diversity_policy: QuorumDiversityPolicy,
    state: GlassBreakState,
    proven_offenders: BTreeSet<ValidatorId>,
    fraud_certs: BTreeMap<Digest32, UniversalFraudCert>,
}

impl GlassBreakCoordinator {
    /// Initialize a shard's Glass-Break coordinator in `Normal` state.
    pub fn new(
        shard_id: u16,
        current_epoch: u64,
        active_committee: Vec<ValidatorId>,
        last_safe_checkpoint: SubjectiveCheckpoint,
        diversity_policy: QuorumDiversityPolicy,
    ) -> Result<Self, GlassBreakError> {
        // Deduplicate BEFORE checking >= 4 committee size (H-26).
        let committee_set: BTreeSet<ValidatorId> = active_committee.into_iter().collect();
        if committee_set.len() < 4 {
            return Err(GlassBreakError::InsufficientHonestCandidates {
                have: committee_set.len(),
                need: 4,
            });
        }
        Ok(Self {
            shard_id,
            current_epoch,
            active_committee: committee_set,
            last_safe_checkpoint,
            diversity_policy,
            state: GlassBreakState::Normal,
            proven_offenders: BTreeSet::new(),
            fraud_certs: BTreeMap::new(),
        })
    }

    #[inline]
    pub fn shard_id(&self) -> u16 {
        self.shard_id
    }

    #[inline]
    pub fn state(&self) -> &GlassBreakState {
        &self.state
    }

    #[inline]
    pub fn is_frozen(&self) -> bool {
        matches!(
            self.state,
            GlassBreakState::Frozen { .. } | GlassBreakState::Reconstituting { .. }
        )
    }

    pub fn proven_offenders(&self) -> &BTreeSet<ValidatorId> {
        &self.proven_offenders
    }

    pub fn fraud_cert_count(&self) -> usize {
        self.fraud_certs.len()
    }

    /// Advance the shard's verified safe checkpoint during normal operation.
    pub fn advance_safe_checkpoint(&mut self, cp: SubjectiveCheckpoint) {
        if matches!(self.state, GlassBreakState::Normal | GlassBreakState::Recovered { .. })
            && cp.height >= self.last_safe_checkpoint.height
        {
            self.last_safe_checkpoint = cp;
        }
    }

    /// Maximum BFT faults `f = (N - 1) / 3` for the active committee.
    #[inline]
    pub fn max_faults(&self) -> usize {
        self.active_committee.len().saturating_sub(1) / 3
    }

    /// Cryptographically verify and ingest a compact `<= 4 KB` [`UniversalFraudCert`] for this
    /// shard, burning 100% of every proven offender's bond in `tokenomics` ONLY AFTER full
    /// cryptographic proof verification succeeds, and transitioning to `Frozen` from either
    /// `Normal` or `Recovered` whenever `> f` active committee validators are implicated OR
    /// `StateFraud` / `ShardDeltaFraud` is proven (C-19 & H-26).
    ///
    /// Returns `(total_vern_slashed, entered_freeze)`.
    pub fn ingest_fraud_cert(
        &mut self,
        cert: UniversalFraudCert,
        verifier: &dyn ConsensusAuthVerifier,
        tokenomics: &mut TokenomicsEngine,
    ) -> Result<(u64, bool), GlassBreakError> {
        if cert.shard_id != self.shard_id {
            return Err(GlassBreakError::InvalidProof(format!(
                "fraud cert shard {} does not match coordinator shard {}",
                cert.shard_id, self.shard_id
            )));
        }
        // MANDATORY full cryptographic verification BEFORE slashing or freezing (C-19)!
        cert.verify(verifier)?;
        let hash = cert.cert_hash();
        if self.fraud_certs.contains_key(&hash) {
            return Ok((0, self.is_frozen()));
        }

        let mut total_slashed = 0u64;
        for &vid in &cert.offenders {
            self.proven_offenders.insert(vid);
            if let Ok(rcpt) = tokenomics.slash_validator(vid, SlashingOffense::Equivocation) {
                total_slashed = total_slashed.saturating_add(rcpt.slashed_amount);
            }
        }

        let is_state_or_shard_fraud = matches!(
            cert.kind,
            UniversalFraudKind::StateFraud | UniversalFraudKind::ShardDeltaFraud
        );
        self.fraud_certs.insert(hash, cert);

        let active_offenders = self
            .proven_offenders
            .iter()
            .filter(|vid| self.active_committee.contains(vid))
            .count();

        let should_freeze = is_state_or_shard_fraud || active_offenders > self.max_faults();
        // Allow re-freezing from BOTH Normal AND Recovered states (H-26: fixes one-shot freeze!).
        if should_freeze
            && matches!(
                self.state,
                GlassBreakState::Normal | GlassBreakState::Recovered { .. }
            )
        {
            self.state = GlassBreakState::Frozen {
                compromised_epoch: self.current_epoch,
                last_safe_checkpoint: self.last_safe_checkpoint.clone(),
            };
        }

        Ok((total_slashed, self.is_frozen()))
    }

    /// Deterministically derive the [`RecoveryCommitteePlan`] from surviving honest Core
    /// validators + 4D-diverse PoP-verified Outer Pool candidates (`Frozen -> Reconstituting`).
    ///
    /// Every honest node running this function with the same fraud bundle + candidate pool
    /// produces the BIT-FOR-BIT IDENTICAL reconstituted committee without any central coordinator.
    pub fn propose_reconstitution(
        &mut self,
        candidates: &[RecoveryCandidate],
        target_committee_size: usize,
    ) -> Result<RecoveryCommitteePlan, GlassBreakError> {
        let (compromised_epoch, safe_cp) = match &self.state {
            GlassBreakState::Frozen {
                compromised_epoch,
                last_safe_checkpoint,
            } => (*compromised_epoch, last_safe_checkpoint.clone()),
            _ => {
                return Err(GlassBreakError::InvalidTransition(
                    "reconstitution requires coordinator to be in Frozen state",
                ));
            }
        };

        let target_n = target_committee_size.max(4);
        let slashed_offenders: Vec<ValidatorId> = self.proven_offenders.iter().copied().collect();

        // Compute deterministic fraud bundle root & UNGRINDABLE recovery seed derived strictly
        // from immutable pre-freeze chain entropy + sorted unique offender IDs (never mutable
        // evidence_bytes, H-26).
        let mut cert_hashes_raw = Vec::with_capacity(self.fraud_certs.len() * 32);
        for h in self.fraud_certs.keys() {
            cert_hashes_raw.extend_from_slice(h);
        }
        let fraud_bundle_root =
            domain_digest_256(b"VRNM_FRAUD_BUNDLE_ROOT_V1", &[&cert_hashes_raw]);
        let mut off_raw = Vec::with_capacity(slashed_offenders.len() * 8);
        for &vid in &slashed_offenders {
            off_raw.extend_from_slice(&vid.to_le_bytes());
        }
        let recovery_seed = domain_digest_256(
            b"VRNM_GLASS_BREAK_V2",
            &[
                &self.shard_id.to_le_bytes(),
                &compromised_epoch.to_le_bytes(),
                &safe_cp.height.to_le_bytes(),
                &safe_cp.header_hash,
                &safe_cp.state_root,
                &off_raw,
            ],
        );

        // Filter out 100% of proven offenders and rank remaining honest candidates deterministically
        // (honest Core survivors prioritized first, then PoP-verified Outer Pool ranked by seed).
        let mut eligible: Vec<RecoveryCandidate> = candidates
            .iter()
            .copied()
            .filter(|c| !self.proven_offenders.contains(&c.validator_id))
            .filter(|c| c.was_honest_core_survivor || c.verified_pop_epochs >= 1)
            .collect();

        // Deduplicate by validator_id keeping deterministic order.
        eligible.sort_by_key(|c| c.validator_id);
        eligible.dedup_by_key(|c| c.validator_id);

        eligible.sort_by(|a, b| {
            // Honest Core survivors always come first; within each tier, order by SHA3(seed || vid).
            b.was_honest_core_survivor
                .cmp(&a.was_honest_core_survivor)
                .then_with(|| {
                    let ka = domain_digest_256(
                        b"VRNM_GB_RANK_V1",
                        &[&recovery_seed, &a.validator_id.to_le_bytes()],
                    );
                    let kb = domain_digest_256(
                        b"VRNM_GB_RANK_V1",
                        &[&recovery_seed, &b.validator_id.to_le_bytes()],
                    );
                    ka.cmp(&kb)
                })
        });

        // Greedily build the largest 4D-diverse committee up to `target_n` (minimum 4).
        let mut chosen_ids: Vec<ValidatorId> = Vec::with_capacity(target_n);
        let mut chosen_profiles: Vec<QuorumDiversityProfile> = Vec::with_capacity(target_n);

        for cand in eligible {
            if chosen_ids.len() >= target_n {
                break;
            }
            // Enforce ASN uniqueness immediately; check full 4D QuorumDiversityPolicy once >= 4.
            if chosen_profiles
                .iter()
                .any(|p| p.asn == cand.diversity.asn)
                && self.diversity_policy.max_per_asn <= 1
            {
                continue;
            }
            let mut trial = chosen_profiles.clone();
            trial.push(cand.diversity);
            if trial.len() >= 4 {
                if let Ok(bft) = compute_bft_params(trial.len())
                    && self.diversity_policy.validate(&trial, bft).is_err()
                {
                    continue;
                }
            }
            chosen_profiles = trial;
            chosen_ids.push(cand.validator_id);
        }

        if chosen_ids.len() < 4 {
            return Err(GlassBreakError::InsufficientHonestCandidates {
                have: chosen_ids.len(),
                need: 4,
            });
        }
        chosen_ids.sort_unstable();

        let plan = RecoveryCommitteePlan {
            shard_id: self.shard_id,
            compromised_epoch,
            recovery_epoch: compromised_epoch.saturating_add(1),
            last_safe_checkpoint: safe_cp,
            slashed_offenders,
            reconstituted_committee: chosen_ids,
            recovery_seed,
            fraud_bundle_root,
        };
        self.state = GlassBreakState::Reconstituting { plan: plan.clone() };
        Ok(plan)
    }

    /// Verify `>= 2f_new + 1` distinct signatures from the reconstituted honest committee on
    /// `header`, activating recovery (`Reconstituting -> Recovered`)!
    pub fn activate_recovery(
        &mut self,
        header: RecoveryGenesisHeader,
        verifier: &dyn ConsensusAuthVerifier,
    ) -> Result<RecoveryGenesisHeader, GlassBreakError> {
        let plan = match &self.state {
            GlassBreakState::Reconstituting { plan } => plan.clone(),
            _ => {
                return Err(GlassBreakError::InvalidTransition(
                    "activate_recovery requires Reconstituting state",
                ));
            }
        };

        let expected_genesis = plan.build_genesis_header();
        if header.shard_id != self.shard_id
            || header.recovery_epoch != plan.recovery_epoch
            || header.parent_checkpoint_height != plan.last_safe_checkpoint.height
            || header.parent_checkpoint_hash != plan.last_safe_checkpoint.header_hash
            || header.parent_state_root != plan.last_safe_checkpoint.state_root
            || header.slashed_offenders_root != expected_genesis.slashed_offenders_root
            || header.new_validator_set_root != plan.new_validator_set_root()
            || header.fraud_bundle_root != plan.fraud_bundle_root
        {
            return Err(GlassBreakError::CheckpointMismatch);
        }

        let new_set: BTreeSet<ValidatorId> =
            plan.reconstituted_committee.iter().copied().collect();
        let bft = compute_bft_params(new_set.len()).map_err(|_| {
            GlassBreakError::InsufficientHonestCandidates {
                have: new_set.len(),
                need: 4,
            }
        })?;

        let msg = header.sign_bytes();
        let mut valid_signers = BTreeSet::new();
        for sig in &header.signatures {
            if !new_set.contains(&sig.validator_id)
                || self.proven_offenders.contains(&sig.validator_id)
            {
                continue;
            }
            if verifier.verify_validator_vote(sig.validator_id, &msg, sig) {
                valid_signers.insert(sig.validator_id);
            }
        }
        if valid_signers.len() < bft.threshold {
            return Err(GlassBreakError::InsufficientRecoverySignatures {
                have: valid_signers.len(),
                need: bft.threshold,
            });
        }

        self.current_epoch = header.recovery_epoch;
        self.active_committee = new_set;
        self.last_safe_checkpoint = header.to_subjective_checkpoint();
        self.state = GlassBreakState::Recovered {
            recovery_header: header.clone(),
            new_committee: plan.reconstituted_committee,
        };
        Ok(header)
    }

    /// Honest fork-choice rule: if a competing branch (even one with higher height/weight!) was
    /// signed by ANY validator proven in `self.proven_offenders`, a verified fraud-backed
    /// `RecoveryGenesisHeader` ALWAYS wins unconditionally.
    pub fn choose_canonical_fork(
        &self,
        competing_branch_signers: &[ValidatorId],
        _competing_branch_height: u64,
    ) -> ForkChoiceWinner {
        if matches!(self.state, GlassBreakState::Recovered { .. }) {
            let tainted_by_slashed_cartel = competing_branch_signers
                .iter()
                .any(|vid| self.proven_offenders.contains(vid));
            if tainted_by_slashed_cartel {
                return ForkChoiceWinner::RecoveryBranch;
            }
        }
        ForkChoiceWinner::ExistingBranch
    }
}

// ============================================================================
// Unit & Adversarial Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dynamic_quorum::{
        COMPILER_GCCRS, COMPILER_MRUSTC, COMPILER_RUSTC_CRANELIFT, COMPILER_RUSTC_LLVM,
        CPU_ISA_AARCH64, CPU_ISA_POWERPC64, CPU_ISA_RISCV64, CPU_ISA_X86_64, OS_FAMILY_FREEBSD,
        OS_FAMILY_LINUX, OS_FAMILY_MACOS, OS_FAMILY_OPENBSD,
    };
    use crate::safety_finality::{
        BlockHeader, GENESIS_HEADER_HASH, HashOtsValidatorKey, ValidatorAuthRegistry, VotePhase,
    };
    use crate::tokenomics::{VERN_PER_VRNM, ValidatorStatus};

    fn diverse_profile(idx: usize) -> QuorumDiversityProfile {
        QuorumDiversityProfile {
            os_family: match idx {
                0 => OS_FAMILY_LINUX,
                1 => OS_FAMILY_FREEBSD,
                2 => OS_FAMILY_OPENBSD,
                3 => OS_FAMILY_MACOS,
                other => (20 + other) as u8,
            },
            cpu_isa: match idx {
                0 => CPU_ISA_X86_64,
                1 => CPU_ISA_AARCH64,
                2 => CPU_ISA_RISCV64,
                3 => CPU_ISA_POWERPC64,
                other => (20 + other) as u8,
            },
            compiler_lineage: match idx {
                0 => COMPILER_RUSTC_LLVM,
                1 => COMPILER_RUSTC_CRANELIFT,
                2 => COMPILER_GCCRS,
                3 => COMPILER_MRUSTC,
                other => (20 + other) as u8,
            },
            asn: 65_000 + idx as u32,
            geo_cell_id: (idx % 16) as u16,
        }
    }

    #[test]
    fn test_glass_break_99_percent_cartel_slashed_reconstituted_and_beats_heavier_cartel_fork() {
        // 10-validator compromised committee (0..10): 9 out of 10 (90%, > f=3) equivocate!
        // Validator 9 is the lone honest survivor; Outer Pool validators 10, 11, 12 are honest.
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        let mut auth = ValidatorAuthRegistry::new();
        let mut keys = Vec::new();
        for vid in 0..13u64 {
            if vid < 10 {
                tok.register_genesis_validator(vid).unwrap();
            }
            let mut seed = [0u8; 32];
            seed[0] = (vid + 1) as u8;
            let k = HashOtsValidatorKey::from_seed(vid, seed);
            auth.register_public_key(k.public_key());
            keys.push(k);
        }

        let safe_cp = SubjectiveCheckpoint {
            height: 100,
            header_hash: [0xAA; 32],
            state_root: [0xBB; 32],
            validator_set_root: [0xCC; 32],
        };

        // Shard 1 is attacked; Shard 2 is a healthy sibling shard that MUST stay Normal!
        let mut shard1 = GlassBreakCoordinator::new(
            1,
            5,
            (0..10u64).collect(),
            safe_cp.clone(),
            QuorumDiversityPolicy::default(),
        )
        .unwrap();
        let shard2 = GlassBreakCoordinator::new(
            2,
            5,
            (0..10u64).collect(),
            safe_cp,
            QuorumDiversityPolicy::default(),
        )
        .unwrap();

        let h_a = BlockHeader {
            height: 101,
            epoch: 5,
            view: 0,
            proposer_id: 0,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: [0x11; 32],
            state_root: [0x11; 32],
            validator_set_root: [0x01; 32],
            nullifier_root: [0x02; 32],
            total_minted: 1_000,
            total_burned: 0,
            circulating_supply: 1_000,
            timestamp_secs: 1_700_000_101,
        };
        let mut h_b = h_a.clone();
        h_b.state_root = [0x99; 32];

        // 9 of 10 cartel validators double-sign; each produces a compact <= 4 KB UniversalFraudCert!
        let mut total_burned_bond = 0u64;
        for vid in 0..9u64 {
            let eq = EquivocationProof {
                validator_id: vid,
                height: 101,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                sig_a: keys[vid as usize].sign_message(&h_a.vote_sign_bytes(VotePhase::Commit)),
                header_a: h_a.clone(),
                sig_b: keys[vid as usize].sign_message(&h_b.vote_sign_bytes(VotePhase::Commit)),
                header_b: h_b.clone(),
            };
            let cert = UniversalFraudCert::from_verified_equivocation(1, &eq, &auth).unwrap();
            let raw = cert.to_bytes().unwrap();
            assert!(
                raw.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES,
                "cert must fit <= 4 KB, got {} B",
                raw.len()
            );
            assert_eq!(UniversalFraudCert::from_bytes(&raw).unwrap(), cert);

            let (slashed, _) = shard1.ingest_fraud_cert(cert, &auth, &mut tok).unwrap();
            total_burned_bond += slashed;
        }

        // C-19 Regression: Forged unverified UniversalFraudCert MUST be rejected (zero slashing!).
        let forged_cert = UniversalFraudCert::new(
            UniversalFraudKind::Equivocation,
            1,
            5,
            101,
            vec![9], // honest survivor V9
            [0x11; 32],
            [0x22; 32],
            vec![0xDE, 0xAD, 0xBE, 0xEF],
        )
        .unwrap();
        assert!(shard1.ingest_fraud_cert(forged_cert, &auth, &mut tok).is_err());
        assert_eq!(tok.vault(9).unwrap().status, ValidatorStatus::Active);

        // All 9 cartel validators are 100% slashed & ejected, shard 1 is Frozen, shard 2 is STILL Normal!
        assert!(shard1.is_frozen());
        assert_eq!(*shard2.state(), GlassBreakState::Normal);
        assert_eq!(total_burned_bond, 9 * 10_000 * VERN_PER_VRNM);
        for vid in 0..9u64 {
            assert_eq!(tok.vault(vid).unwrap().bond, 0);
            assert_eq!(tok.vault(vid).unwrap().status, ValidatorStatus::Ejected);
        }
        assert_eq!(tok.vault(9).unwrap().status, ValidatorStatus::Active);

        // Deterministic reconstitution selects lone honest survivor V9 + Outer Pool V10, V11, V12.
        let candidates = vec![
            RecoveryCandidate {
                validator_id: 0, // Slashed offender: MUST be excluded!
                was_honest_core_survivor: true,
                verified_pop_epochs: 10,
                diversity: diverse_profile(0),
            },
            RecoveryCandidate {
                validator_id: 9,
                was_honest_core_survivor: true,
                verified_pop_epochs: 5,
                diversity: diverse_profile(0),
            },
            RecoveryCandidate {
                validator_id: 10,
                was_honest_core_survivor: false,
                verified_pop_epochs: 3,
                diversity: diverse_profile(1),
            },
            RecoveryCandidate {
                validator_id: 11,
                was_honest_core_survivor: false,
                verified_pop_epochs: 3,
                diversity: diverse_profile(2),
            },
            RecoveryCandidate {
                validator_id: 12,
                was_honest_core_survivor: false,
                verified_pop_epochs: 3,
                diversity: diverse_profile(3),
            },
        ];

        let plan = shard1.propose_reconstitution(&candidates, 4).unwrap();
        assert_eq!(plan.reconstituted_committee, vec![9, 10, 11, 12]);
        assert!(!plan.reconstituted_committee.contains(&0));

        // Reconstituted committee signs RecoveryGenesisHeader (quorum = 3 of 4).
        let mut recovery_hdr = plan.build_genesis_header();
        let msg = recovery_hdr.sign_bytes();
        for &vid in &[9u64, 10, 11] {
            recovery_hdr
                .signatures
                .push(keys[vid as usize].sign_message(&msg));
        }
        let activated = shard1.activate_recovery(recovery_hdr, &auth).unwrap();
        assert_eq!(activated.recovery_epoch, 6);
        assert!(matches!(shard1.state(), GlassBreakState::Recovered { .. }));

        // Fork-choice: even if the 90% cartel mined 1,000,000 blocks ahead, honest nodes strictly
        // pick the fraud-backed RecoveryBranch!
        assert_eq!(
            shard1.choose_canonical_fork(&[0, 1, 2, 3, 4, 5, 6, 7, 8], 1_000_000),
            ForkChoiceWinner::RecoveryBranch
        );
    }

    #[test]
    fn test_compact_shard_delta_and_delegation_cap_fraud_certs_roundtrip_under_4kb() {
        for kind in [
            UniversalFraudKind::ShardDeltaFraud,
            UniversalFraudKind::DelegationCapBreach,
            UniversalFraudKind::SpdzBlame,
        ] {
            let cert = UniversalFraudCert::new(
                kind,
                42,
                7,
                9_999,
                vec![3, 1, 3],
                [0x11; 32],
                [0x22; 32],
                vec![0xAB; 512],
            )
            .unwrap();
            let raw = cert.to_bytes().unwrap();
            assert!(raw.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
            let dec = UniversalFraudCert::from_bytes(&raw).unwrap();
            assert_eq!(dec.offenders, vec![1, 3]);
            assert_eq!(dec, cert);
        }

        // Oversized > 3,584 B evidence is rejected strictly.
        let err = UniversalFraudCert::new(
            UniversalFraudKind::StateFraud,
            0,
            1,
            1,
            vec![0],
            [1; 32],
            [2; 32],
            vec![0; MAX_COMPACT_EVIDENCE_BYTES + 1],
        )
        .unwrap_err();
        assert!(matches!(err, GlassBreakError::CertTooLarge { .. }));
    }
}
